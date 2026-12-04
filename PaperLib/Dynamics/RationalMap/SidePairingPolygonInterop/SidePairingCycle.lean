/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.AnnulusDistortion.Essential
public import TauCeti.Analysis.Complex.ThricePuncturedSphere.CylindricalEnds
public import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.DoubleTriangle
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.GaussBonnet
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.NormalForm
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.Sides
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.Triangle.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.Truncation
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.VertexSector
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.GaussBonnet
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.CycleOrder
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.DoubleTriangle
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.Geometry
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.HorodiscChart
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.Ideal
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.ParabolicCycle

/-!
# Hyperbolic Polygon Side Pairings, Vertex-Cycle Partitions, and Parabolic Cusp Collar Annuli

This module establishes the geometric and conformal interoperability bridge between convex
hyperbolic polygons with ideal vertices (`TauCeti.UpperHalfPlane.ConvexPolygon`), their Poincaré
side pairings and vertex-cycle decompositions (`TauCeti.UpperHalfPlane.ConvexPolygon.SidePairing`),
parabolic-cusp local horodisc tilings (`ParabolicCycle`, `HorodiscChart`), punctured-sphere
cylindrical end lifts (`TauCeti.ThricePuncturedSphere.Puncture.cylindricalEndLift`), and conformal
annulus rigidity and Grötzsch distortion (`Complex.IsConformalAnnulus`, `Complex.ringModulus`,
`Complex.IsEssentialSubannulus`).

## Main declarations

* `PaperLib.Analysis.PolygonAnnulusHardyInterop.convexPolygon_sideGeodesic_halfPlaneInter`,
  `PaperLib.Analysis.PolygonAnnulusHardyInterop.convexPolygon_smul_equivariant`,
  `PaperLib.Analysis.PolygonAnnulusHardyInterop.convexPolygon_rotate_invariant`,
  `PaperLib.Analysis.PolygonAnnulusHardyInterop.convexPolygon_geodesicConvex`,
  `PaperLib.Analysis.PolygonAnnulusHardyInterop.convexPolygon_isCompact_iff_forall_isLeft`:
  half-plane intersection, interior/frontier/side characterization, `PSL(2, ℝ)` equivariance,
  cyclic relabelling invariance, geodesic convexity, and finite/ideal vertex characterizations of
  convex hyperbolic polygons.
* `PaperLib.Analysis.PolygonAnnulusHardyInterop.partialCycleMap_iterate_cycleFixed_simp`,
  `PaperLib.Analysis.PolygonAnnulusHardyInterop.cycleMap_iterate_next_conj`,
  `PaperLib.Analysis.PolygonAnnulusHardyInterop.cycleMap_conj_of_mem_cycle`: simp-safe cycle
  fixed-point identities and cycle-map conjugacy along partial cycle products.
* `PaperLib.Analysis.PolygonAnnulusHardyInterop.sidePairing_cycleLength_orbitPartition`,
  `PaperLib.Analysis.PolygonAnnulusHardyInterop.sidePairing_sum_orbitPartition`,
  `PaperLib.Analysis.PolygonAnnulusHardyInterop.sidePairing_cycleLength_dvd_of_iterate_eq`:
  finiteness, orbit invariance, disjoint orbit partition by `cycleRepresentatives` summing to `n`,
  orbit-sum identities, and period divisibility.
* `PaperLib.Analysis.PolygonAnnulusHardyInterop.horoballBand`,
  `PaperLib.Analysis.PolygonAnnulusHardyInterop.cuspQuotientExp`,
  `PaperLib.Analysis.PolygonAnnulusHardyInterop.cuspCollarAnnulus`,
  `PaperLib.Analysis.PolygonAnnulusHardyInterop.cuspCollarAnnulus_eq_openAnnulusAt`,
  `PaperLib.Analysis.PolygonAnnulusHardyInterop.ringModulus_cuspCollarAnnulus`,
  `PaperLib.Analysis.PolygonAnnulusHardyInterop.isEssentialSubannulus_cuspCollarAnnulus`,
  `PaperLib.Analysis.PolygonAnnulusHardyInterop.image_cylindricalEndLift_eq_openAnnulusAt`,
  `PaperLib.Analysis.PolygonAnnulusHardyInterop.parabolicCusp_collarAnnulus_compatible`: horoball
  bands, parabolic quotient exponential projection, exact conformal collar annulus identification
  and ring modulus `(y₂ - y₁) / w`, Grötzsch superadditivity, cylindrical-end equivalence
  (`cuspCollar_isBiholomorphicEquiv_cylindricalEndLift_iff`), and compatibility with parabolic
  vertex cycles and Poincaré tiling charts.
* `PaperLib.Analysis.PolygonAnnulusHardyInterop.cuspCollarAnnulus_degenerate_of_le`,
  `PaperLib.Analysis.PolygonAnnulusHardyInterop.cuspCollarAnnulus_degenerate_of_width_zero`:
  degenerate threshold sharpness lemmas for height collapse and zero period.

## References

* Alan F. Beardon, *The Geometry of Discrete Groups*, Graduate Texts in Mathematics, Springer
  New York, 1983, DOI: `10.1007/978-1-4612-1146-4`.
* John G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Graduate Texts in Mathematics,
  Springer New York, 2006, DOI: `10.1007/978-0-387-47322-2`.
* Bernard Maskit, *On Poincaré's theorem for fundamental polygons*, Advances in Mathematics 7(3)
  (1971), 219–230, DOI: `10.1016/s0001-8708(71)80003-8`.
-/

public section

noncomputable section

open Complex (IsBiholomorphicEquiv IsBiholomorphicOn IsConformalAnnulus IsConformalAnnulusWith
  IsEssentialSubannulus isBiholomorphicEquiv_openAnnulusAt_iff isConformalAnnulus_iff
  isConformalAnnulus_openAnnulusAt isConformalAnnulusWith_openAnnulusAt
  isEssentialSubannulus_openAnnulusAt mem_openAnnulusAt openAnnulusAt ringModulus
  ringModulus_of_not_isConformalAnnulus ringModulus_openAnnulusAt sum_ringModulus_le)
open Filter Matrix.ProjectiveSpecialLinearGroup Metric Set Topology UpperHalfPlane
open TauCeti.ThricePuncturedSphere TauCeti.UpperHalfPlane TauCeti.UpperHalfPlane.ConvexPolygon
open scoped MatrixGroups OnePoint Pointwise Real

namespace PaperLib.Analysis.PolygonAnnulusHardyInterop

/-! ### Section 1: Half-Plane Intersections, Equivariance, Convexity, and Vertex Types -/

section PolygonGeometry

/-- **Half-Plane Intersection Characterization of Convex Hyperbolic Polygons**: the carrier is
the intersection of the closed left half-planes of its side geodesics, its interior is the
intersection of the open left half-planes, its frontier is the union of its sides, and intersecting
the carrier with the supporting geodesic of side `i` recovers `P.side i`. -/
theorem convexPolygon_sideGeodesic_halfPlaneInter {n : ℕ} [NeZero n] (P : ConvexPolygon n) :
    P.carrier = ⋂ i, closure (leftHalfPlane (P.sideGeodesic i)) ∧
      interior P.carrier = ⋂ i, leftHalfPlane (P.sideGeodesic i) ∧
      frontier P.carrier = ⋃ i, P.side i ∧
      ∀ i, P.carrier ∩ Set.range (geodesicLine (P.sideGeodesic i)) = P.side i :=
  ⟨P.carrier_def, P.interior_carrier, P.frontier_carrier, P.carrier_inter_range_sideGeodesic⟩

/-- Side-form membership characterizations for the carrier and interior of a convex polygon. -/
theorem convexPolygon_mem_iff_sideForm {n : ℕ} [NeZero n] (P : ConvexPolygon n) (z : ℍ) :
    (z ∈ P.carrier ↔ ∀ i, sideForm (P.sideGeodesic i) z ≤ 0) ∧
      (z ∈ interior P.carrier ↔ ∀ i, sideForm (P.sideGeodesic i) z < 0) :=
  ⟨P.mem_carrier_iff_sideForm_nonpos z, P.mem_interior_carrier_iff_sideForm_neg z⟩

/-- **`PSL(2, ℝ)`-Equivariance of Convex Hyperbolic Polygons**: acting by `g : PSL(2, ℝ)` commutes
with the carrier, interior, frontier, sides, open left half-planes of side geodesics, supporting
geodesic lines, and interior angles. -/
theorem convexPolygon_smul_equivariant {n : ℕ} [NeZero n] (P : ConvexPolygon n)
    (g : PSL(2, ℝ)) :
    (g • P).carrier = g • P.carrier ∧
      interior (g • P).carrier = g • interior P.carrier ∧
      frontier (g • P).carrier = g • frontier P.carrier ∧
      (∀ i, (g • P).side i = g • P.side i) ∧
      (∀ i, leftHalfPlane ((g • P).sideGeodesic i) = g • leftHalfPlane (P.sideGeodesic i)) ∧
      (∀ i, Set.range (geodesicLine ((g • P).sideGeodesic i)) =
        g • Set.range (geodesicLine (P.sideGeodesic i))) ∧
      (∀ i, (g • P).interiorAngle i = P.interiorAngle i) := by
  refine ⟨P.carrier_smul g, ?_, ?_, P.side_smul g, fun i ↦ ?_, fun i ↦ ?_,
    P.interiorAngle_smul g⟩
  · rw [P.carrier_smul g]
    exact ((Homeomorph.smul g).image_interior P.carrier).symm
  · rw [P.carrier_smul g]
    exact ((Homeomorph.smul g).image_frontier P.carrier).symm
  · rw [sideGeodesic_def, sideGeodesic_def, vertex_smul, vertex_smul]
    exact leftHalfPlane_geodesicFromTo_smul g (P.vertex_ne_vertex_add_one i)
  · have hg := (P.isGeodesicFromTo_sideGeodesic i).smul g
    have hgp := (g • P).isGeodesicFromTo_sideGeodesic i
    rw [vertex_smul, vertex_smul] at hgp
    rw [hg.range_geodesicLine_eq hgp, smul_range_geodesicLine]

/-- **Cyclic Relabelling Invariance**: `P.rotate k` preserves the carrier, interior, frontier, and
sum of interior angles, while shifting side geodesics, sides, and interior angles by `+ k`. -/
theorem convexPolygon_rotate_invariant {n : ℕ} [NeZero n] (P : ConvexPolygon n) (k : Fin n) :
    (P.rotate k).carrier = P.carrier ∧
      interior (P.rotate k).carrier = interior P.carrier ∧
      frontier (P.rotate k).carrier = frontier P.carrier ∧
      (∀ i, (P.rotate k).sideGeodesic i = P.sideGeodesic (i + k)) ∧
      (∀ i, (P.rotate k).side i = P.side (i + k)) ∧
      (∀ i, (P.rotate k).interiorAngle i = P.interiorAngle (i + k)) ∧
      ∑ i, (P.rotate k).interiorAngle i = ∑ i, P.interiorAngle i := by
  refine ⟨P.carrier_rotate k, ?_, ?_, P.sideGeodesic_rotate k, P.side_rotate k,
    P.interiorAngle_rotate k, P.sum_interiorAngle_rotate k⟩
  · rw [P.carrier_rotate k]
  · rw [P.carrier_rotate k]

/-- **Geodesic Convexity and Topology of Convex Polygons**: both `P.carrier` and
`interior P.carrier` are geodesically convex, `interior P.carrier` is nonempty and dense in
`P.carrier`, and `P.carrier` is path-connected. -/
theorem convexPolygon_geodesicConvex {n : ℕ} [NeZero n] (P : ConvexPolygon n) :
    (∀ {z w : ℍ}, z ∈ P.carrier → w ∈ P.carrier → geodesicSegment z w ⊆ P.carrier) ∧
      (∀ {z w : ℍ}, z ∈ interior P.carrier → w ∈ interior P.carrier →
        geodesicSegment z w ⊆ interior P.carrier) ∧
      (interior P.carrier).Nonempty ∧
      closure (interior P.carrier) = P.carrier ∧
      IsPathConnected P.carrier := by
  refine ⟨fun hz hw ↦ P.geodesicSegment_subset_carrier hz hw, fun {z w} hz hw ↦ ?_,
    P.nonempty_interior_carrier, P.closure_interior_carrier, P.isPathConnected_carrier⟩
  rw [P.interior_carrier]
  exact Set.subset_iInter fun i ↦ geodesicSegment_subset_leftHalfPlane
    ((P.mem_interior_carrier_iff z).mp hz i) ((P.mem_interior_carrier_iff w).mp hw i)

/-- **Finite Vertex Characterization**: `vertex i` lies in `ℍ` (`isLeft`) if and only if its
interior angle is strictly positive. -/
theorem convexPolygon_vertex_isLeft_iff {n : ℕ} [NeZero n] (P : ConvexPolygon n) (i : Fin n) :
    (P.vertex i).isLeft ↔ 0 < P.interiorAngle i := by
  refine ⟨P.interiorAngle_pos_of_isLeft_vertex, fun hpos ↦ ?_⟩
  rw [← Sum.not_isRight, ← P.interiorAngle_eq_zero_iff i]
  exact hpos.ne'

/-- **Ideal Vertex Characterization**: `vertex i` is ideal (`isRight`) if and only if its interior
angle vanishes. -/
theorem convexPolygon_vertex_isRight_iff {n : ℕ} [NeZero n] (P : ConvexPolygon n) (i : Fin n) :
    (P.vertex i).isRight ↔ P.interiorAngle i = 0 :=
  (P.interiorAngle_eq_zero_iff i).symm

/-- **Compactness Criterion for Convex Polygons**: `P.carrier` is compact if and only if every
vertex is finite (`(P.vertex i).isLeft`). -/
theorem convexPolygon_isCompact_iff_forall_isLeft {n : ℕ} [NeZero n] (P : ConvexPolygon n) :
    IsCompact P.carrier ↔ ∀ i, (P.vertex i).isLeft := by
  refine ⟨fun hc i ↦ ?_, fun hleft ↦ ?_⟩
  · by_contra hnot
    rw [Sum.not_isLeft] at hnot
    obtain ⟨ξ, hξ⟩ := Sum.isRight_iff.mp hnot
    exact P.not_isCompact_carrier_of_vertex_eq_inr hξ hc
  · obtain ⟨Q, hQ⟩ := P.exists_eq_toConvexPolygon fun i ↦ Sum.isLeft_iff.mp (hleft i)
    rw [← hQ, CompactConvexPolygon.carrier_toConvexPolygon]
    exact Q.isCompact_carrier

/-- Gauss–Bonnet area identity and strict positivity of the angular defect for a convex polygon
with possible ideal vertices. -/
theorem convexPolygon_volume_carrier_and_angleSum_lt {n : ℕ} [NeZero n] (P : ConvexPolygon n) :
    MeasureTheory.volume P.carrier =
        ENNReal.ofReal ((n - 2 : ℝ) * Real.pi - ∑ i, P.interiorAngle i) ∧
      ∑ i, P.interiorAngle i < (n - 2 : ℝ) * Real.pi :=
  ⟨P.volume_carrier, P.sum_interiorAngle_lt⟩

/-- When `P.vertex 0 = .inr ∞`, every point of `P.carrier` lies in the vertical strip bounded by
`vertex 1` and `vertex (-1)`. -/
theorem convexPolygon_vertex_zero_infty_strip_bounds {n : ℕ} [NeZero n] (P : ConvexPolygon n)
    (h₀ : P.vertex 0 = .inr ∞) {z : ℍ} (hz : z ∈ P.carrier) :
    (toComplex (P.vertex 1)).re ≤ z.re ∧ z.re ≤ (toComplex (P.vertex (-1))).re :=
  ⟨P.re_toComplex_vertex_one_le_of_mem_carrier h₀ hz,
    P.re_le_re_toComplex_vertex_neg_one_of_mem_carrier h₀ hz⟩

/-- Removing open horodiscs `{z : ℍ | A i < (g i • z).im}` around the ideal vertices of a convex
polygon leaves a compact core. -/
theorem convexPolygon_compactCore_diff_horodiscs {n : ℕ} [NeZero n] (P : ConvexPolygon n)
    (g : Fin n → PSL(2, ℝ)) (hg : ∀ i ξ, P.vertex i = .inr ξ → g i • ξ = ∞) (A : Fin n → ℝ) :
    IsCompact (P.carrier \ ⋃ i, ⋃ (_ : (P.vertex i).isRight), {z : ℍ | A i < (g i • z).im}) :=
  P.isCompact_carrier_diff_iUnion g hg A

end PolygonGeometry

/-! ### Section 2: Cycle Fixed-Point Identities and Conjugacy along Partial Cycle Maps -/

section CycleFixedAndConjugacy

/-- **Simp-Safe Cycle Fixed-Point Identity**: traversing `k` full cycles from vertex `j` returns
`P.vertex j` to itself under `σ.partialCycleMap j (k * σ.cycleLength j)`. -/
@[scoped simp]
theorem partialCycleMap_iterate_cycleFixed_simp {n : ℕ} [NeZero n] {P : ConvexPolygon n}
    (σ : P.SidePairing) (j : Fin n) (k : ℕ) :
    σ.partialCycleMap j (k * σ.cycleLength j) • P.vertex j = P.vertex j := by
  rw [σ.partialCycleMap_smul_vertex, σ.next_iterate_mul_cycleLength]

/-- Iterating the vertex successor `k * σ.cycleLength j` times fixes `j`. -/
theorem next_iterate_mul_cycleLength_eq {n : ℕ} [NeZero n] {P : ConvexPolygon n}
    (σ : P.SidePairing) (j : Fin n) (k : ℕ) :
    σ.next^[k * σ.cycleLength j] j = j :=
  σ.next_iterate_mul_cycleLength j k

/-- Every natural power of the cycle transformation `σ.cycleMap j` fixes `P.vertex j`. -/
theorem cycleMap_pow_smul_vertex {n : ℕ} [NeZero n] {P : ConvexPolygon n}
    (σ : P.SidePairing) (j : Fin n) (k : ℕ) :
    (σ.cycleMap j ^ k) • P.vertex j = P.vertex j := by
  rw [← σ.partialCycleMap_mul_cycleLength, partialCycleMap_iterate_cycleFixed_simp]

/-- Every integer power of the cycle transformation `σ.cycleMap j` fixes `P.vertex j`. -/
theorem cycleMap_zpow_smul_vertex {n : ℕ} [NeZero n] {P : ConvexPolygon n}
    (σ : P.SidePairing) (j : Fin n) (k : ℤ) :
    (σ.cycleMap j ^ k) • P.vertex j = P.vertex j := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add, zpow_one, mul_smul, σ.cycleMap_smul_vertex, ih]
  | pred m ih =>
    have hinv : (σ.cycleMap j)⁻¹ • P.vertex j = P.vertex j :=
      inv_smul_eq_iff.mpr (σ.cycleMap_smul_vertex j).symm
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, mul_smul, hinv, ih]

/-- **Cycle-Map Conjugacy along Iterated Successors**: the cycle transformation at `σ.next^[m] j`
is the conjugate of `σ.cycleMap j` by `σ.partialCycleMap j m`. -/
theorem cycleMap_iterate_next_conj {n : ℕ} [NeZero n] {P : ConvexPolygon n}
    (σ : P.SidePairing) (j : Fin n) (m : ℕ) :
    σ.cycleMap (σ.next^[m] j) =
      σ.partialCycleMap j m * σ.cycleMap j * (σ.partialCycleMap j m)⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', σ.cycleMap_next, ih, σ.partialCycleMap_succ]
    group

/-- For any vertex `i` in the cycle of `j`, some `m < σ.cycleLength j` witnesses `σ.next^[m] j = i`,
transports `P.vertex j` to `P.vertex i`, and conjugates `σ.cycleMap j` to `σ.cycleMap i`. -/
theorem cycleMap_conj_of_mem_cycle {n : ℕ} [NeZero n] {P : ConvexPolygon n}
    (σ : P.SidePairing) {j i : Fin n} (hi : i ∈ σ.cycle j) :
    ∃ m < σ.cycleLength j,
      σ.next^[m] j = i ∧
      σ.partialCycleMap j m • P.vertex j = P.vertex i ∧
      σ.cycleMap i = σ.partialCycleMap j m * σ.cycleMap j * (σ.partialCycleMap j m)⁻¹ := by
  obtain ⟨m, hm, hmi⟩ := Finset.mem_image.mp (σ.cycle_eq_image j ▸ hi)
  refine ⟨m, Finset.mem_range.mp hm, hmi, ?_, ?_⟩
  · rw [σ.partialCycleMap_smul_vertex, hmi]
  · rw [← hmi]
    exact cycleMap_iterate_next_conj σ j m

/-- Wrapping `k` full cycles plus `m` steps sends `P.vertex j` to `P.vertex (σ.next^[m] j)`. -/
theorem partialCycleMap_mul_cycleLength_add_smul_vertex {n : ℕ} [NeZero n] {P : ConvexPolygon n}
    (σ : P.SidePairing) (j : Fin n) (k m : ℕ) :
    σ.partialCycleMap j (k * σ.cycleLength j + m) • P.vertex j = P.vertex (σ.next^[m] j) := by
  rw [σ.partialCycleMap_mul_cycleLength_add, mul_smul, cycleMap_pow_smul_vertex σ j k,
    σ.partialCycleMap_smul_vertex]

end CycleFixedAndConjugacy

/-! ### Section 3: Orbit Partition, Cycle-Length Invariance, and Period Divisibility -/

section OrbitPartition

/-- Distinct representatives in `σ.cycleRepresentatives` generate pairwise disjoint cycles. -/
theorem sidePairing_cycleRepresentatives_pairwiseDisjoint {n : ℕ} [NeZero n]
    {P : ConvexPolygon n} (σ : P.SidePairing) :
    (σ.cycleRepresentatives : Set (Fin n)).PairwiseDisjoint σ.cycle := by
  intro r₁ hr₁ r₂ hr₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨r, -, huniq⟩ := σ.existsUnique_mem_cycleRepresentatives x
  have h₁ := huniq r₁ ⟨Finset.mem_coe.mp hr₁, σ.mem_cycle_comm.mp hx₁⟩
  have h₂ := huniq r₂ ⟨Finset.mem_coe.mp hr₂, σ.mem_cycle_comm.mp hx₂⟩
  exact hne (h₁.trans h₂.symm)

/-- The vertex cycles indexed by `σ.cycleRepresentatives` cover all vertices `Finset.univ`. -/
theorem sidePairing_biUnion_cycle_eq_univ {n : ℕ} [NeZero n] {P : ConvexPolygon n}
    (σ : P.SidePairing) :
    σ.cycleRepresentatives.biUnion σ.cycle = Finset.univ := by
  ext j
  simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
  obtain ⟨r, ⟨hr, hrj⟩, -⟩ := σ.existsUnique_mem_cycleRepresentatives j
  exact ⟨r, hr, σ.mem_cycle_comm.mp hrj⟩

/-- **Vertex-Cycle Orbit Partition and Cardinality Formula**: every cycle has positive finite size
`≤ n`, cycle length is invariant along orbits, `σ.cycleRepresentatives` partitions `Finset.univ`
into pairwise disjoint cycles, and `∑ r ∈ σ.cycleRepresentatives, σ.cycleLength r = n`. -/
theorem sidePairing_cycleLength_orbitPartition {n : ℕ} [NeZero n] {P : ConvexPolygon n}
    (σ : P.SidePairing) :
    (∀ j, 0 < σ.cycleLength j ∧ σ.cycleLength j ≤ n ∧ (σ.cycle j).card = σ.cycleLength j) ∧
      (∀ {j i}, i ∈ σ.cycle j → σ.cycleLength i = σ.cycleLength j) ∧
      (σ.cycleRepresentatives : Set (Fin n)).PairwiseDisjoint σ.cycle ∧
      σ.cycleRepresentatives.biUnion σ.cycle = Finset.univ ∧
      ∑ r ∈ σ.cycleRepresentatives, σ.cycleLength r = n := by
  have hcard_sum : ∑ r ∈ σ.cycleRepresentatives, σ.cycleLength r = n := by
    calc ∑ r ∈ σ.cycleRepresentatives, σ.cycleLength r
        = ∑ r ∈ σ.cycleRepresentatives, (σ.cycle r).card :=
          Finset.sum_congr rfl fun r _ ↦ (σ.card_cycle r).symm
      _ = (σ.cycleRepresentatives.biUnion σ.cycle).card :=
          (Finset.card_biUnion (fun r₁ hr₁ r₂ hr₂ hne ↦
            sidePairing_cycleRepresentatives_pairwiseDisjoint σ hr₁ hr₂ hne)).symm
      _ = (Finset.univ : Finset (Fin n)).card := by
          rw [sidePairing_biUnion_cycle_eq_univ σ]
      _ = n := Finset.card_fin n
  exact ⟨fun j ↦ ⟨σ.cycleLength_pos j, σ.cycleLength_le j, σ.card_cycle j⟩,
    fun hi ↦ σ.cycleLength_eq_of_mem_cycle hi,
    sidePairing_cycleRepresentatives_pairwiseDisjoint σ,
    sidePairing_biUnion_cycle_eq_univ σ, hcard_sum⟩

/-- Cycle angle sums are constant along vertex cycles. -/
theorem sidePairing_cycleAngleSum_eq_of_mem_cycle {n : ℕ} [NeZero n] {P : ConvexPolygon n}
    (σ : P.SidePairing) {j i : Fin n} (hi : i ∈ σ.cycle j) :
    σ.cycleAngleSum i = σ.cycleAngleSum j := by
  obtain ⟨m, rfl⟩ := (σ.mem_cycle_iff j i).mp hi
  clear hi
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', σ.cycleAngleSum_next, ih]

/-- Cycle transformation orders are constant along vertex cycles. -/
theorem sidePairing_orderOf_cycleMap_eq_of_mem_cycle {n : ℕ} [NeZero n] {P : ConvexPolygon n}
    (σ : P.SidePairing) {j i : Fin n} (hi : i ∈ σ.cycle j) :
    orderOf (σ.cycleMap i) = orderOf (σ.cycleMap j) :=
  σ.orderOf_cycleMap_eq_of_mem_cycle hi

/-- Parabolicity of the cycle transformation is invariant along vertex cycles. -/
theorem sidePairing_isParabolic_cycleMap_iff_of_mem_cycle {n : ℕ} [NeZero n]
    {P : ConvexPolygon n} (σ : P.SidePairing) {j i : Fin n} (hi : i ∈ σ.cycle j) :
    IsParabolic (σ.cycleMap i) ↔ IsParabolic (σ.cycleMap j) := by
  obtain ⟨_, _, _, _, hconj⟩ := cycleMap_conj_of_mem_cycle σ hi
  rw [hconj, isParabolic_conj_iff]

/-- Finite vs. ideal vertex status (`isRight` and `isLeft`) is invariant along vertex cycles. -/
theorem sidePairing_vertex_status_of_mem_cycle {n : ℕ} [NeZero n] {P : ConvexPolygon n}
    (σ : P.SidePairing) {j i : Fin n} (hi : i ∈ σ.cycle j) :
    (P.vertex i).isRight = (P.vertex j).isRight ∧ (P.vertex i).isLeft = (P.vertex j).isLeft :=
  ⟨σ.isRight_vertex_of_mem_cycle hi, σ.isLeft_vertex_eq_of_mem_cycle hi⟩

/-- Orbit-partitioned summation for any function `f : Fin n → M` into a commutative monoid. -/
theorem sidePairing_sum_orbitPartition_of_fun {n : ℕ} [NeZero n] {P : ConvexPolygon n}
    (σ : P.SidePairing) {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    ∑ r ∈ σ.cycleRepresentatives, ∑ i ∈ σ.cycle r, f i = ∑ i, f i := by
  rw [← Finset.sum_biUnion (fun r₁ hr₁ r₂ hr₂ hne ↦
    sidePairing_cycleRepresentatives_pairwiseDisjoint σ hr₁ hr₂ hne),
    sidePairing_biUnion_cycle_eq_univ σ]

/-- **Orbit-Partitioned Angle Sum**: summing `σ.cycleAngleSum` over `σ.cycleRepresentatives`
recovers the total interior angle sum of `P`. -/
theorem sidePairing_sum_orbitPartition {n : ℕ} [NeZero n] {P : ConvexPolygon n}
    (σ : P.SidePairing) :
    ∑ r ∈ σ.cycleRepresentatives, σ.cycleAngleSum r = ∑ i, P.interiorAngle i := by
  simp_rw [σ.cycleAngleSum_def]
  exact sidePairing_sum_orbitPartition_of_fun σ P.interiorAngle

/-- **Period Divisibility**: any period `d` of vertex `j` under `σ.next` is divisible by
`σ.cycleLength j`. -/
theorem sidePairing_cycleLength_dvd_of_iterate_eq {n : ℕ} [NeZero n] {P : ConvexPolygon n}
    (σ : P.SidePairing) {j : Fin n} {d : ℕ} (hd : σ.next^[d] j = j) :
    σ.cycleLength j ∣ d := by
  rw [σ.cycleLength_def]
  exact Function.IsPeriodicPt.minimalPeriod_dvd hd

/-- Finite-vertex cycle transformation order and non-triviality from `CycleOrder`. -/
theorem sidePairing_finite_vertex_cycleMap_order {n : ℕ} [NeZero n] {P : ConvexPolygon n}
    (σ : P.SidePairing) {j : Fin n} {z : ℍ} (hz : P.vertex j = .inl z) :
    (σ.cycleAngleSum j < 2 * Real.pi → σ.cycleMap j ≠ 1) ∧
      ∀ {t : ℕ}, σ.cycleAngleSum j = 2 * Real.pi / t → orderOf (σ.cycleMap j) = t :=
  ⟨fun hlt ↦ σ.cycleMap_ne_one_of_cycleAngleSum_lt (by simp [hz]) hlt,
    fun hangle ↦ σ.orderOf_cycleMap_of_cycleAngleSum hz hangle⟩

/-- Each paired translate `σ.map i • P.carrier` is disjoint from `interior P.carrier`. -/
theorem sidePairing_map_disjoint_interior {n : ℕ} [NeZero n] {P : ConvexPolygon n}
    (σ : P.SidePairing) (i : Fin n) :
    Disjoint (σ.map i • P.carrier) (interior P.carrier) :=
  σ.disjoint_smul_carrier_interior_carrier i

end OrbitPartition

/-! ### Section 4: Horoball Bands, Conformal Collar Annuli, and Cylindrical-End Compatibility -/

section HoroballBandsAndCollars

/-- The open horoball band `{z : ℍ | y₁ < z.im ∧ z.im < y₂}` at `∞` in the upper half-plane. -/
def horoballBand (y₁ y₂ : ℝ) : Set ℍ :=
  {z : ℍ | y₁ < z.im ∧ z.im < y₂}

/-- Definitional unfolding of `horoballBand`. -/
theorem horoballBand_def (y₁ y₂ : ℝ) :
    horoballBand y₁ y₂ = {z : ℍ | y₁ < z.im ∧ z.im < y₂} := by rfl

/-- Membership characterization for `horoballBand`. -/
@[simp, grind =]
theorem mem_horoballBand {y₁ y₂ : ℝ} {z : ℍ} :
    z ∈ horoballBand y₁ y₂ ↔ y₁ < z.im ∧ z.im < y₂ := by rfl

/-- Every horoball band `horoballBand y₁ y₂` is an open subset of `ℍ`. -/
theorem isOpen_horoballBand (y₁ y₂ : ℝ) : IsOpen (horoballBand y₁ y₂) :=
  (isOpen_lt continuous_const UpperHalfPlane.continuous_im).inter
    (isOpen_lt UpperHalfPlane.continuous_im continuous_const)

/-- Monotonicity of `horoballBand` under nested height intervals. -/
theorem horoballBand_mono {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    horoballBand a₁ b₁ ⊆ horoballBand a₂ b₂ := fun _ hz ↦
  ⟨ha.trans_lt hz.1, hz.2.trans_le hb⟩

/-- Disjointness of horoball bands separated at height `b₁ ≤ a₂`. -/
theorem disjoint_horoballBand_of_le {a₁ b₁ a₂ b₂ : ℝ} (h : b₁ ≤ a₂) :
    Disjoint (horoballBand a₁ b₁) (horoballBand a₂ b₂) :=
  Set.disjoint_left.mpr fun _ hz₁ hz₂ ↦ (hz₁.2.trans_le h).not_gt hz₂.1

/-- Every horoball band with `y₂ ≤ y₁` is empty. -/
theorem horoballBand_eq_empty_of_le {y₁ y₂ : ℝ} (h : y₂ ≤ y₁) :
    horoballBand y₁ y₂ = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hz ↦ (hz.1.trans hz.2).not_ge h

/-- Real horizontal translations `upperRightHom x` preserve `horoballBand y₁ y₂`. -/
theorem upperRightHom_smul_mem_horoballBand_iff (x y₁ y₂ : ℝ) (z : ℍ) :
    upperRightHom x • z ∈ horoballBand y₁ y₂ ↔ z ∈ horoballBand y₁ y₂ := by
  simp only [mem_horoballBand, upperRightHom_smul, vadd_im]

/-- The parabolic quotient exponential map of period `w`, sending `z ↦ exp (2πi z / w)`. -/
def cuspQuotientExp (w : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z / (w : ℂ)))

/-- Definitional unfolding of `cuspQuotientExp`. -/
theorem cuspQuotientExp_def (w : ℝ) (z : ℂ) :
    cuspQuotientExp w z = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z / (w : ℂ))) := by rfl

/-- `cuspQuotientExp w z` never vanishes. -/
theorem cuspQuotientExp_ne_zero (w : ℝ) (z : ℂ) : cuspQuotientExp w z ≠ 0 :=
  Complex.exp_ne_zero _

/-- The quotient exponential is entire as a function of `z : ℂ`. -/
theorem differentiable_cuspQuotientExp (w : ℝ) : Differentiable ℂ (cuspQuotientExp w) := by
  rw [show cuspQuotientExp w = fun z ↦
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z / (w : ℂ))) from
    funext (cuspQuotientExp_def w)]
  exact ((differentiable_id.div_const (w : ℂ)).const_mul _).cexp

/-- Exact modulus `‖cuspQuotientExp w z‖ = Real.exp (-2 * Real.pi * z.im / w)` for all `w : ℝ`
and `z : ℂ`. -/
theorem norm_cuspQuotientExp (w : ℝ) (z : ℂ) :
    ‖cuspQuotientExp w z‖ = Real.exp (-2 * Real.pi * z.im / w) := by
  rw [cuspQuotientExp_def, Complex.norm_exp]
  congr 1
  have hsplit : 2 * (Real.pi : ℂ) * Complex.I * (z / (w : ℂ)) =
      ((2 * Real.pi : ℝ) : ℂ) * (Complex.I * (z / (w : ℂ))) := by
    push_cast; ring
  rw [hsplit, Complex.re_ofReal_mul, Complex.I_mul_re, Complex.div_ofReal_im]
  ring

/-- `cuspQuotientExp w` is periodic with period `(k : ℝ) * w` for every integer `k : ℤ`. -/
theorem cuspQuotientExp_add_int_mul (w : ℝ) (k : ℤ) (z : ℂ) :
    cuspQuotientExp w (z + ((k : ℝ) * w : ℂ)) = cuspQuotientExp w z := by
  by_cases hw : w = 0
  · subst hw
    simp [cuspQuotientExp_def]
  · have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
    rw [cuspQuotientExp_def, cuspQuotientExp_def]
    have hsplit : 2 * (Real.pi : ℂ) * Complex.I * ((z + ((k : ℝ) * w : ℂ)) / (w : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I * (z / (w : ℂ)) + k * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      field_simp [hwC]
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `cuspQuotientExp w` is invariant under the translation `upperRightHom w` on `ℍ`. -/
theorem cuspQuotientExp_upperRightHom_smul (w : ℝ) (z : ℍ) :
    cuspQuotientExp w (((upperRightHom w • z : ℍ) : ℂ)) = cuspQuotientExp w (z : ℂ) := by
  rw [upperRightHom_smul, coe_vadd, add_comm]
  simpa using cuspQuotientExp_add_int_mul w 1 (z : ℂ)

/-- `cuspQuotientExp w` is invariant under every integer power `(upperRightHom w) ^ k` on `ℍ`. -/
theorem cuspQuotientExp_upperRightHom_zpow_smul (w : ℝ) (k : ℤ) (z : ℍ) :
    cuspQuotientExp w ((((upperRightHom w ^ k • z : ℍ) : ℂ))) = cuspQuotientExp w (z : ℂ) := by
  rw [← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul, upperRightHom_smul, coe_vadd, add_comm]
  simpa only [Complex.ofReal_mul, Complex.ofReal_intCast] using
    cuspQuotientExp_add_int_mul w k (z : ℂ)

/-- The cusp collar annulus in `ℂ`: the image of `horoballBand y₁ y₂` under `cuspQuotientExp w`. -/
def cuspCollarAnnulus (w y₁ y₂ : ℝ) : Set ℂ :=
  (fun z : ℍ ↦ cuspQuotientExp w (z : ℂ)) '' horoballBand y₁ y₂

/-- Definitional unfolding of `cuspCollarAnnulus`. -/
theorem cuspCollarAnnulus_def (w y₁ y₂ : ℝ) :
    cuspCollarAnnulus w y₁ y₂ =
      (fun z : ℍ ↦ cuspQuotientExp w (z : ℂ)) '' horoballBand y₁ y₂ := by rfl

/-- Membership characterization for `cuspCollarAnnulus`. -/
@[simp, grind =]
theorem mem_cuspCollarAnnulus {w y₁ y₂ : ℝ} {ζ : ℂ} :
    ζ ∈ cuspCollarAnnulus w y₁ y₂ ↔
      ∃ z : ℍ, y₁ < z.im ∧ z.im < y₂ ∧ cuspQuotientExp w (z : ℂ) = ζ := by
  simp only [cuspCollarAnnulus_def, Set.mem_image, mem_horoballBand, and_assoc]

/-- Membership in `cuspCollarAnnulus` phrased directly via `horoballBand`. -/
theorem mem_cuspCollarAnnulus_iff_mem_horoballBand {w y₁ y₂ : ℝ} {ζ : ℂ} :
    ζ ∈ cuspCollarAnnulus w y₁ y₂ ↔
      ∃ z ∈ horoballBand y₁ y₂, cuspQuotientExp w (z : ℂ) = ζ := by rfl

/-- Monotonicity of `cuspCollarAnnulus w` under nested height intervals. -/
theorem cuspCollarAnnulus_mono (w : ℝ) {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    cuspCollarAnnulus w a₁ b₁ ⊆ cuspCollarAnnulus w a₂ b₂ :=
  Set.image_mono (horoballBand_mono ha hb)

/-- Disjointness of cusp collar annuli for `0 < w` when height intervals are disjoint. -/
theorem disjoint_cuspCollarAnnulus_of_disjoint_Ioo {w a₁ b₁ a₂ b₂ : ℝ} (hw : 0 < w)
    (h : Disjoint (Set.Ioo a₁ b₁) (Set.Ioo a₂ b₂)) :
    Disjoint (cuspCollarAnnulus w a₁ b₁) (cuspCollarAnnulus w a₂ b₂) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hzeq⟩
  have hnorm := congrArg norm hzeq
  rw [norm_cuspQuotientExp, norm_cuspQuotientExp, Real.exp_eq_exp] at hnorm
  simp only [UpperHalfPlane.coe_im] at hnorm
  have him : z₁.im = z₂.im := by
    have h1 : (-2 * Real.pi * z₁.im / w) * (w / (-2 * Real.pi)) = z₁.im := by
      field_simp [hw.ne', Real.pi_ne_zero]
    have h2 : (-2 * Real.pi * z₂.im / w) * (w / (-2 * Real.pi)) = z₂.im := by
      field_simp [hw.ne', Real.pi_ne_zero]
    rw [← h1, ← h2, hnorm]
  exact Set.disjoint_left.mp h hz₁ (him ▸ hz₂)

/-- Disjointness of cusp collar annuli for `0 < w` when height intervals satisfy `b₁ ≤ a₂`. -/
theorem disjoint_cuspCollarAnnulus_of_le {w a₁ b₁ a₂ b₂ : ℝ} (hw : 0 < w) (h : b₁ ≤ a₂) :
    Disjoint (cuspCollarAnnulus w a₁ b₁) (cuspCollarAnnulus w a₂ b₂) :=
  disjoint_cuspCollarAnnulus_of_disjoint_Ioo hw
    (Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ (hx₁.2.trans_le h).not_gt hx₂.1)

/-- **Exact Concentric Open Annulus Identification of Cusp Collar Annuli**: for `0 < w` and
`0 ≤ y₁ < y₂`, `cuspCollarAnnulus w y₁ y₂` is equal to
`openAnnulusAt 0 (Real.exp (-2 * Real.pi * y₂ / w)) (Real.exp (-2 * Real.pi * y₁ / w))`. -/
theorem cuspCollarAnnulus_eq_openAnnulusAt {w y₁ : ℝ} (hw : 0 < w) (hy₁ : 0 ≤ y₁) (y₂ : ℝ) :
    cuspCollarAnnulus w y₁ y₂ =
      openAnnulusAt 0 (Real.exp (-2 * Real.pi * y₂ / w)) (Real.exp (-2 * Real.pi * y₁ / w)) := by
  ext ζ
  rw [mem_cuspCollarAnnulus, mem_openAnnulusAt, sub_zero]
  constructor
  · rintro ⟨z, hyz₁, hyz₂, rfl⟩
    rw [norm_cuspQuotientExp]
    simp only [UpperHalfPlane.coe_im]
    have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
    exact ⟨Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by nlinarith) hw),
      Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by nlinarith) hw)⟩
  · rintro ⟨hζ₁, hζ₂⟩
    have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans hζ₁)
    set c : ℝ := w / (2 * Real.pi)
    have hc : 0 < c := div_pos hw Real.two_pi_pos
    let zC : ℂ := -Complex.I * (c : ℂ) * Complex.log ζ
    have hzim : zC.im = -c * Real.log ‖ζ‖ := by
      have hcast : zC = (((-c : ℝ) : ℂ) * Complex.I) * Complex.log ζ := by
        dsimp [zC]
        push_cast
        ring
      rw [hcast]
      simp [Complex.mul_im, Complex.log_re]
    have hlog₁ : -2 * Real.pi * y₂ / w < Real.log ‖ζ‖ := by
      rw [← Real.log_exp (-2 * Real.pi * y₂ / w)]
      exact Real.log_lt_log (Real.exp_pos _) hζ₁
    have hlog₂ : Real.log ‖ζ‖ < -2 * Real.pi * y₁ / w := by
      rw [← Real.log_exp (-2 * Real.pi * y₁ / w)]
      exact Real.log_lt_log (norm_pos_iff.mpr hζ_ne) hζ₂
    have hc₁ : c * (-2 * Real.pi * y₁ / w) = -y₁ := by
      dsimp [c]; field_simp [hw.ne', Real.pi_ne_zero]
    have hc₂ : c * (-2 * Real.pi * y₂ / w) = -y₂ := by
      dsimp [c]; field_simp [hw.ne', Real.pi_ne_zero]
    have hyz₁ : y₁ < zC.im := by
      rw [hzim]
      have hmul := mul_lt_mul_of_pos_left hlog₂ hc
      linarith
    have hyz₂ : zC.im < y₂ := by
      rw [hzim]
      have hmul := mul_lt_mul_of_pos_left hlog₁ hc
      linarith
    refine ⟨⟨zC, hy₁.trans_lt hyz₁⟩, hyz₁, hyz₂, ?_⟩
    rw [cuspQuotientExp_def]
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * (zC / (w : ℂ)) = Complex.log ζ := by
      dsimp [zC, c]
      have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
      push_cast
      calc 2 * (Real.pi : ℂ) * Complex.I *
            (-Complex.I * ((w : ℂ) / (2 * (Real.pi : ℂ))) * Complex.log ζ / (w : ℂ))
          = -(Complex.I * Complex.I) * ((2 * (Real.pi : ℂ)) / (2 * (Real.pi : ℂ))) *
              ((w : ℂ) / (w : ℂ)) * Complex.log ζ := by ring
        _ = Complex.log ζ := by
            rw [Complex.I_mul_I, div_self (mul_ne_zero two_ne_zero hpiC), div_self hwC]
            ring
    rw [hexp, Complex.exp_log hζ_ne]

/-- Every nondegenerate cusp collar annulus `cuspCollarAnnulus w y₁ y₂` (`0 < w`, `0 ≤ y₁ < y₂`)
is a conformal annulus with explicit radii `exp (-2π y₂ / w)` and `exp (-2π y₁ / w)`. -/
theorem isConformalAnnulusWith_cuspCollarAnnulus {w y₁ y₂ : ℝ}
    (hw : 0 < w) (hy₁ : 0 ≤ y₁) (hy : y₁ < y₂) :
    IsConformalAnnulusWith (cuspCollarAnnulus w y₁ y₂)
      (Real.exp (-2 * Real.pi * y₂ / w)) (Real.exp (-2 * Real.pi * y₁ / w)) := by
  rw [cuspCollarAnnulus_eq_openAnnulusAt hw hy₁ y₂]
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  exact isConformalAnnulusWith_openAnnulusAt 0 (Real.exp_pos _)
    (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by nlinarith) hw))

/-- Every nondegenerate cusp collar annulus `cuspCollarAnnulus w y₁ y₂` (`0 < w`, `0 ≤ y₁ < y₂`)
is a conformal annulus. -/
theorem isConformalAnnulus_cuspCollarAnnulus {w y₁ y₂ : ℝ}
    (hw : 0 < w) (hy₁ : 0 ≤ y₁) (hy : y₁ < y₂) :
    IsConformalAnnulus (cuspCollarAnnulus w y₁ y₂) :=
  isConformalAnnulus_iff.mpr ⟨_, _, isConformalAnnulusWith_cuspCollarAnnulus hw hy₁ hy⟩

/-- **Exact Ring Modulus of a Cusp Collar Annulus**: for `0 < w` and `0 ≤ y₁ < y₂`,
`ringModulus (cuspCollarAnnulus w y₁ y₂) = (y₂ - y₁) / w`. -/
theorem ringModulus_cuspCollarAnnulus {w y₁ y₂ : ℝ}
    (hw : 0 < w) (hy₁ : 0 ≤ y₁) (hy : y₁ < y₂) :
    ringModulus (cuspCollarAnnulus w y₁ y₂) = (y₂ - y₁) / w := by
  rw [cuspCollarAnnulus_eq_openAnnulusAt hw hy₁ y₂]
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hlt : Real.exp (-2 * Real.pi * y₂ / w) < Real.exp (-2 * Real.pi * y₁ / w) :=
    Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by nlinarith) hw)
  rw [ringModulus_openAnnulusAt 0 (Real.exp_pos _) hlt, ← Real.exp_sub, Real.log_exp]
  have hexp : -2 * Real.pi * y₁ / w - -2 * Real.pi * y₂ / w = 2 * Real.pi * ((y₂ - y₁) / w) := by
    ring
  rw [hexp]
  field_simp [Real.pi_ne_zero]

/-- Any nested cusp collar annulus `cuspCollarAnnulus w a b` inside `cuspCollarAnnulus w y₁ y₂`
(`0 < w`, `0 ≤ y₁ ≤ a < b ≤ y₂`) is an essential subannulus. -/
theorem isEssentialSubannulus_cuspCollarAnnulus {w y₁ a b y₂ : ℝ}
    (hw : 0 < w) (hy₁ : 0 ≤ y₁) (hya : y₁ ≤ a) (hab : a < b) (hby : b ≤ y₂) :
    IsEssentialSubannulus (cuspCollarAnnulus w a b) (cuspCollarAnnulus w y₁ y₂) := by
  rw [cuspCollarAnnulus_eq_openAnnulusAt hw (hy₁.trans hya) b,
    cuspCollarAnnulus_eq_openAnnulusAt hw hy₁ y₂]
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  exact isEssentialSubannulus_openAnnulusAt 0 (Real.exp_pos _)
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith) hw.le))
    (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by nlinarith) hw))
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith) hw.le))

/-- Splitting a horoball band at `y₂ ∈ (y₁, y₃)` gives disjoint cusp collar annuli whose ring
moduli add exactly. -/
theorem ringModulus_cuspCollarAnnulus_add {w y₁ y₂ y₃ : ℝ}
    (hw : 0 < w) (hy₁ : 0 ≤ y₁) (hy₁₂ : y₁ < y₂) (hy₂₃ : y₂ < y₃) :
    Disjoint (cuspCollarAnnulus w y₁ y₂) (cuspCollarAnnulus w y₂ y₃) ∧
      ringModulus (cuspCollarAnnulus w y₁ y₂) + ringModulus (cuspCollarAnnulus w y₂ y₃) =
        ringModulus (cuspCollarAnnulus w y₁ y₃) := by
  refine ⟨disjoint_cuspCollarAnnulus_of_le hw le_rfl, ?_⟩
  rw [ringModulus_cuspCollarAnnulus hw hy₁ hy₁₂,
    ringModulus_cuspCollarAnnulus hw (hy₁.trans hy₁₂.le) hy₂₃,
    ringModulus_cuspCollarAnnulus hw hy₁ (hy₁₂.trans hy₂₃)]
  ring

/-- **Grötzsch Superadditivity for Nested Horoball Bands**: for any finite family of pairwise
disjoint subintervals `(a i, b i) ⊆ (y₁, y₂)` (`0 < w`, `0 ≤ y₁`), the ring moduli of the
corresponding cusp collar annuli sum to at most `ringModulus (cuspCollarAnnulus w y₁ y₂)`. -/
theorem sum_ringModulus_subbands_le {ι : Type*} (I : Finset ι) {w y₁ y₂ : ℝ}
    (hw : 0 < w) (hy₁ : 0 ≤ y₁) (a b : ι → ℝ)
    (ha : ∀ i ∈ I, y₁ ≤ a i) (hab : ∀ i ∈ I, a i < b i) (hb : ∀ i ∈ I, b i ≤ y₂)
    (hdisj : (I : Set ι).PairwiseDisjoint fun i ↦ Set.Ioo (a i) (b i)) :
    ∑ i ∈ I, ringModulus (cuspCollarAnnulus w (a i) (b i)) ≤
      ringModulus (cuspCollarAnnulus w y₁ y₂) := by
  rcases I.eq_empty_or_nonempty with rfl | _
  · simp [Complex.ringModulus_nonneg]
  refine sum_ringModulus_le I (fun i hi j hj hij ↦ ?_) fun i hi ↦
    isEssentialSubannulus_cuspCollarAnnulus hw hy₁ (ha i hi) (hab i hi) (hb i hi)
  exact disjoint_cuspCollarAnnulus_of_disjoint_Ioo hw (hdisj hi hj hij)

/-- **Schottky Equivalence between Cusp Collar Annuli and Concentric Annuli**: for `0 < w`,
`0 ≤ y₁ < y₂`, and `0 < r₁ < r₂`, `cuspCollarAnnulus w y₁ y₂` is biholomorphically equivalent to
`openAnnulusAt c r₁ r₂` if and only if `(y₂ - y₁) / w = (2 * Real.pi)⁻¹ * Real.log (r₂ / r₁)`. -/
theorem cuspCollar_isBiholomorphicEquiv_openAnnulusAt_iff {w y₁ y₂ : ℝ} {c : ℂ}
    {r₁ r₂ : ℝ} (hw : 0 < w) (hy₁ : 0 ≤ y₁) (hy : y₁ < y₂) (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    IsBiholomorphicEquiv (cuspCollarAnnulus w y₁ y₂) (openAnnulusAt c r₁ r₂) ↔
      (y₂ - y₁) / w = (2 * Real.pi)⁻¹ * Real.log (r₂ / r₁) := by
  rw [cuspCollarAnnulus_eq_openAnnulusAt hw hy₁ y₂]
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hlt : Real.exp (-2 * Real.pi * y₂ / w) < Real.exp (-2 * Real.pi * y₁ / w) :=
    Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by nlinarith) hw)
  rw [isBiholomorphicEquiv_openAnnulusAt_iff (Real.exp_pos _) hlt hr₁ hr]
  have hratio : Real.exp (-2 * Real.pi * y₁ / w) / Real.exp (-2 * Real.pi * y₂ / w) =
      Real.exp (2 * Real.pi * ((y₂ - y₁) / w)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hratio]
  constructor
  · intro heq
    rw [← heq, Real.log_exp]
    field_simp [Real.pi_ne_zero]
  · intro heq
    have hlog : 2 * Real.pi * ((y₂ - y₁) / w) = Real.log (r₂ / r₁) := by
      rw [heq]
      field_simp [Real.pi_ne_zero]
    rw [hlog, Real.exp_log (div_pos (hr₁.trans hr) hr₁)]

private lemma exists_exp_neg_two_pi_eq {s₁ s₂ : ℝ} {u : ℂ}
    (hu₁ : Real.exp (-(2 * Real.pi) * s₂) < ‖u‖)
    (hu₂ : ‖u‖ < Real.exp (-(2 * Real.pi) * s₁)) :
    ∃ z : ℂ, z.re ∈ Set.Ioo s₁ s₂ ∧ Complex.exp (-(2 * (Real.pi : ℂ)) * z) = u := by
  have hu0 : u ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans hu₁)
  let z : ℂ := -((2 * Real.pi : ℝ) : ℂ)⁻¹ * Complex.log u
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  refine ⟨z, ?_, ?_⟩
  · have hre : z.re = -Real.log ‖u‖ / (2 * Real.pi) := by
      dsimp [z]
      simp [Complex.log_re, div_eq_inv_mul]
    rw [hre]
    have h1 : -(2 * Real.pi) * s₂ < Real.log ‖u‖ := by
      rw [← Real.log_exp (-(2 * Real.pi) * s₂)]
      exact Real.log_lt_log (Real.exp_pos _) hu₁
    have h2 : Real.log ‖u‖ < -(2 * Real.pi) * s₁ := by
      rw [← Real.log_exp (-(2 * Real.pi) * s₁)]
      exact Real.log_lt_log (norm_pos_iff.mpr hu0) hu₂
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hpi]; linarith
    · rw [div_lt_iff₀ hpi]; linarith
  · have hpiC : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi.ne'
    have hexp : -(2 * (Real.pi : ℂ)) * z = Complex.log u := by
      dsimp [z]
      push_cast
      field_simp [hpiC]
    rw [hexp, Complex.exp_log hu0]

/-- Explicit identification of the image of a vertical strip `{z : ℂ | z.re ∈ Set.Ioo s₁ s₂}`
under `Puncture.cylindricalEndLift q` as a concentric open annulus. -/
theorem image_cylindricalEndLift_eq_openAnnulusAt (q : Puncture) (s₁ s₂ : ℝ) :
    (fun z ↦ Puncture.cylindricalEndLift q z) '' {z : ℂ | z.re ∈ Set.Ioo s₁ s₂} =
      match q with
      | .zero => openAnnulusAt 0 (Real.exp (-(2 * Real.pi) * s₂) / 2)
          (Real.exp (-(2 * Real.pi) * s₁) / 2)
      | .one => openAnnulusAt 1 (Real.exp (-(2 * Real.pi) * s₂) / 2)
          (Real.exp (-(2 * Real.pi) * s₁) / 2)
      | .inf => openAnnulusAt 0 (2 * Real.exp (-(2 * Real.pi) * s₂))
          (2 * Real.exp (-(2 * Real.pi) * s₁)) := by
  ext w
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Ioo]
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hre_mul : ∀ z : ℂ, (-(2 * (Real.pi : ℂ)) * z).re = -(2 * Real.pi) * z.re :=
    fun z ↦ by simp [Complex.mul_re]
  cases q with
  | zero =>
    rw [mem_openAnnulusAt, sub_zero]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, hz, rfl⟩
      rw [Puncture.cylindricalEndLift_zero, norm_div, Complex.norm_ofNat, Complex.norm_exp, hre_mul]
      exact ⟨div_lt_div_of_pos_right (Real.exp_lt_exp.mpr (by nlinarith [hz.2])) two_pos,
        div_lt_div_of_pos_right (Real.exp_lt_exp.mpr (by nlinarith [hz.1])) two_pos⟩
    · rintro ⟨hw₁, hw₂⟩
      obtain ⟨z, hz, hzeq⟩ := exists_exp_neg_two_pi_eq (s₁ := s₁) (s₂ := s₂) (u := 2 * w)
        (by rw [norm_mul, Complex.norm_ofNat]; linarith)
        (by rw [norm_mul, Complex.norm_ofNat]; linarith)
      exact ⟨z, hz, by rw [Puncture.cylindricalEndLift_zero]; dsimp only; rw [hzeq]; ring⟩
  | one =>
    rw [mem_openAnnulusAt]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, hz, rfl⟩
      rw [Puncture.cylindricalEndLift_one]
      dsimp only
      have hsub : (1 - Complex.exp (-(2 * (Real.pi : ℂ)) * z) / 2) - 1 =
          -(Complex.exp (-(2 * (Real.pi : ℂ)) * z) / 2) := by ring
      rw [hsub, norm_neg, norm_div, Complex.norm_ofNat, Complex.norm_exp, hre_mul]
      exact ⟨div_lt_div_of_pos_right (Real.exp_lt_exp.mpr (by nlinarith [hz.2])) two_pos,
        div_lt_div_of_pos_right (Real.exp_lt_exp.mpr (by nlinarith [hz.1])) two_pos⟩
    · rintro ⟨hw₁, hw₂⟩
      obtain ⟨z, hz, hzeq⟩ := exists_exp_neg_two_pi_eq (s₁ := s₁) (s₂ := s₂) (u := 2 * (1 - w))
        (by rw [norm_mul, Complex.norm_ofNat, norm_sub_rev]; linarith)
        (by rw [norm_mul, Complex.norm_ofNat, norm_sub_rev]; linarith)
      exact ⟨z, hz, by rw [Puncture.cylindricalEndLift_one]; dsimp only; rw [hzeq]; ring⟩
  | inf =>
    rw [mem_openAnnulusAt, sub_zero]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, hz, rfl⟩
      rw [Puncture.cylindricalEndLift_inf, norm_mul, Complex.norm_ofNat, Complex.norm_exp, hre_mul]
      exact ⟨mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith [hz.2])) two_pos,
        mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith [hz.1])) two_pos⟩
    · rintro ⟨hw₁, hw₂⟩
      obtain ⟨z, hz, hzeq⟩ := exists_exp_neg_two_pi_eq (s₁ := s₁) (s₂ := s₂) (u := w / 2)
        (by rw [norm_div, Complex.norm_ofNat]; linarith)
        (by rw [norm_div, Complex.norm_ofNat]; linarith)
      exact ⟨z, hz, by rw [Puncture.cylindricalEndLift_inf]; dsimp only; rw [hzeq]; ring⟩

/-- **Schottky Equivalence between Cusp Collar Annuli and Cylindrical-End Lift Collars**:
for `0 < w`, `0 ≤ y₁ < y₂`, and `s₁ < s₂`, `cuspCollarAnnulus w y₁ y₂` is biholomorphically
equivalent to `(fun z ↦ Puncture.cylindricalEndLift q z) '' {z : ℂ | z.re ∈ Set.Ioo s₁ s₂}`
if and only if `(y₂ - y₁) / w = s₂ - s₁`. -/
theorem cuspCollar_isBiholomorphicEquiv_cylindricalEndLift_iff (q : Puncture)
    {w y₁ y₂ s₁ s₂ : ℝ} (hw : 0 < w) (hy₁ : 0 ≤ y₁) (hy : y₁ < y₂) (hs : s₁ < s₂) :
    IsBiholomorphicEquiv (cuspCollarAnnulus w y₁ y₂)
        ((fun z ↦ Puncture.cylindricalEndLift q z) '' {z : ℂ | z.re ∈ Set.Ioo s₁ s₂}) ↔
      (y₂ - y₁) / w = s₂ - s₁ := by
  rw [image_cylindricalEndLift_eq_openAnnulusAt q s₁ s₂]
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hlt : Real.exp (-(2 * Real.pi) * s₂) < Real.exp (-(2 * Real.pi) * s₁) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have hlog : (2 * Real.pi)⁻¹ *
      Real.log (Real.exp (-(2 * Real.pi) * s₁) / Real.exp (-(2 * Real.pi) * s₂)) = s₂ - s₁ := by
    rw [← Real.exp_sub, Real.log_exp]
    have hsub : -(2 * Real.pi) * s₁ - -(2 * Real.pi) * s₂ = 2 * Real.pi * (s₂ - s₁) := by ring
    rw [hsub]
    field_simp [Real.pi_ne_zero]
  cases q with
  | zero =>
    rw [cuspCollar_isBiholomorphicEquiv_openAnnulusAt_iff hw hy₁ hy (by positivity)
      (div_lt_div_of_pos_right hlt two_pos), div_div_div_cancel_right₀ two_ne_zero, hlog]
  | one =>
    rw [cuspCollar_isBiholomorphicEquiv_openAnnulusAt_iff hw hy₁ hy (by positivity)
      (div_lt_div_of_pos_right hlt two_pos), div_div_div_cancel_right₀ two_ne_zero, hlog]
  | inf =>
    rw [cuspCollar_isBiholomorphicEquiv_openAnnulusAt_iff hw hy₁ hy (by positivity)
      (mul_lt_mul_of_pos_left hlt two_pos), mul_div_mul_left _ _ two_ne_zero, hlog]

/-- **Parabolic-Cusp Horoball Band and Conformal Collar Annulus Compatibility**:
given a convex polygon `P` with side pairing `σ`, an ideal vertex `P.vertex j = .inr ξ` whose
cycle transformation `σ.cycleMap j` is parabolic, and `g : PSL(2, ℝ)` moving `ξ` to `∞`, there
exist a translation width `w > 0` and cusp height threshold `A > 0` such that:
1. `g * σ.cycleMap j * g⁻¹ = upperRightHom w`,
2. `cuspQuotientExp w` is invariant under `(g * σ.cycleMap j * g⁻¹) ^ k` on `ℍ` (and equivalently
   under `σ.cycleMap j ^ k` in the `g`-coordinate),
3. every horoball band `horoballBand y₁ y₂` with `A ≤ y₁` is covered by the `g`-moved cycle
   translates of `P.carrier`, and
4. every truncated band `A ≤ y₁ < y₂` projects to a conformal annulus `cuspCollarAnnulus w y₁ y₂`
   of exact ring modulus `(y₂ - y₁) / w`. -/
theorem parabolicCusp_collarAnnulus_compatible {n : ℕ} [NeZero n]
    (P : ConvexPolygon n) (σ : P.SidePairing) {j : Fin n} {ξ : OnePoint ℝ}
    (hj : P.vertex j = .inr ξ) (hpar : IsParabolic (σ.cycleMap j))
    {g : PSL(2, ℝ)} (hg : g • ξ = ∞) :
    ∃ w A : ℝ, 0 < w ∧ 0 < A ∧
      g * σ.cycleMap j * g⁻¹ = upperRightHom w ∧
      (∀ (k : ℤ) (z : ℍ),
        cuspQuotientExp w ((((g * σ.cycleMap j * g⁻¹) ^ k • z : ℍ) : ℂ)) =
          cuspQuotientExp w (z : ℂ)) ∧
      (∀ (k : ℤ) (z : ℍ),
        cuspQuotientExp w (((g • (σ.cycleMap j ^ k • z) : ℍ) : ℂ)) =
          cuspQuotientExp w (((g • z : ℍ) : ℂ))) ∧
      (∀ y₁ y₂ : ℝ, A ≤ y₁ →
        horoballBand y₁ y₂ ⊆
          g • ⋃ k : ℤ, ⋃ m ∈ Finset.range (σ.cycleLength j),
            (σ.cycleMap j ^ k * (σ.partialCycleMap j m)⁻¹) • P.carrier) ∧
      (∀ y₁ y₂ : ℝ, A ≤ y₁ → y₁ < y₂ →
        IsConformalAnnulus (cuspCollarAnnulus w y₁ y₂) ∧
          ringModulus (cuspCollarAnnulus w y₁ y₂) = (y₂ - y₁) / w) := by
  obtain ⟨w, hw, hconj⟩ := σ.exists_pos_conj_cycleMap_eq_upperRightHom hj hpar hg
  obtain ⟨A₀, hcov⟩ := σ.exists_setOf_lt_im_smul_subset_iUnion_smul_carrier hj hpar hg
  refine ⟨w, max A₀ 1, hw, zero_lt_one.trans_le (le_max_right A₀ 1), hconj, ?_, ?_, ?_, ?_⟩
  · intro k z; rw [hconj]; exact cuspQuotientExp_upperRightHom_zpow_smul w k z
  · intro k z
    have hpow : (g * σ.cycleMap j * g⁻¹) ^ k = g * σ.cycleMap j ^ k * g⁻¹ := by
      rw [← MulAut.conj_apply g (σ.cycleMap j), ← map_zpow (MulAut.conj g), MulAut.conj_apply]
    have hact : g • (σ.cycleMap j ^ k • z) = (g * σ.cycleMap j * g⁻¹) ^ k • (g • z) := by
      rw [hpow, mul_smul, mul_smul, inv_smul_smul]
    rw [hact, hconj]
    exact cuspQuotientExp_upperRightHom_zpow_smul w k (g • z)
  · intro y₁ y₂ hy₁ u hu
    have hu_im : A₀ < (g • (g⁻¹ • u)).im := by
      rw [smul_inv_smul]
      exact (le_trans (le_max_left A₀ 1) hy₁).trans_lt hu.1
    exact ⟨g⁻¹ • u, hcov hu_im, smul_inv_smul g u⟩
  · intro y₁ y₂ hy₁ hy₁₂
    have hy₁_nonneg : 0 ≤ y₁ := zero_le_one.trans ((le_max_right A₀ 1).trans hy₁)
    exact ⟨isConformalAnnulus_cuspCollarAnnulus hw hy₁_nonneg hy₁₂,
      ringModulus_cuspCollarAnnulus hw hy₁_nonneg hy₁₂⟩

/-- Under Poincaré's finite-angle and parabolic-cusp hypotheses, distinct elements of the subgroup
generated by `σ.map` map `interior P.carrier` into pairwise disjoint open sets (via
`HorodiscChart`). -/
theorem parabolicCusp_poincare_disjoint_interiors {n : ℕ} [NeZero n]
    {P : ConvexPolygon n} (σ : P.SidePairing)
    (hcyc : ∀ j (z : ℍ), P.vertex j = .inl z →
      (orderOf (σ.cycleMap j) : ℝ) * σ.cycleAngleSum j = 2 * Real.pi)
    (hpar : ∀ j ξ, P.vertex j = .inr ξ → IsParabolic (σ.cycleMap j))
    (γ : Subgroup.closure (Set.range σ.map)) (hγ : γ ≠ 1) :
    Disjoint ((γ : PSL(2, ℝ)) • interior P.carrier) (interior P.carrier) :=
  σ.disjoint_smul_interior_carrier_of_isParabolic hcyc hpar γ hγ

end HoroballBandsAndCollars

/-! ### Section 5: Non-Vacuity and Degenerate Sharpness Witnesses -/

section WitnessesAndSharpness

/-- The ideal hyperbolic triangle with vertices `-1`, `1`, and `∞`. -/
private def witnessIdealTriangle : ConvexPolygon 3 :=
  ConvexPolygon.triangleInfty
    (p := .inr ((-1 : ℝ) : OnePoint ℝ)) (q := .inr ((1 : ℝ) : OnePoint ℝ))
    (fun h ↦ OnePoint.coe_ne_infty (-1 : ℝ) (Sum.inr_injective h))
    (fun h ↦ OnePoint.coe_ne_infty (1 : ℝ) (Sum.inr_injective h))
    (by simp [toComplex_inr_coe])

private lemma witnessIdealTriangle_h₀ : witnessIdealTriangle.interiorAngle 0 < Real.pi / 2 := by
  rw [witnessIdealTriangle.interiorAngle_eq_zero_of_vertex_eq_inr (ξ := (-1 : ℝ))
    (by simp [witnessIdealTriangle, vertex_triangleInfty])]
  positivity

private lemma witnessIdealTriangle_h₁ : witnessIdealTriangle.interiorAngle 1 < Real.pi / 2 := by
  rw [witnessIdealTriangle.interiorAngle_eq_zero_of_vertex_eq_inr (ξ := (1 : ℝ))
    (by simp [witnessIdealTriangle, vertex_triangleInfty])]
  positivity

/-- The doubled ideal quadrilateral (`ConvexPolygon 4`) obtained by reflecting
`witnessIdealTriangle` across side `0`, having ideal vertex `∞` at index `3`. -/
private def witnessIdealQuad : ConvexPolygon 4 :=
  witnessIdealTriangle.doubleTriangle witnessIdealTriangle_h₀ witnessIdealTriangle_h₁

/-- The Poincaré side pairing on `witnessIdealQuad` from `doubleTriangleSidePairing`. -/
private def witnessIdealQuadSidePairing : witnessIdealQuad.SidePairing :=
  witnessIdealTriangle.doubleTriangleSidePairing witnessIdealTriangle_h₀ witnessIdealTriangle_h₁

/-- **Non-Vacuity Witness**: the doubled ideal quadrilateral `witnessIdealQuad` has ideal vertex
`∞` at index `3`, its side pairing `witnessIdealQuadSidePairing` exhibits the nontrivial orbit
partition `1 + 1 + 2 = 4` (`cycleRepresentatives = {0, 1, 2}`), its cycle transformation at `3` is
parabolic and compatible with parabolic-cusp horoball collars, and `cuspCollarAnnulus 1 1 2` is a
conformal annulus with `ringModulus (cuspCollarAnnulus 1 1 2) = 1`. -/
private theorem idealQuad_cuspCollar_nonvacuity_witness :
    witnessIdealQuad.vertex 3 = .inr ∞ ∧
      witnessIdealQuadSidePairing.cycleRepresentatives = {0, 1, 2} ∧
      witnessIdealQuadSidePairing.cycleLength 0 = 1 ∧
      witnessIdealQuadSidePairing.cycleLength 2 = 1 ∧
      witnessIdealQuadSidePairing.cycleLength 1 = 2 ∧
      witnessIdealQuadSidePairing.cycleLength 3 = 2 ∧
      ∑ r ∈ witnessIdealQuadSidePairing.cycleRepresentatives,
        witnessIdealQuadSidePairing.cycleLength r = 4 ∧
      IsParabolic (witnessIdealQuadSidePairing.cycleMap 3) ∧
      IsConformalAnnulus (cuspCollarAnnulus 1 1 2) ∧
      cuspCollarAnnulus 1 1 2 =
        openAnnulusAt 0 (Real.exp (-4 * Real.pi)) (Real.exp (-2 * Real.pi)) ∧
      ringModulus (cuspCollarAnnulus 1 1 2) = 1 ∧
      (∃ w A : ℝ, 0 < w ∧ 0 < A ∧
        witnessIdealQuadSidePairing.cycleMap 3 = upperRightHom w ∧
        ∀ y₁ y₂ : ℝ, A ≤ y₁ → y₁ < y₂ →
          IsConformalAnnulus (cuspCollarAnnulus w y₁ y₂) ∧
            ringModulus (cuspCollarAnnulus w y₁ y₂) = (y₂ - y₁) / w) := by
  have hv3 : witnessIdealQuad.vertex 3 = .inr ∞ := by
    simp [witnessIdealQuad, doubleTriangle_vertex, witnessIdealTriangle, vertex_triangleInfty]
  have hnext : witnessIdealQuadSidePairing.next = Equiv.swap 1 3 := doubleTriangleSidePairing_next
  have hreps : witnessIdealQuadSidePairing.cycleRepresentatives = {0, 1, 2} := by
    ext i
    simp only [SidePairing.mem_cycleRepresentatives, Finset.mem_insert, Finset.mem_singleton]
    fin_cases i
    · simp
    · simp only [Fin.reduceFinMk, one_ne_zero, false_or, true_or, iff_true]
      intro j hj
      rw [SidePairing.mem_cycle_iff_sameCycle, hnext] at hj
      fin_cases j <;> first | exact absurd hj (by decide) | exact le_rfl | decide
    · simp only [Fin.reduceFinMk, Fin.isValue, or_true, iff_true]
      intro j hj
      rw [SidePairing.mem_cycle_iff_sameCycle, hnext] at hj
      fin_cases j <;> first | exact absurd hj (by decide) | exact le_rfl
    · refine ⟨fun h ↦ ?_, fun h ↦ by simp at h⟩
      have h31 : (1 : Fin 4) ∈ witnessIdealQuadSidePairing.cycle 3 := by
        rw [SidePairing.mem_cycle_iff_sameCycle, hnext]; decide
      exact absurd (h 1 h31) (by decide)
  have hl0 : witnessIdealQuadSidePairing.cycleLength 0 = 1 :=
    doubleTriangleSidePairing_cycleLength_zero
  have hl2 : witnessIdealQuadSidePairing.cycleLength 2 = 1 :=
    doubleTriangleSidePairing_cycleLength_two
  have hl1 : witnessIdealQuadSidePairing.cycleLength 1 = 2 :=
    doubleTriangleSidePairing_cycleLength_one
  have hl3 : witnessIdealQuadSidePairing.cycleLength 3 = 2 :=
    doubleTriangleSidePairing_cycleLength_three
  have hsum : ∑ r ∈ witnessIdealQuadSidePairing.cycleRepresentatives,
      witnessIdealQuadSidePairing.cycleLength r = 4 := by
    rw [hreps]; simp [hl0, hl1, hl2]
  have hpar : IsParabolic (witnessIdealQuadSidePairing.cycleMap 3) :=
    isParabolic_doubleTriangleSidePairing_cycleMap 3 ∞ hv3
  obtain ⟨w, A, hw, hA, hconj, _, _, _, hcol⟩ := parabolicCusp_collarAnnulus_compatible
    witnessIdealQuad witnessIdealQuadSidePairing hv3 hpar (g := 1) (one_smul _ _)
  rw [one_mul, inv_one, mul_one] at hconj
  refine ⟨hv3, hreps, hl0, hl2, hl1, hl3, hsum, hpar,
    isConformalAnnulus_cuspCollarAnnulus one_pos zero_le_one one_lt_two, ?_, ?_,
    w, A, hw, hA, hconj, hcol⟩
  · rw [cuspCollarAnnulus_eq_openAnnulusAt one_pos zero_le_one 2]; congr 1 <;> ring_nf
  · rw [ringModulus_cuspCollarAnnulus one_pos zero_le_one one_lt_two]; norm_num

/-- **Degenerate Sharpness Lemma (Height Collapse)**: when `y₂ ≤ y₁`, both `horoballBand y₁ y₂`
and `cuspCollarAnnulus w y₁ y₂` are empty, `cuspCollarAnnulus w y₁ y₂` is not a conformal annulus,
and its ring modulus vanishes. -/
theorem cuspCollarAnnulus_degenerate_of_le (w : ℝ) {y₁ y₂ : ℝ} (h : y₂ ≤ y₁) :
    horoballBand y₁ y₂ = ∅ ∧
      cuspCollarAnnulus w y₁ y₂ = ∅ ∧
      ¬ IsConformalAnnulus (cuspCollarAnnulus w y₁ y₂) ∧
      ringModulus (cuspCollarAnnulus w y₁ y₂) = 0 := by
  have hband : horoballBand y₁ y₂ = ∅ := horoballBand_eq_empty_of_le h
  have hcol : cuspCollarAnnulus w y₁ y₂ = ∅ := by
    rw [cuspCollarAnnulus_def, hband, Set.image_empty]
  have hnot : ¬ IsConformalAnnulus (cuspCollarAnnulus w y₁ y₂) := by
    intro hA
    obtain ⟨ζ, hζ⟩ := hA.nonempty
    rw [hcol] at hζ
    exact Set.notMem_empty ζ hζ
  exact ⟨hband, hcol, hnot, ringModulus_of_not_isConformalAnnulus hnot⟩

/-- **Degenerate Sharpness Lemma (Zero Period)**: when `w = 0` and `0 ≤ y₁ < y₂`,
`cuspCollarAnnulus 0 y₁ y₂ = {1}`, which is not open and therefore neither a conformal annulus nor
of positive ring modulus. -/
theorem cuspCollarAnnulus_degenerate_of_width_zero {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hy : y₁ < y₂) :
    cuspCollarAnnulus 0 y₁ y₂ = {1} ∧
      ¬ IsConformalAnnulus (cuspCollarAnnulus 0 y₁ y₂) ∧
      ringModulus (cuspCollarAnnulus 0 y₁ y₂) = 0 := by
  have hcol : cuspCollarAnnulus 0 y₁ y₂ = {1} := by
    ext ζ
    rw [mem_cuspCollarAnnulus, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, _, _, rfl⟩
      simp [cuspQuotientExp_def]
    · rintro rfl
      set y : ℝ := (y₁ + y₂) / 2
      have hy_pos : 0 < y := by dsimp [y]; linarith
      refine ⟨⟨y * Complex.I, by simpa using hy_pos⟩,
        by simp [y]; linarith, by simp [y]; linarith, ?_⟩
      simp [cuspQuotientExp_def]
  have hnot : ¬ IsConformalAnnulus (cuspCollarAnnulus 0 y₁ y₂) := by
    intro hA
    have ho : IsOpen ({1} : Set ℂ) := hcol ▸ hA.isOpen
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho 1 rfl
    have hmem : (1 + ((ε / 2 : ℝ) : ℂ)) ∈ ball (1 : ℂ) ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    have hne : (1 + ((ε / 2 : ℝ) : ℂ)) ≠ 1 := by
      intro heq
      have : ((ε / 2 : ℝ) : ℂ) = 0 := by linear_combination heq
      exact (half_pos hε).ne' (Complex.ofReal_eq_zero.mp this)
    exact hne (Set.mem_singleton_iff.mp (hball hmem))
  exact ⟨hcol, hnot, ringModulus_of_not_isConformalAnnulus hnot⟩

end WitnessesAndSharpness

end PaperLib.Analysis.PolygonAnnulusHardyInterop
