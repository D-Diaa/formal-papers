/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import PaperLib.KnotTheory.Reidemeister.LinkPLIsotopy
public import PaperLib.KnotTheory.Reidemeister.PLAmbientIsotopy
public import PaperLib.KnotTheory.Reidemeister.PolygonalLink
public import PaperLib.KnotTheory.Reidemeister.PolygonalStability
public import PaperLib.KnotTheory.Reidemeister.PolygonalSubdivision

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.KnotTheory.Reidemeister.BoundarySubdivision
import PaperLib.KnotTheory.Reidemeister.DeltaMoveRealization
import PaperLib.KnotTheory.Reidemeister.PolygonalGeneralPosition
import PaperLib.Order.Interval.Subdivision
import PaperLib.Topology.PL.Algebra
import PaperLib.Topology.PL.Interval

/-!
# Equivalence of Piecewise-Linear Ambient Isotopy and General-Position Δ-Moves

This module establishes the full bidirectional equivalence for `m`-component polygonal links in a
`3`-dimensional real normed affine space `P` (modeled on `V`) between slicewise piecewise-linear
ambient isotopy (`SlicePLAmbientIsotopic`), small-step piecewise-linear equivalence
(`SmallStepPLIsoEquiv`), component-preserving `Δ`-equivalence (`DeltaEquiv`), and—for links in
vertex general position—general-position `Δ`-equivalence (`GeneralPositionDeltaEquiv`).

## Main definitions

* `PaperLib.KnotTheory.PolygonalLink.subdivideForPL`: refines a polygonal link at the affine
  subdivision breakpoints of a piecewise-linear homeomorphism along every edge.
* `PaperLib.KnotTheory.PolygonalLink.mapPL`: maps a subdivided polygonal link under a
  piecewise-linear homeomorphism.

## Main results

* `PaperLib.KnotTheory.PolygonalLink.boundary_subdivideForPL`,
  `PaperLib.KnotTheory.PolygonalLink.support_subdivideForPL`,
  `PaperLib.KnotTheory.PolygonalLink.mapsBoundaryOriented_subdivideForPL`: boundary, support, and
  oriented-boundary preservation for `PolygonalLink.subdivideForPL`.
* `PaperLib.KnotTheory.PolygonalLink.boundary_mapPL`,
  `PaperLib.KnotTheory.PolygonalLink.support_mapPL`,
  `PaperLib.KnotTheory.PolygonalLink.mapsBoundaryOriented_mapPL`: image boundary, image support,
  and oriented-boundary preservation for `PolygonalLink.mapPL`.
* `PaperLib.KnotTheory.DeltaEquiv.of_subdivideForPL`: breakpoint subdivision preserves `DeltaEquiv`.
* `PaperLib.KnotTheory.DeltaEquiv.of_straightLineHomotopy`: straight-line vertex homotopies preserve
  `DeltaEquiv`.
* `PaperLib.KnotTheory.DeltaEquiv.of_smallStepPLHomeo`: a single small-step PL homeomorphism
  preserves `DeltaEquiv`.
* `PaperLib.KnotTheory.slicePLAmbientIsotopic_iff_deltaEquiv`,
  `PaperLib.KnotTheory.smallStepPLIsoEquiv_iff_deltaEquiv`,
  `PaperLib.KnotTheory.slicePLAmbientIsotopic_iff_generalPositionDeltaEquiv`.

## References

* K. Reidemeister, *Elementare Begründung der Knotentheorie*, Abh. Math. Sem. Univ. Hamburg 5
  (1927), 24–32.
* R. H. Crowell and R. H. Fox, *Introduction to Knot Theory*, Springer GTM 57 (1977), Chapter I.
* W. B. R. Lickorish, *An Introduction to Knot Theory*, GTM 175, Springer (1997), Chapter 1.
* G. Burde and H. Zieschang, *Knots*, 2nd ed., De Gruyter Stud. Math. 5 (2003), Chapter 1.
-/

public section

open Set Function Filter Topology Metric Module TauCeti KnotTheory
open scoped NNReal unitInterval

namespace PaperLib.KnotTheory

private lemma polygon_ext {P : Type*} {n : ℕ} {a b : Polygon P n}
    (h : ∀ i, a.vertices i = b.vertices i) : a = b := by
  cases a; cases b; congr 1; funext i; exact h i

private lemma simplePolygon_ext {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    {p q : SimplePolygon ℝ P} (hn : p.numVertices = q.numVertices)
    (hv : ∀ i : Fin p.numVertices,
      p.toPolygon.vertices i = q.toPolygon.vertices (Fin.cast hn i)) : p = q := by
  cases p; cases q; dsimp only at hn hv; subst hn; congr 1; exact polygon_ext hv

private lemma lineMap_vsub_right {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    {a b o : P} {t : ℝ} :
    AffineMap.lineMap a b t -ᵥ o = AffineMap.lineMap (a -ᵥ o) (b -ᵥ o) t := by
  rw [← vsub_add_vsub_cancel (AffineMap.lineMap a b t) a o, AffineMap.lineMap_vsub_left,
    AffineMap.lineMap_apply_module', vsub_sub_vsub_cancel_right]

private lemma lineMap_vadd_vsub {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    {u v : V} {o : P} {t : ℝ} :
    AffineMap.lineMap (u +ᵥ o) (v +ᵥ o) t -ᵥ o = AffineMap.lineMap u v t := by
  rw [lineMap_vsub_right, vadd_vsub, vadd_vsub]

section SubdivisionAndMapPL

variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private lemma isPiecewiseAffineOn_edgePath_vsub (p : SimplePolygon ℝ P) (o : P)
    {h : V → V} (hpl : IsPLOn h univ) (j : Fin p.numVertices) :
    IsPiecewiseAffineOn (fun t : ℝ ↦ h (p.toPolygon.edgePath ℝ j t -ᵥ o)) (Icc 0 1) := by
  rw [← isPLOn_Icc_iff_isPiecewiseAffineOn]
  let A : ℝ →ᴬ[ℝ] V :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight
      (p.toPolygon.vertices (finRotate _ j) -ᵥ p.toPolygon.vertices j)).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ ℝ (p.toPolygon.vertices j -ᵥ o)
  refine (hpl.comp (isPiecewiseAffineOn_continuousAffineMap A _).isPLOn (subset_univ _)).congr
    fun t _ ↦ congrArg h ?_
  change AffineMap.lineMap (p.toPolygon.vertices j)
    (p.toPolygon.vertices (finRotate _ j)) t -ᵥ o = _
  rw [← vsub_add_vsub_cancel (AffineMap.lineMap _ _ t) (p.toPolygon.vertices j) o,
    AffineMap.lineMap_vsub_left]; rfl

private noncomputable def edgeSubdivisionForPL (p : SimplePolygon ℝ P) (o : P)
    (h : V → V) (hpl : IsPLOn h univ) (j : Fin p.numVertices) :
    { N : ℕ // ∃ (s : Fin (N + 2) → ℝ) (A : Fin (N + 1) → (ℝ →ᴬ[ℝ] V)),
      Order.IsStrictIntervalSubdivision s 0 1 ∧
      ∀ r : Fin (N + 1), EqOn (fun t : ℝ ↦ h (p.toPolygon.edgePath ℝ j t -ᵥ o)) (A r)
        (Icc (s r.castSucc) (s r.succ)) } :=
  ⟨(IsPiecewiseAffineOn.exists_strictIntervalSubdivision_eqOn zero_lt_one
      (isPiecewiseAffineOn_edgePath_vsub p o hpl j)).choose,
    (IsPiecewiseAffineOn.exists_strictIntervalSubdivision_eqOn zero_lt_one
      (isPiecewiseAffineOn_edgePath_vsub p o hpl j)).choose_spec⟩

private noncomputable def subdivideSimplePolygonForPL (p : SimplePolygon ℝ P) (o : P)
    (h : V → V) (hpl : IsPLOn h univ) : SimplePolygon ℝ P :=
  SimplePolygon.subdivideEdges p (fun j ↦ (edgeSubdivisionForPL p o h hpl j).1)
    (fun j ↦ (edgeSubdivisionForPL p o h hpl j).2.choose)
    (fun j ↦ (edgeSubdivisionForPL p o h hpl j).2.choose_spec.choose_spec.1)

private lemma subdivideSimplePolygonForPL_boundary (p : SimplePolygon ℝ P) (o : P)
    (h : V → V) (hpl : IsPLOn h univ) :
    (subdivideSimplePolygonForPL p o h hpl).toPolygon.boundary ℝ = p.toPolygon.boundary ℝ :=
  SimplePolygon.boundary_subdivideEdges p _ _ _

private lemma subdivideSimplePolygonForPL_mapsBoundaryOriented (p : SimplePolygon ℝ P) (o : P)
    (h : V → V) (hpl : IsPLOn h univ) :
    MapsBoundaryOriented id p (subdivideSimplePolygonForPL p o h hpl) :=
  SimplePolygon.mapsBoundaryOriented_subdivideEdges p _ _ _

private lemma subdivideSimplePolygonForPL_edgeAffine (p : SimplePolygon ℝ P) (o : P)
    (h : V → V) (hpl : IsPLOn h univ)
    (k : Fin (subdivideSimplePolygonForPL p o h hpl).numVertices) :
    ∀ u ∈ Icc (0 : ℝ) 1,
      h (((subdivideSimplePolygonForPL p o h hpl).toPolygon.edgePath ℝ k u) -ᵥ o) +ᵥ o =
        AffineMap.lineMap
          (h (((subdivideSimplePolygonForPL p o h hpl).toPolygon.vertices k) -ᵥ o) +ᵥ o)
          (h (((subdivideSimplePolygonForPL p o h hpl).toPolygon.vertices
            (finRotate _ k)) -ᵥ o) +ᵥ o) u := by
  let N := fun j ↦ (edgeSubdivisionForPL p o h hpl j).1
  let s := fun j ↦ (edgeSubdivisionForPL p o h hpl j).2.choose
  let A := fun j ↦ (edgeSubdivisionForPL p o h hpl j).2.choose_spec.choose
  have hs : ∀ j, Order.IsStrictIntervalSubdivision (s j) 0 1 := fun j ↦
    (edgeSubdivisionForPL p o h hpl j).2.choose_spec.choose_spec.1
  have hA : ∀ j r, EqOn (fun t : ℝ ↦ h (p.toPolygon.edgePath ℝ j t -ᵥ o)) (A j r)
      (Icc (s j r.castSucc) (s j r.succ)) := fun j r ↦
    (edgeSubdivisionForPL p o h hpl j).2.choose_spec.choose_spec.2 r
  rcases SimplePolygon.edgePath_subdivideEdges_mem p N s hs k with ⟨j, r, hkj⟩
  intro u hu
  have hs_le : s j r.castSucc ≤ s j r.succ :=
    (Order.isStrictIntervalSubdivision_iff.mp (hs j)).1.monotone (Fin.castSucc_le_succ r)
  have hval : ∀ t ∈ Icc (0 : ℝ) 1,
      h (((subdivideSimplePolygonForPL p o h hpl).toPolygon.edgePath ℝ k t) -ᵥ o) =
        A j r (AffineMap.lineMap (s j r.castSucc) (s j r.succ) t) := fun t ht ↦ by
    dsimp only [subdivideSimplePolygonForPL]; rw [hkj t]; apply hA j r
    rw [AffineMap.lineMap_apply_module', smul_eq_mul]
    exact ⟨by nlinarith [hs_le, ht.1, ht.2], by nlinarith [hs_le, ht.1, ht.2]⟩
  have h0 : h (((subdivideSimplePolygonForPL p o h hpl).toPolygon.vertices k) -ᵥ o) =
      A j r (s j r.castSucc) := by
    have hp0 := hval 0 ⟨le_rfl, zero_le_one⟩; rw [AffineMap.lineMap_apply_zero] at hp0
    simpa [Polygon.edgePath] using hp0
  have h1 : h (((subdivideSimplePolygonForPL p o h hpl).toPolygon.vertices
        (finRotate _ k)) -ᵥ o) = A j r (s j r.succ) := by
    have hp1 := hval 1 ⟨zero_le_one, le_rfl⟩; rw [AffineMap.lineMap_apply_one] at hp1
    simpa [Polygon.edgePath] using hp1
  have hu' := hval u hu
  have hAff : A j r (AffineMap.lineMap (s j r.castSucc) (s j r.succ) u) =
      AffineMap.lineMap (A j r (s j r.castSucc)) (A j r (s j r.succ)) u :=
    AffineMap.apply_lineMap (A j r).toAffineMap _ _ u
  apply eq_of_vsub_eq_zero
  rw [← vsub_sub_vsub_cancel_right _ _ o, vadd_vsub, lineMap_vadd_vsub, hu', hAff, ← h0, ← h1,
    sub_self]

private def mapSimplePolygonOfEdgeAffine (p : SimplePolygon ℝ P) (f : P → P)
    (hf_inj : Function.Injective f)
    (haff : ∀ (k : Fin p.numVertices) (u : ℝ), u ∈ Icc (0 : ℝ) 1 →
      f (p.toPolygon.edgePath ℝ k u) =
        AffineMap.lineMap (f (p.toPolygon.vertices k))
          (f (p.toPolygon.vertices (finRotate _ k))) u) :
    SimplePolygon ℝ P where
  numVertices := p.numVertices
  toPolygon := ⟨fun i ↦ f (p.toPolygon.vertices i)⟩
  isSimple :=
    { hasNondegenerateEdges := fun i ↦ hf_inj.ne (p.isSimple.hasNondegenerateEdges i)
      eq_vertex_of_mem_edgeSet := fun i j y hij ⟨u₁, hu₁, hy₁⟩ ⟨u₂, hu₂, hy₂⟩ ↦ by
        have h1 : f (p.toPolygon.edgePath ℝ i u₁) = y := (haff i u₁ hu₁).trans hy₁
        have h2 : f (p.toPolygon.edgePath ℝ j u₂) = y := (haff j u₂ hu₂).trans hy₂
        rcases p.isSimple.eq_vertex_of_mem_edgeSet hij ⟨u₁, hu₁, rfl⟩
            ⟨u₂, hu₂, (hf_inj (h1.trans h2.symm)).symm⟩ with ⟨hrot, hv⟩ | ⟨hrot, hv⟩
        · exact Or.inl ⟨hrot, by rw [← h1]; exact congrArg f hv⟩
        · exact Or.inr ⟨hrot, by rw [← h1]; exact congrArg f hv⟩ }

private lemma mapSimplePolygonOfEdgeAffine_boundary (p : SimplePolygon ℝ P) (f : P → P)
    (hf_inj : Function.Injective f)
    (haff : ∀ (k : Fin p.numVertices) (u : ℝ), u ∈ Icc (0 : ℝ) 1 →
      f (p.toPolygon.edgePath ℝ k u) =
        AffineMap.lineMap (f (p.toPolygon.vertices k))
          (f (p.toPolygon.vertices (finRotate _ k))) u) :
    (mapSimplePolygonOfEdgeAffine p f hf_inj haff).toPolygon.boundary ℝ =
      f '' p.toPolygon.boundary ℝ := by
  ext y; rw [Polygon.mem_boundary_iff, mem_image]; constructor
  · rintro ⟨k, u, hu, rfl⟩
    exact ⟨p.toPolygon.edgePath ℝ k u, Polygon.mem_boundary_iff.mpr ⟨k, u, hu, rfl⟩, haff k u hu⟩
  · rintro ⟨x, hx, rfl⟩
    rcases Polygon.mem_boundary_iff.mp hx with ⟨k, u, hu, rfl⟩; exact ⟨k, u, hu, (haff k u hu).symm⟩

private lemma mapSimplePolygonOfEdgeAffine_mapsBoundaryOriented (p : SimplePolygon ℝ P) (f : P → P)
    (hf_inj : Function.Injective f)
    (haff : ∀ (k : Fin p.numVertices) (u : ℝ), u ∈ Icc (0 : ℝ) 1 →
      f (p.toPolygon.edgePath ℝ k u) =
        AffineMap.lineMap (f (p.toPolygon.vertices k))
          (f (p.toPolygon.vertices (finRotate _ k))) u) :
    MapsBoundaryOriented f p (mapSimplePolygonOfEdgeAffine p f hf_inj haff) := by
  have := p.neZero
  rw [mapsBoundaryOriented_iff]
  refine ⟨id, continuous_id, strictMono_id, fun _ ↦ rfl, fun t ↦ ?_⟩
  let k : ℤ := ⌊t⌋
  have ht : t ∈ Icc (k : ℝ) ((k : ℝ) + 1) := ⟨Int.floor_le t, (Int.lt_floor_add_one t).le⟩
  change f (p.toPolygon.boundaryParam t) =
    (mapSimplePolygonOfEdgeAffine p f hf_inj haff).toPolygon.boundaryParam t
  rw [Polygon.boundaryParam_eq_edgePath p.toPolygon k ht,
    Polygon.boundaryParam_eq_edgePath (mapSimplePolygonOfEdgeAffine p f hf_inj haff).toPolygon k ht]
  exact haff _ (t - k) ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩

/-- Refines an `m`-component polygonal link `K` by inserting the piecewise-affine subdivision
breakpoints of a piecewise-linear homeomorphism `h` (centered at `o`) along every edge. -/
noncomputable def PolygonalLink.subdivideForPL {m : ℕ} (K : PolygonalLink ℝ P m)
    (o : P) (h : V ≃ₜ V) (hpl : IsPLOn h univ) : PolygonalLink ℝ P m where
  component i := subdivideSimplePolygonForPL (K.component i) o h hpl
  pairwiseDisjoint_boundary _ _ hij := by
    dsimp only [Function.onFun]
    rw [subdivideSimplePolygonForPL_boundary, subdivideSimplePolygonForPL_boundary]
    exact K.pairwiseDisjoint_boundary hij

/-- `PolygonalLink.subdivideForPL` preserves each component's geometric boundary. -/
@[simp, grind =]
theorem PolygonalLink.boundary_subdivideForPL {m : ℕ} (K : PolygonalLink ℝ P m)
    (o : P) (h : V ≃ₜ V) (hpl : IsPLOn h univ) (i : Fin m) :
    ((PolygonalLink.subdivideForPL K o h hpl).component i).toPolygon.boundary ℝ =
      (K.component i).toPolygon.boundary ℝ :=
  subdivideSimplePolygonForPL_boundary (K.component i) o h hpl

/-- `PolygonalLink.subdivideForPL` preserves the geometric support of the polygonal link. -/
@[simp, grind =]
theorem PolygonalLink.support_subdivideForPL {m : ℕ} (K : PolygonalLink ℝ P m)
    (o : P) (h : V ≃ₜ V) (hpl : IsPLOn h univ) :
    (PolygonalLink.subdivideForPL K o h hpl).support = K.support := by
  simp [PolygonalLink.support_def]

/-- `id` maps each oriented component boundary of `K` onto that of
`PolygonalLink.subdivideForPL K o h hpl`. -/
theorem PolygonalLink.mapsBoundaryOriented_subdivideForPL {m : ℕ} (K : PolygonalLink ℝ P m)
    (o : P) (h : V ≃ₜ V) (hpl : IsPLOn h univ) (i : Fin m) :
    MapsBoundaryOriented id (K.component i)
      ((PolygonalLink.subdivideForPL K o h hpl).component i) :=
  subdivideSimplePolygonForPL_mapsBoundaryOriented (K.component i) o h hpl

omit [NormedSpace ℝ V] in
private lemma homeo_conj_inj (o : P) (h : V ≃ₜ V) :
    Function.Injective (fun x : P ↦ h (x -ᵥ o) +ᵥ o) := fun _ _ hxy ↦ by
  simpa using congrArg (fun z ↦ h.symm (z -ᵥ o) +ᵥ o) hxy

/-- Image of an `m`-component polygonal link `K` under a piecewise-linear homeomorphism `h`
centered at `o`, obtained by mapping the vertices of `PolygonalLink.subdivideForPL K o h hpl`. -/
noncomputable def PolygonalLink.mapPL {m : ℕ} (K : PolygonalLink ℝ P m)
    (o : P) (h : V ≃ₜ V) (hpl : IsPLOn h univ) : PolygonalLink ℝ P m where
  component i :=
    mapSimplePolygonOfEdgeAffine (subdivideSimplePolygonForPL (K.component i) o h hpl)
      (fun x ↦ h (x -ᵥ o) +ᵥ o) (homeo_conj_inj o h)
      (subdivideSimplePolygonForPL_edgeAffine (K.component i) o h hpl)
  pairwiseDisjoint_boundary _ _ hij := by
    dsimp only [Function.onFun]
    rw [mapSimplePolygonOfEdgeAffine_boundary, mapSimplePolygonOfEdgeAffine_boundary,
      subdivideSimplePolygonForPL_boundary, subdivideSimplePolygonForPL_boundary]
    exact (Set.disjoint_image_iff (homeo_conj_inj o h)).mpr (K.pairwiseDisjoint_boundary hij)

/-- The geometric boundary of `(PolygonalLink.mapPL K o h hpl).component i` is the image of the
boundary of `K.component i` under `x ↦ h (x -ᵥ o) +ᵥ o`. -/
@[simp, grind =]
theorem PolygonalLink.boundary_mapPL {m : ℕ} (K : PolygonalLink ℝ P m)
    (o : P) (h : V ≃ₜ V) (hpl : IsPLOn h univ) (i : Fin m) :
    ((PolygonalLink.mapPL K o h hpl).component i).toPolygon.boundary ℝ =
      (fun x : P ↦ h (x -ᵥ o) +ᵥ o) '' (K.component i).toPolygon.boundary ℝ := by
  dsimp only [PolygonalLink.mapPL]
  exact (mapSimplePolygonOfEdgeAffine_boundary _ _ _ _).trans
    (by rw [subdivideSimplePolygonForPL_boundary])

/-- The geometric support of `PolygonalLink.mapPL K o h hpl` is the image of `K.support` under
`x ↦ h (x -ᵥ o) +ᵥ o`. -/
@[simp, grind =]
theorem PolygonalLink.support_mapPL {m : ℕ} (K : PolygonalLink ℝ P m)
    (o : P) (h : V ≃ₜ V) (hpl : IsPLOn h univ) :
    (PolygonalLink.mapPL K o h hpl).support = (fun x : P ↦ h (x -ᵥ o) +ᵥ o) '' K.support := by
  simp [PolygonalLink.support_def, Set.image_iUnion]

/-- `x ↦ h (x -ᵥ o) +ᵥ o` maps each oriented component boundary of `K` onto that of
`PolygonalLink.mapPL K o h hpl`. -/
theorem PolygonalLink.mapsBoundaryOriented_mapPL {m : ℕ} (K : PolygonalLink ℝ P m) (o : P)
    (h : V ≃ₜ V) (hpl : IsPLOn h univ) (i : Fin m) :
    MapsBoundaryOriented (fun x ↦ h (x -ᵥ o) +ᵥ o) (K.component i)
      ((PolygonalLink.mapPL K o h hpl).component i) :=
  (subdivideSimplePolygonForPL_mapsBoundaryOriented (K.component i) o h hpl).trans
    (mapSimplePolygonOfEdgeAffine_mapsBoundaryOriented _ (fun x ↦ h (x -ᵥ o) +ᵥ o)
      (homeo_conj_inj o h) (subdivideSimplePolygonForPL_edgeAffine (K.component i) o h hpl))

/-- Breakpoint subdivision for a piecewise-linear homeomorphism preserves `DeltaEquiv`. -/
theorem DeltaEquiv.of_subdivideForPL {m : ℕ} (hV : 2 ≤ Module.finrank ℝ V)
    (K : PolygonalLink ℝ P m) (o : P) (h : V ≃ₜ V) (hpl : IsPLOn h univ) :
    DeltaEquiv K (PolygonalLink.subdivideForPL K o h hpl) :=
  DeltaEquiv.of_mapsBoundaryOriented_id hV
    (PolygonalLink.mapsBoundaryOriented_subdivideForPL K o h hpl)

end SubdivisionAndMapPL

section StraightLineAndSmallStep

variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] in
private lemma exists_delta_of_pos_cover (r : I → ℝ) (hr : ∀ t, 0 < r t) :
    ∃ δ > 0, ∀ a b : I, dist (a : ℝ) (b : ℝ) < δ →
      ∃ t₀ : I, dist (a : ℝ) (t₀ : ℝ) < r t₀ ∧ dist (b : ℝ) (t₀ : ℝ) < r t₀ := by
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : I ↦ Metric.ball (t : ℝ) (r t / 2)) (fun _ ↦ Metric.isOpen_ball)
    fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr ⟨x, hx⟩))⟩
  have hs_ne : s.Nonempty := by
    obtain ⟨t, ht, _⟩ := Set.mem_iUnion₂.mp (hs (left_mem_Icc.mpr zero_le_one)); exact ⟨t, ht⟩
  let δ := s.inf' hs_ne fun t ↦ r t / 2
  refine ⟨δ, (Finset.lt_inf'_iff hs_ne).mpr fun t _ ↦ half_pos (hr t), fun a b hab ↦ ?_⟩
  obtain ⟨t₀, ht₀, ha⟩ := Set.mem_iUnion₂.mp (hs a.2)
  have ha' : dist (a : ℝ) (t₀ : ℝ) < r t₀ / 2 := Metric.mem_ball.mp ha
  refine ⟨t₀, ha'.trans_le (half_le_self (hr t₀).le), ?_⟩
  calc dist (b : ℝ) (t₀ : ℝ) ≤ dist (a : ℝ) (b : ℝ) + dist (a : ℝ) (t₀ : ℝ) :=
        dist_comm (a : ℝ) (b : ℝ) ▸ dist_triangle (b : ℝ) (a : ℝ) (t₀ : ℝ)
    _ < δ + r t₀ / 2 := add_lt_add hab ha'
    _ ≤ r t₀ / 2 + r t₀ / 2 := add_le_add_left (Finset.inf'_le _ ht₀) _
    _ = r t₀ := add_halves _

/-- A straight-line vertex homotopy of polygonal links in `3`-dimensional real normed affine
space preserves `DeltaEquiv`. -/
theorem DeltaEquiv.of_straightLineHomotopy {m : ℕ} (hV : Module.finrank ℝ V = 3)
    (L : I → PolygonalLink ℝ P m)
    (hn : ∀ (t : I) (i : Fin m),
      ((L t).component i).numVertices = ((L 0).component i).numVertices)
    (hlin : ∀ (t : I) (i : Fin m) (v : Fin ((L 0).component i).numVertices),
      ((L t).component i).toPolygon (Fin.cast (hn t i).symm v) =
        AffineMap.lineMap (((L 0).component i).toPolygon v)
          (((L 1).component i).toPolygon (Fin.cast (hn 1 i).symm v)) (t : ℝ)) :
    DeltaEquiv (L 0) (L 1) := by
  classical
  let Slot := Σ i : Fin m, Fin ((L 0).component i).numVertices
  let d01 : Slot → ℝ := fun x ↦ dist (((L 0).component x.1).toPolygon x.2)
    (((L 1).component x.1).toPolygon (Fin.cast (hn 1 x.1).symm x.2))
  let R : ℝ := 1 + ∑ x : Slot, d01 x
  have hR_pos : 0 < R :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
  have hdist : ∀ (s t : I) (i : Fin m) (v : Fin ((L 0).component i).numVertices),
      dist (((L s).component i).toPolygon (Fin.cast (hn s i).symm v))
        (((L t).component i).toPolygon (Fin.cast (hn t i).symm v)) ≤
        dist (s : ℝ) (t : ℝ) * R := fun s t i v ↦ by
    rw [hlin s i v, hlin t i v]
    set a := ((L 0).component i).toPolygon v
    set b := ((L 1).component i).toPolygon (Fin.cast (hn 1 i).symm v)
    have hsub : AffineMap.lineMap a b (s : ℝ) -ᵥ AffineMap.lineMap a b (t : ℝ) =
        ((s : ℝ) - (t : ℝ)) • (b -ᵥ a) := by
      rw [← vsub_sub_vsub_cancel_right _ _ a, AffineMap.lineMap_vsub_left,
        AffineMap.lineMap_vsub_left, sub_smul]
    rw [dist_eq_norm_vsub V, hsub, norm_smul, Real.norm_eq_abs, ← dist_eq_norm_vsub V b a,
      dist_comm b a, ← Real.dist_eq]
    refine mul_le_mul_of_nonneg_left ?_ dist_nonneg
    have hle : dist a b ≤ ∑ x : Slot, d01 x :=
      Finset.single_le_sum (f := d01) (fun _ _ ↦ dist_nonneg) (Finset.mem_univ ⟨i, v⟩)
    linarith
  let eps (t : I) : ℝ := (exists_vertexBall_stability_deltaEquiv hV (L t)).choose
  have heps : ∀ t, 0 < eps t :=
    fun t ↦ (exists_vertexBall_stability_deltaEquiv hV (L t)).choose_spec.1
  obtain ⟨δ, hδ, hcov⟩ := exists_delta_of_pos_cover (fun t ↦ eps t / R) fun t ↦
    div_pos (heps t) hR_pos
  have hstep : ∀ a b : I, dist (a : ℝ) (b : ℝ) < δ → DeltaEquiv (L a) (L b) := fun a b hab ↦ by
    obtain ⟨t₀, ha_lt, hb_lt⟩ := hcov a b hab
    let ε := eps t₀
    have hspec := (exists_vertexBall_stability_deltaEquiv hV (L t₀)).choose_spec.2
    have hnear : ∀ (x : I) (_hx : dist (x : ℝ) (t₀ : ℝ) < ε / R)
        (i : Fin m) (v : Fin ((L t₀).component i).numVertices),
        dist (((L x).component i).toPolygon (Fin.cast (hn x i).symm (Fin.cast (hn t₀ i) v)))
          (((L t₀).component i).toPolygon v) < ε := fun x hx i v ↦ by
      simpa using (hdist x t₀ i (Fin.cast (hn t₀ i) v)).trans_lt ((lt_div_iff₀ hR_pos).mp hx)
    let S := Fintype.card Slot
    let e : Fin S ≃ Slot := (Fintype.equivFin Slot).symm
    let pts (k : ℕ) (i : Fin m) (v : Fin ((L t₀).component i).numVertices) : P :=
      let v₀ := Fin.cast (hn t₀ i) v
      if (e.symm ⟨i, v₀⟩ : ℕ) < k then
        ((L b).component i).toPolygon (Fin.cast (hn b i).symm v₀)
      else ((L a).component i).toPolygon (Fin.cast (hn a i).symm v₀)
    have hpts_ball : ∀ k i v, dist (pts k i v) (((L t₀).component i).toPolygon v) < ε :=
      fun k i v ↦ by
        dsimp only [pts]; split_ifs
        · exact hnear b hb_lt i v
        · exact hnear a ha_lt i v
    let link (k : ℕ) : PolygonalLink ℝ P m :=
      { component := fun i ↦
          { numVertices := ((L t₀).component i).numVertices
            neZero := ((L t₀).component i).neZero
            toPolygon := Polygon.mk (pts k i)
            isSimple := (hspec.1 (pts k) (hpts_ball k)).1 i }
        pairwiseDisjoint_boundary := (hspec.1 (pts k) (hpts_ball k)).2 }
    have hlink0 : link 0 = L a := PolygonalLink.ext (funext fun i ↦ simplePolygon_ext
      (by rw [hn a i, hn t₀ i]) fun v ↦ by simp [link, pts, Fin.cast_cast])
    have hlinkS : link S = L b := PolygonalLink.ext (funext fun i ↦ simplePolygon_ext
      (by rw [hn b i, hn t₀ i]) fun v ↦ by simp [link, pts, Fin.cast_cast])
    have hchain : ∀ k ≤ S, DeltaEquiv (link 0) (link k) := fun k hk ↦ by
      induction k with
      | zero => exact DeltaEquiv.refl _
      | succ k ih =>
        have hk' : k < S := hk; let p₀ := e ⟨k, hk'⟩
        let v₀' : Fin ((L t₀).component p₀.1).numVertices := Fin.cast (hn t₀ p₀.1).symm p₀.2
        refine (ih (Nat.le_of_lt hk')).trans (hspec.2 (link k) (link (k + 1)) (fun _ ↦ rfl)
          (fun _ ↦ rfl) (fun i v ↦ hpts_ball k i v) (fun i v ↦ hpts_ball (k + 1) i v)
          ⟨p₀.1, v₀', fun i v hne ↦ ?_⟩).1
        have hk_ne : e.symm ⟨i, Fin.cast (hn t₀ i) v⟩ ≠ ⟨k, hk'⟩ := fun heq ↦ hne <| by
          have heq' : (⟨i, Fin.cast (hn t₀ i) v⟩ : Slot) = ⟨p₀.1, p₀.2⟩ := by
            simpa [p₀] using congrArg e heq
          have hi : i = p₀.1 := congrArg Sigma.fst heq'; subst hi
          have hv : Fin.cast (hn t₀ p₀.1) v = p₀.2 := eq_of_heq (Sigma.ext_iff.mp heq').2
          exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simpa [v₀'] using congrArg Fin.val hv)))
        have hk_val : (e.symm ⟨i, Fin.cast (hn t₀ i) v⟩ : ℕ) ≠ k :=
          fun hval ↦ hk_ne (Fin.ext hval)
        dsimp only [link, pts]
        change (if (e.symm ⟨i, Fin.cast (hn t₀ i) v⟩ : ℕ) < k then _ else _) =
          if (e.symm ⟨i, Fin.cast (hn t₀ i) v⟩ : ℕ) < k + 1 then _ else _
        simp only [show (e.symm ⟨i, Fin.cast (hn t₀ i) v⟩ : ℕ) < k ↔
          (e.symm ⟨i, Fin.cast (hn t₀ i) v⟩ : ℕ) < k + 1 by omega]
    rw [← hlink0, ← hlinkS]; exact hchain S le_rfl
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  let M : ℕ := N + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  let tk (k : ℕ) (hk : k ≤ M) : I := ⟨(k : ℝ) / (M : ℝ),
    div_nonneg (Nat.cast_nonneg k) hM_pos.le, (div_le_one hM_pos).mpr (by exact_mod_cast hk)⟩
  have hwalk : ∀ k (hk : k ≤ M), DeltaEquiv (L 0) (L (tk k hk)) := fun k hk ↦ by
    induction k with
    | zero => rw [show tk 0 hk = 0 from Subtype.ext (by simp [tk])]
    | succ k ih =>
      have hk' : k ≤ M := Nat.le_of_lt hk
      refine (ih hk').trans (hstep (tk k hk') (tk (k + 1) hk) ?_)
      have hdiff : ((tk (k + 1) hk : I) : ℝ) - ((tk k hk' : I) : ℝ) = 1 / (M : ℝ) := by
        dsimp [tk]; push_cast; ring
      rw [Real.dist_eq, abs_sub_comm, hdiff, abs_of_pos (one_div_pos.mpr hM_pos)]
      simpa [M] using hN
  rw [show (1 : I) = tk M le_rfl from Subtype.ext (by simp [tk])]; exact hwalk M le_rfl

/-- A single small-step piecewise-linear homeomorphism `h` (centered at `o`) maps any polygonal
link `K` in `3`-dimensional real normed affine space to a `Δ`-equivalent link `K.mapPL`. -/
theorem DeltaEquiv.of_smallStepPLHomeo [FiniteDimensional ℝ V] {m : ℕ}
    (hV : Module.finrank ℝ V = 3) (K : PolygonalLink ℝ P m) (o : P) (h : SmallStepPLHomeo V) :
    DeltaEquiv K (PolygonalLink.mapPL K o h.toHomeomorph
      (h.isPLOn_toFun.congr fun x _ ↦ h.toHomeomorph_apply x)) := by
  let hpl : IsPLOn h.toHomeomorph univ :=
    h.isPLOn_toFun.congr fun x _ ↦ h.toHomeomorph_apply x
  let Ksub := PolygonalLink.subdivideForPL K o h.toHomeomorph hpl
  have hΔ₁ : DeltaEquiv K Ksub := DeltaEquiv.of_subdivideForPL (by omega) K o h.toHomeomorph hpl
  let g (t : I) (x : V) : V := (1 - (t : ℝ)) • x + (t : ℝ) • h x
  have hg_inj : ∀ t : I, Function.Injective (g t) := fun t x y hxy ↦ by
    have heq : x - y = (g t x - g t y) - (t : ℝ) • ((h x - x) - (h y - y)) := by
      dsimp only [g]; module
    have htri : ‖x - y‖ ≤ ‖g t x - g t y‖ + |(t : ℝ)| * ‖(h x - x) - (h y - y)‖ :=
      calc ‖x - y‖ = ‖(g t x - g t y) - (t : ℝ) • ((h x - x) - (h y - y))‖ := by rw [heq]
        _ ≤ ‖g t x - g t y‖ + ‖(t : ℝ) • ((h x - x) - (h y - y))‖ := norm_sub_le _ _
        _ = _ := by rw [norm_smul, Real.norm_eq_abs]
    rw [hxy, sub_self, norm_zero, zero_add, abs_of_nonneg t.2.1] at htri
    have hmul : (t : ℝ) * ‖(h x - x) - (h y - y)‖ ≤ (h.lipBound : ℝ) * ‖x - y‖ :=
      (mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg _)).trans
        ((one_mul _).le.trans (h.lipschitzWith_sub.norm_sub_le x y))
    have hc : 0 < 1 - (h.lipBound : ℝ) := sub_pos.mpr (by exact_mod_cast h.lipBound_lt_one)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp
      (nonpos_of_mul_nonpos_right (by nlinarith : (1 - (h.lipBound : ℝ)) * ‖x - y‖ ≤ 0) hc))
  let f (t : I) (x : P) : P := g t (x -ᵥ o) +ᵥ o
  have hf_inj : ∀ t : I, Function.Injective (f t) := fun t x y hxy ↦ by
    have hxy' := congrArg (· -ᵥ o) hxy; simp only [f, vadd_vsub] at hxy'
    rw [← vsub_vadd x o, ← vsub_vadd y o, hg_inj t hxy']
  have hf_aff : ∀ (t : I) (i : Fin m) (k : Fin (Ksub.component i).numVertices) (u : ℝ),
      u ∈ Icc (0 : ℝ) 1 →
      f t ((Ksub.component i).toPolygon.edgePath ℝ k u) =
        AffineMap.lineMap (f t ((Ksub.component i).toPolygon.vertices k))
          (f t ((Ksub.component i).toPolygon.vertices (finRotate _ k))) u := by
    intro t i k u hu
    have haff : h.toFun (((Ksub.component i).toPolygon.edgePath ℝ k u) -ᵥ o) +ᵥ o =
        AffineMap.lineMap
          (h.toFun (((Ksub.component i).toPolygon.vertices k) -ᵥ o) +ᵥ o)
          (h.toFun (((Ksub.component i).toPolygon.vertices (finRotate _ k)) -ᵥ o) +ᵥ o) u := by
      have h1 := subdivideSimplePolygonForPL_edgeAffine (K.component i) o h.toHomeomorph hpl k u hu
      change h.toHomeomorph (((Ksub.component i).toPolygon.edgePath ℝ k u) -ᵥ o) +ᵥ o =
        AffineMap.lineMap
          (h.toHomeomorph (((Ksub.component i).toPolygon.vertices k) -ᵥ o) +ᵥ o)
          (h.toHomeomorph (((Ksub.component i).toPolygon.vertices (finRotate _ k)) -ᵥ o) +ᵥ o) u
        at h1
      rwa [SmallStepPLHomeo.toHomeomorph_apply, SmallStepPLHomeo.toHomeomorph_apply,
        SmallStepPLHomeo.toHomeomorph_apply] at h1
    have haff_v : h.toFun (((Ksub.component i).toPolygon.edgePath ℝ k u) -ᵥ o) =
        AffineMap.lineMap (h.toFun ((Ksub.component i).toPolygon.vertices k -ᵥ o))
          (h.toFun ((Ksub.component i).toPolygon.vertices (finRotate _ k) -ᵥ o)) u := by
      simpa only [vadd_vsub, lineMap_vadd_vsub] using congrArg (· -ᵥ o) haff
    have hed_v : ((Ksub.component i).toPolygon.edgePath ℝ k u) -ᵥ o =
        AffineMap.lineMap ((Ksub.component i).toPolygon.vertices k -ᵥ o)
          ((Ksub.component i).toPolygon.vertices (finRotate _ k) -ᵥ o) u := by
      change AffineMap.lineMap ((Ksub.component i).toPolygon.vertices k)
        ((Ksub.component i).toPolygon.vertices (finRotate _ k)) u -ᵥ o = _
      exact lineMap_vsub_right
    apply eq_of_vsub_eq_zero; rw [← vsub_sub_vsub_cancel_right _ _ o]
    dsimp only [f]; rw [vadd_vsub, lineMap_vadd_vsub]; dsimp only [g]
    change (1 - (t : ℝ)) • (((Ksub.component i).toPolygon.edgePath ℝ k u) -ᵥ o) +
        (t : ℝ) • h.toFun (((Ksub.component i).toPolygon.edgePath ℝ k u) -ᵥ o) - _ = 0
    rw [haff_v, hed_v]; simp only [AffineMap.lineMap_apply_module']; module
  let L (t : I) : PolygonalLink ℝ P m :=
    { component := fun i ↦
        mapSimplePolygonOfEdgeAffine (Ksub.component i) (f t) (hf_inj t) (hf_aff t i)
      pairwiseDisjoint_boundary := fun i j hij ↦ by
        dsimp only [Function.onFun]
        rw [mapSimplePolygonOfEdgeAffine_boundary, mapSimplePolygonOfEdgeAffine_boundary]
        exact (Set.disjoint_image_iff (hf_inj t)).mpr (Ksub.pairwiseDisjoint_boundary hij) }
  have hL0 : L 0 = Ksub := PolygonalLink.ext (funext fun i ↦ simplePolygon_ext rfl fun v ↦ by
    dsimp only [L, mapSimplePolygonOfEdgeAffine, f, g]
    simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero, vsub_vadd]; congr 1)
  have hL1 : L 1 = PolygonalLink.mapPL K o h.toHomeomorph hpl :=
    PolygonalLink.ext (funext fun i ↦ simplePolygon_ext rfl fun v ↦ by
      dsimp only [L, PolygonalLink.mapPL, mapSimplePolygonOfEdgeAffine, f, g, Ksub,
        PolygonalLink.subdivideForPL]
      simp only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add,
        SmallStepPLHomeo.toHomeomorph_apply]
      congr 3)
  have hΔ₂ : DeltaEquiv (L 0) (L 1) := DeltaEquiv.of_straightLineHomotopy hV L
    (fun _ _ ↦ rfl) fun t i v ↦ by
      dsimp only [L, mapSimplePolygonOfEdgeAffine]
      apply eq_of_vsub_eq_zero; rw [← vsub_sub_vsub_cancel_right _ _ o]
      dsimp only [f]; rw [vadd_vsub, lineMap_vadd_vsub]
      let x := (Ksub.component i).toPolygon.vertices v -ᵥ o
      change g t x - AffineMap.lineMap (g 0 x) (g 1 x) (t : ℝ) = 0
      dsimp only [g]
      simp only [Set.Icc.coe_zero, Set.Icc.coe_one, sub_zero, one_smul, zero_smul, add_zero,
        sub_self, zero_add, AffineMap.lineMap_apply_module']
      module
  rw [hL0, hL1] at hΔ₂; exact hΔ₁.trans hΔ₂

end StraightLineAndSmallStep

section IsotopyDeltaEquivalence

variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private lemma foldl_comp_smallStep (gs : List (SmallStepPLHomeo V)) (h₀ : V → V) :
    gs.foldl (fun acc (g : SmallStepPLHomeo V) ↦ g.toFun ∘ acc) h₀ =
      (gs.foldl (fun acc (g : SmallStepPLHomeo V) ↦ g.toFun ∘ acc) id) ∘ h₀ := by
  induction gs generalizing h₀ with
  | nil => rfl
  | cons g gs ih =>
    dsimp only [List.foldl_cons]
    rw [ih (g.toFun ∘ h₀), ih (g.toFun ∘ id)]
    rfl

private lemma smallStepPLIsoEquiv_deltaEquiv [FiniteDimensional ℝ V] {m : ℕ}
    (hV : Module.finrank ℝ V = 3) {K J : PolygonalLink ℝ P m}
    (h : SmallStepPLIsoEquiv K J) : DeltaEquiv K J := by
  rcases (smallStepPLIsoEquiv_iff K J).mp h with ⟨o, gs, hgs⟩
  clear h
  induction gs generalizing K with
  | nil => exact DeltaEquiv.of_mapsBoundaryOriented_id (by omega) fun i ↦
      (hgs i).of_eqOn fun x _ ↦ by simp
  | cons g gs ih =>
    let hpl : IsPLOn g.toHomeomorph univ :=
      g.isPLOn_toFun.congr fun x _ ↦ g.toHomeomorph_apply x
    let K₁ := PolygonalLink.mapPL K o g.toHomeomorph hpl
    have hΔ₁ : DeltaEquiv K K₁ := DeltaEquiv.of_smallStepPLHomeo hV K o g
    let G : P ≃ₜ P :=
      { toFun := fun x ↦ g.toHomeomorph (x -ᵥ o) +ᵥ o
        invFun := fun y ↦ g.toHomeomorph.symm (y -ᵥ o) +ᵥ o
        left_inv := fun x ↦ by dsimp only; rw [vadd_vsub, Homeomorph.symm_apply_apply, vsub_vadd]
        right_inv := fun y ↦ by dsimp only; rw [vadd_vsub, Homeomorph.apply_symm_apply, vsub_vadd]
        continuous_toFun :=
          (g.toHomeomorph.continuous.comp (continuous_id.vsub continuous_const)).vadd
            continuous_const
        continuous_invFun :=
          (g.toHomeomorph.symm.continuous.comp (continuous_id.vsub continuous_const)).vadd
            continuous_const }
    refine hΔ₁.trans (ih fun i ↦ ?_)
    have h1 : MapsBoundaryOriented G.symm (K₁.component i) (K.component i) :=
      (PolygonalLink.mapsBoundaryOriented_mapPL K o g.toHomeomorph hpl i).symm
    have h2 : MapsBoundaryOriented
        (fun x ↦ (gs.foldl (fun acc (g' : SmallStepPLHomeo V) ↦ g'.toFun ∘ acc) id)
          (G.toFun x -ᵥ o) +ᵥ o)
        (K.component i) (J.component i) := by
      refine (hgs i).of_eqOn fun x _ ↦ ?_
      dsimp only [G, List.foldl_cons]
      rw [SmallStepPLHomeo.toHomeomorph_apply, vadd_vsub, foldl_comp_smallStep gs (g.toFun ∘ id)]
      rfl
    refine (h1.trans h2).of_eqOn fun y _ ↦ ?_
    change ((gs.foldl (fun acc (g' : SmallStepPLHomeo V) ↦ g'.toFun ∘ acc) id)
        (G (G.symm y) -ᵥ o) +ᵥ o) = _
    rw [G.apply_symm_apply]

/-- For `m`-component polygonal links in `3`-dimensional real normed affine space, slicewise
piecewise-linear ambient isotopy coincides with component-preserving `Δ`-equivalence. -/
theorem slicePLAmbientIsotopic_iff_deltaEquiv {m : ℕ} (hV : Module.finrank ℝ V = 3)
    {K J : PolygonalLink ℝ P m} :
    SlicePLAmbientIsotopic K J ↔ DeltaEquiv K J := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  exact ⟨fun h ↦ smallStepPLIsoEquiv_deltaEquiv hV h.smallStepPLIsoEquiv,
    fun h ↦ h.exists_slicePLAmbientIsotopy⟩

/-- For `m`-component polygonal links in `3`-dimensional real normed affine space, small-step
piecewise-linear equivalence coincides with component-preserving `Δ`-equivalence. -/
theorem smallStepPLIsoEquiv_iff_deltaEquiv {m : ℕ} (hV : Module.finrank ℝ V = 3)
    {K J : PolygonalLink ℝ P m} :
    SmallStepPLIsoEquiv K J ↔ DeltaEquiv K J := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  exact ⟨smallStepPLIsoEquiv_deltaEquiv hV,
    fun h ↦ (h.exists_slicePLAmbientIsotopy).smallStepPLIsoEquiv⟩

/-- Between polygonal links in vertex general position in `3`-dimensional real normed affine space,
slicewise piecewise-linear ambient isotopy coincides with general-position `Δ`-equivalence. -/
theorem slicePLAmbientIsotopic_iff_generalPositionDeltaEquiv {m : ℕ}
    (hV : Module.finrank ℝ V = 3) {K J : PolygonalLink ℝ P m}
    (hK : PolygonalLink.IsVertexGeneralPosition K)
    (hJ : PolygonalLink.IsVertexGeneralPosition J) :
    SlicePLAmbientIsotopic K J ↔ GeneralPositionDeltaEquiv K J :=
  (slicePLAmbientIsotopic_iff_deltaEquiv hV).trans
    (generalPositionDeltaEquiv_iff_deltaEquiv hV hK hJ).symm

end IsotopyDeltaEquivalence

end PaperLib.KnotTheory
