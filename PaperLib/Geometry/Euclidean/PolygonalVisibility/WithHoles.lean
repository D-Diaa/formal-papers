module

public import PaperLib.Geometry.Euclidean.PolygonalVisibility.Defs
public import PaperLib.Geometry.Polygon.InteriorSector
public import PaperLib.Geometry.Polygon.Triangulation

import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
import Mathlib.Analysis.Convex.Between
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.FilledHull

/-!
# Planar Polygons with Polygonal Holes

Pure-data representation of planar polygons with finitely many polygonal holes (`PolygonWithHoles`),
non-overlapping and orientation regularity predicates (`IsSimple`, `HasGeneralPosition`), closed
domain realization (`closedRegion`), exact signed-area subtraction and positivity, and concrete
positive and separating planar witnesses:

* **Pure-data carrier and corner/region accessors**: `PolygonWithHoles`, `numCorners`,
  `closedRegion`, `vertexSet`, `cornerIndex`, `corner`, and `ofSimplePolygon`.
* **Simplicity and general position**: `IsSimple` (positively oriented simple outer boundary and
  holes, each hole's `closedRegion` contained in `outer.interiorRegion`, and pairwise disjoint
  hole `closedRegion`s), `HasGeneralPosition` (no three distinct corners collinear), vertex-index
  injectivity (`IsSimple.injective_corner`), cardinality (`IsSimple.ncard_vertexSet`), and
  equivalence between vertex-set and corner-index general position.
* **Topological and measure-theoretic guarantees**: compactness, Borel measurability, finite
  measure, strictly positive interior and Lebesgue area (`IsSimple.measureReal_closedRegion_pos`),
  exact signed-area difference formula (`IsSimple.measureReal_closedRegion_eq`), and strict
  positivity of the Beer index (`IsSimple.beerIndex_pos`).
* **Concrete planar witnesses**:
  - `unitSquareWithHoles` (`IsSimple`, `HasGeneralPosition`, area `1`, `beerIndex = 1`).
  - `puncturedSquare` (`[0, 4]^2 \ (1, 2)^2`: `IsSimple`, `¬ HasGeneralPosition`, area `15`,
    `0 < beerIndex < 1`).
  - `generalPositionPuncturedSquare` (`[0, 4]^2` with triangle hole `(1, 2), (2, 1), (3, 2)`:
    `IsSimple`, `HasGeneralPosition`, area `15`, `0 < beerIndex < 1`).

## Main definitions

* `PaperLib.EuclideanGeometry.PolygonWithHoles`,
  `PaperLib.EuclideanGeometry.PolygonWithHoles.numCorners`,
  `PaperLib.EuclideanGeometry.PolygonWithHoles.closedRegion`,
  `PaperLib.EuclideanGeometry.PolygonWithHoles.vertexSet`,
  `PaperLib.EuclideanGeometry.PolygonWithHoles.ofSimplePolygon`,
  `PaperLib.EuclideanGeometry.PolygonWithHoles.IsSimple`,
  `PaperLib.EuclideanGeometry.PolygonWithHoles.HasGeneralPosition`.
* `PaperLib.EuclideanGeometry.unitSquareWithHoles`,
  `PaperLib.EuclideanGeometry.puncturedSquare`,
  `PaperLib.EuclideanGeometry.generalPositionPuncturedSquare`.

## Main results

* `PaperLib.EuclideanGeometry.PolygonWithHoles.IsSimple.injective_corner`,
  `PaperLib.EuclideanGeometry.PolygonWithHoles.IsSimple.ncard_vertexSet`.
* `PaperLib.EuclideanGeometry.PolygonWithHoles.isClosed_closedRegion`,
  `PaperLib.EuclideanGeometry.PolygonWithHoles.isCompact_closedRegion`,
  `PaperLib.EuclideanGeometry.PolygonWithHoles.measurableSet_closedRegion`,
  `PaperLib.EuclideanGeometry.PolygonWithHoles.volume_closedRegion_ne_top`,
  `PaperLib.EuclideanGeometry.PolygonWithHoles.IsSimple.measureReal_closedRegion_pos`,
  `PaperLib.EuclideanGeometry.PolygonWithHoles.IsSimple.measureReal_closedRegion_eq`,
  `PaperLib.EuclideanGeometry.PolygonWithHoles.IsSimple.beerIndex_pos`.

## References

* Joseph O'Rourke, *Computational Geometry in C*, Cambridge University Press, 1998,
  doi:10.1017/cbo9780511804120.
* Mark de Berg, Otfried Cheong, Marc van Kreveld, and Mark Overmars, *Computational Geometry:
  Algorithms and Applications*, Springer, 2008, doi:10.1007/978-3-540-77974-2.
* Gerald Beer, *The index of convexity and the visibility function*, Pacific Journal of
  Mathematics 44 (1973), 59–67, doi:10.2140/pjm.1973.44.59.
-/

public section

open MeasureTheory Set EuclideanGeometry
open scoped EuclideanGeometry Topology

namespace PaperLib.EuclideanGeometry

/-! ### Section 1: Pure-Data Carrier, Simplicity, and General Position -/

/-- A planar polygon with finitely many polygonal holes in `EuclideanSpace ℝ (Fin 2)`, represented
as pure data without bundled `Prop` invariants. -/
@[ext]
structure PolygonWithHoles where
  /-- Number of vertices of the outer boundary polygon. -/
  outerN : ℕ
  /-- Outer boundary polygon in `ℝ²`. -/
  outer : Polygon (EuclideanSpace ℝ (Fin 2)) outerN
  /-- List of polygonal holes in `ℝ²`. -/
  holes : List (Σ m : ℕ, Polygon (EuclideanSpace ℝ (Fin 2)) m)

namespace PolygonWithHoles

/-- Total number of corners of `P` across its outer boundary and all holes. -/
@[expose] def numCorners (P : PolygonWithHoles) : ℕ :=
  P.outerN + (P.holes.map Sigma.fst).sum

/-- Definitional unfolding of `PolygonWithHoles.numCorners`. -/
theorem numCorners_def (P : PolygonWithHoles) :
    P.numCorners = P.outerN + (P.holes.map Sigma.fst).sum :=
  rfl

/-- The closed planar region bounded by `P`: the closed outer region minus the open interior
regions of all holes (using `EuclideanGeometry.planeToComplexL2` and `Polygon.closedRegion` /
`Polygon.interiorRegion`). -/
@[expose] noncomputable def closedRegion (P : PolygonWithHoles) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  (planeToComplexL2 ⁻¹' (P.outer.map planeToComplexL2).closedRegion) \
    ⋃ h ∈ P.holes, planeToComplexL2 ⁻¹' (h.2.map planeToComplexL2).interiorRegion

/-- Definitional unfolding of `PolygonWithHoles.closedRegion`. -/
theorem closedRegion_def (P : PolygonWithHoles) :
    P.closedRegion =
      (planeToComplexL2 ⁻¹' (P.outer.map planeToComplexL2).closedRegion) \
        ⋃ h ∈ P.holes, planeToComplexL2 ⁻¹' (h.2.map planeToComplexL2).interiorRegion :=
  rfl

/-- Membership characterization of `PolygonWithHoles.closedRegion`. -/
@[grind =]
theorem mem_closedRegion_iff {P : PolygonWithHoles} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ P.closedRegion ↔
      planeToComplexL2 p ∈ (P.outer.map planeToComplexL2).closedRegion ∧
        ∀ h ∈ P.holes, planeToComplexL2 p ∉ (h.2.map planeToComplexL2).interiorRegion := by
  rw [closedRegion_def]
  simp only [mem_sdiff, mem_preimage, mem_iUnion, exists_prop, not_exists, not_and]

/-- Equivalence between `P.closedRegion` and `P.outer.enclosedRegion` minus hole
`openEnclosedRegion`s. -/
theorem closedRegion_eq_enclosedRegion_sdiff (P : PolygonWithHoles) :
    P.closedRegion =
      P.outer.enclosedRegion \ ⋃ h ∈ P.holes, h.2.openEnclosedRegion := by
  ext p
  simp only [closedRegion_def, Polygon.enclosedRegion_eq_preimage_filledHull,
    Polygon.closedRegion_def, Polygon.openEnclosedRegion_def, mem_sdiff, mem_preimage, mem_iUnion,
    exists_prop]

/-- Every point of `P.closedRegion` lies in `P.outer.enclosedRegion`. -/
theorem closedRegion_subset_outer (P : PolygonWithHoles) :
    P.closedRegion ⊆ P.outer.enclosedRegion := by
  rw [closedRegion_eq_enclosedRegion_sdiff]
  exact sdiff_subset

/-- The set of all vertex positions of `P` across its outer boundary and all holes. -/
@[expose] def vertexSet (P : PolygonWithHoles) : Set (EuclideanSpace ℝ (Fin 2)) :=
  P.outer.vertexSet ∪ ⋃ h ∈ P.holes, h.2.vertexSet

/-- Definitional unfolding of `PolygonWithHoles.vertexSet`. -/
theorem vertexSet_def (P : PolygonWithHoles) :
    P.vertexSet = P.outer.vertexSet ∪ ⋃ h ∈ P.holes, h.2.vertexSet :=
  rfl

/-- Membership characterization of `PolygonWithHoles.vertexSet`. -/
@[grind =]
theorem mem_vertexSet_iff {P : PolygonWithHoles} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ P.vertexSet ↔ p ∈ P.outer.vertexSet ∨ ∃ h ∈ P.holes, p ∈ h.2.vertexSet := by
  simp [vertexSet_def]

/-- `P.vertexSet` is finite. -/
theorem finite_vertexSet (P : PolygonWithHoles) : P.vertexSet.Finite := by
  rw [vertexSet_def]
  exact P.outer.finite_vertexSet.union
    (P.holes.finite_toSet.biUnion fun h _ ↦ h.2.finite_vertexSet)

/-- Simplicity of a polygon with holes: `P.outer` mapped to `ℂ` is positively oriented (simple with
`≥ 3` corners), every hole mapped to `ℂ` is positively oriented with `closedRegion` contained in
`(P.outer.map planeToComplexL2).interiorRegion`, and holes have pairwise disjoint
`closedRegion`s. -/
@[expose] def IsSimple (P : PolygonWithHoles) : Prop :=
  (P.outer.map planeToComplexL2).IsPositivelyOriented ∧
    (∀ h ∈ P.holes,
      (h.2.map planeToComplexL2).IsPositivelyOriented ∧
      (h.2.map planeToComplexL2).closedRegion ⊆ (P.outer.map planeToComplexL2).interiorRegion) ∧
    P.holes.Pairwise fun h₁ h₂ ↦
      Disjoint (h₁.2.map planeToComplexL2).closedRegion
        (h₂.2.map planeToComplexL2).closedRegion

/-- Definitional unfolding of `PolygonWithHoles.IsSimple`. -/
theorem isSimple_def (P : PolygonWithHoles) :
    P.IsSimple =
      ((P.outer.map planeToComplexL2).IsPositivelyOriented ∧
        (∀ h ∈ P.holes,
          (h.2.map planeToComplexL2).IsPositivelyOriented ∧
          (h.2.map planeToComplexL2).closedRegion ⊆
            (P.outer.map planeToComplexL2).interiorRegion) ∧
        P.holes.Pairwise fun h₁ h₂ ↦
          Disjoint (h₁.2.map planeToComplexL2).closedRegion
            (h₂.2.map planeToComplexL2).closedRegion) :=
  rfl

/-- Characterization of `PolygonWithHoles.IsSimple`. -/
@[grind =]
theorem isSimple_iff {P : PolygonWithHoles} :
    P.IsSimple ↔
      (P.outer.map planeToComplexL2).IsPositivelyOriented ∧
        (∀ h ∈ P.holes,
          (h.2.map planeToComplexL2).IsPositivelyOriented ∧
          (h.2.map planeToComplexL2).closedRegion ⊆
            (P.outer.map planeToComplexL2).interiorRegion) ∧
        P.holes.Pairwise fun h₁ h₂ ↦
          Disjoint (h₁.2.map planeToComplexL2).closedRegion
            (h₂.2.map planeToComplexL2).closedRegion :=
  Iff.rfl

private lemma isSimple_of_map_planeToComplexL2 {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (h : (poly.map planeToComplexL2).IsSimple ℝ) : poly.IsSimple ℝ := by
  have hback := h.map (f := planeToComplexL2.symm.toLinearMap.toAffineMap)
    planeToComplexL2.symm.injective
  have heq : (poly.map planeToComplexL2).map planeToComplexL2.symm.toLinearMap.toAffineMap =
      poly := by
    ext i
    rw [Polygon.map_apply, Polygon.map_apply]
    simp
  rwa [heq] at hback

theorem IsSimple.outer_three_le {P : PolygonWithHoles} (hP : P.IsSimple) : 3 ≤ P.outerN :=
  hP.1.three_le

theorem IsSimple.outer_neZero {P : PolygonWithHoles} (hP : P.IsSimple) : NeZero P.outerN :=
  ⟨by have := hP.outer_three_le; omega⟩

theorem IsSimple.outer_isSimple {P : PolygonWithHoles} (hP : P.IsSimple) :
    P.outer.IsSimple ℝ :=
  isSimple_of_map_planeToComplexL2 hP.1.isSimple

theorem IsSimple.hole_three_le {P : PolygonWithHoles} (hP : P.IsSimple)
    {h : Σ m : ℕ, Polygon (EuclideanSpace ℝ (Fin 2)) m} (hh : h ∈ P.holes) : 3 ≤ h.1 :=
  (hP.2.1 h hh).1.three_le

theorem IsSimple.hole_isSimple {P : PolygonWithHoles} (hP : P.IsSimple)
    {h : Σ m : ℕ, Polygon (EuclideanSpace ℝ (Fin 2)) m} (hh : h ∈ P.holes) :
    h.2.IsSimple ℝ :=
  isSimple_of_map_planeToComplexL2 (hP.2.1 h hh).1.isSimple

theorem IsSimple.hole_enclosedRegion_subset_openEnclosedRegion {P : PolygonWithHoles}
    (hP : P.IsSimple) {h : Σ m : ℕ, Polygon (EuclideanSpace ℝ (Fin 2)) m} (hh : h ∈ P.holes) :
    h.2.enclosedRegion ⊆ P.outer.openEnclosedRegion := by
  intro p hp
  have hp' : planeToComplexL2 p ∈ (h.2.map planeToComplexL2).closedRegion := by
    simpa [Polygon.enclosedRegion_eq_preimage_filledHull, Polygon.closedRegion_def] using hp
  simpa [Polygon.openEnclosedRegion_def] using (hP.2.1 h hh).2 hp'

/-- Every vertex of a simple polygon with holes lies in `P.closedRegion`. -/
theorem IsSimple.vertexSet_subset_closedRegion {P : PolygonWithHoles} (hP : P.IsSimple) :
    P.vertexSet ⊆ P.closedRegion := by
  intro p hp
  rcases mem_vertexSet_iff.mp hp with hp_out | ⟨h, hh, hp_h⟩
  · refine mem_closedRegion_iff.mpr ⟨?_, fun h hh ↦ ?_⟩
    · have hp_bd : p ∈ P.outer.boundary ℝ := Polygon.vertexSet_subset_boundary ℝ _ hp_out
      have hsub : P.outer.boundary ℝ ⊆ P.outer.enclosedRegion := by
        rw [Polygon.enclosedRegion_def]; exact subset_union_right
      simpa [Polygon.enclosedRegion_eq_preimage_filledHull, Polygon.closedRegion_def] using
        hsub hp_bd
    · intro hp_int
      have hsub := (h.2.map planeToComplexL2).interiorRegion_subset_closedRegion
      have hp_out_int : planeToComplexL2 p ∈ (P.outer.map planeToComplexL2).interiorRegion :=
        (hP.2.1 h hh).2 (hsub hp_int)
      have hp_bd : planeToComplexL2 p ∈ (P.outer.map planeToComplexL2).boundary ℝ := by
        rw [← Polygon.image_planeToComplexL2_boundary]
        exact mem_image_of_mem _ (Polygon.vertexSet_subset_boundary ℝ _ hp_out)
      exact (Polygon.mem_interiorRegion_iff.mp hp_out_int).2 hp_bd
  · rw [closedRegion_eq_enclosedRegion_sdiff]
    have hp_enc : p ∈ h.2.enclosedRegion := by
      rw [Polygon.enclosedRegion_def]
      exact Or.inr (Polygon.vertexSet_subset_boundary ℝ _ hp_h)
    refine ⟨subset_union_left (hP.hole_enclosedRegion_subset_openEnclosedRegion hh hp_enc), ?_⟩
    simp only [mem_iUnion, exists_prop, not_exists, not_and]
    intro h' hh' hp_open
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hh
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hh'
    have hp_bd : p ∈ P.holes[i].2.boundary ℝ := Polygon.vertexSet_subset_boundary ℝ _ hp_h
    have hp_c' : planeToComplexL2 p ∈ (P.holes[j].2.map planeToComplexL2).interiorRegion := by
      simpa [Polygon.openEnclosedRegion_def] using hp_open
    rcases eq_or_ne i j with rfl | hij
    · have hp_bd_c : planeToComplexL2 p ∈ (P.holes[i].2.map planeToComplexL2).boundary ℝ := by
        rw [← Polygon.image_planeToComplexL2_boundary]
        exact mem_image_of_mem _ hp_bd
      exact (Polygon.mem_interiorRegion_iff.mp hp_c').2 hp_bd_c
    · have hdisj : Disjoint (P.holes[i].2.map planeToComplexL2).closedRegion
          (P.holes[j].2.map planeToComplexL2).closedRegion := by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact List.pairwise_iff_getElem.mp hP.2.2 i j hi hj hlt
        · exact (List.pairwise_iff_getElem.mp hP.2.2 j i hj hi hgt).symm
      have hp_c : planeToComplexL2 p ∈ (P.holes[i].2.map planeToComplexL2).closedRegion := by
        simpa [Polygon.enclosedRegion_eq_preimage_filledHull, Polygon.closedRegion_def] using hp_enc
      exact disjoint_left.mp hdisj hp_c
        ((P.holes[j].2.map planeToComplexL2).interiorRegion_subset_closedRegion hp_c')

/-- Disjoint sum indexing all corners of `P` across `P.outer` and `P.holes`. -/
abbrev cornerIndex (P : PolygonWithHoles) : Type :=
  Fin P.outerN ⊕ (Σ i : Fin P.holes.length, Fin (P.holes[i]).1)

/-- Corner position map `P.corner : P.cornerIndex → EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def corner (P : PolygonWithHoles) : P.cornerIndex → EuclideanSpace ℝ (Fin 2)
  | Sum.inl j => P.outer j
  | Sum.inr ⟨i, j⟩ => (P.holes[i]).2 j

private lemma sum_getElem_fst (l : List (Σ m : ℕ, Polygon (EuclideanSpace ℝ (Fin 2)) m)) :
    (∑ i : Fin l.length, l[i].1) = (l.map Sigma.fst).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    dsimp only [List.length_cons]
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons]
    have h0 : (a :: t)[(0 : Fin (t.length + 1))] = a := rfl
    have hs : ∀ i : Fin t.length, (a :: t)[i.succ] = t[i] := fun _ ↦ rfl
    simp only [h0, hs, ih]

/-- Exact cardinality of `P.cornerIndex` equals `P.numCorners`. -/
theorem card_cornerIndex (P : PolygonWithHoles) :
    Fintype.card P.cornerIndex = P.numCorners := by
  simp only [cornerIndex, numCorners_def, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_sigma]
  exact congrArg (P.outerN + ·) (sum_getElem_fst P.holes)

/-- The range of `P.corner` equals `P.vertexSet`. -/
theorem range_corner_eq_vertexSet (P : PolygonWithHoles) :
    range P.corner = P.vertexSet := by
  ext p
  simp only [mem_range, mem_vertexSet_iff, Polygon.mem_vertexSet_iff]
  constructor
  · rintro ⟨c, rfl⟩
    rcases c with j | ⟨i, j⟩
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr ⟨P.holes[i], List.getElem_mem i.isLt, j, rfl⟩
  · rintro (⟨j, rfl⟩ | ⟨h, hh, j, rfl⟩)
    · exact ⟨Sum.inl j, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hh
      exact ⟨Sum.inr ⟨⟨i, hi⟩, j⟩, rfl⟩

/-- For a simple polygon with holes, all corner indices map to pairwise distinct points in `ℝ²`. -/
theorem IsSimple.injective_corner {P : PolygonWithHoles} (hP : P.IsSimple) :
    Function.Injective P.corner := by
  rintro (j₁ | ⟨i₁, j₁⟩) (j₂ | ⟨i₂, j₂⟩) heq
  · congr 1
    refine hP.1.isSimple.injective ?_
    rw [Polygon.map_apply, Polygon.map_apply]
    exact congrArg planeToComplexL2 heq
  · exfalso
    have hj₁ : planeToComplexL2 (P.outer j₁) ∈ (P.outer.map planeToComplexL2).boundary ℝ := by
      rw [← Polygon.image_planeToComplexL2_boundary]
      exact mem_image_of_mem _
        (Polygon.vertexSet_subset_boundary ℝ _ (Polygon.apply_mem_vertexSet _ _))
    have hj₂ : planeToComplexL2 ((P.holes[i₂]).2 j₂) ∈
        (P.outer.map planeToComplexL2).interiorRegion := by
      have hh₂ := List.getElem_mem (l := P.holes) i₂.isLt
      have hcl : planeToComplexL2 ((P.holes[i₂]).2 j₂) ∈
          ((P.holes[i₂]).2.map planeToComplexL2).closedRegion := by
        rw [Polygon.closedRegion_def]
        exact TauCeti.subset_filledHull (by
          rw [← Polygon.image_planeToComplexL2_boundary]
          exact mem_image_of_mem _
            (Polygon.vertexSet_subset_boundary ℝ _ (Polygon.apply_mem_vertexSet _ _)))
      exact (hP.2.1 _ hh₂).2 hcl
    simp only [corner] at heq
    rw [heq] at hj₁
    exact (Polygon.mem_interiorRegion_iff.mp hj₂).2 hj₁
  · exfalso
    have hj₂ : planeToComplexL2 (P.outer j₂) ∈ (P.outer.map planeToComplexL2).boundary ℝ := by
      rw [← Polygon.image_planeToComplexL2_boundary]
      exact mem_image_of_mem _
        (Polygon.vertexSet_subset_boundary ℝ _ (Polygon.apply_mem_vertexSet _ _))
    have hj₁ : planeToComplexL2 ((P.holes[i₁]).2 j₁) ∈
        (P.outer.map planeToComplexL2).interiorRegion := by
      have hh₁ := List.getElem_mem (l := P.holes) i₁.isLt
      have hcl : planeToComplexL2 ((P.holes[i₁]).2 j₁) ∈
          ((P.holes[i₁]).2.map planeToComplexL2).closedRegion := by
        rw [Polygon.closedRegion_def]
        exact TauCeti.subset_filledHull (by
          rw [← Polygon.image_planeToComplexL2_boundary]
          exact mem_image_of_mem _
            (Polygon.vertexSet_subset_boundary ℝ _ (Polygon.apply_mem_vertexSet _ _)))
      exact (hP.2.1 _ hh₁).2 hcl
    simp only [corner] at heq
    rw [← heq] at hj₂
    exact (Polygon.mem_interiorRegion_iff.mp hj₁).2 hj₂
  · have hi : i₁ = i₂ := by
      by_contra hne
      have hdisj : Disjoint ((P.holes[i₁]).2.map planeToComplexL2).closedRegion
          ((P.holes[i₂]).2.map planeToComplexL2).closedRegion := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact List.pairwise_iff_getElem.mp hP.2.2 i₁.val i₂.val i₁.isLt i₂.isLt hlt
        · exact (List.pairwise_iff_getElem.mp hP.2.2 i₂.val i₁.val i₂.isLt i₁.isLt hgt).symm
      have h1 : planeToComplexL2 ((P.holes[i₁]).2 j₁) ∈
          ((P.holes[i₁]).2.map planeToComplexL2).closedRegion := by
        rw [Polygon.closedRegion_def]
        exact TauCeti.subset_filledHull (by
          rw [← Polygon.image_planeToComplexL2_boundary]
          exact mem_image_of_mem _
            (Polygon.vertexSet_subset_boundary ℝ _ (Polygon.apply_mem_vertexSet _ _)))
      have h2 : planeToComplexL2 ((P.holes[i₂]).2 j₂) ∈
          ((P.holes[i₂]).2.map planeToComplexL2).closedRegion := by
        rw [Polygon.closedRegion_def]
        exact TauCeti.subset_filledHull (by
          rw [← Polygon.image_planeToComplexL2_boundary]
          exact mem_image_of_mem _
            (Polygon.vertexSet_subset_boundary ℝ _ (Polygon.apply_mem_vertexSet _ _)))
      simp only [corner] at heq
      rw [heq] at h1
      exact disjoint_left.mp hdisj h1 h2
    subst hi
    have hj : j₁ = j₂ := by
      refine (hP.2.1 _ (List.getElem_mem i₁.isLt)).1.isSimple.injective ?_
      rw [Polygon.map_apply, Polygon.map_apply]
      exact congrArg planeToComplexL2 heq
    subst hj
    rfl

/-- For a simple polygon with holes, the number of distinct vertex points equals `P.numCorners`. -/
theorem IsSimple.ncard_vertexSet {P : PolygonWithHoles} (hP : P.IsSimple) :
    P.vertexSet.ncard = P.numCorners := by
  rw [← P.range_corner_eq_vertexSet, Set.ncard_range_of_injective hP.injective_corner,
    Nat.card_eq_fintype_card, P.card_cornerIndex]

/-- **General position** for a polygon with holes: no three distinct corners across `outer` and
`holes` are collinear (`Collinear ℝ ({p, q, r} : Set _)` fails for distinct vertices). -/
@[expose] def HasGeneralPosition (P : PolygonWithHoles) : Prop :=
  ∀ ⦃p q r : EuclideanSpace ℝ (Fin 2)⦄,
    p ∈ P.vertexSet → q ∈ P.vertexSet → r ∈ P.vertexSet →
    p ≠ q → q ≠ r → p ≠ r →
    ¬ Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `PolygonWithHoles.HasGeneralPosition`. -/
theorem hasGeneralPosition_def (P : PolygonWithHoles) :
    P.HasGeneralPosition =
      (∀ ⦃p q r : EuclideanSpace ℝ (Fin 2)⦄,
        p ∈ P.vertexSet → q ∈ P.vertexSet → r ∈ P.vertexSet →
        p ≠ q → q ≠ r → p ≠ r →
        ¬ Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2)))) :=
  rfl

/-- Characterization of `PolygonWithHoles.HasGeneralPosition`. -/
@[grind =]
theorem hasGeneralPosition_iff {P : PolygonWithHoles} :
    P.HasGeneralPosition ↔
      ∀ ⦃p q r : EuclideanSpace ℝ (Fin 2)⦄,
        p ∈ P.vertexSet → q ∈ P.vertexSet → r ∈ P.vertexSet →
        p ≠ q → q ≠ r → p ≠ r →
        ¬ Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2))) :=
  Iff.rfl

/-- For a simple polygon with holes, `HasGeneralPosition` is equivalent to non-collinearity of
every three distinct corner indices. -/
theorem IsSimple.hasGeneralPosition_iff_cornerIndex {P : PolygonWithHoles} (hP : P.IsSimple) :
    P.HasGeneralPosition ↔
      ∀ a b c : P.cornerIndex, a ≠ b → b ≠ c → a ≠ c →
        ¬ Collinear ℝ ({P.corner a, P.corner b, P.corner c} : Set (EuclideanSpace ℝ (Fin 2))) := by
  constructor
  · intro hgp a b c hab hbc hac
    exact hgp (P.range_corner_eq_vertexSet ▸ mem_range_self a)
      (P.range_corner_eq_vertexSet ▸ mem_range_self b)
      (P.range_corner_eq_vertexSet ▸ mem_range_self c)
      (fun h ↦ hab (hP.injective_corner h))
      (fun h ↦ hbc (hP.injective_corner h))
      (fun h ↦ hac (hP.injective_corner h))
  · intro hgp p q r hp hq hr hpq hqr hpr
    rw [← P.range_corner_eq_vertexSet] at hp hq hr
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    obtain ⟨c, rfl⟩ := hr
    exact hgp a b c (fun h ↦ hpq (congrArg P.corner h))
      (fun h ↦ hqr (congrArg P.corner h)) (fun h ↦ hpr (congrArg P.corner h))

/-- Construct a hole-free `PolygonWithHoles` from a planar polygon. -/
@[expose] def ofSimplePolygon {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    PolygonWithHoles where
  outerN := n
  outer := poly
  holes := []

/-- Definitional unfolding of `PolygonWithHoles.ofSimplePolygon`. -/
theorem ofSimplePolygon_def {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    ofSimplePolygon poly = ⟨n, poly, []⟩ :=
  rfl

@[simp]
theorem numCorners_ofSimplePolygon {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    (ofSimplePolygon poly).numCorners = n := by
  simp [ofSimplePolygon_def, numCorners_def]

@[simp]
theorem closedRegion_ofSimplePolygon {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    (ofSimplePolygon poly).closedRegion = poly.enclosedRegion := by
  simp [closedRegion_eq_enclosedRegion_sdiff, ofSimplePolygon_def]

@[simp]
theorem vertexSet_ofSimplePolygon {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    (ofSimplePolygon poly).vertexSet = poly.vertexSet := by
  simp [vertexSet_def, ofSimplePolygon_def]

theorem isSimple_ofSimplePolygon_iff {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    (ofSimplePolygon poly).IsSimple ↔ (poly.map planeToComplexL2).IsPositivelyOriented := by
  simp [ofSimplePolygon_def, isSimple_iff]

/-! ### Section 2: Topology, Measure, Area Subtraction, and Beer-Index Positivity -/

/-- For every polygon with holes `P`, `P.closedRegion` is closed in `ℝ²`. -/
theorem isClosed_closedRegion (P : PolygonWithHoles) : IsClosed P.closedRegion := by
  rw [closedRegion_eq_enclosedRegion_sdiff]
  refine P.outer.isClosed_enclosedRegion.sdiff ?_
  exact isOpen_iUnion fun h ↦ isOpen_iUnion fun _ ↦ h.2.isOpen_openEnclosedRegion

private lemma isCompact_outer_enclosedRegion (P : PolygonWithHoles) :
    IsCompact P.outer.enclosedRegion := by
  rw [Polygon.enclosedRegion_eq_preimage_filledHull, ← Polygon.closedRegion_def]
  exact planeToComplexL2.toHomeomorph.isCompact_preimage.mpr
    (P.outer.map planeToComplexL2).isCompact_closedRegion

/-- For every polygon with holes `P`, `P.closedRegion` is compact in `ℝ²`. -/
theorem isCompact_closedRegion (P : PolygonWithHoles) : IsCompact P.closedRegion :=
  P.isCompact_outer_enclosedRegion.of_isClosed_subset P.isClosed_closedRegion
    P.closedRegion_subset_outer

/-- For every polygon with holes `P`, `P.closedRegion` is Borel measurable. -/
theorem measurableSet_closedRegion (P : PolygonWithHoles) : MeasurableSet P.closedRegion :=
  P.isClosed_closedRegion.measurableSet

/-- For every polygon with holes `P`, `volume P.closedRegion ≠ ⊤`. -/
theorem volume_closedRegion_ne_top (P : PolygonWithHoles) : volume P.closedRegion ≠ ⊤ :=
  P.isCompact_closedRegion.measure_lt_top.ne

/-- For any simple polygon with holes `P`, the interior of `P.closedRegion` is nonempty. -/
theorem IsSimple.nonempty_interior_closedRegion {P : PolygonWithHoles} (hP : P.IsSimple) :
    (interior P.closedRegion).Nonempty := by
  have : NeZero P.outerN := hP.outer_neZero
  let polyC := P.outer.map planeToComplexL2
  let K : Set ℂ := ⋃ h ∈ P.holes, (h.2.map planeToComplexL2).closedRegion
  have hK_closed : IsClosed K := by
    refine P.holes.finite_toSet.isClosed_biUnion fun h _ ↦ ?_
    exact (h.2.map planeToComplexL2).isClosed_closedRegion
  have hK_sub : K ⊆ polyC.interiorRegion := by
    refine iUnion₂_subset fun h hh ↦ (hP.2.1 h hh).2
  have hz₀_notMem_bdry : polyC.edgePath ℝ 0 (1 / 2) ∈ polyC.boundary ℝ :=
    Polygon.mem_boundary_iff.mpr ⟨0, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hz₀_notMem_K : polyC.edgePath ℝ 0 (1 / 2) ∉ K := fun hmem ↦
    (Polygon.mem_interiorRegion_iff.mp (hK_sub hmem)).2 hz₀_notMem_bdry
  have hK_compl_nhds : Kᶜ ∈ 𝓝 (polyC.edgePath ℝ 0 (1 / 2)) :=
    hK_closed.isOpen_compl.mem_nhds hz₀_notMem_K
  have hcont : ContinuousAt
      (fun r : ℝ ↦ polyC.edgePath ℝ 0 (1 / 2) + r • (Complex.I * polyC.outVec 0)) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hev_K : ∀ᶠ r : ℝ in 𝓝[>] 0,
      polyC.edgePath ℝ 0 (1 / 2) + r • (Complex.I * polyC.outVec 0) ∉ K := by
    have h0 : polyC.edgePath ℝ 0 (1 / 2) + (0 : ℝ) • (Complex.I * polyC.outVec 0) =
        polyC.edgePath ℝ 0 (1 / 2) := by simp
    exact (hcont.tendsto.mono_left nhdsWithin_le_nhds) (h0 ▸ hK_compl_nhds)
  have hev_int := hP.1.left_eventually_mem_interiorRegion 0 (1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨r, hr_int, hr_notK⟩ := (hev_int.and hev_K).exists
  set w := planeToComplexL2.symm
    (polyC.edgePath ℝ 0 (1 / 2) + r • (Complex.I * polyC.outVec 0))
  have hw_open : w ∈ P.outer.openEnclosedRegion \ ⋃ h ∈ P.holes, h.2.enclosedRegion := by
    refine ⟨?_, ?_⟩
    · simpa [w, Polygon.openEnclosedRegion_def] using hr_int
    · simp only [mem_iUnion, exists_prop, not_exists, not_and]
      intro h hh hw_h
      apply hr_notK
      refine mem_iUnion₂.mpr ⟨h, hh, ?_⟩
      simpa [w, Polygon.enclosedRegion_eq_preimage_filledHull, Polygon.closedRegion_def] using hw_h
  have hsub : P.outer.openEnclosedRegion \ ⋃ h ∈ P.holes, h.2.enclosedRegion ⊆
      interior P.closedRegion := by
    refine interior_maximal ?_ (P.outer.isOpen_openEnclosedRegion.sdiff
      (P.holes.finite_toSet.isClosed_biUnion fun h _ ↦ h.2.isClosed_enclosedRegion))
    intro x hx
    rw [closedRegion_eq_enclosedRegion_sdiff]
    refine ⟨by rw [Polygon.enclosedRegion_def]; exact Or.inl hx.1, fun hxU ↦ hx.2 ?_⟩
    simp only [mem_iUnion, exists_prop] at hxU ⊢
    obtain ⟨h, hh, hxo⟩ := hxU
    exact ⟨h, hh, by rw [Polygon.enclosedRegion_def]; exact Or.inl hxo⟩
  exact ⟨w, hsub hw_open⟩

/-- For any simple polygon with holes `P`, `0 < volume.real P.closedRegion`. -/
theorem IsSimple.measureReal_closedRegion_pos {P : PolygonWithHoles} (hP : P.IsSimple) :
    0 < volume.real P.closedRegion := by
  obtain ⟨x, hx⟩ := hP.nonempty_interior_closedRegion
  have hpos : 0 < volume (interior P.closedRegion) :=
    isOpen_interior.measure_pos volume ⟨x, hx⟩
  have hsub : interior P.closedRegion ⊆ P.closedRegion := interior_subset
  exact lt_of_lt_of_le
    (ENNReal.toReal_pos hpos.ne'
      (lt_of_le_of_lt (measure_mono hsub) P.isCompact_closedRegion.measure_lt_top).ne)
    (measureReal_mono hsub P.volume_closedRegion_ne_top)

private lemma sum_getElem_signedArea :
    ∀ l : List (Σ m : ℕ, Polygon (EuclideanSpace ℝ (Fin 2)) m),
      (∑ i : Fin l.length, l[i.val].2.signedArea stdPlaneOrientation) =
        (l.map fun h ↦ h.2.signedArea stdPlaneOrientation).sum
  | [] => by simp
  | a :: t => by
    dsimp only [List.length_cons]
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← sum_getElem_signedArea t]
    rfl

/-- Exact planar Lebesgue area subtraction formula for any simple polygon with holes:
`volume.real P.closedRegion = P.outer.signedArea stdPlaneOrientation -
(P.holes.map fun h ↦ h.2.signedArea stdPlaneOrientation).sum`. -/
theorem IsSimple.measureReal_closedRegion_eq {P : PolygonWithHoles} (hP : P.IsSimple) :
    volume.real P.closedRegion =
      P.outer.signedArea stdPlaneOrientation -
        (P.holes.map fun h ↦ h.2.signedArea stdPlaneOrientation).sum := by
  have : NeZero P.outerN := hP.outer_neZero
  let H : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ h ∈ P.holes, h.2.openEnclosedRegion
  have hH_sub : H ⊆ P.outer.enclosedRegion := by
    refine iUnion₂_subset fun h hh p hp ↦ ?_
    rw [Polygon.enclosedRegion_def]
    refine Or.inl (hP.hole_enclosedRegion_subset_openEnclosedRegion hh ?_)
    rw [Polygon.enclosedRegion_def]; exact Or.inl hp
  have hH_meas : MeasurableSet H :=
    MeasurableSet.biUnion P.holes.finite_toSet.countable
      fun h _ ↦ h.2.isOpen_openEnclosedRegion.measurableSet
  have hU_fin : volume P.outer.enclosedRegion ≠ ⊤ :=
    P.isCompact_outer_enclosedRegion.measure_lt_top.ne
  rw [closedRegion_eq_enclosedRegion_sdiff]
  change volume.real (P.outer.enclosedRegion \ H) = _
  rw [measureReal_sdiff hH_sub hH_meas hU_fin,
    hP.outer_isSimple.measureReal_enclosedRegion_eq_signedArea_of_isPositivelyOriented hP.1]
  congr 1
  have hH_idx : H = ⋃ i : Fin P.holes.length, (P.holes[i]).2.openEnclosedRegion := by
    ext p
    simp only [H, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨h, hh, hp⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hh
      exact ⟨⟨i, hi⟩, hp⟩
    · rintro ⟨i, hp⟩
      exact ⟨P.holes[i], List.getElem_mem i.isLt, hp⟩
  have hdisj_idx : Pairwise fun i j : Fin P.holes.length ↦
      Disjoint (P.holes[i]).2.openEnclosedRegion (P.holes[j]).2.openEnclosedRegion := by
    intro i j hij
    have hdisjC : Disjoint ((P.holes[i]).2.map planeToComplexL2).closedRegion
        ((P.holes[j]).2.map planeToComplexL2).closedRegion := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hP.2.2 i.val j.val i.isLt j.isLt hlt
      · exact (List.pairwise_iff_getElem.mp hP.2.2 j.val i.val j.isLt i.isLt hgt).symm
    rw [disjoint_left]
    intro p hpi hpj
    have hpi' : planeToComplexL2 p ∈ ((P.holes[i]).2.map planeToComplexL2).closedRegion :=
      ((P.holes[i]).2.map planeToComplexL2).interiorRegion_subset_closedRegion
        (by simpa [Polygon.openEnclosedRegion_def] using hpi)
    have hpj' : planeToComplexL2 p ∈ ((P.holes[j]).2.map planeToComplexL2).closedRegion :=
      ((P.holes[j]).2.map planeToComplexL2).interiorRegion_subset_closedRegion
        (by simpa [Polygon.openEnclosedRegion_def] using hpj)
    exact disjoint_left.mp hdisjC hpi' hpj'
  have hmeas_idx : ∀ i : Fin P.holes.length,
      MeasurableSet (P.holes[i]).2.openEnclosedRegion := fun i ↦
    (P.holes[i]).2.isOpen_openEnclosedRegion.measurableSet
  have hfin_idx : ∀ i : Fin P.holes.length,
      volume (P.holes[i]).2.openEnclosedRegion ≠ ⊤ := fun i ↦ by
    refine (lt_of_le_of_lt (measure_mono fun p hp ↦ ?_) (lt_top_iff_ne_top.mpr hU_fin)).ne
    rw [Polygon.enclosedRegion_def]
    refine Or.inl (hP.hole_enclosedRegion_subset_openEnclosedRegion (List.getElem_mem i.isLt) ?_)
    rw [Polygon.enclosedRegion_def]; exact Or.inl hp
  have hsum_eq :
      (∑ i : Fin P.holes.length, volume.real (P.holes[i]).2.openEnclosedRegion) =
        (P.holes.map fun h ↦ h.2.signedArea stdPlaneOrientation).sum := by
    have hterm : ∀ i : Fin P.holes.length,
        volume.real (P.holes[i]).2.openEnclosedRegion =
          (P.holes[i]).2.signedArea stdPlaneOrientation := by
      intro i
      have hh : P.holes[i.val] ∈ P.holes := List.getElem_mem i.isLt
      have h3 : 3 ≤ P.holes[i.val].1 := hP.hole_three_le hh
      have : NeZero P.holes[i.val].1 := ⟨by omega⟩
      change volume.real P.holes[i.val].2.openEnclosedRegion =
        P.holes[i.val].2.signedArea stdPlaneOrientation
      rw [← Polygon.measureReal_enclosedRegion_eq_open,
        (hP.hole_isSimple hh).measureReal_enclosedRegion_eq_signedArea_of_isPositivelyOriented
          (hP.2.1 _ hh).1]
    simp_rw [hterm]
    exact sum_getElem_signedArea P.holes
  rw [hH_idx, measureReal_iUnion_fintype hdisj_idx hmeas_idx hfin_idx, hsum_eq]

/-- Every simple polygon with holes has strictly positive Beer index. -/
theorem IsSimple.beerIndex_pos {P : PolygonWithHoles} (hP : P.IsSimple) :
    0 < beerIndex P.closedRegion :=
  beerIndex_pos_of_isClosed_nonempty_interior P.isClosed_closedRegion
    P.volume_closedRegion_ne_top hP.nonempty_interior_closedRegion

end PolygonWithHoles

/-! ### Section 3: Orientation Bridge and Planar Witnesses -/

/-- Every strictly positively convex polygon in `ℝ²` maps under `planeToComplexL2` to a positively
oriented simple polygon in `ℂ`. -/
theorem isPositivelyOriented_map_planeToComplexL2_of_isStrictlyPosConvex {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) :
    (poly.map planeToComplexL2).IsPositivelyOriented := by
  have : NeZero n := ⟨by have := h.three_le; omega⟩
  rw [Polygon.IsSimple.isPositivelyOriented_iff_jordanSign_eq_one
    (h.isSimple.map_planeToComplexL2)]
  have hs_pos := h.signedArea_pos
  have heq := h.isSimple.signedArea_eq_jordanSign_mul_measureReal_enclosedRegion
  have habs := h.isSimple.measureReal_enclosedRegion_eq_abs_signedArea
  rw [abs_of_pos hs_pos] at habs
  rw [habs] at heq
  have hcast :
      ((TauCeti.Contour.jordanSign (poly.map planeToComplexL2).boundaryParam 0 n : ℤ) : ℝ) =
        1 := by
    have hmul :
        (((TauCeti.Contour.jordanSign (poly.map planeToComplexL2).boundaryParam 0 n : ℤ) : ℝ) *
          poly.signedArea stdPlaneOrientation) =
          1 * poly.signedArea stdPlaneOrientation := by
      linarith
    exact mul_right_cancel₀ hs_pos.ne' hmul
  exact Int.cast_eq_one.mp hcast

section Witnesses

private lemma not_collinear_of_areaForm_ne_zero {p q r : EuclideanSpace ℝ (Fin 2)}
    (hdet : stdPlaneOrientation.areaForm (q -ᵥ p) (r -ᵥ p) ≠ 0) :
    ¬ Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hind := (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent p q r).mp hdet
  have hnot := affineIndependent_iff_not_collinear.mp hind
  have hrange : range ![p, q, r] = {p, q, r} := by
    ext x
    simp only [mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, mem_insert_iff, mem_singleton_iff]
    tauto
  rwa [hrange] at hnot

private lemma not_collinear_of_intDet_ne_zero {N : ℕ} (pts : Fin N → ℤ × ℤ)
    (hdet : ∀ a b c : Fin N, a ≠ b → b ≠ c → a ≠ c →
      ((pts b).1 - (pts a).1) * ((pts c).2 - (pts a).2) -
        ((pts b).2 - (pts a).2) * ((pts c).1 - (pts a).1) ≠ 0)
    (a b c : Fin N) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ¬ Collinear ℝ
      ({(!₂[((pts a).1 : ℝ), ((pts a).2 : ℝ)] : EuclideanSpace ℝ (Fin 2)),
        !₂[((pts b).1 : ℝ), ((pts b).2 : ℝ)],
        !₂[((pts c).1 : ℝ), ((pts c).2 : ℝ)]} : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine not_collinear_of_areaForm_ne_zero ?_
  rw [stdPlaneOrientation_areaForm_apply]
  simp only [vsub_eq_sub, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact_mod_cast hdet a b c hab hbc hac

private lemma isStrictlyPosConvex_four_of_pos {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h02 : 0 < stdPlaneOrientation.areaForm (poly 1 - poly 0) (poly 2 - poly 0))
    (h03 : 0 < stdPlaneOrientation.areaForm (poly 1 - poly 0) (poly 3 - poly 0))
    (h10 : 0 < stdPlaneOrientation.areaForm (poly 2 - poly 1) (poly 0 - poly 1))
    (h13 : 0 < stdPlaneOrientation.areaForm (poly 2 - poly 1) (poly 3 - poly 1))
    (h20 : 0 < stdPlaneOrientation.areaForm (poly 3 - poly 2) (poly 0 - poly 2))
    (h21 : 0 < stdPlaneOrientation.areaForm (poly 3 - poly 2) (poly 1 - poly 2))
    (h31 : 0 < stdPlaneOrientation.areaForm (poly 0 - poly 3) (poly 1 - poly 3))
    (h32 : 0 < stdPlaneOrientation.areaForm (poly 0 - poly 3) (poly 2 - poly 3)) :
    poly.IsStrictlyPosConvex stdPlaneOrientation := by
  refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub]
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hki hkr ⊢
  all_goals first
    | exact (hki rfl).elim
    | exact (hkr (by decide)).elim
    | assumption

/-- Hole-free unit square `[0, 1]^2` as a `PolygonWithHoles`. -/
noncomputable def unitSquareWithHoles : PolygonWithHoles :=
  PolygonWithHoles.ofSimplePolygon Polygon.unitSquarePolygon

theorem isSimple_unitSquareWithHoles : unitSquareWithHoles.IsSimple := by
  rw [unitSquareWithHoles, PolygonWithHoles.isSimple_ofSimplePolygon_iff]
  exact isPositivelyOriented_map_planeToComplexL2_of_isStrictlyPosConvex
    Polygon.isStrictlyPosConvex_unitSquarePolygon

theorem numCorners_unitSquareWithHoles : unitSquareWithHoles.numCorners = 4 := by
  simp [unitSquareWithHoles]

theorem measureReal_closedRegion_unitSquareWithHoles :
    volume.real unitSquareWithHoles.closedRegion = 1 := by
  simp [unitSquareWithHoles, Polygon.measureReal_enclosedRegion_unitSquarePolygon]

theorem beerIndex_unitSquareWithHoles :
    beerIndex unitSquareWithHoles.closedRegion = 1 := by
  simp [unitSquareWithHoles, beerIndex_unitSquarePolygon]

private def unitSqIntPts : Fin 4 → ℤ × ℤ :=
  ![(0, 0), (1, 0), (1, 1), (0, 1)]

private lemma unitSqIntPts_det_ne_zero :
    ∀ a b c : Fin 4, a ≠ b → b ≠ c → a ≠ c →
      ((unitSqIntPts b).1 - (unitSqIntPts a).1) * ((unitSqIntPts c).2 - (unitSqIntPts a).2) -
        ((unitSqIntPts b).2 - (unitSqIntPts a).2) *
          ((unitSqIntPts c).1 - (unitSqIntPts a).1) ≠ 0 := by
  decide

theorem hasGeneralPosition_unitSquareWithHoles : unitSquareWithHoles.HasGeneralPosition := by
  rw [isSimple_unitSquareWithHoles.hasGeneralPosition_iff_cornerIndex]
  rintro (a | ⟨i, _⟩) (b | ⟨i, _⟩) (c | ⟨i, _⟩) hab hbc hac
  · have ha : unitSquareWithHoles.corner (Sum.inl a) =
        !₂[((unitSqIntPts a).1 : ℝ), ((unitSqIntPts a).2 : ℝ)] := by
      fin_cases a <;> ext k <;> fin_cases k <;>
        simp [PolygonWithHoles.corner, unitSquareWithHoles, PolygonWithHoles.ofSimplePolygon_def,
          unitSqIntPts]
    have hb : unitSquareWithHoles.corner (Sum.inl b) =
        !₂[((unitSqIntPts b).1 : ℝ), ((unitSqIntPts b).2 : ℝ)] := by
      fin_cases b <;> ext k <;> fin_cases k <;>
        simp [PolygonWithHoles.corner, unitSquareWithHoles, PolygonWithHoles.ofSimplePolygon_def,
          unitSqIntPts]
    have hc : unitSquareWithHoles.corner (Sum.inl c) =
        !₂[((unitSqIntPts c).1 : ℝ), ((unitSqIntPts c).2 : ℝ)] := by
      fin_cases c <;> ext k <;> fin_cases k <;>
        simp [PolygonWithHoles.corner, unitSquareWithHoles, PolygonWithHoles.ofSimplePolygon_def,
          unitSqIntPts]
    rw [ha, hb, hc]
    exact not_collinear_of_intDet_ne_zero unitSqIntPts unitSqIntPts_det_ne_zero a b c
      (fun h ↦ hab (congrArg Sum.inl h)) (fun h ↦ hbc (congrArg Sum.inl h))
      (fun h ↦ hac (congrArg Sum.inl h))
  all_goals exact Fin.elim0 i

private def bigSquarePolygon : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[(0 : ℝ), 0], !₂[4, 0], !₂[4, 4], !₂[0, 4]]⟩

private lemma isStrictlyPosConvex_bigSquarePolygon :
    bigSquarePolygon.IsStrictlyPosConvex stdPlaneOrientation := by
  refine isStrictlyPosConvex_four_of_pos ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [bigSquarePolygon, stdPlaneOrientation_areaForm_apply]

private lemma bigSquarePolygon_enclosedRegion_eq :
    bigSquarePolygon.enclosedRegion =
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc 0 4 ∧ p 1 ∈ Icc 0 4} := by
  rw [isStrictlyPosConvex_bigSquarePolygon.enclosedRegion_eq_hull, Polygon.hull_def]
  refine Subset.antisymm (convexHull_min ?_ ?_) ?_
  · rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [bigSquarePolygon]
  · intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq, mem_Icc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  · intro p hp
    simp only [mem_ofPred_eq, mem_Icc] at hp
    let w : Fin 4 → ℝ :=
      ![(1 - p 0 / 4) * (1 - p 1 / 4), (p 0 / 4) * (1 - p 1 / 4),
        (p 0 / 4) * (p 1 / 4), (1 - p 0 / 4) * (p 1 / 4)]
    have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦ by
      fin_cases i <;> dsimp [w] <;> nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
    have hw_sum : ∑ i : Fin 4, w i = 1 := by
      simp [Fin.sum_univ_four, w]; ring
    have hp_eq : Finset.univ.affineCombination ℝ bigSquarePolygon.vertices w = p := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, Fin.sum_univ_four]
      ext k; fin_cases k <;>
        · simp [bigSquarePolygon, w]; ring
    rw [← hp_eq]
    exact affineCombination_mem_convexHull (fun i _ ↦ hw_nonneg i) hw_sum

private lemma bigSquarePolygon_openEnclosedRegion_eq :
    bigSquarePolygon.openEnclosedRegion =
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Ioo 0 4 ∧ p 1 ∈ Ioo 0 4} := by
  rw [← isStrictlyPosConvex_bigSquarePolygon.isSimple.interior_enclosedRegion,
    bigSquarePolygon_enclosedRegion_eq]
  refine Subset.antisymm ?_ (interior_maximal (fun p hp ↦ ⟨Ioo_subset_Icc_self hp.1,
      Ioo_subset_Icc_self hp.2⟩) ?_)
  · intro p hp
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    have hmem : ∀ s ∈ Ioo (-r / 2) (r / 2), p + !₂[s, 0] ∈ Metric.ball p r ∧
        p + !₂[0, s] ∈ Metric.ball p r := by
      intro s hs
      have hsr : s ^ 2 < (r / 2) ^ 2 := by
        have habs : |s| < r / 2 := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hsq : |s| ^ 2 < (r / 2) ^ 2 :=
          sq_lt_sq' (by linarith [abs_nonneg s]) habs
        rwa [sq_abs] at hsq
      have h1 : ‖(!₂[s, 0] : EuclideanSpace ℝ (Fin 2))‖ < r := by
        rw [EuclideanSpace.norm_eq, Real.sqrt_lt' hr, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
          sq (0 : ℝ), mul_zero, add_zero]
        nlinarith
      have h2 : ‖(!₂[0, s] : EuclideanSpace ℝ (Fin 2))‖ < r := by
        rw [EuclideanSpace.norm_eq, Real.sqrt_lt' hr, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
          sq (0 : ℝ), mul_zero, zero_add]
        nlinarith
      exact ⟨by simpa [Metric.mem_ball, dist_eq_norm] using h1,
        by simpa [Metric.mem_ball, dist_eq_norm] using h2⟩
    have hp0_l : 0 < p 0 := by
      have hm := interior_subset (hball (hmem (-r / 4) ⟨by linarith, by linarith⟩).1)
      have := hm.1.1; simp at this; linarith
    have hp0_u : p 0 < 4 := by
      have hm := interior_subset (hball (hmem (r / 4) ⟨by linarith, by linarith⟩).1)
      have := hm.1.2; simp at this; linarith
    have hp1_l : 0 < p 1 := by
      have hm := interior_subset (hball (hmem (-r / 4) ⟨by linarith, by linarith⟩).2)
      have := hm.2.1; simp at this; linarith
    have hp1_u : p 1 < 4 := by
      have hm := interior_subset (hball (hmem (r / 4) ⟨by linarith, by linarith⟩).2)
      have := hm.2.2; simp at this; linarith
    exact ⟨⟨hp0_l, hp0_u⟩, ⟨hp1_l, hp1_u⟩⟩
  · have hc0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    exact (isOpen_Ioo.preimage hc0).inter (isOpen_Ioo.preimage hc1)

private def smallSquareHole : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[(1 : ℝ), 1], !₂[2, 1], !₂[2, 2], !₂[1, 2]]⟩

private lemma isStrictlyPosConvex_smallSquareHole :
    smallSquareHole.IsStrictlyPosConvex stdPlaneOrientation := by
  refine isStrictlyPosConvex_four_of_pos ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [smallSquareHole, stdPlaneOrientation_areaForm_apply]
  all_goals norm_num

private lemma smallSquareHole_enclosedRegion_eq :
    smallSquareHole.enclosedRegion =
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc 1 2 ∧ p 1 ∈ Icc 1 2} := by
  rw [isStrictlyPosConvex_smallSquareHole.enclosedRegion_eq_hull, Polygon.hull_def]
  refine Subset.antisymm (convexHull_min ?_ ?_) ?_
  · rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [smallSquareHole]
  · intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq, mem_Icc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  · intro p hp
    simp only [mem_ofPred_eq, mem_Icc] at hp
    let w : Fin 4 → ℝ :=
      ![(2 - p 0) * (2 - p 1), (p 0 - 1) * (2 - p 1),
        (p 0 - 1) * (p 1 - 1), (2 - p 0) * (p 1 - 1)]
    have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦ by
      fin_cases i <;> dsimp [w] <;> nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
    have hw_sum : ∑ i : Fin 4, w i = 1 := by
      simp [Fin.sum_univ_four, w]; ring
    have hp_eq : Finset.univ.affineCombination ℝ smallSquareHole.vertices w = p := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, Fin.sum_univ_four]
      ext k; fin_cases k <;>
        · simp [smallSquareHole, w]; ring
    rw [← hp_eq]
    exact affineCombination_mem_convexHull (fun i _ ↦ hw_nonneg i) hw_sum

private lemma smallSquareHole_openEnclosedRegion_eq :
    smallSquareHole.openEnclosedRegion =
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Ioo 1 2 ∧ p 1 ∈ Ioo 1 2} := by
  rw [← isStrictlyPosConvex_smallSquareHole.isSimple.interior_enclosedRegion,
    smallSquareHole_enclosedRegion_eq]
  refine Subset.antisymm ?_ (interior_maximal (fun p hp ↦ ⟨Ioo_subset_Icc_self hp.1,
      Ioo_subset_Icc_self hp.2⟩) ?_)
  · intro p hp
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    have h1 : ‖(!₂[r / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ < r := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_lt' hr, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
        sq (0 : ℝ), mul_zero, add_zero]
      nlinarith
    have hn1 : ‖(!₂[-r / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ < r := by
      have heq : (!₂[-r / 2, 0] : EuclideanSpace ℝ (Fin 2)) = - !₂[r / 2, 0] := by
        ext k; fin_cases k <;> simp; ring
      rw [heq, norm_neg]; exact h1
    have h2 : ‖(!₂[0, r / 2] : EuclideanSpace ℝ (Fin 2))‖ < r := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_lt' hr, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
        sq (0 : ℝ), mul_zero, zero_add]
      nlinarith
    have hn2 : ‖(!₂[0, -r / 2] : EuclideanSpace ℝ (Fin 2))‖ < r := by
      have heq : (!₂[0, -r / 2] : EuclideanSpace ℝ (Fin 2)) = - !₂[0, r / 2] := by
        ext k; fin_cases k <;> simp; ring
      rw [heq, norm_neg]; exact h2
    have hmem : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < r →
        p + u ∈ {q : EuclideanSpace ℝ (Fin 2) | q 0 ∈ Icc 1 2 ∧ q 1 ∈ Icc 1 2} := fun u hu ↦
      interior_subset (hball (by simpa [dist_eq_norm] using hu))
    have ha := hmem !₂[-r / 2, 0] hn1
    have hb := hmem !₂[r / 2, 0] h1
    have hc := hmem !₂[0, -r / 2] hn2
    have hd := hmem !₂[0, r / 2] h2
    simp only [mem_ofPred_eq, mem_Icc, PiLp.add_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at ha hb hc hd
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · have hc0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    exact (isOpen_Ioo.preimage hc0).inter (isOpen_Ioo.preimage hc1)

/-- The punctured square `[0, 4]^2 \ (1, 2)^2` represented as a `PolygonWithHoles`. -/
def puncturedSquare : PolygonWithHoles where
  outerN := 4
  outer := bigSquarePolygon
  holes := [⟨4, smallSquareHole⟩]

theorem numCorners_puncturedSquare : puncturedSquare.numCorners = 8 := by
  simp [puncturedSquare, PolygonWithHoles.numCorners_def]

theorem isSimple_puncturedSquare : puncturedSquare.IsSimple := by
  refine ⟨isPositivelyOriented_map_planeToComplexL2_of_isStrictlyPosConvex
      isStrictlyPosConvex_bigSquarePolygon, ?_, by simp [puncturedSquare]⟩
  intro h hh
  simp only [puncturedSquare, List.mem_singleton] at hh
  subst hh
  refine ⟨isPositivelyOriented_map_planeToComplexL2_of_isStrictlyPosConvex
      isStrictlyPosConvex_smallSquareHole, ?_⟩
  intro z hz
  have hz' : planeToComplexL2.symm z ∈ smallSquareHole.enclosedRegion := by
    simpa [Polygon.enclosedRegion_eq_preimage_filledHull, Polygon.closedRegion_def] using hz
  rw [smallSquareHole_enclosedRegion_eq] at hz'
  have ho : planeToComplexL2.symm z ∈ bigSquarePolygon.openEnclosedRegion := by
    rw [bigSquarePolygon_openEnclosedRegion_eq]
    exact ⟨⟨by linarith [hz'.1.1], by linarith [hz'.1.2]⟩,
      ⟨by linarith [hz'.2.1], by linarith [hz'.2.2]⟩⟩
  dsimp [puncturedSquare]
  simpa [Polygon.openEnclosedRegion_def] using ho

theorem closedRegion_puncturedSquare :
    puncturedSquare.closedRegion =
      {p : EuclideanSpace ℝ (Fin 2) |
        p 0 ∈ Icc 0 4 ∧ p 1 ∈ Icc 0 4 ∧ ¬ (p 0 ∈ Ioo 1 2 ∧ p 1 ∈ Ioo 1 2)} := by
  rw [PolygonWithHoles.closedRegion_eq_enclosedRegion_sdiff]
  have hU : (⋃ h ∈ puncturedSquare.holes, h.2.openEnclosedRegion) =
      smallSquareHole.openEnclosedRegion := by
    ext x; simp [puncturedSquare]
  change puncturedSquare.outer.enclosedRegion \
      (⋃ h ∈ puncturedSquare.holes, h.2.openEnclosedRegion) = _
  rw [hU]
  dsimp [puncturedSquare]
  rw [bigSquarePolygon_enclosedRegion_eq, smallSquareHole_openEnclosedRegion_eq]
  ext p
  simp only [mem_ofPred_eq, mem_sdiff, not_and]
  tauto

theorem measureReal_closedRegion_puncturedSquare :
    volume.real puncturedSquare.closedRegion = 15 := by
  rw [isSimple_puncturedSquare.measureReal_closedRegion_eq]
  simp only [puncturedSquare, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hbig : bigSquarePolygon.signedArea stdPlaneOrientation = 16 := by
    rw [Polygon.signedArea_def,
      Polygon.shoelace_four_eq_diag stdPlaneOrientation.areaForm_apply_self]
    simp [bigSquarePolygon, stdPlaneOrientation_areaForm_apply]
    norm_num
  have hsmall : smallSquareHole.signedArea stdPlaneOrientation = 1 := by
    rw [Polygon.signedArea_def,
      Polygon.shoelace_four_eq_diag stdPlaneOrientation.areaForm_apply_self]
    simp [smallSquareHole, stdPlaneOrientation_areaForm_apply]
    norm_num
  rw [hbig, hsmall]
  norm_num

/-- `[0, 4]^2 \ (1, 2)^2` fails `HasGeneralPosition` because `(0, 0)`, `(1, 1)`, and `(2, 2)` are
collinear. -/
theorem not_hasGeneralPosition_puncturedSquare : ¬ puncturedSquare.HasGeneralPosition := by
  intro hgp
  have h0 : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ puncturedSquare.vertexSet := by
    rw [PolygonWithHoles.mem_vertexSet_iff]
    exact Or.inl ⟨(0 : Fin 4), rfl⟩
  have h1 : (!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈ puncturedSquare.vertexSet := by
    rw [PolygonWithHoles.mem_vertexSet_iff]
    exact Or.inr ⟨⟨4, smallSquareHole⟩, by simp [puncturedSquare], (0 : Fin 4), rfl⟩
  have h2 : (!₂[(2 : ℝ), 2] : EuclideanSpace ℝ (Fin 2)) ∈ puncturedSquare.vertexSet := by
    rw [PolygonWithHoles.mem_vertexSet_iff]
    exact Or.inr ⟨⟨4, smallSquareHole⟩, by simp [puncturedSquare], (2 : Fin 4), rfl⟩
  have h01 : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[1, 1] := by
    intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp at this
  have h12 : (!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[2, 2] := by
    intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp at this
  have h02 : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[2, 2] := by
    intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp at this
  apply hgp h0 h1 h2 h01 h12 h02
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨!₂[0, 0], !₂[1, 1], ?_⟩
  intro p hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · refine ⟨2, ?_⟩
    ext k; fin_cases k <;> simp

theorem beerIndex_puncturedSquare_pos : 0 < beerIndex puncturedSquare.closedRegion :=
  isSimple_puncturedSquare.beerIndex_pos

theorem beerIndex_puncturedSquare_lt_one : beerIndex puncturedSquare.closedRegion < 1 := by
  refine beerIndex_lt_one_of_isClosed_not_convex_interior
    puncturedSquare.isClosed_closedRegion
    (by rw [measureReal_closedRegion_puncturedSquare]; norm_num)
    puncturedSquare.volume_closedRegion_ne_top ?_
  let p₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 3 / 2]
  let q₀ : EuclideanSpace ℝ (Fin 2) := !₂[5 / 2, 3 / 2]
  have hsub_int : {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Ioo 0 4 ∧ p 1 ∈ Ioo 0 4 ∧
        ¬ (p 0 ∈ Icc 1 2 ∧ p 1 ∈ Icc 1 2)} ⊆ interior puncturedSquare.closedRegion := by
    refine interior_maximal (fun p hp ↦ ?_) ?_
    · rw [closedRegion_puncturedSquare]
      exact ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1,
        fun h ↦ hp.2.2 ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩⟩
    · have hc0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
        PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
      have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
        PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
      exact (isOpen_Ioo.preimage hc0).inter ((isOpen_Ioo.preimage hc1).inter
        ((isClosed_Icc.preimage hc0).inter (isClosed_Icc.preimage hc1)).isOpen_compl)
  have hp₀ : p₀ ∈ interior puncturedSquare.closedRegion := hsub_int (by
    simp only [mem_ofPred_eq, mem_Ioo, mem_Icc, p₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, fun h ↦ by linarith [h.1.1]⟩)
  have hq₀ : q₀ ∈ interior puncturedSquare.closedRegion := hsub_int (by
    simp only [mem_ofPred_eq, mem_Ioo, mem_Icc, q₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, fun h ↦ by linarith [h.1.2]⟩)
  refine ⟨p₀, hp₀, q₀, hq₀, fun hseg ↦ ?_⟩
  have hmid : midpoint ℝ p₀ q₀ ∈ puncturedSquare.closedRegion := hseg (midpoint_mem_segment p₀ q₀)
  rw [closedRegion_puncturedSquare] at hmid
  apply hmid.2.2
  simp only [midpoint_eq_smul_add, invOf_eq_inv, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    p₀, q₀, Matrix.cons_val_zero, Matrix.cons_val_one, mem_Ioo]
  constructor <;> constructor <;> norm_num

private def generalHoleTriangle : Polygon (EuclideanSpace ℝ (Fin 2)) 3 :=
  ⟨![!₂[(1 : ℝ), 2], !₂[2, 1], !₂[3, 2]]⟩

private lemma isStrictlyPosConvex_generalHoleTriangle :
    generalHoleTriangle.IsStrictlyPosConvex stdPlaneOrientation := by
  refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub]
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hki hkr ⊢
  all_goals first
    | exact (hki rfl).elim
    | exact (hkr (by decide)).elim
    | (simp [generalHoleTriangle, stdPlaneOrientation_areaForm_apply]; norm_num)

private lemma generalHoleTriangle_enclosedRegion_subset :
    generalHoleTriangle.enclosedRegion ⊆
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc 1 3 ∧ p 1 ∈ Icc 1 2} := by
  rw [isStrictlyPosConvex_generalHoleTriangle.enclosedRegion_eq_hull, Polygon.hull_def]
  refine convexHull_min ?_ ?_
  · rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [generalHoleTriangle]; norm_num
  · intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq, mem_Icc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- A simple polygon with a triangular hole inside `[0, 4]^2` whose seven corners lie in general
position (`IsSimple`, `HasGeneralPosition`, area `15`, and `0 < beerIndex < 1`). -/
def generalPositionPuncturedSquare : PolygonWithHoles where
  outerN := 4
  outer := bigSquarePolygon
  holes := [⟨3, generalHoleTriangle⟩]

theorem numCorners_generalPositionPuncturedSquare :
    generalPositionPuncturedSquare.numCorners = 7 := by
  simp [generalPositionPuncturedSquare, PolygonWithHoles.numCorners_def]

theorem isSimple_generalPositionPuncturedSquare : generalPositionPuncturedSquare.IsSimple := by
  refine ⟨isPositivelyOriented_map_planeToComplexL2_of_isStrictlyPosConvex
      isStrictlyPosConvex_bigSquarePolygon, ?_, by simp [generalPositionPuncturedSquare]⟩
  intro h hh
  simp only [generalPositionPuncturedSquare, List.mem_singleton] at hh
  subst hh
  refine ⟨isPositivelyOriented_map_planeToComplexL2_of_isStrictlyPosConvex
      isStrictlyPosConvex_generalHoleTriangle, ?_⟩
  intro z hz
  have hz' : planeToComplexL2.symm z ∈ generalHoleTriangle.enclosedRegion := by
    simpa [Polygon.enclosedRegion_eq_preimage_filledHull, Polygon.closedRegion_def] using hz
  have hz_box := generalHoleTriangle_enclosedRegion_subset hz'
  have ho : planeToComplexL2.symm z ∈ bigSquarePolygon.openEnclosedRegion := by
    rw [bigSquarePolygon_openEnclosedRegion_eq]
    exact ⟨⟨by linarith [hz_box.1.1], by linarith [hz_box.1.2]⟩,
      ⟨by linarith [hz_box.2.1], by linarith [hz_box.2.2]⟩⟩
  dsimp [generalPositionPuncturedSquare]
  simpa [Polygon.openEnclosedRegion_def] using ho

theorem measureReal_closedRegion_generalPositionPuncturedSquare :
    volume.real generalPositionPuncturedSquare.closedRegion = 15 := by
  rw [isSimple_generalPositionPuncturedSquare.measureReal_closedRegion_eq]
  simp only [generalPositionPuncturedSquare, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  have hbig : bigSquarePolygon.signedArea stdPlaneOrientation = 16 := by
    rw [Polygon.signedArea_def,
      Polygon.shoelace_four_eq_diag stdPlaneOrientation.areaForm_apply_self]
    simp [bigSquarePolygon, stdPlaneOrientation_areaForm_apply]
    norm_num
  have htri : generalHoleTriangle.signedArea stdPlaneOrientation = 1 := by
    rw [Polygon.signedArea_three]
    simp [generalHoleTriangle, stdPlaneOrientation_areaForm_apply]
    norm_num
  rw [hbig, htri]
  norm_num

private def gpIntPts : Fin 7 → ℤ × ℤ :=
  ![(0, 0), (4, 0), (4, 4), (0, 4), (1, 2), (2, 1), (3, 2)]

private lemma gpIntPts_det_ne_zero :
    ∀ a b c : Fin 7, a ≠ b → b ≠ c → a ≠ c →
      ((gpIntPts b).1 - (gpIntPts a).1) * ((gpIntPts c).2 - (gpIntPts a).2) -
        ((gpIntPts b).2 - (gpIntPts a).2) * ((gpIntPts c).1 - (gpIntPts a).1) ≠ 0 := by
  decide

private lemma corner_mem_range_gpRealPt (c : generalPositionPuncturedSquare.cornerIndex) :
    generalPositionPuncturedSquare.corner c ∈
      range (fun k : Fin 7 ↦
        (!₂[((gpIntPts k).1 : ℝ), ((gpIntPts k).2 : ℝ)] : EuclideanSpace ℝ (Fin 2))) := by
  rcases c with j | ⟨i, j⟩
  · fin_cases j
    · exact ⟨0, by ext k; fin_cases k <;> simp [gpIntPts, PolygonWithHoles.corner,
        generalPositionPuncturedSquare, bigSquarePolygon]⟩
    · exact ⟨1, by ext k; fin_cases k <;> simp [gpIntPts, PolygonWithHoles.corner,
        generalPositionPuncturedSquare, bigSquarePolygon]⟩
    · exact ⟨2, by ext k; fin_cases k <;> simp [gpIntPts, PolygonWithHoles.corner,
        generalPositionPuncturedSquare, bigSquarePolygon]⟩
    · exact ⟨3, by ext k; fin_cases k <;> simp [gpIntPts, PolygonWithHoles.corner,
        generalPositionPuncturedSquare, bigSquarePolygon]⟩
  · fin_cases i
    have hj0 : generalHoleTriangle 0 = !₂[(1 : ℝ), 2] := rfl
    have hj1 : generalHoleTriangle 1 = !₂[(2 : ℝ), 1] := rfl
    have hj2 : generalHoleTriangle 2 = !₂[(3 : ℝ), 2] := rfl
    change generalHoleTriangle j ∈ _
    fin_cases j
    · refine ⟨4, ?_⟩
      change _ = generalHoleTriangle 0
      rw [hj0]
      ext k; fin_cases k <;> simp [gpIntPts]
    · refine ⟨5, ?_⟩
      change _ = generalHoleTriangle 1
      rw [hj1]
      ext k; fin_cases k <;> simp [gpIntPts]
    · refine ⟨6, ?_⟩
      change _ = generalHoleTriangle 2
      rw [hj2]
      ext k; fin_cases k <;> simp [gpIntPts]

theorem hasGeneralPosition_generalPositionPuncturedSquare :
    generalPositionPuncturedSquare.HasGeneralPosition := by
  rw [isSimple_generalPositionPuncturedSquare.hasGeneralPosition_iff_cornerIndex]
  intro cp cq cr hcpq hcqr hcpr
  obtain ⟨a, ha⟩ := corner_mem_range_gpRealPt cp
  obtain ⟨b, hb⟩ := corner_mem_range_gpRealPt cq
  obtain ⟨c, hc⟩ := corner_mem_range_gpRealPt cr
  have hab : a ≠ b := fun h ↦ by
    subst h
    exact hcpq (isSimple_generalPositionPuncturedSquare.injective_corner (ha.symm.trans hb))
  have hbc : b ≠ c := fun h ↦ by
    subst h
    exact hcqr (isSimple_generalPositionPuncturedSquare.injective_corner (hb.symm.trans hc))
  have hac : a ≠ c := fun h ↦ by
    subst h
    exact hcpr (isSimple_generalPositionPuncturedSquare.injective_corner (ha.symm.trans hc))
  rw [← ha, ← hb, ← hc]
  exact not_collinear_of_intDet_ne_zero gpIntPts gpIntPts_det_ne_zero a b c hab hbc hac

theorem beerIndex_generalPositionPuncturedSquare_pos :
    0 < beerIndex generalPositionPuncturedSquare.closedRegion :=
  isSimple_generalPositionPuncturedSquare.beerIndex_pos

theorem beerIndex_generalPositionPuncturedSquare_lt_one :
    beerIndex generalPositionPuncturedSquare.closedRegion < 1 := by
  refine beerIndex_lt_one_of_isClosed_not_convex_interior
    generalPositionPuncturedSquare.isClosed_closedRegion
    (by rw [measureReal_closedRegion_generalPositionPuncturedSquare]; norm_num)
    generalPositionPuncturedSquare.volume_closedRegion_ne_top ?_
  have hU : (⋃ h ∈ generalPositionPuncturedSquare.holes, h.2.openEnclosedRegion) =
      generalHoleTriangle.openEnclosedRegion := by
    ext x; simp [generalPositionPuncturedSquare]
  let p₀ : EuclideanSpace ℝ (Fin 2) := !₂[2, 1 / 2]
  let q₀ : EuclideanSpace ℝ (Fin 2) := !₂[2, 17 / 6]
  have hsub_int :
      bigSquarePolygon.openEnclosedRegion \ generalHoleTriangle.enclosedRegion ⊆
        interior generalPositionPuncturedSquare.closedRegion := by
    refine interior_maximal ?_
      (bigSquarePolygon.isOpen_openEnclosedRegion.sdiff
        generalHoleTriangle.isClosed_enclosedRegion)
    intro p hp
    rw [PolygonWithHoles.closedRegion_eq_enclosedRegion_sdiff, hU]
    exact ⟨by rw [Polygon.enclosedRegion_def]; exact Or.inl hp.1,
      fun hpo ↦ hp.2 (by rw [Polygon.enclosedRegion_def]; exact Or.inl hpo)⟩
  have hp₀ : p₀ ∈ interior generalPositionPuncturedSquare.closedRegion := by
    refine hsub_int ⟨?_, fun hp_h ↦ ?_⟩
    · rw [bigSquarePolygon_openEnclosedRegion_eq]
      simp [p₀]; constructor <;> norm_num
    · have hbox := generalHoleTriangle_enclosedRegion_subset hp_h
      have hp1 : p₀ 1 = 1 / 2 := by simp [p₀]
      linarith [hbox.2.1]
  have hq₀ : q₀ ∈ interior generalPositionPuncturedSquare.closedRegion := by
    refine hsub_int ⟨?_, fun hq_h ↦ ?_⟩
    · rw [bigSquarePolygon_openEnclosedRegion_eq]
      simp [q₀]; constructor <;> norm_num
    · have hbox := generalHoleTriangle_enclosedRegion_subset hq_h
      have hq1 : q₀ 1 = 17 / 6 := by simp [q₀]
      linarith [hbox.2.2]
  refine ⟨p₀, hp₀, q₀, hq₀, fun hseg ↦ ?_⟩
  have hmid : midpoint ℝ p₀ q₀ ∈ generalPositionPuncturedSquare.closedRegion :=
    hseg (midpoint_mem_segment p₀ q₀)
  rw [PolygonWithHoles.closedRegion_eq_enclosedRegion_sdiff, hU] at hmid
  apply hmid.2
  have hcent_eq : midpoint ℝ p₀ q₀ =
      (Finset.univ : Finset (Fin 3)).centroid ℝ generalHoleTriangle := by
    rw [Finset.centroid_def,
      Finset.affineCombination_eq_linear_combination _ _ _
        (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ Finset.univ_nonempty)]
    ext k; fin_cases k <;>
      · simp [midpoint_eq_smul_add, Finset.centroidWeights_apply, Fin.sum_univ_three,
          generalHoleTriangle, p₀, q₀]
        norm_num
  rw [hcent_eq, ← isStrictlyPosConvex_generalHoleTriangle.isSimple.interior_enclosedRegion,
    isStrictlyPosConvex_generalHoleTriangle.enclosedRegion_eq_hull]
  exact isStrictlyPosConvex_generalHoleTriangle.centroid_mem_interior_hull

end Witnesses

end PaperLib.EuclideanGeometry
