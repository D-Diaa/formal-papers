module

public import PaperLib.Geometry.Convex.OrthogonalShadow
public import PaperLib.Geometry.Convex.OrthotopeSandwich
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Oriented Bounding Boxes and Minimal Surface-Area Enclosures

This module develops oriented bounding boxes in finite-dimensional real inner product spaces `E`,
their rigid affine-isometric identification with symmetric axis-aligned orthotopes, minimal
surface-area enclosing boxes for compact sets, orthogonal face projections, approximate convexity
relative to a bounding box, and box elongation exponents.

## Main declarations

- `Convex.OrientedBox`, `Convex.OrientedBox.toSet`, `Convex.instMembershipOrientedBox`,
  `Convex.OrientedBox.toIso`, `Convex.OrientedBox.image_toIso_toSet`: oriented box carrier,
  membership, and rigid affine isometry to `Convex.orthotopeClosed`.
- `Convex.OrientedBox.convex_toSet`, `Convex.OrientedBox.isCompact_toSet`,
  `Convex.OrientedBox.diam_toSet_eq`, `Convex.OrientedBox.volume_real_toSet`,
  `Convex.OrientedBox.vadd`, `Convex.OrientedBox.smul`: geometry, Lebesgue volume, and affine
  transformations.
- `Convex.OrientedBox.boxVolume`, `Convex.OrientedBox.facetArea`, `Convex.OrientedBox.surfaceArea`,
  `Convex.OrientedBox.largestFacetArea`, `Convex.OrientedBox.maxSideLength`,
  `Convex.OrientedBox.minSideLength`: volume, facet areas, surface area, and side-length extrema.
- `Convex.OrientedBox.IsBoundingBox`, `Convex.OrientedBox.IsMinSurfaceAreaBox`,
  `Convex.exists_isMinSurfaceAreaBox`,
  `Convex.largestFacetArea_le_finrank_mul_of_isMinSurfaceAreaBox`: existence of minimal
  surface-area bounding boxes for compact sets and the dimension-factor largest-facet comparison.
- `Convex.OrientedBox.faceProjArea`, `Convex.OrientedBox.maxFaceProjArea`,
  `Convex.OrientedBox.faceProjArea_le_facetArea`, `Convex.IsApproxConvexRelBox`,
  `Convex.HasElongation`, `Convex.unitCuboid123`: face projection bounds, approximate convexity
  relative to a box, elongation exponents, and 3-dimensional cuboid witnesses.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Module Set
open scoped EuclideanGeometry InnerProductSpace Pointwise RealInnerProductSpace

namespace Convex

/-! ### 1. Oriented bounding boxes, isometry bridge, and affine actions -/

section Carrier

/-- An oriented box in a finite-dimensional real inner product space `E`, specified by its center,
an orthonormal axis frame, and nonnegative side lengths along each axis. -/
@[ext]
structure OrientedBox (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] where
  /-- The center point of the oriented box. -/
  center : E
  /-- An orthonormal frame indexing the principal axes of the box. -/
  frame : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E
  /-- The side lengths along each axis of the orthonormal frame. -/
  sideLength : Fin (Module.finrank ℝ E) → ℝ
  /-- Every side length is nonnegative. -/
  sideLength_nonneg : ∀ i, 0 ≤ sideLength i

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The underlying closed rectangular subset of `E` defined by an oriented box `B`. -/
def OrientedBox.toSet (B : OrientedBox E) : Set E :=
  {x : E | ∀ i, |⟪x - B.center, B.frame i⟫_ℝ| ≤ B.sideLength i / 2}

/-- Definitional expansion of `Convex.OrientedBox.toSet`. -/
theorem OrientedBox.toSet_def (B : OrientedBox E) :
    B.toSet = {x : E | ∀ i, |⟪x - B.center, B.frame i⟫_ℝ| ≤ B.sideLength i / 2} := by rfl

/-- Membership in an `OrientedBox` is membership in its underlying closed set `B.toSet`. -/
instance instMembershipOrientedBox : Membership E (OrientedBox E) where
  mem B x := x ∈ B.toSet

@[simp, grind =]
theorem OrientedBox.mem_toSet_iff (B : OrientedBox E) (x : E) :
    x ∈ B.toSet ↔ ∀ i, |⟪x - B.center, B.frame i⟫_ℝ| ≤ B.sideLength i / 2 := by rfl

@[simp, grind =]
theorem OrientedBox.mem_iff_toSet (B : OrientedBox E) (x : E) :
    x ∈ B ↔ x ∈ B.toSet := by rfl

/-- The rigid affine Euclidean isometry centering `B` at `0` and aligning `B.frame` with the
standard coordinate basis of `EuclideanSpace ℝ (Fin (Module.finrank ℝ E))`. -/
def OrientedBox.toIso (B : OrientedBox E) :
    E ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  (AffineIsometryEquiv.constVAdd ℝ E (-B.center)).trans B.frame.repr.toAffineIsometryEquiv

/-- Definitional expansion of `Convex.OrientedBox.toIso`. -/
theorem OrientedBox.toIso_def (B : OrientedBox E) :
    B.toIso =
      (AffineIsometryEquiv.constVAdd ℝ E (-B.center)).trans
        B.frame.repr.toAffineIsometryEquiv := by rfl

@[simp]
theorem OrientedBox.toIso_apply (B : OrientedBox E) (x : E) :
    B.toIso x = B.frame.repr (x - B.center) := by
  simp [toIso_def, neg_add_eq_sub]

@[simp]
theorem OrientedBox.toIso_symm_apply (B : OrientedBox E)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    B.toIso.symm y = B.center + B.frame.repr.symm y := by
  rw [AffineIsometryEquiv.symm_apply_eq, toIso_apply, add_sub_cancel_left,
    B.frame.repr.apply_symm_apply]

/-- Coordinate evaluation of `B.toIso x` equals `⟪x - B.center, B.frame i⟫_ℝ`. -/
theorem OrientedBox.toIso_apply_coord (B : OrientedBox E) (x : E)
    (i : Fin (Module.finrank ℝ E)) :
    B.toIso x i = ⟪x - B.center, B.frame i⟫_ℝ := by
  rw [toIso_apply, B.frame.repr_apply_apply, real_inner_comm]

/-- Under `B.toIso`, `B.toSet` maps onto `orthotopeClosed (fun i ↦ B.sideLength i / 2)`. -/
theorem OrientedBox.image_toIso_toSet (B : OrientedBox E) :
    B.toIso '' B.toSet = Convex.orthotopeClosed (fun i ↦ B.sideLength i / 2) := by
  ext y
  simp only [mem_image, mem_toSet_iff, mem_orthotopeClosed_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    rw [toIso_apply_coord]
    exact hx i
  · intro hy
    refine ⟨B.toIso.symm y, fun i ↦ ?_, B.toIso.apply_symm_apply y⟩
    rw [← toIso_apply_coord, B.toIso.apply_symm_apply]
    exact hy i

/-- The underlying set `B.toSet` is the preimage under `B.toIso` of `orthotopeClosed`. -/
theorem OrientedBox.preimage_toIso_orthotopeClosed (B : OrientedBox E) :
    B.toIso ⁻¹' Convex.orthotopeClosed (fun i ↦ B.sideLength i / 2) = B.toSet := by
  ext x
  simp only [mem_preimage, mem_orthotopeClosed_iff, mem_toSet_iff, toIso_apply_coord]

private lemma toSet_eq_image_symm (B : OrientedBox E) :
    B.toSet = B.toIso.symm '' Convex.orthotopeClosed (fun i ↦ B.sideLength i / 2) := by
  rw [← B.image_toIso_toSet, ← Set.image_comp]
  simp [Set.image_id']

/-- Every oriented box has a convex underlying set. -/
theorem OrientedBox.convex_toSet (B : OrientedBox E) : Convex ℝ B.toSet := by
  rw [toSet_eq_image_symm]
  exact (Convex.convex_orthotopeClosed _).affine_image B.toIso.symm.toAffineMap

/-- Every oriented box is closed. -/
theorem OrientedBox.isClosed_toSet (B : OrientedBox E) : IsClosed B.toSet := by
  rw [← B.preimage_toIso_orthotopeClosed]
  exact (Convex.isClosed_orthotopeClosed _).preimage B.toIso.continuous

/-- Every oriented box is compact. -/
theorem OrientedBox.isCompact_toSet (B : OrientedBox E) : IsCompact B.toSet := by
  rw [toSet_eq_image_symm]
  exact (Convex.isCompact_orthotopeClosed _).image B.toIso.symm.continuous

/-- The center of an oriented box belongs to `B.toSet`. -/
theorem OrientedBox.center_mem_toSet (B : OrientedBox E) : B.center ∈ B.toSet := by
  intro i
  simpa using div_nonneg (B.sideLength_nonneg i) (by norm_num)

/-- The center of an oriented box belongs to the box. -/
theorem OrientedBox.center_mem (B : OrientedBox E) : B.center ∈ B := B.center_mem_toSet

/-- Every oriented box is nonempty. -/
theorem OrientedBox.nonempty_toSet (B : OrientedBox E) : B.toSet.Nonempty :=
  ⟨B.center, B.center_mem_toSet⟩

/-- The Euclidean diameter of an oriented box is the Euclidean norm of its side-length vector. -/
theorem OrientedBox.diam_toSet_eq (B : OrientedBox E) :
    Metric.diam B.toSet = Real.sqrt (∑ i, B.sideLength i ^ 2) := by
  have hdiam : Metric.diam B.toSet = Metric.diam (B.toIso '' B.toSet) :=
    (B.toIso.isometry.diam_image B.toSet).symm
  rw [hdiam, B.image_toIso_toSet,
    Convex.diam_orthotopeClosed_eq (fun i ↦ div_nonneg (B.sideLength_nonneg i) (by norm_num))]
  have hsum : 4 * ∑ i, (B.sideLength i / 2) ^ 2 = ∑ i, B.sideLength i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  calc
    2 * Real.sqrt (∑ i, (B.sideLength i / 2) ^ 2) =
        Real.sqrt 4 * Real.sqrt (∑ i, (B.sideLength i / 2) ^ 2) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    _ = Real.sqrt (4 * ∑ i, (B.sideLength i / 2) ^ 2) :=
        (Real.sqrt_mul (by norm_num) _).symm
    _ = Real.sqrt (∑ i, B.sideLength i ^ 2) := by rw [hsum]

/-- The Lebesgue volume of an oriented box equals the product of its side lengths, including in
degenerate cases with zero side lengths or zero ambient dimension. -/
theorem OrientedBox.volume_real_toSet [MeasurableSpace E] [BorelSpace E] (B : OrientedBox E) :
    volume.real B.toSet = ∏ i, B.sideLength i := by
  have himg : volume (B.toIso '' B.toSet) = volume B.toSet := by
    calc
      volume (B.toIso '' B.toSet) = (Measure.map B.toIso volume) (B.toIso '' B.toSet) := by
        rw [B.toIso.measurePreserving.map_eq]
      _ = volume (B.toIso ⁻¹' (B.toIso '' B.toSet)) :=
        Measure.map_apply B.toIso.continuous.measurable
          ((B.isCompact_toSet.image B.toIso.continuous).isClosed.measurableSet)
      _ = volume B.toSet := by rw [Set.preimage_image_eq _ B.toIso.injective]
  let a : Fin (Module.finrank ℝ E) → ℝ := fun i ↦ B.sideLength i / 2
  have hpre : (@WithLp.toLp 2 (Fin (Module.finrank ℝ E) → ℝ)) ⁻¹' Convex.orthotopeClosed a =
      Set.Icc (-a) a := by
    ext x
    simp [Convex.mem_orthotopeClosed_iff, Set.mem_Icc, Pi.le_def, abs_le, forall_and]
  have hvol : volume (Convex.orthotopeClosed a) = volume (Set.Icc (-a) a) := by
    rw [← (PiLp.volume_preserving_toLp (Fin (Module.finrank ℝ E))).measure_preimage
      (Convex.isClosed_orthotopeClosed a).measurableSet.nullMeasurableSet, hpre]
  have ha_le : -a ≤ a := fun i ↦
    neg_le_self (div_nonneg (B.sideLength_nonneg i) (by norm_num : (0 : ℝ) ≤ 2))
  rw [measureReal_def, ← himg, B.image_toIso_toSet]
  change (volume (Convex.orthotopeClosed a)).toReal = ∏ i, B.sideLength i
  rw [hvol, Real.volume_Icc_pi_toReal ha_le]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp [a]; ring

/-- Translate an oriented box by a vector `v : E`. -/
def OrientedBox.vadd (v : E) (B : OrientedBox E) : OrientedBox E where
  center := v + B.center
  frame := B.frame
  sideLength := B.sideLength
  sideLength_nonneg := B.sideLength_nonneg

/-- Definitional expansion of `Convex.OrientedBox.vadd`. -/
theorem OrientedBox.vadd_def (v : E) (B : OrientedBox E) :
    B.vadd v = ⟨v + B.center, B.frame, B.sideLength, B.sideLength_nonneg⟩ := by rfl

@[simp]
theorem OrientedBox.vadd_center (v : E) (B : OrientedBox E) :
    (B.vadd v).center = v + B.center := by rfl

@[simp]
theorem OrientedBox.vadd_frame (v : E) (B : OrientedBox E) : (B.vadd v).frame = B.frame := by rfl

@[simp]
theorem OrientedBox.vadd_sideLength (v : E) (B : OrientedBox E) :
    (B.vadd v).sideLength = B.sideLength := by rfl

@[simp]
theorem OrientedBox.toSet_vadd (v : E) (B : OrientedBox E) :
    (B.vadd v).toSet = v +ᵥ B.toSet := by
  ext x
  simp only [mem_toSet_iff, vadd_center, vadd_frame, vadd_sideLength,
    mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  refine forall_congr' fun i ↦ ?_
  rw [show -v + x - B.center = x - (v + B.center) by abel]

/-- Scale an oriented box uniformly by a nonnegative scalar `r ≥ 0`. -/
def OrientedBox.smul (r : ℝ) (hr : 0 ≤ r) (B : OrientedBox E) : OrientedBox E where
  center := r • B.center
  frame := B.frame
  sideLength := fun i ↦ r * B.sideLength i
  sideLength_nonneg := fun i ↦ mul_nonneg hr (B.sideLength_nonneg i)

/-- Definitional expansion of `Convex.OrientedBox.smul`. -/
theorem OrientedBox.smul_def (r : ℝ) (hr : 0 ≤ r) (B : OrientedBox E) :
    B.smul r hr = ⟨r • B.center, B.frame, fun i ↦ r * B.sideLength i,
      fun i ↦ mul_nonneg hr (B.sideLength_nonneg i)⟩ := by rfl

@[simp]
theorem OrientedBox.smul_center (r : ℝ) (hr : 0 ≤ r) (B : OrientedBox E) :
    (B.smul r hr).center = r • B.center := by rfl

@[simp]
theorem OrientedBox.smul_frame (r : ℝ) (hr : 0 ≤ r) (B : OrientedBox E) :
    (B.smul r hr).frame = B.frame := by rfl

@[simp]
theorem OrientedBox.smul_sideLength (r : ℝ) (hr : 0 ≤ r) (B : OrientedBox E) :
    (B.smul r hr).sideLength = fun i ↦ r * B.sideLength i := by rfl

@[simp]
theorem OrientedBox.toSet_smul (r : ℝ) (hr : 0 ≤ r) (B : OrientedBox E) :
    (B.smul r hr).toSet = r • B.toSet := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [zero_smul_set B.nonempty_toSet]
    ext x
    simp only [mem_toSet_iff, smul_center, zero_smul, sub_zero, smul_frame, smul_sideLength,
      zero_mul, zero_div]
    constructor
    · intro hx
      rw [← B.frame.sum_repr' x]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hxi : ⟪B.frame i, x⟫_ℝ = 0 := abs_nonpos_iff.mp (by simpa [real_inner_comm] using hx i)
      simp [hxi]
    · rintro rfl i; simp
  · ext x
    simp only [mem_toSet_iff, smul_center, smul_frame, smul_sideLength, mem_smul_set]
    constructor
    · intro hx
      refine ⟨r⁻¹ • x, fun i ↦ ?_, smul_inv_smul₀ hr_pos.ne' x⟩
      have hsub : r⁻¹ • x - B.center = r⁻¹ • (x - r • B.center) := by
        rw [smul_sub, inv_smul_smul₀ hr_pos.ne']
      rw [hsub, real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.mpr hr_pos)]
      calc
        r⁻¹ * |⟪x - r • B.center, B.frame i⟫_ℝ| ≤ r⁻¹ * (r * B.sideLength i / 2) :=
          mul_le_mul_of_nonneg_left (hx i) (inv_pos.mpr hr_pos).le
        _ = B.sideLength i / 2 := by field_simp [hr_pos.ne']
    · rintro ⟨y, hy, rfl⟩ i
      rw [← smul_sub, real_inner_smul_left, abs_mul, abs_of_pos hr_pos]
      calc
        r * |⟪y - B.center, B.frame i⟫_ℝ| ≤ r * (B.sideLength i / 2) :=
          mul_le_mul_of_nonneg_left (hy i) hr_pos.le
        _ = r * B.sideLength i / 2 := by ring

end Carrier

/-! ### 2. Box volume, facet areas, surface area, and side-length extrema -/

section BoxMeasures

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The product of the side lengths of an oriented box `B`. -/
def OrientedBox.boxVolume (B : OrientedBox E) : ℝ := ∏ i, B.sideLength i

/-- Definitional expansion of `Convex.OrientedBox.boxVolume`. -/
theorem OrientedBox.boxVolume_def (B : OrientedBox E) :
    B.boxVolume = ∏ i, B.sideLength i := by rfl

/-- The `(d - 1)`-dimensional area of the facet pair orthogonal to `B.frame i`. -/
def OrientedBox.facetArea (B : OrientedBox E) (i : Fin (Module.finrank ℝ E)) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, B.sideLength j

/-- Definitional expansion of `Convex.OrientedBox.facetArea`. -/
theorem OrientedBox.facetArea_def (B : OrientedBox E) (i : Fin (Module.finrank ℝ E)) :
    B.facetArea i = ∏ j ∈ Finset.univ.erase i, B.sideLength j := by rfl

/-- The total surface area `2 * ∑ i, B.facetArea i` of an oriented box `B`. -/
def OrientedBox.surfaceArea (B : OrientedBox E) : ℝ := 2 * ∑ i, B.facetArea i

/-- Definitional expansion of `Convex.OrientedBox.surfaceArea`. -/
theorem OrientedBox.surfaceArea_def (B : OrientedBox E) :
    B.surfaceArea = 2 * ∑ i, B.facetArea i := by rfl

/-- The largest `(d - 1)`-dimensional facet area among the coordinate axes of `B` (or `0` in
dimension zero). -/
def OrientedBox.largestFacetArea (B : OrientedBox E) : ℝ :=
  if h : 0 < Module.finrank ℝ E then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ B.facetArea
  else 0

/-- Definitional expansion of `Convex.OrientedBox.largestFacetArea`. -/
theorem OrientedBox.largestFacetArea_def (B : OrientedBox E) :
    B.largestFacetArea =
      if h : 0 < Module.finrank ℝ E then
        Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ B.facetArea
      else 0 := by rfl

/-- The longest side length of `B` (or `0` in dimension zero). -/
def OrientedBox.maxSideLength (B : OrientedBox E) : ℝ :=
  if h : 0 < Module.finrank ℝ E then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ B.sideLength
  else 0

/-- Definitional expansion of `Convex.OrientedBox.maxSideLength`. -/
theorem OrientedBox.maxSideLength_def (B : OrientedBox E) :
    B.maxSideLength =
      if h : 0 < Module.finrank ℝ E then
        Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ B.sideLength
      else 0 := by rfl

/-- The shortest side length of `B` (or `0` in dimension zero). -/
def OrientedBox.minSideLength (B : OrientedBox E) : ℝ :=
  if h : 0 < Module.finrank ℝ E then
    Finset.univ.inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ B.sideLength
  else 0

/-- Definitional expansion of `Convex.OrientedBox.minSideLength`. -/
theorem OrientedBox.minSideLength_def (B : OrientedBox E) :
    B.minSideLength =
      if h : 0 < Module.finrank ℝ E then
        Finset.univ.inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ B.sideLength
      else 0 := by rfl

/-- The box volume of an oriented box is nonnegative. -/
theorem OrientedBox.boxVolume_nonneg (B : OrientedBox E) : 0 ≤ B.boxVolume :=
  Finset.prod_nonneg fun i _ ↦ B.sideLength_nonneg i

/-- The Lebesgue volume of `B.toSet` equals `B.boxVolume`. -/
theorem OrientedBox.volume_real_toSet_eq_boxVolume [MeasurableSpace E] [BorelSpace E]
    (B : OrientedBox E) : volume.real B.toSet = B.boxVolume := B.volume_real_toSet

/-- Every facet area of an oriented box is nonnegative. -/
theorem OrientedBox.facetArea_nonneg (B : OrientedBox E) (i : Fin (Module.finrank ℝ E)) :
    0 ≤ B.facetArea i :=
  Finset.prod_nonneg fun j _ ↦ B.sideLength_nonneg j

/-- Multiplying the `i`-th facet area by the `i`-th side length recovers `B.boxVolume`. -/
theorem OrientedBox.facetArea_mul_sideLength_eq_boxVolume (B : OrientedBox E)
    (i : Fin (Module.finrank ℝ E)) :
    B.facetArea i * B.sideLength i = B.boxVolume :=
  Finset.prod_erase_mul Finset.univ B.sideLength (Finset.mem_univ i)

/-- The surface area of an oriented box is nonnegative. -/
theorem OrientedBox.surfaceArea_nonneg (B : OrientedBox E) : 0 ≤ B.surfaceArea :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ B.facetArea_nonneg i)

/-- In a nontrivial space, `B.largestFacetArea` is the `Finset.univ.sup'` of `B.facetArea`. -/
theorem OrientedBox.largestFacetArea_eq_sup' [Nontrivial E] (B : OrientedBox E) :
    B.largestFacetArea =
      Finset.univ.sup' ⟨⟨0, Module.finrank_pos⟩, Finset.mem_univ _⟩ B.facetArea := by
  rw [largestFacetArea_def, dite_eq_left Module.finrank_pos]

/-- The largest facet area of an oriented box is nonnegative. -/
theorem OrientedBox.largestFacetArea_nonneg (B : OrientedBox E) : 0 ≤ B.largestFacetArea := by
  by_cases h : 0 < Module.finrank ℝ E
  · rw [largestFacetArea_def, dite_eq_left h]
    exact le_trans (B.facetArea_nonneg ⟨0, h⟩) (Finset.le_sup' B.facetArea (Finset.mem_univ _))
  · rw [largestFacetArea_def, dite_eq_right h]

/-- Every coordinate facet area is at most `B.largestFacetArea`. -/
theorem OrientedBox.facetArea_le_largestFacetArea (B : OrientedBox E)
    (i : Fin (Module.finrank ℝ E)) :
    B.facetArea i ≤ B.largestFacetArea := by
  have h : 0 < Module.finrank ℝ E := Nat.zero_lt_of_lt i.isLt
  rw [largestFacetArea_def, dite_eq_left h]
  exact Finset.le_sup' B.facetArea (Finset.mem_univ i)

/-- Twice the largest facet area is at most the total surface area. -/
theorem OrientedBox.two_mul_largestFacetArea_le_surfaceArea (B : OrientedBox E) :
    2 * B.largestFacetArea ≤ B.surfaceArea := by
  by_cases h : 0 < Module.finrank ℝ E
  · rw [largestFacetArea_def, dite_eq_left h, surfaceArea_def]
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ B.facetArea
    rw [hi]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ ↦ B.facetArea_nonneg j) (Finset.mem_univ i)) (by norm_num)
  · rw [largestFacetArea_def, dite_eq_right h, mul_zero]
    exact B.surfaceArea_nonneg

/-- The surface area is at most `2 * finrank ℝ E * B.largestFacetArea`. -/
theorem OrientedBox.surfaceArea_le_two_mul_finrank_mul_largestFacetArea (B : OrientedBox E) :
    B.surfaceArea ≤ 2 * (Module.finrank ℝ E : ℝ) * B.largestFacetArea := by
  rw [surfaceArea_def]
  have hsum : ∑ i : Fin (Module.finrank ℝ E), B.facetArea i ≤
      (Module.finrank ℝ E : ℝ) * B.largestFacetArea := by
    calc
      ∑ i : Fin (Module.finrank ℝ E), B.facetArea i ≤
          ∑ _i : Fin (Module.finrank ℝ E), B.largestFacetArea :=
        Finset.sum_le_sum fun i _ ↦ B.facetArea_le_largestFacetArea i
      _ = (Module.finrank ℝ E : ℝ) * B.largestFacetArea := by
        simp [Finset.card_univ, Fintype.card_fin]
  linarith

/-- In a nontrivial space, `B.maxSideLength` is the `Finset.univ.sup'` of `B.sideLength`. -/
theorem OrientedBox.maxSideLength_eq_sup' [Nontrivial E] (B : OrientedBox E) :
    B.maxSideLength =
      Finset.univ.sup' ⟨⟨0, Module.finrank_pos⟩, Finset.mem_univ _⟩ B.sideLength := by
  rw [maxSideLength_def, dite_eq_left Module.finrank_pos]

/-- The maximum side length of an oriented box is nonnegative. -/
theorem OrientedBox.maxSideLength_nonneg (B : OrientedBox E) : 0 ≤ B.maxSideLength := by
  by_cases h : 0 < Module.finrank ℝ E
  · rw [maxSideLength_def, dite_eq_left h]
    exact le_trans (B.sideLength_nonneg ⟨0, h⟩) (Finset.le_sup' B.sideLength (Finset.mem_univ _))
  · rw [maxSideLength_def, dite_eq_right h]

/-- Every side length is at most `B.maxSideLength`. -/
theorem OrientedBox.sideLength_le_maxSideLength (B : OrientedBox E)
    (i : Fin (Module.finrank ℝ E)) : B.sideLength i ≤ B.maxSideLength := by
  have h : 0 < Module.finrank ℝ E := Nat.zero_lt_of_lt i.isLt
  rw [maxSideLength_def, dite_eq_left h]
  exact Finset.le_sup' B.sideLength (Finset.mem_univ i)

/-- In a nontrivial space, some axis achieves `B.maxSideLength`. -/
theorem OrientedBox.exists_sideLength_eq_maxSideLength [Nontrivial E] (B : OrientedBox E) :
    ∃ i : Fin (Module.finrank ℝ E), B.sideLength i = B.maxSideLength := by
  rw [B.maxSideLength_eq_sup']
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, Module.finrank_pos⟩, Finset.mem_univ _⟩
    B.sideLength
  exact ⟨i, hi.symm⟩

/-- In a nontrivial space, `B.minSideLength` is the `Finset.univ.inf'` of `B.sideLength`. -/
theorem OrientedBox.minSideLength_eq_inf' [Nontrivial E] (B : OrientedBox E) :
    B.minSideLength =
      Finset.univ.inf' ⟨⟨0, Module.finrank_pos⟩, Finset.mem_univ _⟩ B.sideLength := by
  rw [minSideLength_def, dite_eq_left Module.finrank_pos]

/-- The minimum side length of an oriented box is nonnegative. -/
theorem OrientedBox.minSideLength_nonneg (B : OrientedBox E) : 0 ≤ B.minSideLength := by
  by_cases h : 0 < Module.finrank ℝ E
  · rw [minSideLength_def, dite_eq_left h]
    exact (Finset.le_inf'_iff _ _).mpr fun i _ ↦ B.sideLength_nonneg i
  · rw [minSideLength_def, dite_eq_right h]

/-- `B.minSideLength` is at most every side length of `B`. -/
theorem OrientedBox.minSideLength_le_sideLength (B : OrientedBox E)
    (i : Fin (Module.finrank ℝ E)) : B.minSideLength ≤ B.sideLength i := by
  have h : 0 < Module.finrank ℝ E := Nat.zero_lt_of_lt i.isLt
  rw [minSideLength_def, dite_eq_left h]
  exact Finset.inf'_le B.sideLength (Finset.mem_univ i)

/-- `B.minSideLength` is at most `B.maxSideLength`. -/
theorem OrientedBox.minSideLength_le_maxSideLength (B : OrientedBox E) :
    B.minSideLength ≤ B.maxSideLength := by
  by_cases h : 0 < Module.finrank ℝ E
  · exact (B.minSideLength_le_sideLength ⟨0, h⟩).trans (B.sideLength_le_maxSideLength ⟨0, h⟩)
  · rw [minSideLength_def, maxSideLength_def, dite_eq_right h, dite_eq_right h]

/-- In a nontrivial space, some axis achieves `B.minSideLength`. -/
theorem OrientedBox.exists_sideLength_eq_minSideLength [Nontrivial E] (B : OrientedBox E) :
    ∃ i : Fin (Module.finrank ℝ E), B.sideLength i = B.minSideLength := by
  rw [B.minSideLength_eq_inf']
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, Module.finrank_pos⟩, Finset.mem_univ _⟩
    B.sideLength
  exact ⟨i, hi.symm⟩

@[simp]
theorem OrientedBox.boxVolume_vadd (v : E) (B : OrientedBox E) :
    (B.vadd v).boxVolume = B.boxVolume := by rfl

@[simp]
theorem OrientedBox.boxVolume_smul (r : ℝ) (hr : 0 ≤ r) (B : OrientedBox E) :
    (B.smul r hr).boxVolume = r ^ Module.finrank ℝ E * B.boxVolume := by
  simp [boxVolume_def, Finset.prod_mul_distrib, Finset.prod_const, Fintype.card_fin]

@[simp]
theorem OrientedBox.facetArea_vadd (v : E) (B : OrientedBox E) (i : Fin (Module.finrank ℝ E)) :
    (B.vadd v).facetArea i = B.facetArea i := by rfl

@[simp]
theorem OrientedBox.facetArea_smul (r : ℝ) (hr : 0 ≤ r) (B : OrientedBox E)
    (i : Fin (Module.finrank ℝ E)) :
    (B.smul r hr).facetArea i = r ^ (Module.finrank ℝ E - 1) * B.facetArea i := by
  simp [facetArea_def, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Fintype.card_fin]

@[simp]
theorem OrientedBox.surfaceArea_vadd (v : E) (B : OrientedBox E) :
    (B.vadd v).surfaceArea = B.surfaceArea := by rfl

@[simp]
theorem OrientedBox.surfaceArea_smul (r : ℝ) (hr : 0 ≤ r) (B : OrientedBox E) :
    (B.smul r hr).surfaceArea = r ^ (Module.finrank ℝ E - 1) * B.surfaceArea := by
  simp only [surfaceArea_def, facetArea_smul, ← Finset.mul_sum]
  ring

@[simp]
theorem OrientedBox.largestFacetArea_vadd (v : E) (B : OrientedBox E) :
    (B.vadd v).largestFacetArea = B.largestFacetArea := by rfl

@[simp]
theorem OrientedBox.largestFacetArea_smul (r : ℝ) (hr : 0 ≤ r) (B : OrientedBox E) :
    (B.smul r hr).largestFacetArea = r ^ (Module.finrank ℝ E - 1) * B.largestFacetArea := by
  by_cases h : 0 < Module.finrank ℝ E
  · rw [largestFacetArea_def, largestFacetArea_def, dite_eq_left h, dite_eq_left h]
    have hfun : (B.smul r hr).facetArea =
        fun i ↦ r ^ (Module.finrank ℝ E - 1) * B.facetArea i :=
      funext fun i ↦ B.facetArea_smul r hr i
    rw [hfun]
    exact (Finset.mul₀_sup' (pow_nonneg hr _) B.facetArea Finset.univ _).symm
  · simp [largestFacetArea_def, dite_eq_right h]

@[simp]
theorem OrientedBox.maxSideLength_vadd (v : E) (B : OrientedBox E) :
    (B.vadd v).maxSideLength = B.maxSideLength := by rfl

@[simp]
theorem OrientedBox.maxSideLength_smul (r : ℝ) (hr : 0 ≤ r) (B : OrientedBox E) :
    (B.smul r hr).maxSideLength = r * B.maxSideLength := by
  by_cases h : 0 < Module.finrank ℝ E
  · rw [maxSideLength_def, maxSideLength_def, dite_eq_left h, dite_eq_left h, smul_sideLength]
    exact (Finset.mul₀_sup' hr B.sideLength Finset.univ _).symm
  · simp [maxSideLength_def, dite_eq_right h]

@[simp]
theorem OrientedBox.minSideLength_vadd (v : E) (B : OrientedBox E) :
    (B.vadd v).minSideLength = B.minSideLength := by rfl

@[simp]
theorem OrientedBox.minSideLength_smul (r : ℝ) (hr : 0 ≤ r) (B : OrientedBox E) :
    (B.smul r hr).minSideLength = r * B.minSideLength := by
  by_cases h : 0 < Module.finrank ℝ E
  · rw [minSideLength_def, minSideLength_def, dite_eq_left h, dite_eq_left h, smul_sideLength]
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ B.sideLength
    refine le_antisymm ?_ ?_
    · calc
        Finset.univ.inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ r * B.sideLength i) ≤
            r * B.sideLength i₀ :=
          Finset.inf'_le (fun i ↦ r * B.sideLength i) (Finset.mem_univ i₀)
        _ = r * Finset.univ.inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ B.sideLength := by rw [← hi₀]
    · exact Finset.le_inf' _ _ fun i _ ↦
        mul_le_mul_of_nonneg_left (Finset.inf'_le B.sideLength (Finset.mem_univ i)) hr
  · simp [minSideLength_def, dite_eq_right h]

end BoxMeasures

/-! ### 3. Bounding boxes and minimal surface-area enclosures -/

section MinSurfaceArea

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Predicate asserting that the oriented box `B` contains the set `S`. -/
def OrientedBox.IsBoundingBox (B : OrientedBox E) (S : Set E) : Prop := S ⊆ B.toSet

/-- Definitional expansion of `Convex.OrientedBox.IsBoundingBox`. -/
theorem OrientedBox.isBoundingBox_def (B : OrientedBox E) (S : Set E) :
    B.IsBoundingBox S = (S ⊆ B.toSet) := by rfl

@[simp]
theorem OrientedBox.isBoundingBox_iff (B : OrientedBox E) (S : Set E) :
    B.IsBoundingBox S ↔ S ⊆ B.toSet := by rfl

/-- Every oriented box is a bounding box of its own underlying set. -/
theorem OrientedBox.isBoundingBox_self (B : OrientedBox E) : B.IsBoundingBox B.toSet := Subset.rfl

/-- Any subset of a set bounded by `B` is also bounded by `B`. -/
theorem OrientedBox.IsBoundingBox.mono {B : OrientedBox E} {S T : Set E}
    (hT : B.IsBoundingBox T) (hST : S ⊆ T) : B.IsBoundingBox S := hST.trans hT

/-- Translating both a box and a set preserves and reflects the bounding-box relation. -/
theorem OrientedBox.isBoundingBox_vadd_iff (v : E) (B : OrientedBox E) (S : Set E) :
    (B.vadd v).IsBoundingBox (v +ᵥ S) ↔ B.IsBoundingBox S := by
  simp only [isBoundingBox_iff, toSet_vadd, vadd_set_subset_vadd_set_iff]

/-- Translating both a box and a set preserves the bounding-box relation. -/
theorem OrientedBox.IsBoundingBox.vadd {B : OrientedBox E} {S : Set E}
    (h : B.IsBoundingBox S) (v : E) : (B.vadd v).IsBoundingBox (v +ᵥ S) :=
  (isBoundingBox_vadd_iff v B S).mpr h

/-- Positive scaling of both a box and a set preserves and reflects the bounding-box relation. -/
theorem OrientedBox.isBoundingBox_smul_iff {r : ℝ} (hr : 0 < r) (B : OrientedBox E) (S : Set E) :
    (B.smul r hr.le).IsBoundingBox (r • S) ↔ B.IsBoundingBox S := by
  simp only [isBoundingBox_iff, toSet_smul, smul_set_subset_smul_set_iff₀ hr.ne']

/-- Nonnegative scaling preserves the bounding-box relation. -/
theorem OrientedBox.IsBoundingBox.smul {B : OrientedBox E} {S : Set E}
    (h : B.IsBoundingBox S) {r : ℝ} (hr : 0 ≤ r) : (B.smul r hr).IsBoundingBox (r • S) := by
  rw [isBoundingBox_iff, toSet_smul]
  exact smul_set_mono h

/-- Predicate asserting that `B` is a minimal surface-area oriented bounding box for `S`. -/
def OrientedBox.IsMinSurfaceAreaBox (B : OrientedBox E) (S : Set E) : Prop :=
  B.IsBoundingBox S ∧ ∀ B' : OrientedBox E, B'.IsBoundingBox S → B.surfaceArea ≤ B'.surfaceArea

/-- Definitional expansion of `Convex.OrientedBox.IsMinSurfaceAreaBox`. -/
theorem OrientedBox.isMinSurfaceAreaBox_def (B : OrientedBox E) (S : Set E) :
    B.IsMinSurfaceAreaBox S =
      (B.IsBoundingBox S ∧ ∀ B' : OrientedBox E, B'.IsBoundingBox S →
        B.surfaceArea ≤ B'.surfaceArea) := by rfl

/-- Logical expansion of `Convex.OrientedBox.IsMinSurfaceAreaBox`. -/
theorem OrientedBox.isMinSurfaceAreaBox_iff (B : OrientedBox E) (S : Set E) :
    B.IsMinSurfaceAreaBox S ↔
      S ⊆ B.toSet ∧ ∀ B' : OrientedBox E, S ⊆ B'.toSet → B.surfaceArea ≤ B'.surfaceArea := by rfl

@[simp]
theorem OrientedBox.isMinSurfaceAreaBox_vadd_iff (v : E) (B : OrientedBox E) (S : Set E) :
    (B.vadd v).IsMinSurfaceAreaBox (v +ᵥ S) ↔ B.IsMinSurfaceAreaBox S := by
  simp only [isMinSurfaceAreaBox_def, isBoundingBox_vadd_iff, surfaceArea_vadd]
  refine and_congr_right fun _ ↦ ⟨fun h B' hB' ↦ h (B'.vadd v) (hB'.vadd v), fun h B' hB' ↦ ?_⟩
  exact h (B'.vadd (-v)) (by simpa using hB'.vadd (-v))

/-- Translating a minimal surface-area bounding box yields one for the translated set. -/
theorem OrientedBox.IsMinSurfaceAreaBox.vadd {B : OrientedBox E} {S : Set E}
    (h : B.IsMinSurfaceAreaBox S) (v : E) : (B.vadd v).IsMinSurfaceAreaBox (v +ᵥ S) :=
  (isMinSurfaceAreaBox_vadd_iff v B S).mpr h

/-- Positive scaling preserves and reflects minimal surface-area bounding boxes. -/
theorem OrientedBox.isMinSurfaceAreaBox_smul_iff {r : ℝ} (hr : 0 < r) (B : OrientedBox E)
    (S : Set E) :
    (B.smul r hr.le).IsMinSurfaceAreaBox (r • S) ↔ B.IsMinSurfaceAreaBox S := by
  simp only [isMinSurfaceAreaBox_def, isBoundingBox_smul_iff hr, surfaceArea_smul]
  have hrpow : 0 < r ^ (Module.finrank ℝ E - 1) := pow_pos hr _
  refine and_congr_right fun _ ↦ ⟨fun h B' hB' ↦ ?_, fun h B' hB' ↦ ?_⟩
  · have hle := h (B'.smul r hr.le) (hB'.smul hr.le)
    rw [surfaceArea_smul] at hle
    exact le_of_mul_le_mul_left hle hrpow
  · have hB'' : (B'.smul r⁻¹ (inv_pos.mpr hr).le).IsBoundingBox S := by
      have h' := hB'.smul (inv_pos.mpr hr).le
      rwa [inv_smul_smul₀ hr.ne'] at h'
    have hle := h (B'.smul r⁻¹ (inv_pos.mpr hr).le) hB''
    rw [surfaceArea_smul, inv_pow] at hle
    calc
      r ^ (Module.finrank ℝ E - 1) * B.surfaceArea ≤
          r ^ (Module.finrank ℝ E - 1) * ((r ^ (Module.finrank ℝ E - 1))⁻¹ * B'.surfaceArea) :=
        mul_le_mul_of_nonneg_left hle hrpow.le
      _ = B'.surfaceArea := by rw [← mul_assoc, mul_inv_cancel₀ hrpow.ne', one_mul]

/-- Positive scaling of a minimal surface-area bounding box yields one for the scaled set. -/
theorem OrientedBox.IsMinSurfaceAreaBox.smul {B : OrientedBox E} {S : Set E}
    (h : B.IsMinSurfaceAreaBox S) {r : ℝ} (hr : 0 < r) :
    (B.smul r hr.le).IsMinSurfaceAreaBox (r • S) :=
  (isMinSurfaceAreaBox_smul_iff hr B S).mpr h

private def dirMax (S : Set E) (u : E) : ℝ := sSup ((fun x ↦ ⟪x, u⟫_ℝ) '' S)

private def dirMin (S : Set E) (u : E) : ℝ := sInf ((fun x ↦ ⟪x, u⟫_ℝ) '' S)

private def dirWidth (S : Set E) (u : E) : ℝ := dirMax S u - dirMin S u

private def dirMid (S : Set E) (u : E) : ℝ := (dirMax S u + dirMin S u) / 2

omit [FiniteDimensional ℝ E] in
private lemma dirMin_eq_neg_dirMax (S : Set E) (u : E) : dirMin S u = -dirMax S (-u) := by
  dsimp [dirMin, dirMax]
  rw [Real.sInf_def]
  congr 2
  ext r
  simp [inner_neg_right, neg_eq_iff_eq_neg]

omit [FiniteDimensional ℝ E] in
private lemma dirMin_le_inner {S : Set E} (hS_cpt : IsCompact S) {x : E} (hx : x ∈ S) (u : E) :
    dirMin S u ≤ ⟪x, u⟫_ℝ :=
  csInf_le (hS_cpt.image (continuous_id.inner continuous_const)).bddBelow ⟨x, hx, rfl⟩

omit [FiniteDimensional ℝ E] in
private lemma inner_le_dirMax {S : Set E} (hS_cpt : IsCompact S) {x : E} (hx : x ∈ S) (u : E) :
    ⟪x, u⟫_ℝ ≤ dirMax S u :=
  le_csSup (hS_cpt.image (continuous_id.inner continuous_const)).bddAbove ⟨x, hx, rfl⟩

omit [FiniteDimensional ℝ E] in
private lemma dirWidth_nonneg {S : Set E} (hS_ne : S.Nonempty) (hS_cpt : IsCompact S) (u : E) :
    0 ≤ dirWidth S u := by
  obtain ⟨x₀, hx₀⟩ := hS_ne
  have h1 := dirMin_le_inner hS_cpt hx₀ u
  have h2 := inner_le_dirMax hS_cpt hx₀ u
  dsimp [dirWidth]; linarith

omit [FiniteDimensional ℝ E] in
private lemma abs_inner_sub_dirMid_le {S : Set E} (hS_cpt : IsCompact S) {x : E} (hx : x ∈ S)
    (u : E) : |⟪x, u⟫_ℝ - dirMid S u| ≤ dirWidth S u / 2 := by
  have h1 := dirMin_le_inner hS_cpt hx u
  have h2 := inner_le_dirMax hS_cpt hx u
  rw [abs_le]
  dsimp [dirMid, dirWidth]
  constructor <;> linarith

omit [FiniteDimensional ℝ E] in
private lemma continuous_dirMax {S : Set E} (hS_ne : S.Nonempty) (hS_cpt : IsCompact S) :
    Continuous (dirMax S) := by
  obtain ⟨R, hR⟩ := hS_cpt.isBounded.subset_closedBall (0 : E)
  have hR_nonneg : 0 ≤ R := by
    obtain ⟨x₀, hx₀⟩ := hS_ne
    exact (norm_nonneg x₀).trans (by simpa [mem_closedBall_zero_iff] using hR hx₀)
  have hle : ∀ u v : E, dirMax S u ≤ dirMax S v + R * dist u v := fun u v ↦ by
    refine csSup_le (hS_ne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hxR : ‖x‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hx
    have hdiff : ⟪x, u⟫_ℝ - ⟪x, v⟫_ℝ ≤ R * dist u v := by
      calc
        ⟪x, u⟫_ℝ - ⟪x, v⟫_ℝ = ⟪x, u - v⟫_ℝ := (inner_sub_right x u v).symm
        _ ≤ |⟪x, u - v⟫_ℝ| := le_abs_self _
        _ ≤ ‖x‖ * ‖u - v‖ := abs_real_inner_le_norm x (u - v)
        _ ≤ R * dist u v := by
          rw [dist_eq_norm]
          exact mul_le_mul_of_nonneg_right hxR (norm_nonneg _)
    linarith [inner_le_dirMax hS_cpt hx v]
  refine Metric.continuous_iff.mpr fun u ε hε ↦ ⟨ε / (R + 1), div_pos hε (by positivity), ?_⟩
  intro v huv
  rw [dist_comm] at huv
  have h1 := hle v u
  have h2 := hle u v
  rw [dist_comm] at h1
  have hRmul : R * dist u v < ε := by
    calc
      R * dist u v ≤ (R + 1) * dist u v := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (R + 1) * (ε / (R + 1)) := mul_lt_mul_of_pos_left huv (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

omit [FiniteDimensional ℝ E] in
private lemma continuous_dirWidth {S : Set E} (hS_ne : S.Nonempty) (hS_cpt : IsCompact S) :
    Continuous (dirWidth S) := by
  have hmax := continuous_dirMax hS_ne hS_cpt
  have hmin_eq : dirMin S = fun u ↦ -dirMax S (-u) := funext (dirMin_eq_neg_dirMax S)
  have hmin : Continuous (dirMin S) := by
    rw [hmin_eq]
    exact (hmax.comp continuous_neg).neg
  exact hmax.sub hmin

private def frameBasis {v : Fin (Module.finrank ℝ E) → E} (hv : Orthonormal ℝ v) :
    OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E :=
  OrthonormalBasis.mk hv
    (hv.linearIndependent.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)).ge

private def boxOfFrame {S : Set E} (hS_ne : S.Nonempty) (hS_cpt : IsCompact S)
    {v : Fin (Module.finrank ℝ E) → E} (hv : Orthonormal ℝ v) : OrientedBox E where
  center := ∑ i, dirMid S (v i) • v i
  frame := frameBasis hv
  sideLength := fun i ↦ dirWidth S (v i)
  sideLength_nonneg := fun i ↦ dirWidth_nonneg hS_ne hS_cpt (v i)

private lemma boxOfFrame_isBoundingBox {S : Set E} (hS_ne : S.Nonempty) (hS_cpt : IsCompact S)
    {v : Fin (Module.finrank ℝ E) → E} (hv : Orthonormal ℝ v) :
    (boxOfFrame hS_ne hS_cpt hv).IsBoundingBox S := by
  intro x hx i
  change |⟪x - ∑ j, dirMid S (v j) • v j, frameBasis hv i⟫_ℝ| ≤ dirWidth S (v i) / 2
  have hbasis : ∀ k, frameBasis hv k = v k := fun k ↦ by simp [frameBasis]
  have hsum : ∑ j, ⟪dirMid S (v j) • v j, frameBasis hv i⟫_ℝ = dirMid S (v i) := by
    refine (Finset.sum_eq_single i (fun j _ hij ↦ ?_) (by simp)).trans ?_
    · rw [real_inner_smul_left, ← hbasis j, (frameBasis hv).inner_eq_zero hij, mul_zero]
    · rw [real_inner_smul_left, ← hbasis i, (frameBasis hv).inner_eq_one, mul_one]
  rw [hbasis i, inner_sub_left, sum_inner, show ∑ j, ⟪dirMid S (v j) • v j, v i⟫_ℝ =
    ∑ j, ⟪dirMid S (v j) • v j, frameBasis hv i⟫_ℝ by simp_rw [hbasis i], hsum]
  exact abs_inner_sub_dirMid_le hS_cpt hx (v i)

private lemma dirWidth_le_sideLength {B : OrientedBox E} {S : Set E} (hS_ne : S.Nonempty)
    (hB : B.IsBoundingBox S) (i : Fin (Module.finrank ℝ E)) :
    dirWidth S (B.frame i) ≤ B.sideLength i := by
  have hmax : dirMax S (B.frame i) ≤ ⟪B.center, B.frame i⟫_ℝ + B.sideLength i / 2 := by
    refine csSup_le (hS_ne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hxi := (abs_le.mp (hB hx i)).2
    rw [inner_sub_left] at hxi
    linarith
  have hmin : ⟪B.center, B.frame i⟫_ℝ - B.sideLength i / 2 ≤ dirMin S (B.frame i) := by
    refine le_csInf (hS_ne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hxi := (abs_le.mp (hB hx i)).1
    rw [inner_sub_left] at hxi
    linarith
  dsimp [dirWidth]; linarith

private lemma isCompact_orthonormalSet :
    IsCompact {v : Fin (Module.finrank ℝ E) → E | Orthonormal ℝ v} := by
  let K : Set (Fin (Module.finrank ℝ E) → E) := {v | Orthonormal ℝ v}
  have hclosed : IsClosed K := by
    have heq : K = (⋂ i, {v : Fin (Module.finrank ℝ E) → E | ‖v i‖ = 1}) ∩
        ⋂ (i) (j) (_ : i ≠ j), {v : Fin (Module.finrank ℝ E) → E | ⟪v i, v j⟫_ℝ = 0} := by
      ext v
      simp only [K, Set.mem_ofPred_eq, mem_inter_iff, mem_iInter, orthonormal_iff_ite]
      refine ⟨fun hv ↦ ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, fun ⟨hn, ho⟩ i j ↦ ?_⟩
      · have h := hv i i
        simp only [ite_true, real_inner_self_eq_norm_sq] at h
        nlinarith [norm_nonneg (v i)]
      · simpa [hij] using hv i j
      · by_cases hij : i = j
        · subst hij
          simp [hn i]
        · simpa [hij] using ho i j hij
    rw [heq]
    refine IsClosed.inter
      (isClosed_iInter fun i ↦ isClosed_eq (continuous_norm.comp (continuous_apply i))
        continuous_const)
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_eq ((continuous_apply i).inner (continuous_apply j)) continuous_const)
  have hsub : K ⊆ Set.univ.pi fun _ : Fin (Module.finrank ℝ E) ↦ Metric.closedBall (0 : E) 1 := by
    intro v hv i _
    rw [Metric.mem_closedBall, dist_zero_right, hv.norm_eq_one i]
  exact (isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : E) 1).of_isClosed_subset hclosed hsub

/-- Every nonempty compact set in a finite-dimensional real inner product space admits an oriented
bounding box of minimal surface area. -/
theorem exists_isMinSurfaceAreaBox {S : Set E} (hS_ne : S.Nonempty) (hS_cpt : IsCompact S) :
    ∃ B : OrientedBox E, B.IsMinSurfaceAreaBox S := by
  let K : Set (Fin (Module.finrank ℝ E) → E) := {v | Orthonormal ℝ v}
  have hK_ne : K.Nonempty := ⟨⇑(stdOrthonormalBasis ℝ E), (stdOrthonormalBasis ℝ E).orthonormal⟩
  let surf : (Fin (Module.finrank ℝ E) → E) → ℝ :=
    fun v ↦ 2 * ∑ i, ∏ j ∈ Finset.univ.erase i, dirWidth S (v j)
  have hsurf_cont : Continuous surf :=
    continuous_const.mul (continuous_finsetSum _ fun i _ ↦ continuous_finsetProd _ fun j _ ↦
      (continuous_dirWidth hS_ne hS_cpt).comp (continuous_apply j))
  obtain ⟨v, hvK, hv_min⟩ := isCompact_orthonormalSet.exists_isMinOn hK_ne hsurf_cont.continuousOn
  have hv : Orthonormal ℝ v := hvK
  refine ⟨boxOfFrame hS_ne hS_cpt hv, boxOfFrame_isBoundingBox hS_ne hS_cpt hv, fun B' hB' ↦ ?_⟩
  have hsurf_eq : (boxOfFrame hS_ne hS_cpt hv).surfaceArea = surf v := rfl
  have hmin := hv_min (B'.frame.orthonormal : (⇑B'.frame : Fin (Module.finrank ℝ E) → E) ∈ K)
  have hle_B' : surf (⇑B'.frame) ≤ B'.surfaceArea := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by norm_num)
    exact Finset.prod_le_prod₀ (fun j _ ↦ dirWidth_nonneg hS_ne hS_cpt _) fun j _ ↦
      dirWidth_le_sideLength hS_ne hB' j
  exact hsurf_eq ▸ hmin.trans hle_B'

/-- If `B` has minimal surface area among bounding boxes of `S` and `B'` is any bounding box of
`S`, then `B.largestFacetArea ≤ Module.finrank ℝ E * B'.largestFacetArea`. -/
theorem largestFacetArea_le_finrank_mul_of_isMinSurfaceAreaBox {B B' : OrientedBox E} {S : Set E}
    (hB : B.IsMinSurfaceAreaBox S) (hB' : B'.IsBoundingBox S) :
    B.largestFacetArea ≤ (Module.finrank ℝ E : ℝ) * B'.largestFacetArea := by
  have h1 := B.two_mul_largestFacetArea_le_surfaceArea
  have h2 := hB.2 B' hB'
  have h3 := B'.surfaceArea_le_two_mul_finrank_mul_largestFacetArea
  linarith

end MinSurfaceArea

/-! ### 4. Orthogonal face projections, approximate convexity, and elongation -/

section FaceProjections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Measure

variable [MeasurableSpace E] [BorelSpace E]

/-- The `(d - 1)`-dimensional Lebesgue area of the orthogonal shadow of `S` onto `(ℝ ∙ B.frame i)ᗮ`.
-/
def OrientedBox.faceProjArea (B : OrientedBox E) (S : Set E)
    (i : Fin (Module.finrank ℝ E)) : ℝ :=
  volume.real (Convex.orthShadow (B.frame i) S)

/-- Definitional expansion of `Convex.OrientedBox.faceProjArea`. -/
theorem OrientedBox.faceProjArea_def (B : OrientedBox E) (S : Set E)
    (i : Fin (Module.finrank ℝ E)) :
    B.faceProjArea S i = volume.real (Convex.orthShadow (B.frame i) S) := by rfl

/-- The maximum coordinate face projection area of `S` across the axes of `B` (or `0` in dimension
zero). -/
def OrientedBox.maxFaceProjArea (B : OrientedBox E) (S : Set E) : ℝ :=
  if h : 0 < Module.finrank ℝ E then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (B.faceProjArea S)
  else 0

/-- Definitional expansion of `Convex.OrientedBox.maxFaceProjArea`. -/
theorem OrientedBox.maxFaceProjArea_def (B : OrientedBox E) (S : Set E) :
    B.maxFaceProjArea S =
      if h : 0 < Module.finrank ℝ E then
        Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (B.faceProjArea S)
      else 0 := by rfl

/-- Every face projection area is nonnegative. -/
theorem OrientedBox.faceProjArea_nonneg (B : OrientedBox E) (S : Set E)
    (i : Fin (Module.finrank ℝ E)) : 0 ≤ B.faceProjArea S i := measureReal_nonneg

/-- Reversing the orientation of the `i`-th frame axis preserves the face projection area. -/
theorem OrientedBox.faceProjArea_neg_frame (B : OrientedBox E) (S : Set E)
    (i : Fin (Module.finrank ℝ E)) :
    volume.real (Convex.orthShadow (-B.frame i) S) = B.faceProjArea S i := by
  rw [faceProjArea_def, Convex.volumeReal_orthShadow_neg]

/-- The orthogonal shadow of `B.toSet` along `B.frame i` has `(d - 1)`-dimensional Lebesgue volume
equal to `B.facetArea i`. -/
theorem OrientedBox.volume_real_orthShadow_frame_toSet (B : OrientedBox E)
    (i : Fin (Module.finrank ℝ E)) :
    volume.real (Convex.orthShadow (B.frame i) B.toSet) = B.facetArea i := by
  let s : Finset (Fin (Module.finrank ℝ E)) := Finset.univ.erase i
  let v : s → (ℝ ∙ B.frame i)ᗮ := fun j ↦
    ⟨B.frame j.1, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (B.frame.inner_eq_zero (Finset.ne_of_mem_erase j.2).symm)⟩
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    change ⟪B.frame j₁.1, B.frame j₂.1⟫_ℝ = if j₁ = j₂ then 1 else 0
    by_cases hjj : j₁ = j₂
    · subst hjj; simp
    · rw [ite_eq_right_iff.mpr fun h' ↦ False.elim (hjj h'),
        B.frame.inner_eq_zero (fun h ↦ hjj (Subtype.ext h))]
  have hfin_orth : Module.finrank ℝ (ℝ ∙ B.frame i)ᗮ = Fintype.card s := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ B.frame i)
    have hne : B.frame i ≠ 0 := by
      intro h0
      have h1 := B.frame.norm_eq_one i
      rw [h0, norm_zero] at h1
      norm_num at h1
    rw [finrank_span_singleton hne] at hsum
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
    omega
  let bOrth : OrthonormalBasis s ℝ (ℝ ∙ B.frame i)ᗮ :=
    OrthonormalBasis.mk hv
      (hv.linearIndependent.span_eq_top_of_card_eq_finrank' hfin_orth.symm).ge
  let c₀ : (ℝ ∙ B.frame i)ᗮ :=
    ⟨(ℝ ∙ B.frame i)ᗮ.starProjection B.center, Submodule.starProjection_apply_mem _ B.center⟩
  let ψ : (ℝ ∙ B.frame i)ᗮ ≃ᵃⁱ[ℝ] EuclideanSpace ℝ s :=
    (AffineIsometryEquiv.constVAdd ℝ (ℝ ∙ B.frame i)ᗮ (-c₀)).trans bOrth.repr.toAffineIsometryEquiv
  have hψ_apply : ∀ (y : (ℝ ∙ B.frame i)ᗮ) (j : s),
      ψ y j = ⟪(y : E) - B.center, B.frame j.1⟫_ℝ := fun y j ↦ by
    have hsub : ψ y = bOrth.repr (y - c₀) := by simp [ψ, neg_add_eq_sub]
    rw [hsub, bOrth.repr_apply_apply, real_inner_comm]
    change ⟪(y : E) - (c₀ : E), (bOrth j : E)⟫_ℝ = ⟪(y : E) - B.center, B.frame j.1⟫_ℝ
    have hb_eq : (bOrth j : E) = B.frame j.1 := by simp [bOrth, v]
    have hc₀_inner : ⟪(c₀ : E), B.frame j.1⟫_ℝ = ⟪B.center, B.frame j.1⟫_ℝ := by
      change ⟪(ℝ ∙ B.frame i)ᗮ.starProjection B.center, B.frame j.1⟫_ℝ = _
      rw [Submodule.inner_starProjection_left_eq_right (ℝ ∙ B.frame i)ᗮ B.center (B.frame j.1),
        Submodule.starProjection_eq_self_iff.mpr (v j).2]
    rw [hb_eq, inner_sub_left, inner_sub_left, hc₀_inner]
  let a : s → ℝ := fun j ↦ B.sideLength j.1 / 2
  have himg_set : ψ '' Convex.orthShadow (B.frame i) B.toSet =
      {z : EuclideanSpace ℝ s | ∀ j : s, |z j| ≤ a j} := by
    ext z
    simp only [mem_image, Convex.mem_orthShadow_iff_exists_line, mem_toSet_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, ⟨t, ht⟩, rfl⟩ j
      rw [hψ_apply]
      have hjk : j.1 ≠ i := Finset.ne_of_mem_erase j.2
      have hperp : ⟪(y : E) + t • B.frame i - B.center, B.frame j.1⟫_ℝ =
          ⟪(y : E) - B.center, B.frame j.1⟫_ℝ := by
        rw [show (y : E) + t • B.frame i - B.center = (y : E) - B.center + t • B.frame i by abel,
          inner_add_left, real_inner_smul_left, B.frame.inner_eq_zero hjk.symm, mul_zero, add_zero]
      rw [← hperp]
      exact ht j.1
    · intro hz
      refine ⟨ψ.symm z, ⟨⟪B.center, B.frame i⟫_ℝ, fun k ↦ ?_⟩, ψ.apply_symm_apply z⟩
      by_cases hki : k = i
      · subst hki
        have hy_orth : ⟪(ψ.symm z : E), B.frame k⟫_ℝ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp (ψ.symm z).2
        have hcalc : ⟪(ψ.symm z : E) + ⟪B.center, B.frame k⟫_ℝ • B.frame k - B.center,
            B.frame k⟫_ℝ = 0 := by
          rw [inner_sub_left, inner_add_left, hy_orth, zero_add, real_inner_smul_left,
            B.frame.inner_eq_one, mul_one, sub_self]
        rw [hcalc, abs_zero]
        exact div_nonneg (B.sideLength_nonneg k) (by norm_num)
      · have hks : k ∈ s := Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩
        have hperp : ⟪(ψ.symm z : E) + ⟪B.center, B.frame i⟫_ℝ • B.frame i - B.center,
            B.frame k⟫_ℝ = ⟪(ψ.symm z : E) - B.center, B.frame k⟫_ℝ := by
          rw [show (ψ.symm z : E) + ⟪B.center, B.frame i⟫_ℝ • B.frame i - B.center =
              (ψ.symm z : E) - B.center + ⟪B.center, B.frame i⟫_ℝ • B.frame i by abel,
            inner_add_left, real_inner_smul_left, B.frame.inner_eq_zero (Ne.symm hki), mul_zero,
            add_zero]
        rw [hperp, ← hψ_apply (ψ.symm z) ⟨k, hks⟩, ψ.apply_symm_apply z]
        exact hz ⟨k, hks⟩
  have hbox_closed : IsClosed {z : EuclideanSpace ℝ s | ∀ j : s, |z j| ≤ a j} := by
    have heq : {z : EuclideanSpace ℝ s | ∀ j : s, |z j| ≤ a j} =
        ⋂ j : s, (fun z : EuclideanSpace ℝ s ↦ |z j|) ⁻¹' Iic (a j) := by
      ext z; simp
    rw [heq]
    exact isClosed_iInter fun j ↦
      isClosed_Iic.preimage (continuous_abs.comp (PiLp.continuous_apply 2 _ j))
  have hpre : (@WithLp.toLp 2 (s → ℝ)) ⁻¹' {z : EuclideanSpace ℝ s | ∀ j : s, |z j| ≤ a j} =
      Set.Icc (-a) a := by
    ext x
    simp [Set.mem_Icc, Pi.le_def, abs_le, forall_and]
  have himg_vol : volume (ψ '' Convex.orthShadow (B.frame i) B.toSet) =
      volume (Convex.orthShadow (B.frame i) B.toSet) := by
    calc
      volume (ψ '' Convex.orthShadow (B.frame i) B.toSet) =
          (Measure.map ψ volume) (ψ '' Convex.orthShadow (B.frame i) B.toSet) := by
        rw [ψ.measurePreserving.map_eq]
      _ = volume (ψ ⁻¹' (ψ '' Convex.orthShadow (B.frame i) B.toSet)) :=
        Measure.map_apply ψ.continuous.measurable (himg_set ▸ hbox_closed.measurableSet)
      _ = volume (Convex.orthShadow (B.frame i) B.toSet) := by
        rw [Set.preimage_image_eq _ ψ.injective]
  have hvol_box : volume {z : EuclideanSpace ℝ s | ∀ j : s, |z j| ≤ a j} =
      volume (Set.Icc (-a) a) := by
    rw [← (PiLp.volume_preserving_toLp s).measure_preimage
      hbox_closed.measurableSet.nullMeasurableSet, hpre]
  have ha_le : -a ≤ a := fun j ↦
    neg_le_self (div_nonneg (B.sideLength_nonneg j.1) (by norm_num : (0 : ℝ) ≤ 2))
  rw [measureReal_def, ← himg_vol, himg_set, hvol_box, Real.volume_Icc_pi_toReal ha_le,
    facetArea_def]
  calc
    ∏ j : s, (a j - (-a) j) = ∏ j : s, B.sideLength j.1 := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp [a]; ring
    _ = ∏ j ∈ s, B.sideLength j := Finset.prod_coe_sort s B.sideLength

/-- The `i`-th face projection area of `B.toSet` equals `B.facetArea i`. -/
@[simp]
theorem OrientedBox.faceProjArea_toSet_eq_facetArea (B : OrientedBox E)
    (i : Fin (Module.finrank ℝ E)) :
    B.faceProjArea B.toSet i = B.facetArea i :=
  B.volume_real_orthShadow_frame_toSet i

/-- Every coordinate face projection area of a set contained in `B.toSet` is at most
`B.facetArea i`. -/
theorem OrientedBox.faceProjArea_le_facetArea {B : OrientedBox E} {S : Set E}
    (hB : B.IsBoundingBox S) (i : Fin (Module.finrank ℝ E)) :
    B.faceProjArea S i ≤ B.facetArea i := by
  rw [faceProjArea_def, ← B.volume_real_orthShadow_frame_toSet i]
  exact measureReal_mono (Convex.orthShadow_mono (B.frame i) hB)
    (Convex.isCompact_orthShadow (B.frame i) B.isCompact_toSet).measure_lt_top.ne

/-- In a nontrivial space, `B.maxFaceProjArea S` is the `Finset.univ.sup'` of
`B.faceProjArea S`. -/
theorem OrientedBox.maxFaceProjArea_eq_sup' [Nontrivial E] (B : OrientedBox E) (S : Set E) :
    B.maxFaceProjArea S =
      Finset.univ.sup' ⟨⟨0, Module.finrank_pos⟩, Finset.mem_univ _⟩ (B.faceProjArea S) := by
  rw [maxFaceProjArea_def, dite_eq_left Module.finrank_pos]

/-- The maximum face projection area is nonnegative. -/
theorem OrientedBox.maxFaceProjArea_nonneg (B : OrientedBox E) (S : Set E) :
    0 ≤ B.maxFaceProjArea S := by
  by_cases h : 0 < Module.finrank ℝ E
  · rw [maxFaceProjArea_def, dite_eq_left h]
    exact le_trans (B.faceProjArea_nonneg S ⟨0, h⟩)
      (Finset.le_sup' (B.faceProjArea S) (Finset.mem_univ _))
  · rw [maxFaceProjArea_def, dite_eq_right h]

/-- Every coordinate face projection area is at most `B.maxFaceProjArea S`. -/
theorem OrientedBox.faceProjArea_le_maxFaceProjArea (B : OrientedBox E) (S : Set E)
    (i : Fin (Module.finrank ℝ E)) :
    B.faceProjArea S i ≤ B.maxFaceProjArea S := by
  have h : 0 < Module.finrank ℝ E := Nat.zero_lt_of_lt i.isLt
  rw [maxFaceProjArea_def, dite_eq_left h]
  exact Finset.le_sup' (B.faceProjArea S) (Finset.mem_univ i)

/-- The maximum face projection area of any set contained in `B.toSet` is at most
`B.largestFacetArea`. -/
theorem OrientedBox.maxFaceProjArea_le_largestFacetArea {B : OrientedBox E} {S : Set E}
    (hB : B.IsBoundingBox S) : B.maxFaceProjArea S ≤ B.largestFacetArea := by
  by_cases h : 0 < Module.finrank ℝ E
  · rw [maxFaceProjArea_def, dite_eq_left h]
    exact (Finset.sup'_le_iff _ _).mpr fun i _ ↦
      (B.faceProjArea_le_facetArea hB i).trans (B.facetArea_le_largestFacetArea i)
  · rw [maxFaceProjArea_def, dite_eq_right h]
    exact B.largestFacetArea_nonneg

/-- The maximum face projection area of `B.toSet` equals `B.largestFacetArea`. -/
@[simp]
theorem OrientedBox.maxFaceProjArea_toSet_eq_largestFacetArea (B : OrientedBox E) :
    B.maxFaceProjArea B.toSet = B.largestFacetArea := by
  by_cases h : 0 < Module.finrank ℝ E
  · rw [maxFaceProjArea_def, largestFacetArea_def, dite_eq_left h, dite_eq_left h]
    exact Finset.sup'_congr _ rfl fun i _ ↦ B.faceProjArea_toSet_eq_facetArea i
  · rw [maxFaceProjArea_def, largestFacetArea_def, dite_eq_right h, dite_eq_right h]

@[simp]
theorem OrientedBox.faceProjArea_vadd_box (v : E) (B : OrientedBox E) (S : Set E)
    (i : Fin (Module.finrank ℝ E)) : (B.vadd v).faceProjArea S i = B.faceProjArea S i := by rfl

@[simp]
theorem OrientedBox.faceProjArea_vadd (B : OrientedBox E) (v : E) (S : Set E)
    (i : Fin (Module.finrank ℝ E)) : B.faceProjArea (v +ᵥ S) i = B.faceProjArea S i := by
  rw [faceProjArea_def, Convex.orthShadow_vadd, measureReal_def, measure_vadd, ← measureReal_def,
    faceProjArea_def]

@[simp]
theorem OrientedBox.faceProjArea_smul_box (r : ℝ) (hr : 0 ≤ r) (B : OrientedBox E) (S : Set E)
    (i : Fin (Module.finrank ℝ E)) :
    (B.smul r hr).faceProjArea S i = B.faceProjArea S i := by rfl

/-- Nonnegative scaling scales every face projection area by `r ^ (Module.finrank ℝ E - 1)`. -/
theorem OrientedBox.faceProjArea_smul (B : OrientedBox E) {r : ℝ} (hr : 0 ≤ r) (S : Set E)
    (i : Fin (Module.finrank ℝ E)) :
    B.faceProjArea (r • S) i = r ^ (Module.finrank ℝ E - 1) * B.faceProjArea S i := by
  have hfin_orth : Module.finrank ℝ (ℝ ∙ B.frame i)ᗮ = Module.finrank ℝ E - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ B.frame i)
    have hne : B.frame i ≠ 0 := by
      intro h0
      have h1 := B.frame.norm_eq_one i
      rw [h0, norm_zero] at h1
      norm_num at h1
    rw [finrank_span_singleton hne] at hsum
    omega
  rw [faceProjArea_def, Convex.orthShadow_smul_right, measureReal_def,
    Measure.addHaar_smul_of_nonneg volume hr, hfin_orth, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr _), ← measureReal_def, faceProjArea_def]

@[simp]
theorem OrientedBox.maxFaceProjArea_vadd_box (v : E) (B : OrientedBox E) (S : Set E) :
    (B.vadd v).maxFaceProjArea S = B.maxFaceProjArea S := by rfl

/-- Translating `S` leaves `B.maxFaceProjArea S` unchanged. -/
@[simp]
theorem OrientedBox.maxFaceProjArea_vadd (B : OrientedBox E) (v : E) (S : Set E) :
    B.maxFaceProjArea (v +ᵥ S) = B.maxFaceProjArea S := by
  by_cases h : 0 < Module.finrank ℝ E
  · rw [maxFaceProjArea_def, maxFaceProjArea_def, dite_eq_left h, dite_eq_left h]
    exact Finset.sup'_congr _ rfl fun i _ ↦ B.faceProjArea_vadd v S i
  · rw [maxFaceProjArea_def, maxFaceProjArea_def, dite_eq_right h, dite_eq_right h]

@[simp]
theorem OrientedBox.maxFaceProjArea_smul_box (r : ℝ) (hr : 0 ≤ r) (B : OrientedBox E)
    (S : Set E) : (B.smul r hr).maxFaceProjArea S = B.maxFaceProjArea S := by rfl

/-- Nonnegative scaling scales `B.maxFaceProjArea S` by `r ^ (Module.finrank ℝ E - 1)`. -/
theorem OrientedBox.maxFaceProjArea_smul (B : OrientedBox E) {r : ℝ} (hr : 0 ≤ r) (S : Set E) :
    B.maxFaceProjArea (r • S) = r ^ (Module.finrank ℝ E - 1) * B.maxFaceProjArea S := by
  by_cases h : 0 < Module.finrank ℝ E
  · rw [maxFaceProjArea_def, maxFaceProjArea_def, dite_eq_left h, dite_eq_left h]
    have hfun : B.faceProjArea (r • S) =
        fun i ↦ r ^ (Module.finrank ℝ E - 1) * B.faceProjArea S i :=
      funext fun i ↦ B.faceProjArea_smul hr S i
    rw [hfun]
    exact (Finset.mul₀_sup' (pow_nonneg hr _) (B.faceProjArea S) Finset.univ _).symm
  · simp [maxFaceProjArea_def, dite_eq_right h]

/-- `S` is `c`-approximately convex relative to `B` when `B.maxFaceProjArea S` is at least
`c * B.largestFacetArea`. -/
def IsApproxConvexRelBox (c : ℝ) (B : OrientedBox E) (S : Set E) : Prop :=
  c * B.largestFacetArea ≤ B.maxFaceProjArea S

/-- Definitional expansion of `Convex.IsApproxConvexRelBox`. -/
theorem isApproxConvexRelBox_def (c : ℝ) (B : OrientedBox E) (S : Set E) :
    IsApproxConvexRelBox c B S = (c * B.largestFacetArea ≤ B.maxFaceProjArea S) := by rfl

@[simp]
theorem isApproxConvexRelBox_iff (c : ℝ) (B : OrientedBox E) (S : Set E) :
    IsApproxConvexRelBox c B S ↔ c * B.largestFacetArea ≤ B.maxFaceProjArea S := by rfl

/-- Translation invariance equivalence for approximate convexity relative to a box. -/
theorem isApproxConvexRelBox_vadd_iff (c : ℝ) (v : E) (B : OrientedBox E) (S : Set E) :
    IsApproxConvexRelBox c (B.vadd v) (v +ᵥ S) ↔ IsApproxConvexRelBox c B S := by
  simp [isApproxConvexRelBox_iff]

/-- Approximate convexity relative to a box is invariant under simultaneous translation. -/
theorem IsApproxConvexRelBox.vadd {c : ℝ} {B : OrientedBox E} {S : Set E}
    (h : IsApproxConvexRelBox c B S) (v : E) : IsApproxConvexRelBox c (B.vadd v) (v +ᵥ S) :=
  (isApproxConvexRelBox_vadd_iff c v B S).mpr h

/-- Positive scaling preserves and reflects approximate convexity relative to a box. -/
theorem isApproxConvexRelBox_smul_iff (c : ℝ) {r : ℝ} (hr : 0 < r) (B : OrientedBox E)
    (S : Set E) :
    IsApproxConvexRelBox c (B.smul r hr.le) (r • S) ↔ IsApproxConvexRelBox c B S := by
  have hrpow : 0 < r ^ (Module.finrank ℝ E - 1) := pow_pos hr _
  simp only [isApproxConvexRelBox_iff, OrientedBox.largestFacetArea_smul,
    OrientedBox.maxFaceProjArea_smul_box, OrientedBox.maxFaceProjArea_smul B hr.le]
  rw [← mul_assoc, mul_comm c _, mul_assoc, mul_le_mul_iff_right₀ hrpow]

/-- Approximate convexity relative to a box is invariant under simultaneous positive dilation. -/
theorem IsApproxConvexRelBox.smul {c : ℝ} {B : OrientedBox E} {S : Set E}
    (h : IsApproxConvexRelBox c B S) {r : ℝ} (hr : 0 < r) :
    IsApproxConvexRelBox c (B.smul r hr.le) (r • S) :=
  (isApproxConvexRelBox_smul_iff c hr B S).mpr h

/-- Every oriented box is `1`-approximately convex relative to itself. -/
theorem isApproxConvexRelBox_one_self (B : OrientedBox E) :
    IsApproxConvexRelBox 1 B B.toSet := by
  simp [isApproxConvexRelBox_iff]

end Measure

/-- An oriented box `B` has elongation exponent `δ` when `1 / 2 ≤ δ ≤ 1` and its maximum side
length equals `B.largestFacetArea ^ δ`. -/
def HasElongation (B : OrientedBox E) (δ : ℝ) : Prop :=
  1 / 2 ≤ δ ∧ δ ≤ 1 ∧ B.maxSideLength = B.largestFacetArea ^ δ

/-- Definitional expansion of `Convex.HasElongation`. -/
theorem hasElongation_def (B : OrientedBox E) (δ : ℝ) :
    HasElongation B δ = (1 / 2 ≤ δ ∧ δ ≤ 1 ∧ B.maxSideLength = B.largestFacetArea ^ δ) := by rfl

@[simp]
theorem hasElongation_iff (B : OrientedBox E) (δ : ℝ) :
    HasElongation B δ ↔ 1 / 2 ≤ δ ∧ δ ≤ 1 ∧ B.maxSideLength = B.largestFacetArea ^ δ := by rfl

/-- Translation invariance equivalence for box elongation. -/
theorem hasElongation_vadd_iff (v : E) (B : OrientedBox E) (δ : ℝ) :
    HasElongation (B.vadd v) δ ↔ HasElongation B δ := by simp [hasElongation_iff]

/-- Translating an oriented box preserves its elongation exponent. -/
theorem HasElongation.vadd {B : OrientedBox E} {δ : ℝ} (h : HasElongation B δ) (v : E) :
    HasElongation (B.vadd v) δ := (hasElongation_vadd_iff v B δ).mpr h

end FaceProjections

/-! ### 5. Concrete 3-dimensional cuboid witnesses -/

section Witness3D

private def stdBox3 (s : Fin 3 → ℝ) (hs : ∀ j, 0 ≤ s j) :
    OrientedBox (EuclideanSpace ℝ (Fin 3)) where
  center := 0
  frame := (EuclideanSpace.basisFun (Fin 3) ℝ).reindex (finCongr finrank_euclideanSpace_fin).symm
  sideLength := fun i ↦ s (finCongr finrank_euclideanSpace_fin i)
  sideLength_nonneg := fun _ ↦ hs _

private lemma prod_erase_fin3 (f : Fin 3 → ℝ) :
    (∏ k ∈ Finset.univ.erase (0 : Fin 3), f k = f 1 * f 2) ∧
    (∏ k ∈ Finset.univ.erase (1 : Fin 3), f k = f 0 * f 2) ∧
    (∏ k ∈ Finset.univ.erase (2 : Fin 3), f k = f 0 * f 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide, Finset.prod_pair (by decide)]
  · rw [show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide, Finset.prod_pair (by decide)]
  · rw [show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide, Finset.prod_pair (by decide)]

private lemma facetArea_stdBox3 (s : Fin 3 → ℝ) (hs : ∀ j, 0 ≤ s j)
    (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :
    (stdBox3 s hs).facetArea i =
      ∏ j ∈ Finset.univ.erase (finCongr finrank_euclideanSpace_fin i), s j := by
  let e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  rw [OrientedBox.facetArea_def]
  refine Finset.prod_bij (fun k _ ↦ e k) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_ (fun _ _ ↦ rfl)
  · intro k hk
    rw [Finset.mem_erase] at hk ⊢
    exact ⟨fun h ↦ hk.1 (e.injective h), Finset.mem_univ _⟩
  · intro j hj
    rw [Finset.mem_erase] at hj
    refine ⟨e.symm j, Finset.mem_erase.mpr ⟨fun h ↦ hj.1 (by simpa [e] using congrArg e h),
      Finset.mem_univ _⟩, e.apply_symm_apply j⟩

/-- Standard axis-aligned `1 × 2 × 3` cuboid in `EuclideanSpace ℝ (Fin 3)` centered at `0`. -/
def unitCuboid123 : OrientedBox (EuclideanSpace ℝ (Fin 3)) :=
  stdBox3 ![(1 : ℝ), 2, 3] fun j ↦ by fin_cases j <;> norm_num

/-- Definitional expansion of `Convex.unitCuboid123`. -/
theorem unitCuboid123_def :
    unitCuboid123 =
      ⟨0, (EuclideanSpace.basisFun (Fin 3) ℝ).reindex
        (finCongr finrank_euclideanSpace_fin).symm,
        fun i ↦ ![(1 : ℝ), 2, 3] (finCongr finrank_euclideanSpace_fin i),
        fun i ↦ by
          rcases hk : finCongr finrank_euclideanSpace_fin i with ⟨k, _⟩
          interval_cases k <;> norm_num⟩ := by rfl

@[simp]
theorem unitCuboid123_center : unitCuboid123.center = 0 := by rfl

@[simp]
theorem unitCuboid123_frame :
    unitCuboid123.frame = (EuclideanSpace.basisFun (Fin 3) ℝ).reindex
      (finCongr finrank_euclideanSpace_fin).symm := by rfl

@[simp]
theorem unitCuboid123_sideLength (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :
    unitCuboid123.sideLength i =
      ![(1 : ℝ), 2, 3] (finCongr finrank_euclideanSpace_fin i) := by rfl

/-- The box volume of the `1 × 2 × 3` cuboid equals `6`. -/
theorem unitCuboid123_boxVolume : unitCuboid123.boxVolume = 6 := by
  let e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  rw [OrientedBox.boxVolume_def]
  have hprod : ∏ i, unitCuboid123.sideLength i = ∏ j : Fin 3, ![(1 : ℝ), 2, 3] j :=
    Fintype.prod_equiv e _ _ fun _ ↦ rfl
  rw [hprod, Fin.prod_univ_three]
  norm_num

/-- The Lebesgue volume of the `1 × 2 × 3` cuboid equals `6`. -/
theorem unitCuboid123_volume_real : volume.real unitCuboid123.toSet = 6 := by
  rw [OrientedBox.volume_real_toSet_eq_boxVolume, unitCuboid123_boxVolume]

/-- The largest facet area of the `1 × 2 × 3` cuboid equals `6`. -/
theorem unitCuboid123_largestFacetArea : unitCuboid123.largestFacetArea = 6 := by
  let e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  obtain ⟨hp0, hp1, hp2⟩ := prod_erase_fin3 ![(1 : ℝ), 2, 3]
  refine le_antisymm ?_ ?_
  · rw [unitCuboid123.largestFacetArea_eq_sup']
    refine (Finset.sup'_le_iff _ _).mpr fun i _ ↦ ?_
    change (stdBox3 ![(1 : ℝ), 2, 3] _).facetArea i ≤ 6
    rw [facetArea_stdBox3]
    rcases hk : e i with ⟨k, _⟩
    interval_cases k
    · change ∏ j ∈ Finset.univ.erase (0 : Fin 3), _ ≤ _; rw [hp0]; norm_num
    · change ∏ j ∈ Finset.univ.erase (1 : Fin 3), _ ≤ _; rw [hp1]; norm_num
    · change ∏ j ∈ Finset.univ.erase (2 : Fin 3), _ ≤ _; rw [hp2]; norm_num
  · have h0 : unitCuboid123.facetArea (e.symm 0) = 6 := by
      change (stdBox3 ![(1 : ℝ), 2, 3] _).facetArea (e.symm 0) = 6
      rw [facetArea_stdBox3, Equiv.apply_symm_apply, hp0]
      norm_num
    exact h0 ▸ unitCuboid123.facetArea_le_largestFacetArea (e.symm 0)

/-- The surface area of the `1 × 2 × 3` cuboid equals `22`. -/
theorem unitCuboid123_surfaceArea : unitCuboid123.surfaceArea = 22 := by
  let e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  obtain ⟨hp0, hp1, hp2⟩ := prod_erase_fin3 ![(1 : ℝ), 2, 3]
  rw [OrientedBox.surfaceArea_def]
  have hsum : ∑ i, unitCuboid123.facetArea i =
      ∑ j : Fin 3, ∏ k ∈ Finset.univ.erase j, ![(1 : ℝ), 2, 3] k :=
    Fintype.sum_equiv e _ _ fun i ↦ facetArea_stdBox3 _ _ i
  rw [hsum, Fin.sum_univ_three, hp0, hp1, hp2]
  norm_num

/-- The maximum coordinate face projection area of the `1 × 2 × 3` cuboid equals `6`. -/
theorem unitCuboid123_maxFaceProjArea :
    unitCuboid123.maxFaceProjArea unitCuboid123.toSet = 6 := by
  rw [OrientedBox.maxFaceProjArea_toSet_eq_largestFacetArea, unitCuboid123_largestFacetArea]

/-- The `1 × 2 × 3` cuboid is `1`-approximately convex relative to itself. -/
theorem unitCuboid123_isApproxConvexRelBox :
    IsApproxConvexRelBox 1 unitCuboid123 unitCuboid123.toSet :=
  isApproxConvexRelBox_one_self unitCuboid123

/-- A `2 × 4 × 4` cuboid in `EuclideanSpace ℝ (Fin 3)` witnesses elongation exponent `1 / 2`. -/
theorem exists_cuboid_hasElongation_half :
    ∃ B : OrientedBox (EuclideanSpace ℝ (Fin 3)),
      B.maxSideLength = 4 ∧ B.largestFacetArea = 16 ∧ HasElongation B (1 / 2) := by
  let e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  let B := stdBox3 ![(2 : ℝ), 4, 4] fun j ↦ by fin_cases j <;> norm_num
  have hmax : B.maxSideLength = 4 := by
    refine le_antisymm ?_ ?_
    · rw [B.maxSideLength_eq_sup']
      refine (Finset.sup'_le_iff _ _).mpr fun i _ ↦ ?_
      change ![(2 : ℝ), 4, 4] (e i) ≤ 4
      rcases hk : e i with ⟨k, _⟩
      interval_cases k <;> norm_num
    · have h1 : B.sideLength (e.symm 1) = 4 := by
        change ![(2 : ℝ), 4, 4] (e (e.symm 1)) = 4; simp
      exact h1 ▸ B.sideLength_le_maxSideLength (e.symm 1)
  have hfac : B.largestFacetArea = 16 := by
    obtain ⟨hp0, hp1, hp2⟩ := prod_erase_fin3 ![(2 : ℝ), 4, 4]
    refine le_antisymm ?_ ?_
    · rw [B.largestFacetArea_eq_sup']
      refine (Finset.sup'_le_iff _ _).mpr fun i _ ↦ ?_
      rw [facetArea_stdBox3]
      rcases hk : e i with ⟨k, _⟩
      interval_cases k
      · change ∏ j ∈ Finset.univ.erase (0 : Fin 3), _ ≤ _; rw [hp0]; norm_num
      · change ∏ j ∈ Finset.univ.erase (1 : Fin 3), _ ≤ _; rw [hp1]; norm_num
      · change ∏ j ∈ Finset.univ.erase (2 : Fin 3), _ ≤ _; rw [hp2]; norm_num
    · have h0 : B.facetArea (e.symm 0) = 16 := by
        rw [facetArea_stdBox3, Equiv.apply_symm_apply, hp0]; norm_num
      exact h0 ▸ B.facetArea_le_largestFacetArea (e.symm 0)
  refine ⟨B, hmax, hfac, ?_⟩
  rw [hasElongation_iff, hmax, hfac, ← Real.sqrt_eq_rpow,
    show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨le_rfl, by norm_num, rfl⟩

end Witness3D

end Convex

end
