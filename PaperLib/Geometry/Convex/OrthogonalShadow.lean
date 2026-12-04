module

public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.Homothetic
public import PaperLib.Geometry.Convex.ProjectionBody
public import PaperLib.Geometry.Convex.Tomography.Basic
public import PaperLib.Geometry.Convex.Zonotope
public import PaperLib.Geometry.Polygon.Convex.FanDissection
public import PaperLib.Geometry.Symmetrization.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Hausdorff

import PaperLib.Analysis.PolyhedralBanach.Polytope
import PaperLib.Geometry.Convex.MinkowskiCaratheodory
import PaperLib.Geometry.Convex.Polytope.MakaiVolume
import PaperLib.Geometry.Convex.Polytope.SimplexCriteria
import PaperLib.Geometry.Convex.PseudoCone.BoundaryMeasure
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Orthogonal Shadows, Hyperplane Cones, Bipyramids, and Zhang's Inequality

Reusable finite-dimensional convex geometry for orthogonal shadows, hyperplane cones and
bipyramids, and Zhang's projection-volume inequality (1991):

- **Orthogonal shadows (`Convex.orthShadow`)**: subspace-valued orthogonal projection onto
  `(ℝ ∙ u)ᗮ`, convexity/compactness/scaling invariances, extreme-point and polytope
  preservation, bridge to `ConvexBody.projArea`, and identification of `(n - 1)`-dimensional
  Lebesgue volume on `(ℝ ∙ u)ᗮ` with `(n - 1)`-dimensional Euclidean Hausdorff measure
  `μHE[finrank ℝ E - 1]` on `PaperLib.Convex.hyperplaneProj u S`.
- **Hyperplane cones and bipyramids**: Cavalieri volume formulas for cones and double cones over
  compact convex bases `B ⊆ (ℝ ∙ e)ᗮ` (`Convex.volumeReal_cone_orthogonal`,
  `Convex.volumeReal_bipyramid_orthogonal`, `Convex.volumeReal_symmBipyramid_orthogonal`).
- **Zhang's inequality (1991)**: for every nonempty compact convex set `K ⊆ E` in a nontrivial
  finite-dimensional real inner product space of dimension `n = Module.finrank ℝ E` and every
  chord `u ∈ K - K`,
  `n⁻¹ * ‖u‖ * volume.real (orthShadow u K) ≤ volume.real K`,
  along with the `ConvexBody.projArea` form, Hausdorff form, and the planar two-chord determinant
  bound `2⁻¹ * |o.areaForm (p₃ - p₁) (p₄ - p₂)| ≤ volume.real K`.

## Main declarations

- `Convex.orthShadow`, `Convex.orthShadow_def`, `Convex.mem_orthShadow_iff`,
  `Convex.mem_orthShadow_iff_exists_line`, `Convex.image_coe_orthShadow`,
  `Convex.isPolytope_orthShadow_iff_hyperplaneProj`, `Convex.image_coe_extremePoints_orthShadow`,
  `Convex.ncard_extremePoints_orthShadow`, `Convex.volume_orthShadow_eq_euclideanHausdorffMeasure`,
  `Convex.volumeReal_orthShadow_eq_euclideanHausdorffMeasure_real`,
  `ConvexBody.projArea_eq_norm_mul_volumeReal_orthShadow`.
- `Convex.convexHull_insert_eq_lineMap`, `Convex.convexHull_pair_union_eq_union_cones`,
  `Convex.volumeReal_cone_orthogonal`, `Convex.volumeReal_bipyramid_orthogonal`,
  `Convex.volumeReal_symmBipyramid_orthogonal`.
- `Convex.zhang_bipyramid_subset_steinerSymmetral`, `Convex.zhang_inequality`,
  `Convex.zhang_inequality_sub`, `ConvexBody.zhang_inequality`,
  `Convex.zhang_inequality_hausdorff`, `Convex.volumeReal_segment_oneDim`,
  `Convex.two_inv_mul_abs_areaForm_le_volumeReal`,
  `Convex.two_inv_mul_abs_areaForm_le_volumeReal_sub`.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set
open scoped EuclideanGeometry InnerProductSpace Pointwise RealInnerProductSpace

namespace Convex

/-! ### 1. Orthogonal shadows and Hausdorff-measure equivalence -/

section OrthShadow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The orthogonal shadow of `S ⊆ E` in `(ℝ ∙ u)ᗮ`, namely the preimage of
`PaperLib.Convex.hyperplaneProj u S` under the canonical inclusion `(ℝ ∙ u)ᗮ → E`. -/
noncomputable def orthShadow (u : E) (S : Set E) : Set (ℝ ∙ u)ᗮ :=
  Subtype.val ⁻¹' PaperLib.Convex.hyperplaneProj u S

/-- Definitional unfolding of `Convex.orthShadow`. -/
theorem orthShadow_def (u : E) (S : Set E) :
    orthShadow u S = Subtype.val ⁻¹' PaperLib.Convex.hyperplaneProj u S := rfl

/-- Membership criterion for `Convex.orthShadow`: `y ∈ orthShadow u S` iff `(y : E)` is the
orthogonal complement projection of some `x ∈ S`. -/
@[simp, grind =]
theorem mem_orthShadow_iff {u : E} {S : Set E} {y : (ℝ ∙ u)ᗮ} :
    y ∈ orthShadow u S ↔ ∃ x ∈ S, (ℝ ∙ u)ᗮ.starProjection x = (y : E) := by
  rw [orthShadow_def, mem_preimage, PaperLib.Convex.mem_hyperplaneProj_iff]

/-- Line-fiber membership criterion for `Convex.orthShadow`. -/
theorem mem_orthShadow_iff_exists_line {u : E} {S : Set E} {y : (ℝ ∙ u)ᗮ} :
    y ∈ orthShadow u S ↔ ∃ t : ℝ, (y : E) + t • u ∈ S := by
  rw [mem_orthShadow_iff]
  constructor
  · rintro ⟨x, hx, hy⟩
    have hdiff : x - (y : E) ∈ ℝ ∙ u := by
      have hdecomp := (ℝ ∙ u).starProjection_add_starProjection_orthogonal x
      rw [← hy, ← eq_sub_of_add_eq hdecomp]
      exact Submodule.starProjection_apply_mem _ x
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hdiff
    exact ⟨t, by convert hx using 1; rw [ht]; abel⟩
  · rintro ⟨t, ht⟩
    refine ⟨(y : E) + t • u, ht, ?_⟩
    rw [map_add, Submodule.starProjection_eq_self_iff.mpr y.2, map_smul,
      Submodule.starProjection_orthogonalComplement_singleton_eq_zero u, smul_zero, add_zero]

/-- Image characterization of `Convex.orthShadow`. -/
theorem image_coe_orthShadow (u : E) (S : Set E) :
    Subtype.val '' orthShadow u S = PaperLib.Convex.hyperplaneProj u S := by
  ext x
  simp only [mem_image, mem_orthShadow_iff, PaperLib.Convex.mem_hyperplaneProj_iff,
    Subtype.exists]
  exact ⟨fun ⟨y, _, ⟨z, hz, hzy⟩, hyx⟩ ↦ ⟨z, hz, hyx ▸ hzy⟩,
    fun ⟨z, hz, hzx⟩ ↦ ⟨(ℝ ∙ u)ᗮ.starProjection z, Submodule.starProjection_apply_mem _ z,
      ⟨z, hz, rfl⟩, hzx⟩⟩

/-- Monotonicity of `Convex.orthShadow` under set inclusion. -/
theorem orthShadow_mono (u : E) {S T : Set E} (hST : S ⊆ T) :
    orthShadow u S ⊆ orthShadow u T := by
  intro y hy; rw [mem_orthShadow_iff] at hy ⊢; obtain ⟨x, hx, hxy⟩ := hy; exact ⟨x, hST hx, hxy⟩

/-- A nonempty subset `S` has a nonempty `Convex.orthShadow u S`. -/
theorem orthShadow_nonempty (u : E) {S : Set E} (hS : S.Nonempty) :
    (orthShadow u S).Nonempty :=
  let ⟨x, hx⟩ := hS
  ⟨⟨(ℝ ∙ u)ᗮ.starProjection x, Submodule.starProjection_apply_mem _ x⟩,
    by rw [mem_orthShadow_iff]; exact ⟨x, hx, rfl⟩⟩

/-- Convexity is preserved by `Convex.orthShadow`. -/
theorem convex_orthShadow (u : E) {S : Set E} (hS : Convex ℝ S) :
    Convex ℝ (orthShadow u S) := by
  rw [orthShadow_def, PaperLib.Convex.hyperplaneProj_def]
  exact (hS.linear_image ((ℝ ∙ u)ᗮ.starProjection : E →ₗ[ℝ] E)).linear_preimage (ℝ ∙ u)ᗮ.subtype

/-- Compactness is preserved by `Convex.orthShadow`. -/
theorem isCompact_orthShadow (u : E) {S : Set E} (hS : IsCompact S) :
    IsCompact (orthShadow u S) := by
  let P : E →L[ℝ] (ℝ ∙ u)ᗮ :=
    ((ℝ ∙ u)ᗮ.starProjection).codRestrict (ℝ ∙ u)ᗮ (Submodule.starProjection_apply_mem _)
  have himg : orthShadow u S = P '' S := by
    ext y; simp only [mem_orthShadow_iff, mem_image, P]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, Subtype.ext hxy⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, congrArg Subtype.val hxy⟩⟩
  rw [himg]; exact hS.image P.continuous

/-- Scaling a set scales its `Convex.orthShadow`. -/
theorem orthShadow_smul_right (u : E) (c : ℝ) (S : Set E) :
    orthShadow u (c • S) = c • orthShadow u S := by
  ext y; simp only [mem_orthShadow_iff, mem_smul_set]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩
    refine ⟨⟨(ℝ ∙ u)ᗮ.starProjection x, Submodule.starProjection_apply_mem _ x⟩,
      ⟨x, hx, rfl⟩, Subtype.ext ?_⟩
    rw [Submodule.coe_smul, ← map_smul]; exact hy
  · rintro ⟨z, ⟨x, hx, hzx⟩, hzy⟩
    refine ⟨c • x, ⟨x, hx, rfl⟩, ?_⟩
    rw [map_smul, hzx, ← Submodule.coe_smul, hzy]

/-- Translating a set translates its `Convex.orthShadow` by the projected vector. -/
theorem orthShadow_vadd (u v : E) (S : Set E) :
    orthShadow u (v +ᵥ S) =
      (⟨(ℝ ∙ u)ᗮ.starProjection v, Submodule.starProjection_apply_mem _ v⟩ : (ℝ ∙ u)ᗮ) +ᵥ
        orthShadow u S := by
  ext y; simp only [mem_orthShadow_iff, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  constructor
  · rintro ⟨z, hz, hzy⟩
    refine ⟨z - v, by simpa [sub_eq_add_neg, add_comm] using hz, ?_⟩
    rw [map_sub, hzy, Submodule.coe_add, Submodule.coe_neg]; abel
  · rintro ⟨z, hz, hzy⟩
    refine ⟨v + z, by simpa [add_comm v z] using hz, ?_⟩
    rw [map_add, hzy, Submodule.coe_add, Submodule.coe_neg]; abel

/-- Nonempty interior of `S` yields nonempty interior of `Convex.orthShadow u S`. -/
theorem nonempty_interior_orthShadow [FiniteDimensional ℝ E] (u : E) {S : Set E}
    (hS : (interior S).Nonempty) : (interior (orthShadow u S)).Nonempty := by
  let P : E →L[ℝ] (ℝ ∙ u)ᗮ :=
    ((ℝ ∙ u)ᗮ.starProjection).codRestrict (ℝ ∙ u)ᗮ (Submodule.starProjection_apply_mem _)
  have hsurj : Function.Surjective P := fun y ↦ ⟨(y : E), Subtype.ext (by simp [P])⟩
  have hopen : IsOpen (P '' interior S) :=
    P.toLinearMap.isOpenMap_of_finiteDimensional hsurj _ isOpen_interior
  obtain ⟨x₀, hx₀⟩ := hS
  refine ⟨P x₀, mem_interior.mpr ⟨P '' interior S, ?_, hopen, ⟨x₀, hx₀, rfl⟩⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_orthShadow_iff]
  exact ⟨x, interior_subset hx, rfl⟩

/-- `Convex.IsPolytope` is preserved and reflected between `orthShadow u S` and
`PaperLib.Convex.hyperplaneProj u S`. -/
theorem isPolytope_orthShadow_iff_hyperplaneProj (u : E) (S : Set E) :
    IsPolytope (orthShadow u S) ↔ IsPolytope (PaperLib.Convex.hyperplaneProj u S) := by
  classical
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨F.image Subtype.val, ?_⟩
    have hsub : Subtype.val '' convexHull ℝ (F : Set (ℝ ∙ u)ᗮ) =
        convexHull ℝ (Subtype.val '' (F : Set (ℝ ∙ u)ᗮ)) :=
      ((ℝ ∙ u)ᗮ.subtype).image_convexHull (F : Set (ℝ ∙ u)ᗮ)
    rw [Finset.coe_image, ← hsub, hF]
    exact image_coe_orthShadow u S
  · rintro ⟨F, hF⟩
    let P : E →ₗ[ℝ] (ℝ ∙ u)ᗮ :=
      ((ℝ ∙ u)ᗮ.starProjection : E →ₗ[ℝ] E).codRestrict (ℝ ∙ u)ᗮ
        (Submodule.starProjection_apply_mem _)
    refine ⟨F.image P, ?_⟩
    rw [Finset.coe_image, ← P.image_convexHull (F : Set E), hF]
    ext y
    simp only [mem_image, mem_orthShadow_iff, PaperLib.Convex.mem_hyperplaneProj_iff, P]
    constructor
    · rintro ⟨z, ⟨x, hx, hzx⟩, hzy⟩
      refine ⟨x, hx, ?_⟩
      rw [← hzy]
      change (ℝ ∙ u)ᗮ.starProjection x = (ℝ ∙ u)ᗮ.starProjection z
      rw [← hzx]
      exact (Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ x)).symm
    · rintro ⟨x, hx, hxy⟩
      refine ⟨(y : E), ⟨x, hx, hxy⟩, Subtype.ext ?_⟩
      change (ℝ ∙ u)ᗮ.starProjection (y : E) = (y : E)
      exact Submodule.starProjection_eq_self_iff.mpr y.2

/-- The image of `(orthShadow u S).extremePoints ℝ` under `Subtype.val` equals
`(PaperLib.Convex.hyperplaneProj u S).extremePoints ℝ`. -/
theorem image_coe_extremePoints_orthShadow (u : E) (S : Set E) :
    Subtype.val '' (orthShadow u S).extremePoints ℝ =
      (PaperLib.Convex.hyperplaneProj u S).extremePoints ℝ := by
  let L : (ℝ ∙ u)ᗮ →ₗ[ℝ] E := (ℝ ∙ u)ᗮ.subtype
  have hL_inj : Function.Injective L := Subtype.coe_injective
  rw [← (image_coe_orthShadow u S :
    L '' orthShadow u S = PaperLib.Convex.hyperplaneProj u S)]
  ext z; simp only [mem_image, mem_extremePoints]
  constructor
  · rintro ⟨y, ⟨hy, hy_ext⟩, rfl⟩
    refine ⟨⟨y, hy, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ ⟨t, s, ht, hs, hts, htab⟩
    have hmem : y ∈ openSegment ℝ a b :=
      ⟨t, s, ht, hs, hts, hL_inj (by simpa [L, map_add, map_smul] using htab)⟩
    have hae := hy_ext a ha b hb hmem
    exact ⟨congrArg L hae.1, congrArg L hae.2⟩
  · rintro ⟨⟨y, hy, rfl⟩, hz_ext⟩
    refine ⟨y, ⟨hy, fun a ha b hb ⟨t, s, ht, hs, hts, htab⟩ ↦ ?_⟩, rfl⟩
    have hmem : L y ∈ openSegment ℝ (L a) (L b) :=
      ⟨t, s, ht, hs, hts, by simpa [L, map_add, map_smul] using congrArg L htab⟩
    have hL := hz_ext (L a) ⟨a, ha, rfl⟩ (L b) ⟨b, hb, rfl⟩ hmem
    exact ⟨hL_inj hL.1, hL_inj hL.2⟩

/-- Extreme-point cardinalities of `orthShadow u S` and `PaperLib.Convex.hyperplaneProj u S`
coincide. -/
theorem ncard_extremePoints_orthShadow (u : E) (S : Set E) :
    ((orthShadow u S).extremePoints ℝ).ncard =
      ((PaperLib.Convex.hyperplaneProj u S).extremePoints ℝ).ncard := by
  rw [← image_coe_extremePoints_orthShadow u S, Set.InjOn.ncard_image (Subtype.coe_injective.injOn)]

section Measure

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Every linear isometric equivalence between finite-dimensional real inner product spaces
preserves Lebesgue volume of images. -/
theorem volume_image_linearIsometryEquiv {G H : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H] (e : G ≃ₗᵢ[ℝ] H) (S : Set G) :
    volume (e '' S) = volume S := by
  have hmp : Measure.map e.toMeasurableEquiv volume = volume := e.measurePreserving.map_eq
  calc volume (e '' S)
      = (Measure.map e.toMeasurableEquiv volume) (e.toMeasurableEquiv '' S) := by rw [hmp]; rfl
    _ = volume (e.toMeasurableEquiv ⁻¹' (e.toMeasurableEquiv '' S)) :=
        e.toMeasurableEquiv.map_apply _
    _ = volume S := by rw [Set.preimage_image_eq S e.toMeasurableEquiv.injective]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma starProjection_congr {U V : Submodule ℝ E} [U.HasOrthogonalProjection]
    [V.HasOrthogonalProjection] (h : U = V) (x : E) :
    U.starProjection x = V.starProjection x := by
  subst h; rfl

/-- Identical span yields equal Lebesgue measure of `Convex.orthShadow`. -/
theorem volume_orthShadow_congr_span {u v : E} (hspan : (ℝ ∙ u) = (ℝ ∙ v)) (S : Set E) :
    volume.real (orthShadow u S) = volume.real (orthShadow v S) := by
  have horth : (ℝ ∙ u)ᗮ = (ℝ ∙ v)ᗮ := congrArg (fun M : Submodule ℝ E ↦ Mᗮ) hspan
  let e : (ℝ ∙ u)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ := LinearIsometryEquiv.ofEq _ _ horth
  have hstar : ∀ x : E, (ℝ ∙ u)ᗮ.starProjection x = (ℝ ∙ v)ᗮ.starProjection x :=
    starProjection_congr horth
  have he_img : e '' orthShadow u S = orthShadow v S := by
    ext y; simp only [mem_image, mem_orthShadow_iff, e]
    refine ⟨fun ⟨z, ⟨x, hx, hzx⟩, hzy⟩ ↦ ⟨x, hx, by
        rw [← hstar, hzx]
        exact congrArg Subtype.val hzy⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨⟨(ℝ ∙ u)ᗮ.starProjection x, Submodule.starProjection_apply_mem _ x⟩,
        ⟨x, hx, rfl⟩, Subtype.ext (by
          change (ℝ ∙ u)ᗮ.starProjection x = (y : E)
          rw [hstar, hxy])⟩⟩
  rw [← he_img, measureReal_def, measureReal_def, volume_image_linearIsometryEquiv]

/-- Rescaling the projection direction by a nonzero scalar preserves
`volume.real (orthShadow u S)`. -/
theorem volumeReal_orthShadow_smul_left {c : ℝ} (hc : c ≠ 0) (u : E) (S : Set E) :
    volume.real (orthShadow (c • u) S) = volume.real (orthShadow u S) :=
  volume_orthShadow_congr_span (Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc) u) S

/-- Negating the projection direction preserves `volume.real (orthShadow u S)`. -/
@[simp, grind =]
theorem volumeReal_orthShadow_neg (u : E) (S : Set E) :
    volume.real (orthShadow (-u) S) = volume.real (orthShadow u S) := by
  have hspan : (ℝ ∙ (-u)) = (ℝ ∙ u) := by
    rw [← neg_one_smul ℝ u]
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (by norm_num : (-1 : ℝ) ≠ 0)) u
  exact volume_orthShadow_congr_span hspan S

/-- For any `u ≠ 0` and Borel `PaperLib.Convex.hyperplaneProj u S` (in particular, any compact
`S`), the `(n - 1)`-dimensional Lebesgue measure of `orthShadow u S` equals the
`(n - 1)`-dimensional Euclidean Hausdorff measure of `PaperLib.Convex.hyperplaneProj u S`. -/
theorem volume_orthShadow_eq_euclideanHausdorffMeasure {u : E} (hu : u ≠ 0) {S : Set E}
    (hmeas : MeasurableSet (PaperLib.Convex.hyperplaneProj u S)) :
    volume (orthShadow u S) = μHE[finrank ℝ E - 1] (PaperLib.Convex.hyperplaneProj u S) := by
  let e : E := ‖u‖⁻¹ • u
  have he : ‖e‖ = 1 := norm_smul_inv_norm hu
  have hspan : (ℝ ∙ u) = (ℝ ∙ e) :=
    (Submodule.span_singleton_smul_eq
      (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hu))) u).symm
  have horth : (ℝ ∙ u)ᗮ = (ℝ ∙ e)ᗮ := congrArg (fun M : Submodule ℝ E ↦ Mᗮ) hspan
  let iso : (ℝ ∙ u)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ e)ᗮ := LinearIsometryEquiv.ofEq _ _ horth
  have he_img :
      iso '' orthShadow u S =
        {y : (ℝ ∙ e)ᗮ | (y : E) + (0 : ℝ) • e ∈ PaperLib.Convex.hyperplaneProj u S} := by
    ext y
    simp only [mem_image, mem_ofPred_eq, zero_smul, add_zero, orthShadow_def, mem_preimage]
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ by
        have hcoe : (z : E) = (y : E) := congrArg Subtype.val hzy
        rwa [← hcoe],
      fun hy ↦ ⟨⟨y, horth.symm ▸ y.2⟩, hy, Subtype.ext rfl⟩⟩
  have hinter :
      PaperLib.Convex.hyperplaneProj u S ∩ {x : E | ⟪x, e⟫ = 0} =
        PaperLib.Convex.hyperplaneProj u S :=
    inter_eq_left.mpr fun x hx ↦ Submodule.mem_orthogonal_singleton_iff_inner_left.mp
      (horth ▸ PaperLib.Convex.hyperplaneProj_subset_orthogonal u S hx)
  rw [← volume_image_linearIsometryEquiv iso, he_img,
    volume_hyperplaneSection_eq_euclideanHausdorffMeasure he 0 hmeas, hinter]

/-- Real-valued version of `Convex.volume_orthShadow_eq_euclideanHausdorffMeasure` for compact
sets `S`. -/
theorem volumeReal_orthShadow_eq_euclideanHausdorffMeasure_real {u : E} (hu : u ≠ 0) {S : Set E}
    (hS : IsCompact S) :
    volume.real (orthShadow u S) =
      μHE[finrank ℝ E - 1].real (PaperLib.Convex.hyperplaneProj u S) := by
  have hmeas : MeasurableSet (PaperLib.Convex.hyperplaneProj u S) := by
    rw [PaperLib.Convex.hyperplaneProj_def]
    exact (hS.image ((ℝ ∙ u)ᗮ.starProjection : E →L[ℝ] E).continuous).isClosed.measurableSet
  rw [measureReal_def, measureReal_def, volume_orthShadow_eq_euclideanHausdorffMeasure hu hmeas]

end Measure

end OrthShadow

/-! ### 2. Hyperplane cone and bipyramid volume formulas -/

section ConeAndBipyramid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Cone hull parameterization: for a nonempty convex set `B₀` and point `p`,
`convexHull ℝ (insert p B₀)` consists of all `(1 - t) • y + t • p` with `t ∈ [0, 1]` and
`y ∈ B₀`. -/
theorem convexHull_insert_eq_lineMap {p : E} {B₀ : Set E} (hB₀_ne : B₀.Nonempty)
    (hB₀_conv : Convex ℝ B₀) :
    convexHull ℝ (insert p B₀) =
      {x : E | ∃ t ∈ Icc (0 : ℝ) 1, ∃ y ∈ B₀, x = (1 - t) • y + t • p} := by
  let C : Set E := {x : E | ∃ t ∈ Icc (0 : ℝ) 1, ∃ y ∈ B₀, x = (1 - t) • y + t • p}
  have hC_conv : Convex ℝ C := by
    rintro _ ⟨t₁, ht₁, y₁, hy₁, rfl⟩ _ ⟨t₂, ht₂, y₂, hy₂, rfl⟩ a b ha hb hab
    let s : ℝ := a * t₁ + b * t₂
    have hs0 : 0 ≤ s := add_nonneg (mul_nonneg ha ht₁.1) (mul_nonneg hb ht₂.1)
    have hs1 : s ≤ 1 := by nlinarith [ht₁.2, ht₂.2]
    rcases eq_or_lt_of_le (by linarith : 0 ≤ 1 - s) with h1s0 | h1s_pos
    · obtain ⟨y₀, hy₀⟩ := hB₀_ne
      have hat1 : a * (1 - t₁) = 0 := by
        nlinarith [mul_nonneg ha (sub_nonneg.mpr ht₁.2), mul_nonneg hb (sub_nonneg.mpr ht₂.2)]
      have hbt2 : b * (1 - t₂) = 0 := by
        nlinarith [mul_nonneg ha (sub_nonneg.mpr ht₁.2), mul_nonneg hb (sub_nonneg.mpr ht₂.2)]
      refine ⟨1, ⟨zero_le_one, le_rfl⟩, y₀, hy₀, ?_⟩
      have hs_eq : s = 1 := by linarith
      calc a • ((1 - t₁) • y₁ + t₁ • p) + b • ((1 - t₂) • y₂ + t₂ • p)
          = (a * (1 - t₁)) • y₁ + (b * (1 - t₂)) • y₂ + s • p := by
            simp only [smul_add, smul_smul, s, add_smul]; abel
        _ = (1 - 1 : ℝ) • y₀ + (1 : ℝ) • p := by rw [hat1, hbt2, hs_eq]; simp
    · let y : E := (a * (1 - t₁) / (1 - s)) • y₁ + (b * (1 - t₂) / (1 - s)) • y₂
      have hy_mem : y ∈ B₀ := hB₀_conv hy₁ hy₂
        (div_nonneg (mul_nonneg ha (sub_nonneg.mpr ht₁.2)) h1s_pos.le)
        (div_nonneg (mul_nonneg hb (sub_nonneg.mpr ht₂.2)) h1s_pos.le)
        (by rw [← add_div, div_eq_one_iff_eq h1s_pos.ne']; dsimp [s]; linear_combination hab)
      refine ⟨s, ⟨hs0, hs1⟩, y, hy_mem, ?_⟩
      simp only [y, smul_add, smul_smul, mul_div_cancel₀ _ h1s_pos.ne', s, add_smul]
      abel
  refine Subset.antisymm (convexHull_min ?_ hC_conv) ?_
  · rintro x (rfl | hx)
    · obtain ⟨y₀, hy₀⟩ := hB₀_ne; exact ⟨1, ⟨zero_le_one, le_rfl⟩, y₀, hy₀, by simp⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, x, hx, by simp⟩
  · rintro _ ⟨t, ht, y, hy, rfl⟩
    exact convex_convexHull ℝ (insert p B₀)
      (subset_convexHull ℝ _ (Or.inr hy)) (subset_convexHull ℝ _ (Or.inl rfl))
      (sub_nonneg.mpr ht.2) ht.1 (by ring)

private lemma volumeReal_cone_orthogonal_pos [Nontrivial E] {e : E} (he : ‖e‖ = 1) (p : E)
    (hp : 0 < ⟪e, p⟫_ℝ) {B : Set (ℝ ∙ e)ᗮ} (hB_ne : B.Nonempty) (hB_conv : Convex ℝ B)
    (hB_cpt : IsCompact B) :
    volume.real (convexHull ℝ (insert p (Subtype.val '' B))) =
      (Module.finrank ℝ E : ℝ)⁻¹ * ⟪e, p⟫_ℝ * volume.real B := by
  let h : ℝ := ⟪e, p⟫_ℝ
  let p₀ : (ℝ ∙ e)ᗮ := ⟨(ℝ ∙ e)ᗮ.starProjection p, Submodule.starProjection_apply_mem _ p⟩
  have hp_eq : p = (p₀ : E) + h • e := by
    have hdec := EuclideanGeometry.inner_smul_add_orthComplProj_of_norm_eq_one he p
    rw [EuclideanGeometry.orthComplProj_def] at hdec
    simpa [p₀, h, add_comm] using hdec.symm
  let C : Set E := convexHull ℝ (insert p (Subtype.val '' B))
  have hC_eq : C = {x : E | ∃ t ∈ Icc (0 : ℝ) 1, ∃ y ∈ B, x = (1 - t) • (y : E) + t • p} := by
    rw [show C = convexHull ℝ (insert p (Subtype.val '' B)) from rfl,
      convexHull_insert_eq_lineMap (hB_ne.image Subtype.val)
        (hB_conv.linear_image (ℝ ∙ e)ᗮ.subtype)]
    ext x; simp
  have hC_cpt : IsCompact C := (hB_cpt.image continuous_subtype_val).insert p |>.convexHull
  have hvol := TauCeti.volume_eq_lintegral_volume_hyperplaneSection e he
    hC_cpt.isClosed.measurableSet.nullMeasurableSet
  have hslice : ∀ s ∈ Ioo 0 h,
      {y : (ℝ ∙ e)ᗮ | (y : E) + s • e ∈ C} = ((s / h) • p₀) +ᵥ ((1 - s / h) • B) := fun s hs ↦ by
    ext y; simp only [mem_ofPred_eq, hC_eq, mem_vadd_set, mem_smul_set, vadd_eq_add]
    constructor
    · rintro ⟨t, ht, z, hz, heq⟩
      have hcoord : s = t * h := by
        have h1 := congrArg (fun a : E ↦ ⟪e, a⟫_ℝ) heq
        rw [TauCeti.inner_add_smul e he y s, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.2,
          mul_zero, zero_add] at h1
        exact h1
      have ht_eq : t = s / h := eq_div_of_mul_eq hp.ne' hcoord.symm
      rw [ht_eq] at heq
      refine ⟨(1 - s / h) • z, ⟨z, hz, rfl⟩, Subtype.ext ?_⟩
      have hy_eq : (y : E) = (1 - s / h) • (z : E) + (s / h) • (p₀ : E) := by
        have hsum : (y : E) + s • e = ((1 - s / h) • (z : E) + (s / h) • (p₀ : E)) +
            ((s / h) * h) • e := by
          rw [heq, hp_eq, smul_add, smul_smul]; abel
        rw [div_mul_cancel₀ s hp.ne'] at hsum; exact add_right_cancel hsum
      rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, hy_eq]; abel
    · rintro ⟨_, ⟨z, hz, rfl⟩, hzy⟩
      let t : ℝ := s / h
      refine ⟨t, ⟨(div_pos hs.1 hp).le, (div_le_one hp).mpr hs.2.le⟩, z, hz, ?_⟩
      have hy_eq : (y : E) = (1 - t) • (z : E) + t • (p₀ : E) := by
        have h' := congrArg Subtype.val hzy
        simp only [Submodule.coe_add, Submodule.coe_smul] at h'
        rw [← h']; abel
      rw [hy_eq, hp_eq, smul_add, smul_smul, show t * h = s from div_mul_cancel₀ s hp.ne']; abel
  have hout : ∀ s ∉ Icc 0 h, {y : (ℝ ∙ e)ᗮ | (y : E) + s • e ∈ C} = ∅ := fun s hs ↦ by
    ext y; simp only [mem_ofPred_eq, hC_eq, mem_empty_iff_false, iff_false]
    rintro ⟨t, ht, z, _, heq⟩
    have hs_eq : s = t * h := by
      have h1 := congrArg (fun a : E ↦ ⟪e, a⟫_ℝ) heq
      rw [TauCeti.inner_add_smul e he y s, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.2,
        mul_zero, zero_add] at h1
      exact h1
    exact hs ⟨hs_eq ▸ mul_nonneg ht.1 hp.le, hs_eq ▸ mul_le_of_le_one_left hp.le ht.2⟩
  have hfin_dim : Module.finrank ℝ (ℝ ∙ e)ᗮ = Module.finrank ℝ E - 1 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
    rw [finrank_span_singleton (norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero))] at h1
    omega
  have hae : (fun s : ℝ ↦ volume {y : (ℝ ∙ e)ᗮ | (y : E) + s • e ∈ C}) =ᵐ[volume]
      (Ioo 0 h).indicator fun s ↦
        ENNReal.ofReal ((1 - s / h) ^ (Module.finrank ℝ E - 1)) * volume B := by
    filter_upwards [compl_mem_ae_iff.mpr (((Set.finite_singleton h).insert 0).measure_zero volume)]
      with s hs
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hs
    by_cases hsI : s ∈ Ioo 0 h
    · rw [indicator_of_mem hsI, hslice s hsI, measure_vadd,
        Measure.addHaar_smul_of_nonneg volume (sub_nonneg.mpr ((div_le_one hp).mpr hsI.2.le)),
        hfin_dim]
    · have hs_notIcc : s ∉ Icc 0 h := fun ⟨h0, hh⟩ ↦
        hsI ⟨lt_of_le_of_ne h0 (Ne.symm hs.1), lt_of_le_of_ne hh hs.2⟩
      rw [indicator_of_notMem hsI, hout s hs_notIcc, measure_empty]
  have hdim_pos : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  have hint :
      ∫⁻ s in Ioo 0 h, ENNReal.ofReal ((1 - s / h) ^ (Module.finrank ℝ E - 1)) =
        ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹ * h) := by
    have hcont : Continuous fun s : ℝ ↦ (1 - s / h) ^ (Module.finrank ℝ E - 1) := by fun_prop
    have hnn : ∀ s ∈ Ioo 0 h, 0 ≤ (1 - s / h) ^ (Module.finrank ℝ E - 1) := fun s hs ↦
      pow_nonneg (sub_nonneg.mpr ((div_le_one hp).mpr hs.2.le)) _
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hcont.integrableOn_Ioc.mono_set Ioo_subset_Ioc_self)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ hnn)),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp.le,
      intervalIntegral.integral_comp_div (fun u : ℝ ↦ (1 - u) ^ (Module.finrank ℝ E - 1)) hp.ne',
      zero_div, div_self hp.ne',
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (Module.finrank ℝ E - 1)) 1,
      sub_self, sub_zero, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero,
      one_div, smul_eq_mul, Nat.cast_sub hdim_pos, Nat.cast_one]
    congr 1; ring
  have hvol_C : volume C = ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹ * h) * volume B := by
    rw [hvol, lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioo,
      lintegral_mul_const _ (by fun_prop), hint]
  rw [measureReal_def, hvol_C, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) hp.le), ← measureReal_def]

/-- **Orthogonal hyperplane cone volume formula**. -/
theorem volumeReal_cone_orthogonal [Nontrivial E] {e : E} (he : ‖e‖ = 1) (p : E)
    {B : Set (ℝ ∙ e)ᗮ} (hB_ne : B.Nonempty) (hB_conv : Convex ℝ B) (hB_cpt : IsCompact B) :
    volume.real (convexHull ℝ (insert p (Subtype.val '' B))) =
      (Module.finrank ℝ E : ℝ)⁻¹ * |⟪e, p⟫_ℝ| * volume.real B := by
  rcases lt_trichotomy ⟪e, p⟫_ℝ 0 with hp_neg | hp_zero | hp_pos
  · have hneg : 0 < ⟪-e, p⟫_ℝ := by rw [inner_neg_left]; linarith
    have horth : (ℝ ∙ (-e))ᗮ = (ℝ ∙ e)ᗮ := by
      ext x; simp [Submodule.mem_orthogonal_singleton_iff_inner_right]
    let iso : (ℝ ∙ e)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ (-e))ᗮ := LinearIsometryEquiv.ofEq _ _ horth.symm
    let B' : Set (ℝ ∙ (-e))ᗮ := iso '' B
    have himg : Subtype.val '' B' = Subtype.val '' B := by
      ext x
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, by simp [iso]⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨iso y, ⟨y, hy, rfl⟩, by simp [iso]⟩
    have hvolB : volume.real B' = volume.real B := by
      rw [measureReal_def, measureReal_def, show B' = iso '' B from rfl,
        volume_image_linearIsometryEquiv]
    rw [← himg, volumeReal_cone_orthogonal_pos (by simpa using he) p hneg (hB_ne.image iso)
      (hB_conv.linear_image iso.toLinearEquiv.toLinearMap) (hB_cpt.image iso.continuous),
      hvolB, inner_neg_left, abs_of_neg hp_neg]
  · have hsub : insert p (Subtype.val '' B) ⊆ ((ℝ ∙ e)ᗮ : Set E) := by
      rintro x (rfl | ⟨y, _, rfl⟩)
      · exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hp_zero
      · exact y.2
    have htop : (ℝ ∙ e)ᗮ ≠ ⊤ := fun h ↦ by
      have h1 : ⟪e, e⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (h ▸ trivial)
      rw [real_inner_self_eq_norm_sq, he] at h1; norm_num at h1
    have hnull : volume (convexHull ℝ (insert p (Subtype.val '' B))) = 0 :=
      measure_mono_null (convexHull_min hsub (ℝ ∙ e)ᗮ.convex)
        (Measure.addHaar_submodule volume _ htop)
    simp [measureReal_def, hnull, hp_zero]
  · rw [abs_of_pos hp_pos]
    exact volumeReal_cone_orthogonal_pos he p hp_pos hB_ne hB_conv hB_cpt

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma cone_mem_of_mixed_combination {B₀ : Set E} (hB₀_conv : Convex ℝ B₀)
    {p₁ p₂ m w : E} (hm : m ∈ B₀) (hw : w ∈ B₀) {a b c₁ c₂ c₃ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (_hab : a + b = 1) (hm_eq : a • p₁ + b • p₂ = m)
    (_hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hcsum : c₁ + c₂ + c₃ = 1)
    (hcmp : c₂ * a ≤ c₁ * b) :
    c₁ • p₁ + c₂ • p₂ + c₃ • w ∈ convexHull ℝ (insert p₁ B₀) := by
  rw [convexHull_insert_eq_lineMap ⟨m, hm⟩ hB₀_conv]
  let t' : ℝ := c₁ - c₂ * a / b
  have ht'0 : 0 ≤ t' := by dsimp [t']; rw [sub_nonneg, div_le_iff₀ hb]; exact hcmp
  have ht'1 : t' ≤ 1 := by
    have : 0 ≤ c₂ * a / b := div_nonneg (mul_nonneg hc₂ ha.le) hb.le; linarith
  rcases eq_or_lt_of_le (sub_nonneg.mpr ht'1) with h1t0 | h1t_pos
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, w, hw, ?_⟩
    have hmul : 0 ≤ c₂ * a / b := div_nonneg (mul_nonneg hc₂ ha.le) hb.le
    have hsum0 : c₂ + c₂ * a / b + c₃ = 0 := by dsimp [t'] at h1t0; linarith
    have hc₂0 : c₂ = 0 := by linarith
    have hc₁1 : c₁ = 1 := by linarith
    have hc₃0 : c₃ = 0 := by linarith
    rw [hc₁1, hc₂0, hc₃0]; simp
  · let α : ℝ := c₂ / b / (1 - t')
    let β : ℝ := c₃ / (1 - t')
    have hαβ : α + β = 1 := by
      dsimp [α, β, t']
      have h1 : c₂ / b + c₃ = 1 - (c₁ - c₂ * a / b) := by
        have h2 : c₂ / b - c₂ * a / b = c₂ := by field_simp [hb.ne']; nlinarith
        linarith
      rw [← add_div, div_eq_one_iff_eq h1t_pos.ne']; exact h1
    refine ⟨t', ⟨ht'0, ht'1⟩, α • m + β • w,
      hB₀_conv hm hw (div_nonneg (div_nonneg hc₂ hb.le) h1t_pos.le)
        (div_nonneg hc₃ h1t_pos.le) hαβ, ?_⟩
    dsimp [α, β]
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h1t_pos.ne',
      mul_div_cancel₀ _ h1t_pos.ne', ← hm_eq]
    have hc2_eq : (c₂ / b) • (a • p₁ + b • p₂) = (c₂ * a / b) • p₁ + c₂ • p₂ := by
      rw [smul_add, smul_smul, smul_smul, show c₂ / b * a = c₂ * a / b by ring,
        show c₂ / b * b = c₂ from div_mul_cancel₀ c₂ hb.ne']
    rw [hc2_eq, show t' • p₁ = c₁ • p₁ - (c₂ * a / b) • p₁ from sub_smul c₁ (c₂ * a / b) p₁]
    abel

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Double-cone convex-hull decomposition**: whenever `B₀` is convex and `segment ℝ p₁ p₂` meets
`B₀`, `convexHull ℝ ({p₁, p₂} ∪ B₀)` equals the union of the two single-apex cones over `B₀`. -/
theorem convexHull_pair_union_eq_union_cones {B₀ : Set E} (hB₀_conv : Convex ℝ B₀) {p₁ p₂ : E}
    (hmeet : (segment ℝ p₁ p₂ ∩ B₀).Nonempty) :
    convexHull ℝ ({p₁, p₂} ∪ B₀) =
      convexHull ℝ (insert p₁ B₀) ∪ convexHull ℝ (insert p₂ B₀) := by
  obtain ⟨m, hm_seg, hm_B₀⟩ := hmeet
  obtain ⟨a, b, ha, hb, hab, hm_eq⟩ := hm_seg
  refine Subset.antisymm ?_ (union_subset
    (convexHull_mono (fun x hx ↦ hx.elim (fun h ↦ Or.inl (Or.inl h)) Or.inr))
    (convexHull_mono (fun x hx ↦ hx.elim (fun h ↦ Or.inl (Or.inr h)) Or.inr)))
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    have hp₂ : p₂ ∈ B₀ := by
      have hm_eq' : m = p₂ := by rw [← hm_eq, zero_smul, zero_add, hb1, one_smul]
      exact hm_eq' ▸ hm_B₀
    have hpair : ({p₁, p₂} ∪ B₀ : Set E) = insert p₁ B₀ := by
      ext z; simp only [mem_union, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun h ↦ h.elim (fun h' ↦ h'.elim Or.inl fun hp ↦ Or.inr (hp ▸ hp₂)) Or.inr,
        fun h ↦ h.elim (fun hp ↦ Or.inl (Or.inl hp)) Or.inr⟩
    rw [hpair]; exact subset_union_left
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    have hp₁ : p₁ ∈ B₀ := by
      have hm_eq' : m = p₁ := by rw [← hm_eq, ha1, one_smul, zero_smul, add_zero]
      exact hm_eq' ▸ hm_B₀
    have hpair : ({p₁, p₂} ∪ B₀ : Set E) = insert p₂ B₀ := by
      ext z; simp only [mem_union, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun h ↦ h.elim (fun h' ↦ h'.elim (fun hp ↦ Or.inr (hp ▸ hp₁)) Or.inl) Or.inr,
        fun h ↦ h.elim (fun hp ↦ Or.inl (Or.inr hp)) Or.inr⟩
    rw [hpair]; exact subset_union_right
  · have hpair_eq : ({p₁, p₂} ∪ B₀ : Set E) = insert p₁ (insert p₂ B₀) := by ext z; simp [or_assoc]
    have hstep : convexHull ℝ (insert p₁ (insert p₂ B₀)) =
        convexHull ℝ (insert p₁ (convexHull ℝ (insert p₂ B₀))) := by
      refine Subset.antisymm
        (convexHull_mono (insert_subset (Or.inl rfl)
          (fun z hz ↦ Or.inr (subset_convexHull ℝ _ hz))))
        (convexHull_min (insert_subset (subset_convexHull ℝ _ (Or.inl rfl))
          (convexHull_mono (subset_insert p₁ _))) (convex_convexHull ℝ _))
    rw [hpair_eq, hstep, convexHull_insert_eq_lineMap
      ⟨m, subset_convexHull ℝ _ (Or.inr hm_B₀)⟩ (convex_convexHull ℝ _)]
    rintro x ⟨t, ht, y, hy, rfl⟩
    rw [convexHull_insert_eq_lineMap ⟨m, hm_B₀⟩ hB₀_conv] at hy
    obtain ⟨s, hs, w, hw, rfl⟩ := hy
    have hx_eq : (1 - t) • ((1 - s) • w + s • p₂) + t • p₁ =
        t • p₁ + ((1 - t) * s) • p₂ + ((1 - t) * (1 - s)) • w := by
      rw [smul_add, smul_smul, smul_smul]; abel
    rw [hx_eq]
    have hc₂ : 0 ≤ (1 - t) * s := mul_nonneg (sub_nonneg.mpr ht.2) hs.1
    have hc₃ : 0 ≤ (1 - t) * (1 - s) := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hs.2)
    have hcsum : t + (1 - t) * s + (1 - t) * (1 - s) = 1 := by ring
    by_cases hcmp : (1 - t) * s * a ≤ t * b
    · exact Or.inl (cone_mem_of_mixed_combination hB₀_conv hm_B₀ hw ha_pos hb_pos hab hm_eq
        ht.1 hc₂ hc₃ hcsum hcmp)
    · rw [add_comm (t • p₁)]
      refine Or.inr (cone_mem_of_mixed_combination hB₀_conv hm_B₀ hw hb_pos ha_pos
        (by linarith) (by rw [add_comm]; exact hm_eq) hc₂ ht.1 hc₃ (by linarith)
        (not_le.mp hcmp).le)

/-- **Orthogonal bipyramid volume formula**. -/
theorem volumeReal_bipyramid_orthogonal [Nontrivial E] {e : E} (he : ‖e‖ = 1)
    {B : Set (ℝ ∙ e)ᗮ} (hB_ne : B.Nonempty) (hB_conv : Convex ℝ B) (hB_cpt : IsCompact B)
    {p₁ p₂ : E} (hp₁ : 0 ≤ ⟪e, p₁⟫_ℝ) (hp₂ : ⟪e, p₂⟫_ℝ ≤ 0)
    (hmeet : (segment ℝ p₁ p₂ ∩ (Subtype.val '' B)).Nonempty) :
    volume.real (convexHull ℝ ({p₁, p₂} ∪ Subtype.val '' B)) =
      (Module.finrank ℝ E : ℝ)⁻¹ * (⟪e, p₁⟫_ℝ - ⟪e, p₂⟫_ℝ) * volume.real B := by
  let B₀ : Set E := Subtype.val '' B
  have hB₀_conv : Convex ℝ B₀ := hB_conv.linear_image (ℝ ∙ e)ᗮ.subtype
  have hdec := convexHull_pair_union_eq_union_cones hB₀_conv hmeet
  let C₁ : Set E := convexHull ℝ (insert p₁ B₀)
  let C₂ : Set E := convexHull ℝ (insert p₂ B₀)
  have hC₁_cpt : IsCompact C₁ := (hB_cpt.image continuous_subtype_val).insert p₁ |>.convexHull
  have hC₂_cpt : IsCompact C₂ := (hB_cpt.image continuous_subtype_val).insert p₂ |>.convexHull
  have hC₁_sub : C₁ ⊆ {x : E | 0 ≤ ⟪e, x⟫_ℝ} :=
    convexHull_min (fun x hx ↦ by
      rcases hx with rfl | ⟨y, _, rfl⟩
      · exact hp₁
      · exact (Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2).ge)
      ((convex_Ici 0).linear_preimage (innerₛₗ ℝ e))
  have hC₂_sub : C₂ ⊆ {x : E | ⟪e, x⟫_ℝ ≤ 0} :=
    convexHull_min (fun x hx ↦ by
      rcases hx with rfl | ⟨y, _, rfl⟩
      · exact hp₂
      · exact (Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2).le)
      ((convex_Iic 0).linear_preimage (innerₛₗ ℝ e))
  have hinter_sub : C₁ ∩ C₂ ⊆ ((ℝ ∙ e)ᗮ : Set E) := fun x ⟨hx₁, hx₂⟩ ↦
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (le_antisymm (hC₂_sub hx₂) (hC₁_sub hx₁))
  have htop : (ℝ ∙ e)ᗮ ≠ ⊤ := fun h ↦ by
    have h1 : ⟪e, e⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (h ▸ trivial)
    rw [real_inner_self_eq_norm_sq, he] at h1; norm_num at h1
  have hinter_null : volume (C₁ ∩ C₂) = 0 :=
    measure_mono_null hinter_sub (Measure.addHaar_submodule volume _ htop)
  have hunion : volume (C₁ ∪ C₂) = volume C₁ + volume C₂ := by
    have h := measure_union_add_inter (μ := volume) C₁ (hC₂_cpt.isClosed.measurableSet)
    rw [hinter_null, add_zero] at h
    exact h
  have hunion_real : volume.real (C₁ ∪ C₂) = volume.real C₁ + volume.real C₂ := by
    rw [measureReal_def, hunion, ENNReal.toReal_add hC₁_cpt.measure_lt_top.ne
      hC₂_cpt.measure_lt_top.ne, ← measureReal_def, ← measureReal_def]
  rw [hdec, hunion_real,
    volumeReal_cone_orthogonal he p₁ hB_ne hB_conv hB_cpt,
    volumeReal_cone_orthogonal he p₂ hB_ne hB_conv hB_cpt,
    abs_of_nonneg hp₁, abs_of_nonpos hp₂]
  ring

/-- **Symmetric bipyramid volume formula**. -/
theorem volumeReal_symmBipyramid_orthogonal [Nontrivial E] {e : E} (he : ‖e‖ = 1)
    {B : Set (ℝ ∙ e)ᗮ} (hB_ne : B.Nonempty) (hB_conv : Convex ℝ B) (hB_cpt : IsCompact B)
    {y₀ : (ℝ ∙ e)ᗮ} (hy₀ : y₀ ∈ B) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (convexHull ℝ
        ({(y₀ : E) + (r / 2) • e, (y₀ : E) - (r / 2) • e} ∪ Subtype.val '' B)) =
      (Module.finrank ℝ E : ℝ)⁻¹ * r * volume.real B := by
  let p₁ : E := (y₀ : E) + (r / 2) • e
  let p₂ : E := (y₀ : E) - (r / 2) • e
  have hp₁ : ⟪e, p₁⟫_ℝ = r / 2 := by
    rw [inner_add_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp y₀.2, zero_add,
      real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  have hp₂ : ⟪e, p₂⟫_ℝ = -(r / 2) := by
    rw [inner_sub_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp y₀.2, zero_sub,
      real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  have hmeet : (segment ℝ p₁ p₂ ∩ (Subtype.val '' B)).Nonempty :=
    ⟨(y₀ : E), ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
      by dsimp [p₁, p₂]; module⟩, y₀, hy₀, rfl⟩
  rw [volumeReal_bipyramid_orthogonal he hB_ne hB_conv hB_cpt
    (by rw [hp₁]; positivity) (by rw [hp₂]; linarith) hmeet, hp₁, hp₂]
  ring_nf

end ConeAndBipyramid

/-! ### 3. Zhang's inequality (1991) and planar two-chord determinant bound -/

section ZhangInequality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For any `a, b ∈ K` with `u = a - b ≠ 0`, the symmetric bipyramid over
`PaperLib.Convex.hyperplaneProj u K` with apices `orthComplProj u a ± (‖u‖ / 2) • (‖u‖⁻¹ • u)`
is contained in `Set.steinerSymmetral u K`. -/
theorem zhang_bipyramid_subset_steinerSymmetral {K : Set E} (hK_cpt : IsCompact K)
    (hK_conv : Convex ℝ K) {a b : E} (ha : a ∈ K) (hb : b ∈ K) (hab : a - b ≠ 0) :
    let u := a - b
    let e := ‖u‖⁻¹ • u
    let y₀ : E := EuclideanGeometry.orthComplProj u a
    convexHull ℝ
        ({y₀ + (‖u‖ / 2) • e, y₀ - (‖u‖ / 2) • e} ∪ PaperLib.Convex.hyperplaneProj u K) ⊆
      Set.steinerSymmetral u K := by
  intro u e y₀
  refine convexHull_min ?_ (Set.convex_steinerSymmetral u hK_cpt hK_conv)
  have he_norm : ‖e‖ = 1 := norm_smul_inv_norm hab
  have hy₀_b : EuclideanGeometry.orthComplProj u b = y₀ := by
    rw [show y₀ = EuclideanGeometry.orthComplProj u a from rfl, ← sub_eq_zero, ← map_sub,
      show b - a = -u from by simp [u], map_neg, EuclideanGeometry.orthComplProj_self, neg_zero]
  have hproj_e : EuclideanGeometry.orthComplProj u = EuclideanGeometry.orthComplProj e :=
    (EuclideanGeometry.orthComplProj_smul_left (inv_ne_zero (norm_ne_zero_iff.mpr hab)) u).symm
  have ha_dec : a = y₀ + ⟪e, a⟫_ℝ • e := by
    have h1 := EuclideanGeometry.inner_smul_add_orthComplProj_of_norm_eq_one he_norm a
    rw [← hproj_e] at h1; simpa [y₀, add_comm] using h1.symm
  have hb_dec : b = y₀ + ⟪e, b⟫_ℝ • e := by
    have h1 := EuclideanGeometry.inner_smul_add_orthComplProj_of_norm_eq_one he_norm b
    rw [← hproj_e, hy₀_b] at h1; simpa [add_comm] using h1.symm
  have hab_inner : ⟪e, a⟫_ℝ - ⟪e, b⟫_ℝ = ‖u‖ := by
    rw [← inner_sub_right, show a - b = u from rfl, show e = ‖u‖⁻¹ • u from rfl,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.mpr hab]
  have hrefl_y₀ : EuclideanGeometry.orthReflection u y₀ = y₀ :=
    EuclideanGeometry.orthReflection_eq_self_of_inner_eq_zero
      (EuclideanGeometry.inner_orthComplProj_right u a)
  have hrefl_e : EuclideanGeometry.orthReflection u e = -e := by
    rw [show e = ‖u‖⁻¹ • u from rfl, map_smul, EuclideanGeometry.orthReflection_self, smul_neg]
  intro x hx
  rcases hx with (hx_pair | hx_proj)
  · rcases hx_pair with rfl | rfl
    · rw [Set.mem_steinerSymmetral_iff_midpoint hab hK_cpt hK_conv]
      refine ⟨a, ha, b, hb, hy₀_b.symm, ?_⟩
      have hmid : (1 / 2 : ℝ) • (a + EuclideanGeometry.orthReflection u b) =
          y₀ + (‖u‖ / 2) • e := by
        calc (1 / 2 : ℝ) • (a + EuclideanGeometry.orthReflection u b)
            = (1 / 2 : ℝ) • ((y₀ + ⟪e, a⟫_ℝ • e) +
                EuclideanGeometry.orthReflection u (y₀ + ⟪e, b⟫_ℝ • e)) := by
              conv_lhs => rw [ha_dec, hb_dec]
          _ = (1 / 2 : ℝ) • ((y₀ + ⟪e, a⟫_ℝ • e) + (y₀ - ⟪e, b⟫_ℝ • e)) := by
              rw [map_add, hrefl_y₀, map_smul, hrefl_e, smul_neg]; module
          _ = y₀ + ((⟪e, a⟫_ℝ - ⟪e, b⟫_ℝ) / 2) • e := by module
          _ = y₀ + (‖u‖ / 2) • e := by rw [hab_inner]
      exact hmid.symm
    · rw [Set.mem_steinerSymmetral_iff_midpoint hab hK_cpt hK_conv]
      refine ⟨b, hb, a, ha, hy₀_b, ?_⟩
      have hmid : (1 / 2 : ℝ) • (b + EuclideanGeometry.orthReflection u a) =
          y₀ - (‖u‖ / 2) • e := by
        calc (1 / 2 : ℝ) • (b + EuclideanGeometry.orthReflection u a)
            = (1 / 2 : ℝ) • ((y₀ + ⟪e, b⟫_ℝ • e) +
                EuclideanGeometry.orthReflection u (y₀ + ⟪e, a⟫_ℝ • e)) := by
              conv_lhs => rw [hb_dec, ha_dec]
          _ = (1 / 2 : ℝ) • ((y₀ + ⟪e, b⟫_ℝ • e) + (y₀ - ⟪e, a⟫_ℝ • e)) := by
              rw [map_add, hrefl_y₀, map_smul, hrefl_e, smul_neg]; module
          _ = y₀ - ((⟪e, a⟫_ℝ - ⟪e, b⟫_ℝ) / 2) • e := by module
          _ = y₀ - (‖u‖ / 2) • e := by rw [hab_inner]
      exact hmid.symm
  · rw [PaperLib.Convex.mem_hyperplaneProj_iff] at hx_proj
    obtain ⟨z, hz, rfl⟩ := hx_proj
    rw [Set.mem_steinerSymmetral_iff_midpoint hab hK_cpt hK_conv]
    refine ⟨z, hz, z, hz, rfl, ?_⟩
    rw [← EuclideanGeometry.orthComplProj_def, EuclideanGeometry.orthComplProj_apply,
      EuclideanGeometry.orthReflection_apply]
    have hsmul : (1 / 2 : ℝ) • (z + (z - (2 * ⟪u, z⟫_ℝ / ‖u‖ ^ 2) • u)) =
        z - ((1 / 2 : ℝ) * (2 * ⟪u, z⟫_ℝ / ‖u‖ ^ 2)) • u := by module
    rw [hsmul]; congr 2; ring

/-- **Zhang's inequality (1991)** (chord-difference form). -/
theorem zhang_inequality_sub [Nontrivial E] {K : Set E} (hK_conv : Convex ℝ K)
    (hK_cpt : IsCompact K) {a b : E} (ha : a ∈ K) (hb : b ∈ K) :
    (Module.finrank ℝ E : ℝ)⁻¹ * ‖a - b‖ * volume.real (orthShadow (a - b) K) ≤
      volume.real K := by
  by_cases hab : a - b = 0
  · simp [hab, measureReal_nonneg]
  · let u := a - b
    let e := ‖u‖⁻¹ • u
    have he : ‖e‖ = 1 := norm_smul_inv_norm hab
    have hspan : (ℝ ∙ u) = (ℝ ∙ e) :=
      (Submodule.span_singleton_smul_eq
        (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hab))) u).symm
    have horth : (ℝ ∙ u)ᗮ = (ℝ ∙ e)ᗮ := congrArg (fun M : Submodule ℝ E ↦ Mᗮ) hspan
    let iso : (ℝ ∙ u)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ e)ᗮ := LinearIsometryEquiv.ofEq _ _ horth
    let B : Set (ℝ ∙ e)ᗮ := iso '' orthShadow u K
    have hB_ne : B.Nonempty := (orthShadow_nonempty u ⟨a, ha⟩).image iso
    have hB_conv : Convex ℝ B :=
      (convex_orthShadow u hK_conv).linear_image iso.toLinearEquiv.toLinearMap
    have hB_cpt : IsCompact B := (isCompact_orthShadow u hK_cpt).image iso.continuous
    have himgB : Subtype.val '' B = PaperLib.Convex.hyperplaneProj u K := by
      rw [← image_coe_orthShadow u K]
      ext x
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, by simp [iso]⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨iso y, ⟨y, hy, rfl⟩, by simp [iso]⟩
    have hvolB : volume.real B = volume.real (orthShadow u K) := by
      rw [measureReal_def, measureReal_def, show B = iso '' orthShadow u K from rfl,
        volume_image_linearIsometryEquiv]
    let y₀ : (ℝ ∙ e)ᗮ := ⟨EuclideanGeometry.orthComplProj u a,
      horth ▸ EuclideanGeometry.orthComplProj_mem_orthogonal u a⟩
    have hy₀ : y₀ ∈ B := by
      refine ⟨⟨EuclideanGeometry.orthComplProj u a,
        EuclideanGeometry.orthComplProj_mem_orthogonal u a⟩, ?_, Subtype.ext rfl⟩
      rw [mem_orthShadow_iff, ← EuclideanGeometry.orthComplProj_def]; exact ⟨a, ha, rfl⟩
    let C := convexHull ℝ
      ({(y₀ : E) + (‖u‖ / 2) • e, (y₀ : E) - (‖u‖ / 2) • e} ∪ Subtype.val '' B)
    have hC_sub : C ⊆ Set.steinerSymmetral u K := by
      dsimp [C]; rw [himgB]
      exact zhang_bipyramid_subset_steinerSymmetral hK_cpt hK_conv ha hb hab
    let K_body : ConvexBody E := ⟨K, hK_conv, hK_cpt, ⟨a, ha⟩⟩
    have hvol_S : volume.real (Set.steinerSymmetral u K) = volume.real K :=
      K_body.volume_steinerSymmetral u
    have hvol_C : volume.real C =
        (Module.finrank ℝ E : ℝ)⁻¹ * ‖u‖ * volume.real (orthShadow u K) := by
      rw [← hvolB]
      exact volumeReal_symmBipyramid_orthogonal he hB_ne hB_conv hB_cpt hy₀ (norm_nonneg u)
    rw [← hvol_C, ← hvol_S]
    exact measureReal_mono hC_sub (K_body.steinerSymmetral u).isCompact.measure_lt_top.ne

/-- **Zhang's inequality (1991)**: for every nonempty compact convex set `K ⊆ E` in a nontrivial
finite-dimensional real inner product space and every `u ∈ K - K`,
`(Module.finrank ℝ E)⁻¹ * ‖u‖ * volume.real (orthShadow u K) ≤ volume.real K`. -/
theorem zhang_inequality [Nontrivial E] {K : Set E} (hK_conv : Convex ℝ K)
    (hK_cpt : IsCompact K) {u : E} (hu : u ∈ K - K) :
    (Module.finrank ℝ E : ℝ)⁻¹ * ‖u‖ * volume.real (orthShadow u K) ≤ volume.real K := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_sub.mp hu
  exact zhang_inequality_sub hK_conv hK_cpt ha hb

/-- **Zhang's inequality in Euclidean Hausdorff-measure form**. -/
theorem zhang_inequality_hausdorff [Nontrivial E] {K : Set E} (hK_conv : Convex ℝ K)
    (hK_cpt : IsCompact K) {u : E} (hu : u ∈ K - K) :
    (Module.finrank ℝ E : ℝ)⁻¹ * ‖u‖ *
        μHE[finrank ℝ E - 1].real (PaperLib.Convex.hyperplaneProj u K) ≤
      volume.real K := by
  by_cases hu0 : u = 0
  · simp [hu0, measureReal_nonneg]
  · rw [← volumeReal_orthShadow_eq_euclideanHausdorffMeasure_real hu0 hK_cpt]
    exact zhang_inequality hK_conv hK_cpt hu

/-- In any one-dimensional real inner product space `H`, the Lebesgue measure of `segment ℝ x y`
equals `‖x - y‖`. -/
theorem volumeReal_segment_oneDim {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    (hdim : Module.finrank ℝ H = 1) (x y : H) :
    volume.real (segment ℝ x y) = ‖x - y‖ := by
  have : Nontrivial H := Module.nontrivial_of_finrank_eq_succ hdim
  by_cases hxy : x = y
  · subst hxy; simp [segment_same, Measure.real]
  · let e : H := ‖x - y‖⁻¹ • (x - y)
    have he : ‖e‖ = 1 := norm_smul_inv_norm (sub_ne_zero.mpr hxy)
    have htop : ℝ ∙ e = ⊤ := Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_singleton (norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero)), hdim])
    let e_sub : (ℝ ∙ e) ≃ₗᵢ[ℝ] H :=
      { toFun := Subtype.val
        invFun := fun z ↦ ⟨z, htop ▸ trivial⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        norm_map' := fun _ ↦ rfl }
    let iso : ℝ ≃ₗᵢ[ℝ] H :=
      (LinearIsometryEquiv.toSpanUnitSingleton e he : ℝ ≃ₗᵢ[ℝ] (ℝ ∙ e)).trans e_sub
    have hiso_apply (t : ℝ) : iso t = t • e := by
      change ((LinearIsometryEquiv.toSpanUnitSingleton e he t : (ℝ ∙ e)) : H) = t • e
      rw [LinearIsometryEquiv.toSpanUnitSingleton_apply]
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have himg : y +ᵥ (iso '' Icc (0 : ℝ) ‖x - y‖) = segment ℝ y x := by
      ext z; simp only [mem_vadd_set, mem_image, segment_eq_image, vadd_eq_add]
      constructor
      · rintro ⟨_, ⟨t, ⟨ht0, ht1⟩, rfl⟩, rfl⟩
        refine ⟨t / ‖x - y‖, ⟨div_nonneg ht0 hpos.le, (div_le_one hpos).mpr ht1⟩, ?_⟩
        rw [hiso_apply, show e = ‖x - y‖⁻¹ • (x - y) from rfl, smul_smul, div_eq_mul_inv]; module
      · rintro ⟨s, ⟨hs0, hs1⟩, hsz⟩
        refine ⟨iso (s * ‖x - y‖), ⟨s * ‖x - y‖,
          ⟨mul_nonneg hs0 hpos.le, mul_le_of_le_one_left hpos.le hs1⟩, rfl⟩, ?_⟩
        rw [hiso_apply, show e = ‖x - y‖⁻¹ • (x - y) from rfl, smul_smul, mul_assoc,
          mul_inv_cancel₀ hpos.ne', mul_one, ← hsz]; module
    rw [segment_symm, ← himg, measureReal_def, measure_vadd,
      volume_image_linearIsometryEquiv iso, ← measureReal_def, Real.volume_real_Icc,
      sub_zero, max_eq_left hpos.le, norm_sub_rev]

/-- **Planar two-chord determinant bound**. -/
theorem two_inv_mul_abs_areaForm_le_volumeReal [Fact (Module.finrank ℝ E = 2)]
    (o : Orientation ℝ E (Fin 2)) {K : Set E} (hK_conv : Convex ℝ K) (hK_cpt : IsCompact K)
    {p₁ p₂ p₃ p₄ : E} (hp₁ : p₁ ∈ K) (hp₂ : p₂ ∈ K) (hp₃ : p₃ ∈ K) (hp₄ : p₄ ∈ K) :
    2⁻¹ * |o.areaForm (p₃ - p₁) (p₄ - p₂)| ≤ volume.real K := by
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ (Fact.out : Module.finrank ℝ E = 2)
  let u := p₃ - p₁
  let v := p₄ - p₂
  by_cases hu0 : u = 0
  · simp [u, hu0, measureReal_nonneg]
  · have hzhang := zhang_inequality_sub hK_conv hK_cpt hp₃ hp₁
    rw [show Module.finrank ℝ E = 2 from Fact.out, Nat.cast_two] at hzhang
    let y₂ : (ℝ ∙ u)ᗮ := ⟨(ℝ ∙ u)ᗮ.starProjection p₂, Submodule.starProjection_apply_mem _ p₂⟩
    let y₄ : (ℝ ∙ u)ᗮ := ⟨(ℝ ∙ u)ᗮ.starProjection p₄, Submodule.starProjection_apply_mem _ p₄⟩
    have hy₂ : y₂ ∈ orthShadow u K := by rw [mem_orthShadow_iff]; exact ⟨p₂, hp₂, rfl⟩
    have hy₄ : y₄ ∈ orthShadow u K := by rw [mem_orthShadow_iff]; exact ⟨p₄, hp₄, rfl⟩
    have hdim_orth : Module.finrank ℝ (ℝ ∙ u)ᗮ = 1 := by
      have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
      rw [finrank_span_singleton hu0, (Fact.out : Module.finrank ℝ E = 2)] at h1; omega
    have hle_shadow : ‖y₄ - y₂‖ ≤ volume.real (orthShadow u K) := by
      rw [← norm_sub_rev y₂ y₄, ← volumeReal_segment_oneDim hdim_orth y₂ y₄]
      exact measureReal_mono ((convex_orthShadow u hK_conv).segment_subset hy₂ hy₄)
        (isCompact_orthShadow u hK_cpt).measure_lt_top.ne
    have hpyth_proj : ‖u‖ ^ 2 * ‖v‖ ^ 2 = ⟪u, v⟫_ℝ ^ 2 + ‖u‖ ^ 2 * ‖y₄ - y₂‖ ^ 2 := by
      have hy_diff : ((y₄ - y₂ : (ℝ ∙ u)ᗮ) : E) = EuclideanGeometry.orthComplProj u v := by
        rw [Submodule.coe_sub, EuclideanGeometry.orthComplProj_def, ← map_sub]
      rw [show ‖y₄ - y₂‖ = ‖((y₄ - y₂ : (ℝ ∙ u)ᗮ) : E)‖ from rfl, hy_diff]
      exact EuclideanGeometry.norm_sq_mul_norm_sq_eq_inner_sq_add_norm_orthComplProj_sq u v
    have hpyth_area : ‖u‖ ^ 2 * ‖v‖ ^ 2 = ⟪u, v⟫_ℝ ^ 2 + o.areaForm u v ^ 2 :=
      (o.inner_sq_add_areaForm_sq u v).symm
    have hsq_eq : (‖u‖ * ‖y₄ - y₂‖) ^ 2 = (o.areaForm u v) ^ 2 := by nlinarith
    have hprod_eq : ‖u‖ * ‖y₄ - y₂‖ = |o.areaForm u v| := by
      rw [← abs_of_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg (y₄ - y₂))),
        ← sq_eq_sq_iff_abs_eq_abs]
      exact hsq_eq
    calc 2⁻¹ * |o.areaForm u v|
        = 2⁻¹ * ‖u‖ * ‖y₄ - y₂‖ := by rw [← hprod_eq]; ring
      _ ≤ 2⁻¹ * ‖u‖ * volume.real (orthShadow u K) :=
          mul_le_mul_of_nonneg_left hle_shadow (by positivity)
      _ ≤ volume.real K := hzhang

/-- **Planar difference-chord determinant bound**. -/
theorem two_inv_mul_abs_areaForm_le_volumeReal_sub [Fact (Module.finrank ℝ E = 2)]
    (o : Orientation ℝ E (Fin 2)) {K : Set E} (hK_conv : Convex ℝ K) (hK_cpt : IsCompact K)
    {u v : E} (hu : u ∈ K - K) (hv : v ∈ K - K) :
    2⁻¹ * |o.areaForm u v| ≤ volume.real K := by
  obtain ⟨p₃, hp₃, p₁, hp₁, rfl⟩ := Set.mem_sub.mp hu
  obtain ⟨p₄, hp₄, p₂, hp₂, rfl⟩ := Set.mem_sub.mp hv
  exact two_inv_mul_abs_areaForm_le_volumeReal o hK_conv hK_cpt hp₁ hp₂ hp₃ hp₄

end ZhangInequality

end Convex

namespace ConvexBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Bridge to `ConvexBody.projArea`: `K.projArea u = ‖u‖ * volume.real (orthShadow u K)`. -/
theorem projArea_eq_norm_mul_volumeReal_orthShadow (K : ConvexBody E) (u : E) :
    K.projArea u = ‖u‖ * volume.real (Convex.orthShadow u (K : Set E)) := by
  rw [K.projArea_def u, Convex.orthShadow_def, PaperLib.Convex.hyperplaneProj_def]

/-- **Zhang's inequality for `ConvexBody E` via `ConvexBody.projArea`**. -/
theorem zhang_inequality [Nontrivial E] (K : ConvexBody E) {u : E}
    (hu : u ∈ (K : Set E) - (K : Set E)) :
    (Module.finrank ℝ E : ℝ)⁻¹ * K.projArea u ≤ volume.real (K : Set E) := by
  rw [K.projArea_eq_norm_mul_volumeReal_orthShadow, ← mul_assoc]
  exact Convex.zhang_inequality K.convex K.isCompact hu

end ConvexBody
