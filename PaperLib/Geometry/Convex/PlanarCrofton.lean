module

public import PaperLib.Geometry.Convex.ProjectionBody
public import PaperLib.Geometry.Integral.HadwigerValuation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.BoundedVariation.Perimeter

import PaperLib.Geometry.Convex.Tomography.CauchySurfaceArea
import PaperLib.Geometry.Integral.BuffonNeedle
import PaperLib.Geometry.MeasureTheory.IsoperimetricStability.QuantitativeIsoperimetric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Planar Crofton Perimeter and Isoperimetric Equality Rigidity

This module establishes the equivalence between distributional perimeter and planar Crofton
perimeter for two-dimensional convex bodies with nonempty interior, inclusion monotonicity of
planar Crofton perimeter, the unconditional planar Crofton isoperimetric inequality, and closed-disk
equality rigidity, together with concrete positive, strict, and boundary-sharpness witnesses.

## Main declarations

- `ConvexBody.projArea_polarOrthVec_eq_volume_lineProjCoord`: identification of 1D projection
  length `K.projArea (polarOrthVec θ)` with Lebesgue measure of the ray projection at angle `θ`.
- `ConvexBody.perimeter_toReal_eq_croftonPerimeter`: equality between distributional perimeter
  `(TauCeti.perimeter volume ⊤ K).toReal` and `croftonPerimeter K` for planar convex bodies with
  nonempty interior.
- `ConvexBody.croftonPerimeter_mono_of_convexBody`: monotonicity of `croftonPerimeter` under
  inclusion of planar convex bodies.
- `ConvexBody.four_pi_mul_volume_real_le_croftonPerimeter_sq`: planar Crofton isoperimetric
  inequality `4 * π * volume.real K ≤ croftonPerimeter K ^ 2`.
- `ConvexBody.croftonPerimeter_sq_eq_four_pi_mul_volume_real_iff`: disk equality characterization
  for planar convex bodies with nonempty interior.
- `ConvexBody.unitSquareBody`, `ConvexBody.coe_unitSquareBody`,
  `ConvexBody.planar_isoperimetric_unitBall_witness`,
  `ConvexBody.planar_isoperimetric_unitSquare_strict_witness`,
  `ConvexBody.not_perimeter_eq_croftonPerimeter_unitSegment`: concrete positive, strict, and
  empty-interior sharpness witnesses.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set
open scoped ENNReal RealInnerProductSpace

namespace ConvexBody

local notation "E2" => EuclideanSpace ℝ (Fin 2)

section PlanarCroftonIsoperimetric

open PaperLib.Geometry.MeasureTheory

private lemma volume_real_unitBall_fin_one :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) = 2 := by
  rw [TauCeti.volume_real_unitBall, finrank_euclideanSpace_fin,
    show ((1 : ℕ) : ℝ) / 2 = 1 / 2 by norm_num,
    Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0), Real.Gamma_one_half_eq,
    show Real.pi ^ ((1 : ℝ) / 2) = √Real.pi from (Real.sqrt_eq_rpow Real.pi).symm]
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

private lemma volume_real_unitBall_fin_two :
    volume.real (Metric.ball (0 : E2) 1) = Real.pi := by
  rw [TauCeti.volume_real_unitBall, finrank_euclideanSpace_fin,
    show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
  simp

private lemma planar_isoperimetric_coeff (K : ConvexBody E2) :
    (((2 : ℕ) : ℝ) * volume.real (Metric.ball (0 : E2) 1) ^ (((2 : ℕ) : ℝ)⁻¹) *
        (volume.real (K : Set E2)) ^ ((((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ))) ^ 2 =
      4 * Real.pi * volume.real (K : Set E2) := by
  rw [volume_real_unitBall_fin_two]
  simp only [Nat.cast_ofNat]
  have hpi2 : (Real.pi ^ ((2 : ℝ)⁻¹)) ^ 2 = Real.pi := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]; norm_num
  have hvol2 : ((volume.real (K : Set E2)) ^ (((2 : ℝ) - 1) / (2 : ℝ))) ^ 2 =
      volume.real (K : Set E2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul measureReal_nonneg]; norm_num
  rw [mul_pow, mul_pow, hpi2, hvol2]; ring

/-- For any planar convex body `K : ConvexBody E2` and angle `θ : ℝ`, the 1D projection length
`K.projArea (polarOrthVec θ)` equals the Lebesgue measure of the orthogonal projection of
`K` onto the ray at angle `θ`. -/
theorem projArea_polarOrthVec_eq_volume_lineProjCoord (K : ConvexBody E2) (θ : ℝ) :
    K.projArea (polarOrthVec θ) =
      volume.real (lineProjCoord θ '' (complexEuclideanEquiv.symm '' (K : Set E2))) := by
  let W : Submodule ℝ E2 := (ℝ ∙ polarOrthVec θ)ᗮ
  have hu_mem : polarUnitVec θ ∈ W :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (inner_polarOrthVec_polarUnitVec θ)
  have horth_zero : W.starProjection (polarOrthVec θ) = 0 :=
    Submodule.starProjection_orthogonalComplement_singleton_eq_zero (polarOrthVec θ)
  have hproj_eq : ∀ x : E2, W.starProjection x = polarCoordProjUnit θ x • polarUnitVec θ := by
    intro x
    conv_lhs => rw [← polarCoordProjUnit_smul_add_polarCoordProjOrth_smul θ x]
    rw [map_add, map_smul, map_smul, Submodule.starProjection_eq_self_iff.mpr hu_mem,
      horth_zero, smul_zero, add_zero]
  let e : ℝ ≃ₗᵢ[ℝ] W :=
    { toFun := fun t ↦ ⟨t • polarUnitVec θ, W.smul_mem t hu_mem⟩
      invFun := fun y ↦ polarCoordProjUnit θ (y : E2)
      left_inv := fun t ↦ by
        simp [polarCoordProjUnit_def, inner_smul_right, norm_polarUnitVec]
      right_inv := fun y ↦ Subtype.ext <| by
        have horth : polarCoordProjOrth θ (y : E2) = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2
        have hdecomp := polarCoordProjUnit_smul_add_polarCoordProjOrth_smul θ (y : E2)
        rwa [horth, zero_smul, add_zero] at hdecomp
      map_add' := fun s t ↦ Subtype.ext (add_smul s t (polarUnitVec θ))
      map_smul' := fun c t ↦ Subtype.ext (mul_smul c t (polarUnitVec θ))
      norm_map' := fun t ↦ by
        change ‖t • polarUnitVec θ‖ = ‖t‖
        rw [norm_smul, norm_polarUnitVec, mul_one] }
  have hpre :
      e.toMeasurableEquiv ⁻¹' (Subtype.val ⁻¹' (W.starProjection '' (K : Set E2))) =
        lineProjCoord θ '' (complexEuclideanEquiv.symm '' (K : Set E2)) := by
    ext t
    simp only [Set.mem_preimage, LinearIsometryEquiv.coe_toMeasurableEquiv, Set.mem_image]
    constructor
    · rintro ⟨x, hx, hxt⟩
      refine ⟨complexEuclideanEquiv.symm x, ⟨x, hx, rfl⟩, ?_⟩
      rw [lineProjCoord_eq_inner_polarUnitVec, complexEuclideanEquiv.apply_symm_apply]
      have hline : polarCoordProjUnit θ x • polarUnitVec θ = t • polarUnitVec θ :=
        (hproj_eq x).symm.trans hxt
      have hinner := congrArg (inner ℝ (polarUnitVec θ)) hline
      simpa [inner_smul_right, norm_polarUnitVec, polarCoordProjUnit_def] using hinner
    · rintro ⟨_, ⟨x, hx, rfl⟩, htx⟩
      refine ⟨x, hx, ?_⟩
      have hcoord : polarCoordProjUnit θ x = t := by
        rw [polarCoordProjUnit_def, ← complexEuclideanEquiv.apply_symm_apply x,
          ← lineProjCoord_eq_inner_polarUnitVec, htx]
      change W.starProjection x = t • polarUnitVec θ
      rw [hproj_eq x, hcoord]
  rw [K.projArea_def, norm_polarOrthVec, one_mul]
  change volume.real (Subtype.val ⁻¹' (W.starProjection '' (K : Set E2))) = _
  rw [← hpre, measureReal_def, measureReal_def,
    e.measurePreserving.measure_preimage_equiv (f := e.toMeasurableEquiv)]

/-- For every planar convex body `K : ConvexBody E2` with nonempty interior, the distributional
perimeter `(TauCeti.perimeter volume ⊤ K).toReal` equals `croftonPerimeter K`. -/
theorem perimeter_toReal_eq_croftonPerimeter (K : ConvexBody E2)
    (hK : (interior (K : Set E2)).Nonempty) :
    (TauCeti.perimeter volume ⊤ (K : Set E2)).toReal = croftonPerimeter (K : Set E2) := by
  rw [cauchySurfaceAreaFormula K hK, finrank_euclideanSpace_fin,
    show (2 - 1 : ℕ) = 1 by rfl, volume_real_unitBall_fin_one,
    ← map_polarUnitVec_restrict_Ioc_eq_toSphere]
  have hmeas_sphere :
      Measurable (fun θ : ℝ ↦
        (⟨polarUnitVec θ, polarUnitVec_mem_sphere θ⟩ : Metric.sphere (0 : E2) 1)) :=
    (continuous_polarUnitVec.subtype_mk polarUnitVec_mem_sphere).measurable
  have hcont_proj : Continuous (fun u : Metric.sphere (0 : E2) 1 ↦ K.projArea (u : E2)) :=
    (K.continuous_projArea hK).comp continuous_subtype_val
  rw [integral_map hmeas_sphere.aemeasurable hcont_proj.aestronglyMeasurable]
  dsimp only
  have hper : Function.Periodic (fun θ : ℝ ↦ K.projArea (polarUnitVec θ)) Real.pi := fun θ ↦ by
    have hvec : polarUnitVec (θ + Real.pi) = -polarUnitVec θ := by
      ext i; fin_cases i <;> simp [polarUnitVec_def, Real.cos_add_pi, Real.sin_add_pi]
    change K.projArea (polarUnitVec (θ + Real.pi)) = K.projArea (polarUnitVec θ)
    rw [hvec, K.projArea_neg]
  have hint_split :
      ∫ θ in Set.Ioc 0 (2 * Real.pi), K.projArea (polarUnitVec θ) =
        2 * ∫ θ in Set.Ioc 0 Real.pi, K.projArea (polarUnitVec θ) := by
    have hunion : Set.Ioc 0 (2 * Real.pi) = Set.Ioc 0 Real.pi ∪ Set.Ioc Real.pi (2 * Real.pi) :=
      (Set.Ioc_union_Ioc_eq_Ioc Real.pi_pos.le (by linarith [Real.pi_pos])).symm
    have hdisj : Disjoint (Set.Ioc 0 Real.pi) (Set.Ioc Real.pi (2 * Real.pi)) :=
      Set.Ioc_disjoint_Ioc_of_le le_rfl
    have hint_all : IntegrableOn (fun θ : ℝ ↦ K.projArea (polarUnitVec θ))
        (Set.Ioc 0 (2 * Real.pi)) :=
      (hcont_proj.comp
        (continuous_polarUnitVec.subtype_mk polarUnitVec_mem_sphere)).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have hshift :
        ∫ θ in Set.Ioc Real.pi (2 * Real.pi), K.projArea (polarUnitVec θ) =
          ∫ θ in Set.Ioc 0 Real.pi, K.projArea (polarUnitVec θ) := by
      have hIoc : Set.Ioc Real.pi (2 * Real.pi) = (· + Real.pi) '' Set.Ioc 0 Real.pi := by
        rw [Set.image_add_const_Ioc]; ring_nf
      rw [hIoc, (measurePreserving_add_right volume Real.pi).setIntegral_image_emb
        (measurableEmbedding_addRight Real.pi) _ _]
      exact setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ hper θ
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc
        (hint_all.mono_set (Set.Ioc_subset_Ioc_right (by linarith [Real.pi_pos])))
        (hint_all.mono_set (Set.Ioc_subset_Ioc_left Real.pi_pos.le)),
      hshift, two_mul]
  have hshift_half :
      ∫ θ in Set.Ioc 0 Real.pi, K.projArea (polarUnitVec θ) =
        ∫ θ in Set.Ioc 0 Real.pi, K.projArea (polarOrthVec θ) := by
    have heq : (fun θ : ℝ ↦ K.projArea (polarOrthVec θ)) =
        fun θ ↦ K.projArea (polarUnitVec (θ + Real.pi / 2)) :=
      funext fun θ ↦ by rw [polarOrthVec_eq_polarUnitVec]
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun θ : ℝ ↦ K.projArea (polarUnitVec θ)) (Real.pi / 2) (a := 0) (b := Real.pi)
    rw [heq, ← intervalIntegral.integral_of_le Real.pi_pos.le,
      ← intervalIntegral.integral_of_le Real.pi_pos.le, hcomp]
    simpa [zero_add, add_comm] using hper.intervalIntegral_add_eq 0 (Real.pi / 2)
  rw [hint_split, ← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul, hshift_half]
  simp_rw [projArea_polarOrthVec_eq_volume_lineProjCoord K]
  have hcp : IsCompact (complexEuclideanEquiv.symm '' (K : Set E2)) :=
    K.isCompact.image complexEuclideanEquiv.symm.continuous
  rw [setIntegral_congr_set Ioc_ae_eq_Icc,
    croftonPerimeter_of_isCompact_convex K.isCompact K.convex,
    favardLength_eq_integral_of_isCompact hcp,
    ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]

/-- `croftonPerimeter` is monotone with respect to convex-body inclusion in `ℝ²`. -/
theorem croftonPerimeter_mono_of_convexBody {K L : ConvexBody E2} (hKL : K ≤ L) :
    croftonPerimeter (K : Set E2) ≤ croftonPerimeter (L : Set E2) := by
  rw [croftonPerimeter_of_isCompact_convex K.isCompact K.convex,
    croftonPerimeter_of_isCompact_convex L.isCompact L.convex]
  refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
  exact favardLength_mono (Set.image_mono hKL)
    (favardLengthENNReal_ne_top_of_isCompact
      (L.isCompact.image complexEuclideanEquiv.symm.continuous))

/-- **Planar Crofton isoperimetric inequality**: every convex body `K : ConvexBody E2` satisfies
`4 * π * volume.real K ≤ croftonPerimeter K ^ 2`. -/
theorem four_pi_mul_volume_real_le_croftonPerimeter_sq (K : ConvexBody E2) :
    4 * Real.pi * volume.real (K : Set E2) ≤ croftonPerimeter (K : Set E2) ^ 2 := by
  by_cases hK : (interior (K : Set E2)).Nonempty
  · rw [← perimeter_toReal_eq_croftonPerimeter K hK]
    have hsq := quantitativeIsoperimetricFMP_sq_toReal (n := 2) le_rfl
      K.isClosed.measurableSet.nullMeasurableSet K.isCompact.measure_lt_top.ne
      (K.convex.perimeter_lt_top K.isBounded).ne
    rw [planar_isoperimetric_coeff K] at hsq
    have hα : 1 ≤ 1 + 2 * fraenkelAsymmetry volume (K : Set E2) ^ 2 /
        fmpIsoperimetricConst 2 := by
      have hpos : 0 < fmpIsoperimetricConst 2 := fmpIsoperimetricConst_pos le_rfl
      have hnn : 0 ≤ 2 * fraenkelAsymmetry volume (K : Set E2) ^ 2 /
          fmpIsoperimetricConst 2 := by positivity
      linarith
    have harea_nn : 0 ≤ 4 * Real.pi * volume.real (K : Set E2) := by positivity
    calc 4 * Real.pi * volume.real (K : Set E2)
        = (4 * Real.pi * volume.real (K : Set E2)) * 1 := (mul_one _).symm
      _ ≤ (4 * Real.pi * volume.real (K : Set E2)) *
            (1 + 2 * fraenkelAsymmetry volume (K : Set E2) ^ 2 /
              fmpIsoperimetricConst 2) := mul_le_mul_of_nonneg_left hα harea_nn
      _ ≤ (TauCeti.perimeter volume ⊤ (K : Set E2)).toReal ^ 2 := hsq
  · have hvol0 : volume (K : Set E2) = 0 :=
      K.convex.addHaar_eq_zero_iff_interior_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hK)
    rw [measureReal_def, hvol0, ENNReal.toReal_zero, mul_zero]
    exact sq_nonneg _

/-- **Planar Crofton isoperimetric equality rigidity**: a planar convex body `K : ConvexBody E2`
with nonempty interior achieves `croftonPerimeter K ^ 2 = 4 * π * volume.real K` if and only if
`K` is a closed disk `Metric.closedBall c r` of positive radius `r > 0`. -/
theorem croftonPerimeter_sq_eq_four_pi_mul_volume_real_iff (K : ConvexBody E2)
    (hK : (interior (K : Set E2)).Nonempty) :
    croftonPerimeter (K : Set E2) ^ 2 = 4 * Real.pi * volume.real (K : Set E2) ↔
      ∃ (c : E2) (r : ℝ), 0 < r ∧ (K : Set E2) = Metric.closedBall c r := by
  constructor
  · intro heq
    have hvol_pos : 0 < volume (K : Set E2) :=
      K.convex.addHaar_pos_iff_interior_nonempty.mpr hK
    have hvol_fin : volume (K : Set E2) ≠ ⊤ := K.isCompact.measure_lt_top.ne
    have hvol_real_pos : 0 < volume.real (K : Set E2) := ENNReal.toReal_pos hvol_pos.ne' hvol_fin
    have hsq := quantitativeIsoperimetricFMP_sq_toReal (n := 2) le_rfl
      K.isClosed.measurableSet.nullMeasurableSet hvol_fin
      (K.convex.perimeter_lt_top K.isBounded).ne
    rw [planar_isoperimetric_coeff K, perimeter_toReal_eq_croftonPerimeter K hK, heq] at hsq
    have harea_pos : 0 < 4 * Real.pi * volume.real (K : Set E2) := by positivity
    have hfmp_pos : 0 < fmpIsoperimetricConst 2 := fmpIsoperimetricConst_pos le_rfl
    have hα_sq_le : fraenkelAsymmetry volume (K : Set E2) ^ 2 ≤ 0 := by
      by_contra! hpos
      have hdiv_pos :
          0 < 2 * fraenkelAsymmetry volume (K : Set E2) ^ 2 /
            fmpIsoperimetricConst 2 := by positivity
      nlinarith
    have hα_eq : fraenkelAsymmetry volume (K : Set E2) = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hα_sq_le (sq_nonneg _))
    obtain ⟨c, hK_ae⟩ :=
      (fraenkelAsymmetry_eq_zero_iff volume
        K.isClosed.measurableSet.nullMeasurableSet hvol_pos hvol_fin).mp hα_eq
    set r : ℝ := TauCeti.symmetrizedRadius volume (K : Set E2)
    have hr_pos : 0 < r := TauCeti.symmetrizedRadius_pos volume hvol_pos hvol_fin
    refine ⟨c, r, hr_pos, Subset.antisymm ?_ ?_⟩
    · have hint_sub : interior (K : Set E2) ⊆ Metric.closedBall c r := fun x hx ↦ by
        by_contra hxB
        have hpos : 0 < volume (interior (K : Set E2) \ Metric.closedBall c r) :=
          (isOpen_interior.sdiff isClosed_closedBall).measure_pos volume ⟨x, hx, hxB⟩
        have hsub : interior (K : Set E2) \ Metric.closedBall c r ⊆
            (K : Set E2) \ Metric.ball c r :=
          fun y hy ↦ ⟨interior_subset hy.1, fun hyb ↦ hy.2 (Metric.ball_subset_closedBall hyb)⟩
        exact hpos.ne' (measure_mono_null hsub (ae_eq_set.mp hK_ae).1)
      have hcl : closure (interior (K : Set E2)) = (K : Set E2) := by
        rw [K.convex.closure_interior_eq_closure_of_nonempty_interior hK, K.isClosed.closure_eq]
      rw [← hcl]
      exact closure_minimal hint_sub isClosed_closedBall
    · have hball_sub : Metric.ball c r ⊆ (K : Set E2) := fun x hx ↦ by
        by_contra hxK
        have hpos : 0 < volume (Metric.ball c r \ (K : Set E2)) :=
          (Metric.isOpen_ball.sdiff K.isClosed).measure_pos volume ⟨x, hx, hxK⟩
        exact hpos.ne' (ae_eq_set.mp hK_ae).2
      rw [← closure_ball c hr_pos.ne']
      exact closure_minimal hball_sub K.isClosed
  · rintro ⟨c, r, hr_pos, hK_eq⟩
    rw [hK_eq, croftonPerimeter_closedBall c hr_pos.le,
      Measure.addHaar_real_closedBall volume c hr_pos.le, finrank_euclideanSpace_fin,
      volume_real_unitBall_fin_two]
    ring

end PlanarCroftonIsoperimetric

section Witnesses

/-- The closed unit square `[0, 1]^2` in `EuclideanSpace ℝ (Fin 2)` as a `ConvexBody E2`. -/
def unitSquareBody : ConvexBody E2 where
  carrier := closedRect 0 1 0 1
  convex' := convex_closedRect 0 1 0 1
  isCompact' := isCompact_closedRect 0 1 0 1
  nonempty' := ⟨planarPt 0 0, by simp [mem_closedRect, planarPt_def]⟩

/-- Underlying set of `ConvexBody.unitSquareBody`. -/
@[simp, grind =]
theorem coe_unitSquareBody : (unitSquareBody : Set E2) = closedRect 0 1 0 1 := (rfl)

private lemma ball_subset_unitSquareBody :
    Metric.ball (planarPt (1 / 2) (1 / 2)) (1 / 4) ⊆ (unitSquareBody : Set E2) := fun p hp ↦ by
  rw [Metric.mem_ball, dist_eq_norm] at hp
  have h0 : |p 0 - 1 / 2| < 1 / 4 := by
    have hle := PiLp.norm_apply_le (p - planarPt (1 / 2) (1 / 2)) 0
    change ‖p 0 - 1 / 2‖ ≤ ‖p - planarPt (1 / 2) (1 / 2)‖ at hle
    rw [Real.norm_eq_abs] at hle; linarith
  have h1 : |p 1 - 1 / 2| < 1 / 4 := by
    have hle := PiLp.norm_apply_le (p - planarPt (1 / 2) (1 / 2)) 1
    change ‖p 1 - 1 / 2‖ ≤ ‖p - planarPt (1 / 2) (1 / 2)‖ at hle
    rw [Real.norm_eq_abs] at hle; linarith
  rw [coe_unitSquareBody, mem_closedRect]
  obtain ⟨h0a, h0b⟩ := abs_lt.mp h0
  obtain ⟨h1a, h1b⟩ := abs_lt.mp h1
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Positive witness for planar Crofton isoperimetric equality: the closed unit disk in `ℝ²`
has `croftonPerimeter = 2 * π`, `volume.real = π`, and attains equality
`croftonPerimeter ^ 2 = 4 * π * volume.real`. -/
theorem planar_isoperimetric_unitBall_witness :
    let B : ConvexBody E2 := closedBall (0 : E2) 1 zero_le_one
    croftonPerimeter (B : Set E2) = 2 * Real.pi ∧
      volume.real (B : Set E2) = Real.pi ∧
      croftonPerimeter (B : Set E2) ^ 2 = 4 * Real.pi * volume.real (B : Set E2) := by
  intro B
  have hP : croftonPerimeter (B : Set E2) = 2 * Real.pi := by
    rw [coe_closedBall, croftonPerimeter_closedBall 0 zero_le_one, mul_one]
  have hV : volume.real (B : Set E2) = Real.pi := by
    rw [coe_closedBall, Measure.addHaar_real_closedBall volume 0 zero_le_one,
      finrank_euclideanSpace_fin, volume_real_unitBall_fin_two]
    ring
  exact ⟨hP, hV, by rw [hP, hV]; ring⟩

/-- Strict planar isoperimetric witness: the closed unit square `[0, 1]^2` has nonempty interior,
`croftonPerimeter = 4`, `volume.real = 1`, strictly satisfies `4 * π * 1 < 4 ^ 2`, and is not
a closed disk. -/
theorem planar_isoperimetric_unitSquare_strict_witness :
    (interior (unitSquareBody : Set E2)).Nonempty ∧
      croftonPerimeter (unitSquareBody : Set E2) = 4 ∧
      volume.real (unitSquareBody : Set E2) = 1 ∧
      4 * Real.pi * volume.real (unitSquareBody : Set E2) <
        croftonPerimeter (unitSquareBody : Set E2) ^ 2 ∧
      ¬ ∃ (c : E2) (r : ℝ), 0 < r ∧ (unitSquareBody : Set E2) = Metric.closedBall c r := by
  have hint : (interior (unitSquareBody : Set E2)).Nonempty :=
    ⟨planarPt (1 / 2) (1 / 2), mem_interior.mpr ⟨Metric.ball (planarPt (1 / 2) (1 / 2)) (1 / 4),
      ball_subset_unitSquareBody, Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
  have hP : croftonPerimeter (unitSquareBody : Set E2) = 4 := by
    rw [coe_unitSquareBody, croftonPerimeter_closedRect zero_le_one zero_le_one]; ring
  have hV : volume.real (unitSquareBody : Set E2) = 1 := by
    have heq : (unitSquareBody : Set E2) =
        WithLp.toLp 2 '' Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
      ext p
      simp only [coe_unitSquareBody, mem_closedRect, Set.mem_image, Set.mem_pi, Set.mem_univ,
        forall_true_left, Fin.forall_fin_two, Set.mem_Icc]
      refine ⟨fun ⟨h0a, h0b, h1a, h1b⟩ ↦ ⟨p.ofLp, ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩, rfl⟩, ?_⟩
      rintro ⟨x, hx, rfl⟩; exact ⟨hx.1.1, hx.1.2, hx.2.1, hx.2.2⟩
    have hpre : WithLp.toLp 2 ⁻¹' (unitSquareBody : Set E2) =
        Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
      rw [heq, Set.preimage_image_eq _ (WithLp.toLp_injective 2)]
    rw [measureReal_def, ← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
        (unitSquareBody.isClosed.measurableSet.nullMeasurableSet),
      hpre, volume_pi_pi, Fin.prod_univ_two, Real.volume_Icc]
    simp
  have hlt : 4 * Real.pi * volume.real (unitSquareBody : Set E2) <
      croftonPerimeter (unitSquareBody : Set E2) ^ 2 := by
    rw [hP, hV]; nlinarith [Real.pi_lt_four]
  have hnot_ball :
      ¬ ∃ (c : E2) (r : ℝ), 0 < r ∧ (unitSquareBody : Set E2) = Metric.closedBall c r := by
    intro hball
    linarith [(croftonPerimeter_sq_eq_four_pi_mul_volume_real_iff unitSquareBody hint).mpr hball]
  exact ⟨hint, hP, hV, hlt, hnot_ball⟩

/-- Sharpness witness for `ConvexBody.perimeter_toReal_eq_croftonPerimeter`: for the horizontal
unit segment `unitSegmentEuclideanFinTwo = [-1, 1] × {0}` (empty interior), the distributional
perimeter is `0` whereas `croftonPerimeter` is `4`. -/
theorem not_perimeter_eq_croftonPerimeter_unitSegment :
    interior (unitSegmentEuclideanFinTwo : Set E2) = ∅ ∧
      (TauCeti.perimeter volume ⊤ (unitSegmentEuclideanFinTwo : Set E2)).toReal = 0 ∧
      croftonPerimeter (unitSegmentEuclideanFinTwo : Set E2) = 4 ∧
      (TauCeti.perimeter volume ⊤ (unitSegmentEuclideanFinTwo : Set E2)).toReal ≠
        croftonPerimeter (unitSegmentEuclideanFinTwo : Set E2) := by
  have heq : (unitSegmentEuclideanFinTwo : Set E2) = closedRect (-1) 1 0 0 := by
    ext p
    simp only [coe_unitSegmentEuclideanFinTwo, mem_closedRect, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h1.2, h2.ge, h2.le⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, le_antisymm h4 h3⟩⟩
  have hInt : interior (unitSegmentEuclideanFinTwo : Set E2) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    have hp1 : p 1 = 0 := by
      have hp' := interior_subset hp
      rw [heq, mem_closedRect] at hp'
      exact le_antisymm hp'.2.2.2 hp'.2.2.1
    let q : E2 := p + (δ / 2) • EuclideanSpace.single 1 1
    have hq_mem : q ∈ (unitSegmentEuclideanFinTwo : Set E2) := interior_subset <| hb <| by
      rw [Metric.mem_ball, dist_eq_norm]; dsimp only [q]
      rw [add_sub_cancel_left, norm_smul, PiLp.norm_single, norm_one, mul_one,
        Real.norm_of_nonneg (by positivity)]; linarith
    rw [heq, mem_closedRect] at hq_mem
    have hq1 : q 1 = δ / 2 := by simp [q, hp1]
    linarith [hq_mem.2.2.2]
  have hP0 : (TauCeti.perimeter volume ⊤ (unitSegmentEuclideanFinTwo : Set E2)).toReal = 0 := by
    have hvol0 : volume (unitSegmentEuclideanFinTwo : Set E2) = 0 :=
      unitSegmentEuclideanFinTwo.convex.addHaar_eq_zero_iff_interior_eq_empty.mpr hInt
    rw [TauCeti.perimeter_congr_ae (ae_restrict_of_ae (ae_eq_empty.mpr hvol0)),
      TauCeti.perimeter_empty, ENNReal.toReal_zero]
  have hC4 : croftonPerimeter (unitSegmentEuclideanFinTwo : Set E2) = 4 := by
    rw [heq, croftonPerimeter_horizSegment (by norm_num)]; ring
  exact ⟨hInt, hP0, hC4, by rw [hP0, hC4]; norm_num⟩

end Witnesses

end ConvexBody
