module

public import PaperLib.Geometry.MeasureTheory.IsoperimetricStability.Basic
public import PaperLib.Geometry.Polygon.Basic
public import PaperLib.Geometry.Polygon.OrientedArea
public import TauCeti.Analysis.BoundedVariation.Perimeter

import PaperLib.Analysis.PDE.Green.FluxDivergence
import PaperLib.Geometry.MeasureTheory.IsoperimetricStability.QuantitativeIsoperimetric
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Contour.Cycle.Polygon
import TauCeti.Analysis.Green.Jordan

/-!
# Polygonal BV Perimeter, Strict Planar Isoperimetric Inequality, and Triangle Geometry

This module establishes the relationship between the Euclidean metric perimeter of a simple planar
polygon in `EuclideanSpace ℝ (Fin 2)` and the bounded-variation perimeter of its Jordan enclosed
region, deduces the strict polygonal isoperimetric inequality via quantitative isoperimetric
stability, and proves elementary area and interior-distance bounds for Euclidean triangles:

* **Polygonal BV perimeter bound**: for any nonempty simple polygon `poly` in
  `EuclideanSpace ℝ (Fin 2)`, Green's flux--divergence theorem along the complexified polygonal
  boundary yields `TauCeti.perimeter volume ⊤ poly.enclosedRegion ≤ ENNReal.ofReal poly.perimeter`,
  whence finiteness and the real bound
  `(TauCeti.perimeter volume ⊤ poly.enclosedRegion).toReal ≤ poly.perimeter`.
* **Strict polygonal isoperimetric inequality**: no simple polygon encloses a Euclidean disk, so
  `0 < PaperLib.Geometry.MeasureTheory.fraenkelAsymmetry volume poly.enclosedRegion`. Combining
  this with the $2$-dimensional Figalli--Maggi--Pratelli quantitative isoperimetric inequality
  yields the strict inequality `4 * Real.pi * volume.real poly.enclosedRegion < poly.perimeter ^ 2`.
* **Euclidean triangle area and interior-diameter bounds**: exact area `Real.sqrt 3 / 4 * s ^ 2`
  for equilateral triangles of side length `s ≥ 0`, specialization `Real.sqrt 3 / 4` at `s = 1`,
  and tight diameter and interior-distance bounds (`dist x y ≤ s` on the convex hull and
  `dist x y < s` when `x` lies in the interior) for triangles of side lengths at most `s`.

## Main declarations

* `Polygon.perimeter_volume_enclosedRegion_le`, `Polygon.perimeter_volume_enclosedRegion_ne_top`,
  `Polygon.toReal_perimeter_volume_enclosedRegion_le`.
* `Polygon.IsSimple.fraenkelAsymmetry_enclosedRegion_pos`,
  `Polygon.IsSimple.four_mul_pi_mul_volume_real_enclosedRegion_lt_perimeter_sq`.
* `EuclideanGeometry.area_equilateral_triangle`,
  `EuclideanGeometry.area_unit_equilateral_triangle`,
  `EuclideanGeometry.dist_le_of_mem_convexHull_triangle`,
  `EuclideanGeometry.mem_interior_triangle_dist_lt`,
  `EuclideanGeometry.dist_lt_of_mem_interior_convexHull_triangle`.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped EuclideanGeometry InnerProductSpace

/-! ### Section 1: Polygonal BV Perimeter and Strict Isoperimetric Inequality -/

namespace Polygon

open EuclideanGeometry

section PerimeterAndIsoperimetric

open PaperLib.Geometry.MeasureTheory

variable {n : ℕ}

private lemma ae_eq_openEnclosedRegion (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    poly.enclosedRegion =ᵐ[volume] poly.openEnclosedRegion := by
  rw [MeasureTheory.ae_eq_set]
  refine ⟨measure_mono_null (fun x hx ↦ ?_) poly.volume_boundary_eq_zero, ?_⟩
  · rw [poly.enclosedRegion_def] at hx
    exact hx.1.resolve_left hx.2
  · rw [Set.sdiff_eq_empty.mpr (by rw [poly.enclosedRegion_def]; exact subset_union_left),
      measure_empty]

private lemma setIntegral_divergenceCLM_planeToComplex
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (φ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) (EuclideanSpace ℝ (Fin 2)) ⊤) :
    ∫ x in poly.openEnclosedRegion, TestFunction.divergenceCLM φ x ∂volume =
      ∫ z in (poly.map EuclideanGeometry.planeToComplexL2).interiorRegion,
        (fderiv ℝ (fun w ↦ (EuclideanGeometry.planeToComplexL2
            (φ (EuclideanGeometry.planeToComplexL2.symm w))).re) z 1 +
          fderiv ℝ (fun w ↦ (EuclideanGeometry.planeToComplexL2
            (φ (EuclideanGeometry.planeToComplexL2.symm w))).im) z Complex.I) ∂volume := by
  let e := EuclideanGeometry.planeToComplexL2
  let F : ℂ → ℂ := fun z ↦ e (φ (e.symm z))
  let X : ℂ → ℝ := fun z ↦ (F z).re
  let Y : ℂ → ℝ := fun z ↦ (F z).im
  have hφ_c1 : ContDiff ℝ 1 (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
    (TestFunction.contDiff φ).of_le (WithTop.coe_le_coe.mpr le_top)
  have hF_c1 : ContDiff ℝ 1 F :=
    e.toContinuousLinearEquiv.contDiff.comp
      (hφ_c1.comp e.symm.toContinuousLinearEquiv.contDiff)
  have hF_diff : ∀ z : ℂ, DifferentiableAt ℝ F z := hF_c1.differentiable one_ne_zero
  have hpt : ∀ z : ℂ,
      TestFunction.divergenceCLM φ (e.symm z) = fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I := by
    intro z
    rw [TestFunction.divergenceCLM_apply]
    have hcomp : HasFDerivAt F
        (e.toContinuousLinearMap.comp
          ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
            (e.symm z)).comp e.symm.toContinuousLinearMap)) z := by
      have h1 := ((hφ_c1.differentiable one_ne_zero) (e.symm z)).hasFDerivAt
      have h2 := e.symm.toContinuousLinearMap.hasFDerivAt (x := z)
      exact HasFDerivAt.comp z e.toContinuousLinearMap.hasFDerivAt (h1.comp z h2)
    have hfderiv : fderiv ℝ F z =
        e.toContinuousLinearMap.comp
          ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
            (e.symm z)).comp e.symm.toContinuousLinearMap) := hcomp.fderiv
    have htr : LinearMap.trace ℝ ℂ (fderiv ℝ F z).toLinearMap =
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
          (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
            (e.symm z)).toLinearMap := by
      rw [hfderiv]
      change LinearMap.trace ℝ ℂ
        (e.toLinearEquiv.conj
          (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
            (e.symm z)).toLinearMap) = _
      exact LinearMap.trace_conj' _ e.toLinearEquiv
    rw [← htr, ← PaperLib.Green.planarDiv_re_im_eq_trace (hF_diff z),
      PaperLib.Green.planarDiv_apply]
  have hpre : e.symm ⁻¹' poly.openEnclosedRegion = (poly.map e).interiorRegion := by
    ext z
    rw [Set.mem_preimage, poly.mem_openEnclosedRegion_iff, e.apply_symm_apply]
  have hemb : MeasurableEmbedding e.symm := e.symm.toHomeomorph.measurableEmbedding
  have hm : MeasurableSet (e.symm ⁻¹' poly.openEnclosedRegion) :=
    (poly.isOpen_openEnclosedRegion.preimage e.symm.continuous).measurableSet
  rw [← hpre, ← measurePreserving_planeToComplexL2_symm.setIntegral_preimage_emb hemb _ _]
  exact setIntegral_congr_fun hm fun z _ ↦ hpt z

/-- For any nonempty simple polygon in `EuclideanSpace ℝ (Fin 2)`, the bounded-variation
perimeter of its Jordan enclosed region is at most its Euclidean metric perimeter. -/
theorem perimeter_volume_enclosedRegion_le [NeZero n]
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hS : poly.IsSimple ℝ) :
    TauCeti.perimeter volume ⊤ poly.enclosedRegion ≤ ENNReal.ofReal poly.perimeter := by
  have hae : poly.enclosedRegion =ᵐ[volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))]
      poly.openEnclosedRegion := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using ae_eq_openEnclosedRegion poly
  rw [TauCeti.perimeter_congr_ae hae,
    TauCeti.perimeter_eq_iSup poly.isOpen_openEnclosedRegion.measurableSet.nullMeasurableSet]
  refine iSup₂_le fun φ hφ ↦ ENNReal.ofReal_le_ofReal ?_
  let e := EuclideanGeometry.planeToComplexL2
  let polyC : Polygon ℂ n := poly.map e
  let F : ℂ → ℂ := fun z ↦ e (φ (e.symm z))
  let X : ℂ → ℝ := fun z ↦ (F z).re
  let Y : ℂ → ℝ := fun z ↦ (F z).im
  have hφ_c1 : ContDiff ℝ 1 (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
    (TestFunction.contDiff φ).of_le (WithTop.coe_le_coe.mpr le_top)
  have hF_c1 : ContDiff ℝ 1 F :=
    e.toContinuousLinearEquiv.contDiff.comp
      (hφ_c1.comp e.symm.toContinuousLinearEquiv.contDiff)
  have hX_c1 : ContDiffOn ℝ 1 X Set.univ := (Complex.reCLM.contDiff.comp hF_c1).contDiffOn
  have hY_c1 : ContDiffOn ℝ 1 Y Set.univ := (Complex.imCLM.contDiff.comp hF_c1).contDiffOn
  let γ : ℝ → ℂ := polyC.boundaryParam
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hγ_ac : AbsolutelyContinuousOnInterval γ 0 n :=
    polyC.isPolygonalOnInterval_boundaryParam.absolutelyContinuousOnInterval
  have hγ_closed : γ 0 = γ n := by simpa [γ] using (polyC.periodic_boundaryParam 0).symm
  have hγ_inj : InjOn γ (Set.Ico 0 n) := hS.map_planeToComplexL2.injOn_boundaryParam
  obtain ⟨hint, _, hgreen⟩ := TauCeti.Green.green_ac_flux_jordan hn_pos hγ_ac hγ_closed hγ_inj
    isOpen_univ (Set.subset_univ _) hX_c1 hY_c1
  have hreg : TauCeti.filledHull (γ '' uIcc 0 n) \ (γ '' uIcc 0 n) = polyC.interiorRegion := by
    rw [polyC.image_boundaryParam, polyC.interiorRegion_def]
  rw [hreg] at hgreen
  have hσ_abs : |(TauCeti.Contour.jordanSign γ 0 n : ℝ)| = 1 := by
    rcases hγ_ac.jordanSign_eq_one_or_neg_one hn_pos hγ_closed hγ_inj with hσ | hσ <;>
      simp [hσ]
  rw [setIntegral_divergenceCLM_planeToComplex poly φ]
  refine (le_abs_self _).trans ?_
  have habs : |∫ z in polyC.interiorRegion, (fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I) ∂volume| =
      |∫ t in (0 : ℝ)..(n : ℝ), (X (γ t) * (deriv γ t).im - Y (γ t) * (deriv γ t).re)| := by
    rw [hgreen, abs_mul, hσ_abs, one_mul]
  rw [habs]
  have hint_k : ∀ k < n, IntervalIntegrable
      (fun t ↦ X (γ t) * (deriv γ t).im - Y (γ t) * (deriv γ t).re)
      volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := fun k hk ↦ by
    refine hint.mono_set (Set.uIcc_subset_uIcc ?_ ?_)
    · rw [Set.mem_uIcc]; exact Or.inl ⟨Nat.cast_nonneg k, Nat.cast_le.mpr hk.le⟩
    · rw [Set.mem_uIcc]; exact Or.inl ⟨Nat.cast_nonneg _, Nat.cast_le.mpr hk⟩
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint_k
  rw [Nat.cast_zero] at hsum
  rw [← hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [poly.perimeter_def, ← Fin.sum_univ_eq_sum_range (fun k ↦
    |∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
      (X (γ t) * (deriv γ t).im - Y (γ t) * (deriv γ t).re)|)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let k : ℕ := (i : ℕ)
  let v : ℂ := polyC (finRotate n i) - polyC i
  have hcongr : ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
      (X (γ t) * (deriv γ t).im - Y (γ t) * (deriv γ t).re) =
      ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), PaperLib.Green.fluxForm X Y (γ t) v := by
    refine intervalIntegral.integral_congr_ae ?_
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    rw [uIoc_of_le hle, ← ae_restrict_iff' measurableSet_Ioc]
    have hae_ioo : (Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ)) =ᵐ[volume]
        Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ) := Ioo_ae_eq_Ioc
    rw [Measure.restrict_congr_set hae_ioo.symm, ae_restrict_iff' measurableSet_Ioo]
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    have hderiv : HasDerivAt γ v t := by
      have haff : HasDerivAt (fun u : ℝ ↦ (u - (k : ℝ)) • v + polyC i) v t := by
        simpa using (((hasDerivAt_id t).sub_const (k : ℝ)).smul_const v).add_const (polyC i)
      refine haff.congr_of_eventuallyEq ?_
      have ht' : t ∈ Ioo ((i : ℕ) : ℝ) ((i : ℕ) + 1) := by
        simpa [k, Nat.cast_succ] using ht
      filter_upwards [Icc_mem_nhds ht'.1 ht'.2] with u hu
      have hbp := polyC.boundaryParam_natCast_add i (s := u - (i : ℕ))
        ⟨sub_nonneg.mpr hu.1, sub_le_iff_le_add'.mpr hu.2⟩
      rw [add_sub_cancel] at hbp
      rw [show γ u = polyC.boundaryParam u from rfl, hbp, Polygon.edgePath,
        AffineMap.lineMap_apply_module']
    rw [hderiv.deriv, PaperLib.Green.fluxForm_apply]
  rw [hcongr]
  have hbound : ∀ t ∈ Set.uIoc (k : ℝ) ((k + 1 : ℕ) : ℝ),
      ‖PaperLib.Green.fluxForm X Y (γ t) v‖ ≤ poly.edgeLength i := by
    intro t _
    rw [PaperLib.Green.fluxForm_eq_inner, Real.norm_eq_abs]
    have hF_norm : ‖(⟨X (γ t), Y (γ t)⟩ : ℂ)‖ ≤ 1 := by
      have hEq : (⟨X (γ t), Y (γ t)⟩ : ℂ) = e (φ (e.symm (γ t))) := Complex.ext rfl rfl
      rw [hEq, e.norm_map]
      exact hφ _
    have hv_norm : ‖-Complex.I * v‖ = poly.edgeLength i := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, ← dist_eq_norm, poly.edgeLength_def]
      simp only [polyC, Polygon.map_apply, e.isometry.dist_eq, dist_comm]
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖(⟨X (γ t), Y (γ t)⟩ : ℂ)‖ * ‖-Complex.I * v‖
        ≤ 1 * poly.edgeLength i := mul_le_mul hF_norm hv_norm.le (norm_nonneg _) zero_le_one
      _ = poly.edgeLength i := one_mul _
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa [Real.norm_eq_abs, Nat.cast_succ, abs_one, mul_one] using hnorm

/-- For any nonempty simple polygon in `EuclideanSpace ℝ (Fin 2)`, the bounded-variation
perimeter of its Jordan enclosed region is finite. -/
theorem perimeter_volume_enclosedRegion_ne_top [NeZero n]
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hS : poly.IsSimple ℝ) :
    TauCeti.perimeter volume ⊤ poly.enclosedRegion ≠ ⊤ :=
  (lt_of_le_of_lt (poly.perimeter_volume_enclosedRegion_le hS) ENNReal.ofReal_lt_top).ne

/-- For any nonempty simple polygon in `EuclideanSpace ℝ (Fin 2)`, the real-valued BV perimeter of
its Jordan enclosed region is at most its Euclidean metric perimeter. -/
theorem toReal_perimeter_volume_enclosedRegion_le [NeZero n]
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hS : poly.IsSimple ℝ) :
    (TauCeti.perimeter volume ⊤ poly.enclosedRegion).toReal ≤ poly.perimeter :=
  ENNReal.toReal_le_of_le_ofReal poly.perimeter_nonneg (poly.perimeter_volume_enclosedRegion_le hS)

private lemma mem_affineSpan_pair_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {p q x : E}
    (hx : x ∈ affineSpan ℝ ({p, q} : Set E)) : ∃ t : ℝ, x = p + t • (q - p) := by
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  exact ⟨t, by simp only [AffineMap.lineMap_apply_module]; module⟩

private lemma finite_affineSpan_pair_inter_sphere (p q c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    ((affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.sphere c r).Finite := by
  by_cases hpq : q = p
  · refine Set.Finite.subset (Set.finite_singleton p) fun x hx ↦ ?_
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_eq hx.1
    simp [hpq]
  · let v := q - p
    let w := p - c
    let a := ‖v‖ ^ 2
    let b := 2 * ⟪w, v⟫_ℝ
    let d := ‖w‖ ^ 2 - r ^ 2
    let k := (b / (2 * a)) ^ 2 - d / a
    have ha : a ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpq))
    refine Set.Finite.subset
      (((Set.finite_singleton (Real.sqrt k - b / (2 * a))).insert
        (-Real.sqrt k - b / (2 * a))).image fun t ↦ p + t • v) ?_
    intro x hx
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_eq hx.1
    have hdist : dist (p + t • v) c = r := hx.2
    have hvec : w + t • v = p + t • v - c := by
      dsimp only [w]
      module
    have hsq : ‖w + t • v‖ ^ 2 = r ^ 2 := by
      rw [hvec, ← dist_eq_norm, hdist]
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
      at hsq
    have hquad : a * t ^ 2 + b * t + d = 0 := by
      dsimp only [a, b, d]
      linarith
    have ha2 : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
    have hcomp : (t + b / (2 * a)) ^ 2 = k := by
      dsimp only [k]
      calc (t + b / (2 * a)) ^ 2
          = (a * t ^ 2 + b * t + d) / a + ((b / (2 * a)) ^ 2 - d / a) := by
            field_simp
            ring
        _ = (b / (2 * a)) ^ 2 - d / a := by rw [hquad, zero_div, zero_add]
    have hk_nn : 0 ≤ k := hcomp ▸ sq_nonneg _
    have hrt : (t + b / (2 * a)) ^ 2 = (Real.sqrt k) ^ 2 := hcomp.trans (Real.sq_sqrt hk_nn).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hrt with ht | ht
    · have ht' : t = Real.sqrt k - b / (2 * a) := by linarith
      exact ⟨_, Or.inr rfl, by rw [ht']⟩
    · have ht' : t = -Real.sqrt k - b / (2 * a) := by linarith
      exact ⟨_, Or.inl rfl, by rw [ht']⟩

private lemma infinite_sphere_plane (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    (Metric.sphere c r).Infinite := by
  let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦
    c + EuclideanGeometry.planeToComplexL2.symm (circleMap 0 r θ)
  have hsub : f '' Set.Icc 0 1 ⊆ Metric.sphere c r := by
    rintro _ ⟨θ, _, rfl⟩
    simp only [f, Metric.mem_sphere]
    rw [dist_eq_norm, add_sub_cancel_left, EuclideanGeometry.planeToComplexL2.symm.norm_map,
      circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hinj : Set.InjOn f (Set.Icc 0 1) := by
    intro θ₁ hθ₁ θ₂ hθ₂ hEq
    have hcoord : (f θ₁) 0 = (f θ₂) 0 := congrArg (fun x ↦ x 0) hEq
    simp only [f, PiLp.add_apply, EuclideanGeometry.planeToComplexL2_symm_apply_zero,
      circleMap_zero] at hcoord
    have hcoord' : r * Real.cos θ₁ = r * Real.cos θ₂ := by
      simpa [Complex.mul_re, Complex.exp_ofReal_mul_I_re] using add_left_cancel hcoord
    have hcos : Real.cos θ₁ = Real.cos θ₂ := mul_left_cancel₀ hr.ne' hcoord'
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    exact Real.strictAntiOn_cos.injOn ⟨hθ₁.1, hθ₁.2.trans hpi⟩ ⟨hθ₂.1, hθ₂.2.trans hpi⟩ hcos
  exact (Set.Icc_infinite zero_lt_one).image hinj |>.mono hsub

/-- Every nonempty simple polygon in `EuclideanSpace ℝ (Fin 2)` has strictly positive Fraenkel
asymmetry. -/
theorem IsSimple.fraenkelAsymmetry_enclosedRegion_pos [NeZero n]
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hS : poly.IsSimple ℝ) :
    0 < fraenkelAsymmetry volume poly.enclosedRegion := by
  refine lt_of_le_of_ne (fraenkelAsymmetry_nonneg volume poly.enclosedRegion) ?_
  intro hzero
  have hs_meas : NullMeasurableSet poly.enclosedRegion volume :=
    poly.isClosed_enclosedRegion.measurableSet.nullMeasurableSet
  have hpos_top : 0 < volume poly.enclosedRegion ∧ volume poly.enclosedRegion < ⊤ :=
    ENNReal.toReal_pos_iff.mp hS.measureReal_enclosedRegion_pos
  obtain ⟨c, hae⟩ := (fraenkelAsymmetry_eq_zero_iff volume hs_meas hpos_top.1
    hpos_top.2.ne).mp hzero.symm
  let r := TauCeti.symmetrizedRadius volume poly.enclosedRegion
  have hr : 0 < r := TauCeti.symmetrizedRadius_pos volume hpos_top.1 hpos_top.2.ne
  have hae' := MeasureTheory.ae_eq_set.mp hae
  have hball_sub : Metric.ball c r ⊆ poly.enclosedRegion := by
    intro x hx
    by_contra hnx
    have hopen : IsOpen (Metric.ball c r ∩ poly.enclosedRegionᶜ) :=
      Metric.isOpen_ball.inter poly.isClosed_enclosedRegion.isOpen_compl
    have hpos := hopen.measure_pos volume ⟨x, hx, hnx⟩
    have hnull : volume (Metric.ball c r ∩ poly.enclosedRegionᶜ) = 0 := by
      rw [← Set.sdiff_eq]
      exact hae'.2
    exact hpos.ne' hnull
  have hclosed_sub : Metric.closedBall c r ⊆ poly.enclosedRegion := by
    rw [← closure_ball c hr.ne']
    exact closure_minimal hball_sub poly.isClosed_enclosedRegion
  have hopen_sub : poly.openEnclosedRegion ⊆ Metric.closedBall c r := by
    intro x hx
    by_contra hnx
    have hopen : IsOpen (poly.openEnclosedRegion ∩ (Metric.closedBall c r)ᶜ) :=
      poly.isOpen_openEnclosedRegion.inter Metric.isClosed_closedBall.isOpen_compl
    have hpos := hopen.measure_pos volume ⟨x, hx, hnx⟩
    have hnull : volume (poly.openEnclosedRegion ∩ (Metric.closedBall c r)ᶜ) = 0 :=
      measure_mono_null (s := poly.openEnclosedRegion ∩ (Metric.closedBall c r)ᶜ)
        (t := poly.enclosedRegion \ Metric.ball c r)
        (fun y hy ↦ ⟨poly.mem_enclosedRegion_iff.mpr (Or.inl hy.1),
          fun hball ↦ hy.2 (Metric.ball_subset_closedBall hball)⟩) hae'.1
    exact hpos.ne' hnull
  have hsub_closed : poly.enclosedRegion ⊆ Metric.closedBall c r := by
    rw [← hS.closure_openEnclosedRegion]
    exact closure_minimal hopen_sub Metric.isClosed_closedBall
  have hreg_eq : poly.enclosedRegion = Metric.closedBall c r :=
    Subset.antisymm hsub_closed hclosed_sub
  have hfr : poly.boundary ℝ = Metric.sphere c r := by
    rw [← hS.frontier_enclosedRegion, hreg_eq, frontier]
    rw [Metric.isClosed_closedBall.closure_eq, interior_closedBall c hr.ne',
      Metric.closedBall_sdiff_ball]
  have hbd_sub : poly.boundary ℝ ⊆
      ⋃ i : Fin n, (affineSpan ℝ ({poly i, poly (finRotate n i)} :
        Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx
    obtain ⟨i, t, _, rfl⟩ := Polygon.mem_boundary_iff.mp hx
    refine mem_iUnion.mpr ⟨i, ?_⟩
    have h0 : poly.edgePath ℝ i 0 = poly i := AffineMap.lineMap_apply_zero _ _
    rw [show poly.edgePath ℝ i t = poly.edgePath ℝ i (0 + t) by rw [zero_add],
      poly.edgePath_add i 0 t, h0]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.smul_mem _ t (AffineSubspace.vsub_mem_direction
        (right_mem_affineSpan_pair ℝ _ _) (left_mem_affineSpan_pair ℝ _ _)))
      (left_mem_affineSpan_pair ℝ _ _)
  have hfin : (Metric.sphere c r).Finite := by
    have hinter : Metric.sphere c r ⊆
        ⋃ i : Fin n, ((affineSpan ℝ ({poly i, poly (finRotate n i)} :
          Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) ∩
            Metric.sphere c r) := by
      intro x hx
      have hxbd := hbd_sub (hfr.symm ▸ hx)
      rw [mem_iUnion] at hxbd ⊢
      obtain ⟨i, hi⟩ := hxbd
      exact ⟨i, hi, hx⟩
    exact (Set.finite_iUnion fun i ↦ finite_affineSpan_pair_inter_sphere _ _ c r).subset hinter
  exact infinite_sphere_plane c hr hfin

/-- **Strict polygonal isoperimetric inequality**: for every nonempty simple polygon in
`EuclideanSpace ℝ (Fin 2)`, `4 * Real.pi * volume.real poly.enclosedRegion < poly.perimeter ^ 2`. -/
theorem IsSimple.four_mul_pi_mul_volume_real_enclosedRegion_lt_perimeter_sq [NeZero n]
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hS : poly.IsSimple ℝ) :
    4 * Real.pi * volume.real poly.enclosedRegion < poly.perimeter ^ 2 := by
  have hs_meas : NullMeasurableSet poly.enclosedRegion volume :=
    poly.isClosed_enclosedRegion.measurableSet.nullMeasurableSet
  have hfin : volume poly.enclosedRegion ≠ ⊤ :=
    (ENNReal.toReal_pos_iff.mp hS.measureReal_enclosedRegion_pos).2.ne
  have hP : TauCeti.perimeter volume ⊤ poly.enclosedRegion ≠ ⊤ :=
    poly.perimeter_volume_enclosedRegion_ne_top hS
  have hfmp := quantitativeIsoperimetricFMP_sq_toReal (n := 2) (by decide) hs_meas hfin hP
  have hball : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_two]
    simp [ENNReal.toReal_ofReal Real.pi_nonneg]
  have hA_pos : 0 < volume.real poly.enclosedRegion := hS.measureReal_enclosedRegion_pos
  have hlhs_eq :
      ((↑(2 : ℕ) : ℝ) *
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ^ (↑(2 : ℕ) : ℝ)⁻¹ *
          (volume.real poly.enclosedRegion) ^ (((↑(2 : ℕ) : ℝ) - 1) / (↑(2 : ℕ) : ℝ))) ^ 2 =
        4 * Real.pi * volume.real poly.enclosedRegion := by
    rw [hball]
    have hpi2 : (Real.pi ^ (2⁻¹ : ℝ)) ^ (2 : ℕ) = Real.pi := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg]
      norm_num
    have hA2 : (volume.real poly.enclosedRegion ^ (2⁻¹ : ℝ)) ^ (2 : ℕ) =
        volume.real poly.enclosedRegion := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le]
      norm_num
    have hexp1 : (↑(2 : ℕ) : ℝ)⁻¹ = (2⁻¹ : ℝ) := by norm_num
    have hexp2 : ((↑(2 : ℕ) : ℝ) - 1) / (↑(2 : ℕ) : ℝ) = (2⁻¹ : ℝ) := by norm_num
    rw [hexp1, hexp2, mul_pow, mul_pow, hpi2, hA2]
    norm_num
  rw [hlhs_eq] at hfmp
  have hstab_pos : 0 < 2 * fraenkelAsymmetry volume poly.enclosedRegion ^ 2 /
      fmpIsoperimetricConst 2 := by
    have hα := hS.fraenkelAsymmetry_enclosedRegion_pos
    have hc := fmpIsoperimetricConst_pos (n := 2) (by decide)
    positivity
  have h4piA_pos : 0 < 4 * Real.pi * volume.real poly.enclosedRegion :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) hA_pos
  have hlt : 4 * Real.pi * volume.real poly.enclosedRegion <
      (TauCeti.perimeter volume ⊤ poly.enclosedRegion).toReal ^ 2 := by
    calc 4 * Real.pi * volume.real poly.enclosedRegion
        = (4 * Real.pi * volume.real poly.enclosedRegion) * 1 := (mul_one _).symm
      _ < (4 * Real.pi * volume.real poly.enclosedRegion) *
          (1 + 2 * fraenkelAsymmetry volume poly.enclosedRegion ^ 2 /
            fmpIsoperimetricConst 2) :=
          mul_lt_mul_of_pos_left (lt_add_of_pos_right 1 hstab_pos) h4piA_pos
      _ ≤ (TauCeti.perimeter volume ⊤ poly.enclosedRegion).toReal ^ 2 := hfmp
  have hper_le :
      (TauCeti.perimeter volume ⊤ poly.enclosedRegion).toReal ^ 2 ≤ poly.perimeter ^ 2 :=
    pow_le_pow_left₀ ENNReal.toReal_nonneg (poly.toReal_perimeter_volume_enclosedRegion_le hS) 2
  exact hlt.trans_le hper_le

end PerimeterAndIsoperimetric

end Polygon

/-! ### Section 2: Equilateral Triangle Area and Interior Distance Bounds -/

namespace EuclideanGeometry

section TriangleAreaAndDist

/-- Area of an equilateral triangle of side length `s ≥ 0` in `EuclideanSpace ℝ (Fin 2)`:
`volume.real (convexHull ℝ ({a, b, c} : Set _)) = Real.sqrt 3 / 4 * s ^ 2`. -/
theorem area_equilateral_triangle {a b c : EuclideanSpace ℝ (Fin 2)} {s : ℝ} (hs : 0 ≤ s)
    (hab : dist a b = s) (hbc : dist b c = s) (hca : dist c a = s) :
    volume.real (convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) =
      Real.sqrt 3 / 4 * s ^ 2 := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · have h1 : a = b := dist_eq_zero.mp hab
    have h2 : b = c := dist_eq_zero.mp hbc
    subst h1; subst h2
    simp [convexHull_singleton, measureReal_def]
  · let u : EuclideanSpace ℝ (Fin 2) := b - a
    let v : EuclideanSpace ℝ (Fin 2) := c - a
    have hu : ‖u‖ = s := by simpa [u, dist_eq_norm, norm_sub_rev] using hab
    have hv : ‖v‖ = s := by simpa [v, dist_eq_norm] using hca
    have huv : ‖u - v‖ = s := by
      have : u - v = b - c := by simp [u, v]
      rw [this, ← dist_eq_norm]
      exact hbc
    have hinner : ⟪u, v⟫_ℝ = s ^ 2 / 2 := by
      have hsq := norm_sub_sq_real u v
      rw [hu, hv, huv] at hsq
      linarith
    have harea_sq : (stdPlaneOrientation.areaForm u v) ^ 2 = 3 / 4 * s ^ 4 := by
      rw [stdPlaneOrientation_areaForm_apply]
      have hlag : (u 0 * v 1 - u 1 * v 0) ^ 2 =
          (u 0 ^ 2 + u 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) - (u 0 * v 0 + u 1 * v 1) ^ 2 := by ring
      have hu2 : u 0 ^ 2 + u 1 ^ 2 = s ^ 2 := by
        have := EuclideanSpace.norm_sq_eq u
        rw [hu, Fin.sum_univ_two] at this
        simpa [Real.norm_eq_abs, sq_abs] using this.symm
      have hv2 : v 0 ^ 2 + v 1 ^ 2 = s ^ 2 := by
        have := EuclideanSpace.norm_sq_eq v
        rw [hv, Fin.sum_univ_two] at this
        simpa [Real.norm_eq_abs, sq_abs] using this.symm
      have huv_in : u 0 * v 0 + u 1 * v 1 = s ^ 2 / 2 := by
        have := PiLp.inner_apply (𝕜 := ℝ) u v
        rw [hinner, Fin.sum_univ_two] at this
        simpa [mul_comm] using this.symm
      rw [hlag, hu2, hv2, huv_in]
      ring
    have hne : stdPlaneOrientation.areaForm (b -ᵥ a) (c -ᵥ a) ≠ 0 := by
      intro hz
      have hz' : (stdPlaneOrientation.areaForm u v) ^ 2 = 0 := by
        change (stdPlaneOrientation.areaForm (b -ᵥ a) (c -ᵥ a)) ^ 2 = 0
        rw [hz, sq, mul_zero]
      rw [harea_sq] at hz'
      have hpos4 : (0 : ℝ) < 3 / 4 * s ^ 4 := by positivity
      exact hpos4.ne' hz'
    have hind : AffineIndependent ℝ ![a, b, c] :=
      (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent a b c).mp hne
    let t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨![a, b, c], hind⟩
    have hrange : Set.range t.points = ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext x
      simp only [t, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    rw [← hrange, t.measureReal_convexHull_eq_abs_signedArea, Polygon.signedArea_three]
    have hpts : t.toPolygon 0 = a ∧ t.toPolygon 1 = b ∧ t.toPolygon 2 = c := ⟨rfl, rfl, rfl⟩
    rw [hpts.1, hpts.2.1, hpts.2.2, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹),
      ← Real.sqrt_sq_eq_abs]
    change 2⁻¹ * Real.sqrt ((stdPlaneOrientation.areaForm u v) ^ 2) = _
    rw [harea_sq, Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show s ^ 4 = (s ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg s)]
    ring

/-- Area of a unit equilateral triangle in `EuclideanSpace ℝ (Fin 2)` is `Real.sqrt 3 / 4`. -/
theorem area_unit_equilateral_triangle {a b c : EuclideanSpace ℝ (Fin 2)}
    (hab : dist a b = 1) (hbc : dist b c = 1) (hca : dist c a = 1) :
    volume.real (convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) = Real.sqrt 3 / 4 := by
  simpa using area_equilateral_triangle zero_le_one hab hbc hca

/-- Any two points in the convex hull of a triangle whose edge lengths are at most `s` lie at
distance at most `s`. -/
theorem dist_le_of_mem_convexHull_triangle {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {a b c x y : E} {s : ℝ}
    (hab : dist a b ≤ s) (hbc : dist b c ≤ s) (hca : dist c a ≤ s)
    (hx : x ∈ convexHull ℝ ({a, b, c} : Set E)) (hy : y ∈ convexHull ℝ ({a, b, c} : Set E)) :
    dist x y ≤ s := by
  have hs0 : 0 ≤ s := dist_nonneg.trans hab
  have hmem_ball_of_vert : ∀ p ∈ ({a, b, c} : Set E),
      ({a, b, c} : Set E) ⊆ Metric.closedBall p s := by
    rintro p (rfl | rfl | rfl) q (rfl | rfl | rfl) <;>
      simp only [Metric.mem_closedBall, dist_self]
    · exact hs0
    · rw [dist_comm]; exact hab
    · exact hca
    · exact hab
    · exact hs0
    · rw [dist_comm]; exact hbc
    · rw [dist_comm]; exact hca
    · exact hbc
    · exact hs0
  have hsub_vert : ∀ p ∈ ({a, b, c} : Set E),
      convexHull ℝ ({a, b, c} : Set E) ⊆ Metric.closedBall p s := fun p hp ↦
    convexHull_min (hmem_ball_of_vert p hp) (convex_closedBall p s)
  have hsub_y : ({a, b, c} : Set E) ⊆ Metric.closedBall y s := by
    intro p hp
    rw [Metric.mem_closedBall, dist_comm]
    exact hsub_vert p hp hy
  exact convexHull_min hsub_y (convex_closedBall y s) hx

/-- If `x` lies in the interior of the convex hull of a triangle with edge lengths at most `s` and
`y` lies in its convex hull, then `dist x y < s`. -/
theorem mem_interior_triangle_dist_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {a b c x y : E} {s : ℝ}
    (hab : dist a b ≤ s) (hbc : dist b c ≤ s) (hca : dist c a ≤ s)
    (hx : x ∈ interior (convexHull ℝ ({a, b, c} : Set E)))
    (hy : y ∈ convexHull ℝ ({a, b, c} : Set E)) :
    dist x y < s := by
  have hsub : convexHull ℝ ({a, b, c} : Set E) ⊆ Metric.closedBall y s :=
    fun z hz ↦ dist_le_of_mem_convexHull_triangle hab hbc hca hz hy
  have hint : interior (convexHull ℝ ({a, b, c} : Set E)) ⊆ Metric.ball y s :=
    (interior_mono hsub).trans (interior_closedBall' y s).subset
  exact hint hx

/-- If `x` lies in the interior of the convex hull of a triangle with edge lengths at most `s`,
then `dist x a < s`. -/
theorem dist_lt_of_mem_interior_convexHull_triangle {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {a b c x : E} {s : ℝ}
    (hab : dist a b ≤ s) (hbc : dist b c ≤ s) (hca : dist c a ≤ s)
    (hx : x ∈ interior (convexHull ℝ ({a, b, c} : Set E))) :
    dist x a < s :=
  mem_interior_triangle_dist_lt hab hbc hca hx (subset_convexHull ℝ _ (by simp))

end TriangleAreaAndDist

end EuclideanGeometry
