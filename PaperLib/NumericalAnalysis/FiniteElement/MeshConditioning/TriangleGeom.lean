module

public import PaperLib.NumericalAnalysis.FiniteElement.BarycentricCalculus.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.UniformTriangulation
public import Mathlib.Analysis.Normed.Affine.ContinuousAffineMap

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Planar Triangle Geometry, Reference Affine Charts, and Inscribed Circle Bounds

Planar triangle geometry and Ciarlet shape-regularity bounds on
`TaylorHood.Vec2 = EuclideanSpace ℝ (Fin 2)`: the canonical unit right reference triangle
`stdRefTriangle2D`, the affine reference chart `triChart T` sending `stdRefTriangle2D` onto `T`,
planar triangle perimeter (`triPerimeter`), bridges to canonical `BarycentricCalculus.Basic` edge
lengths and `SimplicialTrace` inscribed-circle invariants (`simplexInradius`, `simplexIncenter`),
shape-regularity determinant and inverse-Jacobian operator norm bounds, mesh-level quasi-uniformity
and shape-regularity predicates (`IsQuasiUniformMesh2D`, `IsShapeRegularMesh2D`) over
`ConformingMesh.Basic.simplexMeshDiam`, and concrete witnesses on `stdRefTriangle2D`.

## Main declarations

* `stdRefTriangle2D`, `mem_stdRefTriangle2D_closedInterior_iff`,
  `mem_interior_stdRefTriangle2D_closedInterior_iff`,
  `isCompact_stdRefTriangle2D_closedInterior`, `measurableSet_stdRefTriangle2D_closedInterior`,
  `volume_real_stdRefTriangle2D_closedInterior`.
* `triChart`, `triChart_points`, `triChart_image_closedInterior`, `triChart_image_interior`.
* `triArea_eq_abs_triSignedArea2D`, `triArea_eq_volume_real`, `abs_det_triChart_linear`,
  `triPerimeter`, `triPerimeter_pos`, `edgeLength_le_diam_closedInterior`,
  `diam_closedInterior_eq_max_edgeLength`, `two_mul_diam_closedInterior_lt_triPerimeter`,
  `triPerimeter_le_three_mul_diam_closedInterior`, `two_mul_simplexInradius_eq`,
  `simplexIncenter_eq_sum_edgeLength_div_triPerimeter`.
* `two_mul_simplexInradius_mul_diam_le_abs_det`, `abs_det_le_diam_sq`, `opNorm_triChart_symm_le`,
  `IsQuasiUniformMesh2D`, `IsShapeRegularMesh2D`, `isShapeRegularMesh2D_iff_isShapeRegularSimplex`,
  `IsConformingMesh.isQuasiUniformMesh2D`, `IsConformingMesh.isShapeRegularMesh2D`.
* `triArea_stdRefTriangle2D`, `diam_closedInterior_stdRefTriangle2D`,
  `triPerimeter_stdRefTriangle2D`, `simplexInradius_stdRefTriangle2D`.
-/

public section

namespace FiniteElement

open MeasureTheory Set
open PaperLib.FiniteElement
open scoped InnerProductSpace

/-! ### 1. Standard Planar Reference Triangle -/

section StandardRefTriangle

/-- Canonical planar reference triangle with vertices `(1, 0)`, `(0, 1)`, and `(0, 0)` in
`TaylorHood.Vec2`. -/
noncomputable def stdRefTriangle2D : Affine.Triangle ℝ TaylorHood.Vec2 where
  points := ![TaylorHood.vec2 1 0, TaylorHood.vec2 0 1, TaylorHood.vec2 0 0]
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ
        ![TaylorHood.vec2 1 0, TaylorHood.vec2 0 1, TaylorHood.vec2 0 0] 2,
      ← linearIndependent_equiv (finSuccAboveEquiv (2 : Fin 3))]
    refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
    have hj := congrArg (fun u : TaylorHood.Vec2 ↦ u j) hg
    have h0 : Fin.succAbove (2 : Fin 3) 0 = 0 := by decide
    have h1 : Fin.succAbove (2 : Fin 3) 1 = 1 := by decide
    fin_cases j <;> simpa [Fin.sum_univ_two, finSuccAboveEquiv_apply, h0, h1] using hj

theorem stdRefTriangle2D_points_def :
    stdRefTriangle2D.points = ![TaylorHood.vec2 1 0, TaylorHood.vec2 0 1, TaylorHood.vec2 0 0] := by
  rfl

@[simp]
theorem stdRefTriangle2D_points_zero : stdRefTriangle2D.points 0 = TaylorHood.vec2 1 0 := by rfl

@[simp]
theorem stdRefTriangle2D_points_one : stdRefTriangle2D.points 1 = TaylorHood.vec2 0 1 := by rfl

theorem stdRefTriangle2D_points_two : stdRefTriangle2D.points 2 = TaylorHood.vec2 0 0 := by rfl

@[simp]
theorem stdRefTriangle2D_points_two_eq_zero : stdRefTriangle2D.points 2 = 0 :=
  TaylorHood.vec2_zero_zero

private lemma affineCombination_fin3_vec2 {p : Fin 3 → TaylorHood.Vec2} {w : Fin 3 → ℝ}
    (hw : ∑ k : Fin 3, w k = 1) :
    Finset.univ.affineCombination ℝ p w = w 0 • p 0 + w 1 • p 1 + w 2 • p 2 := by
  rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw 0,
    Finset.weightedVSubOfPoint_apply]
  simp only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, Fin.sum_univ_three]

/-- Coordinate characterization of the closed standard reference triangle `stdRefTriangle2D`. -/
@[simp, grind =]
theorem mem_stdRefTriangle2D_closedInterior_iff (x : TaylorHood.Vec2) :
    x ∈ stdRefTriangle2D.closedInterior ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := by
  rw [← stdRefTriangle2D.convexHull_eq_closedInterior, convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨s, w, hw_nonneg, hw_sum, hcomb⟩
    classical
    let w' : Fin 3 → ℝ := fun k ↦ if k ∈ s then w k else 0
    have hw'_nonneg : ∀ k, 0 ≤ w' k := fun k ↦ by
      by_cases hk : k ∈ s
      · simp only [w', hk, ↓reduceIte]; exact hw_nonneg k hk
      · simp only [w', hk, ↓reduceIte, le_rfl]
    have hw'_sum : ∑ k : Fin 3, w' k = 1 := by rw [← hw_sum]; simp [w', Finset.sum_ite_mem]
    have hcomb' : w' 0 • stdRefTriangle2D.points 0 + w' 1 • stdRefTriangle2D.points 1 +
        w' 2 • stdRefTriangle2D.points 2 = x := by
      rw [← affineCombination_fin3_vec2 hw'_sum, ← hcomb,
        Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw'_sum 0,
        Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw_sum 0,
        Finset.weightedVSubOfPoint_apply, Finset.weightedVSubOfPoint_apply]
      simp only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, w', ite_smul, zero_smul,
        Finset.sum_ite_mem, Finset.univ_inter]
    have h0 := congrArg (fun u : TaylorHood.Vec2 ↦ u 0) hcomb'
    have h1 := congrArg (fun u : TaylorHood.Vec2 ↦ u 1) hcomb'
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, stdRefTriangle2D_points_zero,
      stdRefTriangle2D_points_one, stdRefTriangle2D_points_two_eq_zero, PiLp.zero_apply,
      TaylorHood.vec2_zero, TaylorHood.vec2_one, mul_one, mul_zero, add_zero, zero_add] at h0 h1
    rw [Fin.sum_univ_three] at hw'_sum
    exact ⟨h0 ▸ hw'_nonneg 0, h1 ▸ hw'_nonneg 1, by linarith [hw'_nonneg 2]⟩
  · rintro ⟨hx0, hx1, hsum⟩
    let w : Fin 3 → ℝ := ![x 0, x 1, 1 - x 0 - x 1]
    have hw_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w k := fun k _ ↦ by
      fin_cases k <;> simp [w] <;> linarith
    have hw_sum : ∑ k : Fin 3, w k = 1 := by rw [Fin.sum_univ_three]; simp [w]
    refine ⟨Finset.univ, w, hw_nonneg, hw_sum, ?_⟩
    rw [affineCombination_fin3_vec2 hw_sum]; ext i; fin_cases i <;> simp [w]

/-- Strict coordinate characterization of the topological interior of `stdRefTriangle2D`. -/
@[simp, grind =]
theorem mem_interior_stdRefTriangle2D_closedInterior_iff (x : TaylorHood.Vec2) :
    x ∈ interior stdRefTriangle2D.closedInterior ↔ 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1 := by
  constructor
  · intro hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hmem : ∀ δ : TaylorHood.Vec2, ‖δ‖ < r → x + δ ∈ stdRefTriangle2D.closedInterior :=
      fun δ hδ ↦ interior_subset (hball (by simpa [Metric.mem_ball, dist_eq_norm]))
    have hnorm : ∀ a b : ℝ, a ^ 2 + b ^ 2 < r ^ 2 → ‖TaylorHood.vec2 a b‖ < r := fun a b h ↦ by
      have hsq : ‖TaylorHood.vec2 a b‖ ^ 2 < r ^ 2 := by rwa [TaylorHood.norm_vec2_sq]
      nlinarith [norm_nonneg (TaylorHood.vec2 a b)]
    have hm0 := (mem_stdRefTriangle2D_closedInterior_iff _).mp
      (hmem _ (hnorm (-(r / 2)) 0 (by nlinarith)))
    have hm1 := (mem_stdRefTriangle2D_closedInterior_iff _).mp
      (hmem _ (hnorm 0 (-(r / 2)) (by nlinarith)))
    have hp := (mem_stdRefTriangle2D_closedInterior_iff _).mp
      (hmem _ (hnorm (r / 4) (r / 4) (by nlinarith)))
    simp only [PiLp.add_apply, TaylorHood.vec2_zero, TaylorHood.vec2_one, add_zero] at hm0 hm1 hp
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro hx
    have c0 : Continuous (fun y : TaylorHood.Vec2 ↦ y 0) := PiLp.continuous_apply 2 _ (0 : Fin 2)
    have c1 : Continuous (fun y : TaylorHood.Vec2 ↦ y 1) := PiLp.continuous_apply 2 _ (1 : Fin 2)
    exact mem_interior.mpr ⟨{y | 0 < y 0 ∧ 0 < y 1 ∧ y 0 + y 1 < 1},
      fun y hy ↦ (mem_stdRefTriangle2D_closedInterior_iff y).mpr ⟨hy.1.le, hy.2.1.le, hy.2.2.le⟩,
      (isOpen_lt continuous_const c0).inter <| (isOpen_lt continuous_const c1).inter
        (isOpen_lt (c0.add c1) continuous_const), hx⟩

/-- Compactness of `stdRefTriangle2D.closedInterior`. -/
theorem isCompact_stdRefTriangle2D_closedInterior : IsCompact stdRefTriangle2D.closedInterior :=
  stdRefTriangle2D.isCompact_closedInterior

/-- Measurability of `stdRefTriangle2D.closedInterior`. -/
theorem measurableSet_stdRefTriangle2D_closedInterior :
    MeasurableSet stdRefTriangle2D.closedInterior :=
  isCompact_stdRefTriangle2D_closedInterior.isClosed.measurableSet

/-- Lebesgue measure of `stdRefTriangle2D.closedInterior` is `ENNReal.ofReal (1 / 2)`. -/
theorem volume_stdRefTriangle2D_closedInterior :
    (volume : Measure TaylorHood.Vec2) stdRefTriangle2D.closedInterior =
      ENNReal.ofReal (1 / 2) := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
  have he_mp : MeasurePreserving e (volume : Measure TaylorHood.Vec2) (volume.prod volume) :=
    (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  let S : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
  have hpre : e ⁻¹' S = stdRefTriangle2D.closedInterior := by
    ext x; simp [e, S, mem_stdRefTriangle2D_closedInterior_iff]
  have hm : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))
  rw [← hpre, he_mp.measure_preimage hm.nullMeasurableSet, Measure.prod_apply hm]
  have hslice : (fun x : ℝ ↦ (volume : Measure ℝ) (Prod.mk x ⁻¹' S)) =
      Set.indicator (Icc (0 : ℝ) 1) (fun x ↦ ENNReal.ofReal (1 - x)) := by
    ext x; by_cases hx : x ∈ Icc (0 : ℝ) 1
    · have hset : Prod.mk x ⁻¹' S = Icc (0 : ℝ) (1 - x) := by
        ext y; simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Set.mem_Icc]
        exact ⟨fun ⟨_, hy, hsum⟩ ↦ ⟨hy, by linarith⟩, fun ⟨hy, hle⟩ ↦ ⟨hx.1, hy, by linarith⟩⟩
      rw [Set.indicator_of_mem hx, hset, Real.volume_Icc, sub_zero]
    · have hset : Prod.mk x ⁻¹' S = ∅ := by
        ext y
        simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun ⟨hx0, _, hsum⟩ ↦ hx ⟨hx0, by linarith⟩
      rw [Set.indicator_of_notMem hx, hset, measure_empty]
  rw [hslice, lintegral_indicator measurableSet_Icc]
  have hint : IntegrableOn (fun x : ℝ ↦ 1 - x) (Icc (0 : ℝ) 1) volume :=
    (continuous_const.sub continuous_id).continuousOn.integrableOn_compact isCompact_Icc
  have hnn : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), 0 ≤ 1 - x :=
    ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ sub_nonneg.mpr hx.2
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2) (1 - u) u :=
    fun u _ ↦ ((hasDerivAt_id u).sub ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
  norm_num

/-- Real-valued Lebesgue area of `stdRefTriangle2D.closedInterior` equals `1 / 2`. -/
@[simp]
theorem volume_real_stdRefTriangle2D_closedInterior :
    (volume : Measure TaylorHood.Vec2).real stdRefTriangle2D.closedInterior = 1 / 2 := by
  rw [Measure.real, volume_stdRefTriangle2D_closedInterior, ENNReal.toReal_ofReal (by norm_num)]

end StandardRefTriangle

/-! ### 2. Reference Affine Chart -/

section ReferenceChart

/-- Canonical affine equivalence `TaylorHood.Vec2 ≃ᵃ[ℝ] TaylorHood.Vec2` mapping
`stdRefTriangle2D` onto `T`. -/
noncomputable def triChart (T : Affine.Triangle ℝ TaylorHood.Vec2) :
    TaylorHood.Vec2 ≃ᵃ[ℝ] TaylorHood.Vec2 :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toAffineEquiv.trans
    (T.refAffineEquiv finrank_euclideanSpace_fin)

theorem triChart_def (T : Affine.Triangle ℝ TaylorHood.Vec2) :
    triChart T = (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toAffineEquiv.trans
      (T.refAffineEquiv finrank_euclideanSpace_fin) := by rfl

@[grind =]
theorem triChart_apply (T : Affine.Triangle ℝ TaylorHood.Vec2) (x : TaylorHood.Vec2) :
    triChart T x =
      T.points 2 + x 0 • (T.points 0 - T.points 2) + x 1 • (T.points 1 - T.points 2) := by
  rw [triChart_def, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv,
    Affine.Simplex.refAffineEquiv_apply, Fin.sum_univ_two, add_assoc]; rfl

/-- Barycentric expansion of `triChart T x`. -/
theorem triChart_apply_barycentric (T : Affine.Triangle ℝ TaylorHood.Vec2) (x : TaylorHood.Vec2) :
    triChart T x =
      x 0 • T.points 0 + x 1 • T.points 1 + (1 - x 0 - x 1) • T.points 2 := by
  rw [triChart_apply, smul_sub, smul_sub, sub_smul, sub_smul, one_smul]; abel

/-- `triChart T` maps each vertex of `stdRefTriangle2D` to the corresponding vertex of `T`. -/
@[simp]
theorem triChart_points (T : Affine.Triangle ℝ TaylorHood.Vec2) (k : Fin 3) :
    triChart T (stdRefTriangle2D.points k) = T.points k := by
  fin_cases k <;> simp [triChart_apply]

@[simp]
theorem triChart_symm_points (T : Affine.Triangle ℝ TaylorHood.Vec2) (k : Fin 3) :
    (triChart T).symm (T.points k) = stdRefTriangle2D.points k :=
  (triChart T).symm_apply_eq.mpr (triChart_points T k).symm

/-- Linear part of `triChart T` evaluated on `v : TaylorHood.Vec2`. -/
@[simp, grind =]
theorem triChart_linear_apply (T : Affine.Triangle ℝ TaylorHood.Vec2) (v : TaylorHood.Vec2) :
    (triChart T).linear v =
      v 0 • (T.points 0 - T.points 2) + v 1 • (T.points 1 - T.points 2) := by
  have h := (triChart T).map_vadd (0 : TaylorHood.Vec2) v
  rw [vadd_eq_add, add_zero, vadd_eq_add] at h
  have hlin : (triChart T).linear v = triChart T v - triChart T 0 := by rw [h]; abel
  rw [hlin, triChart_apply, show triChart T 0 = T.points 2 by simp [triChart_apply]]; abel

/-- `triChart` on `stdRefTriangle2D` is the identity affine equivalence. -/
@[simp]
theorem triChart_stdRefTriangle2D :
    triChart stdRefTriangle2D = AffineEquiv.refl ℝ TaylorHood.Vec2 := by
  ext x i
  fin_cases i <;> simp [triChart_apply]

/-- `triChart T` maps `stdRefTriangle2D.closedInterior` onto `T.closedInterior`. -/
@[simp]
theorem triChart_image_closedInterior (T : Affine.Triangle ℝ TaylorHood.Vec2) :
    triChart T '' stdRefTriangle2D.closedInterior = T.closedInterior := by
  rw [← stdRefTriangle2D.convexHull_eq_closedInterior, ← T.convexHull_eq_closedInterior]
  change (triChart T).toAffineMap '' convexHull ℝ (Set.range stdRefTriangle2D.points) =
    convexHull ℝ (Set.range T.points)
  rw [AffineMap.image_convexHull, ← Set.range_comp,
    show (triChart T).toAffineMap ∘ stdRefTriangle2D.points = T.points from
      funext (triChart_points T)]

/-- `triChart T` maps the open interior of `stdRefTriangle2D` onto `interior T.closedInterior`. -/
@[simp]
theorem triChart_image_interior (T : Affine.Triangle ℝ TaylorHood.Vec2) :
    triChart T '' interior stdRefTriangle2D.closedInterior = interior T.closedInterior := by
  let H : TaylorHood.Vec2 ≃ₜ TaylorHood.Vec2 := (triChart T).toContinuousAffineEquiv.toHomeomorph
  change H '' interior stdRefTriangle2D.closedInterior = interior T.closedInterior
  rw [H.image_interior]
  exact congrArg interior (triChart_image_closedInterior T)

end ReferenceChart

/-! ### 3. Planar Triangle Invariants, Determinant, and Inscribed Circle Bridges -/

section TriangleInvariants

/-- Unsigned Euclidean area `triArea T` coincides with `|TaylorHood.triSignedArea2D T|`. -/
theorem triArea_eq_abs_triSignedArea2D (T : Affine.Triangle ℝ TaylorHood.Vec2) :
    triArea T = |TaylorHood.triSignedArea2D T| := by
  rw [triArea_eq_abs_triSignedArea, show triSignedArea T = TaylorHood.triSignedArea2D T by
    rw [triSignedArea_eq_coords, TaylorHood.triSignedArea2D_def]; ring]

/-- Signed Jacobian determinant of `triChart T` equals `2 * TaylorHood.triSignedArea2D T`. -/
theorem det_triChart_linear (T : Affine.Triangle ℝ TaylorHood.Vec2) :
    LinearMap.det ((triChart T).linear : TaylorHood.Vec2 →ₗ[ℝ] TaylorHood.Vec2) =
      2 * TaylorHood.triSignedArea2D T := by
  let b : Module.Basis (Fin 2) ℝ TaylorHood.Vec2 :=
    stdRefTriangle2D.edgeBasis finrank_euclideanSpace_fin
  have hb0 : b 0 = TaylorHood.vec2 1 0 := by simp [b, Affine.Simplex.edgeBasis_apply]
  have hb1 : b 1 = TaylorHood.vec2 0 1 := by simp [b, Affine.Simplex.edgeBasis_apply]
  have hrepr : ∀ v : TaylorHood.Vec2, ∀ i : Fin 2, b.repr v i = v i := fun v i ↦ by
    have hv : v = v 0 • b 0 + v 1 • b 1 := by
      ext j; fin_cases j <;> simp [hb0, hb1]
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
    fin_cases i <;> simp
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, hrepr, LinearEquiv.coe_coe,
    show (triChart T).linear (b 0) = T.points 0 - T.points 2 by
      rw [hb0, triChart_linear_apply]; simp,
    show (triChart T).linear (b 1) = T.points 1 - T.points 2 by
      rw [hb1, triChart_linear_apply]; simp,
    TaylorHood.triSignedArea2D_def, PiLp.sub_apply]
  ring

/-- Absolute Jacobian determinant `|det (triChart T).linear|` equals `2 * triArea T`. -/
theorem abs_det_triChart_linear (T : Affine.Triangle ℝ TaylorHood.Vec2) :
    |LinearMap.det ((triChart T).linear : TaylorHood.Vec2 →ₗ[ℝ] TaylorHood.Vec2)| =
      2 * triArea T := by
  rw [det_triChart_linear, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    triArea_eq_abs_triSignedArea2D]

private lemma volume_real_image_affineEquiv (A : TaylorHood.Vec2 ≃ᵃ[ℝ] TaylorHood.Vec2)
    (s : Set TaylorHood.Vec2) :
    (volume : Measure TaylorHood.Vec2).real (A '' s) =
      |LinearMap.det (A.linear : TaylorHood.Vec2 →ₗ[ℝ] TaylorHood.Vec2)| *
        (volume : Measure TaylorHood.Vec2).real s := by
  have himg : A '' s = (fun y ↦ -(A 0) + y) ⁻¹'
      ((A.linear : TaylorHood.Vec2 →ₗ[ℝ] TaylorHood.Vec2) '' s) := by
    ext z; constructor
    · rintro ⟨u, hu, rfl⟩
      have hv := A.map_vadd (0 : TaylorHood.Vec2) u
      rw [vadd_eq_add, add_zero, vadd_eq_add] at hv
      exact ⟨u, hu, by change A.linear u = -(A 0) + A u; rw [hv]; abel⟩
    · rintro ⟨u, hu, hzu⟩
      have hv := A.map_vadd (0 : TaylorHood.Vec2) u
      rw [vadd_eq_add, add_zero, vadd_eq_add] at hv
      change A.linear u = -(A 0) + z at hzu
      exact ⟨u, hu, by rw [hv]; simpa [add_comm] using congrArg (A 0 + ·) hzu⟩
  rw [Measure.real, himg, measure_preimage_add, volume.addHaar_image_linearMap,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), Measure.real]

/-- The triangle area invariant `triArea T` equals `volume.real T.closedInterior`. -/
theorem triArea_eq_volume_real (T : Affine.Triangle ℝ TaylorHood.Vec2) :
    triArea T = (volume : Measure TaylorHood.Vec2).real T.closedInterior := by
  rw [← triChart_image_closedInterior T, volume_real_image_affineEquiv,
    abs_det_triChart_linear, volume_real_stdRefTriangle2D_closedInterior]
  ring

/-- Perimeter `∑ k : Fin 3, edgeLength T k` of a planar triangle `T`. -/
noncomputable def triPerimeter (T : Affine.Triangle ℝ TaylorHood.Vec2) : ℝ :=
  ∑ k : Fin 3, edgeLength T k

theorem triPerimeter_def (T : Affine.Triangle ℝ TaylorHood.Vec2) :
    triPerimeter T = ∑ k : Fin 3, edgeLength T k := by rfl

/-- Every nondegenerate triangle `T` has strictly positive perimeter. -/
theorem triPerimeter_pos (T : Affine.Triangle ℝ TaylorHood.Vec2) : 0 < triPerimeter T := by
  rw [triPerimeter_def, Fin.sum_univ_three]
  linarith [edgeLength_pos T 0, edgeLength_pos T 1, edgeLength_pos T 2]

/-- Every edge length `edgeLength T k` is bounded above by `Metric.diam T.closedInterior`. -/
theorem edgeLength_le_diam_closedInterior (T : Affine.Triangle ℝ TaylorHood.Vec2) (k : Fin 3) :
    edgeLength T k ≤ Metric.diam T.closedInterior := by
  rw [edgeLength_def, ← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem T.isCompact_closedInterior.isBounded
    (by rw [edgeEnd_def]; exact T.point_mem_closedInterior _)
    (by rw [edgeStart_def]; exact T.point_mem_closedInterior _)

/-- The metric diameter `Metric.diam T.closedInterior` coincides with the longest edge length
`max (edgeLength T 0) (max (edgeLength T 1) (edgeLength T 2))`. -/
theorem diam_closedInterior_eq_max_edgeLength (T : Affine.Triangle ℝ TaylorHood.Vec2) :
    Metric.diam T.closedInterior =
      max (edgeLength T 0) (max (edgeLength T 1) (edgeLength T 2)) := by
  let d := max (edgeLength T 0) (max (edgeLength T 1) (edgeLength T 2))
  have hd_pos : 0 < d := (edgeLength_pos T 0).trans_le (le_max_left _ _)
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le hd_pos.le fun x hx y hy ↦ ?_
    have h0 : dist (T.points 2) (T.points 1) ≤ d := by
      rw [← edgeEnd_zero, ← edgeStart_zero, dist_eq_norm, ← edgeLength_def]
      exact le_max_left _ _
    have h1 : dist (T.points 0) (T.points 2) ≤ d := by
      rw [← edgeEnd_one, ← edgeStart_one, dist_eq_norm, ← edgeLength_def]
      exact (le_max_left _ _).trans (le_max_right _ _)
    have h2 : dist (T.points 1) (T.points 0) ≤ d := by
      rw [← edgeEnd_two, ← edgeStart_two, dist_eq_norm, ← edgeLength_def]
      exact (le_max_right _ _).trans (le_max_right _ _)
    have hdpt : ∀ i j : Fin 3, dist (T.points i) (T.points j) ≤ d := fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        first | (rw [dist_self]; exact hd_pos.le) | exact h0 | exact h1 | exact h2 |
          (rw [dist_comm]; first | exact h0 | exact h1 | exact h2)
    have hvtx : ∀ i : Fin 3, ∀ z ∈ T.closedInterior, dist (T.points i) z ≤ d := by
      intro i z hz
      have hsub : Set.range T.points ⊆ Metric.closedBall (T.points i) d := by
        rintro _ ⟨j, rfl⟩; exact Metric.mem_closedBall.mpr (by rw [dist_comm]; exact hdpt i j)
      have hz' := convexHull_min hsub (convex_closedBall (T.points i) d)
        (T.convexHull_eq_closedInterior.symm ▸ hz)
      rwa [Metric.mem_closedBall, dist_comm] at hz'
    have hsub_y : Set.range T.points ⊆ Metric.closedBall y d := by
      rintro _ ⟨i, rfl⟩; exact hvtx i y hy
    exact Metric.mem_closedBall.mp <| convexHull_min hsub_y
      (convex_closedBall y d) (T.convexHull_eq_closedInterior.symm ▸ hx)
  · exact max_le (edgeLength_le_diam_closedInterior T 0)
      (max_le (edgeLength_le_diam_closedInterior T 1) (edgeLength_le_diam_closedInterior T 2))

private lemma edgeLength_lt_add (T : Affine.Triangle ℝ TaylorHood.Vec2) (k : Fin 3) :
    edgeLength T k < edgeLength T (k + 1) + edgeLength T (k + 2) := by
  let e : Fin 3 → TaylorHood.Vec2 := fun j ↦ edgeEnd T j - edgeStart T j
  let u := e (k + 1)
  let v := e (k + 2)
  have huv : u + v = -e k := by
    fin_cases k <;> simp [u, v, e]
  have hdet_gen : ∀ j : Fin 3,
      e (j + 1) 0 * e (j + 2) 1 - e (j + 1) 1 * e (j + 2) 0 =
        2 * TaylorHood.triSignedArea2D T := by
    intro j; fin_cases j
    · change e 1 0 * e 2 1 - e 1 1 * e 2 0 = _
      simp [e, TaylorHood.triSignedArea2D_def]; ring
    · change e 2 0 * e 0 1 - e 2 1 * e 0 0 = _
      simp [e, TaylorHood.triSignedArea2D_def]; ring
    · change e 0 0 * e 1 1 - e 0 1 * e 1 0 = _
      simp [e, TaylorHood.triSignedArea2D_def]; ring
  have hdet_ne : u 0 * v 1 - u 1 * v 0 ≠ 0 := by
    rw [hdet_gen k]; intro h
    have h0 : TaylorHood.triSignedArea2D T = 0 := by linarith
    have hpos := triArea_pos T
    rw [triArea_eq_abs_triSignedArea2D, h0, abs_zero] at hpos; exact lt_irrefl 0 hpos
  have hlag : ‖u‖ ^ 2 * ‖v‖ ^ 2 - (⟪u, v⟫_ℝ) ^ 2 = (u 0 * v 1 - u 1 * v 0) ^ 2 := by
    rw [TaylorHood.norm_sq_eq_coord_sum, TaylorHood.norm_sq_eq_coord_sum,
      TaylorHood.inner_eq_coord_sum]; ring
  have hinner_sq : (⟪u, v⟫_ℝ) ^ 2 < (‖u‖ * ‖v‖) ^ 2 := by
    nlinarith [sq_pos_of_ne_zero hdet_ne, mul_pow ‖u‖ ‖v‖ 2]
  have hinner_lt : ⟪u, v⟫_ℝ < ‖u‖ * ‖v‖ := by
    by_contra hge; push Not at hge
    linarith [pow_le_pow_left₀ (mul_nonneg (norm_nonneg u) (norm_nonneg v)) hge 2]
  have hsq_lt : (edgeLength T k) ^ 2 < (edgeLength T (k + 1) + edgeLength T (k + 2)) ^ 2 := by
    calc (edgeLength T k) ^ 2
        = ‖u + v‖ ^ 2 := by rw [huv, edgeLength_def, norm_neg]
      _ = ‖u‖ ^ 2 + 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := norm_add_sq_real u v
      _ < ‖u‖ ^ 2 + 2 * (‖u‖ * ‖v‖) + ‖v‖ ^ 2 := by linarith
      _ = (edgeLength T (k + 1) + edgeLength T (k + 2)) ^ 2 := by
          simp only [edgeLength_def, e, u, v]; ring
  nlinarith [edgeLength_pos T k, edgeLength_pos T (k + 1), edgeLength_pos T (k + 2)]

/-- Strict triangle inequality on perimeter: `2 * Metric.diam T.closedInterior < triPerimeter T`.
-/
theorem two_mul_diam_closedInterior_lt_triPerimeter (T : Affine.Triangle ℝ TaylorHood.Vec2) :
    2 * Metric.diam T.closedInterior < triPerimeter T := by
  have hcyc : ∀ k : Fin 3,
      triPerimeter T = edgeLength T k + edgeLength T (k + 1) + edgeLength T (k + 2) := fun k ↦ by
    fin_cases k <;> simp [triPerimeter_def, Fin.sum_univ_three] <;> ring
  have hlt : ∀ k : Fin 3, edgeLength T k < triPerimeter T / 2 := fun k ↦ by
    linarith [hcyc k, edgeLength_lt_add T k]
  rw [diam_closedInterior_eq_max_edgeLength]
  linarith [max_lt (hlt 0) (max_lt (hlt 1) (hlt 2))]

/-- Upper bound `triPerimeter T ≤ 3 * Metric.diam T.closedInterior`. -/
theorem triPerimeter_le_three_mul_diam_closedInterior (T : Affine.Triangle ℝ TaylorHood.Vec2) :
    triPerimeter T ≤ 3 * Metric.diam T.closedInterior := by
  rw [triPerimeter_def, Fin.sum_univ_three]
  linarith [edgeLength_le_diam_closedInterior T 0, edgeLength_le_diam_closedInterior T 1,
    edgeLength_le_diam_closedInterior T 2]

private lemma norm_affineGrad_barycentricCoord (T : Affine.Triangle ℝ TaylorHood.Vec2)
    (i : Fin 3) :
    ‖affineGrad (barycentricCoord T i)‖ = edgeLength T i / (2 * triArea T) := by
  rw [affineGrad_barycentricCoord_eq, norm_smul, norm_neg, Real.norm_of_nonneg
      (div_pos (edgeLength_pos T i) (mul_pos zero_lt_two (triArea_pos T))).le,
    norm_edgeOutwardNormal, mul_one]

/-- Exact formula `2 * simplexInradius T = 4 * triArea T / triPerimeter T` linking `SimplicialTrace`
inradius with planar triangle area and perimeter. -/
theorem two_mul_simplexInradius_eq (T : Affine.Triangle ℝ TaylorHood.Vec2) :
    2 * simplexInradius T = 4 * triArea T / triPerimeter T := by
  have hsum : ∑ i : Fin 3, ‖affineGrad (barycentricCoord T i)‖ =
      triPerimeter T / (2 * triArea T) := by
    simp_rw [norm_affineGrad_barycentricCoord, ← Finset.sum_div, ← triPerimeter_def]
  rw [simplexInradius_def, hsum, inv_div]
  have hA : triArea T ≠ 0 := triArea_ne_zero T
  have hP : triPerimeter T ≠ 0 := (triPerimeter_pos T).ne'
  field_simp [hA, hP]; ring

/-- Explicit edge-length-weighted vertex sum formula for `SimplicialTrace.simplexIncenter T`. -/
theorem simplexIncenter_eq_sum_edgeLength_div_triPerimeter
    (T : Affine.Triangle ℝ TaylorHood.Vec2) :
    simplexIncenter T = ∑ k : Fin 3, (edgeLength T k / triPerimeter T) • T.points k := by
  have hA : triArea T ≠ 0 := triArea_ne_zero T
  have hP : triPerimeter T ≠ 0 := (triPerimeter_pos T).ne'
  have hr : simplexInradius T = 2 * triArea T / triPerimeter T := by
    rw [show simplexInradius T = (2 * simplexInradius T) / 2 by ring,
      two_mul_simplexInradius_eq T]; ring
  have hw_eq : ∀ i : Fin 3,
      simplexInradius T * ‖affineGrad (barycentricCoord T i)‖ = edgeLength T i / triPerimeter T :=
    fun i ↦ by
      rw [hr, norm_affineGrad_barycentricCoord]
      field_simp [hA, hP]
  have hsum : ∑ i : Fin 3, (edgeLength T i / triPerimeter T) = 1 := by
    rw [← Finset.sum_div, ← triPerimeter_def, div_self hP]
  rw [simplexIncenter_def]
  simp_rw [hw_eq]
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum]

end TriangleInvariants

/-! ### 4. Concrete Witnesses on `stdRefTriangle2D` -/

section Witnesses

private lemma edgeLength_stdRefTriangle2D (k : Fin 3) :
    edgeLength stdRefTriangle2D k = if k = 2 then Real.sqrt 2 else 1 := by
  fin_cases k
  · have hsq : edgeLength stdRefTriangle2D 0 ^ 2 = 1 := by
      simp [edgeLength_def, TaylorHood.norm_vec2_sq]
    have hpos := edgeLength_pos stdRefTriangle2D 0
    change edgeLength stdRefTriangle2D 0 = 1; nlinarith
  · have hsq : edgeLength stdRefTriangle2D 1 ^ 2 = 1 := by
      simp [edgeLength_def, TaylorHood.norm_vec2_sq]
    have hpos := edgeLength_pos stdRefTriangle2D 1
    change edgeLength stdRefTriangle2D 1 = 1; nlinarith
  · have hsq : edgeLength stdRefTriangle2D 2 ^ 2 = 2 := by
      simp [edgeLength_def, TaylorHood.norm_vec2_sq]; norm_num
    have hpos := edgeLength_pos stdRefTriangle2D 2
    have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    change edgeLength stdRefTriangle2D 2 = Real.sqrt 2; nlinarith

/-- Area of the canonical reference triangle `stdRefTriangle2D` is `1 / 2`. -/
@[simp]
theorem triArea_stdRefTriangle2D : triArea stdRefTriangle2D = 1 / 2 := by
  rw [triArea_eq_volume_real, volume_real_stdRefTriangle2D_closedInterior]

/-- Metric diameter of `stdRefTriangle2D.closedInterior` is `√2`. -/
@[simp]
theorem diam_closedInterior_stdRefTriangle2D :
    Metric.diam stdRefTriangle2D.closedInterior = Real.sqrt 2 := by
  rw [diam_closedInterior_eq_max_edgeLength, edgeLength_stdRefTriangle2D 0,
    edgeLength_stdRefTriangle2D 1, edgeLength_stdRefTriangle2D 2]
  simp [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)]

/-- Perimeter of the canonical reference triangle `stdRefTriangle2D` is `2 + √2`. -/
@[simp]
theorem triPerimeter_stdRefTriangle2D : triPerimeter stdRefTriangle2D = 2 + Real.sqrt 2 := by
  rw [triPerimeter_def, Fin.sum_univ_three, edgeLength_stdRefTriangle2D 0,
    edgeLength_stdRefTriangle2D 1, edgeLength_stdRefTriangle2D 2]
  simp; ring

/-- Inscribed-circle radius `simplexInradius stdRefTriangle2D` equals `1 / (2 + √2)`. -/
@[simp]
theorem simplexInradius_stdRefTriangle2D :
    simplexInradius stdRefTriangle2D = 1 / (2 + Real.sqrt 2) := by
  have h := two_mul_simplexInradius_eq stdRefTriangle2D
  rw [triArea_stdRefTriangle2D, triPerimeter_stdRefTriangle2D] at h
  rw [show simplexInradius stdRefTriangle2D = (2 * simplexInradius stdRefTriangle2D) / 2 by ring,
    h]
  ring

end Witnesses

/-! ### 5. Shape-Regularity Determinant and Inverse-Jacobian Bounds -/

section ShapeRegularity

private noncomputable def rot90Vec2 (v : TaylorHood.Vec2) : TaylorHood.Vec2 :=
  TaylorHood.vec2 (-v 1) (v 0)

private lemma norm_rot90Vec2 (v : TaylorHood.Vec2) : ‖rot90Vec2 v‖ = ‖v‖ := by
  have hsq : ‖rot90Vec2 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [rot90Vec2, TaylorHood.norm_vec2_sq, TaylorHood.norm_sq_eq_coord_sum]; ring
  nlinarith [norm_nonneg (rot90Vec2 v), norm_nonneg v]

/-- Shape-regularity determinant lower bound:
`(2 * simplexInradius T) * Metric.diam T.closedInterior ≤ |det B_T|`. -/
theorem two_mul_simplexInradius_mul_diam_le_abs_det (T : Affine.Triangle ℝ TaylorHood.Vec2) :
    (2 * simplexInradius T) * Metric.diam T.closedInterior ≤
      |LinearMap.det ((triChart T).linear : TaylorHood.Vec2 →ₗ[ℝ] TaylorHood.Vec2)| := by
  rw [abs_det_triChart_linear, two_mul_simplexInradius_eq]
  have hP := triPerimeter_pos T
  have hA := triArea_pos T
  have hlt := two_mul_diam_closedInterior_lt_triPerimeter T
  calc 4 * triArea T / triPerimeter T * Metric.diam T.closedInterior
      = 2 * triArea T * (2 * Metric.diam T.closedInterior) / triPerimeter T := by ring
    _ ≤ 2 * triArea T * triPerimeter T / triPerimeter T :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlt.le (mul_nonneg zero_le_two hA.le)) hP.le
    _ = 2 * triArea T := by field_simp [hP.ne']

/-- Shape-regularity determinant upper bound: `|det B_T| ≤ (Metric.diam T.closedInterior) ^ 2`. -/
theorem abs_det_le_diam_sq (T : Affine.Triangle ℝ TaylorHood.Vec2) :
    |LinearMap.det ((triChart T).linear : TaylorHood.Vec2 →ₗ[ℝ] TaylorHood.Vec2)| ≤
      (Metric.diam T.closedInterior) ^ 2 := by
  let u := edgeEnd T 1 - edgeStart T 1
  let v := -(edgeEnd T 0 - edgeStart T 0)
  have hdet : LinearMap.det ((triChart T).linear : TaylorHood.Vec2 →ₗ[ℝ] TaylorHood.Vec2) =
      ⟪rot90Vec2 u, v⟫_ℝ := by
    rw [det_triChart_linear, TaylorHood.triSignedArea2D_def, TaylorHood.inner_eq_coord_sum]
    simp only [u, v, rot90Vec2, edgeEnd_one, edgeStart_one, edgeEnd_zero, edgeStart_zero,
      TaylorHood.vec2_zero, TaylorHood.vec2_one, PiLp.neg_apply, PiLp.sub_apply]
    ring
  rw [hdet]
  calc |⟪rot90Vec2 u, v⟫_ℝ|
      ≤ ‖rot90Vec2 u‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ = edgeLength T 1 * edgeLength T 0 := by
        rw [norm_rot90Vec2, norm_neg, edgeLength_def, edgeLength_def]
    _ ≤ Metric.diam T.closedInterior * Metric.diam T.closedInterior :=
        mul_le_mul (edgeLength_le_diam_closedInterior T 1) (edgeLength_le_diam_closedInterior T 0)
          (edgeLength_pos T 0).le (diam_closedInterior_pos T).le
    _ = (Metric.diam T.closedInterior) ^ 2 := (sq _).symm

/-- Ciarlet inverse-Jacobian operator norm bound:
`‖B_T⁻¹‖ ≤ √2 / (2 * simplexInradius T)`. -/
theorem opNorm_triChart_symm_le (T : Affine.Triangle ℝ TaylorHood.Vec2) :
    ‖(triChart T).toContinuousAffineEquiv.symm.toContinuousAffineMap.contLinear‖ ≤
      Real.sqrt 2 / (2 * simplexInradius T) := by
  let L : TaylorHood.Vec2 →L[ℝ] TaylorHood.Vec2 :=
    (triChart T).toContinuousAffineEquiv.symm.toContinuousAffineMap.contLinear
  have hr_pos : 0 < simplexInradius T := simplexInradius_pos T
  have hrho : 0 < 2 * simplexInradius T := mul_pos zero_lt_two hr_pos
  refine ContinuousLinearMap.opNorm_le_bound L (div_nonneg (Real.sqrt_nonneg 2) hrho.le)
    fun v ↦ ?_
  by_cases hv : v = 0
  · subst hv; simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let r : ℝ := simplexInradius T
    let w : TaylorHood.Vec2 := (r / ‖v‖) • v
    have hw_norm : ‖w‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr_pos.le hv_pos.le),
        div_mul_cancel₀ _ hv_pos.ne']
    have hmem_std : ∀ z : TaylorHood.Vec2, ‖z‖ = r →
        (triChart T).symm (simplexIncenter T + z) ∈ stdRefTriangle2D.closedInterior :=
      fun z hz ↦ by
        have hx : simplexIncenter T + z ∈ T.closedInterior := by
          refine closedBall_simplexIncenter_subset_closedInterior T ?_
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hz]
        rw [← triChart_image_closedInterior T] at hx
        obtain ⟨u, hu, hu_eq⟩ := hx
        rwa [← hu_eq, AffineEquiv.symm_apply_apply]
    have hu_pos := hmem_std w hw_norm
    have hu_neg : (triChart T).symm (simplexIncenter T - w) ∈ stdRefTriangle2D.closedInterior := by
      simpa [sub_eq_add_neg] using hmem_std (-w) (by rw [norm_neg, hw_norm])
    have hdiff : (triChart T).symm (simplexIncenter T + w) -
          (triChart T).symm (simplexIncenter T - w) = (2 : ℝ) • L w := by
      have hlin : ∀ z : TaylorHood.Vec2, L z = (triChart T).symm.toAffineMap.linear z := fun _ ↦ rfl
      rw [hlin, ← map_smul, ← vsub_eq_sub]
      change (triChart T).symm.toAffineMap (simplexIncenter T + w) -ᵥ
          (triChart T).symm.toAffineMap (simplexIncenter T - w) =
        (triChart T).symm.toAffineMap.linear ((2 : ℝ) • w)
      rw [← AffineMap.linear_apply_vsub, vsub_eq_sub]
      congr 1; rw [two_smul]; abel
    have hbound_w : 2 * ‖L w‖ ≤ Real.sqrt 2 := by
      have hdist := Metric.dist_le_diam_of_mem isCompact_stdRefTriangle2D_closedInterior.isBounded
        hu_pos hu_neg
      rw [diam_closedInterior_stdRefTriangle2D, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hdist
      exact hdist
    have hLw : ‖L w‖ = (r / ‖v‖) * ‖L v‖ := by
      rw [show w = (r / ‖v‖) • v from rfl, map_smul, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hr_pos.le hv_pos.le)]
    have hbound_v : (2 * r / ‖v‖) * ‖L v‖ ≤ Real.sqrt 2 := by
      have hscale : 2 * ‖L w‖ = (2 * r / ‖v‖) * ‖L v‖ := by rw [hLw]; ring
      linarith
    calc ‖L v‖
        = (‖v‖ / (2 * r)) * ((2 * r / ‖v‖) * ‖L v‖) := by
            dsimp only [r]; field_simp [hv_pos.ne', hr_pos.ne']
      _ ≤ (‖v‖ / (2 * r)) * Real.sqrt 2 :=
          mul_le_mul_of_nonneg_left hbound_v (div_pos hv_pos hrho).le
      _ = Real.sqrt 2 / (2 * simplexInradius T) * ‖v‖ := by simp only [r]; ring

/-- Quasi-uniformity of a nonempty planar triangle family `mesh` with parameter `η₁`:
`0 < η₁` and `η₁ * simplexMeshDiam mesh ≤ Metric.diam K.closedInterior` for every `K ∈ mesh`. -/
@[expose]
def IsQuasiUniformMesh2D (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2))
    (_hne : mesh.Nonempty) (η₁ : ℝ) : Prop :=
  0 < η₁ ∧ ∀ K ∈ mesh, η₁ * simplexMeshDiam mesh ≤ Metric.diam K.closedInterior

@[simp, grind =]
theorem isQuasiUniformMesh2D_iff {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    (hne : mesh.Nonempty) {η₁ : ℝ} :
    IsQuasiUniformMesh2D mesh hne η₁ ↔
      0 < η₁ ∧ ∀ K ∈ mesh, η₁ * simplexMeshDiam mesh ≤ Metric.diam K.closedInterior := Iff.rfl

/-- Under `IsQuasiUniformMesh2D mesh hne η₁`, one necessarily has `η₁ ≤ 1`. -/
theorem IsQuasiUniformMesh2D.le_one {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    {hne : mesh.Nonempty} {η₁ : ℝ} (hqu : IsQuasiUniformMesh2D mesh hne η₁) : η₁ ≤ 1 := by
  obtain ⟨K, hK⟩ := id hne
  have hle : η₁ * simplexMeshDiam mesh ≤ 1 * simplexMeshDiam mesh := by
    rw [one_mul]
    exact (hqu.2 K hK).trans (le_simplexMeshDiam hK)
  exact le_of_mul_le_mul_right hle (simplexMeshDiam_pos hne)

/-- Ciarlet shape-regularity of a planar triangle family `mesh` with inscribed-diameter ratio `η₂`:
`0 < η₂` and `η₂ ≤ (2 * simplexInradius K) / Metric.diam K.closedInterior` for every `K ∈ mesh`.
-/
@[expose]
def IsShapeRegularMesh2D (mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)) (η₂ : ℝ) : Prop :=
  0 < η₂ ∧ ∀ K ∈ mesh, η₂ ≤ (2 * simplexInradius K) / Metric.diam K.closedInterior

@[simp, grind =]
theorem isShapeRegularMesh2D_iff {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)} {η₂ : ℝ} :
    IsShapeRegularMesh2D mesh η₂ ↔
      0 < η₂ ∧ ∀ K ∈ mesh, η₂ ≤ (2 * simplexInradius K) / Metric.diam K.closedInterior :=
  Iff.rfl

/-- Equivalent multiplicative form `η₂ * Metric.diam K.closedInterior ≤ 2 * simplexInradius K` of
shape-regularity. -/
theorem IsShapeRegularMesh2D.mul_diam_le {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)}
    {η₂ : ℝ} (hsr : IsShapeRegularMesh2D mesh η₂) {K : Affine.Triangle ℝ TaylorHood.Vec2}
    (hK : K ∈ mesh) : η₂ * Metric.diam K.closedInterior ≤ 2 * simplexInradius K :=
  (le_div_iff₀ (diam_closedInterior_pos K)).mp (hsr.2 K hK)

/-- Equivalence between `IsShapeRegularMesh2D mesh η₂` and elementwise
`SimplicialTrace.IsShapeRegularSimplex K (2 / η₂)`. -/
theorem isShapeRegularMesh2D_iff_isShapeRegularSimplex
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)} {η₂ : ℝ} :
    IsShapeRegularMesh2D mesh η₂ ↔ 0 < η₂ ∧ ∀ K ∈ mesh, IsShapeRegularSimplex K (2 / η₂) := by
  rw [isShapeRegularMesh2D_iff]
  refine and_congr_right fun hη₂ ↦ forall₂_congr fun K _ ↦ ?_
  rw [isShapeRegularSimplex_iff, le_div_iff₀ (diam_closedInterior_pos K), div_mul_eq_mul_div,
    le_div_iff₀ hη₂]
  constructor <;> intro h <;> linarith

/-- Any 2D `IsConformingMesh Ω mesh σ Q` from `ConformingMesh.Basic` is `Q⁻¹`-quasi-uniform. -/
theorem IsConformingMesh.isQuasiUniformMesh2D {Ω : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) :
    IsQuasiUniformMesh2D mesh hmesh.nonempty Q⁻¹ := by
  have hQ : 0 < Q := hmesh.Q_pos
  refine ⟨inv_pos.mpr hQ, fun K hK ↦ ?_⟩
  rw [inv_mul_le_iff₀ hQ]
  exact hmesh.simplexMeshDiam_le_mul_diam hK

/-- Any 2D `IsConformingMesh Ω mesh σ Q` from `ConformingMesh.Basic` is `(2 / σ)`-shape-regular.
-/
theorem IsConformingMesh.isShapeRegularMesh2D {Ω : Set TaylorHood.Vec2}
    {mesh : Finset (Affine.Triangle ℝ TaylorHood.Vec2)} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) :
    IsShapeRegularMesh2D mesh (2 / σ) := by
  have hσ : 0 < σ := by linarith [hmesh.two_le_σ]
  rw [isShapeRegularMesh2D_iff_isShapeRegularSimplex]
  refine ⟨div_pos zero_lt_two hσ, fun K hK ↦ ?_⟩
  rw [show 2 / (2 / σ) = σ by field_simp [hσ.ne']]
  exact hmesh.isShapeRegularSimplex hK

end ShapeRegularity

end FiniteElement

end
