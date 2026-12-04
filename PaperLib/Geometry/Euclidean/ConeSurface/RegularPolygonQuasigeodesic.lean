module

public import PaperLib.Geometry.Euclidean.ConeSurface.DoublyCoveredQuasigeodesic

import PaperLib.Geometry.Euclidean.UnitCirclePolygon
import PaperLib.Geometry.EuclideanConeSurface.CosphericalSubgonQuasigeodesic
import PaperLib.Geometry.EuclideanConeSurface.DoubleChordQuasigeodesic
import PaperLib.Geometry.EuclideanConeSurface.PlanarDoubleSphere
import PaperLib.Geometry.EuclideanConeSurface.PlanarPolytopePolygon

/-!
# Regular Polygon Doubles: Quasigeodesic Sharpness and Three-Curve Realizations

This module provides unconditional constructive realizations of closed quasigeodesics and sharpness
for Pogorelov's regularity threshold on metric doubles of regular planar polygons under standard
Lean axioms.

## Main results

- `PaperLib.Geometry.Euclidean.isEmpty_doublyCoveredQuasigeodesic_pentagon_double`: on the metric
  double `P` of the regular pentagon (`P.vertices.card = 5`, `0 < P.surfaceArea`), every point
  satisfies `π < P.coneAngle p`, so `DoublyCoveredQuasigeodesic P` is empty.
- `PaperLib.Geometry.Euclidean.exists_three_closedQuasigeodesics_equilateral_double`: on the metric
  double `P` of the equilateral triangle (`P.vertices.card = 3`, `0 < P.surfaceArea`), there exist
  at least three `ClosedQuasigeodesic P`s with pairwise distinct carriers (the $3$-vertex boundary
  Jordan curve, an altitude double-chord Jordan curve, and a $1$-edge doubly-covered edge).

## References

- A. V. Pogorelov, *Mat. Sb. (N.S.)* 25(67) (1949), 275--306.
- A. V. Pogorelov, *Extrinsic Geometry of Convex Surfaces*, Transl. Math. Monogr., vol. 35,
  American Mathematical Society, 1973, Ch. II, §5.
- A. D. Alexandrov and V. A. Zalgaller, *Intrinsic Geometry of Surfaces*, Transl. Math. Monogr.,
  vol. 15, American Mathematical Society, 1967, Ch. II.
- D. Burago, Y. Burago, and S. Ivanov, *A Course in Metric Geometry*, Grad. Stud. Math., vol. 33,
  American Mathematical Society, 2001.
-/

public section

open Set Metric Topology BigOperators PolyhedralSurface
open scoped MeasureTheory RealInnerProductSpace EuclideanGeometry

namespace PaperLib.Geometry.Euclidean

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma planeToComplexL2_cospherical (m : ℕ) (j : Fin m) :
    EuclideanGeometry.planeToComplexL2
        (PaperLib.Polygon.ofUnitCircleAngles (PlanarBodyDouble.cosphericalSubgonAngles m m) j) =
      Complex.exp (((PlanarBodyDouble.cosphericalSubgonAngles m m j : ℝ) : ℂ) * Complex.I) := by
  apply Complex.ext
  · simp [EuclideanGeometry.planeToComplexL2_re, PaperLib.Polygon.ofUnitCircleAngles_apply,
      Complex.exp_ofReal_mul_I_re]
  · simp [EuclideanGeometry.planeToComplexL2_im, PaperLib.Polygon.ofUnitCircleAngles_apply,
      Complex.exp_ofReal_mul_I_im]

private lemma cospherical_diag_exp_next {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    let φ := PlanarBodyDouble.cosphericalSubgonAngles m m
    Complex.exp (((φ (finRotate m i) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((φ i + 2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I) := by
  intro φ
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc := Fin.coe_finRotate_eq_ite i
  split_ifs at hc with hlast
  · have hrot : finRotate m i = ⟨0, by omega⟩ := Fin.ext hc
    rw [hrot]
    have h0 : φ ⟨0, by omega⟩ = 0 := by
      dsimp [φ]
      rw [PlanarBodyDouble.cosphericalSubgonAngles_of_lt _ (by omega)]
      simp
    have hnext : φ i + 2 * Real.pi / (m : ℝ) = 2 * Real.pi := by
      dsimp [φ]
      rw [PlanarBodyDouble.cosphericalSubgonAngles_of_lt i i.2]
      have hi1 : (i.1 : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hlast
      calc 2 * Real.pi * (i.1 : ℝ) / (m : ℝ) + 2 * Real.pi / (m : ℝ)
        _ = 2 * Real.pi * ((i.1 : ℝ) + 1) / (m : ℝ) := by ring
        _ = 2 * Real.pi * (m : ℝ) / (m : ℝ) := by rw [hi1]
        _ = 2 * Real.pi := mul_div_cancel_right₀ (2 * Real.pi) hm_ne
    rw [h0, hnext]
    simp [Complex.exp_two_pi_mul_I]
  · have hnext : φ (finRotate m i) = φ i + 2 * Real.pi / (m : ℝ) := by
      dsimp [φ]
      rw [PlanarBodyDouble.cosphericalSubgonAngles_of_lt _ (finRotate m i).2,
        PlanarBodyDouble.cosphericalSubgonAngles_of_lt i i.2, hc, Nat.cast_add, Nat.cast_one]
      ring
    rw [hnext]

private lemma cospherical_diag_exp_prev {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    let φ := PlanarBodyDouble.cosphericalSubgonAngles m m
    Complex.exp (((φ ((finRotate m).symm i) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((φ i - 2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I) := by
  intro φ
  set k : Fin m := (finRotate m).symm i
  have hnext := cospherical_diag_exp_next hm k
  dsimp [φ] at hnext
  rw [Equiv.apply_symm_apply] at hnext
  have hmul := congrArg (· * Complex.exp (((-(2 * Real.pi / (m : ℝ)) : ℝ) : ℂ) * Complex.I)) hnext
  rw [← Complex.exp_add, ← Complex.exp_add] at hmul
  have hl : (((φ i : ℝ) : ℂ) * Complex.I +
      ((-(2 * Real.pi / (m : ℝ)) : ℝ) : ℂ) * Complex.I) =
      (((φ i - 2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  have hr : (((φ k + 2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I +
      ((-(2 * Real.pi / (m : ℝ)) : ℝ) : ℂ) * Complex.I) =
      (((φ k : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hl, hr] at hmul
  exact hmul.symm

private lemma exp_sub_two_step_mul_I (x y : ℝ) :
    Complex.exp (((x + 2 * y : ℝ) : ℂ) * Complex.I) - Complex.exp ((x : ℂ) * Complex.I) =
      (2 * Real.sin y : ℝ) • Complex.exp (((x + y + Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
  have hc1 := Real.cos_add (x + y) y
  have hc2 := Real.cos_sub (x + y) y
  have hs1 := Real.sin_add (x + y) y
  have hs2 := Real.sin_sub (x + y) y
  rw [show (x + y) + y = x + 2 * y by ring] at hc1 hs1
  rw [show (x + y) - y = x by ring] at hc2 hs2
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Real.cos_add_pi_div_two]
    rw [hc1, hc2]; ring
  · simp only [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Real.sin_add_pi_div_two]
    rw [hs1, hs2]; ring

private lemma exp_sub_neg_two_step_mul_I (x y : ℝ) :
    Complex.exp (((x - 2 * y : ℝ) : ℂ) * Complex.I) - Complex.exp ((x : ℂ) * Complex.I) =
      (2 * Real.sin y : ℝ) •
        Complex.exp (((x - y + 3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
  have hc1 := Real.cos_sub (x - y) y
  have hc2 := Real.cos_add (x - y) y
  have hs1 := Real.sin_sub (x - y) y
  have hs2 := Real.sin_add (x - y) y
  rw [show (x - y) - y = x - 2 * y by ring] at hc1 hs1
  rw [show (x - y) + y = x by ring] at hc2 hs2
  have hpi : x - y + 3 * Real.pi / 2 = (x - y + Real.pi / 2) + Real.pi := by ring
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hpi, Real.cos_add_pi, Real.cos_add_pi_div_two, hc1, hc2]; ring
  · simp only [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [hpi, Real.sin_add_pi, Real.sin_add_pi_div_two, hs1, hs2]; ring

private lemma interiorAngle_regularPolygon {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    let poly := PaperLib.Polygon.ofUnitCircleAngles (PlanarBodyDouble.cosphericalSubgonAngles m m)
    (poly.map EuclideanGeometry.planeToComplexL2).interiorAngle i =
      Real.pi - 2 * Real.pi / (m : ℝ) := by
  intro poly
  let φ := PlanarBodyDouble.cosphericalSubgonAngles m m
  let d : ℝ := Real.pi / (m : ℝ)
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hd_pos : 0 < d := div_pos Real.pi_pos (by linarith)
  have hd_lt_pi : d < Real.pi := by
    have : d ≤ Real.pi / 3 := div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hm3
    linarith [Real.pi_pos]
  have hsin_pos : 0 < 2 * Real.sin d :=
    mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi hd_pos hd_lt_pi)
  have h2d : 2 * d = 2 * Real.pi / (m : ℝ) := by dsimp [d]; ring
  have hout : (poly.map EuclideanGeometry.planeToComplexL2).outVec i =
      (2 * Real.sin d : ℝ) • Complex.exp (((φ i + d + Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [Polygon.outVec_def, Polygon.map_apply, Polygon.map_apply, ← map_sub, map_sub,
      planeToComplexL2_cospherical, planeToComplexL2_cospherical,
      cospherical_diag_exp_next hm i, ← h2d, exp_sub_two_step_mul_I]
  have hin : (poly.map EuclideanGeometry.planeToComplexL2).inVec i =
      (2 * Real.sin d : ℝ) •
        Complex.exp (((φ i - d + 3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [Polygon.inVec_def, Polygon.map_apply, Polygon.map_apply, ← map_sub, map_sub,
      planeToComplexL2_cospherical, planeToComplexL2_cospherical,
      cospherical_diag_exp_prev hm i, ← h2d, exp_sub_neg_two_step_mul_I]
  rw [Polygon.interiorAngle_def, hout, hin, Polygon.ccwAngle_smul hsin_pos hsin_pos]
  set u : ℂ := Complex.exp (((φ i + d + Real.pi / 2 : ℝ) : ℂ) * Complex.I)
  have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
  have hrel : Complex.exp (((φ i - d + 3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
      (1 : ℝ) • (u * Complex.exp (((Real.pi - 2 * d : ℝ) : ℂ) * Complex.I)) := by
    rw [one_smul, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hdiff_nn : 0 ≤ Real.pi - 2 * d := by
    have : 2 * d ≤ 2 * Real.pi / 3 := by
      have : d ≤ Real.pi / 3 := div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hm3
      linarith
    linarith [Real.pi_pos]
  have hdiff_lt : Real.pi - 2 * d < 2 * Real.pi := by linarith [Real.pi_pos]
  rw [hrel, Polygon.ccwAngle_smul_mul_exp hu_ne one_pos hdiff_nn hdiff_lt, h2d]

private lemma regularPolygon_isStrictlyPosConvex {m : ℕ} (hm : 3 ≤ m) :
    (PaperLib.Polygon.ofUnitCircleAngles
      (PlanarBodyDouble.cosphericalSubgonAngles m m)).IsStrictlyPosConvex
      EuclideanGeometry.stdPlaneOrientation :=
  PaperLib.Polygon.isStrictlyPosConvex_ofUnitCircleAngles hm
    (PlanarBodyDouble.strictMono_cosphericalSubgonAngles hm le_rfl) fun i j ↦ by
      have hi := PlanarBodyDouble.cosphericalSubgonAngles_mem_Ico_two_pi hm le_rfl i
      have hj := PlanarBodyDouble.cosphericalSubgonAngles_mem_Ico_two_pi hm le_rfl j
      linarith

private lemma surfaceArea_pos_of_isometryEquiv
    (K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    [Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))]
    (hint : (interior (K₂ : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    {P : ConvexPolyhedralSphere.{0}} (f : PlanarBodyDouble K₂ ≃ᵢ P) :
    0 < P.surfaceArea := by
  let _ : MetricSpace (PlanarBodyDouble K₂) := PlanarBodyDouble.instMetricSpace K₂
  let _ : MeasurableSpace (PlanarBodyDouble K₂) := borel (PlanarBodyDouble K₂)
  let _ : BorelSpace (PlanarBodyDouble K₂) := ⟨rfl⟩
  rw [ConvexPolyhedralSphere.surfaceArea_def]
  have hmp := f.measurePreserving_euclideanHausdorffMeasure 2
  have hpre := hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet
  rw [Set.preimage_univ] at hpre
  rw [← hpre]
  let hi := isometry_frontierToBody K₂
  have hK₂_eq : μHE[2] (Set.univ : Set (K₂ : Set E2)) =
      MeasureTheory.volume (K₂ : Set E2) := by
    have himg := (isometry_subtype_coe
      (s := (K₂ : Set E2))).euclideanHausdorffMeasure_image (d := 2) Set.univ
    rw [Set.image_univ, Subtype.range_coe, EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2]
      at himg
    exact himg.symm
  have hinl_eq : μHE[2] (Set.range (PaperLib.Metric.MetricGlue.inl hi hi)) =
      MeasureTheory.volume (K₂ : Set E2) := by
    rw [← Set.image_univ,
      (PaperLib.Metric.MetricGlue.isometry_inl hi hi).euclideanHausdorffMeasure_image (d :=
        2) Set.univ,
      hK₂_eq]
  have hinr_eq : μHE[2] (Set.range (PaperLib.Metric.MetricGlue.inr hi hi)) =
      MeasureTheory.volume (K₂ : Set E2) := by
    rw [← Set.image_univ,
      (PaperLib.Metric.MetricGlue.isometry_inr hi hi).euclideanHausdorffMeasure_image (d :=
        2) Set.univ,
      hK₂_eq]
  have hpos_vol : 0 < MeasureTheory.volume (K₂ : Set E2) :=
    (isOpen_interior.measure_pos MeasureTheory.volume hint).trans_le
      (MeasureTheory.measure_mono interior_subset)
  have hpos_univ : 0 < μHE[2] (Set.univ : Set (PlanarBodyDouble K₂)) := by
    calc 0 < MeasureTheory.volume (K₂ : Set E2) := hpos_vol
      _ = μHE[2] (Set.range (PaperLib.Metric.MetricGlue.inl hi hi)) := hinl_eq.symm
      _ ≤ μHE[2] (Set.univ : Set (PlanarBodyDouble K₂)) :=
          MeasureTheory.measure_mono (Set.subset_univ _)
  have huniv_cov : (Set.univ : Set (PlanarBodyDouble K₂)) =
      Set.range (PaperLib.Metric.MetricGlue.inl hi hi) ∪
        Set.range (PaperLib.Metric.MetricGlue.inr hi hi) := by
    ext p
    simp only [Set.mem_univ, Set.mem_union, Set.mem_range, true_iff]
    induction p using PaperLib.Metric.MetricGlue.ind with
    | hl x => exact Or.inl ⟨x, rfl⟩
    | hr y => exact Or.inr ⟨y, rfl⟩
  have hlt_top : μHE[2] (Set.univ : Set (PlanarBodyDouble K₂)) < ⊤ := by
    rw [huniv_cov]
    refine (MeasureTheory.measure_union_le _ _).trans_lt ?_
    rw [hinl_eq, hinr_eq]
    exact ENNReal.add_lt_top.mpr ⟨K₂.isCompact.measure_lt_top, K₂.isCompact.measure_lt_top⟩
  exact ENNReal.toReal_pos hpos_univ.ne' hlt_top.ne

/-- **Sharpness of Pogorelov's regularity threshold**: on the metric double `P` of the regular
pentagon (`P.vertices.card = 5`), every point satisfies `π < P.coneAngle p` (in particular, each
vertex has cone angle `6π / 5 > π`), so `DoublyCoveredQuasigeodesic P` is strictly empty and only
non-degenerate Jordan `SimpleClosedQuasigeodesic`s can occur. -/
theorem isEmpty_doublyCoveredQuasigeodesic_pentagon_double :
    ∃ P : ConvexPolyhedralSphere.{0},
      P.vertices.card = 5 ∧
      0 < P.surfaceArea ∧
      (∀ p : P, Real.pi < P.coneAngle p) ∧
      IsEmpty (DoublyCoveredQuasigeodesic P) := by
  let poly5 := PaperLib.Polygon.ofUnitCircleAngles (PlanarBodyDouble.cosphericalSubgonAngles 5 5)
  have hconv5 : poly5.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation :=
    regularPolygon_isStrictlyPosConvex (by decide)
  let K₅ := hconv5.hullConvexBody
  have : Nonempty (frontier (K₅ : Set E2)) := K₅.frontier_nonempty.to_subtype
  have hhull5 : poly5.hull ℝ = (K₅ : Set E2) := hconv5.coe_hullConvexBody.symm
  have hint5 : (interior (K₅ : Set E2)).Nonempty := by
    rw [← hhull5]
    exact ⟨_, hconv5.centroid_mem_interior_hull⟩
  obtain ⟨P, f, _, hcard_ext⟩ := PlanarBodyDouble.exists_convexPolyhedralSphere K₅
    hconv5.isPolytope_hullConvexBody hint5
  have hcard5 : P.vertices.card = 5 := by
    rw [hcard_ext]
    have hext : (K₅ : Set E2).extremePoints ℝ = Set.range poly5 := by
      rw [← hhull5, hconv5.extremePoints_hull]; rfl
    rw [hext, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image,
      Set.ncard_coe_finset, Finset.card_image_of_injective _ hconv5.injective,
      Finset.card_univ, Fintype.card_fin]
  have hgt_pi : ∀ p : P, Real.pi < P.coneAngle p := by
    intro p
    let hi5 := isometry_frontierToBody K₅
    by_cases hp : ∃ i : Fin 5, f.symm p =
        PaperLib.Metric.MetricGlue.inl hi5 hi5 ⟨poly5 i, hhull5 ▸ Polygon.apply_mem_hull ℝ poly5 i⟩
    · obtain ⟨i, hi_eq⟩ := hp
      have hp_eq : p = f (PaperLib.Metric.MetricGlue.inl hi5 hi5
          ⟨poly5 i, hhull5 ▸ Polygon.apply_mem_hull ℝ poly5 i⟩) := by
        rw [← hi_eq, f.apply_symm_apply]
      rw [hp_eq, PlanarBodyDouble.coneAngle_of_isometryEquiv_vertex K₅ hconv5 hhull5 f i,
        interiorAngle_regularPolygon (by decide) i]
      linarith [Real.pi_pos]
    · push Not at hp
      have hca : P.coneAngle (f (f.symm p)) = 2 * Real.pi :=
        PlanarBodyDouble.coneAngle_of_isometryEquiv_nonvertex K₅ hconv5 hhull5 f (f.symm p) hp
      rw [f.apply_symm_apply] at hca
      rw [hca]
      linarith [Real.pi_pos]
  refine ⟨P, hcard5, surfaceArea_pos_of_isometryEquiv K₅ hint5 f, hgt_pi, ?_⟩
  exact DoublyCoveredQuasigeodesic.isEmpty_of_atMostOne_coneAngle_le_pi
    fun v₁ _ _ _ hv₁ _ ↦ absurd hv₁ (not_le.mpr (hgt_pi v₁))

/-- **Three-quasigeodesic realization on the equilateral triangle double**: the metric double `P` of
the equilateral triangle (`P.vertices.card = 3`, `0 < P.surfaceArea`) carries at least three
pairwise distinct `ClosedQuasigeodesic P`s: the $3$-vertex boundary Jordan curve (`Q₁`), an
altitude double-chord Jordan curve (`Q₂`), and a $1$-edge doubly-covered edge (`Q₃`). -/
theorem exists_three_closedQuasigeodesics_equilateral_double :
    ∃ (P : ConvexPolyhedralSphere.{0}) (Q₁ Q₂ Q₃ : ClosedQuasigeodesic P),
      P.vertices.card = 3 ∧
      0 < P.surfaceArea ∧
      Q₁.carrier ≠ Q₂.carrier ∧
      Q₁.carrier ≠ Q₃.carrier ∧
      Q₂.carrier ≠ Q₃.carrier := by
  classical
  let poly3 := PaperLib.Polygon.ofUnitCircleAngles (PlanarBodyDouble.cosphericalSubgonAngles 3 3)
  have hconv3 : poly3.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation :=
    regularPolygon_isStrictlyPosConvex le_rfl
  let K₃ := hconv3.hullConvexBody
  have : Nonempty (frontier (K₃ : Set E2)) := K₃.frontier_nonempty.to_subtype
  have hhull3 : poly3.hull ℝ = (K₃ : Set E2) := hconv3.coe_hullConvexBody.symm
  have hint3 : (interior (K₃ : Set E2)).Nonempty := by
    rw [← hhull3]
    exact ⟨_, hconv3.centroid_mem_interior_hull⟩
  obtain ⟨P, f, hverts, hcard_ext⟩ := PlanarBodyDouble.exists_convexPolyhedralSphere K₃
    hconv3.isPolytope_hullConvexBody hint3
  let hi := isometry_frontierToBody K₃
  have hcard3 : P.vertices.card = 3 := by
    rw [hcard_ext]
    have hext : (K₃ : Set E2).extremePoints ℝ = Set.range poly3 := by
      rw [← hhull3, hconv3.extremePoints_hull]; rfl
    rw [hext, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image,
      Set.ncard_coe_finset, Finset.card_image_of_injective _ hconv3.injective,
      Finset.card_univ, Fintype.card_fin]
  -- Explicit coordinates of the three vertices of the equilateral triangle.
  have hp0_coord : poly3 0 = WithLp.toLp 2 ![1, 0] := by
    ext i; fin_cases i
    · rw [PaperLib.Polygon.ofUnitCircleAngles_apply]
      change Real.cos (PlanarBodyDouble.cosphericalSubgonAngles 3 3 0) = 1
      rw [PlanarBodyDouble.cosphericalSubgonAngles_of_lt _ (by decide)]; simp
    · rw [PaperLib.Polygon.ofUnitCircleAngles_apply]
      change Real.sin (PlanarBodyDouble.cosphericalSubgonAngles 3 3 0) = 0
      rw [PlanarBodyDouble.cosphericalSubgonAngles_of_lt _ (by decide)]; simp
  have hp1_coord : poly3 1 = WithLp.toLp 2 ![(-1 / 2 : ℝ), Real.sqrt 3 / 2] := by
    have hang : PlanarBodyDouble.cosphericalSubgonAngles 3 3 1 = Real.pi - Real.pi / 3 := by
      rw [PlanarBodyDouble.cosphericalSubgonAngles_of_lt _ (by decide)]; simp; ring
    ext i; fin_cases i
    · rw [PaperLib.Polygon.ofUnitCircleAngles_apply]
      change Real.cos (PlanarBodyDouble.cosphericalSubgonAngles 3 3 1) = -1 / 2
      rw [hang, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
    · rw [PaperLib.Polygon.ofUnitCircleAngles_apply]
      change Real.sin (PlanarBodyDouble.cosphericalSubgonAngles 3 3 1) = Real.sqrt 3 / 2
      rw [hang, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hp2_coord : poly3 2 = WithLp.toLp 2 ![(-1 / 2 : ℝ), -(Real.sqrt 3 / 2)] := by
    have hang : PlanarBodyDouble.cosphericalSubgonAngles 3 3 2 = Real.pi / 3 + Real.pi := by
      rw [PlanarBodyDouble.cosphericalSubgonAngles_of_lt _ (by decide)]; simp; ring
    ext i; fin_cases i
    · rw [PaperLib.Polygon.ofUnitCircleAngles_apply]
      change Real.cos (PlanarBodyDouble.cosphericalSubgonAngles 3 3 2) = -1 / 2
      rw [hang, Real.cos_add_pi, Real.cos_pi_div_three]; ring
    · rw [PaperLib.Polygon.ofUnitCircleAngles_apply]
      change Real.sin (PlanarBodyDouble.cosphericalSubgonAngles 3 3 2) = -(Real.sqrt 3 / 2)
      rw [hang, Real.sin_add_pi, Real.sin_pi_div_three]
  -- 1. First quasigeodesic `Q₁`: 3-vertex boundary Jordan curve.
  obtain ⟨S₁, hS₁_car, _⟩ :=
    PlanarBodyDouble.exists_cosphericalSubgon_quasigeodesic le_rfl le_rfl hconv3 f hverts
  -- 2. Second quasigeodesic `Q₂`: altitude chord from `(1, 0)` to midpoint `(-1/2, 0)`.
  let v₀ : (K₃ : Set E2) := ⟨poly3 0, hhull3 ▸ Polygon.apply_mem_hull ℝ poly3 0⟩
  let v₁ : (K₃ : Set E2) := ⟨poly3 1, hhull3 ▸ Polygon.apply_mem_hull ℝ poly3 1⟩
  let mid : (K₃ : Set E2) :=
    ⟨(1 / 2 : ℝ) • poly3 1 + (1 / 2 : ℝ) • poly3 2,
      K₃.convex (hhull3 ▸ Polygon.apply_mem_hull ℝ poly3 1)
        (hhull3 ▸ Polygon.apply_mem_hull ℝ poly3 2)
        (by norm_num) (by norm_num) (by norm_num)⟩
  have hmid_coord : mid.1 = WithLp.toLp 2 ![(-1 / 2 : ℝ), 0] := by
    ext i; fin_cases i
    · change (1 / 2 : ℝ) * (poly3 1) 0 + (1 / 2 : ℝ) * (poly3 2) 0 = -1 / 2
      rw [hp1_coord, hp2_coord]; simp; ring
    · change (1 / 2 : ℝ) * (poly3 1) 1 + (1 / 2 : ℝ) * (poly3 2) 1 = 0
      rw [hp1_coord, hp2_coord]; simp
  have hv₀_fr : v₀.1 ∈ frontier (K₃ : Set E2) :=
    Eq.mp (congrArg (fun S : Set E2 ↦ v₀.1 ∈ frontier S) hhull3)
      (hconv3.mem_frontier_hull_iff_vertex_or_openEdge.mpr (Or.inl ⟨0, rfl⟩))
  have hmid_fr : mid.1 ∈ frontier (K₃ : Set E2) := by
    have hmid_hull : mid.1 ∈ frontier (poly3.hull ℝ) := by
      rw [hconv3.mem_frontier_hull_iff_vertex_or_openEdge]
      right
      refine ⟨1, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      have hrot1 : finRotate 3 1 = 2 := by decide
      rw [hrot1]
    exact Eq.mp (congrArg (fun S : Set E2 ↦ mid.1 ∈ frontier S) hhull3) hmid_hull
  have hv₀_ne_mid : v₀ ≠ mid := fun h ↦ by
    have h0 := congrArg (fun x : (K₃ : Set E2) ↦ x.1 0) h
    change (poly3 0) 0 = mid.1 0 at h0
    rw [hp0_coord, hmid_coord] at h0
    simp at h0
    norm_num at h0
  have hopen_alt : openSegment ℝ v₀.1 mid.1 ⊆ interior (K₃ : Set E2) := by
    rintro x ⟨a, b, ha, hb, hab, rfl⟩
    have hx_hull : a • v₀.1 + b • mid.1 ∈ interior (poly3.hull ℝ) := by
      rw [hconv3.interior_hull_eq_iInter_openEdgeHalfPlane, Set.mem_iInter]
      intro j
      rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub,
        EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
      have hx0 : a * (v₀.1).ofLp 0 + b * (mid.1).ofLp 0 = a - b / 2 := by
        change a * (poly3 0) 0 + b * mid.1 0 = a - b / 2
        rw [hp0_coord, hmid_coord]; simp; ring
      have hx1 : a * (v₀.1).ofLp 1 + b * (mid.1).ofLp 1 = 0 := by
        change a * (poly3 0) 1 + b * mid.1 1 = 0
        rw [hp0_coord, hmid_coord]; simp
      have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      fin_cases j <;> dsimp
      · have hrot : finRotate 3 0 = 1 := by decide
        rw [hrot, hp0_coord, hp1_coord, hx0, hx1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hval : ((-1 / 2 - 1) * (0 - 0) - (Real.sqrt 3 / 2 - 0) * (a - b / 2 - 1)) =
            3 * Real.sqrt 3 / 4 * b := by rw [show a = 1 - b by linarith]; ring
        rw [hval]
        positivity
      · have hrot : finRotate 3 1 = 2 := by decide
        rw [hrot, hp1_coord, hp2_coord, hx0, hx1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hval : ((-1 / 2 - -1 / 2) * (0 - Real.sqrt 3 / 2) -
            (-(Real.sqrt 3 / 2) - Real.sqrt 3 / 2) * (a - b / 2 - -1 / 2)) =
            3 * Real.sqrt 3 / 2 * a := by rw [show b = 1 - a by linarith]; ring
        rw [hval]
        positivity
      · have hrot : finRotate 3 2 = 0 := by decide
        rw [hrot, hp2_coord, hp0_coord, hx0, hx1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hval : ((1 - -1 / 2) * (0 - -(Real.sqrt 3 / 2)) -
            (0 - -(Real.sqrt 3 / 2)) * (a - b / 2 - -1 / 2)) =
            3 * Real.sqrt 3 / 4 * b := by rw [show a = 1 - b by linarith]; ring
        rw [hval]
        positivity
    exact Eq.mp (congrArg (fun S : Set E2 ↦ a • v₀.1 + b • mid.1 ∈ interior S) hhull3) hx_hull
  have hK₃_x0_bounds : ∀ x ∈ (K₃ : Set E2), -1 / 2 ≤ x 0 ∧ x 0 ≤ 1 := by
    intro x hx
    rw [← hhull3, Polygon.hull_def, Polygon.vertexSet_def] at hx
    have hsub : Set.range poly3 ⊆ {y : E2 | -1 / 2 ≤ y 0 ∧ y 0 ≤ 1} := by
      rintro _ ⟨j, rfl⟩
      fin_cases j <;> dsimp
      · rw [hp0_coord]; simp; norm_num
      · rw [hp1_coord]; simp; norm_num
      · rw [hp2_coord]; simp; norm_num
    have hconv_band : Convex ℝ {y : E2 | -1 / 2 ≤ y 0 ∧ y 0 ≤ 1} := by
      intro x hx y hy a b ha hb hab
      change -1 / 2 ≤ a * x 0 + b * y 0 ∧ a * x 0 + b * y 0 ≤ 1
      constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
    exact convexHull_min hsub hconv_band hx
  have hsupp_v₀ : ∀ x ∈ (K₃ : Set E2), ⟪x - v₀.1, v₀.1 - mid.1⟫ ≤ 0 := by
    intro x hx
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    have hx_le := (hK₃_x0_bounds x hx).2
    dsimp [v₀]
    rw [hp0_coord, hmid_coord]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero,
      zero_mul, add_zero]
    linarith
  have hsupp_mid : ∀ x ∈ (K₃ : Set E2), ⟪x - mid.1, mid.1 - v₀.1⟫ ≤ 0 := by
    intro x hx
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    have hx_ge := (hK₃_x0_bounds x hx).1
    dsimp [v₀]
    rw [hp0_coord, hmid_coord]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero,
      zero_mul, add_zero]
    linarith
  obtain ⟨S₂, hS₂_car, _, _, _, _⟩ :=
    PlanarBodyDouble.exists_doubleChord_quasigeodesic K₃ hconv3.isPolytope_hullConvexBody
      hint3 f hverts v₀ mid hv₀_fr hmid_fr hv₀_ne_mid hopen_alt hsupp_v₀ hsupp_mid
  -- 3. Third quasigeodesic `Q₃`: doubly-covered edge `[poly3 0, poly3 1]`.
  have hθ_le : ∀ j : Fin 3,
      (poly3.map EuclideanGeometry.planeToComplexL2).interiorAngle j ≤ Real.pi / 2 := by
    intro j
    rw [interiorAngle_regularPolygon le_rfl j]
    linarith [Real.pi_pos]
  obtain ⟨S₃, _, hS₃_trace⟩ :=
    exists_edge_doublyCoveredQuasigeodesic K₃ hconv3 hhull3 f 0
      (hθ_le 0) (hθ_le (finRotate 3 0))
  have hS₃_eq : S₃.trace =
      f '' PaperLib.Metric.MetricGlue.liftBodySetLeft hi (segment ℝ v₀.1 v₁.1) := by
    have hrot0 : finRotate 3 0 = 1 := by decide
    simpa [v₀, v₁, hrot0] using hS₃_trace
  let Q₁ : ClosedQuasigeodesic P := .jordan S₁
  let Q₂ : ClosedQuasigeodesic P := .jordan S₂
  let Q₃ : ClosedQuasigeodesic P := .doublyCovered S₃
  -- 4. Distinctness of `Q₁`, `Q₂`, and `Q₃`.
  have h0_int : (0 : E2) ∈ interior (K₃ : Set E2) :=
    hopen_alt ⟨1 / 3, 2 / 3, by norm_num, by norm_num, by norm_num, by
      ext i; fin_cases i
      · change (1 / 3 : ℝ) * (poly3 0) 0 + (2 / 3 : ℝ) * mid.1 0 = 0
        rw [hp0_coord, hmid_coord]; simp; ring
      · change (1 / 3 : ℝ) * (poly3 0) 1 + (2 / 3 : ℝ) * mid.1 1 = 0
        rw [hp0_coord, hmid_coord]; simp⟩
  let z₀ : P := f (PaperLib.Metric.MetricGlue.inl hi hi ⟨0, interior_subset h0_int⟩)
  have hz₀_Q₂ : z₀ ∈ Q₂.carrier := by
    rw [ClosedQuasigeodesic.carrier_jordan, hS₂_car]
    refine ⟨PaperLib.Metric.MetricGlue.inl hi hi ⟨0, interior_subset h0_int⟩, Or.inl ?_, rfl⟩
    exact (PaperLib.Metric.MetricGlue.mem_liftBodySetLeft_iff hi).mpr ⟨⟨0, interior_subset h0_int⟩,
      ⟨1 / 3, 2 / 3, by norm_num, by norm_num, by norm_num, by
        ext i; fin_cases i
        · change (1 / 3 : ℝ) * (poly3 0) 0 + (2 / 3 : ℝ) * mid.1 0 = 0
          rw [hp0_coord, hmid_coord]; simp; ring
        · change (1 / 3 : ℝ) * (poly3 0) 1 + (2 / 3 : ℝ) * mid.1 1 = 0
          rw [hp0_coord, hmid_coord]; simp⟩, rfl⟩
  have hz₀_nQ₁ : z₀ ∉ Q₁.carrier := by
    rw [ClosedQuasigeodesic.carrier_jordan, hS₁_car]
    rintro ⟨w, hw, heq⟩
    have hw_eq : w = PaperLib.Metric.MetricGlue.inl hi hi ⟨0, interior_subset h0_int⟩ :=
      f.injective heq
    rw [hw_eq] at hw
    obtain ⟨x, hx_bdry, heq2⟩ := (PaperLib.Metric.MetricGlue.mem_liftBodySetLeft_iff hi).mp hw
    have hx0 : x.1 = 0 :=
      congrArg Subtype.val ((PaperLib.Metric.MetricGlue.isometry_inl hi hi).injective heq2)
    have hfr : (0 : E2) ∈ frontier (K₃ : Set E2) := by
      rw [← hhull3, hconv3.frontier_hull_eq_boundary, ← hx0]; exact hx_bdry
    exact hfr.2 h0_int
  have hz₀_nQ₃ : z₀ ∉ Q₃.carrier := by
    rw [ClosedQuasigeodesic.carrier_doublyCovered, hS₃_eq]
    rintro ⟨w, hw, heq⟩
    have hw_eq : w = PaperLib.Metric.MetricGlue.inl hi hi ⟨0, interior_subset h0_int⟩ :=
      f.injective heq
    rw [hw_eq] at hw
    obtain ⟨x, hx_seg, heq2⟩ := (PaperLib.Metric.MetricGlue.mem_liftBodySetLeft_iff hi).mp hw
    have hx0 : x.1 = 0 :=
      congrArg Subtype.val ((PaperLib.Metric.MetricGlue.isometry_inl hi hi).injective heq2)
    have hbdry : (0 : E2) ∈ poly3.boundary ℝ := by
      rw [Polygon.mem_boundary_iff]
      rcases hx_seg with ⟨a, b, ha, hb, hab, hcomb⟩
      refine ⟨0, b, ⟨hb, by linarith⟩, ?_⟩
      have hrot0 : finRotate 3 0 = 1 := by decide
      rw [Polygon.edgePath, hrot0, AffineMap.lineMap_apply_module,
        show 1 - b = a by linarith, ← hx0]
      exact hcomb
    have hfr : (0 : E2) ∈ frontier (K₃ : Set E2) := by
      rw [← hhull3, hconv3.frontier_hull_eq_boundary]; exact hbdry
    exact hfr.2 h0_int
  let z₂ : P := f (PaperLib.Metric.MetricGlue.inl hi hi ⟨poly3 2,
    hhull3 ▸ Polygon.apply_mem_hull ℝ poly3 2⟩)
  have hz₂_Q₁ : z₂ ∈ Q₁.carrier := by
    rw [ClosedQuasigeodesic.carrier_jordan, hS₁_car]
    refine ⟨PaperLib.Metric.MetricGlue.inl hi hi ⟨poly3 2,
      hhull3 ▸ Polygon.apply_mem_hull ℝ poly3 2⟩,
      ?_, rfl⟩
    exact (PaperLib.Metric.MetricGlue.mem_liftBodySetLeft_iff hi).mpr
      ⟨⟨poly3 2, hhull3 ▸ Polygon.apply_mem_hull ℝ poly3 2⟩,
        poly3.vertexSet_subset_boundary ℝ (poly3.apply_mem_vertexSet 2), rfl⟩
  have hz₂_nQ₃ : z₂ ∉ Q₃.carrier := by
    rw [ClosedQuasigeodesic.carrier_doublyCovered, hS₃_eq]
    rintro ⟨w, hw, heq⟩
    have hw_eq : w =
        PaperLib.Metric.MetricGlue.inl hi hi ⟨poly3 2, hhull3 ▸ Polygon.apply_mem_hull ℝ poly3 2⟩ :=
      f.injective heq
    rw [hw_eq] at hw
    obtain ⟨x, hx_seg, heq2⟩ := (PaperLib.Metric.MetricGlue.mem_liftBodySetLeft_iff hi).mp hw
    have hx2 : x.1 = poly3 2 :=
      congrArg Subtype.val ((PaperLib.Metric.MetricGlue.isometry_inl hi hi).injective heq2)
    rw [hx2] at hx_seg
    have hpos : 0 < EuclideanGeometry.stdPlaneOrientation.areaForm (poly3.edgeVec 0)
        (poly3 2 -ᵥ poly3 0) := by
      have h := (Polygon.isStrictlyPosConvex_iff.mp hconv3).2 0 2 (by decide) (by decide)
      rwa [Polygon.mem_openEdgeHalfPlane_iff] at h
    rcases hx_seg with ⟨a, b, _, _, hab, hcomb⟩
    have hrot0 : finRotate 3 0 = 1 := by decide
    rw [Polygon.edgeVec_def, hrot0, vsub_eq_sub, vsub_eq_sub, ← hcomb,
      show a • v₀.1 + b • v₁.1 - poly3 0 = b • (poly3 1 - poly3 0) by
        have ha : a = 1 - b := by linarith
        rw [ha, sub_smul, one_smul, smul_sub]; dsimp [v₀, v₁]; abel,
      map_smul, EuclideanGeometry.stdPlaneOrientation.areaForm_apply_self, smul_zero] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨P, Q₁, Q₂, Q₃, hcard3, surfaceArea_pos_of_isometryEquiv K₃ hint3 f,
    fun h ↦ hz₀_nQ₁ (h ▸ hz₀_Q₂),
    fun h ↦ hz₂_nQ₃ (h ▸ hz₂_Q₁),
    fun h ↦ hz₀_nQ₃ (h ▸ hz₀_Q₂)⟩

end PaperLib.Geometry.Euclidean
