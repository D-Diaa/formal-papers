module

public import PaperLib.Geometry.Sphere.Cap
public import PaperLib.Geometry.Sphere.CapMeasure
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Function.AreaFormula.Basic

/-!
# Lambert Cylindrical Equal-Area Projection: Bijection and Area Preservation

This module establishes the Lambert cylindrical equal-area bijection between the half-open unit
square `lambertSquare = [0, 1) × (0, 1)` in `EuclideanSpace ℝ (Fin 2)` and the doubly punctured
unit 2-sphere `puncturedUnitSphere = {x ∈ S² | |x₂| < 1}` in `EuclideanSpace ℝ (Fin 3)`, computes
its Jacobian `4π`, and proves area preservation against `TauCeti.Probability.uniformSphereMeasure`.

## Main declarations

- `Geometry.Sphere.lambertSquare`, `Geometry.Sphere.puncturedUnitSphere`,
  `Geometry.Sphere.lambertNorthPole`, `Geometry.Sphere.lambertSouthPole`: domains and poles.
- `Geometry.Sphere.lambertMapRaw`, `Geometry.Sphere.lambertMap`, `Geometry.Sphere.lambertAngle`,
  `Geometry.Sphere.lambertInvRaw`, `Geometry.Sphere.lambertEquiv`: forward/inverse Lambert maps,
  measurability, and bijection `lambertSquare ≃ puncturedUnitSphere`.
- `Geometry.Sphere.lambertMapRawFDeriv`, `Geometry.Sphere.hasFDerivAt_lambertMapRaw`,
  `Geometry.Sphere.normDet_fderiv_lambertMapRaw`: explicit Fréchet derivative and Jacobian `4π`.
- `Geometry.Sphere.uniformSphereMeasure_image_lambertMap`,
  `Geometry.Sphere.measurePreserving_lambertMap`,
  `Geometry.Sphere.volume_lambertSquare_inter_preimage_closedSphericalCap`,
  `Geometry.Sphere.volume_lambertSquare_inter_preimage_openSphericalCap`: area preservation.
-/

@[expose] public section

noncomputable section

open MeasureTheory Measure Metric Set Real
open scoped ENNReal RealInnerProductSpace Matrix

namespace Geometry.Sphere

/-! ### 1. Domains, Lambert Maps, and Bijection -/

/-- The half-open unit square `[0, 1) × (0, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
def lambertSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Ico (0 : ℝ) 1 ∧ p 1 ∈ Ioo (0 : ℝ) 1}

theorem lambertSquare_def :
    lambertSquare = {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Ico (0 : ℝ) 1 ∧ p 1 ∈ Ioo (0 : ℝ) 1} :=
  rfl

@[grind =]
theorem mem_lambertSquare_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ lambertSquare ↔ p 0 ∈ Ico (0 : ℝ) 1 ∧ p 1 ∈ Ioo (0 : ℝ) 1 := Iff.rfl

theorem measurableSet_lambertSquare : MeasurableSet lambertSquare :=
  (measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable).inter
    (measurableSet_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable)

@[simp]
theorem volume_lambertSquare : volume lambertSquare = 1 := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun p ↦ MeasurableEquiv.finTwoArrow p.ofLp
  have hf : MeasurePreserving f volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hpre : lambertSquare = f ⁻¹' (Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
    ext p; simp [lambertSquare_def, f]
  rw [hpre, hf.measure_preimage (measurableSet_Ico.prod measurableSet_Ioo).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_one, one_mul]

/-- The north pole `(0, 0, 1)` on `S² ⊆ EuclideanSpace ℝ (Fin 3)`. -/
def lambertNorthPole : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨WithLp.toLp 2 ![0, 0, 1], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]⟩

theorem lambertNorthPole_def :
    (lambertNorthPole : EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 ![0, 0, 1] := rfl

/-- The south pole `(0, 0, -1)` on `S² ⊆ EuclideanSpace ℝ (Fin 3)`. -/
def lambertSouthPole : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨WithLp.toLp 2 ![0, 0, -1], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]⟩

theorem lambertSouthPole_def :
    (lambertSouthPole : EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 ![0, 0, -1] := rfl

/-- The doubly punctured unit `2`-sphere `{x ∈ S² | |x₂| < 1}` avoiding the poles. -/
def puncturedUnitSphere : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {x | |(x : EuclideanSpace ℝ (Fin 3)) 2| < 1}

theorem puncturedUnitSphere_def :
    puncturedUnitSphere = {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      |(x : EuclideanSpace ℝ (Fin 3)) 2| < 1} := rfl

@[grind =]
theorem mem_puncturedUnitSphere_iff {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    x ∈ puncturedUnitSphere ↔ |(x : EuclideanSpace ℝ (Fin 3)) 2| < 1 := Iff.rfl

theorem isOpen_puncturedUnitSphere : IsOpen puncturedUnitSphere :=
  isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp continuous_subtype_val).abs
    continuous_const

theorem measurableSet_puncturedUnitSphere : MeasurableSet puncturedUnitSphere :=
  isOpen_puncturedUnitSphere.measurableSet

private lemma sphere_fin3_coord_sq_sum (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
      (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
  have hn : ‖(x : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [norm_eq_of_mem_sphere x, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
  simpa [Real.norm_eq_abs, sq_abs] using hn

theorem compl_puncturedUnitSphere :
    puncturedUnitSphereᶜ = {lambertNorthPole, lambertSouthPole} := by
  ext x
  simp only [mem_compl_iff, mem_puncturedUnitSphere_iff, not_lt, mem_insert_iff,
    mem_singleton_iff, Subtype.ext_iff, lambertNorthPole_def, lambertSouthPole_def]
  have hsum := sphere_fin3_coord_sq_sum x
  constructor
  · intro hge
    have hge2 : 1 ≤ |(x : EuclideanSpace ℝ (Fin 3)) 2| ^ 2 := by nlinarith
    have h2sq : (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
      nlinarith [sq_abs ((x : EuclideanSpace ℝ (Fin 3)) 2),
        sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 0),
        sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 1)]
    have h0 : (x : EuclideanSpace ℝ (Fin 3)) 0 = 0 := sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 0),
        sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 1)])
    have h1 : (x : EuclideanSpace ℝ (Fin 3)) 1 = 0 := sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 0),
        sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 1)])
    have h01 : (x : EuclideanSpace ℝ (Fin 3)) 0 = 0 ∧ (x : EuclideanSpace ℝ (Fin 3)) 1 = 0 :=
      ⟨h0, h1⟩
    rcases sq_eq_one_iff.mp h2sq with h2 | h2
    · exact Or.inl (by ext i; fin_cases i <;> simp [h01.1, h01.2, h2])
    · exact Or.inr (by ext i; fin_cases i <;> simp [h01.1, h01.2, h2])
  · rintro (h | h) <;> rw [h] <;> simp

@[simp]
theorem uniformSphereMeasure_puncturedUnitSphere :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
      puncturedUnitSphere = 1 := by
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hcompl : TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
      puncturedUnitSphereᶜ = 0 := by
    rw [compl_puncturedUnitSphere, ← Set.singleton_union]
    refine le_zero_iff.mp ((measure_union_le _ _).trans ?_)
    rw [TauCeti.Probability.uniformSphereMeasure_singleton hd lambertNorthPole,
      TauCeti.Probability.uniformSphereMeasure_singleton hd lambertSouthPole, add_zero]
  rw [measure_compl measurableSet_puncturedUnitSphere
    (measure_ne_top (TauCeti.Probability.uniformSphereMeasure _) _), measure_univ] at hcompl
  exact le_antisymm ((measure_mono (subset_univ _)).trans_eq measure_univ)
    (tsub_eq_zero_iff_le.mp hcompl)

/-- Raw Lambert equal-area parametrization sending `(x, y) ∈ ℝ²` to
`(2 √(y - y²) cos(2π x), 2 √(y - y²) sin(2π x), 1 - 2y) ∈ ℝ³`. -/
def lambertMapRaw (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![2 * Real.sqrt (p 1 - p 1 ^ 2) * Real.cos (2 * Real.pi * p 0),
      2 * Real.sqrt (p 1 - p 1 ^ 2) * Real.sin (2 * Real.pi * p 0),
      1 - 2 * p 1]

theorem lambertMapRaw_def (p : EuclideanSpace ℝ (Fin 2)) :
    lambertMapRaw p = WithLp.toLp 2
      ![2 * Real.sqrt (p 1 - p 1 ^ 2) * Real.cos (2 * Real.pi * p 0),
        2 * Real.sqrt (p 1 - p 1 ^ 2) * Real.sin (2 * Real.pi * p 0),
        1 - 2 * p 1] := rfl

@[simp, grind =]
theorem lambertMapRaw_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    lambertMapRaw p 0 = 2 * Real.sqrt (p 1 - p 1 ^ 2) * Real.cos (2 * Real.pi * p 0) := rfl

@[simp, grind =]
theorem lambertMapRaw_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    lambertMapRaw p 1 = 2 * Real.sqrt (p 1 - p 1 ^ 2) * Real.sin (2 * Real.pi * p 0) := rfl

@[simp, grind =]
theorem lambertMapRaw_apply_two (p : EuclideanSpace ℝ (Fin 2)) :
    lambertMapRaw p 2 = 1 - 2 * p 1 := rfl

@[fun_prop]
theorem continuous_lambertMapRaw : Continuous lambertMapRaw := by
  refine PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ) |>.comp ?_
  rw [continuous_pi_iff]; intro i
  have h0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) := by fun_prop
  have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) := by fun_prop
  fin_cases i
  · exact (continuous_const.mul ((h1.sub (h1.pow 2)).sqrt)).mul
      (Real.continuous_cos.comp (continuous_const.mul h0))
  · exact (continuous_const.mul ((h1.sub (h1.pow 2)).sqrt)).mul
      (Real.continuous_sin.comp (continuous_const.mul h0))
  · exact continuous_const.sub (continuous_const.mul h1)

theorem norm_lambertMapRaw_sq {p : EuclideanSpace ℝ (Fin 2)} (hp : p 1 ∈ Icc (0 : ℝ) 1) :
    ‖lambertMapRaw p‖ ^ 2 = 1 := by
  have hy : 0 ≤ p 1 - p 1 ^ 2 := by nlinarith [hp.1, hp.2]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, lambertMapRaw_apply_zero, lambertMapRaw_apply_one,
    lambertMapRaw_apply_two]
  calc (2 * Real.sqrt (p 1 - p 1 ^ 2) * Real.cos (2 * Real.pi * p 0)) ^ 2 +
        (2 * Real.sqrt (p 1 - p 1 ^ 2) * Real.sin (2 * Real.pi * p 0)) ^ 2 + (1 - 2 * p 1) ^ 2
      = 4 * Real.sqrt (p 1 - p 1 ^ 2) ^ 2 *
          (Real.sin (2 * Real.pi * p 0) ^ 2 + Real.cos (2 * Real.pi * p 0) ^ 2) +
          (1 - 2 * p 1) ^ 2 := by ring
    _ = 1 := by rw [Real.sq_sqrt hy, Real.sin_sq_add_cos_sq]; ring

theorem lambertMapRaw_mem_sphere {p : EuclideanSpace ℝ (Fin 2)} (hp : p 1 ∈ Icc (0 : ℝ) 1) :
    lambertMapRaw p ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  exact (sq_eq_one_iff.mp (norm_lambertMapRaw_sq hp)).resolve_right
    (by linarith [norm_nonneg (lambertMapRaw p)])

/-- Totalized Lambert equal-area map `EuclideanSpace ℝ (Fin 2) → S²`. -/
def lambertMap (p : EuclideanSpace ℝ (Fin 2)) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  if hp : p 1 ∈ Icc (0 : ℝ) 1 then ⟨lambertMapRaw p, lambertMapRaw_mem_sphere hp⟩
  else lambertNorthPole

theorem lambertMap_def (p : EuclideanSpace ℝ (Fin 2)) :
    lambertMap p =
      if hp : p 1 ∈ Icc (0 : ℝ) 1 then ⟨lambertMapRaw p, lambertMapRaw_mem_sphere hp⟩
      else lambertNorthPole := rfl

theorem coe_lambertMap_of_mem_Icc {p : EuclideanSpace ℝ (Fin 2)} (hp : p 1 ∈ Icc (0 : ℝ) 1) :
    (lambertMap p : EuclideanSpace ℝ (Fin 3)) = lambertMapRaw p := by
  rw [lambertMap_def]; split_ifs; rfl

theorem lambertMap_of_notMem_Icc {p : EuclideanSpace ℝ (Fin 2)} (hp : p 1 ∉ Icc (0 : ℝ) 1) :
    lambertMap p = lambertNorthPole := by
  rw [lambertMap_def, dite_eq_right_iff]; intro h; exact absurd h hp

theorem continuousOn_lambertMap_Icc :
    ContinuousOn lambertMap {p : EuclideanSpace ℝ (Fin 2) | p 1 ∈ Icc (0 : ℝ) 1} := by
  have hsub := continuous_lambertMapRaw.continuousOn (s := {p : EuclideanSpace ℝ (Fin 2) |
    p 1 ∈ Icc (0 : ℝ) 1})
  rw [continuousOn_iff_continuous_domRestrict] at hsub ⊢
  have hfun : {p : EuclideanSpace ℝ (Fin 2) | p 1 ∈ Icc (0 : ℝ) 1}.domRestrict lambertMap =
      fun p ↦ ⟨lambertMapRaw p.1, lambertMapRaw_mem_sphere p.2⟩ := by
    ext p i; exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i)
      (coe_lambertMap_of_mem_Icc p.2)
  rw [hfun]; exact hsub.subtype_mk _

@[fun_prop]
theorem measurable_lambertMap : Measurable lambertMap := by
  have hset : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) | p 1 ∈ Icc (0 : ℝ) 1} :=
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
  refine (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).measurable_comp_iff.mp ?_
  have hfun : (fun p ↦ (lambertMap p : EuclideanSpace ℝ (Fin 3))) =
      Set.piecewise {p : EuclideanSpace ℝ (Fin 2) | p 1 ∈ Icc (0 : ℝ) 1} lambertMapRaw
        (fun _ ↦ (lambertNorthPole : EuclideanSpace ℝ (Fin 3))) := by
    refine funext fun p ↦ ?_
    by_cases hp : p 1 ∈ Icc (0 : ℝ) 1
    · rw [coe_lambertMap_of_mem_Icc hp]
      exact (Set.piecewise_eq_of_mem {p : EuclideanSpace ℝ (Fin 2) | p 1 ∈ Icc (0 : ℝ) 1}
        lambertMapRaw (fun _ ↦ (lambertNorthPole : EuclideanSpace ℝ (Fin 3))) hp).symm
    · rw [lambertMap_of_notMem_Icc hp]
      exact (Set.piecewise_eq_of_notMem {p : EuclideanSpace ℝ (Fin 2) | p 1 ∈ Icc (0 : ℝ) 1}
        lambertMapRaw (fun _ ↦ (lambertNorthPole : EuclideanSpace ℝ (Fin 3))) hp).symm
  change Measurable (fun p ↦ (lambertMap p : EuclideanSpace ℝ (Fin 3)))
  rw [hfun]; exact continuous_lambertMapRaw.measurable.piecewise hset measurable_const

/-- Normalized azimuthal angle in `[0, 2π)` of `z : ℂ`. -/
def lambertAngle (z : ℂ) : ℝ :=
  if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi

theorem lambertAngle_def (z : ℂ) :
    lambertAngle z = if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi :=
  rfl

theorem lambertAngle_mem_Ico (z : ℂ) : lambertAngle z ∈ Ico (0 : ℝ) (2 * Real.pi) := by
  rw [lambertAngle_def]; have hm := Complex.arg_mem_Ioc z
  split_ifs with h
  · exact ⟨h, by linarith [hm.2, Real.pi_pos]⟩
  · exact ⟨by linarith [hm.1, Real.pi_pos], by linarith [not_le.mp h]⟩

@[simp]
theorem cos_lambertAngle (z : ℂ) : Real.cos (lambertAngle z) = Real.cos (Complex.arg z) := by
  rw [lambertAngle_def]; split_ifs
  · rfl
  · exact Real.cos_add_two_pi _

@[simp]
theorem sin_lambertAngle (z : ℂ) : Real.sin (lambertAngle z) = Real.sin (Complex.arg z) := by
  rw [lambertAngle_def]; split_ifs
  · rfl
  · exact Real.sin_add_two_pi _

@[fun_prop]
theorem measurable_lambertAngle : Measurable lambertAngle := by
  have harg : Measurable Complex.arg := by
    have h1 : Measurable (fun x : ℂ ↦ Real.arcsin (x.im / ‖x‖)) :=
      Real.continuous_arcsin.measurable.comp (Complex.continuous_im.measurable.div measurable_norm)
    have h2 : Measurable (fun x : ℂ ↦ Real.arcsin ((-x).im / ‖x‖) + Real.pi) :=
      (Real.continuous_arcsin.measurable.comp
        ((Complex.continuous_im.comp continuous_neg).measurable.div measurable_norm)).add_const _
    have h3 : Measurable (fun x : ℂ ↦ Real.arcsin ((-x).im / ‖x‖) - Real.pi) :=
      (Real.continuous_arcsin.measurable.comp
        ((Complex.continuous_im.comp continuous_neg).measurable.div measurable_norm)).sub_const _
    have hfun : Complex.arg = fun x : ℂ ↦
        if 0 ≤ x.re then Real.arcsin (x.im / ‖x‖)
        else if 0 ≤ x.im then Real.arcsin ((-x).im / ‖x‖) + Real.pi
        else Real.arcsin ((-x).im / ‖x‖) - Real.pi := by ext x; rfl
    rw [hfun]
    exact h1.ite (measurableSet_le measurable_const Complex.continuous_re.measurable)
      (h2.ite (measurableSet_le measurable_const Complex.continuous_im.measurable) h3)
  exact harg.ite (measurableSet_le measurable_const harg) (harg.add_const _)

/-- Inverse Lambert map `S² → EuclideanSpace ℝ (Fin 2)` using normalized angle in `[0, 2π)` via
`Complex.arg ((x : E₃) 0 + (x : E₃) 1 * I)` and `(1 - (x : E₃) 2) / 2`. -/
def lambertInvRaw (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 2) :=
  let z : ℂ := ((x : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) +
    ((x : EuclideanSpace ℝ (Fin 3)) 1 : ℂ) * Complex.I
  WithLp.toLp 2 ![lambertAngle z / (2 * Real.pi), (1 - (x : EuclideanSpace ℝ (Fin 3)) 2) / 2]

theorem lambertInvRaw_def (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    lambertInvRaw x = WithLp.toLp 2
      ![lambertAngle (((x : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) +
          ((x : EuclideanSpace ℝ (Fin 3)) 1 : ℂ) * Complex.I) / (2 * Real.pi),
        (1 - (x : EuclideanSpace ℝ (Fin 3)) 2) / 2] := rfl

@[simp, grind =]
theorem lambertInvRaw_apply_zero (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    lambertInvRaw x 0 = lambertAngle (((x : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) +
      ((x : EuclideanSpace ℝ (Fin 3)) 1 : ℂ) * Complex.I) / (2 * Real.pi) := rfl

@[simp, grind =]
theorem lambertInvRaw_apply_one (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    lambertInvRaw x 1 = (1 - (x : EuclideanSpace ℝ (Fin 3)) 2) / 2 := rfl

@[fun_prop]
theorem measurable_lambertInvRaw : Measurable lambertInvRaw := by
  refine PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ) |>.measurable.comp ?_
  rw [measurable_pi_iff]; intro i
  have h0 : Measurable (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ((x : EuclideanSpace ℝ (Fin 3)) 0 : ℂ)) := Complex.continuous_ofReal.measurable.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp continuous_subtype_val).measurable
  have h1 : Measurable (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ((x : EuclideanSpace ℝ (Fin 3)) 1 : ℂ)) := Complex.continuous_ofReal.measurable.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp continuous_subtype_val).measurable
  have h2 : Measurable (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (x : EuclideanSpace ℝ (Fin 3)) 2) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp continuous_subtype_val).measurable
  fin_cases i
  · exact (measurable_lambertAngle.comp (h0.add (h1.mul_const _))).div_const _
  · exact (measurable_const.sub h2).div_const _

@[simp]
theorem lambertMap_mem_puncturedUnitSphere {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ lambertSquare) : lambertMap p ∈ puncturedUnitSphere := by
  rw [mem_puncturedUnitSphere_iff, coe_lambertMap_of_mem_Icc (Ioo_subset_Icc_self hp.2),
    lambertMapRaw_apply_two, abs_lt]
  constructor <;> linarith [hp.2.1, hp.2.2]

theorem lambertInvRaw_mem_lambertSquare {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hx : x ∈ puncturedUnitSphere) : lambertInvRaw x ∈ lambertSquare := by
  rw [mem_lambertSquare_iff, lambertInvRaw_apply_zero, lambertInvRaw_apply_one]
  have hm := lambertAngle_mem_Ico (((x : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) +
    ((x : EuclideanSpace ℝ (Fin 3)) 1 : ℂ) * Complex.I)
  have hx2 := abs_lt.mp (mem_puncturedUnitSphere_iff.mp hx)
  exact ⟨⟨div_nonneg hm.1 (by positivity), (div_lt_one (by positivity)).mpr hm.2⟩,
    ⟨by linarith, by linarith⟩⟩

@[simp]
theorem lambertInvRaw_lambertMap {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ lambertSquare) :
    lambertInvRaw (lambertMap p) = p := by
  have hcoe := coe_lambertMap_of_mem_Icc (Ioo_subset_Icc_self hp.2)
  have hrpos : 0 < 2 * Real.sqrt (p 1 - p 1 ^ 2) := by
    have : 0 < p 1 - p 1 ^ 2 := by nlinarith [hp.2.1, hp.2.2]
    positivity
  let z : ℂ := ((lambertMapRaw p 0 : ℂ) + (lambertMapRaw p 1 : ℂ) * Complex.I)
  have hz : z = ((2 * Real.sqrt (p 1 - p 1 ^ 2) : ℝ) : ℂ) *
      (Complex.cos ((2 * Real.pi * p 0 : ℝ) : ℂ) +
        Complex.sin ((2 * Real.pi * p 0 : ℝ) : ℂ) * Complex.I) := by
    simp only [z, lambertMapRaw_apply_zero, lambertMapRaw_apply_one, Complex.ofReal_mul,
      Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_ofNat]
    ring
  have harg : lambertAngle z = 2 * Real.pi * p 0 := by
    rw [lambertAngle_def]
    by_cases hx : p 0 ≤ 1 / 2
    · have ha : Complex.arg z = 2 * Real.pi * p 0 := by
        rw [hz]
        exact Complex.arg_mul_cos_add_sin_mul_I hrpos
          ⟨by nlinarith [hp.1.1, Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      rw [ha]; split_ifs with h
      · rfl
      · exact absurd (mul_nonneg (by positivity) hp.1.1) h
    · push Not at hx
      have hz' : z = ((2 * Real.sqrt (p 1 - p 1 ^ 2) : ℝ) : ℂ) *
          (Complex.cos ((2 * Real.pi * p 0 - 2 * Real.pi : ℝ) : ℂ) +
            Complex.sin ((2 * Real.pi * p 0 - 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
        rw [hz]; congr 1
        simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin,
          (Real.cos_sub_two_pi (2 * Real.pi * p 0)).symm,
          (Real.sin_sub_two_pi (2 * Real.pi * p 0)).symm]
      have ha : Complex.arg z = 2 * Real.pi * p 0 - 2 * Real.pi := by
        rw [hz']
        exact Complex.arg_mul_cos_add_sin_mul_I hrpos
          ⟨by nlinarith [Real.pi_pos], by nlinarith [hp.1.2, Real.pi_pos]⟩
      rw [ha]; split_ifs with h
      · exfalso; nlinarith [hp.1.2, Real.pi_pos]
      · ring
  ext i; fin_cases i
  · change lambertInvRaw (lambertMap p) 0 = p 0
    rw [lambertInvRaw_apply_zero, hcoe]
    change lambertAngle z / (2 * Real.pi) = p 0; rw [harg]; field_simp
  · change lambertInvRaw (lambertMap p) 1 = p 1
    rw [lambertInvRaw_apply_one, hcoe, lambertMapRaw_apply_two]; ring

/-- Polar decomposition of the first two coordinates of `x ∈ S²` via `lambertInvRaw x 0`. -/
theorem lambertInvRaw_polar_zero_one (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (x : EuclideanSpace ℝ (Fin 3)) 0 =
      Real.sqrt ((x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2) *
        Real.cos (2 * Real.pi * lambertInvRaw x 0) ∧
    (x : EuclideanSpace ℝ (Fin 3)) 1 =
      Real.sqrt ((x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2) *
        Real.sin (2 * Real.pi * lambertInvRaw x 0) := by
  let z : ℂ := ((x : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) +
    ((x : EuclideanSpace ℝ (Fin 3)) 1 : ℂ) * Complex.I
  have hnorm : ‖z‖ = Real.sqrt
      ((x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [z, sq]
  have hangle : 2 * Real.pi * lambertInvRaw x 0 = lambertAngle z := by
    simp only [lambertInvRaw_apply_zero]
    change 2 * Real.pi * (lambertAngle z / (2 * Real.pi)) = _; field_simp
  exact ⟨by rw [hangle, cos_lambertAngle, ← hnorm]; simp [z],
    by rw [hangle, sin_lambertAngle, ← hnorm]; simp [z]⟩

@[simp]
theorem lambertMap_lambertInvRaw {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hx : x ∈ puncturedUnitSphere) : lambertMap (lambertInvRaw x) = x := by
  have hy : lambertInvRaw x 1 ∈ Icc (0 : ℝ) 1 :=
    Ioo_subset_Icc_self (lambertInvRaw_mem_lambertSquare hx).2
  refine Subtype.ext (PiLp.ext fun i ↦ ?_)
  rw [coe_lambertMap_of_mem_Icc hy]
  have hrad : 2 * Real.sqrt (lambertInvRaw x 1 - lambertInvRaw x 1 ^ 2) =
      Real.sqrt ((x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2) := by
    have hnn : 0 ≤ lambertInvRaw x 1 - lambertInvRaw x 1 ^ 2 := by nlinarith [hy.1, hy.2]
    have hsq : (2 * Real.sqrt (lambertInvRaw x 1 - lambertInvRaw x 1 ^ 2)) ^ 2 =
        (x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hnn]
      have h1 : 4 * (lambertInvRaw x 1 - lambertInvRaw x 1 ^ 2) =
          1 - (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 := by
        simp only [lambertInvRaw_apply_one]; ring
      linarith [h1, sphere_fin3_coord_sq_sum x]
    rw [← hsq, Real.sqrt_sq (by positivity)]
  obtain ⟨h0, h1⟩ := lambertInvRaw_polar_zero_one x
  fin_cases i
  · change lambertMapRaw (lambertInvRaw x) 0 = (x : EuclideanSpace ℝ (Fin 3)) 0
    rw [lambertMapRaw_apply_zero, hrad, ← h0]
  · change lambertMapRaw (lambertInvRaw x) 1 = (x : EuclideanSpace ℝ (Fin 3)) 1
    rw [lambertMapRaw_apply_one, hrad, ← h1]
  · change lambertMapRaw (lambertInvRaw x) 2 = (x : EuclideanSpace ℝ (Fin 3)) 2
    rw [lambertMapRaw_apply_two, lambertInvRaw_apply_one]; ring

theorem injOn_lambertMap_lambertSquare : InjOn lambertMap lambertSquare := fun p hp q hq h ↦ by
  have := congrArg lambertInvRaw h
  simpa [lambertInvRaw_lambertMap hp, lambertInvRaw_lambertMap hq] using this

theorem injOn_lambertMapRaw_lambertSquare : InjOn lambertMapRaw lambertSquare :=
  fun p hp q hq h ↦ injOn_lambertMap_lambertSquare hp hq <| Subtype.ext <| by
    rw [coe_lambertMap_of_mem_Icc (Ioo_subset_Icc_self hp.2),
      coe_lambertMap_of_mem_Icc (Ioo_subset_Icc_self hq.2), h]

theorem image_lambertMap_lambertSquare : lambertMap '' lambertSquare = puncturedUnitSphere := by
  ext x; constructor
  · rintro ⟨p, hp, rfl⟩; exact lambertMap_mem_puncturedUnitSphere hp
  · intro hx
    exact ⟨lambertInvRaw x, lambertInvRaw_mem_lambertSquare hx, lambertMap_lambertInvRaw hx⟩

/-- Explicit bijection `lambertSquare ≃ puncturedUnitSphere` induced by `lambertMap` and
`lambertInvRaw`. -/
def lambertEquiv : lambertSquare ≃ puncturedUnitSphere where
  toFun p := ⟨lambertMap p.1, lambertMap_mem_puncturedUnitSphere p.2⟩
  invFun x := ⟨lambertInvRaw x.1, lambertInvRaw_mem_lambertSquare x.2⟩
  left_inv p := Subtype.ext (lambertInvRaw_lambertMap p.2)
  right_inv x := Subtype.ext (lambertMap_lambertInvRaw x.2)

theorem lambertEquiv_def (p : lambertSquare) :
    (lambertEquiv p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = lambertMap p.1 := rfl

@[simp]
theorem coe_lambertEquiv_apply (p : lambertSquare) :
    (lambertEquiv p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = lambertMap p.1 := rfl

@[simp]
theorem coe_lambertEquiv_symm_apply (x : puncturedUnitSphere) :
    (lambertEquiv.symm x : EuclideanSpace ℝ (Fin 2)) = lambertInvRaw x.1 := rfl

/-! ### 2. Fréchet Derivative, Jacobian `4π`, and Area Preservation -/

/-- Azimuthal partial derivative `∂₀ lambertMapRaw p` in `EuclideanSpace ℝ (Fin 3)`. -/
def lambertDerivZero (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  let r := 2 * Real.sqrt (p 1 - p 1 ^ 2)
  WithLp.toLp 2
    ![-(2 * Real.pi * r * Real.sin (2 * Real.pi * p 0)),
      2 * Real.pi * r * Real.cos (2 * Real.pi * p 0), 0]

/-- Vertical partial derivative `∂₁ lambertMapRaw p` in `EuclideanSpace ℝ (Fin 3)`. -/
def lambertDerivOne (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  let d := (1 - 2 * p 1) / Real.sqrt (p 1 - p 1 ^ 2)
  WithLp.toLp 2 ![d * Real.cos (2 * Real.pi * p 0), d * Real.sin (2 * Real.pi * p 0), -2]

/-- Candidate Fréchet derivative `v ↦ v 0 • lambertDerivZero p + v 1 • lambertDerivOne p`. -/
def lambertMapRawFDeriv (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ v 0 • lambertDerivZero p + v 1 • lambertDerivOne p
      map_add' := fun u v ↦ by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun c v ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
        smul_add, smul_smul] }

@[simp]
theorem lambertMapRawFDeriv_apply (p v : EuclideanSpace ℝ (Fin 2)) :
    lambertMapRawFDeriv p v = v 0 • lambertDerivZero p + v 1 • lambertDerivOne p := rfl

/-- Explicit Fréchet derivative of `lambertMapRaw` whenever `p 1 ∈ (0, 1)`. -/
theorem hasFDerivAt_lambertMapRaw {p : EuclideanSpace ℝ (Fin 2)} (hp : p 1 ∈ Ioo (0 : ℝ) 1) :
    HasFDerivAt lambertMapRaw (lambertMapRawFDeriv p) p := by
  have hy : 0 < p 1 - p 1 ^ 2 := by nlinarith [hp.1, hp.2]
  have hsq_ne : Real.sqrt (p 1 - p 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hπ₀ : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) π₀ p := π₀.hasFDerivAt
  have hπ₁ : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) π₁ p := π₁.hasFDerivAt
  have hsub : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1 - q 1 ^ 2)
      ((1 - 2 * p 1) • π₁) p := by
    refine (hπ₁.fun_sub (hπ₁.pow 2)).congr_fderiv ?_
    ext v; simp [π₁]; ring
  have hsqrt : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.sqrt (q 1 - q 1 ^ 2))
      (((1 - 2 * p 1) / Real.sqrt (p 1 - p 1 ^ 2)) • π₁) p := by
    refine (((Real.hasDerivAt_sqrt hy.ne').comp_hasFDerivAt p hsub).const_mul (2 : ℝ)).congr_fderiv
      ?_
    ext v; simp [π₁]; field_simp
  have hcos : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (2 * Real.pi * q 0))
      ((-(2 * Real.pi * Real.sin (2 * Real.pi * p 0))) • π₀) p := by
    refine ((Real.hasDerivAt_cos (2 * Real.pi * p 0)).comp_hasFDerivAt p
      (hπ₀.const_mul _)).congr_fderiv ?_
    ext v; simp [π₀]; ring
  have hsin : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (2 * Real.pi * q 0))
      ((2 * Real.pi * Real.cos (2 * Real.pi * p 0)) • π₀) p := by
    refine ((Real.hasDerivAt_sin (2 * Real.pi * p 0)).comp_hasFDerivAt p
      (hπ₀.const_mul _)).congr_fderiv ?_
    ext v; simp [π₀]; ring
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i; rw [hasFDerivWithinAt_univ]
  fin_cases i
  · refine (hsqrt.fun_mul hcos).congr_fderiv ?_
    ext v; simp [lambertMapRawFDeriv, lambertDerivZero, lambertDerivOne, π₀, π₁]; ring
  · refine (hsqrt.fun_mul hsin).congr_fderiv ?_
    ext v; simp [lambertMapRawFDeriv, lambertDerivZero, lambertDerivOne, π₀, π₁]; ring
  · refine ((hasFDerivAt_const (1 : ℝ) p).fun_sub (hπ₁.const_mul 2)).congr_fderiv ?_
    ext v; simp [lambertMapRawFDeriv, lambertDerivZero, lambertDerivOne, π₁]; ring

theorem fderiv_lambertMapRaw_eq {p : EuclideanSpace ℝ (Fin 2)} (hp : p 1 ∈ Ioo (0 : ℝ) 1) :
    fderiv ℝ lambertMapRaw p = lambertMapRawFDeriv p := (hasFDerivAt_lambertMapRaw hp).fderiv

theorem norm_sq_lambertDerivZero {p : EuclideanSpace ℝ (Fin 2)} (hp : p 1 ∈ Ioo (0 : ℝ) 1) :
    ‖lambertDerivZero p‖ ^ 2 = 16 * Real.pi ^ 2 * (p 1 - p 1 ^ 2) := by
  have hy : 0 ≤ p 1 - p 1 ^ 2 := by nlinarith [hp.1, hp.2]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [lambertDerivZero, Real.norm_eq_abs, sq_abs]
  calc (-(2 * Real.pi * (2 * Real.sqrt (p 1 - p 1 ^ 2)) * Real.sin (2 * Real.pi * p 0))) ^ 2 +
        (2 * Real.pi * (2 * Real.sqrt (p 1 - p 1 ^ 2)) * Real.cos (2 * Real.pi * p 0)) ^ 2 + 0 ^ 2
      = 16 * Real.pi ^ 2 * Real.sqrt (p 1 - p 1 ^ 2) ^ 2 *
          (Real.sin (2 * Real.pi * p 0) ^ 2 + Real.cos (2 * Real.pi * p 0) ^ 2) := by ring
    _ = 16 * Real.pi ^ 2 * (p 1 - p 1 ^ 2) := by
        rw [Real.sq_sqrt hy, Real.sin_sq_add_cos_sq, mul_one]

theorem norm_sq_lambertDerivOne {p : EuclideanSpace ℝ (Fin 2)} (hp : p 1 ∈ Ioo (0 : ℝ) 1) :
    ‖lambertDerivOne p‖ ^ 2 = (p 1 - p 1 ^ 2)⁻¹ := by
  have hy : 0 < p 1 - p 1 ^ 2 := by nlinarith [hp.1, hp.2]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [lambertDerivOne, Real.norm_eq_abs, sq_abs]
  calc ((1 - 2 * p 1) / Real.sqrt (p 1 - p 1 ^ 2) * Real.cos (2 * Real.pi * p 0)) ^ 2 +
        ((1 - 2 * p 1) / Real.sqrt (p 1 - p 1 ^ 2) * Real.sin (2 * Real.pi * p 0)) ^ 2 + (-2) ^ 2
      = ((1 - 2 * p 1) ^ 2 / Real.sqrt (p 1 - p 1 ^ 2) ^ 2) *
          (Real.sin (2 * Real.pi * p 0) ^ 2 + Real.cos (2 * Real.pi * p 0) ^ 2) + 4 := by ring
    _ = (1 - 2 * p 1) ^ 2 / (p 1 - p 1 ^ 2) + 4 := by
        rw [Real.sq_sqrt hy.le, Real.sin_sq_add_cos_sq, mul_one]
    _ = 1 / (p 1 - p 1 ^ 2) := by
        rw [eq_div_iff hy.ne', add_mul, div_mul_cancel₀ _ hy.ne']; ring
    _ = (p 1 - p 1 ^ 2)⁻¹ := one_div _

@[simp]
theorem inner_lambertDerivZero_lambertDerivOne (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪lambertDerivZero p, lambertDerivOne p⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [lambertDerivZero, lambertDerivOne, RCLike.inner_apply, conj_trivial]; ring

theorem normDet_lambertMapRawFDeriv {p : EuclideanSpace ℝ (Fin 2)} (hp : p 1 ∈ Ioo (0 : ℝ) 1) :
    (lambertMapRawFDeriv p).toLinearMap.normDet = 4 * Real.pi := by
  have hy : 0 < p 1 - p 1 ^ 2 := by nlinarith [hp.1, hp.2]
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hb0 : lambertMapRawFDeriv p (b 0) = lambertDerivZero p := by
    simp [b, EuclideanSpace.basisFun_apply]
  have hb1 : lambertMapRawFDeriv p (b 1) = lambertDerivOne p := by
    simp [b, EuclideanSpace.basisFun_apply]
  have hsq : (lambertMapRawFDeriv p).toLinearMap.normDet ^ 2 = (4 * Real.pi) ^ 2 := by
    have hg := (lambertMapRawFDeriv p).toLinearMap.normDet_sq_eq_det_gram b
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hg
    rw [hg, Matrix.det_fin_two]
    simp only [Matrix.gram_apply, ContinuousLinearMap.coe_coe, hb0, hb1,
      real_inner_self_eq_norm_sq, norm_sq_lambertDerivZero hp, norm_sq_lambertDerivOne hp]
    have hcomm : ⟪lambertDerivOne p, lambertDerivZero p⟫ = 0 := by
      rw [real_inner_comm, inner_lambertDerivZero_lambertDerivOne]
    rw [inner_lambertDerivZero_lambertDerivOne, hcomm]
    calc 16 * Real.pi ^ 2 * (p 1 - p 1 ^ 2) * (p 1 - p 1 ^ 2)⁻¹ - 0 * 0
        = 16 * Real.pi ^ 2 * ((p 1 - p 1 ^ 2) * (p 1 - p 1 ^ 2)⁻¹) := by ring
      _ = (4 * Real.pi) ^ 2 := by rw [mul_inv_cancel₀ hy.ne']; ring
  exact (sq_eq_sq₀ (LinearMap.normDet_nonneg _) (by positivity)).mp hsq

@[simp]
theorem normDet_fderiv_lambertMapRaw {p : EuclideanSpace ℝ (Fin 2)} (hp : p 1 ∈ Ioo (0 : ℝ) 1) :
    (fderiv ℝ lambertMapRaw p).normDet = 4 * Real.pi := by
  rw [fderiv_lambertMapRaw_eq hp]; exact normDet_lambertMapRawFDeriv hp

theorem injective_fderiv_lambertMapRaw {p : EuclideanSpace ℝ (Fin 2)} (hp : p 1 ∈ Ioo (0 : ℝ) 1) :
    Function.Injective (fderiv ℝ lambertMapRaw p) := by
  refine LinearMap.ker_eq_bot.mp (not_not.mp fun hker ↦ ?_)
  have h0 : (fderiv ℝ lambertMapRaw p).normDet = 0 :=
    LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr hker
  rw [normDet_fderiv_lambertMapRaw hp] at h0; linarith [Real.pi_pos]

private lemma toSphere_volume_univ_euclideanFinThree :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere Set.univ =
      ENNReal.ofReal (4 * Real.pi) := by
  rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin, Nat.cast_ofNat]
  congr 1
  have hG : Real.Gamma ((3 : ℝ) / 2) = √Real.pi / 2 := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  have hp : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * √Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hsqrt : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hG, hp]; field_simp; ring

theorem uniformSphereMeasure_image_lambertMap {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hUm : MeasurableSet U) (hU : U ⊆ lambertSquare) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) (lambertMap '' U) =
      volume U := by
  have harea := lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image hUm
    (fun p hp ↦ (hasFDerivAt_lambertMapRaw (hU hp).2).differentiableAt)
    (fun p hp ↦ injective_fderiv_lambertMapRaw (hU hp).2)
    (injOn_lambertMapRaw_lambertSquare.mono hU)
  have hlint : ∫⁻ p in U, ENNReal.ofReal (fderiv ℝ lambertMapRaw p).normDet =
      ENNReal.ofReal (4 * Real.pi) * volume U := by
    rw [setLIntegral_congr_fun hUm fun p hp ↦ by rw [normDet_fderiv_lambertMapRaw (hU hp).2],
      setLIntegral_const]
  have himg_coe : lambertMapRaw '' U =
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) ''
        (lambertMap '' U) := by
    rw [image_image]; refine image_congr fun p hp ↦ ?_
    exact (coe_lambertMap_of_mem_Icc (Ioo_subset_Icc_self (hU hp).2)).symm
  have hemb : MeasurableEmbedding
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) :=
    MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet
  have htoSphere : (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere (lambertMap '' U) =
      ENNReal.ofReal (4 * Real.pi) * volume U := by
    rw [finrank_euclideanSpace_fin] at harea
    rw [TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure, finrank_euclideanSpace_fin,
      show (3 : ℕ) - 1 = 2 by rfl, hemb.comap_apply, ← himg_coe, ← harea, hlint]
  rw [TauCeti.Probability.uniformSphereMeasure_def, _root_.smul_apply, smul_eq_mul, htoSphere,
    toSphere_volume_univ_euclideanFinThree, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
    one_mul]

theorem measurePreserving_lambertMap :
    MeasurePreserving lambertMap
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict lambertSquare)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) := by
  refine ⟨measurable_lambertMap, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_lambertMap hs, Measure.restrict_apply (measurable_lambertMap hs),
    inter_comm _ lambertSquare]
  set U : Set (EuclideanSpace ℝ (Fin 2)) := lambertSquare ∩ lambertMap ⁻¹' s
  have hUm : MeasurableSet U := measurableSet_lambertSquare.inter (measurable_lambertMap hs)
  have himg : lambertMap '' U = s ∩ puncturedUnitSphere := by
    ext x; simp only [U, mem_image, mem_inter_iff, mem_preimage]; constructor
    · rintro ⟨p, ⟨hp, hps⟩, rfl⟩; exact ⟨hps, lambertMap_mem_puncturedUnitSphere hp⟩
    · rintro ⟨hxs, hxp⟩
      exact ⟨lambertInvRaw x, ⟨lambertInvRaw_mem_lambertSquare hxp,
        by rwa [lambertMap_lambertInvRaw hxp]⟩, lambertMap_lambertInvRaw hxp⟩
  have huniv : TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
      (s ∩ puncturedUnitSphere) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) s := by
    have hdiff : TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
        (s \ puncturedUnitSphere) = 0 := by
      refine measure_mono_null (Set.sdiff_subset_compl s puncturedUnitSphere) ?_
      have hcomp := measure_compl measurableSet_puncturedUnitSphere
        (measure_ne_top (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) _)
      rw [uniformSphereMeasure_puncturedUnitSphere,
        show TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) Set.univ = 1 from
          measure_univ, tsub_self] at hcomp
      exact hcomp
    calc TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
            (s ∩ puncturedUnitSphere)
        = TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
            (s \ (s \ puncturedUnitSphere)) := by congr 1; ext x; simp
      _ = TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) s :=
          measure_sdiff_null hdiff
  rw [← huniv, ← himg]
  exact (uniformSphereMeasure_image_lambertMap hUm inter_subset_left).symm

theorem volume_lambertSquare_inter_preimage_eq_uniformSphereMeasure
    {S : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} (hS : MeasurableSet S) :
    volume (lambertSquare ∩ lambertMap ⁻¹' S) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) S := by
  have h := measurePreserving_lambertMap.measure_preimage hS.nullMeasurableSet
  rwa [Measure.restrict_apply' measurableSet_lambertSquare, inter_comm] at h

/-- **Area preservation for closed spherical caps**. -/
theorem volume_lambertSquare_inter_preimage_closedSphericalCap
    (w : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    volume (lambertSquare ∩ lambertMap ⁻¹' Metric.closedSphericalCap w t) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
        (Metric.closedSphericalCap w t) :=
  volume_lambertSquare_inter_preimage_eq_uniformSphereMeasure
    (Metric.isClosed_closedSphericalCap w t).measurableSet

/-- **Area preservation for open spherical caps**. -/
theorem volume_lambertSquare_inter_preimage_openSphericalCap
    (w : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    volume (lambertSquare ∩ lambertMap ⁻¹' Metric.openSphericalCap w t) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
        (Metric.openSphericalCap w t) :=
  volume_lambertSquare_inter_preimage_eq_uniformSphereMeasure
    (Metric.isOpen_openSphericalCap w t).measurableSet


end Geometry.Sphere
