module

public import PaperLib.NumericalAnalysis.FiniteElement.PolynomialInverse
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Shape-Regular 2D Surface Triangulations and Reference Tent Bubbles

Geometric and measure-theoretic infrastructure for boundary element and discontinuous
Galerkin discretizations on two-dimensional surfaces in `EuclideanSpace ℝ (Fin 3)`: the reference
2-simplex `refTriangle` and interior collar `refInnerSquare`, the Lipschitz tent bubble
`refTriangleBubble` and polynomial inverse bounds, the singular kernel bound `32` for
`η ↦ ‖ξ - η‖⁻¹`, and shape-regular triangulations `SurfaceTriangulation` with surface measures and
pushforward bases.

## Main declarations

* **Reference 2-simplex and collar**: `refTriangle`, `volume_coordRect`, `convex_refTriangle`,
  `isCompact_refTriangle`, `measurableSet_refTriangle`, `interior_refTriangle_eq`,
  `nonempty_interior_refTriangle`, `volume_refTriangle`, `volume_real_refTriangle`,
  `volume_refTriangle_diff_interior`, `refInnerSquare`, `refInnerSquare_subset_refTriangle`,
  `measurableSet_refInnerSquare`, `dist_ge_one_sixth_of_mem_refInnerSquare_of_notMem_interior`,
  `dist_ge_one_sixth_of_mem_refInnerSquare_of_notMem_refTriangle`.
* **Tent bubble and singular kernel**: `refTent1D`, `abs_refTent1D_sub_le`, `refTriangleBubble`,
  `lipschitzWith_refTriangleBubble`, `continuous_refTriangleBubble`,
  `exists_refTriangleBubble_poly_bounds`, `lintegral_refTriangle_inv_dist_le`.
* **Surface triangulations and bases**: `trianglePatchMeasure`, `SurfaceTriangulation`,
  `SurfaceTriangulation.patchMeasure`, `SurfaceTriangulation.surfaceMeasure`,
  `SurfaceTriangulation.patchMeasure_apply`, `SurfaceTriangulation.chart_injOn_refTriangle`,
  `SurfaceTriangulation.lintegral_patchMeasure`, `SurfaceTriangulation.integral_patchMeasure`,
  `SurfaceTriangulation.le_patchMeasure_real_univ`,
  `SurfaceTriangulation.patchMeasure_real_univ_le`, `SurfaceTriangulation.pushforwardBasis`,
  `SurfaceTriangulation.measurable_pushforwardBasis`,
  `exists_spatial_rayleigh_of_linearIndependent`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix NNReal ENNReal

namespace BoundaryElement

/-! ### 1. Reference 2-Simplex and Interior Collar Square -/

section RefTriangle

/-- Standard closed reference 2-simplex `{ξ ∈ ℝ² | 0 ≤ ξ₀ ∧ 0 ≤ ξ₁ ∧ ξ₀ + ξ₁ ≤ 1}`. -/
def refTriangle : Set (EuclideanSpace ℝ (Fin 2)) := {ξ | 0 ≤ ξ 0 ∧ 0 ≤ ξ 1 ∧ ξ 0 + ξ 1 ≤ 1}

theorem refTriangle_def : refTriangle = {ξ | 0 ≤ ξ 0 ∧ 0 ≤ ξ 1 ∧ ξ 0 + ξ 1 ≤ 1} := rfl

@[simp, grind =] theorem mem_refTriangle_iff {ξ : EuclideanSpace ℝ (Fin 2)} :
    ξ ∈ refTriangle ↔ 0 ≤ ξ 0 ∧ 0 ≤ ξ 1 ∧ ξ 0 + ξ 1 ≤ 1 := Iff.rfl

private noncomputable def euclideanTwoEquivProd : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo fun _ ↦ ℝ)

private lemma measurePreserving_euclideanTwoEquivProd :
    MeasurePreserving euclideanTwoEquivProd volume volume :=
  (volume_preserving_piFinTwo fun _ ↦ ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

/-- Exact 2D Lebesgue measure of `{ξ ∈ ℝ² | ξ₀ ∈ [a₁, b₁] ∧ ξ₁ ∈ [a₂, b₂]}` for `a₁ ≤ b₁`. -/
theorem volume_coordRect {a₁ b₁ : ℝ} (h₁ : a₁ ≤ b₁) (a₂ b₂ : ℝ) :
    volume {ξ : EuclideanSpace ℝ (Fin 2) | ξ 0 ∈ Icc a₁ b₁ ∧ ξ 1 ∈ Icc a₂ b₂} =
      ENNReal.ofReal ((b₁ - a₁) * (b₂ - a₂)) := by
  have hm : MeasurableSet (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := measurableSet_Icc.prod measurableSet_Icc
  have hpre : euclideanTwoEquivProd ⁻¹' (Icc a₁ b₁ ×ˢ Icc a₂ b₂) =
      {ξ : EuclideanSpace ℝ (Fin 2) | ξ 0 ∈ Icc a₁ b₁ ∧ ξ 1 ∈ Icc a₂ b₂} := rfl
  rw [← hpre, measurePreserving_euclideanTwoEquivProd.measure_preimage hm.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr h₁)]

/-- The reference 2-simplex `refTriangle` is convex. -/
theorem convex_refTriangle : Convex ℝ refTriangle :=
  fun _ ⟨hξ0, hξ1, hξs⟩ _ ⟨hη0, hη1, hηs⟩ a b ha hb hab ↦ by
    rw [mem_refTriangle_iff]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by positivity, by positivity, by nlinarith⟩

private lemma isClosed_refTriangle : IsClosed refTriangle := by
  have hc0 : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ 0 := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ 1 := PiLp.continuous_apply 2 _ 1
  rw [show refTriangle = (fun ξ ↦ ξ 0) ⁻¹' Ici 0 ∩
    ((fun ξ ↦ ξ 1) ⁻¹' Ici 0 ∩ (fun ξ ↦ ξ 0 + ξ 1) ⁻¹' Iic 1) by ext; simp]
  exact (isClosed_Ici.preimage hc0).inter
    ((isClosed_Ici.preimage hc1).inter (isClosed_Iic.preimage (hc0.add hc1)))

/-- The reference 2-simplex `refTriangle` is compact. -/
theorem isCompact_refTriangle : IsCompact refTriangle := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_refTriangle ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]; refine ⟨2, fun ξ hξ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]; refine le_of_sq_le_sq ?_ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [hξ.1, hξ.2.1, hξ.2.2]

/-- The reference 2-simplex `refTriangle` is Borel measurable. -/
theorem measurableSet_refTriangle : MeasurableSet refTriangle := isClosed_refTriangle.measurableSet

private lemma norm_toLp_two_le (a b : ℝ) : ‖WithLp.toLp 2 ![a, b]‖ ≤ |a| + |b| := by
  refine le_of_sq_le_sq ?_ (by positivity); rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs]
  nlinarith [abs_nonneg a, abs_nonneg b]

/-- The interior of `refTriangle` is `{ξ ∈ ℝ² | 0 < ξ₀ ∧ 0 < ξ₁ ∧ ξ₀ + ξ₁ < 1}`. -/
theorem interior_refTriangle_eq :
    interior refTriangle = {ξ : EuclideanSpace ℝ (Fin 2) | 0 < ξ 0 ∧ 0 < ξ 1 ∧ ξ 0 + ξ 1 < 1} := by
  have hc0 : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ 0 := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ 1 := PiLp.continuous_apply 2 _ 1
  have hopen : IsOpen {ξ : EuclideanSpace ℝ (Fin 2) | 0 < ξ 0 ∧ 0 < ξ 1 ∧ ξ 0 + ξ 1 < 1} := by
    rw [show {ξ : EuclideanSpace ℝ (Fin 2) | 0 < ξ 0 ∧ 0 < ξ 1 ∧ ξ 0 + ξ 1 < 1} =
      {ξ | (0 : ℝ) < ξ 0} ∩ ({ξ | (0 : ℝ) < ξ 1} ∩ {ξ | ξ 0 + ξ 1 < (1 : ℝ)}) by ext; simp]
    exact (isOpen_lt continuous_const hc0).inter
      ((isOpen_lt continuous_const hc1).inter (isOpen_lt (hc0.add hc1) continuous_const))
  refine Subset.antisymm (fun ξ hξ ↦ ?_)
    (interior_maximal (fun _ h ↦ ⟨h.1.le, h.2.1.le, h.2.2.le⟩) hopen)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hξ)
  have hm0 : ξ + WithLp.toLp 2 ![-(ε / 2), 0] ∈ refTriangle := hball <| by
    rw [Metric.mem_ball, dist_self_add_left]; refine (norm_toLp_two_le _ _).trans_lt ?_
    rw [abs_neg, abs_of_pos (half_pos hε), abs_zero]; linarith
  have hm1 : ξ + WithLp.toLp 2 ![0, -(ε / 2)] ∈ refTriangle := hball <| by
    rw [Metric.mem_ball, dist_self_add_left]; refine (norm_toLp_two_le _ _).trans_lt ?_
    rw [abs_zero, abs_neg, abs_of_pos (half_pos hε)]; linarith
  have hm2 : ξ + WithLp.toLp 2 ![ε / 4, ε / 4] ∈ refTriangle := hball <| by
    rw [Metric.mem_ball, dist_self_add_left]
    exact (norm_toLp_two_le _ _).trans_lt (by rw [abs_of_pos (by positivity : 0 < ε / 4)]; linarith)
  rw [mem_refTriangle_iff] at hm0 hm1 hm2
  simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    at hm0 hm1 hm2
  exact ⟨by linarith [hm0.1], by linarith [hm1.2.1], by linarith [hm2.2.2]⟩

/-- The interior of `refTriangle` is nonempty (containing `(1 / 4, 1 / 4)`). -/
theorem nonempty_interior_refTriangle : (interior refTriangle).Nonempty := by
  rw [interior_refTriangle_eq]; exact ⟨WithLp.toLp 2 ![1 / 4, 1 / 4], by simp; norm_num⟩

/-- Exact 2D Lebesgue measure `volume refTriangle = ENNReal.ofReal (1 / 2)`. -/
theorem volume_refTriangle : volume refTriangle = ENNReal.ofReal (1 / 2) := by
  let S : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
  have hS_meas : MeasurableSet S := (measurableSet_Ici.preimage measurable_fst).inter
    ((measurableSet_Ici.preimage measurable_snd).inter
      (measurableSet_Iic.preimage (measurable_fst.add measurable_snd)))
  have hpre : euclideanTwoEquivProd ⁻¹' S = refTriangle := rfl
  rw [← hpre, measurePreserving_euclideanTwoEquivProd.measure_preimage hS_meas.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply hS_meas]
  have hslice : (fun x : ℝ ↦ volume (Prod.mk x ⁻¹' S)) =
      (Icc (0 : ℝ) 1).indicator (fun x ↦ ENNReal.ofReal (1 - x)) := by
    ext x; by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hx, show Prod.mk x ⁻¹' S = Icc 0 (1 - x) by
        ext y; change (0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1) ↔ y ∈ Icc 0 (1 - x); rw [mem_Icc]
        exact ⟨fun h ↦ ⟨h.2.1, by linarith [h.2.2]⟩, fun h ↦ ⟨hx.1, h.1, by linarith [h.2]⟩⟩,
        Real.volume_Icc, sub_zero]
    · rw [indicator_of_notMem hx, show Prod.mk x ⁻¹' S = ∅ by
        ext y; change (0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1) ↔ y ∈ (∅ : Set ℝ)
        simp only [mem_empty_iff_false, iff_false]
        exact fun h ↦ hx ⟨h.1, by linarith [h.2.1, h.2.2]⟩]; simp
  rw [hslice, lintegral_indicator measurableSet_Icc]
  have hint : IntegrableOn (fun x : ℝ ↦ 1 - x) (Icc 0 1) volume :=
    (continuous_const.sub continuous_id).continuousOn.integrableOn_compact isCompact_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Icc fun _ hx ↦ sub_nonneg.mpr hx.2),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t - (t * t) / 2) (1 - x) x :=
    fun x _ ↦ ((hasDerivAt_id x).sub
      (((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2)).congr_deriv (by dsimp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]; norm_num

/-- Real-valued 2D Lebesgue area `volume.real refTriangle = 1 / 2`. -/
theorem volume_real_refTriangle : volume.real refTriangle = 1 / 2 := by
  rw [Measure.real, volume_refTriangle, ENNReal.toReal_ofReal (by positivity)]

private lemma volume_affineLine_zero (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    volume {ξ : EuclideanSpace ℝ (Fin 2) | a * ξ 0 + b * ξ 1 = c} = 0 := by
  let L : Set (ℝ × ℝ) := {p | a * p.1 + b * p.2 = c}; have hL_meas : MeasurableSet L :=
    (isClosed_eq ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
      continuous_const).measurableSet
  have hpre : euclideanTwoEquivProd ⁻¹' L = {ξ | a * ξ 0 + b * ξ 1 = c} := rfl
  rw [← hpre, measurePreserving_euclideanTwoEquivProd.measure_preimage hL_meas.nullMeasurableSet,
    Measure.volume_eq_prod]; rcases hab with ha | hb
  · rw [← Measure.prod_swap, Measure.map_apply measurable_swap hL_meas,
      Measure.prod_apply (hL_meas.preimage measurable_swap)]
    have h0 : ∀ y : ℝ, volume (Prod.mk y ⁻¹' (Prod.swap ⁻¹' L)) = 0 := fun y ↦
      measure_mono_null (t := {(c - b * y) / a}) (fun x (hx : a * x + b * y = c) ↦ by
        rw [mem_singleton_iff, eq_div_iff ha]; linarith) (measure_singleton _)
    simp [h0]
  · rw [Measure.prod_apply hL_meas]
    have h0 : ∀ x : ℝ, volume (Prod.mk x ⁻¹' L) = 0 := fun x ↦
      measure_mono_null (t := {(c - a * x) / b}) (fun y (hy : a * x + b * y = c) ↦ by
        rw [mem_singleton_iff, eq_div_iff hb]; linarith) (measure_singleton _)
    simp [h0]

/-- The boundary `refTriangle \ interior refTriangle` has 2D Lebesgue measure zero. -/
theorem volume_refTriangle_diff_interior : volume (refTriangle \ interior refTriangle) = 0 := by
  refine measure_mono_null (s := refTriangle \ interior refTriangle)
    (t := {ξ | 1 * ξ 0 + 0 * ξ 1 = 0} ∪
      ({ξ | 0 * ξ 0 + 1 * ξ 1 = 0} ∪ {ξ | 1 * ξ 0 + 1 * ξ 1 = 1})) (fun ξ ⟨hξ, hnot⟩ ↦ ?_) <|
    measure_union_null (volume_affineLine_zero 1 0 0 (Or.inl one_ne_zero))
      (measure_union_null (volume_affineLine_zero 0 1 0 (Or.inr one_ne_zero))
        (volume_affineLine_zero 1 1 1 (Or.inl one_ne_zero)))
  rw [interior_refTriangle_eq] at hnot
  change ¬ (0 < ξ 0 ∧ 0 < ξ 1 ∧ ξ 0 + ξ 1 < 1) at hnot; rw [mem_refTriangle_iff] at hξ
  by_cases h0 : ξ 0 = 0
  · exact Or.inl (by simp [h0])
  · by_cases h1 : ξ 1 = 0
    · exact Or.inr (Or.inl (by simp [h1]))
    · refine Or.inr (Or.inr ?_); have hge : 1 ≤ ξ 0 + ξ 1 := by
        by_contra hlt; push Not at hlt
        exact hnot ⟨lt_of_le_of_ne hξ.1 (Ne.symm h0), lt_of_le_of_ne hξ.2.1 (Ne.symm h1), hlt⟩
      change 1 * ξ 0 + 1 * ξ 1 = 1; linarith [hξ.2.2]

/-- Closed interior collar square `[1 / 6, 1 / 3] × [1 / 6, 1 / 3]` inside `refTriangle`. -/
def refInnerSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {ξ | ξ 0 ∈ Icc (1 / 6 : ℝ) (1 / 3) ∧ ξ 1 ∈ Icc (1 / 6 : ℝ) (1 / 3)}

theorem refInnerSquare_def :
    refInnerSquare = {ξ | ξ 0 ∈ Icc (1 / 6 : ℝ) (1 / 3) ∧ ξ 1 ∈ Icc (1 / 6 : ℝ) (1 / 3)} := rfl

@[simp, grind =] theorem mem_refInnerSquare_iff {ξ : EuclideanSpace ℝ (Fin 2)} :
    ξ ∈ refInnerSquare ↔ ξ 0 ∈ Icc (1 / 6 : ℝ) (1 / 3) ∧ ξ 1 ∈ Icc (1 / 6 : ℝ) (1 / 3) := Iff.rfl

/-- `refInnerSquare` is contained in `refTriangle`. -/
theorem refInnerSquare_subset_refTriangle : refInnerSquare ⊆ refTriangle := fun _ hξ ↦
  ⟨by linarith [hξ.1.1], by linarith [hξ.2.1], by linarith [hξ.1.2, hξ.2.2]⟩

/-- `refInnerSquare` is Borel measurable. -/
theorem measurableSet_refInnerSquare : MeasurableSet refInnerSquare :=
  ((isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))).measurableSet

/-- Points in `refInnerSquare` have distance at least `1 / 6` to `(interior refTriangle)ᶜ`. -/
theorem dist_ge_one_sixth_of_mem_refInnerSquare_of_notMem_interior
    {ξ η : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ refInnerSquare)
    (hη : η ∉ interior refTriangle) : (1 / 6 : ℝ) ≤ ‖ξ - η‖ := by
  by_contra hlt; push Not at hlt
  have h0 := abs_lt.mp ((PiLp.norm_apply_le (ξ - η) 0).trans_lt hlt)
  have h1 := abs_lt.mp ((PiLp.norm_apply_le (ξ - η) 1).trans_lt hlt)
  simp only [PiLp.sub_apply] at h0 h1; rw [mem_refInnerSquare_iff] at hξ; apply hη
  rw [interior_refTriangle_eq]
  exact ⟨by linarith [hξ.1.1, h0.2], by linarith [hξ.2.1, h1.2],
    by linarith [hξ.1.2, hξ.2.2, h0.1, h1.1]⟩

/-- Points in `refInnerSquare` have distance at least `1 / 6` to the complement of `refTriangle`. -/
theorem dist_ge_one_sixth_of_mem_refInnerSquare_of_notMem_refTriangle
    {ξ η : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ refInnerSquare) (hη : η ∉ refTriangle) :
    (1 / 6 : ℝ) ≤ ‖ξ - η‖ :=
  dist_ge_one_sixth_of_mem_refInnerSquare_of_notMem_interior hξ fun h ↦ hη (interior_subset h)

end RefTriangle

/-! ### 2. Reference Tent Bubble and Polynomial Bubble Inverse Bounds -/

section RefTriangleBubble

/-- One-dimensional piecewise-linear tent function on `[1 / 6, 1 / 3]` peaking at `1 / 12`. -/
noncomputable def refTent1D (t : ℝ) : ℝ := max 0 (min (t - 1 / 6) (1 / 3 - t))

theorem refTent1D_def (t : ℝ) : refTent1D t = max 0 (min (t - 1 / 6) (1 / 3 - t)) := rfl

@[simp] theorem refTent1D_one_sixth : refTent1D 6⁻¹ = 0 := by rw [refTent1D_def]; norm_num

@[simp] theorem refTent1D_one_fourth : refTent1D 4⁻¹ = 1 / 12 := by rw [refTent1D_def]; norm_num

@[simp] theorem refTent1D_one_third : refTent1D 3⁻¹ = 0 := by rw [refTent1D_def]; norm_num

/-- `refTent1D` is everywhere nonnegative. -/
theorem refTent1D_nonneg (t : ℝ) : 0 ≤ refTent1D t := le_max_left _ _

/-- `refTent1D` is bounded above by `1 / 12`. -/
theorem refTent1D_le (t : ℝ) : refTent1D t ≤ 1 / 12 := max_le (by positivity)
  (by linarith [min_le_left (t - 1 / 6) (1 / 3 - t), min_le_right (t - 1 / 6) (1 / 3 - t)])

/-- `refTent1D` vanishes outside `[1 / 6, 1 / 3]`. -/
theorem refTent1D_eq_zero_of_notMem_Icc {t : ℝ} (ht : t ∉ Icc (1 / 6 : ℝ) (1 / 3)) :
    refTent1D t = 0 := by
  rw [refTent1D_def, max_eq_left_iff]; by_cases h1 : 1 / 6 ≤ t
  · exact (min_le_right _ _).trans (by linarith [not_le.mp fun hle ↦ ht ⟨h1, hle⟩])
  · exact (min_le_left _ _).trans (by linarith)

/-- `refTent1D` is `1`-Lipschitz on `ℝ`: `|refTent1D s - refTent1D t| ≤ |s - t|`. -/
theorem abs_refTent1D_sub_le (s t : ℝ) : |refTent1D s - refTent1D t| ≤ |s - t| := by
  rw [refTent1D_def, refTent1D_def]; refine (abs_max_sub_max_le_max _ _ _ _).trans <|
    (max_le_max le_rfl (abs_min_sub_min_le_max _ _ _ _)).trans ?_
  rw [show (s - 1 / 6) - (t - 1 / 6) = s - t by ring,
    show (1 / 3 - s) - (1 / 3 - t) = -(s - t) by ring, abs_neg, sub_self, abs_zero, max_self]
  exact max_le (abs_nonneg _) le_rfl

/-- Two-dimensional tensor-product tent bubble supported inside `refInnerSquare`. -/
noncomputable def refTriangleBubble (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  refTent1D (ξ 0) * refTent1D (ξ 1)

theorem refTriangleBubble_def :
    refTriangleBubble = fun ξ : EuclideanSpace ℝ (Fin 2) ↦ refTent1D (ξ 0) * refTent1D (ξ 1) := rfl

@[simp, grind =] theorem refTriangleBubble_apply (ξ : EuclideanSpace ℝ (Fin 2)) :
    refTriangleBubble ξ = refTent1D (ξ 0) * refTent1D (ξ 1) := rfl

/-- `refTriangleBubble` is everywhere nonnegative. -/
theorem refTriangleBubble_nonneg (ξ : EuclideanSpace ℝ (Fin 2)) : 0 ≤ refTriangleBubble ξ :=
  mul_nonneg (refTent1D_nonneg _) (refTent1D_nonneg _)

/-- `refTriangleBubble` is bounded above by `1 / 144`. -/
theorem refTriangleBubble_le (ξ : EuclideanSpace ℝ (Fin 2)) : refTriangleBubble ξ ≤ 1 / 144 := by
  rw [refTriangleBubble_apply]
  nlinarith [refTent1D_le (ξ 0), refTent1D_le (ξ 1), refTent1D_nonneg (ξ 0), refTent1D_nonneg (ξ 1)]

/-- `refTriangleBubble` vanishes outside `refInnerSquare`. -/
theorem refTriangleBubble_eq_zero_of_notMem_refInnerSquare {ξ : EuclideanSpace ℝ (Fin 2)}
    (h : ξ ∉ refInnerSquare) : refTriangleBubble ξ = 0 := by
  rw [refTriangleBubble_apply]; by_cases h0 : ξ 0 ∈ Icc (1 / 6 : ℝ) (1 / 3)
  · rw [refTent1D_eq_zero_of_notMem_Icc (fun h1 ↦ h ⟨h0, h1⟩), mul_zero]
  · rw [refTent1D_eq_zero_of_notMem_Icc h0, zero_mul]

private lemma abs_refTriangleBubble_sub_le (ξ η : EuclideanSpace ℝ (Fin 2)) :
    |refTriangleBubble ξ - refTriangleBubble η| ≤ (1 / 6) * ‖ξ - η‖ := by
  have hd0 := (abs_refTent1D_sub_le (ξ 0) (η 0)).trans (PiLp.norm_apply_le (ξ - η) 0)
  have hd1 := (abs_refTent1D_sub_le (ξ 1) (η 1)).trans (PiLp.norm_apply_le (ξ - η) 1)
  rw [show refTriangleBubble ξ - refTriangleBubble η =
    refTent1D (ξ 0) * (refTent1D (ξ 1) - refTent1D (η 1)) +
      (refTent1D (ξ 0) - refTent1D (η 0)) * refTent1D (η 1) by simp [refTriangleBubble_apply]; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (refTent1D_nonneg _), abs_of_nonneg (refTent1D_nonneg _)]
  nlinarith [refTent1D_le (ξ 0), refTent1D_le (η 1), abs_nonneg (refTent1D (ξ 0) - refTent1D (η 0)),
    abs_nonneg (refTent1D (ξ 1) - refTent1D (η 1))]

/-- `refTriangleBubble` is globally Lipschitz on `EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitzWith_refTriangleBubble : ∃ L : ℝ≥0, LipschitzWith L refTriangleBubble :=
  ⟨⟨1 / 6, by positivity⟩, LipschitzWith.of_dist_le_mul fun ξ η ↦ by
    rw [Real.dist_eq, dist_eq_norm]; exact abs_refTriangleBubble_sub_le ξ η⟩

/-- `refTriangleBubble` is continuous on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_refTriangleBubble : Continuous refTriangleBubble :=
  lipschitzWith_refTriangleBubble.choose_spec.continuous

private lemma continuous_integral_weighted_sq_sum {ι : Type*} [Fintype ι]
    {w : EuclideanSpace ℝ (Fin 2) → ℝ} (hw : Continuous w)
    {b : ι → EuclideanSpace ℝ (Fin 2) → ℝ} (hb : ∀ i, Continuous (b i)) :
    Continuous (fun v : ι → ℝ ↦ ∫ ξ in refTriangle, w ξ * (∑ i : ι, v i * b i ξ) ^ 2) := by
  have hint : ∀ i j : ι, IntegrableOn (fun ξ ↦ w ξ * (b i ξ * b j ξ)) refTriangle volume :=
    fun i j ↦ (hw.mul ((hb i).mul (hb j))).continuousOn.integrableOn_compact isCompact_refTriangle
  have heq : (fun v : ι → ℝ ↦ ∫ ξ in refTriangle, w ξ * (∑ i : ι, v i * b i ξ) ^ 2) =
      fun v ↦ ∑ i : ι, ∑ j : ι, (v i * v j) * ∫ ξ in refTriangle, w ξ * (b i ξ * b j ξ) := by
    ext v
    have hpt : (fun ξ ↦ w ξ * (∑ i : ι, v i * b i ξ) ^ 2) =
        fun ξ ↦ ∑ i : ι, ∑ j : ι, (v i * v j) * (w ξ * (b i ξ * b j ξ)) := by
      ext ξ; rw [sq, Finset.sum_mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpt, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hint i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hint i j).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  rw [heq]; fun_prop

private lemma exists_weighted_poly_rayleigh (p_s : ℕ) {ι : Type*} [Fintype ι] [Nonempty ι]
    {b : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hb_poly : ∀ i : ι, b i ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) p_s)
    (hb_li : LinearIndependent ℝ b) {w : EuclideanSpace ℝ (Fin 2) → ℝ} (hw_cont : Continuous w)
    {Q : Set (EuclideanSpace ℝ (Fin 2))} (hQ_open : IsOpen Q) (hQ_ne : Q.Nonempty)
    (hQ_sub : Q ⊆ refTriangle) {c_w : ℝ} (hc_w : 0 < c_w) (hw_Q : ∀ ξ ∈ Q, c_w ≤ w ξ)
    (hw_nn : ∀ ξ ∈ refTriangle, 0 ≤ w ξ) :
    ∃ α > 0, ∃ β > 0, ∀ v : ι → ℝ,
      α * (v ⬝ᵥ v) ≤ ∫ ξ in refTriangle, w ξ * (∑ i : ι, v i * b i ξ) ^ 2 ∧
        ∫ ξ in refTriangle, w ξ * (∑ i : ι, v i * b i ξ) ^ 2 ≤ β * (v ⬝ᵥ v) := by
  classical
  have hfin_vol : volume refTriangle ≠ ⊤ := by rw [volume_refTriangle]; exact ENNReal.ofReal_ne_top
  have hb_cont : ∀ i : ι, Continuous (b i) := fun i ↦
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (hb_poly i)).1.continuous
  have hint : ∀ v : ι → ℝ,
      IntegrableOn (fun ξ ↦ w ξ * (∑ i : ι, v i * b i ξ) ^ 2) refTriangle volume := fun v ↦
    (hw_cont.mul (by fun_prop)).continuousOn.integrableOn_compact isCompact_refTriangle
  let Φ : EuclideanSpace ℝ ι → ℝ := fun u ↦ ∫ ξ in refTriangle, w ξ * (∑ i : ι, u i * b i ξ) ^ 2
  have hΦ_cont : Continuous Φ :=
    (continuous_integral_weighted_sq_sum hw_cont hb_cont).comp (PiLp.continuous_ofLp 2 _)
  let u₀ : EuclideanSpace ℝ ι := EuclideanSpace.single (Classical.arbitrary ι) 1
  have hu₀_mem : u₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1 := by simp [u₀]
  obtain ⟨u_min, hu_sphere, hu_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).exists_isMinOn ⟨u₀, hu₀_mem⟩ hΦ_cont.continuousOn
  obtain ⟨u_max, _, hu_max⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).exists_isMaxOn ⟨u₀, hu₀_mem⟩ hΦ_cont.continuousOn
  have hu_norm : ‖u_min‖ = 1 := by simpa [Metric.mem_sphere] using hu_sphere
  let q_min : EuclideanSpace ℝ (Fin 2) → ℝ := ∑ i : ι, u_min i • b i
  have hq_mem : q_min ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) p_s :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (u_min i) (hb_poly i)
  have hq_ne : q_min ≠ 0 := fun h0 ↦ by
    have hall0 := Fintype.linearIndependent_iff.mp hb_li (fun i ↦ u_min i) h0
    have hu0 : u_min = 0 := by ext i; exact hall0 i
    simp [hu0] at hu_norm
  obtain ⟨ξ₀, hξ₀_Q, hξ₀_nz⟩ : ∃ ξ₀ ∈ Q, q_min ξ₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hInt : (interior Q).Nonempty := by rwa [hQ_open.interior_eq]
    exact hq_ne (FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero hInt hq_mem hall)
  let c₀ : ℝ := (q_min ξ₀) ^ 2 / 2; have hc₀_pos : 0 < c₀ := half_pos (sq_pos_of_ne_zero hξ₀_nz)
  have hq_eq : q_min = fun ξ ↦ ∑ i : ι, u_min i * b i ξ := by
    ext ξ; simp [q_min, Finset.sum_apply, smul_eq_mul]
  have hq_cont : Continuous q_min := by rw [hq_eq]; fun_prop
  let U : Set (EuclideanSpace ℝ (Fin 2)) := Q ∩ {ξ | c₀ < (q_min ξ) ^ 2}
  have hU_open : IsOpen U := hQ_open.inter (isOpen_lt continuous_const (hq_cont.pow 2))
  have hU_sub : U ⊆ refTriangle := inter_subset_left.trans hQ_sub
  have hU_fin : volume U ≠ ⊤ := ne_top_of_le_ne_top hfin_vol (measure_mono hU_sub)
  have hU_pos : 0 < volume.real U := ENNReal.toReal_pos
    (hU_open.measure_pos volume ⟨ξ₀, hξ₀_Q, half_lt_self (sq_pos_of_ne_zero hξ₀_nz)⟩).ne' hU_fin
  have hΦ_pos : 0 < Φ u_min := by
    have h1 : (c_w * c₀) * volume.real U ≤ ∫ ξ in U, w ξ * (∑ i : ι, u_min i * b i ξ) ^ 2 := by
      rw [show (c_w * c₀) * volume.real U = ∫ _ in U, c_w * c₀ by
        rw [setIntegral_const, smul_eq_mul, mul_comm]]
      refine setIntegral_mono_on (integrableOn_const hU_fin) ((hint u_min).mono_set hU_sub)
        hU_open.measurableSet fun ξ ⟨hξQ, hξc⟩ ↦ ?_
      change c₀ < (q_min ξ) ^ 2 at hξc; rw [hq_eq] at hξc
      exact mul_le_mul (hw_Q ξ hξQ) hξc.le hc₀_pos.le (hw_nn ξ (hQ_sub hξQ))
    have h2 : ∫ ξ in U, w ξ * (∑ i : ι, u_min i * b i ξ) ^ 2 ≤ Φ u_min :=
      setIntegral_mono_set (hint u_min) (ae_restrict_of_forall_mem measurableSet_refTriangle
        fun ξ hξ ↦ mul_nonneg (hw_nn ξ hξ) (sq_nonneg _)) hU_sub.eventuallySubset
    exact lt_of_lt_of_le (by positivity) (h1.trans h2)
  refine ⟨Φ u_min, hΦ_pos, max (Φ u_max) 1, by positivity, fun v ↦ ?_⟩
  by_cases hv0 : v = 0
  · subst hv0; simp [dotProduct]
  · let u : EuclideanSpace ℝ ι := WithLp.toLp 2 v
    have hun : 0 < ‖u‖ := norm_pos_iff.mpr fun hu ↦ hv0 (congrArg WithLp.ofLp hu)
    have hnorm_sq : ‖u‖ ^ 2 = v ⬝ᵥ v := by rw [PiLp.norm_sq_eq_of_L2]; simp [u, dotProduct, sq]
    have hs_mem : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1 := by
      simp [norm_smul, inv_mul_cancel₀ hun.ne']
    have hΦ_s : Φ (‖u‖⁻¹ • u) = (‖u‖ ^ 2)⁻¹ * Φ u := by
      dsimp only [Φ]
      have hpt : (fun ξ ↦ w ξ * (∑ i : ι, (‖u‖⁻¹ • u) i * b i ξ) ^ 2) =
          fun ξ ↦ (‖u‖ ^ 2)⁻¹ * (w ξ * (∑ i : ι, u i * b i ξ) ^ 2) := by
        ext ξ; rw [show (∑ i : ι, (‖u‖⁻¹ • u) i * b i ξ) = ‖u‖⁻¹ * ∑ i : ι, u i * b i ξ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
            simp [PiLp.smul_apply, mul_assoc], mul_pow, inv_pow]; ring
      rw [hpt, integral_const_mul]
    have hmin_s := isMinOn_iff.mp hu_min _ hs_mem
    have hmax_s := (isMaxOn_iff.mp hu_max _ hs_mem).trans (le_max_left (Φ u_max) 1)
    rw [hΦ_s] at hmin_s hmax_s
    have hm1 := mul_le_mul_of_nonneg_left hmin_s (sq_nonneg ‖u‖)
    have hm2 := mul_le_mul_of_nonneg_left hmax_s (sq_nonneg ‖u‖)
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hun.ne'), one_mul, mul_comm, hnorm_sq]
      at hm1 hm2
    exact ⟨hm1, hm2⟩

/-- **Reference polynomial bubble inverse and Lipschitz stability bounds** on
`Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) p_s`. -/
theorem exists_refTriangleBubble_poly_bounds (p_s : ℕ) :
    ∃ C_bub > 0, ∃ C_lip ≥ 0,
      ∀ q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) p_s,
        (∫ ξ in refTriangle, (q ξ) ^ 2 ≤
          C_bub * ∫ ξ in refTriangle, refTriangleBubble ξ * (q ξ) ^ 2) ∧
        (∀ ξ ∈ refTriangle, ∀ η ∈ refTriangle,
          |refTriangleBubble ξ * q ξ - refTriangleBubble η * q η| ≤
            C_lip * Real.sqrt (∫ ζ in refTriangle, (q ζ) ^ 2) * ‖ξ - η‖) := by
  have hcomp_space : CompactSpace refTriangle := isCompact_iff_compactSpace.mp isCompact_refTriangle
  let P := Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) p_s; let B := Module.finBasis ℝ P
  have hn_pos : 0 < Module.finrank ℝ P := by
    dsimp [P]; rw [Module.finrank_polyFunSubmodule, finrank_euclideanSpace, Fintype.card_fin]
    exact Nat.choose_pos (by omega)
  have hne_fin : Nonempty (Fin (Module.finrank ℝ P)) := ⟨⟨0, hn_pos⟩⟩
  let b : Fin (Module.finrank ℝ P) → EuclideanSpace ℝ (Fin 2) → ℝ := fun i ↦ (B i).1
  have hb_li : LinearIndependent ℝ b := B.linearIndependent.map' P.subtype P.ker_subtype
  let Q : Set (EuclideanSpace ℝ (Fin 2)) :=
    {ξ | ξ 0 ∈ Ioo (5 / 24 : ℝ) (7 / 24) ∧ ξ 1 ∈ Ioo (5 / 24 : ℝ) (7 / 24)}
  have hQ_open : IsOpen Q := (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))
  have hQ_ne : Q.Nonempty := ⟨WithLp.toLp 2 ![1 / 4, 1 / 4], by simp [Q]; norm_num⟩
  have hQ_sub : Q ⊆ refTriangle := fun _ hξ ↦
    ⟨by linarith [hξ.1.1], by linarith [hξ.2.1], by linarith [hξ.1.2, hξ.2.2]⟩
  have hw_Q : ∀ ξ ∈ Q, (1 / 576 : ℝ) ≤ refTriangleBubble ξ := fun ξ hξ ↦ by
    have ht0 : (1 / 24 : ℝ) ≤ refTent1D (ξ 0) :=
      le_max_of_le_right (le_min (by linarith [hξ.1.1]) (by linarith [hξ.1.2]))
    have ht1 : (1 / 24 : ℝ) ≤ refTent1D (ξ 1) :=
      le_max_of_le_right (le_min (by linarith [hξ.2.1]) (by linarith [hξ.2.2]))
    rw [refTriangleBubble_apply]; nlinarith [refTent1D_nonneg (ξ 0), refTent1D_nonneg (ξ 1)]
  obtain ⟨α_bub, hα_pos, _, _, h_bub⟩ := exists_weighted_poly_rayleigh p_s (fun i ↦ (B i).2) hb_li
    continuous_refTriangleBubble hQ_open hQ_ne hQ_sub (by positivity) hw_Q
    (fun ξ _ ↦ refTriangleBubble_nonneg ξ)
  obtain ⟨_, _, β_L2, hβ_pos, h_L2⟩ := exists_weighted_poly_rayleigh p_s (fun i ↦ (B i).2) hb_li
    (w := fun _ ↦ 1) continuous_const isOpen_interior nonempty_interior_refTriangle interior_subset
    zero_lt_one (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one)
  let ιVal : EuclideanSpace ℝ (Fin (Module.finrank ℝ P)) →L[ℝ] C(refTriangle, ℝ) :=
    LinearMap.toContinuousLinearMap ((FiniteElement.polyFunRestrictLM p_s refTriangle).comp
      (B.equivFun.symm.toLinearMap.comp (WithLp.linearEquiv 2 ℝ _).toLinearMap))
  obtain ⟨M, hM_pos, hM_bound⟩ := ιVal.toLinearMap.toContinuousLinearMap.bound
  obtain ⟨C_grad, hCg_nn, hCg⟩ := FiniteElement.exists_fderiv_norm_le_supNormOn_polyFunSubmodule
    p_s isCompact_refTriangle nonempty_interior_refTriangle
  refine ⟨β_L2 * α_bub⁻¹, by positivity, (C_grad + 1 / 6) * M * (Real.sqrt α_bub)⁻¹, by positivity,
    fun q hq ↦ ?_⟩
  let v : Fin (Module.finrank ℝ P) → ℝ := B.equivFun ⟨q, hq⟩
  have hq_sum : ∀ ξ, q ξ = ∑ i, v i * b i ξ := fun ξ ↦ by
    have hrepr := congrArg (fun p : P ↦ p.1 ξ) (B.sum_equivFun ⟨q, hq⟩).symm
    change q ξ = (∑ i, B.equivFun ⟨q, hq⟩ i • B i).1 ξ at hrepr
    rw [hrepr, Submodule.coe_sum]; simp [v, b, Finset.sum_apply, smul_eq_mul]
  have hL2_eq : ∫ ξ in refTriangle, (q ξ) ^ 2 =
      ∫ ξ in refTriangle, (1 : ℝ) * (∑ i, v i * b i ξ) ^ 2 := by simp_rw [one_mul, ← hq_sum]
  have hbub_eq : ∫ ξ in refTriangle, refTriangleBubble ξ * (q ξ) ^ 2 =
      ∫ ξ in refTriangle, refTriangleBubble ξ * (∑ i, v i * b i ξ) ^ 2 := by simp_rw [← hq_sum]
  have hq_cont : Continuous q :=
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hq).1.continuous
  have hbub_le_L2 : ∫ ξ in refTriangle, refTriangleBubble ξ * (q ξ) ^ 2 ≤
      ∫ ξ in refTriangle, (q ξ) ^ 2 :=
    setIntegral_mono_on
      ((continuous_refTriangleBubble.mul (hq_cont.pow 2)).continuousOn.integrableOn_compact
        isCompact_refTriangle) ((hq_cont.pow 2).continuousOn.integrableOn_compact
        isCompact_refTriangle) measurableSet_refTriangle fun ξ _ ↦
        mul_le_of_le_one_left (sq_nonneg _) (by linarith [refTriangleBubble_le ξ])
  have hv_bub : α_bub * (v ⬝ᵥ v) ≤ ∫ ξ in refTriangle, refTriangleBubble ξ * (q ξ) ^ 2 := by
    rw [hbub_eq]; exact (h_bub v).1
  refine ⟨?_, fun ξ hξ η hη ↦ ?_⟩
  · have hm := mul_le_mul_of_nonneg_left hv_bub (inv_nonneg.mpr hα_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul] at hm
    have h2 : ∫ ξ in refTriangle, (q ξ) ^ 2 ≤ β_L2 * (v ⬝ᵥ v) := by rw [hL2_eq]; exact (h_L2 v).2
    exact (h2.trans (mul_le_mul_of_nonneg_left hm hβ_pos.le)).trans_eq (by ring)
  · have hsup_le : FiniteElement.supNormOn refTriangle q ≤
        M * (Real.sqrt α_bub)⁻¹ * Real.sqrt (∫ ζ in refTriangle, (q ζ) ^ 2) := by
      have h1 := FiniteElement.supNormOn_eq_norm_continuousMap
        (FiniteElement.polyFunRestrictLM p_s refTriangle ⟨q, hq⟩) fun _ ↦ rfl
      have hsup_u : FiniteElement.supNormOn refTriangle q ≤ M * ‖WithLp.toLp 2 v‖ := by
        rw [show FiniteElement.supNormOn refTriangle q = ‖ιVal (WithLp.toLp 2 v)‖ by
          simpa [ιVal, v] using h1]; exact hM_bound _
      have hsq_u : ‖WithLp.toLp 2 v‖ ^ 2 ≤
          ((Real.sqrt α_bub)⁻¹ * Real.sqrt (∫ ζ in refTriangle, (q ζ) ^ 2)) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, inv_pow, Real.sq_sqrt hα_pos.le,
          Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
          show (∑ i, ‖(WithLp.toLp 2 v).ofLp i‖ ^ 2) = v ⬝ᵥ v by simp [dotProduct, sq]]
        have hm := mul_le_mul_of_nonneg_left (hv_bub.trans hbub_le_L2) (inv_nonneg.mpr hα_pos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul] at hm
      exact (hsup_u.trans (mul_le_mul_of_nonneg_left (le_of_sq_le_sq hsq_u (by positivity))
        hM_pos.le)).trans_eq (by ring)
    have hq_lip : |q ξ - q η| ≤ C_grad * FiniteElement.supNormOn refTriangle q * ‖ξ - η‖ := by
      simpa [Real.norm_eq_abs] using convex_refTriangle.norm_image_sub_le_of_norm_fderiv_le
        (fun ζ _ ↦
          (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hq).1 ζ)
        (fun ζ hζ ↦ hCg q hq ζ hζ) hη hξ
    have hq_η : |q η| ≤ FiniteElement.supNormOn refTriangle q :=
      FiniteElement.abs_apply_le_supNormOn
        (isCompact_refTriangle.image (continuous_abs.comp hq_cont)).bddAbove hη
    have hbub1 : |refTriangleBubble ξ| ≤ 1 := by
      rw [abs_of_nonneg (refTriangleBubble_nonneg ξ)]; linarith [refTriangleBubble_le ξ]
    have hsplit : |refTriangleBubble ξ * q ξ - refTriangleBubble η * q η| ≤
        |refTriangleBubble ξ| * |q ξ - q η| +
          |refTriangleBubble ξ - refTriangleBubble η| * |q η| := by
      rw [show refTriangleBubble ξ * q ξ - refTriangleBubble η * q η = refTriangleBubble ξ *
        (q ξ - q η) + (refTriangleBubble ξ - refTriangleBubble η) * q η by ring]
      simpa only [abs_mul] using abs_add_le (refTriangleBubble ξ * (q ξ - q η))
        ((refTriangleBubble ξ - refTriangleBubble η) * q η)
    have hstep1 := hsplit.trans (add_le_add (mul_le_mul hbub1 hq_lip (abs_nonneg _) zero_le_one)
      (mul_le_mul (abs_refTriangleBubble_sub_le ξ η) hq_η (abs_nonneg _) (by positivity)))
    have hstep2 : (C_grad + 1 / 6) * FiniteElement.supNormOn refTriangle q * ‖ξ - η‖ ≤
        (C_grad + 1 / 6) * M * (Real.sqrt α_bub)⁻¹ *
          Real.sqrt (∫ ζ in refTriangle, (q ζ) ^ 2) * ‖ξ - η‖ :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsup_le (by positivity))
        (norm_nonneg _)).trans_eq (by ring)
    linarith

end RefTriangleBubble

/-! ### 3. Reference Singular Kernel Integral Bound -/

section SingularKernelBound

/-- **Uniform singular kernel bound on `refTriangle`**: `∫⁻ η in refTriangle, ‖ξ - η‖⁻¹ ≤ 32`. -/
theorem lintegral_refTriangle_inv_dist_le :
    ∀ ξ ∈ refTriangle, ∫⁻ η in refTriangle, ENNReal.ofReal (‖ξ - η‖⁻¹) ≤ ENNReal.ofReal 32 := by
  classical
  intro ξ hξ; let A : ℕ → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun n ↦ {η | (2⁻¹ : ℝ) ^ n ≤ ‖ξ - η‖ ∧ ‖ξ - η‖ < 2 * (2⁻¹ : ℝ) ^ n}
  have hcover : refTriangle ⊆ {ξ} ∪ ⋃ n : ℕ, A n := fun η hη ↦ by
    by_cases hξη : η = ξ
    · exact Or.inl (mem_singleton_iff.mpr hξη)
    · refine Or.inr (mem_iUnion.mpr ?_)
      have hpos : 0 < ‖ξ - η‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hξη))
      have hlt2 : ‖ξ - η‖ < 2 := by
        have hsq : ‖ξ - η‖ ^ 2 < 2 ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp only [PiLp.sub_apply, Real.norm_eq_abs,
            sq_abs]; nlinarith [hξ.1, hξ.2.1, hξ.2.2, hη.1, hη.2.1, hη.2.2]
        nlinarith [norm_nonneg (ξ - η)]
      obtain ⟨k, hk⟩ := exists_nat_gt (‖ξ - η‖⁻¹)
      have hpow : ‖ξ - η‖⁻¹ < (2 : ℝ) ^ k := hk.trans_le (by exact_mod_cast Nat.lt_two_pow_self.le)
      have hex : ∃ n : ℕ, (2⁻¹ : ℝ) ^ n ≤ ‖ξ - η‖ :=
        ⟨k, by rw [inv_pow]; exact (inv_le_comm₀ (by positivity) hpos).mpr hpow.le⟩
      let n := Nat.find hex; refine ⟨n, Nat.find_spec hex, ?_⟩
      rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
      · simpa [hn0] using hlt2
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
        have hnot : ‖ξ - η‖ < (2⁻¹ : ℝ) ^ m := not_le.mp (Nat.find_min hex (by omega))
        rwa [show 2 * (2⁻¹ : ℝ) ^ n = (2⁻¹ : ℝ) ^ m by rw [hm, pow_succ]; ring]
  have hsing_zero : volume ({ξ} : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
    refine measure_mono_null (s := {ξ}) (t := {η | η 0 ∈ Icc (ξ 0) (ξ 0) ∧ η 1 ∈ Icc (ξ 1) (ξ 1)})
      (fun η hη ↦ by rw [mem_singleton_iff.mp hη]; simp) ?_; rw [volume_coordRect le_rfl]; simp
  have hAn_bound : ∀ n : ℕ,
      ∫⁻ η in A n, ENNReal.ofReal (‖ξ - η‖⁻¹) ≤ ENNReal.ofReal (16 * (1 / 2 : ℝ) ^ n) := fun n ↦ by
    let r : ℝ := 2 * (2⁻¹ : ℝ) ^ n; have hr_nn : 0 ≤ r := by positivity
    have hAn_vol : volume (A n) ≤ ENNReal.ofReal (16 * (4⁻¹ : ℝ) ^ n) := by
      refine (measure_mono (t := {η | η 0 ∈ Icc (ξ 0 - r) (ξ 0 + r) ∧
        η 1 ∈ Icc (ξ 1 - r) (ξ 1 + r)}) fun η hη ↦ ?_).trans ?_
      · have h0 := abs_le.mp ((PiLp.norm_apply_le (ξ - η) 0).trans hη.2.le)
        have h1 := abs_le.mp ((PiLp.norm_apply_le (ξ - η) 1).trans hη.2.le)
        simp only [PiLp.sub_apply] at h0 h1; dsimp only [r]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rw [volume_coordRect (by linarith), show ((ξ 0 + r) - (ξ 0 - r)) * ((ξ 1 + r) - (ξ 1 - r)) =
          16 * ((2⁻¹ : ℝ) ^ n) ^ 2 by dsimp [r]; ring,
          show ((2⁻¹ : ℝ) ^ n) ^ 2 = (4⁻¹ : ℝ) ^ n by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    calc ∫⁻ η in A n, ENNReal.ofReal (‖ξ - η‖⁻¹) ≤ ∫⁻ _ in A n, ENNReal.ofReal ((2 : ℝ) ^ n) :=
          setLIntegral_mono' ((isClosed_le continuous_const
            (continuous_const.sub continuous_id).norm).measurableSet.inter
            (isOpen_lt (continuous_const.sub continuous_id).norm continuous_const).measurableSet)
            fun _ hη ↦ ENNReal.ofReal_le_ofReal (by
              simpa [inv_pow] using inv_anti₀ (by positivity) hη.1)
      _ = ENNReal.ofReal ((2 : ℝ) ^ n) * volume (A n) := by simp
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ n) * ENNReal.ofReal (16 * (4⁻¹ : ℝ) ^ n) := by gcongr
      _ = ENNReal.ofReal (16 * (1 / 2 : ℝ) ^ n) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
          have hc : (2 : ℝ) ^ n * (4⁻¹ : ℝ) ^ n = (1 / 2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
          linear_combination 16 * hc
  calc ∫⁻ η in refTriangle, ENNReal.ofReal (‖ξ - η‖⁻¹)
      ≤ (∫⁻ η in {ξ}, ENNReal.ofReal (‖ξ - η‖⁻¹)) +
          ∫⁻ η in ⋃ n : ℕ, A n, ENNReal.ofReal (‖ξ - η‖⁻¹) :=
        (lintegral_mono_set hcover).trans (lintegral_union_le _ _ _)
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (16 * (1 / 2 : ℝ) ^ n) := by
        rw [Measure.restrict_eq_zero.mpr hsing_zero, lintegral_zero_measure, zero_add]
        exact (lintegral_iUnion_le _ _).trans (tsum_le_tsum hAn_bound)
    _ = ENNReal.ofReal 32 := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
          (summable_geometric_two.mul_left 16), tsum_mul_left, tsum_geometric_two]; norm_num

end SingularKernelBound

/-! ### 4. Shape-Regular 2D Surface Triangulation and Surface Measures -/

/-- Surface measure on a single triangle patch in `EuclideanSpace ℝ (Fin 3)` pushed forward from
`refTriangle` along `chart` with area Jacobian density `J`. -/
noncomputable def trianglePatchMeasure (chart : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (J : EuclideanSpace ℝ (Fin 2) → ℝ) : Measure (EuclideanSpace ℝ (Fin 3)) :=
  ((volume.restrict refTriangle).withDensity fun ξ ↦ ENNReal.ofReal (J ξ)).map chart

theorem trianglePatchMeasure_def (chart : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (J : EuclideanSpace ℝ (Fin 2) → ℝ) : trianglePatchMeasure chart J =
      ((volume.restrict refTriangle).withDensity fun ξ ↦ ENNReal.ofReal (J ξ)).map chart := rfl

/-- Shape-regular triangulation of a two-dimensional surface in `EuclideanSpace ℝ (Fin 3)` into
`N_s` bi-Lipschitz triangle patches parameterized over `refTriangle`. -/
structure SurfaceTriangulation (N_s : ℕ) where
  /-- Characteristic mesh width `h_s > 0` of the surface triangulation. -/
  meshWidth : ℝ
  /-- Strict positivity of `meshWidth`. -/
  meshWidth_pos : 0 < meshWidth
  /-- Patch parametrizations mapping `refTriangle ⊂ ℝ²` into `ℝ³`. -/
  chart : Fin N_s → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)
  /-- Continuity of each patch parametrization `chart k`. -/
  continuous_chart : ∀ k : Fin N_s, Continuous (chart k)
  /-- Surface area Jacobian factor on `refTriangle` for each patch `k`. -/
  jacobian : Fin N_s → EuclideanSpace ℝ (Fin 2) → ℝ
  /-- Borel measurability of each Jacobian factor `jacobian k`. -/
  measurable_jacobian : ∀ k : Fin N_s, Measurable (jacobian k)
  /-- Lower bi-Lipschitz constant of the scaled charts. -/
  lipLower : ℝ
  /-- Upper bi-Lipschitz constant of the scaled charts. -/
  lipUpper : ℝ
  /-- Strict positivity of `lipLower`. -/
  lipLower_pos : 0 < lipLower
  /-- Uniform `meshWidth`-scaled bi-Lipschitz bounds of `chart k` on `refTriangle`. -/
  chart_biLipschitz : ∀ (k : Fin N_s), ∀ ξ ∈ refTriangle, ∀ η ∈ refTriangle,
    lipLower * meshWidth * ‖ξ - η‖ ≤ ‖chart k ξ - chart k η‖ ∧
      ‖chart k ξ - chart k η‖ ≤ lipUpper * meshWidth * ‖ξ - η‖
  /-- Lower shape-regularity constant for `jacobian k / meshWidth ^ 2`. -/
  jacLower : ℝ
  /-- Upper shape-regularity constant for `jacobian k / meshWidth ^ 2`. -/
  jacUpper : ℝ
  /-- Strict positivity of `jacLower`. -/
  jacLower_pos : 0 < jacLower
  /-- Uniform `meshWidth ^ 2`-scaled two-sided bounds on `jacobian k` over `refTriangle`. -/
  jacobian_bounds : ∀ (k : Fin N_s), ∀ ξ ∈ refTriangle,
    jacLower * meshWidth ^ 2 ≤ jacobian k ξ ∧ jacobian k ξ ≤ jacUpper * meshWidth ^ 2
  /-- Distinct patches have interior images disjoint from closed patch images. -/
  patch_interior_disjoint : ∀ {k k' : Fin N_s}, k ≠ k' →
    Disjoint (chart k '' interior refTriangle) (chart k' '' refTriangle)
  /-- Uniform separation constant between `refInnerSquare` of one patch and other patches. -/
  collarSep : ℝ
  /-- Strict positivity of `collarSep`. -/
  collarSep_pos : 0 < collarSep
  /-- Uniform `meshWidth`-scaled separation from `chart k '' refInnerSquare` to other patches. -/
  collar_separation : ∀ {k k' : Fin N_s}, k ≠ k' → ∀ ξ ∈ refInnerSquare, ∀ η ∈ refTriangle,
    collarSep * meshWidth ≤ ‖chart k ξ - chart k' η‖
  /-- Upper 2-Ahlfors regularity constant for the global surface measure. -/
  ahlforsUpper : ℝ
  /-- Strict positivity of `ahlforsUpper`. -/
  ahlforsUpper_pos : 0 < ahlforsUpper
  /-- Upper 2-Ahlfors ball-area bound `σ(B(x, r)) ≤ ahlforsUpper * r ^ 2` for `r > 0`. -/
  ahlfors_upper : ∀ (x : EuclideanSpace ℝ (Fin 3)) {r : ℝ}, 0 < r →
    (Measure.sum fun k ↦ trianglePatchMeasure (chart k) (jacobian k)) (Metric.ball x r) ≤
      ENNReal.ofReal (ahlforsUpper * r ^ 2)

namespace SurfaceTriangulation

variable {N_s : ℕ} (T : SurfaceTriangulation N_s)

/-- Surface measure supported on the `k`-th triangle patch of `T`. -/
noncomputable def patchMeasure (k : Fin N_s) : Measure (EuclideanSpace ℝ (Fin 3)) :=
  trianglePatchMeasure (T.chart k) (T.jacobian k)

theorem patchMeasure_def (k : Fin N_s) :
    T.patchMeasure k = trianglePatchMeasure (T.chart k) (T.jacobian k) := rfl

/-- Global surface measure on `T`, defined as the sum of `T.patchMeasure k` over `k : Fin N_s`. -/
noncomputable def surfaceMeasure : Measure (EuclideanSpace ℝ (Fin 3)) := Measure.sum T.patchMeasure

theorem surfaceMeasure_def : T.surfaceMeasure = Measure.sum T.patchMeasure := rfl

/-- Upper 2-Ahlfors ball-area bound phrased directly for `T.surfaceMeasure`. -/
theorem surfaceMeasure_ball_le (x : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    T.surfaceMeasure (Metric.ball x r) ≤ ENNReal.ofReal (T.ahlforsUpper * r ^ 2) :=
  T.ahlfors_upper x hr

/-- Explicit Lebesgue integral formula for `T.patchMeasure k s` on any measurable set `s`. -/
theorem patchMeasure_apply (k : Fin N_s) {s : Set (EuclideanSpace ℝ (Fin 3))}
    (hs : MeasurableSet s) : T.patchMeasure k s =
      ∫⁻ ξ in refTriangle ∩ T.chart k ⁻¹' s, ENNReal.ofReal (T.jacobian k ξ) := by
  rw [T.patchMeasure_def, trianglePatchMeasure_def,
    Measure.map_apply (T.continuous_chart k).measurable hs,
    withDensity_apply _ (hs.preimage (T.continuous_chart k).measurable),
    Measure.restrict_restrict (hs.preimage (T.continuous_chart k).measurable), inter_comm]

private lemma isClosed_image_chart_refTriangle (k : Fin N_s) :
    IsClosed (T.chart k '' refTriangle) :=
  (isCompact_refTriangle.image (T.continuous_chart k)).isClosed

/-- Every patch measure `T.patchMeasure k` is a finite Borel measure on `ℝ³`. -/
instance instIsFiniteMeasurePatchMeasure (k : Fin N_s) : IsFiniteMeasure (T.patchMeasure k) := by
  refine ⟨?_⟩; rw [T.patchMeasure_apply k MeasurableSet.univ, preimage_univ, inter_univ]
  refine (setLIntegral_mono' measurableSet_refTriangle fun ξ hξ ↦
    ENNReal.ofReal_le_ofReal (T.jacobian_bounds k ξ hξ).2).trans_lt ?_
  rw [setLIntegral_const, volume_refTriangle]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- The global surface measure `T.surfaceMeasure` is a finite Borel measure on `ℝ³`. -/
instance instIsFiniteMeasureSurfaceMeasure : IsFiniteMeasure T.surfaceMeasure := by
  refine ⟨?_⟩; rw [T.surfaceMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun k _ ↦ measure_lt_top (T.patchMeasure k) univ

/-- Each patch parametrization `T.chart k` is injective on `refTriangle`. -/
theorem chart_injOn_refTriangle (k : Fin N_s) : InjOn (T.chart k) refTriangle :=
  fun ξ hξ η hη h ↦ by
    have hbi := (T.chart_biLipschitz k ξ hξ η hη).1; rw [h, sub_self, norm_zero] at hbi
    exact sub_eq_zero.mp (norm_le_zero_iff.mp
      (nonpos_of_mul_nonpos_right hbi (mul_pos T.lipLower_pos T.meshWidth_pos)))

/-- Change-of-variables formula for the `ℝ≥0∞`-valued Lebesgue integral over `T.patchMeasure k`. -/
theorem lintegral_patchMeasure (k : Fin N_s) {g : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞}
    (hg : Measurable g) : ∫⁻ x, g x ∂T.patchMeasure k =
      ∫⁻ ξ in refTriangle, ENNReal.ofReal (T.jacobian k ξ) * g (T.chart k ξ) := by
  have hJ : Measurable fun ξ ↦ ENNReal.ofReal (T.jacobian k ξ) :=
    ENNReal.measurable_ofReal.comp (T.measurable_jacobian k)
  have hgc : Measurable fun ξ ↦ g (T.chart k ξ) := hg.comp (T.continuous_chart k).measurable
  rw [T.patchMeasure_def, trianglePatchMeasure_def,
    lintegral_map hg (T.continuous_chart k).measurable,
    lintegral_withDensity_eq_lintegral_mul _ hJ hgc]; rfl

/-- Change-of-variables formula for the real-valued Bochner integral over `T.patchMeasure k`. -/
theorem integral_patchMeasure (k : Fin N_s) {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : AEStronglyMeasurable f (T.patchMeasure k)) :
    ∫ x, f x ∂T.patchMeasure k = ∫ ξ in refTriangle, T.jacobian k ξ * f (T.chart k ξ) := by
  have hJ : Measurable fun ξ ↦ ENNReal.ofReal (T.jacobian k ξ) :=
    ENNReal.measurable_ofReal.comp (T.measurable_jacobian k)
  rw [T.patchMeasure_def, trianglePatchMeasure_def] at hf ⊢
  rw [integral_map (T.continuous_chart k).aemeasurable hf,
    integral_withDensity_eq_integral_toReal_smul hJ
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_refTriangle fun ξ hξ ↦ ?_
  have hJ_nn : 0 ≤ T.jacobian k ξ :=
    le_trans (mul_nonneg T.jacLower_pos.le (sq_nonneg _)) (T.jacobian_bounds k ξ hξ).1
  simp [smul_eq_mul, ENNReal.toReal_ofReal hJ_nn]

/-- `T.patchMeasure k` vanishes outside `T.chart k '' refTriangle`. -/
theorem patchMeasure_compl_image_eq_zero (k : Fin N_s) :
    T.patchMeasure k (T.chart k '' refTriangle)ᶜ = 0 := by
  rw [T.patchMeasure_apply k (T.isClosed_image_chart_refTriangle k).measurableSet.compl,
    show refTriangle ∩ T.chart k ⁻¹' (T.chart k '' refTriangle)ᶜ = ∅ by
      ext ξ; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_image, mem_empty_iff_false,
        iff_false, not_and, not_not]; exact fun hξ ↦ ⟨ξ, hξ, rfl⟩]; simp

/-- Distinct patches have null measure overlap under `T.patchMeasure`. -/
theorem patchMeasure_image_other_eq_zero {k k' : Fin N_s} (hne : k ≠ k') :
    T.patchMeasure k' (T.chart k '' refTriangle) = 0 := by
  rw [T.patchMeasure_apply k' (T.isClosed_image_chart_refTriangle k).measurableSet]
  have hzero : volume (refTriangle ∩ T.chart k' ⁻¹' (T.chart k '' refTriangle)) = 0 :=
    measure_mono_null (t := refTriangle \ interior refTriangle) (fun ξ h ↦ ⟨h.1, fun hint ↦
      Set.disjoint_left.mp (T.patch_interior_disjoint hne.symm) ⟨ξ, hint, rfl⟩ h.2⟩)
      volume_refTriangle_diff_interior
  rw [Measure.restrict_eq_zero.mpr hzero, lintegral_zero_measure]

private lemma integrableOn_jacobian (k : Fin N_s) :
    IntegrableOn (T.jacobian k) refTriangle volume := by
  have hfin : volume refTriangle < ⊤ := by rw [volume_refTriangle]; exact ENNReal.ofReal_lt_top
  have hfin_r : IsFiniteMeasure (volume.restrict refTriangle) := ⟨by simp [hfin]⟩
  refine MemLp.integrable le_rfl (MemLp.of_bound (T.measurable_jacobian k).aestronglyMeasurable
    (T.jacUpper * T.meshWidth ^ 2) <| ae_restrict_of_forall_mem measurableSet_refTriangle
    fun ξ hξ ↦ ?_)
  have hJ_nn : 0 ≤ T.jacobian k ξ :=
    le_trans (mul_nonneg T.jacLower_pos.le (sq_nonneg _)) (T.jacobian_bounds k ξ hξ).1
  rw [Real.norm_eq_abs, abs_of_nonneg hJ_nn]; exact (T.jacobian_bounds k ξ hξ).2

private lemma patchMeasure_real_univ_eq_integral (k : Fin N_s) :
    (T.patchMeasure k).real univ = ∫ ξ in refTriangle, T.jacobian k ξ := by
  rw [show (T.patchMeasure k).real univ =
    ∫ _ : EuclideanSpace ℝ (Fin 3), (1 : ℝ) ∂T.patchMeasure k by simp,
    T.integral_patchMeasure k aestronglyMeasurable_const]; simp

/-- Lower patch area bound `(T.jacLower / 2) * T.meshWidth ^ 2 ≤ (T.patchMeasure k).real univ`. -/
theorem le_patchMeasure_real_univ (k : Fin N_s) :
    (T.jacLower / 2) * T.meshWidth ^ 2 ≤ (T.patchMeasure k).real univ := by
  have hfin : volume refTriangle ≠ ⊤ := by rw [volume_refTriangle]; exact ENNReal.ofReal_ne_top
  rw [T.patchMeasure_real_univ_eq_integral k,
    show (T.jacLower / 2) * T.meshWidth ^ 2 = ∫ _ in refTriangle, T.jacLower * T.meshWidth ^ 2 by
      rw [setIntegral_const, smul_eq_mul, volume_real_refTriangle]; ring]
  exact setIntegral_mono_on (integrableOn_const hfin) (T.integrableOn_jacobian k)
    measurableSet_refTriangle fun ξ hξ ↦ (T.jacobian_bounds k ξ hξ).1

/-- Upper patch area bound `(T.patchMeasure k).real univ ≤ (T.jacUpper / 2) * T.meshWidth ^ 2`. -/
theorem patchMeasure_real_univ_le (k : Fin N_s) :
    (T.patchMeasure k).real univ ≤ (T.jacUpper / 2) * T.meshWidth ^ 2 := by
  have hfin : volume refTriangle ≠ ⊤ := by rw [volume_refTriangle]; exact ENNReal.ofReal_ne_top
  rw [T.patchMeasure_real_univ_eq_integral k,
    show (T.jacUpper / 2) * T.meshWidth ^ 2 = ∫ _ in refTriangle, T.jacUpper * T.meshWidth ^ 2 by
      rw [setIntegral_const, smul_eq_mul, volume_real_refTriangle]; ring]
  exact setIntegral_mono_on (T.integrableOn_jacobian k) (integrableOn_const hfin)
    measurableSet_refTriangle fun ξ hξ ↦ (T.jacobian_bounds k ξ hξ).2

/-- On any nonempty triangulation (`0 < N_s`), `T.meshWidth` is controlled by total surface area. -/
theorem meshWidth_le_sqrt_surfaceMeasure (hN : 0 < N_s) :
    T.meshWidth ≤ Real.sqrt (2 * T.surfaceMeasure.real univ / T.jacLower) := by
  let k₀ : Fin N_s := ⟨0, hN⟩
  have hle_sum : (T.patchMeasure k₀).real univ ≤ T.surfaceMeasure.real univ := by
    refine ENNReal.toReal_mono (measure_ne_top T.surfaceMeasure univ) ?_
    rw [T.surfaceMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    exact Finset.single_le_sum (f := fun b ↦ (T.patchMeasure b) univ)
      (fun _ _ ↦ zero_le) (Finset.mem_univ k₀)
  have hlow := (T.le_patchMeasure_real_univ k₀).trans hle_sum
  rw [← Real.sqrt_sq T.meshWidth_pos.le]
  exact Real.sqrt_le_sqrt ((le_div_iff₀ T.jacLower_pos).mpr (by linarith))

/-! ### 5. Pushforward Piecewise-Polynomial Spatial Basis and Automatic Rayleigh Bounds -/

/-- Elementwise pushforward of `ψ_ref` onto patch `k` of `T`, extended by zero outside patch `k`. -/
noncomputable def pushforwardBasis {κ_s : Type*} (ψ_ref : κ_s → EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : Fin N_s) (m : κ_s) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  by classical exact if hx : x ∈ T.chart k '' refTriangle then ψ_ref m hx.choose else 0

theorem pushforwardBasis_def {κ_s : Type*} (ψ_ref : κ_s → EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : Fin N_s) (m : κ_s) (x : EuclideanSpace ℝ (Fin 3)) :
    T.pushforwardBasis ψ_ref k m x =
      by classical exact if hx : x ∈ T.chart k '' refTriangle then ψ_ref m hx.choose else 0 := rfl

@[simp, grind =] theorem pushforwardBasis_chart_apply {κ_s : Type*}
    (ψ_ref : κ_s → EuclideanSpace ℝ (Fin 2) → ℝ) (k : Fin N_s) (m : κ_s)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ refTriangle) :
    T.pushforwardBasis ψ_ref k m (T.chart k ξ) = ψ_ref m ξ := by
  classical have hx : T.chart k ξ ∈ T.chart k '' refTriangle := ⟨ξ, hξ, rfl⟩
  rw [T.pushforwardBasis_def]; simp only [hx, ↓reduceDIte]
  rw [T.chart_injOn_refTriangle k hx.choose_spec.1 hξ hx.choose_spec.2]

/-- `T.pushforwardBasis ψ_ref k m` vanishes outside `T.chart k '' refTriangle`. -/
theorem pushforwardBasis_of_notMem {κ_s : Type*} (ψ_ref : κ_s → EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : Fin N_s) (m : κ_s) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ T.chart k '' refTriangle) :
    T.pushforwardBasis ψ_ref k m x = 0 := by
  classical rw [T.pushforwardBasis_def]; simp only [hx, ↓reduceDIte]

/-- `T.pushforwardBasis ψ_ref k m` vanishes `T.patchMeasure k'`-a.e. for every `k' ≠ k`. -/
theorem pushforwardBasis_ae_zero_of_ne {κ_s : Type*} (ψ_ref : κ_s → EuclideanSpace ℝ (Fin 2) → ℝ)
    {k k' : Fin N_s} (hne : k ≠ k') (m : κ_s) :
    ∀ᵐ x ∂T.patchMeasure k', T.pushforwardBasis ψ_ref k m x = 0 := by
  rw [ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) (T.patchMeasure_image_other_eq_zero hne)
  by_contra hnot; exact hx (T.pushforwardBasis_of_notMem ψ_ref k m hnot)

/-- If `ψ_ref m` is continuous on `refTriangle`, `T.pushforwardBasis ψ_ref k m` is measurable. -/
theorem measurable_pushforwardBasis {κ_s : Type*} {ψ_ref : κ_s → EuclideanSpace ℝ (Fin 2) → ℝ}
    (k : Fin N_s) (m : κ_s) (hψ : ContinuousOn (ψ_ref m) refTriangle) :
    Measurable (T.pushforwardBasis ψ_ref k m) := by
  classical
  let K : Set (EuclideanSpace ℝ (Fin 3)) := T.chart k '' refTriangle
  have hcomp_ref : CompactSpace refTriangle := isCompact_iff_compactSpace.mp isCompact_refTriangle
  let e_bij : refTriangle ≃ K := (T.chart_injOn_refTriangle k).bijOn_image.equiv
  have he_cont : Continuous e_bij :=
    ((T.continuous_chart k).comp continuous_subtype_val).subtype_mk _
  let e_homeo : refTriangle ≃ₜ K := he_cont.homeoOfEquivCompactToT2
  have hcontOn : ContinuousOn (T.pushforwardBasis ψ_ref k m) K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : K.domRestrict (T.pushforwardBasis ψ_ref k m) =
        (refTriangle.domRestrict (ψ_ref m)) ∘ e_homeo.symm := by
      ext y; let ξ := e_homeo.symm y
      have hchart : T.chart k ξ.1 = y.1 := congrArg Subtype.val (e_homeo.apply_symm_apply y)
      change T.pushforwardBasis ψ_ref k m y.1 = ψ_ref m ξ.1
      rw [← hchart, T.pushforwardBasis_chart_apply ψ_ref k m ξ.2]
    rw [hfun]; exact (continuousOn_iff_continuous_domRestrict.mp hψ).comp e_homeo.symm.continuous
  have hpw : T.pushforwardBasis ψ_ref k m =
      K.piecewise (T.pushforwardBasis ψ_ref k m) (fun _ ↦ 0) := by
    ext x; by_cases hx : x ∈ K
    · simp [piecewise, hx]
    · simp [piecewise, hx, T.pushforwardBasis_of_notMem ψ_ref k m hx]
  rw [hpw]; exact hcontOn.measurable_piecewise continuousOn_const
    (T.isClosed_image_chart_refTriangle k).measurableSet

private lemma exists_norm_pushforwardBasis_le {κ_s : Type*}
    {ψ_ref : κ_s → EuclideanSpace ℝ (Fin 2) → ℝ} (k : Fin N_s) (m : κ_s)
    (hψ : ContinuousOn (ψ_ref m) refTriangle) :
    ∃ B : ℝ, ∀ x : EuclideanSpace ℝ (Fin 3), ‖T.pushforwardBasis ψ_ref k m x‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_refTriangle.image_of_continuousOn hψ.norm).bddAbove
  refine ⟨max B 0, fun x ↦ ?_⟩; by_cases hx : x ∈ T.chart k '' refTriangle
  · obtain ⟨ξ, hξ, rfl⟩ := hx; rw [T.pushforwardBasis_chart_apply ψ_ref k m hξ]
    exact (hB ⟨ξ, hξ, rfl⟩).trans (le_max_left B 0)
  · rw [T.pushforwardBasis_of_notMem ψ_ref k m hx, norm_zero]; exact le_max_right B 0

/-- `T.pushforwardBasis ψ_ref k m` belongs to `L^2(T.patchMeasure k)`. -/
theorem memLp_pushforwardBasis_patchMeasure {κ_s : Type*}
    {ψ_ref : κ_s → EuclideanSpace ℝ (Fin 2) → ℝ} (k : Fin N_s) (m : κ_s)
    (hψ : ContinuousOn (ψ_ref m) refTriangle) :
    MemLp (T.pushforwardBasis ψ_ref k m) 2 (T.patchMeasure k) := by
  obtain ⟨B, hB⟩ := T.exists_norm_pushforwardBasis_le k m hψ
  exact MemLp.of_bound (T.measurable_pushforwardBasis k m hψ).aestronglyMeasurable B
    (Filter.Eventually.of_forall hB)

/-- `T.pushforwardBasis ψ_ref k m` belongs to `L^2(T.surfaceMeasure)`. -/
theorem memLp_pushforwardBasis_surfaceMeasure {κ_s : Type*}
    {ψ_ref : κ_s → EuclideanSpace ℝ (Fin 2) → ℝ} (k : Fin N_s) (m : κ_s)
    (hψ : ContinuousOn (ψ_ref m) refTriangle) :
    MemLp (T.pushforwardBasis ψ_ref k m) 2 T.surfaceMeasure := by
  obtain ⟨B, hB⟩ := T.exists_norm_pushforwardBasis_le k m hψ
  exact MemLp.of_bound (T.measurable_pushforwardBasis k m hψ).aestronglyMeasurable B
    (Filter.Eventually.of_forall hB)

end SurfaceTriangulation

/-- **Automatic spatial Rayleigh quotient bounds** from linear independence of the reference
polynomial basis `ψ_ref` on `refTriangle`. -/
theorem exists_spatial_rayleigh_of_linearIndependent (p_s : ℕ) {κ_s : Type*} [Fintype κ_s]
    {ψ_ref : κ_s → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ_poly : ∀ m : κ_s, ψ_ref m ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) p_s)
    (hψ_li : LinearIndependent ℝ ψ_ref) {c_J C_J : ℝ} (hc_J : 0 < c_J) (hC_J : 0 < C_J) :
    ∃ a_s > 0, ∃ b_s > 0, ∀ (N_s : ℕ) (T : SurfaceTriangulation N_s),
      c_J ≤ T.jacLower → T.jacUpper ≤ C_J → ∀ (k : Fin N_s) (v : κ_s → ℝ),
        a_s * T.meshWidth ^ 2 * (v ⬝ᵥ v) ≤
          ∫ x, (∑ m : κ_s, v m * T.pushforwardBasis ψ_ref k m x) ^ 2 ∂T.patchMeasure k ∧
        ∫ x, (∑ m : κ_s, v m * T.pushforwardBasis ψ_ref k m x) ^ 2 ∂T.patchMeasure k ≤
          b_s * T.meshWidth ^ 2 * (v ⬝ᵥ v) := by
  classical
  have hψ_cont : ∀ m : κ_s, Continuous (ψ_ref m) := fun m ↦
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (hψ_poly m)).1.continuous
  by_cases hκ : IsEmpty κ_s
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun _ T _ _ k v ↦ ?_⟩
    have hv0 : v ⬝ᵥ v = 0 := by simp [dotProduct]
    have hsum0 : (fun x ↦ (∑ m : κ_s, v m * T.pushforwardBasis ψ_ref k m x) ^ 2) = fun _ ↦ 0 := by
      ext; simp
    rw [hv0, hsum0, integral_zero]; simp
  · rw [not_isEmpty_iff] at hκ
    have hfin_vol : volume refTriangle < ⊤ := by
      rw [volume_refTriangle]; exact ENNReal.ofReal_lt_top
    obtain ⟨α, hα_pos, β, hβ_pos, h_ray⟩ := exists_weighted_poly_rayleigh p_s hψ_poly hψ_li
      (w := fun _ ↦ 1) continuous_const isOpen_interior nonempty_interior_refTriangle
      interior_subset zero_lt_one (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one)
    refine ⟨c_J * α, by positivity, C_J * β, by positivity, fun _ T hc_low hC_upp k v ↦ ?_⟩
    have hg_meas : Measurable (fun x ↦ (∑ m : κ_s, v m * T.pushforwardBasis ψ_ref k m x) ^ 2) :=
      (Finset.measurable_sum _ fun m _ ↦ measurable_const.mul
        (T.measurable_pushforwardBasis k m (hψ_cont m).continuousOn)).pow_const 2
    have hpull : ∫ x, (∑ m : κ_s, v m * T.pushforwardBasis ψ_ref k m x) ^ 2 ∂T.patchMeasure k =
        ∫ ξ in refTriangle, T.jacobian k ξ * (∑ m : κ_s, v m * ψ_ref m ξ) ^ 2 := by
      rw [T.integral_patchMeasure k hg_meas.aestronglyMeasurable]
      refine setIntegral_congr_fun measurableSet_refTriangle fun ξ hξ ↦ ?_
      congr 2; exact Finset.sum_congr rfl fun m _ ↦ by
        rw [T.pushforwardBasis_chart_apply ψ_ref k m hξ]
    rw [hpull]
    have hcomb_cont : Continuous (fun ξ ↦ (∑ m : κ_s, v m * ψ_ref m ξ) ^ 2) := by fun_prop
    have hint_sq : IntegrableOn (fun ξ ↦ (∑ m : κ_s, v m * ψ_ref m ξ) ^ 2) refTriangle volume :=
      hcomb_cont.continuousOn.integrableOn_compact isCompact_refTriangle
    have hint_J_sq : IntegrableOn
        (fun ξ ↦ T.jacobian k ξ * (∑ m : κ_s, v m * ψ_ref m ξ) ^ 2) refTriangle volume := by
      obtain ⟨B, hB⟩ := (isCompact_refTriangle.image hcomb_cont).bddAbove
      have hfin_r : IsFiniteMeasure (volume.restrict refTriangle) := ⟨by simp [hfin_vol]⟩
      refine MemLp.integrable le_rfl (MemLp.of_bound
        ((T.measurable_jacobian k).mul hcomb_cont.measurable).aestronglyMeasurable
        (C_J * T.meshWidth ^ 2 * max B 0) <| ae_restrict_of_forall_mem measurableSet_refTriangle
        fun ξ hξ ↦ ?_)
      have hJ_nn : 0 ≤ T.jacobian k ξ :=
        le_trans (mul_nonneg T.jacLower_pos.le (sq_nonneg _)) (T.jacobian_bounds k ξ hξ).1
      have hJ_le : T.jacobian k ξ ≤ C_J * T.meshWidth ^ 2 :=
        (T.jacobian_bounds k ξ hξ).2.trans (mul_le_mul_of_nonneg_right hC_upp (sq_nonneg _))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hJ_nn, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul hJ_le ((hB ⟨ξ, hξ, rfl⟩).trans (le_max_left B 0))
        (sq_nonneg _) (by positivity)
    have h1 := (h_ray v).1; have h2 := (h_ray v).2; simp only [one_mul] at h1 h2
    have hlow_int : ∫ ξ in refTriangle, (c_J * T.meshWidth ^ 2) * (∑ m : κ_s, v m * ψ_ref m ξ) ^ 2 ≤
        ∫ ξ in refTriangle, T.jacobian k ξ * (∑ m : κ_s, v m * ψ_ref m ξ) ^ 2 :=
      setIntegral_mono_on (hint_sq.const_mul _) hint_J_sq measurableSet_refTriangle fun ξ hξ ↦
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hc_low (sq_nonneg _)).trans
          (T.jacobian_bounds k ξ hξ).1) (sq_nonneg _)
    have hupp_int : ∫ ξ in refTriangle, T.jacobian k ξ * (∑ m : κ_s, v m * ψ_ref m ξ) ^ 2 ≤
        ∫ ξ in refTriangle, (C_J * T.meshWidth ^ 2) * (∑ m : κ_s, v m * ψ_ref m ξ) ^ 2 :=
      setIntegral_mono_on hint_J_sq (hint_sq.const_mul _) measurableSet_refTriangle fun ξ hξ ↦
        mul_le_mul_of_nonneg_right ((T.jacobian_bounds k ξ hξ).2.trans
          (mul_le_mul_of_nonneg_right hC_upp (sq_nonneg _))) (sq_nonneg _)
    rw [integral_const_mul] at hlow_int hupp_int
    exact ⟨(mul_le_mul_of_nonneg_left h1 (mul_nonneg hc_J.le (sq_nonneg _))).trans_eq'
      (by ring) |>.trans hlow_int,
      hupp_int.trans ((mul_le_mul_of_nonneg_left h2
        (mul_nonneg hC_J.le (sq_nonneg _))).trans_eq (by ring))⟩

end BoundaryElement
end
