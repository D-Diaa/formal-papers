module

public import PaperLib.Geometry.Sphere.Cap
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Geometry.Sphere.Girard
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.AreaFormula.Curve
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Unit-Normal Integrals on Spheres, Great Circles, and Hemispheres

Exact Bochner unit-normal (position-vector) integrals on unit spheres, great circles, great
half-circles, and 2-sphere hemispheres in finite-dimensional real inner product spaces:

1. **Antipodal vanishing on full spheres and symmetric subspheres**: the full-sphere integral of
   the unit normal vanishes under both Mathlib's `Measure.toSphere volume` and the ambient
   normalized Euclidean Hausdorff measure `μHE[d]` on spheres `Metric.sphere (0 : E) r`, linear
   subspace sections, and great circles.
2. **1D great-circle and half-circle `μHE[1]` unit-normal integrals**: for orthonormal unit vectors
   `p, q`, the great-circle parametrization `θ ↦ (TauCeti.greatCircle p q hpq θ : E)` is
   `1`-Lipschitz, injective on `[-π / 2, π / 2]`, and maps `[-π / 2, π / 2]` onto
   `Metric.greatHalfCircle p q`. Applying the 1D curve area formula identifies
   `(μHE[1]).restrict (Metric.greatHalfCircle p q)` with the pushforward of Lebesgue measure on
   `[-π / 2, π / 2]`, yielding length `π` and exact vector integral `2 • p` (and `2 • L p` under
   any continuous linear map `L`), together with 3D orthogonal-complement and 2D unit-circle
   specializations.
3. **2-sphere (`dim E = 3`) hemisphere unit-normal integrals**: reflection symmetry across the
   axis `ℝ ∙ v` annihilates the orthogonal component `(ℝ ∙ v)ᗮ` of the open-hemisphere integral,
   while the uniform-sphere height distribution (`Beta(1, 1) = Uniform(0, 1)`) and total surface
   area `4π` determine the axial component `π`, yielding `π • v` on both `Metric.openHemisphere v`
   and `Metric.closedHemisphere v` under `Measure.toSphere volume` and `μHE[2]`, as well as
   `π • L v` under any continuous linear map `L`.
4. **Concrete witnesses**: positive and negative evaluations on `EuclideanSpace ℝ (Fin 2)` and
   `EuclideanSpace ℝ (Fin 3)` witnessing non-vanishing, antipodal vanishing, and `2 ≠ π / 2`.

## Main declarations

* `Metric.greatHalfCircle`, `Metric.openGreatHalfCircle`, `Metric.greatHalfCircle_def`,
  `Metric.mem_greatHalfCircle`, `Metric.openGreatHalfCircle_def`, `Metric.mem_openGreatHalfCircle`,
  `Metric.greatHalfCircle_sdiff_openGreatHalfCircle_eq`.
* `Metric.lipschitzWith_coe_greatCircle`, `Metric.injOn_coe_greatCircle_Icc`,
  `Metric.image_coe_greatCircle_Icc`.
* `InnerProductGeometry.integral_coe_toSphere_volume`,
  `InnerProductGeometry.setIntegral_sphere_euclideanHausdorffMeasure`,
  `InnerProductGeometry.setIntegral_greatCircle_euclideanHausdorffMeasure`,
  `InnerProductGeometry.setIntegral_sphere_ortho_euclideanHausdorffMeasure`.
* `InnerProductGeometry.euclideanHausdorffMeasure_one_restrict_greatHalfCircle`,
  `InnerProductGeometry.euclideanHausdorffMeasure_one_greatHalfCircle`,
  `InnerProductGeometry.setIntegral_greatHalfCircle`,
  `InnerProductGeometry.setIntegral_openGreatHalfCircle`,
  `InnerProductGeometry.setIntegral_clm_greatHalfCircle`,
  `InnerProductGeometry.setIntegral_setOf_inner_zero_nonneg_euclideanHausdorffMeasure`,
  `InnerProductGeometry.setIntegral_setOf_inner_nonneg_euclideanFinTwo`.
* `InnerProductGeometry.setIntegral_openHemisphere_inner_uniformSphereMeasure`,
  `InnerProductGeometry.setIntegral_openHemisphere_toSphere_volume`,
  `InnerProductGeometry.setIntegral_closedHemisphere_toSphere_volume`,
  `InnerProductGeometry.setIntegral_setOf_inner_nonneg_euclideanHausdorffMeasure_two`,
  `InnerProductGeometry.setIntegral_setOf_inner_pos_euclideanHausdorffMeasure_two`,
  `InnerProductGeometry.setIntegral_clm_setOf_inner_nonneg_euclideanHausdorffMeasure_two`.
* `InnerProductGeometry.unitNormalIntegral_euclideanFinTwo_witness`,
  `InnerProductGeometry.unitNormalIntegral_euclideanFinThree_witness`.
-/

public section

noncomputable section

open MeasureTheory Measure Metric Set Real
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Antipodal Vanishing on Full Spheres and Symmetric Subspheres -/

namespace InnerProductGeometry

section AntipodalVanishing

/-- On the unit sphere of any finite-dimensional real inner product space, the Bochner integral of
the outward unit normal with respect to `Measure.toSphere volume` vanishes. -/
theorem integral_coe_toSphere_volume {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∫ x : sphere (0 : E) 1, (x : E) ∂(volume : Measure E).toSphere = 0 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : IsEmpty (sphere (0 : E) 1) :=
      ⟨fun x ↦ by simpa [Subsingleton.elim (x : E) 0] using x.2⟩
    exact integral_of_isEmpty
  · have hmean := TauCeti.Probability.integral_coe_uniformSphereMeasure (E := E)
    rw [TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure] at hmean
    have hpos : 0 < (((volume : Measure E).toSphere Set.univ)⁻¹).toReal :=
      ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
        (ENNReal.inv_ne_top.mpr (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)))
    exact (smul_eq_zero.mp hmean).resolve_left hpos.ne'

/-- Under any continuous linear map `L`, the full-sphere integral of `L x` with respect to
`Measure.toSphere volume` vanishes. -/
theorem integral_clm_toSphere_volume {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (L : E →L[ℝ] F) :
    ∫ x : sphere (0 : E) 1, L (x : E) ∂(volume : Measure E).toSphere = 0 := by
  have hfin : IsFiniteMeasure (volume : Measure E).toSphere :=
    ⟨by rw [TauCeti.toSphere_volume_apply_univ]; exact ENNReal.ofReal_lt_top⟩
  have hint : Integrable (fun x : sphere (0 : E) 1 ↦ (x : E)) (volume : Measure E).toSphere :=
    Integrable.of_bound continuous_subtype_val.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by simp [norm_eq_of_mem_sphere])
  rw [L.integral_comp_comm hint, integral_coe_toSphere_volume, L.map_zero]

/-- Antipodal vanishing for `μHE[d]` on any antipodally invariant set `s` and continuous linear
map `L`. -/
theorem setIntegral_clm_eq_zero_of_neg_mem_iff {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d : ℕ} {s : Set E} (hs : ∀ x : E, -x ∈ s ↔ x ∈ s) (L : E →L[ℝ] F) :
    ∫ x in s, L x ∂μHE[d] = 0 := by
  let e : E ≃ᵐ E := (Homeomorph.neg E).toMeasurableEquiv
  have hpre_s : e ⁻¹' s = s := by
    ext x
    exact hs x
  have hmap_all : (μHE[d] : Measure E).map e = μHE[d] := by
    change (μHE[d] : Measure E).map (Neg.neg : E → E) = μHE[d]
    rw [isometry_neg.map_euclideanHausdorffMeasure, neg_surjective.range_eq, Measure.restrict_univ]
  have hmap : ((μHE[d] : Measure E).restrict s).map e = (μHE[d] : Measure E).restrict s := by
    ext t ht
    rw [Measure.map_apply e.measurable ht, Measure.restrict_apply (ht.preimage e.measurable)]
    conv_lhs => rw [← hpre_s, ← Set.preimage_inter]
    rw [← e.measurableEmbedding.map_apply, hmap_all, Measure.restrict_apply ht]
  have hint : ∫ x in s, L x ∂μHE[d] = ∫ x in s, L (e x) ∂μHE[d] := by
    nth_rewrite 1 [← hmap]
    exact integral_map_equiv e (fun x ↦ L x)
  have hneg : ∫ x in s, L (e x) ∂μHE[d] = -∫ x in s, L x ∂μHE[d] := by
    have hfun : (fun x : E ↦ L (e x)) = fun x : E ↦ -L x := by
      ext x
      exact L.map_neg x
    rw [hfun, integral_neg]
  have h2 : (2 : ℝ) • ∫ x in s, L x ∂μHE[d] = 0 := by
    rw [two_smul]
    nth_rewrite 1 [hint]
    rw [hneg, neg_add_cancel]
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Antipodal vanishing for `μHE[d]` on any antipodally invariant set `s`. -/
theorem setIntegral_eq_zero_of_neg_mem_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {d : ℕ} {s : Set E} (hs : ∀ x : E, -x ∈ s ↔ x ∈ s) :
    ∫ x in s, x ∂μHE[d] = 0 :=
  setIntegral_clm_eq_zero_of_neg_mem_iff hs (ContinuousLinearMap.id ℝ E)

/-- For every `d : ℕ` and `r : ℝ`, the `μHE[d]`-integral of `x` over `Metric.sphere (0 : E) r`
vanishes. -/
theorem setIntegral_sphere_euclideanHausdorffMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (d : ℕ) (r : ℝ) :
    ∫ x in sphere (0 : E) r, x ∂μHE[d] = 0 :=
  setIntegral_eq_zero_of_neg_mem_iff fun x ↦ by simp

/-- For every `d : ℕ`, `r : ℝ`, and continuous linear map `L`, the `μHE[d]`-integral of `L x` over
`Metric.sphere (0 : E) r` vanishes. -/
theorem setIntegral_clm_sphere_euclideanHausdorffMeasure {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : ℕ) (r : ℝ) (L : E →L[ℝ] F) :
    ∫ x in sphere (0 : E) r, L x ∂μHE[d] = 0 :=
  setIntegral_clm_eq_zero_of_neg_mem_iff (fun x ↦ by simp) L

/-- For any subspace `W : Submodule ℝ E`, `d : ℕ`, and `r : ℝ`, the `μHE[d]`-integral over
`Metric.sphere (0 : E) r ∩ W` vanishes. -/
theorem setIntegral_sphere_inter_submodule_euclideanHausdorffMeasure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (W : Submodule ℝ E) (d : ℕ) (r : ℝ) :
    ∫ x in (sphere (0 : E) r ∩ (W : Set E)), x ∂μHE[d] = 0 :=
  setIntegral_eq_zero_of_neg_mem_iff fun x ↦ by
    simp only [Set.mem_inter_iff, mem_sphere_zero_iff_norm, norm_neg, SetLike.mem_coe,
      Submodule.neg_mem_iff]

/-- The `μHE[1]`-integral over the full great circle `sphere 0 1 ∩ span {(p : E), (q : E)}`
vanishes. -/
theorem setIntegral_greatCircle_euclideanHausdorffMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (p q : sphere (0 : E) 1) :
    ∫ x in (sphere (0 : E) 1 ∩ (Submodule.span ℝ {(p : E), (q : E)} : Set E)), x ∂μHE[1] = 0 :=
  setIntegral_sphere_inter_submodule_euclideanHausdorffMeasure
    (Submodule.span ℝ {(p : E), (q : E)}) 1 1

/-- For any vector `a : E`, the `μHE[1]`-integral over the unit circle `{u | ‖u‖ = 1 ∧ ⟪u, a⟫ = 0}`
vanishes. -/
theorem setIntegral_sphere_ortho_euclideanHausdorffMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (a : E) :
    ∫ u in {u : E | ‖u‖ = 1 ∧ ⟪u, a⟫ = 0}, u ∂μHE[1] = 0 :=
  setIntegral_eq_zero_of_neg_mem_iff fun x ↦ by
    simp only [Set.mem_ofPred_eq, norm_neg, inner_neg_left, neg_eq_zero]

end AntipodalVanishing

end InnerProductGeometry

/-! ### Great Half-Circles and Parametrized Great-Circle Measure -/

namespace Metric

section GreatHalfCircle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The closed great half-circle on `sphere (0 : E) 1` in the `2`-plane spanned by `p` and `q`
lying in the closed half-space `0 ≤ ⟪y, (p : E)⟫`. -/
def greatHalfCircle (p q : sphere (0 : E) 1) : Set E :=
  {y : E | ‖y‖ = 1 ∧ y ∈ Submodule.span ℝ {(p : E), (q : E)} ∧ 0 ≤ ⟪y, (p : E)⟫}

/-- Definitional unfolding of `Metric.greatHalfCircle`. -/
theorem greatHalfCircle_def (p q : sphere (0 : E) 1) :
    greatHalfCircle p q =
      {y : E | ‖y‖ = 1 ∧ y ∈ Submodule.span ℝ {(p : E), (q : E)} ∧ 0 ≤ ⟪y, (p : E)⟫} :=
  (rfl)

/-- Membership criterion for `Metric.greatHalfCircle`. -/
@[simp, grind =]
theorem mem_greatHalfCircle {p q : sphere (0 : E) 1} {y : E} :
    y ∈ greatHalfCircle p q ↔
      ‖y‖ = 1 ∧ y ∈ Submodule.span ℝ {(p : E), (q : E)} ∧ 0 ≤ ⟪y, (p : E)⟫ :=
  Iff.rfl

/-- The open great half-circle on `sphere (0 : E) 1` in the `2`-plane spanned by `p` and `q`
lying in the open half-space `0 < ⟪y, (p : E)⟫`. -/
def openGreatHalfCircle (p q : sphere (0 : E) 1) : Set E :=
  {y : E | ‖y‖ = 1 ∧ y ∈ Submodule.span ℝ {(p : E), (q : E)} ∧ 0 < ⟪y, (p : E)⟫}

/-- Definitional unfolding of `Metric.openGreatHalfCircle`. -/
theorem openGreatHalfCircle_def (p q : sphere (0 : E) 1) :
    openGreatHalfCircle p q =
      {y : E | ‖y‖ = 1 ∧ y ∈ Submodule.span ℝ {(p : E), (q : E)} ∧ 0 < ⟪y, (p : E)⟫} :=
  (rfl)

/-- Membership criterion for `Metric.openGreatHalfCircle`. -/
@[simp, grind =]
theorem mem_openGreatHalfCircle {p q : sphere (0 : E) 1} {y : E} :
    y ∈ openGreatHalfCircle p q ↔
      ‖y‖ = 1 ∧ y ∈ Submodule.span ℝ {(p : E), (q : E)} ∧ 0 < ⟪y, (p : E)⟫ :=
  Iff.rfl

/-- Every open great half-circle is contained in the corresponding closed great half-circle. -/
theorem openGreatHalfCircle_subset_greatHalfCircle (p q : sphere (0 : E) 1) :
    openGreatHalfCircle p q ⊆ greatHalfCircle p q :=
  fun _ hy ↦ ⟨hy.1, hy.2.1, hy.2.2.le⟩

/-- In a finite-dimensional real inner product space, `Metric.greatHalfCircle p q` is closed. -/
theorem isClosed_greatHalfCircle [FiniteDimensional ℝ E] (p q : sphere (0 : E) 1) :
    IsClosed (greatHalfCircle p q) := by
  have h1 : IsClosed {y : E | ‖y‖ = 1} := isClosed_eq continuous_norm continuous_const
  have h2 : IsClosed (Submodule.span ℝ {(p : E), (q : E)} : Set E) :=
    Submodule.isClosed_of_finiteDimensional _
  have h3 : IsClosed {y : E | 0 ≤ ⟪y, (p : E)⟫} :=
    isClosed_le continuous_const (continuous_id.inner continuous_const)
  exact h1.inter (h2.inter h3)

/-- In a finite-dimensional real inner product space, `Metric.greatHalfCircle p q` is compact. -/
theorem isCompact_greatHalfCircle [FiniteDimensional ℝ E] (p q : sphere (0 : E) 1) :
    IsCompact (greatHalfCircle p q) :=
  (isCompact_sphere (0 : E) 1).of_isClosed_subset (isClosed_greatHalfCircle p q)
    fun _ hy ↦ mem_sphere_zero_iff_norm.mpr hy.1

/-- In a finite-dimensional real inner product space with Borel measurable structure,
`Metric.greatHalfCircle p q` is Borel measurable. -/
theorem measurableSet_greatHalfCircle [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (p q : sphere (0 : E) 1) : MeasurableSet (greatHalfCircle p q) :=
  (isClosed_greatHalfCircle p q).measurableSet

/-- In a finite-dimensional real inner product space with Borel measurable structure,
`Metric.openGreatHalfCircle p q` is Borel measurable. -/
theorem measurableSet_openGreatHalfCircle [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (p q : sphere (0 : E) 1) : MeasurableSet (openGreatHalfCircle p q) := by
  have h1 : MeasurableSet {y : E | ‖y‖ = 1} :=
    (isClosed_eq continuous_norm continuous_const).measurableSet
  have h2 : MeasurableSet (Submodule.span ℝ {(p : E), (q : E)} : Set E) :=
    (Submodule.isClosed_of_finiteDimensional _).measurableSet
  have h3 : MeasurableSet {y : E | 0 < ⟪y, (p : E)⟫} :=
    (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
  exact h1.inter (h2.inter h3)

/-- When `p` and `q` are orthogonal unit vectors, removing `openGreatHalfCircle p q` from
`greatHalfCircle p q` leaves precisely the two endpoints `{(q : E), -(q : E)}`. -/
theorem greatHalfCircle_sdiff_openGreatHalfCircle_eq {p q : sphere (0 : E) 1}
    (hpq : ⟪(p : E), (q : E)⟫ = 0) :
    greatHalfCircle p q \ openGreatHalfCircle p q = {(q : E), -(q : E)} := by
  have hp1 : ⟪(p : E), (p : E)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, one_pow]
  have hqp : ⟪(q : E), (p : E)⟫ = 0 := by rwa [real_inner_comm]
  ext y
  simp only [Set.mem_sdiff, mem_greatHalfCircle, mem_openGreatHalfCircle, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_and, not_lt]
  refine ⟨fun ⟨⟨hy1, hspan, h0⟩, hnot⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hyp : ⟪y, (p : E)⟫ = 0 := le_antisymm (hnot hy1 hspan) h0
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hspan
    have ha : a = 0 := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hp1, hqp] at hyp
      linarith
    rw [ha, zero_smul, zero_add] at hy1 ⊢
    rw [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere q, mul_one, abs_eq zero_le_one] at hy1
    rcases hy1 with rfl | rfl
    · exact Or.inl (one_smul ℝ (q : E))
    · exact Or.inr (neg_one_smul ℝ (q : E))
  · rcases h with rfl | rfl
    · refine ⟨⟨norm_eq_of_mem_sphere q, Submodule.subset_span (by simp), hqp.ge⟩,
        fun _ _ ↦ hqp.le⟩
    · refine ⟨⟨by rw [norm_neg, norm_eq_of_mem_sphere q],
        Submodule.neg_mem _ (Submodule.subset_span (by simp)), ?_⟩, fun _ _ ↦ ?_⟩
      · rw [inner_neg_left, hqp, neg_zero]
      · rw [inner_neg_left, hqp, neg_zero]

end GreatHalfCircle

section GreatCircleParam

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The great-circle parametrization `θ ↦ (TauCeti.greatCircle p q hpq θ : E)` is
`1`-Lipschitz. -/
theorem lipschitzWith_coe_greatCircle (p q : sphere (0 : E) 1) (hpq : ⟪(p : E), (q : E)⟫ = 0) :
    LipschitzWith 1 (fun θ ↦ (TauCeti.greatCircle p q hpq θ : E)) := by
  refine LipschitzWith.of_dist_le_mul fun θ φ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, TauCeti.norm_sub_coe_greatCircle, Real.dist_eq]
  have h := Real.abs_sin_le_abs (x := (θ - φ) / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith

/-- The great-circle parametrization `θ ↦ (TauCeti.greatCircle p q hpq θ : E)` is `1`-Lipschitz
on the half-circle parameter interval `[-π / 2, π / 2]`. -/
theorem lipschitzOnWith_coe_greatCircle (p q : sphere (0 : E) 1) (hpq : ⟪(p : E), (q : E)⟫ = 0) :
    LipschitzOnWith 1 (fun θ ↦ (TauCeti.greatCircle p q hpq θ : E))
      (Icc (-Real.pi / 2) (Real.pi / 2)) :=
  (lipschitzWith_coe_greatCircle p q hpq).lipschitzOnWith

/-- The great-circle parametrization `θ ↦ (TauCeti.greatCircle p q hpq θ : E)` is injective on
`[-π / 2, π / 2]`. -/
theorem injOn_coe_greatCircle_Icc (p q : sphere (0 : E) 1) (hpq : ⟪(p : E), (q : E)⟫ = 0) :
    Set.InjOn (fun θ ↦ (TauCeti.greatCircle p q hpq θ : E)) (Icc (-Real.pi / 2) (Real.pi / 2)) := by
  intro θ hθ φ hφ hEq
  dsimp only at hEq
  have hsin : Real.sin θ = Real.sin φ := by
    rw [← TauCeti.inner_greatCircle_right p q hpq θ,
      ← TauCeti.inner_greatCircle_right p q hpq φ, hEq]
  have hθ' : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    simpa [neg_div] using hθ
  have hφ' : φ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    simpa [neg_div] using hφ
  exact Real.strictMonoOn_sin.injOn hθ' hφ' hsin

/-- The image of `[-π / 2, π / 2]` under `θ ↦ (TauCeti.greatCircle p q hpq θ : E)` is
`Metric.greatHalfCircle p q`. -/
theorem image_coe_greatCircle_Icc (p q : sphere (0 : E) 1) (hpq : ⟪(p : E), (q : E)⟫ = 0) :
    (fun θ ↦ (TauCeti.greatCircle p q hpq θ : E)) '' Icc (-Real.pi / 2) (Real.pi / 2) =
      greatHalfCircle p q := by
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨θ, hθ, rfl⟩
    dsimp only
    refine ⟨norm_eq_of_mem_sphere (TauCeti.greatCircle p q hpq θ), ?_, ?_⟩
    · rw [TauCeti.coe_greatCircle_apply]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · rw [TauCeti.inner_greatCircle_left]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  · rintro ⟨hy1, hspan, hyp⟩
    have hp1 : ⟪(p : E), (p : E)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, one_pow]
    have hq1 : ⟪(q : E), (q : E)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere q, one_pow]
    have hqp : ⟪(q : E), (p : E)⟫ = 0 := by rwa [real_inner_comm]
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hspan
    have ha_eq : a = ⟪a • (p : E) + b • (q : E), (p : E)⟫ := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hp1, hqp]
      ring
    have ha0 : 0 ≤ a := ha_eq ▸ hyp
    have hsq : a ^ 2 + b ^ 2 = 1 := by
      have h1 : ⟪a • (p : E) + b • (q : E), a • (p : E) + b • (q : E)⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, hy1, one_pow]
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, hp1, hq1, hpq, hqp] at h1
      linarith
    have hb1 : -1 ≤ b := by nlinarith [sq_nonneg a]
    have hb2 : b ≤ 1 := by nlinarith [sq_nonneg a]
    refine ⟨Real.arcsin b, ?_, ?_⟩
    · simpa [neg_div] using Real.arcsin_mem_Icc b
    · dsimp only
      rw [TauCeti.coe_greatCircle_apply, Real.sin_arcsin hb1 hb2, Real.cos_arcsin,
        show 1 - b ^ 2 = a ^ 2 by linarith, Real.sqrt_sq ha0]

end GreatCircleParam

end Metric

/-! ### 1D Great-Half-Circle Unit-Normal Integrals -/

namespace InnerProductGeometry

section GreatHalfCircleIntegral

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma span_pair_eq_span_range (u v : E) :
    Submodule.span ℝ {u, v} = Submodule.span ℝ (Set.range ![u, v]) := by
  congr 1
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  tauto

/-- The 1D normalized Euclidean Hausdorff measure restricted to `Metric.greatHalfCircle p q`
equals the pushforward of Lebesgue measure on `[-π / 2, π / 2]` along `TauCeti.greatCircle`. -/
theorem euclideanHausdorffMeasure_one_restrict_greatHalfCircle (p q : sphere (0 : E) 1)
    (hpq : ⟪(p : E), (q : E)⟫ = 0) :
    (μHE[1] : Measure E).restrict (greatHalfCircle p q) =
      (volume.restrict (Icc (-Real.pi / 2) (Real.pi / 2))).map
        (fun θ ↦ (TauCeti.greatCircle p q hpq θ : E)) := by
  let γ : ℝ → E := fun θ ↦ (TauCeti.greatCircle p q hpq θ : E)
  let I : Set ℝ := Icc (-Real.pi / 2) (Real.pi / 2)
  have hLip : LipschitzOnWith 1 γ I := Metric.lipschitzOnWith_coe_greatCircle p q hpq
  have hInj : Set.InjOn γ I := Metric.injOn_coe_greatCircle_Icc p q hpq
  have hImg : γ '' I = greatHalfCircle p q := Metric.image_coe_greatCircle_Icc p q hpq
  have hcont : Continuous γ := (Metric.lipschitzWith_coe_greatCircle p q hpq).continuous
  ext s hs
  rw [Measure.restrict_apply hs, Measure.map_apply hcont.measurable hs,
    Measure.restrict_apply (hs.preimage hcont.measurable)]
  have hg : Measurable ((γ ⁻¹' s).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator (hs.preimage hcont.measurable)
  have harea := hLip.lintegral_enorm_deriv_mul_eq_lintegral_tsum hg
  have hderiv : ∀ θ : ℝ, ‖deriv γ θ‖ₑ = 1 := fun θ ↦ by
    rw [TauCeti.deriv_coe_greatCircle p q hpq θ, ← ofReal_norm,
      norm_eq_of_mem_sphere (TauCeti.greatCircle p q hpq (θ + Real.pi / 2)), ENNReal.ofReal_one]
  have hlhs : ∫⁻ t in I, ‖deriv γ t‖ₑ * (γ ⁻¹' s).indicator 1 t =
      volume ((γ ⁻¹' s) ∩ I) := by
    simp only [hderiv, one_mul, lintegral_indicator (hs.preimage hcont.measurable),
      Pi.one_apply, lintegral_const, Set.univ_inter, MeasurableSet.univ,
      Measure.restrict_apply, one_mul]
    exact Measure.restrict_apply (hs.preimage hcont.measurable)
  have hrhs : ∀ y : E,
      (∑' t : ↥(Icc (-Real.pi / 2) (Real.pi / 2) ∩ γ ⁻¹' {y}),
          (γ ⁻¹' s).indicator (1 : ℝ → ℝ≥0∞) t) =
        (s ∩ greatHalfCircle p q).indicator 1 y := fun y ↦ by
    by_cases hy : y ∈ greatHalfCircle p q
    · rw [← hImg] at hy
      obtain ⟨t₀, ht₀I, rfl⟩ := hy
      let a₀ : ↥(Icc (-Real.pi / 2) (Real.pi / 2) ∩ γ ⁻¹' {γ t₀}) := ⟨t₀, ht₀I, rfl⟩
      rw [tsum_eq_single a₀ fun a ha ↦ False.elim (ha (Subtype.ext (hInj a.2.1 ht₀I a.2.2)))]
      by_cases hts : γ t₀ ∈ s
      · have h1 : γ t₀ ∈ s ∩ greatHalfCircle p q := ⟨hts, hImg ▸ ⟨t₀, ht₀I, rfl⟩⟩
        simp [a₀, h1, hts]
      · have h1 : γ t₀ ∉ s ∩ greatHalfCircle p q := fun h ↦ hts h.1
        simp [a₀, h1, hts]
    · have : IsEmpty ↥(Icc (-Real.pi / 2) (Real.pi / 2) ∩ γ ⁻¹' {y}) :=
        ⟨fun a ↦ hy (hImg ▸ ⟨a.1, a.2.1, a.2.2⟩)⟩
      have h1 : y ∉ s ∩ greatHalfCircle p q := fun h ↦ hy h.2
      rw [tsum_empty, Set.indicator_of_notMem h1]
  rw [hlhs] at harea
  simp_rw [hrhs] at harea
  rw [harea, lintegral_indicator (hs.inter (measurableSet_greatHalfCircle p q))]
  simp

/-- The 1D normalized Euclidean Hausdorff measure of `Metric.greatHalfCircle p q` equals `π`. -/
theorem euclideanHausdorffMeasure_one_greatHalfCircle (p q : sphere (0 : E) 1)
    (hpq : ⟪(p : E), (q : E)⟫ = 0) :
    μHE[1] (greatHalfCircle p q) = ENNReal.ofReal Real.pi := by
  have hcont : Continuous (fun θ ↦ (TauCeti.greatCircle p q hpq θ : E)) :=
    (Metric.lipschitzWith_coe_greatCircle p q hpq).continuous
  calc
    μHE[1] (greatHalfCircle p q)
      = (μHE[1] : Measure E).restrict (greatHalfCircle p q) Set.univ := by
          rw [Measure.restrict_apply_univ]
    _ = ((volume.restrict (Icc (-Real.pi / 2) (Real.pi / 2))).map
          (fun θ ↦ (TauCeti.greatCircle p q hpq θ : E))) Set.univ := by
          rw [euclideanHausdorffMeasure_one_restrict_greatHalfCircle p q hpq]
    _ = volume (Icc (-Real.pi / 2) (Real.pi / 2)) := by
          rw [Measure.map_apply hcont.measurable MeasurableSet.univ, Set.preimage_univ,
            Measure.restrict_apply_univ]
    _ = ENNReal.ofReal Real.pi := by
          rw [Real.volume_Icc]
          congr 1
          ring

omit [FiniteDimensional ℝ E] in
/-- Restricting `μHE[1]` to `Metric.openGreatHalfCircle p q` agrees with restricting to
`Metric.greatHalfCircle p q`, because the two endpoints have `μHE[1]`-measure zero. -/
theorem euclideanHausdorffMeasure_one_restrict_openGreatHalfCircle (p q : sphere (0 : E) 1)
    (hpq : ⟪(p : E), (q : E)⟫ = 0) :
    (μHE[1] : Measure E).restrict (openGreatHalfCircle p q) =
      (μHE[1] : Measure E).restrict (greatHalfCircle p q) := by
  refine Measure.restrict_congr_set ?_
  have hnull : μHE[1] (greatHalfCircle p q \ openGreatHalfCircle p q) = 0 := by
    rw [greatHalfCircle_sdiff_openGreatHalfCircle_eq hpq]
    have hs : ∀ x : E, (μHE[1] : Measure E) {x} = 0 := fun x ↦ by
      rw [Measure.euclideanHausdorffMeasure_one]
      exact (nullSingletonClass_hausdorff E one_pos).measure_singleton x
    have hsub : ({(q : E), -(q : E)} : Set E) = {(q : E)} ∪ {-(q : E)} := rfl
    rw [hsub]
    exact nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans (by rw [hs, hs, zero_add]))
  have hdiff0 : openGreatHalfCircle p q \ greatHalfCircle p q = ∅ :=
    Set.sdiff_eq_empty.mpr (openGreatHalfCircle_subset_greatHalfCircle p q)
  exact MeasureTheory.ae_eq_set.mpr ⟨by rw [hdiff0, measure_empty], hnull⟩

/-- The 1D normalized Euclidean Hausdorff measure of `Metric.openGreatHalfCircle p q` equals `π`. -/
theorem euclideanHausdorffMeasure_one_openGreatHalfCircle (p q : sphere (0 : E) 1)
    (hpq : ⟪(p : E), (q : E)⟫ = 0) :
    μHE[1] (openGreatHalfCircle p q) = ENNReal.ofReal Real.pi := by
  calc
    μHE[1] (openGreatHalfCircle p q)
      = (μHE[1] : Measure E).restrict (openGreatHalfCircle p q) Set.univ := by
          rw [Measure.restrict_apply_univ]
    _ = (μHE[1] : Measure E).restrict (greatHalfCircle p q) Set.univ := by
          rw [euclideanHausdorffMeasure_one_restrict_openGreatHalfCircle p q hpq]
    _ = ENNReal.ofReal Real.pi := by
          rw [Measure.restrict_apply_univ, euclideanHausdorffMeasure_one_greatHalfCircle p q hpq]

/-- The identity map is integrable with respect to `μHE[1]` on `Metric.greatHalfCircle p q`. -/
theorem integrableOn_id_greatHalfCircle (p q : sphere (0 : E) 1)
    (hpq : ⟪(p : E), (q : E)⟫ = 0) :
    IntegrableOn (id : E → E) (greatHalfCircle p q) μHE[1] := by
  have hfin : IsFiniteMeasure ((μHE[1] : Measure E).restrict (greatHalfCircle p q)) :=
    ⟨by rw [Measure.restrict_apply_univ, euclideanHausdorffMeasure_one_greatHalfCircle p q hpq]
        exact ENNReal.ofReal_lt_top⟩
  refine Integrable.of_bound continuous_id.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem (measurableSet_greatHalfCircle p q)] with y hy
  rw [id_eq, hy.1]

/-- Exact 1D unit-normal integral over a closed great half-circle:
`∫ y in Metric.greatHalfCircle p q, y ∂μHE[1] = (2 : ℝ) • (p : E)`. -/
theorem setIntegral_greatHalfCircle (p q : sphere (0 : E) 1) (hpq : ⟪(p : E), (q : E)⟫ = 0) :
    ∫ y in greatHalfCircle p q, y ∂μHE[1] = (2 : ℝ) • (p : E) := by
  let γ : ℝ → E := fun θ ↦ (TauCeti.greatCircle p q hpq θ : E)
  have hcont : Continuous γ := (Metric.lipschitzWith_coe_greatCircle p q hpq).continuous
  rw [euclideanHausdorffMeasure_one_restrict_greatHalfCircle p q hpq]
  change ∫ y : E, id y ∂((volume.restrict (Icc (-Real.pi / 2) (Real.pi / 2))).map γ) =
    (2 : ℝ) • (p : E)
  rw [integral_map hcont.measurable.aemeasurable continuous_id.aestronglyMeasurable,
    ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  dsimp only [γ, id_eq]
  simp_rw [TauCeti.coe_greatCircle_apply]
  have hcos : IntervalIntegrable (fun θ ↦ Real.cos θ • (p : E)) volume
      (-Real.pi / 2) (Real.pi / 2) :=
    (Real.continuous_cos.smul continuous_const).intervalIntegrable _ _
  have hsin : IntervalIntegrable (fun θ ↦ Real.sin θ • (q : E)) volume
      (-Real.pi / 2) (Real.pi / 2) :=
    (Real.continuous_sin.smul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hcos hsin,
    intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
    integral_cos, integral_sin]
  have hp2 : Real.sin (Real.pi / 2) - Real.sin (-Real.pi / 2) = 2 := by
    rw [show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]
    ring
  have hq0 : Real.cos (-Real.pi / 2) - Real.cos (Real.pi / 2) = 0 := by
    rw [show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two,
      sub_self]
  rw [hp2, hq0, zero_smul, add_zero]

/-- Exact 1D unit-normal integral over an open great half-circle:
`∫ y in Metric.openGreatHalfCircle p q, y ∂μHE[1] = (2 : ℝ) • (p : E)`. -/
theorem setIntegral_openGreatHalfCircle (p q : sphere (0 : E) 1) (hpq : ⟪(p : E), (q : E)⟫ = 0) :
    ∫ y in openGreatHalfCircle p q, y ∂μHE[1] = (2 : ℝ) • (p : E) := by
  rw [euclideanHausdorffMeasure_one_restrict_openGreatHalfCircle p q hpq]
  exact setIntegral_greatHalfCircle p q hpq

/-- Continuous-linear-map evaluation of the 1D unit-normal integral over a closed great
half-circle. -/
theorem setIntegral_clm_greatHalfCircle [CompleteSpace F] (p q : sphere (0 : E) 1)
    (hpq : ⟪(p : E), (q : E)⟫ = 0) (L : E →L[ℝ] F) :
    ∫ y in greatHalfCircle p q, L y ∂μHE[1] = (2 : ℝ) • L (p : E) := by
  have hcomm := L.integral_comp_comm (integrableOn_id_greatHalfCircle p q hpq)
  dsimp only [id_eq] at hcomm
  rw [hcomm, setIntegral_greatHalfCircle p q hpq, L.map_smul]

/-- Continuous-linear-map evaluation of the 1D unit-normal integral over an open great
half-circle. -/
theorem setIntegral_clm_openGreatHalfCircle [CompleteSpace F] (p q : sphere (0 : E) 1)
    (hpq : ⟪(p : E), (q : E)⟫ = 0) (L : E →L[ℝ] F) :
    ∫ y in openGreatHalfCircle p q, L y ∂μHE[1] = (2 : ℝ) • L (p : E) := by
  rw [euclideanHausdorffMeasure_one_restrict_openGreatHalfCircle p q hpq]
  exact setIntegral_clm_greatHalfCircle p q hpq L

omit [MeasurableSpace E] [BorelSpace E] in
/-- In a 3-dimensional real inner product space, any orthonormal pair `(a, b)` extends via a
unit vector `q ∈ (span ℝ {a, b})ᗮ` so that `span ℝ {b, (q : E)} = (ℝ ∙ a)ᗮ` and
`{y | ‖y‖ = 1 ∧ ⟪y, a⟫ = 0 ∧ 0 ≤ ⟪y, b⟫}` coincides with `Metric.greatHalfCircle ⟨b, ...⟩ q`. -/
theorem exists_greatHalfCircle_eq_setOf_inner_zero_nonneg (hdim : Module.finrank ℝ E = 3)
    {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) :
    ∃ q : sphere (0 : E) 1,
      ⟪(q : E), a⟫ = 0 ∧ ⟪b, (q : E)⟫ = 0 ∧
        Submodule.span ℝ {b, (q : E)} = (ℝ ∙ a)ᗮ ∧
        {y : E | ‖y‖ = 1 ∧ ⟪y, a⟫ = 0 ∧ 0 ≤ ⟪y, b⟫} =
          greatHalfCircle ⟨b, mem_sphere_zero_iff_norm.mpr hb⟩ q := by
  let W : Submodule ℝ E := Submodule.span ℝ {a, b}
  have hba : ⟪b, a⟫ = 0 := by rwa [real_inner_comm]
  have hon_ab : Orthonormal ℝ ![a, b] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hab, hba]
  have hW_dim : Module.finrank ℝ W = 2 := by
    rw [show W = Submodule.span ℝ (Set.range ![a, b]) from span_pair_eq_span_range a b,
      finrank_span_eq_card hon_ab.linearIndependent, Fintype.card_fin]
  have hWperp_dim : Module.finrank ℝ Wᗮ = 1 := by
    have hsum := W.finrank_add_finrank_orthogonal
    rw [hdim, hW_dim] at hsum
    omega
  have : Nontrivial Wᗮ := Module.nontrivial_of_finrank_pos (hWperp_dim ▸ Nat.zero_lt_one)
  obtain ⟨q₀, hq₀⟩ := exists_norm_eq Wᗮ zero_le_one
  let q : sphere (0 : E) 1 :=
    ⟨(q₀ : E), mem_sphere_zero_iff_norm.mpr (by simpa [Submodule.norm_coe] using hq₀)⟩
  have hq_perp : (q : E) ∈ Wᗮ := q₀.2
  have haq : ⟪a, (q : E)⟫ = 0 :=
    (Submodule.mem_orthogonal W (q : E)).1 hq_perp a (Submodule.subset_span (by simp))
  have hqa : ⟪(q : E), a⟫ = 0 := by rwa [real_inner_comm]
  have hbq : ⟪b, (q : E)⟫ = 0 :=
    (Submodule.mem_orthogonal W (q : E)).1 hq_perp b (Submodule.subset_span (by simp))
  have hqb : ⟪(q : E), b⟫ = 0 := by rwa [real_inner_comm]
  have hon_bq : Orthonormal ℝ ![b, (q : E)] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hb, norm_eq_of_mem_sphere q, hbq, hqb]
  let S : Submodule ℝ E := Submodule.span ℝ {b, (q : E)}
  have hS_le : S ≤ (ℝ ∙ a)ᗮ := by
    refine Submodule.span_le.mpr ?_
    rintro y (rfl | rfl)
    · exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hba
    · exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hqa
  have hS_dim : Module.finrank ℝ S = 2 := by
    rw [show S = Submodule.span ℝ (Set.range ![b, (q : E)]) from span_pair_eq_span_range b (q : E),
      finrank_span_eq_card hon_bq.linearIndependent, Fintype.card_fin]
  have ha_ne : a ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at ha; exact zero_ne_one ha
  have haperp_dim : Module.finrank ℝ (ℝ ∙ a)ᗮ = 2 := by
    have : Fact (Module.finrank ℝ E = 2 + 1) := ⟨hdim⟩
    exact Submodule.finrank_orthogonal_span_singleton ha_ne
  have hS_eq : S = (ℝ ∙ a)ᗮ := Submodule.eq_of_le_of_finrank_eq hS_le (by rw [hS_dim, haperp_dim])
  refine ⟨q, hqa, hbq, hS_eq, ?_⟩
  ext y
  simp only [Set.mem_ofPred_eq, mem_greatHalfCircle]
  have hy_mem : y ∈ S ↔ ⟪y, a⟫ = 0 := by
    rw [hS_eq]
    exact Submodule.mem_orthogonal_singleton_iff_inner_left
  exact and_congr_right fun _ ↦ and_congr_left fun _ ↦ hy_mem.symm

/-- In a 3-dimensional real inner product space, for orthonormal vectors `a, b`, the `μHE[1]`
unit-normal integral over the half-equator `{u | ‖u‖ = 1 ∧ ⟪u, a⟫ = 0 ∧ 0 ≤ ⟪u, b⟫}` equals
`(2 : ℝ) • b`. -/
theorem setIntegral_setOf_inner_zero_nonneg_euclideanHausdorffMeasure
    (hdim : Module.finrank ℝ E = 3) {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a, b⟫ = 0) :
    ∫ u in {u : E | ‖u‖ = 1 ∧ ⟪u, a⟫ = 0 ∧ 0 ≤ ⟪u, b⟫}, u ∂μHE[1] = (2 : ℝ) • b := by
  obtain ⟨q, _, hbq, _, hset⟩ :=
    exists_greatHalfCircle_eq_setOf_inner_zero_nonneg hdim ha hb hab
  rw [hset]
  exact setIntegral_greatHalfCircle ⟨b, mem_sphere_zero_iff_norm.mpr hb⟩ q hbq

/-- Strict-inequality variant of
`InnerProductGeometry.setIntegral_setOf_inner_zero_nonneg_euclideanHausdorffMeasure`. -/
theorem setIntegral_setOf_inner_zero_pos_euclideanHausdorffMeasure
    (hdim : Module.finrank ℝ E = 3) {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a, b⟫ = 0) :
    ∫ u in {u : E | ‖u‖ = 1 ∧ ⟪u, a⟫ = 0 ∧ 0 < ⟪u, b⟫}, u ∂μHE[1] = (2 : ℝ) • b := by
  obtain ⟨q, _, hbq, hspan, _⟩ :=
    exists_greatHalfCircle_eq_setOf_inner_zero_nonneg hdim ha hb hab
  let p : sphere (0 : E) 1 := ⟨b, mem_sphere_zero_iff_norm.mpr hb⟩
  have hsub_open : {u : E | ‖u‖ = 1 ∧ ⟪u, a⟫ = 0 ∧ 0 < ⟪u, b⟫} = openGreatHalfCircle p q := by
    ext u
    simp only [Set.mem_ofPred_eq, mem_openGreatHalfCircle]
    have hmem : u ∈ Submodule.span ℝ {(p : E), (q : E)} ↔ ⟪u, a⟫ = 0 := by
      change u ∈ Submodule.span ℝ {b, (q : E)} ↔ ⟪u, a⟫ = 0
      rw [hspan]
      exact Submodule.mem_orthogonal_singleton_iff_inner_left
    exact and_congr_right fun _ ↦ and_congr_left fun _ ↦ hmem.symm
  rw [hsub_open]
  exact setIntegral_openGreatHalfCircle p q hbq

/-- Continuous-linear-map evaluation of the 3D orthogonal-complement half-equator `μHE[1]`
integral. -/
theorem setIntegral_clm_setOf_inner_zero_nonneg_euclideanHausdorffMeasure [CompleteSpace F]
    (hdim : Module.finrank ℝ E = 3) {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a, b⟫ = 0) (L : E →L[ℝ] F) :
    ∫ u in {u : E | ‖u‖ = 1 ∧ ⟪u, a⟫ = 0 ∧ 0 ≤ ⟪u, b⟫}, L u ∂μHE[1] = (2 : ℝ) • L b := by
  obtain ⟨q, _, hbq, _, hset⟩ :=
    exists_greatHalfCircle_eq_setOf_inner_zero_nonneg hdim ha hb hab
  rw [hset]
  exact setIntegral_clm_greatHalfCircle ⟨b, mem_sphere_zero_iff_norm.mpr hb⟩ q hbq L

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For any nonzero vector `b`, `(2 : ℝ) • b ≠ (Real.pi / 2) • b`. -/
theorem two_smul_ne_pi_div_two_smul {b : E} (hb : b ≠ 0) :
    (2 : ℝ) • b ≠ (Real.pi / 2) • b := by
  intro h
  have hpi : (2 : ℝ) = Real.pi / 2 := smul_left_injective ℝ hb h
  linarith [Real.pi_lt_four]

/-- In any 2-dimensional real inner product space, the `μHE[1]` unit-normal integral over the
half-circle `{u : E | ‖u‖ = 1 ∧ 0 ≤ ⟪u, (p : E)⟫}` equals `(2 : ℝ) • (p : E)`. -/
theorem setIntegral_setOf_inner_nonneg_finrank_two (hdim : Module.finrank ℝ E = 2)
    (p : sphere (0 : E) 1) :
    ∫ u in {u : E | ‖u‖ = 1 ∧ 0 ≤ ⟪u, (p : E)⟫}, u ∂μHE[1] = (2 : ℝ) • (p : E) := by
  have hp_ne : (p : E) ≠ 0 := fun h0 ↦ by
    have h := norm_eq_of_mem_sphere p
    rw [h0, norm_zero] at h
    exact zero_ne_one h
  have hperp_dim : Module.finrank ℝ (ℝ ∙ (p : E))ᗮ = 1 := by
    have : Fact (Module.finrank ℝ E = 1 + 1) := ⟨hdim⟩
    exact Submodule.finrank_orthogonal_span_singleton hp_ne
  have : Nontrivial (ℝ ∙ (p : E))ᗮ := Module.nontrivial_of_finrank_pos (hperp_dim ▸ Nat.zero_lt_one)
  obtain ⟨q₀, hq₀⟩ := exists_norm_eq (ℝ ∙ (p : E))ᗮ zero_le_one
  let q : sphere (0 : E) 1 :=
    ⟨(q₀ : E), mem_sphere_zero_iff_norm.mpr (by simpa [Submodule.norm_coe] using hq₀)⟩
  have hpq : ⟪(p : E), (q : E)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp q₀.2
  have hqp : ⟪(q : E), (p : E)⟫ = 0 := by rwa [real_inner_comm]
  have hon : Orthonormal ℝ ![(p : E), (q : E)] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [norm_eq_of_mem_sphere p, norm_eq_of_mem_sphere q, hpq, hqp]
  have hspan_top : Submodule.span ℝ {(p : E), (q : E)} = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [span_pair_eq_span_range, finrank_span_eq_card hon.linearIndependent, Fintype.card_fin, hdim]
  have hset : {u : E | ‖u‖ = 1 ∧ 0 ≤ ⟪u, (p : E)⟫} = greatHalfCircle p q := by
    ext u
    simp [hspan_top]
  rw [hset]
  exact setIntegral_greatHalfCircle p q hpq

/-- In `EuclideanSpace ℝ (Fin 2)`, the `μHE[1]` unit-normal integral over the half-circle
`{u | ‖u‖ = 1 ∧ 0 ≤ ⟪u, (p : EuclideanSpace ℝ (Fin 2))⟫}` equals `(2 : ℝ) • (p : ...)`. -/
theorem setIntegral_setOf_inner_nonneg_euclideanFinTwo
    (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∫ u in {u : EuclideanSpace ℝ (Fin 2) | ‖u‖ = 1 ∧ 0 ≤ ⟪u, (p : EuclideanSpace ℝ (Fin 2))⟫},
      u ∂μHE[1] = (2 : ℝ) • (p : EuclideanSpace ℝ (Fin 2)) :=
  setIntegral_setOf_inner_nonneg_finrank_two finrank_euclideanSpace_fin p

end GreatHalfCircleIntegral

/-! ### 2-Sphere (`dim E = 3`) Hemisphere Unit-Normal Integrals -/

section HemisphereIntegral

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- In any 3-dimensional real inner product space, the total surface measure
`(volume : Measure E).toSphere Set.univ` equals `ENNReal.ofReal (4 * Real.pi)`. -/
theorem toSphere_volume_univ_of_finrank_eq_three (hdim : Module.finrank ℝ E = 3) :
    (volume : Measure E).toSphere Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  let b : OrthonormalBasis (Fin 3) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hdim)
  have hpre : (b.repr.sphereEquiv 1) ⁻¹' Set.univ = Set.univ := rfl
  rw [← hpre, toSphere_volume_preimage_sphereEquiv b.repr Set.univ, toSphere_volume_univ_fin3]

private lemma integrableOn_coe_toSphere_volume (s : Set (sphere (0 : E) 1)) :
    IntegrableOn (fun x : sphere (0 : E) 1 ↦ (x : E)) s (volume : Measure E).toSphere := by
  have hfin : IsFiniteMeasure ((volume : Measure E).toSphere.restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono (Set.subset_univ _))
          (by rw [TauCeti.toSphere_volume_apply_univ]; exact ENNReal.ofReal_lt_top)⟩
  exact Integrable.of_bound continuous_subtype_val.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by simp [norm_eq_of_mem_sphere])

omit [FiniteDimensional ℝ E] in
private lemma measurableSet_sphere_and_inner_nonneg (v : E) :
    MeasurableSet {x : E | ‖x‖ = 1 ∧ 0 ≤ ⟪x, v⟫} := by
  have hA_eq : {x : E | ‖x‖ = 1 ∧ 0 ≤ ⟪x, v⟫} = {x : E | ‖x‖ = 1} ∩ {x : E | 0 ≤ ⟪x, v⟫} := by
    ext x; exact Iff.rfl
  rw [hA_eq]
  exact (isClosed_eq continuous_norm continuous_const).measurableSet.inter
    (isClosed_le continuous_const (by fun_prop : Continuous fun x : E ↦ ⟪x, v⟫)).measurableSet

omit [FiniteDimensional ℝ E] in
private lemma measurableSet_sphere_and_inner_pos (v : E) :
    MeasurableSet {x : E | ‖x‖ = 1 ∧ 0 < ⟪x, v⟫} := by
  have hA_eq : {x : E | ‖x‖ = 1 ∧ 0 < ⟪x, v⟫} = {x : E | ‖x‖ = 1} ∩ {x : E | 0 < ⟪x, v⟫} := by
    ext x; exact Iff.rfl
  rw [hA_eq]
  exact (isClosed_eq continuous_norm continuous_const).measurableSet.inter
    (isOpen_lt continuous_const (by fun_prop : Continuous fun x : E ↦ ⟪x, v⟫)).measurableSet

private lemma integrableOn_id_euclideanHausdorffMeasure_two (hdim : Module.finrank ℝ E = 3)
    {A : Set E} (hA_sub : A ⊆ sphere (0 : E) 1) (hA_meas : MeasurableSet A) :
    IntegrableOn (id : E → E) A μHE[2] := by
  have hfin_sphere : μHE[2] (sphere (0 : E) 1) < ∞ := by
    have hcomp := TauCeti.euclideanHausdorffMeasure_sphere_zero_one_eq_ofReal (E := E)
    rw [hdim, show (3 : ℕ) - 1 = 2 by norm_num] at hcomp
    rw [hcomp]
    exact ENNReal.ofReal_lt_top
  have hfin : IsFiniteMeasure ((μHE[2] : Measure E).restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono hA_sub) hfin_sphere⟩
  refine Integrable.of_bound continuous_id.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem hA_meas] with x hx
  rw [id_eq, mem_sphere_zero_iff_norm.mp (hA_sub hx)]

/-- Reflection across `ℝ ∙ v` annihilates every component orthogonal to `v` in the open
hemisphere unit-normal integral. -/
theorem inner_setIntegral_openHemisphere_eq_zero (v : E) {w : E} (hw : w ∈ (ℝ ∙ v)ᗮ) :
    ⟪w, ∫ x in openHemisphere v, (x : E) ∂(volume : Measure E).toSphere⟫ = 0 := by
  let R : E ≃ₗᵢ[ℝ] E := (ℝ ∙ v).reflection
  have hRv : R v = v :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self v)
  have hpre : (R.sphereEquiv 1) ⁻¹' openHemisphere v = openHemisphere v := by
    ext x
    simp only [Set.mem_preimage, mem_openHemisphere, LinearIsometryEquiv.coe_sphereEquiv_apply]
    nth_rewrite 1 [← hRv]
    rw [R.inner_map_map]
  have hmp := measurePreserving_sphereEquiv_toSphere_volume R
  have hemb : MeasurableEmbedding (R.sphereEquiv 1) := by
    have heq : (R.sphereEquiv 1 : sphere (0 : E) 1 → sphere (0 : E) 1) = R.sphereHomeomorph 1 :=
      funext fun x ↦ Subtype.ext (by simp)
    exact heq ▸ (R.sphereHomeomorph 1).measurableEmbedding
  have hmap := hmp.setIntegral_preimage_emb hemb (fun x : sphere (0 : E) 1 ↦ (x : E))
    (openHemisphere v)
  rw [hpre] at hmap
  have hcoe : (fun x : sphere (0 : E) 1 ↦ ((R.sphereEquiv 1 x : sphere (0 : E) 1) : E)) =
      fun x : sphere (0 : E) 1 ↦ R (x : E) :=
    funext fun x ↦ LinearIsometryEquiv.coe_sphereEquiv_apply R 1 x
  rw [hcoe] at hmap
  have hint := integrableOn_coe_toSphere_volume (openHemisphere v)
  have hcomm := R.toContinuousLinearMap.integral_comp_comm hint
  change ∫ x in openHemisphere v, R (x : E) ∂(volume : Measure E).toSphere =
    R (∫ x in openHemisphere v, (x : E) ∂(volume : Measure E).toSphere) at hcomm
  rw [hcomm] at hmap
  have hmem : (∫ x in openHemisphere v, (x : E) ∂(volume : Measure E).toSphere) ∈ ℝ ∙ v :=
    (Submodule.reflection_eq_self_iff _).mp hmap
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal (ℝ ∙ v) w).mp hw _ hmem

/-- With respect to the normalized uniform probability measure on `S²` (`dim E = 3`), the axial
coordinate `⟪v, x⟫` integrates to `1 / 4` over `Metric.openHemisphere v`. -/
theorem setIntegral_openHemisphere_inner_uniformSphereMeasure (hdim : Module.finrank ℝ E = 3)
    {v : E} (hv : ‖v‖ = 1) :
    ∫ x in openHemisphere v, ⟪v, (x : E)⟫ ∂TauCeti.Probability.uniformSphereMeasure E = 1 / 4 := by
  let f : sphere (0 : E) 1 → ℝ := fun x ↦ ⟪v, (x : E)⟫
  have hf_meas : Measurable f := (continuous_const.inner continuous_subtype_val).measurable
  have hpre : openHemisphere v = f ⁻¹' Set.Ioi 0 := by
    ext x
    simp only [mem_openHemisphere, Set.mem_preimage, Set.mem_Ioi, f, real_inner_comm]
  have hd2 : 2 ≤ Module.finrank ℝ E := by omega
  have hmap := TauCeti.Probability.map_inner_uniformSphereMeasure hd2 v
  rw [hdim, Nat.cast_ofNat, hv, show ((3 : ℝ) - 1) / 2 = 1 by norm_num,
    TauCeti.Probability.betaMeasure_one_one] at hmap
  simp only [one_mul] at hmap
  have haff : (TauCeti.Probability.uniformMeasure (0 : ℝ) 1).map (fun x : ℝ ↦ -1 + 2 * x) =
      TauCeti.Probability.uniformMeasure (-1) 1 := by
    have hfun : (fun x : ℝ ↦ -1 + 2 * x) = fun x : ℝ ↦ (-1 : ℝ) + (1 - (-1)) * x := by
      ext x; ring
    rw [hfun]
    exact TauCeti.Probability.map_uniformMeasure_affine (by norm_num)
  rw [haff] at hmap
  change ∫ x in openHemisphere v, id (f x) ∂TauCeti.Probability.uniformSphereMeasure E = 1 / 4
  rw [hpre, ← setIntegral_map measurableSet_Ioi
    continuous_id.aestronglyMeasurable hf_meas.aemeasurable, hmap,
    TauCeti.Probability.uniformMeasure_eq_smul, Measure.restrict_smul, integral_smul_measure,
    Measure.restrict_restrict measurableSet_Ioi,
    show Set.Ioi (0 : ℝ) ∩ Set.Ioc (-1 : ℝ) 1 = Set.Ioc (0 : ℝ) 1 by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
      exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith, h2⟩⟩,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp only [id_eq, integral_id]
  norm_num [ENNReal.toReal_inv]

/-- With respect to `(volume : Measure E).toSphere` in dimension `3`, the axial coordinate `⟪v, x⟫`
integrates to `π` over `Metric.openHemisphere v`. -/
theorem setIntegral_openHemisphere_inner_toSphere_volume (hdim : Module.finrank ℝ E = 3)
    {v : E} (hv : ‖v‖ = 1) :
    ∫ x in openHemisphere v, ⟪v, (x : E)⟫ ∂(volume : Measure E).toSphere = Real.pi := by
  have hunif := setIntegral_openHemisphere_inner_uniformSphereMeasure hdim hv
  rw [TauCeti.Probability.uniformSphereMeasure_def,
    toSphere_volume_univ_of_finrank_eq_three hdim, Measure.restrict_smul,
    integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul] at hunif
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  field_simp at hunif ⊢
  linarith

/-- Exact open-hemisphere unit-normal integral on `S²`:
`∫ x in Metric.openHemisphere v, (x : E) ∂(volume : Measure E).toSphere = Real.pi • v`. -/
theorem setIntegral_openHemisphere_toSphere_volume (hdim : Module.finrank ℝ E = 3)
    {v : E} (hv : ‖v‖ = 1) :
    ∫ x in openHemisphere v, (x : E) ∂(volume : Measure E).toSphere = Real.pi • v := by
  let I : E := ∫ x in openHemisphere v, (x : E) ∂(volume : Measure E).toSphere
  have hint := integrableOn_coe_toSphere_volume (openHemisphere v)
  have hI_orth : ∀ w ∈ (ℝ ∙ v)ᗮ, ⟪w, I⟫ = 0 :=
    fun w hw ↦ inner_setIntegral_openHemisphere_eq_zero v hw
  have hI_mem : I ∈ ℝ ∙ v := by
    rw [← (ℝ ∙ v).orthogonal_orthogonal]
    exact (Submodule.mem_orthogonal (ℝ ∙ v)ᗮ I).mpr hI_orth
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hI_mem
  have hvI : ⟪v, I⟫ = Real.pi := by
    have hcomm := (innerSL ℝ v).integral_comp_comm hint
    simpa [I] using hcomm.symm.trans (setIntegral_openHemisphere_inner_toSphere_volume hdim hv)
  have hc_eq : c = Real.pi := by
    rw [← hc, real_inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one] at hvI
    exact hvI
  exact hc.symm.trans (hc_eq ▸ rfl)

/-- Exact closed-hemisphere unit-normal integral on `S²`:
`∫ x in Metric.closedHemisphere v, (x : E) ∂(volume : Measure E).toSphere = Real.pi • v`. -/
theorem setIntegral_closedHemisphere_toSphere_volume (hdim : Module.finrank ℝ E = 3)
    {v : E} (hv : ‖v‖ = 1) :
    ∫ x in closedHemisphere v, (x : E) ∂(volume : Measure E).toSphere = Real.pi • v := by
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv; exact zero_ne_one hv
  have heq : TauCeti.sphereEquator v = {x : sphere (0 : E) 1 | ⟪(x : E), v⟫ = 0} := by
    ext x
    exact TauCeti.mem_sphereEquator
  have hnull : (volume : Measure E).toSphere (TauCeti.sphereEquator v) = 0 :=
    heq ▸ toSphere_volume_greatCircle_eq_zero hv_ne
  have hae : closedHemisphere v =ᵐ[(volume : Measure E).toSphere] openHemisphere v := by
    rw [← closedHemisphere_diff_sphereEquator_eq_openHemisphere v]
    have hdiff1 : closedHemisphere v \ (closedHemisphere v \ TauCeti.sphereEquator v) ⊆
        TauCeti.sphereEquator v := fun _ hx ↦ by
      simp only [Set.mem_sdiff, not_and, not_not] at hx
      exact hx.2 hx.1
    have hdiff2 : (closedHemisphere v \ TauCeti.sphereEquator v) \ closedHemisphere v = ∅ := by
      ext x; simp
    exact MeasureTheory.ae_eq_set.mpr
      ⟨measure_mono_null hdiff1 hnull, by rw [hdiff2, measure_empty]⟩
  rw [Measure.restrict_congr_set hae]
  exact setIntegral_openHemisphere_toSphere_volume hdim hv

/-- Continuous-linear-map evaluation of the open-hemisphere `Measure.toSphere volume` integral
on `S²`. -/
theorem setIntegral_clm_openHemisphere_toSphere_volume [CompleteSpace F]
    (hdim : Module.finrank ℝ E = 3) {v : E} (hv : ‖v‖ = 1) (L : E →L[ℝ] F) :
    ∫ x in openHemisphere v, L (x : E) ∂(volume : Measure E).toSphere = Real.pi • L v := by
  rw [L.integral_comp_comm (integrableOn_coe_toSphere_volume (openHemisphere v)),
    setIntegral_openHemisphere_toSphere_volume hdim hv, L.map_smul]

/-- Continuous-linear-map evaluation of the closed-hemisphere `Measure.toSphere volume` integral
on `S²`. -/
theorem setIntegral_clm_closedHemisphere_toSphere_volume [CompleteSpace F]
    (hdim : Module.finrank ℝ E = 3) {v : E} (hv : ‖v‖ = 1) (L : E →L[ℝ] F) :
    ∫ x in closedHemisphere v, L (x : E) ∂(volume : Measure E).toSphere = Real.pi • L v := by
  rw [L.integral_comp_comm (integrableOn_coe_toSphere_volume (closedHemisphere v)),
    setIntegral_closedHemisphere_toSphere_volume hdim hv, L.map_smul]

/-- Ambient `μHE[2]` closed-hemisphere unit-normal integral on `S²` (`dim E = 3`):
`∫ x in {x : E | ‖x‖ = 1 ∧ 0 ≤ ⟪x, v⟫}, x ∂μHE[2] = Real.pi • v`. -/
theorem setIntegral_setOf_inner_nonneg_euclideanHausdorffMeasure_two
    (hdim : Module.finrank ℝ E = 3) {v : E} (hv : ‖v‖ = 1) :
    ∫ x in {x : E | ‖x‖ = 1 ∧ 0 ≤ ⟪x, v⟫}, x ∂μHE[2] = Real.pi • v := by
  let A : Set E := {x : E | ‖x‖ = 1 ∧ 0 ≤ ⟪x, v⟫}
  have hA_sub : A ⊆ sphere (0 : E) 1 := fun x hx ↦ mem_sphere_zero_iff_norm.mpr hx.1
  have hA_meas : MeasurableSet A := measurableSet_sphere_and_inner_nonneg v
  have hcomp := TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := E)
  rw [hdim, show (3 : ℕ) - 1 = 2 by norm_num] at hcomp
  have hpre : ((↑) : sphere (0 : E) 1 → E) ⁻¹' A = closedHemisphere v := by
    ext x
    simp [A, mem_closedHemisphere]
  have hemb : MeasurableEmbedding ((↑) : sphere (0 : E) 1 → E) :=
    MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet
  calc
    ∫ x in A, x ∂μHE[2]
      = ∫ x in A, x ∂((μHE[2] : Measure E).restrict (sphere (0 : E) 1)) := by
          rw [Measure.restrict_restrict hA_meas, Set.inter_eq_left.mpr hA_sub]
    _ = ∫ x in A, x ∂((volume : Measure E).toSphere.map (↑)) := by rw [hcomp]
    _ = ∫ x in closedHemisphere v, (x : E) ∂(volume : Measure E).toSphere := by
          rw [hemb.setIntegral_map, hpre]
    _ = Real.pi • v := setIntegral_closedHemisphere_toSphere_volume hdim hv

/-- Ambient `μHE[2]` open-hemisphere unit-normal integral on `S²` (`dim E = 3`):
`∫ x in {x : E | ‖x‖ = 1 ∧ 0 < ⟪x, v⟫}, x ∂μHE[2] = Real.pi • v`. -/
theorem setIntegral_setOf_inner_pos_euclideanHausdorffMeasure_two
    (hdim : Module.finrank ℝ E = 3) {v : E} (hv : ‖v‖ = 1) :
    ∫ x in {x : E | ‖x‖ = 1 ∧ 0 < ⟪x, v⟫}, x ∂μHE[2] = Real.pi • v := by
  let A : Set E := {x : E | ‖x‖ = 1 ∧ 0 < ⟪x, v⟫}
  have hA_sub : A ⊆ sphere (0 : E) 1 := fun x hx ↦ mem_sphere_zero_iff_norm.mpr hx.1
  have hA_meas : MeasurableSet A := measurableSet_sphere_and_inner_pos v
  have hcomp := TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := E)
  rw [hdim, show (3 : ℕ) - 1 = 2 by norm_num] at hcomp
  have hpre : ((↑) : sphere (0 : E) 1 → E) ⁻¹' A = openHemisphere v := by
    ext x
    simp [A, mem_openHemisphere]
  have hemb : MeasurableEmbedding ((↑) : sphere (0 : E) 1 → E) :=
    MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet
  calc
    ∫ x in A, x ∂μHE[2]
      = ∫ x in A, x ∂((μHE[2] : Measure E).restrict (sphere (0 : E) 1)) := by
          rw [Measure.restrict_restrict hA_meas, Set.inter_eq_left.mpr hA_sub]
    _ = ∫ x in A, x ∂((volume : Measure E).toSphere.map (↑)) := by rw [hcomp]
    _ = ∫ x in openHemisphere v, (x : E) ∂(volume : Measure E).toSphere := by
          rw [hemb.setIntegral_map, hpre]
    _ = Real.pi • v := setIntegral_openHemisphere_toSphere_volume hdim hv

/-- Continuous-linear-map evaluation of the ambient `μHE[2]` closed-hemisphere unit-normal
integral on `S²`. -/
theorem setIntegral_clm_setOf_inner_nonneg_euclideanHausdorffMeasure_two [CompleteSpace F]
    (hdim : Module.finrank ℝ E = 3) {v : E} (hv : ‖v‖ = 1) (L : E →L[ℝ] F) :
    ∫ x in {x : E | ‖x‖ = 1 ∧ 0 ≤ ⟪x, v⟫}, L x ∂μHE[2] = Real.pi • L v := by
  let A : Set E := {x : E | ‖x‖ = 1 ∧ 0 ≤ ⟪x, v⟫}
  have hA_sub : A ⊆ sphere (0 : E) 1 := fun x hx ↦ mem_sphere_zero_iff_norm.mpr hx.1
  have hint := integrableOn_id_euclideanHausdorffMeasure_two hdim hA_sub
    (measurableSet_sphere_and_inner_nonneg v)
  have hcomm := L.integral_comp_comm hint
  dsimp only [id_eq] at hcomm
  rw [hcomm, setIntegral_setOf_inner_nonneg_euclideanHausdorffMeasure_two hdim hv, L.map_smul]

/-- Continuous-linear-map evaluation of the ambient `μHE[2]` open-hemisphere unit-normal
integral on `S²`. -/
theorem setIntegral_clm_setOf_inner_pos_euclideanHausdorffMeasure_two [CompleteSpace F]
    (hdim : Module.finrank ℝ E = 3) {v : E} (hv : ‖v‖ = 1) (L : E →L[ℝ] F) :
    ∫ x in {x : E | ‖x‖ = 1 ∧ 0 < ⟪x, v⟫}, L x ∂μHE[2] = Real.pi • L v := by
  let A : Set E := {x : E | ‖x‖ = 1 ∧ 0 < ⟪x, v⟫}
  have hA_sub : A ⊆ sphere (0 : E) 1 := fun x hx ↦ mem_sphere_zero_iff_norm.mpr hx.1
  have hint := integrableOn_id_euclideanHausdorffMeasure_two hdim hA_sub
    (measurableSet_sphere_and_inner_pos v)
  have hcomm := L.integral_comp_comm hint
  dsimp only [id_eq] at hcomm
  rw [hcomm, setIntegral_setOf_inner_pos_euclideanHausdorffMeasure_two hdim hv, L.map_smul]

end HemisphereIntegral

/-! ### Concrete Non-Degenerate Witnesses on `ℝ²` and `ℝ³` -/

section Witnesses

/-- Concrete positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)`: on the upper/right
great half-circle from `p = (1, 0)` with orthogonal companion `q = (0, 1)`, the `μHE[1]`
unit-normal integral equals `2 • p` (nonzero, and distinct from `(π / 2) • p`), while the
full-circle integral vanishes. -/
theorem unitNormalIntegral_euclideanFinTwo_witness :
    let p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    let q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
    (∫ y in greatHalfCircle p q, y ∂μHE[1]) = (2 : ℝ) • (p : EuclideanSpace ℝ (Fin 2)) ∧
    (∫ y in greatHalfCircle p q, y ∂μHE[1]) ≠ 0 ∧
    (∫ y in greatHalfCircle p q, y ∂μHE[1]) ≠
      (Real.pi / 2) • (p : EuclideanSpace ℝ (Fin 2)) ∧
    (∫ y in (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩
      (Submodule.span ℝ {(p : EuclideanSpace ℝ (Fin 2)),
        (q : EuclideanSpace ℝ (Fin 2))} : Set (EuclideanSpace ℝ (Fin 2)))),
      y ∂μHE[1]) = 0 := by
  let p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
  have hpq : ⟪(p : EuclideanSpace ℝ (Fin 2)), (q : EuclideanSpace ℝ (Fin 2))⟫ = 0 := by
    simp [p, q, EuclideanSpace.inner_single_right]
  have hp_ne : (p : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h0 ↦ by
    have h := norm_eq_of_mem_sphere p
    rw [h0, norm_zero] at h
    exact zero_ne_one h
  have hint := setIntegral_greatHalfCircle p q hpq
  refine ⟨hint, ?_, ?_, setIntegral_greatCircle_euclideanHausdorffMeasure p q⟩
  · rw [hint]
    exact smul_ne_zero two_ne_zero hp_ne
  · rw [hint]
    exact two_smul_ne_pi_div_two_smul hp_ne

/-- Concrete positive and negative witnesses on `EuclideanSpace ℝ (Fin 3)`: for the north pole
`v = e₂`, the `μHE[2]` hemisphere integral equals `π • e₂ ≠ 0`, the `μHE[2]` full-sphere integral
equals `0`, and the `μHE[1]` half-equator integral around `e₀` toward `e₁` equals `2 • e₁`. -/
theorem unitNormalIntegral_euclideanFinThree_witness :
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    (∫ x in {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = 1 ∧ 0 ≤ ⟪x, e₂⟫}, x ∂μHE[2]) =
      Real.pi • e₂ ∧
    (∫ x in {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = 1 ∧ 0 ≤ ⟪x, e₂⟫}, x ∂μHE[2]) ≠ 0 ∧
    (∫ x in sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, x ∂μHE[2]) = 0 ∧
    (∫ u in {u : EuclideanSpace ℝ (Fin 3) | ‖u‖ = 1 ∧ ⟪u, e₀⟫ = 0 ∧ 0 ≤ ⟪u, e₁⟫},
      u ∂μHE[1]) = (2 : ℝ) • e₁ ∧
    (2 : ℝ) • e₁ ≠ (Real.pi / 2) • e₁ := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have he₂ : ‖e₂‖ = 1 := by simp [e₂]
  have h01 : ⟪e₀, e₁⟫ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_right]
  have he₂_ne : e₂ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he₂; exact zero_ne_one he₂
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he₁; exact zero_ne_one he₁
  have hhemi := setIntegral_setOf_inner_nonneg_euclideanHausdorffMeasure_two
    finrank_euclideanSpace_fin he₂
  have heq := setIntegral_setOf_inner_zero_nonneg_euclideanHausdorffMeasure
    finrank_euclideanSpace_fin he₀ he₁ h01
  refine ⟨hhemi, ?_, setIntegral_sphere_euclideanHausdorffMeasure 2 1, heq,
    two_smul_ne_pi_div_two_smul he₁_ne⟩
  rw [hhemi]
  exact smul_ne_zero Real.pi_ne_zero he₂_ne

end Witnesses

end InnerProductGeometry
