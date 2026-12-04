module

public import PaperLib.Geometry.Convex.PseudoCone.Integral
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# $L_p$ Gaussian Surface Area Measure of $C$-Pseudo-Cones

This module defines and develops the $L_p$ Gaussian surface area measure
$S_{p,\gamma_E}(K, \cdot)$ of a $C$-pseudo-cone $K$ in a finite-dimensional real inner product
space $E$ of dimension $n = \dim_{\mathbb{R}} E$:

- **Definition on the inner frontier**: `Convex.lpGaussianSurfaceAreaMeasure` pushes forward the
  weighted $(n - 1)$-dimensional Euclidean Hausdorff measure on $\partial_i K = \partial K \cap
  \mathrm{int}\, C$ along the spherical image map $\nu_K$ and restricts to $\Omega_{C^\circ}$,
  with `Convex.gaussianSurfaceAreaMeasure` as the $p = 1$ specialization.
- **Spherical pullback and integration formulas**: representation of
  `lpGaussianSurfaceAreaMeasure C p K` as the pushforward along the radial Gauss map $\alpha_K$ of
  the spherical measure $\sigma\llcorner \Omega_C$ weighted by
  $(2\pi)^{-n/2} \overline{h}_K(\alpha_K(v))^{-p} \varrho_K(v)^n e^{-\varrho_K(v)^2/2}$, together
  with Borel evaluation, `ENNReal` Lebesgue integration, and Bochner integrability and integral
  formulas.
- **Scaling and orthogonal equivariance**: transformation under positive dilations $c \cdot K$ and
  linear isometry equivalences (in particular negation $-K$ in $-C$).
- **Non-vacuity witness**: strict positivity of
  `gaussianSurfaceAreaMeasure nonnegQuadrantFinTwo diagWulffFinTwo` on `omegaDualCone` in
  `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Convex.lpGaussianSurfaceAreaMeasure`, `Convex.lpGaussianSurfaceAreaMeasure_def`,
  `Convex.gaussianSurfaceAreaMeasure`, `Convex.gaussianSurfaceAreaMeasure_def`,
  `Convex.gaussianSurfaceAreaMeasure_eq_withDensity`.
- `Convex.lpGaussianSurfaceAreaMeasure_eq_map_omegaCone`,
  `Convex.lintegral_lpGaussianSurfaceAreaMeasure`,
  `Convex.lpGaussianSurfaceAreaMeasure_apply`,
  `Convex.lpGaussianSurfaceAreaMeasure_apply_of_subset`,
  `Convex.integrable_lpGaussianSurfaceAreaMeasure_iff`,
  `Convex.integral_lpGaussianSurfaceAreaMeasure`,
  `Convex.gaussianSurfaceAreaMeasure_apply`,
  `Convex.integral_gaussianSurfaceAreaMeasure`.
- `Convex.lpGaussianSurfaceAreaMeasure_smul`,
  `Convex.lpGaussianSurfaceAreaMeasure_map_linearIsometryEquiv`,
  `Convex.lpGaussianSurfaceAreaMeasure_neg`.
- `Convex.gaussianSurfaceAreaMeasure_omegaDualCone_diagWulffFinTwo_pos`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Module Set Topology TauCeti
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Convex

/-! ### Private spherical, isometry, and measurability helpers -/

private lemma norm_sphere_one {E : Type*} [NormedAddCommGroup E] (u : sphere (0 : E) 1) :
    ‖(u : E)‖ = 1 :=
  norm_eq_of_mem_sphere u

private lemma nontrivial_of_isPseudoCone {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] {K : Set E} (hK : IsPseudoCone K) : Nontrivial E :=
  let ⟨y, hy⟩ := hK.nonempty
  ⟨⟨y, 0, fun h0 ↦ hK.zero_notMem (h0 ▸ hy)⟩⟩

private def negLinearIsometryEquiv (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : E ≃ₗᵢ[ℝ] E where
  toLinearEquiv :=
    { toFun := Neg.neg
      map_add' := neg_add
      map_smul' := fun c x ↦ by simp [smul_neg]
      invFun := Neg.neg
      left_inv := neg_neg
      right_inv := neg_neg }
  norm_map' := norm_neg

private lemma coe_properCone_map_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (C : ProperCone ℝ E) (g : E ≃ₗᵢ[ℝ] E) :
    (C.map g.toContinuousLinearEquiv.toContinuousLinearMap : Set E) = g '' (C : Set E) := by
  ext y; rw [SetLike.mem_coe, ProperCone.mem_map]
  change y ∈ ((C.toPointedCone.map
    (g.toContinuousLinearEquiv.toContinuousLinearMap : E →ₗ[ℝ] E)).closure : Set E) ↔ _
  rw [PointedCone.coe_closure, PointedCone.coe_map]
  have hcl : closure (((g.toContinuousLinearEquiv.toContinuousLinearMap : E →ₗ[ℝ] E) ''
      ((C.toPointedCone : PointedCone ℝ E) : Set E))) = g '' (C : Set E) := by
    change closure ((g : E → E) '' (C : Set E)) = g '' (C : Set E)
    exact (g.toHomeomorph.isClosed_image.mpr C.isClosed).closure_eq
  rw [hcl]

/-! ### $L_p$ Gaussian surface area measure -/

section LpGaussianSurfaceAreaMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **$L_p$ Gaussian surface area measure** $S_{p,\gamma_E}(K, \cdot)$ of `K` in `C`,
restricted to `omegaDualCone C`. -/
@[expose] def lpGaussianSurfaceAreaMeasure [Nontrivial E] (C : ProperCone ℝ E) (p : ℝ)
    (K : Set E) : Measure (Metric.sphere (0 : E) 1) :=
  ((((μHE[Module.finrank ℝ E - 1] : Measure E).restrict (innerFrontier C K)).withDensity
    fun x ↦ ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      |⟪x, (sphericalImageMap K x).1⟫| ^ (1 - p) * Real.exp (-‖x‖ ^ 2 / 2))).map
    (sphericalImageMap K)).restrict (omegaDualCone C)

theorem lpGaussianSurfaceAreaMeasure_def [Nontrivial E] (C : ProperCone ℝ E) (p : ℝ) (K : Set E) :
    lpGaussianSurfaceAreaMeasure C p K =
      ((((μHE[Module.finrank ℝ E - 1] : Measure E).restrict (innerFrontier C K)).withDensity
        fun x ↦ ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          |⟪x, (sphericalImageMap K x).1⟫| ^ (1 - p) * Real.exp (-‖x‖ ^ 2 / 2))).map
        (sphericalImageMap K)).restrict (omegaDualCone C) := rfl

/-- The **Gaussian surface area measure** $S_{\gamma_E}(K, \cdot) = S_{1,\gamma_E}(K, \cdot)$. -/
@[expose] def gaussianSurfaceAreaMeasure [Nontrivial E] (C : ProperCone ℝ E) (K : Set E) :
    Measure (Metric.sphere (0 : E) 1) := lpGaussianSurfaceAreaMeasure C 1 K

theorem gaussianSurfaceAreaMeasure_def [Nontrivial E] (C : ProperCone ℝ E) (K : Set E) :
    gaussianSurfaceAreaMeasure C K = lpGaussianSurfaceAreaMeasure C 1 K := rfl

/-- Density representation of `gaussianSurfaceAreaMeasure`. -/
theorem gaussianSurfaceAreaMeasure_eq_withDensity [Nontrivial E] (C : ProperCone ℝ E)
    (K : Set E) :
    gaussianSurfaceAreaMeasure C K =
      ((((μHE[Module.finrank ℝ E - 1] : Measure E).restrict (innerFrontier C K)).withDensity
        fun x ↦ ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-‖x‖ ^ 2 / 2))).map (sphericalImageMap K)).restrict (omegaDualCone C) := by
  simp [gaussianSurfaceAreaMeasure_def, lpGaussianSurfaceAreaMeasure_def]

private def lpOmegaDensity (K : Set E) (p : ℝ) : Metric.sphere (0 : E) 1 → ℝ := fun v ↦
  (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    absPseudoSupportFun K (radialGaussMapPC K v).1 ^ (-p) *
    pseudoRadialFun K v.1 ^ Module.finrank ℝ E *
    Real.exp (-pseudoRadialFun K v.1 ^ 2 / 2)

private def lpOmegaWeight (K : Set E) (p : ℝ) : Metric.sphere (0 : E) 1 → ℝ≥0∞ := fun v ↦
  ENNReal.ofReal (lpOmegaDensity K p v)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma lpOmegaDensity_nonneg {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) (p : ℝ) :
    0 ≤ lpOmegaDensity K p v := by
  dsimp [lpOmegaDensity]
  exact mul_nonneg (mul_nonneg (mul_nonneg
    (Real.rpow_nonneg (mul_pos two_pos Real.pi_pos).le _)
    (Real.rpow_nonneg (absPseudoSupportFun_radialGaussMapPC_pos hK hv).le _))
    (pow_nonneg (pseudoRadialFun_nonneg _ _) _)) (Real.exp_pos _).le

private lemma aemeasurable_radialGaussMapPC {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) :
    AEMeasurable (radialGaussMapPC K)
      ((volume : Measure E).toSphere.restrict (omegaCone C)) := by
  by_cases hint : (interior (C : Set E)).Nonempty
  · obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ :=
      exists_measurable_superset_of_null (toSphere_singularRadialDirs_eq_zero hK)
    have hrestr : (volume : Measure E).toSphere.restrict (omegaCone C \ N) =
        (volume : Measure E).toSphere.restrict (omegaCone C) :=
      Measure.restrict_congr_set (sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right
        hN_zero))
    rw [← hrestr]
    exact ((continuousOn_radialGaussMapPC hK hint).mono
      (Set.sdiff_subset_sdiff_right hN_sub)).aemeasurable
      ((isOpen_omegaCone C).measurableSet.diff hN_meas)
  · have hemp : omegaCone C = ∅ := by
      ext v; simp only [mem_omegaCone, Set.mem_empty_iff_false, iff_false]
      exact fun hv ↦ hint ⟨v.1, hv⟩
    rw [hemp, Measure.restrict_empty]; exact aemeasurable_zero_measure

private lemma aemeasurable_sphericalImageMap_innerFrontier [Nontrivial E] {C : ProperCone ℝ E}
    {K : Set E} (hK : IsCPseudoCone C K) :
    AEMeasurable (sphericalImageMap K)
      ((μHE[Module.finrank ℝ E - 1] : Measure E).restrict (innerFrontier C K)) := by
  let e : ↥(omegaCone C) → E := (omegaCone C).domRestrict (pseudoRadialMap K)
  have he : MeasurableEmbedding e :=
    (continuousOn_pseudoRadialMap hK).measurableEmbedding (isOpen_omegaCone C).measurableSet
      ((pseudoRadialMap_injOn hK.isPseudoCone).mono (omegaCone_subset_omegaConeSet hK))
  let w : Metric.sphere (0 : E) 1 → ℝ≥0∞ := fun v ↦
    ENNReal.ofReal (pseudoRadialFun K v.1 ^ (Module.finrank ℝ E - 1) /
      |⟪v.1, (radialGaussMapPC K v).1⟫|)
  let μ_dom : Measure ↥(omegaCone C) :=
    Measure.comap ((↑) : ↥(omegaCone C) → Metric.sphere (0 : E) 1)
      (((volume : Measure E).toSphere).withDensity w)
  have haem_map : AEMeasurable (radialGaussMapPC K)
      (μ_dom.map ((↑) : ↥(omegaCone C) → Metric.sphere (0 : E) 1)) := by
    rw [map_comap_subtype_coe (isOpen_omegaCone C).measurableSet _,
      restrict_withDensity (isOpen_omegaCone C).measurableSet]
    exact (aemeasurable_radialGaussMapPC hK).mono_ac
      (withDensity_absolutelyContinuous ((volume : Measure E).toSphere.restrict (omegaCone C)) w)
  obtain ⟨g, hg_meas, hg_ae⟩ :=
    (show AEMeasurable (sphericalImageMap K ∘ e) μ_dom from
      haem_map.comp_measurable measurable_subtype_coe)
  obtain ⟨v₀, hv₀⟩ := exists_norm_eq E zero_le_one
  obtain ⟨g', hg'_meas, hg'_eq⟩ := he.exists_measurable_extend hg_meas
    (fun _ ↦ ⟨v₀, mem_sphere_zero_iff_norm.mpr hv₀⟩)
  obtain ⟨T, hT_sub, hT_meas, hT_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hg_ae)
  have hbad_null : (Measure.map e μ_dom) ((e '' T) ∪ (Set.range e)ᶜ) = 0 := by
    rw [Measure.map_apply he.measurable ((he.measurableSet_image.mpr hT_meas).union
      he.measurableSet_range.compl)]
    have hpre : e ⁻¹' ((e '' T) ∪ (Set.range e)ᶜ) = T := by
      ext a; simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Set.mem_compl_iff,
        Set.mem_range, not_exists]
      refine ⟨?_, fun ha ↦ Or.inl ⟨a, ha, rfl⟩⟩
      rintro (⟨b, hb, hba⟩ | hnot)
      · exact (he.injective hba) ▸ hb
      · exact False.elim (hnot a rfl)
    rwa [hpre]
  rw [restrict_euclideanHausdorffMeasure_innerFrontier_eq_map hK]
  refine ⟨g', hg'_meas, ?_⟩
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun y hy ↦ ?_) hbad_null
  by_contra hnot
  simp only [Set.mem_union, Set.mem_image, Set.mem_compl_iff, Set.mem_range, not_or, not_exists,
    not_and, not_forall, not_not] at hnot
  obtain ⟨hnotT, a, rfl⟩ := hnot
  exact hy ((by_contra fun hne ↦ hnotT a (hT_sub hne) rfl :
    sphericalImageMap K (e a) = g a).trans (congrFun hg'_eq a).symm)

private lemma aemeasurable_lpGaussianDensity [Nontrivial E] {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) (p : ℝ) :
    AEMeasurable (fun x : E ↦ ENNReal.ofReal
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        |⟪x, (sphericalImageMap K x).1⟫| ^ (1 - p) * Real.exp (-‖x‖ ^ 2 / 2)))
      ((μHE[Module.finrank ℝ E - 1] : Measure E).restrict (innerFrontier C K)) := by
  have hm_in : AEMeasurable (fun x : E ↦ ⟪x, (sphericalImageMap K x).1⟫)
      ((μHE[Module.finrank ℝ E - 1] : Measure E).restrict (innerFrontier C K)) :=
    (continuous_inner (𝕜 := ℝ) (E := E)).measurable.comp_aemeasurable
      (aemeasurable_id.prodMk (measurable_subtype_coe.comp_aemeasurable
        (aemeasurable_sphericalImageMap_innerFrontier hK)))
  have hm_abs : AEMeasurable (fun x : E ↦ |⟪x, (sphericalImageMap K x).1⟫|)
      ((μHE[Module.finrank ℝ E - 1] : Measure E).restrict (innerFrontier C K)) :=
    continuous_abs.measurable.comp_aemeasurable hm_in
  exact (((hm_abs.pow_const (1 - p)).const_mul _).mul
    (Continuous.measurable (by fun_prop)).aemeasurable).ennreal_ofReal

private lemma aemeasurable_lpOmegaWeight {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) (p : ℝ) :
    AEMeasurable (lpOmegaWeight K p)
      ((volume : Measure E).toSphere.restrict (omegaCone C)) := by
  have hm_rad : AEMeasurable (fun v : Metric.sphere (0 : E) 1 ↦ pseudoRadialFun K v.1)
      ((volume : Measure E).toSphere.restrict (omegaCone C)) :=
    (continuousOn_pseudoRadialFun_omegaCone hK).aemeasurable (isOpen_omegaCone C).measurableSet
  have hm_in : AEMeasurable (fun v : Metric.sphere (0 : E) 1 ↦
      |⟪v.1, (radialGaussMapPC K v).1⟫|)
      ((volume : Measure E).toSphere.restrict (omegaCone C)) :=
    continuous_abs.measurable.comp_aemeasurable
      ((continuous_inner (𝕜 := ℝ) (E := E)).measurable.comp_aemeasurable
        (measurable_subtype_coe.aemeasurable.prodMk
          (measurable_subtype_coe.comp_aemeasurable (aemeasurable_radialGaussMapPC hK))))
  have hm_h : AEMeasurable (fun v : Metric.sphere (0 : E) 1 ↦
      absPseudoSupportFun K (radialGaussMapPC K v).1)
      ((volume : Measure E).toSphere.restrict (omegaCone C)) := by
    refine (hm_rad.mul hm_in).congr ?_
    filter_upwards [ae_restrict_mem (isOpen_omegaCone C).measurableSet] with v hv
    exact (absPseudoSupportFun_radialGaussMapPC_eq hK hv).symm
  exact ((((hm_h.pow_const (-p)).const_mul _).mul (hm_rad.pow_const _)).mul
    (((hm_rad.pow_const 2).neg.div_const 2).exp)).ennreal_ofReal

private lemma aemeasurable_radialGaussMapPC_withDensity {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) (p : ℝ) :
    AEMeasurable (radialGaussMapPC K)
      (((volume : Measure E).toSphere.restrict (omegaCone C)).withDensity
        (lpOmegaWeight K p)) :=
  (aemeasurable_radialGaussMapPC hK).mono_ac
    (withDensity_absolutelyContinuous ((volume : Measure E).toSphere.restrict (omegaCone C))
      (lpOmegaWeight K p))

private lemma aesm_indicator_lp [Nontrivial E] {C : ProperCone ℝ E} {K : Set E}
    (p : ℝ) {f : Metric.sphere (0 : E) 1 → ℝ}
    (hf : AEStronglyMeasurable f (lpGaussianSurfaceAreaMeasure C p K))
    (hmap_eq : lpGaussianSurfaceAreaMeasure C p K =
      (Measure.map (radialGaussMapPC K)
        (((volume : Measure E).toSphere.restrict (omegaCone C)).withDensity
          (lpOmegaWeight K p))).restrict (omegaDualCone C)) :
    AEStronglyMeasurable ((omegaDualCone C).indicator f)
      (Measure.map (radialGaussMapPC K)
        (((volume : Measure E).toSphere.restrict (omegaCone C)).withDensity
          (lpOmegaWeight K p))) :=
  (aestronglyMeasurable_indicator_iff (isOpen_omegaDualCone C).measurableSet).mpr (hmap_eq ▸ hf)

private lemma nullMeasurableSet_omegaCone_inter_radialGaussMapPC {C : ProperCone ℝ E}
    {K : Set E} (hK : IsCPseudoCone C K) {T : Set (Metric.sphere (0 : E) 1)}
    (hT : MeasurableSet T) :
    NullMeasurableSet {v ∈ omegaCone C | radialGaussMapPC K v ∈ T}
      (volume : Measure E).toSphere := by
  have hns : NullMeasurableSet (radialGaussMapPC K ⁻¹' T)
      ((volume : Measure E).toSphere.restrict (omegaCone C)) :=
    (aemeasurable_radialGaussMapPC hK).nullMeasurableSet_preimage hT
  rwa [nullMeasurableSet_restrict (isOpen_omegaCone C).measurableSet.nullMeasurableSet,
    Set.inter_comm] at hns

/-- **Spherical pullback representation of `lpGaussianSurfaceAreaMeasure`**. -/
theorem lpGaussianSurfaceAreaMeasure_eq_map_omegaCone [Nontrivial E] {C : ProperCone ℝ E}
    {K : Set E} (hK : IsCPseudoCone C K) (p : ℝ) :
    lpGaussianSurfaceAreaMeasure C p K =
      (Measure.map (radialGaussMapPC K)
        (((volume : Measure E).toSphere.restrict (omegaCone C)).withDensity
          fun v ↦ ENNReal.ofReal
            ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
              absPseudoSupportFun K (radialGaussMapPC K v).1 ^ (-p) *
              pseudoRadialFun K v.1 ^ Module.finrank ℝ E *
              Real.exp (-pseudoRadialFun K v.1 ^ 2 / 2)))).restrict (omegaDualCone C) := by
  let dens : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal
    ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      |⟪x, (sphericalImageMap K x).1⟫| ^ (1 - p) * Real.exp (-‖x‖ ^ 2 / 2))
  have haem_s := (aemeasurable_sphericalImageMap_innerFrontier hK).mono_ac
    (withDensity_absolutelyContinuous
      ((μHE[Module.finrank ℝ E - 1] : Measure E).restrict (innerFrontier C K)) dens)
  have haem_rw := aemeasurable_radialGaussMapPC_withDensity hK p
  change _ = (Measure.map (radialGaussMapPC K)
    (((volume : Measure E).toSphere.restrict (omegaCone C)).withDensity
      (lpOmegaWeight K p))).restrict (omegaDualCone C)
  ext η hη
  have hT := hη.inter (isOpen_omegaDualCone C).measurableSet
  rw [lpGaussianSurfaceAreaMeasure_def, Measure.restrict_apply hη, Measure.restrict_apply hη,
    ← lintegral_indicator_one hT, ← lintegral_indicator_one hT,
    lintegral_map' (measurable_one.indicator hT).aemeasurable haem_s,
    lintegral_map' (measurable_one.indicator hT).aemeasurable haem_rw,
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ (aemeasurable_lpGaussianDensity hK p)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ (aemeasurable_lpOmegaWeight hK p)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    lintegral_innerFrontier_eq_lintegral_omegaCone_absSupport hK]
  refine setLIntegral_congr_fun (isOpen_omegaCone C).measurableSet fun v hv ↦ ?_
  have hρ_pos :=
    (exists_smul_eq_pseudoRadialFun hK.isPseudoCone (omegaCone_subset_omegaConeSet hK hv)).1
  have habs_pos := absPseudoSupportFun_radialGaussMapPC_pos hK hv
  have hs_eq : sphericalImageMap K (pseudoRadialMap K v) = radialGaussMapPC K v := rfl
  have hinner_abs : |⟪pseudoRadialMap K v, (radialGaussMapPC K v).1⟫| =
      absPseudoSupportFun K (radialGaussMapPC K v).1 := by
    rw [pseudoRadialMap_def, real_inner_smul_left, abs_mul, abs_of_nonneg hρ_pos.le,
      absPseudoSupportFun_radialGaussMapPC_eq hK hv]
  have hrhs_dens : dens (pseudoRadialMap K v) *
      ENNReal.ofReal (pseudoRadialFun K v.1 ^ Module.finrank ℝ E /
        absPseudoSupportFun K (radialGaussMapPC K v).1) = lpOmegaWeight K p v := by
    dsimp [dens, lpOmegaWeight, lpOmegaDensity]
    rw [hs_eq, hinner_abs, norm_pseudoRadialMap, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hrpow : absPseudoSupportFun K (radialGaussMapPC K v).1 ^ (1 - p) /
        absPseudoSupportFun K (radialGaussMapPC K v).1 =
        absPseudoSupportFun K (radialGaussMapPC K v).1 ^ (-p) := by
      conv_rhs => rw [show -p = (1 - p) - 1 by ring]
      exact (Real.rpow_sub_one habs_pos.ne' (1 - p)).symm
    calc (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          absPseudoSupportFun K (radialGaussMapPC K v).1 ^ (1 - p) *
          Real.exp (-pseudoRadialFun K v.1 ^ 2 / 2) *
          (pseudoRadialFun K v.1 ^ Module.finrank ℝ E /
            absPseudoSupportFun K (radialGaussMapPC K v).1)
        = (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            (absPseudoSupportFun K (radialGaussMapPC K v).1 ^ (1 - p) /
              absPseudoSupportFun K (radialGaussMapPC K v).1) *
            pseudoRadialFun K v.1 ^ Module.finrank ℝ E *
            Real.exp (-pseudoRadialFun K v.1 ^ 2 / 2) := by ring
      _ = _ := by rw [hrpow]
  change (dens (pseudoRadialMap K v) *
        (η ∩ omegaDualCone C).indicator 1 (sphericalImageMap K (pseudoRadialMap K v))) *
      ENNReal.ofReal (pseudoRadialFun K v.1 ^ Module.finrank ℝ E /
        absPseudoSupportFun K (radialGaussMapPC K v).1) =
    lpOmegaWeight K p v * (η ∩ omegaDualCone C).indicator 1 (radialGaussMapPC K v)
  rw [hs_eq, mul_right_comm, hrhs_dens]

private lemma lpGaussianSurfaceAreaMeasure_eq_map_lpOmegaWeight [Nontrivial E]
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) (p : ℝ) :
    lpGaussianSurfaceAreaMeasure C p K =
      (Measure.map (radialGaussMapPC K)
        (((volume : Measure E).toSphere.restrict (omegaCone C)).withDensity
          (lpOmegaWeight K p))).restrict (omegaDualCone C) :=
  lpGaussianSurfaceAreaMeasure_eq_map_omegaCone hK p

/-- **`ENNReal` `lintegral` transformation formula for `lpGaussianSurfaceAreaMeasure`**. -/
theorem lintegral_lpGaussianSurfaceAreaMeasure [Nontrivial E] {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) (p : ℝ) {f : Metric.sphere (0 : E) 1 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u in omegaDualCone C, f u ∂lpGaussianSurfaceAreaMeasure C p K =
      ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
        ∫⁻ v in omegaCone C,
          (omegaDualCone C).indicator f (radialGaussMapPC K v) *
            ENNReal.ofReal
              (absPseudoSupportFun K (radialGaussMapPC K v).1 ^ (-p) *
                pseudoRadialFun K v.1 ^ Module.finrank ℝ E *
                Real.exp (-pseudoRadialFun K v.1 ^ 2 / 2))
          ∂(volume : Measure E).toSphere := by
  have hc_nonneg : 0 ≤ (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by positivity
  have hr := aemeasurable_radialGaussMapPC_withDensity hK p
  rw [lpGaussianSurfaceAreaMeasure_eq_map_lpOmegaWeight hK p,
    Measure.restrict_restrict (isOpen_omegaDualCone C).measurableSet, Set.inter_self,
    ← lintegral_indicator (isOpen_omegaDualCone C).measurableSet,
    lintegral_map' (hf.indicator (isOpen_omegaDualCone C).measurableSet).aemeasurable hr,
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ (aemeasurable_lpOmegaWeight hK p)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun (isOpen_omegaCone C).measurableSet fun v _ ↦ ?_
  change lpOmegaWeight K p v * (omegaDualCone C).indicator f (radialGaussMapPC K v) = _
  dsimp [lpOmegaWeight, lpOmegaDensity]
  rw [show (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        absPseudoSupportFun K (radialGaussMapPC K v).1 ^ (-p) *
        pseudoRadialFun K v.1 ^ Module.finrank ℝ E *
        Real.exp (-pseudoRadialFun K v.1 ^ 2 / 2) =
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        (absPseudoSupportFun K (radialGaussMapPC K v).1 ^ (-p) *
          pseudoRadialFun K v.1 ^ Module.finrank ℝ E *
          Real.exp (-pseudoRadialFun K v.1 ^ 2 / 2)) by ring,
    ENNReal.ofReal_mul hc_nonneg, mul_assoc,
    mul_comm _ ((omegaDualCone C).indicator f (radialGaussMapPC K v))]

/-- **Borel evaluation of `lpGaussianSurfaceAreaMeasure`**. -/
theorem lpGaussianSurfaceAreaMeasure_apply [Nontrivial E] {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) (p : ℝ) {η : Set (Metric.sphere (0 : E) 1)}
    (hη : MeasurableSet η) :
    lpGaussianSurfaceAreaMeasure C p K η =
      ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
        ∫⁻ v in {v ∈ omegaCone C | radialGaussMapPC K v ∈ η ∩ omegaDualCone C},
          ENNReal.ofReal
            (absPseudoSupportFun K (radialGaussMapPC K v).1 ^ (-p) *
              pseudoRadialFun K v.1 ^ Module.finrank ℝ E *
              Real.exp (-pseudoRadialFun K v.1 ^ 2 / 2))
          ∂(volume : Measure E).toSphere := by
  have hT := hη.inter (isOpen_omegaDualCone C).measurableSet
  have huniv : lpGaussianSurfaceAreaMeasure C p K η =
      ∫⁻ u in omegaDualCone C, η.indicator 1 u ∂lpGaussianSurfaceAreaMeasure C p K := by
    rw [lintegral_indicator_one hη, lpGaussianSurfaceAreaMeasure_def,
      Measure.restrict_restrict (isOpen_omegaDualCone C).measurableSet, Set.inter_self]
  rw [huniv, lintegral_lpGaussianSurfaceAreaMeasure hK p (measurable_one.indicator hη)]
  congr 1
  let g : Metric.sphere (0 : E) 1 → ℝ≥0∞ := fun v ↦ ENNReal.ofReal
    (absPseudoSupportFun K (radialGaussMapPC K v).1 ^ (-p) *
      pseudoRadialFun K v.1 ^ Module.finrank ℝ E *
      Real.exp (-pseudoRadialFun K v.1 ^ 2 / 2))
  have hind : ∫⁻ v in omegaCone C,
      (omegaDualCone C).indicator (η.indicator 1) (radialGaussMapPC K v) * g v
      ∂(volume : Measure E).toSphere =
      ∫⁻ v, (omegaCone C ∩ radialGaussMapPC K ⁻¹' (η ∩ omegaDualCone C)).indicator g v
      ∂(volume : Measure E).toSphere := by
    rw [← lintegral_indicator (isOpen_omegaCone C).measurableSet]
    refine lintegral_congr fun v ↦ ?_
    by_cases hv_om : v ∈ omegaCone C
    · rw [Set.indicator_of_mem hv_om]
      by_cases hv : radialGaussMapPC K v ∈ η ∩ omegaDualCone C
      · rw [Set.indicator_of_mem (show v ∈ omegaCone C ∩ radialGaussMapPC K ⁻¹'
            (η ∩ omegaDualCone C) from ⟨hv_om, hv⟩),
          Set.indicator_of_mem hv.2, Set.indicator_of_mem hv.1, Pi.one_apply, one_mul]
      · rw [Set.indicator_of_notMem (show v ∉ omegaCone C ∩ radialGaussMapPC K ⁻¹'
            (η ∩ omegaDualCone C) from fun h ↦ hv h.2)]
        by_cases h1 : radialGaussMapPC K v ∈ omegaDualCone C
        · rw [Set.indicator_of_mem h1,
            Set.indicator_of_notMem (fun h2 ↦ hv ⟨h2, h1⟩), zero_mul]
        · rw [Set.indicator_of_notMem h1, zero_mul]
    · rw [Set.indicator_of_notMem hv_om,
        Set.indicator_of_notMem (show v ∉ omegaCone C ∩ radialGaussMapPC K ⁻¹'
          (η ∩ omegaDualCone C) from fun h ↦ hv_om h.1)]
  have hset_eq : (omegaCone C ∩ radialGaussMapPC K ⁻¹' (η ∩ omegaDualCone C)) =
      {v ∈ omegaCone C | radialGaussMapPC K v ∈ η ∩ omegaDualCone C} := rfl
  rw [hind, hset_eq, lintegral_indicator₀ (nullMeasurableSet_omegaCone_inter_radialGaussMapPC hK hT)
    g]

/-- **Borel evaluation of `lpGaussianSurfaceAreaMeasure` on subsets of `omegaDualCone C`**. -/
theorem lpGaussianSurfaceAreaMeasure_apply_of_subset [Nontrivial E] {C : ProperCone ℝ E}
    {K : Set E} (hK : IsCPseudoCone C K) (p : ℝ) {η : Set (Metric.sphere (0 : E) 1)}
    (hη : MeasurableSet η) (hη_sub : η ⊆ omegaDualCone C) :
    lpGaussianSurfaceAreaMeasure C p K η =
      ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
        ∫⁻ v in {v ∈ omegaCone C | radialGaussMapPC K v ∈ η},
          ENNReal.ofReal
            (absPseudoSupportFun K (radialGaussMapPC K v).1 ^ (-p) *
              pseudoRadialFun K v.1 ^ Module.finrank ℝ E *
              Real.exp (-pseudoRadialFun K v.1 ^ 2 / 2))
          ∂(volume : Measure E).toSphere := by
  rw [lpGaussianSurfaceAreaMeasure_apply hK p hη, Set.inter_eq_left.mpr hη_sub]

/-- **Integrability equivalence for `lpGaussianSurfaceAreaMeasure`**. -/
theorem integrable_lpGaussianSurfaceAreaMeasure_iff [Nontrivial E] {C : ProperCone ℝ E}
    {K : Set E} (hK : IsCPseudoCone C K) (p : ℝ) {f : Metric.sphere (0 : E) 1 → ℝ}
    (hf : AEStronglyMeasurable f (lpGaussianSurfaceAreaMeasure C p K)) :
    Integrable f (lpGaussianSurfaceAreaMeasure C p K) ↔
      IntegrableOn
        (fun v : Metric.sphere (0 : E) 1 ↦
          (omegaDualCone C).indicator f (radialGaussMapPC K v) *
            ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
              absPseudoSupportFun K (radialGaussMapPC K v).1 ^ (-p) *
              pseudoRadialFun K v.1 ^ Module.finrank ℝ E *
              Real.exp (-pseudoRadialFun K v.1 ^ 2 / 2)))
        (omegaCone C) (volume : Measure E).toSphere := by
  have hfa := aesm_indicator_lp p hf (lpGaussianSurfaceAreaMeasure_eq_map_lpOmegaWeight hK p)
  have hr := aemeasurable_radialGaussMapPC_withDensity hK p
  rw [lpGaussianSurfaceAreaMeasure_eq_map_lpOmegaWeight hK p]
  change IntegrableOn f (omegaDualCone C) _ ↔ _
  rw [← integrable_indicator_iff (isOpen_omegaDualCone C).measurableSet,
    integrable_map_measure hfa hr,
    integrable_withDensity_iff_integrable_smul₀' (aemeasurable_lpOmegaWeight hK p)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr ((ae_restrict_iff' (isOpen_omegaCone C).measurableSet).mpr
    (Eventually.of_forall fun v hv_om ↦ ?_))
  change (lpOmegaWeight K p v).toReal * (omegaDualCone C).indicator f (radialGaussMapPC K v) = _
  rw [lpOmegaWeight, ENNReal.toReal_ofReal (lpOmegaDensity_nonneg hK hv_om p), lpOmegaDensity,
    mul_comm]

/-- **Bochner integral transformation formula for `lpGaussianSurfaceAreaMeasure`**. -/
theorem integral_lpGaussianSurfaceAreaMeasure [Nontrivial E] {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) (p : ℝ) {f : Metric.sphere (0 : E) 1 → ℝ}
    (hf : AEStronglyMeasurable f (lpGaussianSurfaceAreaMeasure C p K)) :
    ∫ u in omegaDualCone C, f u ∂lpGaussianSurfaceAreaMeasure C p K =
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ∫ v in omegaCone C,
          (omegaDualCone C).indicator f (radialGaussMapPC K v) *
            (absPseudoSupportFun K (radialGaussMapPC K v).1 ^ (-p) *
              pseudoRadialFun K v.1 ^ Module.finrank ℝ E *
              Real.exp (-pseudoRadialFun K v.1 ^ 2 / 2))
          ∂(volume : Measure E).toSphere := by
  have hfa := aesm_indicator_lp p hf (lpGaussianSurfaceAreaMeasure_eq_map_lpOmegaWeight hK p)
  have hr := aemeasurable_radialGaussMapPC_withDensity hK p
  rw [lpGaussianSurfaceAreaMeasure_eq_map_lpOmegaWeight hK p,
    Measure.restrict_restrict (isOpen_omegaDualCone C).measurableSet, Set.inter_self,
    ← integral_indicator (isOpen_omegaDualCone C).measurableSet, integral_map hr hfa,
    integral_withDensity_eq_integral_toReal_smul₀ (aemeasurable_lpOmegaWeight hK p)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _, ← integral_const_mul]
  refine setIntegral_congr_fun (isOpen_omegaCone C).measurableSet fun v hv_om ↦ ?_
  change (lpOmegaWeight K p v).toReal * (omegaDualCone C).indicator f (radialGaussMapPC K v) = _
  rw [lpOmegaWeight, ENNReal.toReal_ofReal (lpOmegaDensity_nonneg hK hv_om p), lpOmegaDensity]
  ring

/-- **Borel evaluation of `gaussianSurfaceAreaMeasure`**. -/
theorem gaussianSurfaceAreaMeasure_apply [Nontrivial E] {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {η : Set (Metric.sphere (0 : E) 1)} (hη : MeasurableSet η) :
    gaussianSurfaceAreaMeasure C K η =
      ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
        ∫⁻ v in {v ∈ omegaCone C | radialGaussMapPC K v ∈ η ∩ omegaDualCone C},
          ENNReal.ofReal
            (pseudoRadialFun K v.1 ^ (Module.finrank ℝ E - 1) /
              |⟪v.1, (radialGaussMapPC K v).1⟫| * Real.exp (-pseudoRadialFun K v.1 ^ 2 / 2))
          ∂(volume : Measure E).toSphere := by
  rw [gaussianSurfaceAreaMeasure_def, lpGaussianSurfaceAreaMeasure_apply hK 1 hη]
  congr 1
  refine setLIntegral_congr_fun₀ (nullMeasurableSet_omegaCone_inter_radialGaussMapPC hK
    (hη.inter (isOpen_omegaDualCone C).measurableSet)) fun v hv ↦ ?_
  have hρ_pos :=
    (exists_smul_eq_pseudoRadialFun hK.isPseudoCone (omegaCone_subset_omegaConeSet hK hv.1)).1
  have habs_pos := abs_inner_radialGaussMapPC_pos hK hv.1
  have hpow : pseudoRadialFun K v.1 ^ Module.finrank ℝ E =
      pseudoRadialFun K v.1 ^ (Module.finrank ℝ E - 1) * pseudoRadialFun K v.1 := by
    conv_lhs => rw [← Nat.sub_add_cancel (Module.finrank_pos (R := ℝ) (M := E)), pow_succ]
  congr 1
  rw [absPseudoSupportFun_radialGaussMapPC_eq hK hv.1, Real.rpow_neg_one, hpow]
  field_simp [hρ_pos.ne', habs_pos.ne']

/-- **Bochner integral transformation formula for `gaussianSurfaceAreaMeasure`**. -/
theorem integral_gaussianSurfaceAreaMeasure [Nontrivial E] {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {f : Metric.sphere (0 : E) 1 → ℝ}
    (hf : AEStronglyMeasurable f (gaussianSurfaceAreaMeasure C K)) :
    ∫ u in omegaDualCone C, f u ∂gaussianSurfaceAreaMeasure C K =
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ∫ v in omegaCone C,
          (omegaDualCone C).indicator f (radialGaussMapPC K v) *
            (absPseudoSupportFun K (radialGaussMapPC K v).1 ^ (-1 : ℝ) *
              pseudoRadialFun K v.1 ^ Module.finrank ℝ E *
              Real.exp (-pseudoRadialFun K v.1 ^ 2 / 2))
          ∂(volume : Measure E).toSphere :=
  integral_lpGaussianSurfaceAreaMeasure hK 1 hf

private lemma ae_radialGaussMapPC_smul [Nontrivial E] {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {c : ℝ} (hc : 0 < c) :
    ∀ᵐ v ∂((volume : Measure E).toSphere.restrict (omegaCone C)),
      radialGaussMapPC (c • K) v = radialGaussMapPC K v := by
  rw [ae_restrict_iff' (isOpen_omegaCone C).measurableSet]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (toSphere_singularRadialDirs_eq_zero hK)] with v hv_ns hv_om
  have hK_smul := hK.smul_pos hc
  have hr_smul : pseudoRadialMap (c • K) v = c • pseudoRadialMap K v := by
    rw [pseudoRadialMap_def, pseudoRadialMap_def, pseudoRadialFun_set_smul hc, mul_smul]
  have hfr_eq : c • frontier K = frontier (c • K) := by
    simpa [Set.image_smul] using (Homeomorph.smulOfNeZero c hc.ne').image_frontier (s := K)
  have hnor_smul : IsPseudoOuterNormal (c • K) (c • pseudoRadialMap K v)
      (radialGaussMapPC K v).1 := by
    have hnor := isPseudoOuterNormal_radialGaussMapPC hK hv_om
    rw [isPseudoOuterNormal_iff] at hnor ⊢
    refine ⟨hfr_eq ▸ Set.smul_mem_smul_set hnor.1, hnor.2.1, ?_⟩
    rintro _ ⟨z, hz, hzeq⟩; rw [← hzeq]
    change ⟪c • z - c • pseudoRadialMap K v, (radialGaussMapPC K v).1⟫ ≤ 0
    rw [← smul_sub, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hc.le (hnor.2.2 z hz)
  have hy_ns : c • pseudoRadialMap K v ∈ frontier (c • K) \ singularBoundary (c • K) := by
    refine ⟨hr_smul ▸ pseudoRadialMap_mem_frontier hK_smul.isPseudoCone
      (omegaCone_subset_omegaConeSet hK_smul hv_om), fun hsing ↦ hv_ns ?_⟩
    refine ⟨pseudoRadialMap_mem_frontier hK.isPseudoCone (omegaCone_subset_omegaConeSet hK hv_om),
      fun ⟨u₀, hu₀, hu₀_uniq⟩ ↦ hsing.2 ⟨u₀, ?_, fun u hu ↦ hu₀_uniq u ?_⟩⟩
    · dsimp only at hu₀ ⊢; rw [isPseudoOuterNormal_iff] at hu₀ ⊢
      refine ⟨hfr_eq ▸ Set.smul_mem_smul_set hu₀.1, hu₀.2.1, fun _ ⟨z, hz, hzeq⟩ ↦ ?_⟩
      rw [← hzeq]
      change ⟪c • z - c • pseudoRadialMap K v, u₀.1⟫ ≤ 0
      rw [← smul_sub, real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos hc.le (hu₀.2.2 z hz)
    · dsimp only at hu ⊢; rw [isPseudoOuterNormal_iff] at hu ⊢
      have hu1 : pseudoRadialMap K v ∈ frontier K := by
        obtain ⟨y, hy, hy_eq⟩ := hfr_eq.symm ▸ hu.1
        change c • y = c • pseudoRadialMap K v at hy_eq
        exact ((smul_right_injective E hc.ne') hy_eq) ▸ hy
      refine ⟨hu1, hu.2.1, fun z hz ↦ ?_⟩
      have hle := hu.2.2 (c • z) (Set.smul_mem_smul_set hz)
      change ⟪c • z - c • pseudoRadialMap K v, u.1⟫ ≤ 0 at hle
      rw [← smul_sub, real_inner_smul_left] at hle
      exact nonpos_of_mul_nonpos_right hle hc
  change sphericalImageMap (c • K) (pseudoRadialMap (c • K) v) = radialGaussMapPC K v
  rw [hr_smul]; exact (eq_sphericalImageMap_of_isPseudoOuterNormal hy_ns hnor_smul).symm

/-- **Positive scaling formula for `lpGaussianSurfaceAreaMeasure`**. -/
theorem lpGaussianSurfaceAreaMeasure_smul [Nontrivial E] {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) (p : ℝ) {c : ℝ} (hc : 0 < c) :
    lpGaussianSurfaceAreaMeasure C p (c • K) =
      (Measure.map (radialGaussMapPC K)
        (((volume : Measure E).toSphere.restrict (omegaCone C)).withDensity
          fun v ↦ ENNReal.ofReal
            ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
              c ^ ((Module.finrank ℝ E : ℝ) - p) *
              absPseudoSupportFun K (radialGaussMapPC K v).1 ^ (-p) *
              pseudoRadialFun K v.1 ^ Module.finrank ℝ E *
              Real.exp (-(c * pseudoRadialFun K v.1) ^ 2 / 2)))).restrict (omegaDualCone C) := by
  rw [lpGaussianSurfaceAreaMeasure_eq_map_omegaCone (hK.smul_pos hc) p]
  congr 1
  change Measure.map (radialGaussMapPC (c • K))
      (((volume : Measure E).toSphere.restrict (omegaCone C)).withDensity
        (lpOmegaWeight (c • K) p)) = _
  rw [Measure.map_congr ((ae_radialGaussMapPC_smul hK hc).filter_mono
    (Measure.ae_le_iff_absolutelyContinuous.mpr (withDensity_absolutelyContinuous _ _)))]
  congr 1; refine withDensity_congr_ae ?_
  filter_upwards [ae_radialGaussMapPC_smul hK hc,
    ae_restrict_mem (isOpen_omegaCone C).measurableSet] with v hv_eq hv_om
  dsimp [lpOmegaWeight, lpOmegaDensity]; rw [hv_eq]
  have hsup : absPseudoSupportFun (c • K) (radialGaussMapPC K v).1 =
      c * absPseudoSupportFun K (radialGaussMapPC K v).1 :=
    absPseudoSupportFun_set_smul K hc _
  have hcpow : c ^ (-p) * c ^ Module.finrank ℝ E = c ^ ((Module.finrank ℝ E : ℝ) - p) := by
    rw [← Real.rpow_natCast c (Module.finrank ℝ E), ← Real.rpow_add hc, neg_add_eq_sub]
  rw [hsup, pseudoRadialFun_set_smul hc,
    Real.mul_rpow hc.le (absPseudoSupportFun_radialGaussMapPC_pos hK hv_om).le, mul_pow]
  congr 1
  calc _ = (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          (c ^ (-p) * c ^ Module.finrank ℝ E) *
          absPseudoSupportFun K (radialGaussMapPC K v).1 ^ (-p) *
          pseudoRadialFun K v.1 ^ Module.finrank ℝ E *
          Real.exp (-(c * pseudoRadialFun K v.1) ^ 2 / 2) := by ring
    _ = _ := by rw [hcpow]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma isPseudoOuterNormal_image_linearIsometryEquiv (g : E ≃ₗᵢ[ℝ] E) (K : Set E)
    (y u : E) :
    IsPseudoOuterNormal (g '' K) (g y) (g u) ↔ IsPseudoOuterNormal K y u := by
  have hfr : g '' frontier K = frontier (g '' K) := Homeomorph.image_frontier g.toHomeomorph K
  simp only [isPseudoOuterNormal_iff, g.norm_map, ← hfr, g.injective.mem_set_image]
  refine ⟨fun ⟨hy, hu, h⟩ ↦ ⟨hy, hu, fun z hz ↦ ?_⟩,
      fun ⟨hy, hu, h⟩ ↦ ⟨hy, hu, fun _ ⟨z, hz, hzeq⟩ ↦ ?_⟩⟩
  · have h1 := h (g z) ⟨z, hz, rfl⟩; rwa [← map_sub g, g.inner_map_map] at h1
  · rw [← hzeq, ← map_sub g, g.inner_map_map]; exact h z hz

/-- **Orthogonal equivariance of `lpGaussianSurfaceAreaMeasure`**. -/
theorem lpGaussianSurfaceAreaMeasure_map_linearIsometryEquiv [Nontrivial E]
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) (p : ℝ) (g : E ≃ₗᵢ[ℝ] E) :
    lpGaussianSurfaceAreaMeasure (C.map g.toContinuousLinearEquiv.toContinuousLinearMap) p
        (g '' K) =
      (lpGaussianSurfaceAreaMeasure C p K).map
        (Subtype.map g fun x hx ↦ mem_sphere_zero_iff_norm.mpr
          (by rw [g.norm_map]; exact mem_sphere_zero_iff_norm.mp hx)) := by
  let gS : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
    Subtype.map g fun x hx ↦ mem_sphere_zero_iff_norm.mpr
      (by rw [g.norm_map]; exact mem_sphere_zero_iff_norm.mp hx)
  let gS_m : Metric.sphere (0 : E) 1 ≃ᵐ Metric.sphere (0 : E) 1 :=
    Homeomorph.toMeasurableEquiv
      { toFun := gS
        invFun := Subtype.map g.symm fun x hx ↦ mem_sphere_zero_iff_norm.mpr
          (by rw [g.symm.norm_map]; exact mem_sphere_zero_iff_norm.mp hx)
        left_inv := fun u ↦ Subtype.ext (g.symm_apply_apply u.1)
        right_inv := fun u ↦ Subtype.ext (g.apply_symm_apply u.1)
        continuous_toFun := g.continuous.subtype_map _
        continuous_invFun := g.symm.continuous.subtype_map _ }
  let C' := C.map g.toContinuousLinearEquiv.toContinuousLinearMap
  have hC'_coe : (C' : Set E) = g '' (C : Set E) := coe_properCone_map_linearIsometryEquiv C g
  have hK' : IsCPseudoCone C' (g '' K) := by
    refine ⟨⟨hK.nonempty.image g, g.toHomeomorph.isClosed_image.mpr hK.isClosed,
      hK.convex.linear_image g.toLinearMap,
      fun ⟨y, hyK, hy0⟩ ↦ hK.zero_notMem ((g.injective (hy0.trans (map_zero g).symm)) ▸ hyK),
      by rintro _ ⟨y, hy, rfl⟩ r hr
         exact ⟨r • y, hK.isPseudoCone.smul_mem_of_one_le hy hr, map_smul g r y⟩⟩, ?_⟩
    ext w
    change w ∈ Set.recessionCone ℝ (g '' K) ↔ w ∈ (C' : Set E)
    rw [hC'_coe]
    simp only [Set.mem_recessionCone, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    refine ⟨fun hw ↦ ⟨g.symm w, ?_, g.apply_symm_apply w⟩, fun ⟨w₀, hw₀, hweq⟩ x hx t ht ↦
      ⟨x + t • w₀, Set.mem_recessionCone.mp (hK.2.symm ▸ hw₀) x hx t ht, by
        rw [map_add, map_smul, hweq]⟩⟩
    change g.symm w ∈ (C : PointedCone ℝ E)
    rw [← hK.2, Set.mem_recessionCone]; intro x hx t ht
    obtain ⟨z, hzK, hzeq⟩ := hw x hx t ht
    have hgz : g (x + t • g.symm w) = g z := by
      rw [map_add, map_smul, g.apply_symm_apply, hzeq]
    exact (g.injective hgz).symm ▸ hzK
  have htoSphere : (volume : Measure E).toSphere.map gS_m = (volume : Measure E).toSphere := by
    simpa [gS_m, gS] using
      (g.map_toSphere volume).trans (congrArg Measure.toSphere g.measurePreserving.map_eq)
  have hΩ_img : omegaCone C' = gS_m '' omegaCone C := by
    have himg : g '' interior (C : Set E) = interior (g '' (C : Set E)) :=
      Homeomorph.image_interior g.toHomeomorph (C : Set E)
    ext u; simp only [mem_omegaCone, Set.mem_image, hC'_coe, ← himg]
    exact ⟨fun ⟨x, hx, hxu⟩ ↦ ⟨⟨x, mem_sphere_zero_iff_norm.mpr (by
        have h1 := norm_eq_of_mem_sphere u; rwa [← hxu, g.norm_map] at h1)⟩,
        hx, Subtype.ext hxu⟩, fun ⟨v, hv, hvu⟩ ↦ ⟨v.1, hv, congrArg Subtype.val hvu⟩⟩
  have hΩd_img : omegaDualCone C' = gS_m '' omegaDualCone C := by
    have hpol : (polarCone C' : Set E) = g '' (polarCone C : Set E) := by
      ext x; simp only [SetLike.mem_coe, mem_polarCone, Set.mem_image]
      refine ⟨fun hx ↦ ⟨g.symm x, fun y hy ↦ ?_, g.apply_symm_apply x⟩,
          fun ⟨x₀, hx₀, hx⟩ y hy ↦ ?_⟩
      · rw [← g.inner_map_map, g.apply_symm_apply]
        exact hx (g y) (SetLike.mem_coe.mp (hC'_coe ▸ (⟨y, hy, rfl⟩ : g y ∈ g '' (C : Set E))))
      · rw [← hx]
        obtain ⟨y₀, hy₀, hyeq⟩ := hC'_coe ▸ (SetLike.mem_coe.mpr hy : y ∈ (C' : Set E))
        rw [← hyeq, g.inner_map_map]; exact hx₀ y₀ hy₀
    have himg : g '' interior (polarCone C : Set E) = interior (g '' (polarCone C : Set E)) :=
      Homeomorph.image_interior g.toHomeomorph (polarCone C : Set E)
    ext u; simp only [mem_omegaDualCone, Set.mem_image, hpol, ← himg]
    exact ⟨fun ⟨x, hx, hxu⟩ ↦ ⟨⟨x, mem_sphere_zero_iff_norm.mpr (by
        have h1 := norm_eq_of_mem_sphere u; rwa [← hxu, g.norm_map] at h1)⟩,
        hx, Subtype.ext hxu⟩, fun ⟨v, hv, hvu⟩ ↦ ⟨v.1, hv, congrArg Subtype.val hvu⟩⟩
  have hrad_g : ∀ v : Metric.sphere (0 : E) 1,
      pseudoRadialFun (g '' K) (gS_m v).1 = pseudoRadialFun K v.1 := fun v ↦ by
    simp only [pseudoRadialFun_def, gS_m, gS]; congr 1; ext r
    exact and_congr_right fun _ ↦ ⟨fun ⟨y, hy, hyeq⟩ ↦ (g.injective (by
        have h1 : g y = g (r • v.1) := by simpa [map_smul] using hyeq
        exact h1)) ▸ hy,
      fun hr ↦ ⟨r • v.1, hr, by change g (r • v.1) = r • g v.1; exact map_smul g r v.1⟩⟩
  have hsup_g : ∀ u : Metric.sphere (0 : E) 1,
      absPseudoSupportFun (g '' K) (gS_m u).1 = absPseudoSupportFun K u.1 := fun u ↦ by
    simp only [absPseudoSupportFun_def, pseudoSupportFun_def]; congr 1; congr 1; ext r
    simp only [Set.mem_image]
    exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨y, hy, by
        have h1 : ⟪g u.1, g y⟫ = r := h
        rwa [g.inner_map_map] at h1⟩,
      fun ⟨y, hy, h⟩ ↦ ⟨g y, ⟨y, hy, rfl⟩, by
        change ⟪g u.1, g y⟫ = r; rwa [g.inner_map_map]⟩⟩
  have hae_gauss : ∀ᵐ v ∂((volume : Measure E).toSphere.restrict (omegaCone C)),
      radialGaussMapPC (g '' K) (gS_m v) = gS_m (radialGaussMapPC K v) := by
    rw [ae_restrict_iff' (isOpen_omegaCone C).measurableSet]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      (toSphere_singularRadialDirs_eq_zero hK)] with v hv_ns hv_om
    have hrmap : pseudoRadialMap (g '' K) (gS_m v) = g (pseudoRadialMap K v) := by
      rw [pseudoRadialMap_def, pseudoRadialMap_def, hrad_g v]
      change (pseudoRadialFun K v.1) • (g v.1) = g (pseudoRadialFun K v.1 • v.1)
      exact (map_smul g _ _).symm
    have hgv_ns : g (pseudoRadialMap K v) ∈ frontier (g '' K) \ singularBoundary (g '' K) := by
      refine ⟨hrmap ▸ pseudoRadialMap_mem_frontier hK'.isPseudoCone
        (omegaCone_subset_omegaConeSet hK' (hΩ_img ▸ ⟨v, hv_om, rfl⟩)), fun hsing ↦ hv_ns ?_⟩
      refine ⟨pseudoRadialMap_mem_frontier hK.isPseudoCone (omegaCone_subset_omegaConeSet hK hv_om),
        fun ⟨u₀, hu₀, hu₀_uniq⟩ ↦ hsing.2 ⟨gS_m u₀,
          (isPseudoOuterNormal_image_linearIsometryEquiv g K _ _).mpr hu₀, fun u hu ↦ ?_⟩⟩
      have hu_pre : IsPseudoOuterNormal K (pseudoRadialMap K v) (gS_m.symm u).1 := by
        have h1 : g (gS_m.symm u).1 = u.1 := g.apply_symm_apply u.1
        rw [← isPseudoOuterNormal_image_linearIsometryEquiv g K _ _, h1]; exact hu
      exact (gS_m.apply_symm_apply u).symm.trans (congrArg gS_m (hu₀_uniq (gS_m.symm u) hu_pre))
    change sphericalImageMap (g '' K) (pseudoRadialMap (g '' K) (gS_m v)) =
      gS_m (radialGaussMapPC K v)
    rw [hrmap]; exact (eq_sphericalImageMap_of_isPseudoOuterNormal hgv_ns
      ((isPseudoOuterNormal_image_linearIsometryEquiv g K _ _).mpr
        (isPseudoOuterNormal_radialGaussMapPC hK hv_om))).symm
  rw [lpGaussianSurfaceAreaMeasure_eq_map_omegaCone hK' p,
    lpGaussianSurfaceAreaMeasure_eq_map_omegaCone hK p]
  change (Measure.map (radialGaussMapPC (g '' K))
      (((volume : Measure E).toSphere.restrict (omegaCone C')).withDensity
        (lpOmegaWeight (g '' K) p))).restrict (omegaDualCone C') =
    ((Measure.map (radialGaussMapPC K)
      (((volume : Measure E).toSphere.restrict (omegaCone C)).withDensity
        (lpOmegaWeight K p))).restrict (omegaDualCone C)).map gS_m
  have hr := aemeasurable_radialGaussMapPC_withDensity hK p
  have hr' := aemeasurable_radialGaussMapPC_withDensity hK' p
  ext η hη
  have hT' := hη.inter (isOpen_omegaDualCone C').measurableSet
  have hpre_img : gS_m ⁻¹' η ∩ omegaDualCone C = gS_m ⁻¹' (η ∩ omegaDualCone C') := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, hΩd_img, gS_m.injective.mem_set_image]
  have hT := (gS_m.measurable hη).inter (isOpen_omegaDualCone C).measurableSet
  rw [Measure.restrict_apply hη, gS_m.map_apply, Measure.restrict_apply (gS_m.measurable hη),
    ← lintegral_indicator_one hT', ← lintegral_indicator_one hT,
    lintegral_map' (measurable_one.indicator hT').aemeasurable hr',
    lintegral_map' (measurable_one.indicator hT).aemeasurable hr,
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ (aemeasurable_lpOmegaWeight hK' p)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ (aemeasurable_lpOmegaWeight hK p)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hR_eq : ∫⁻ v in omegaCone C,
      (lpOmegaWeight K p v *
        (gS_m ⁻¹' η ∩ omegaDualCone C).indicator (1 : Metric.sphere (0 : E) 1 → ℝ≥0∞)
          (radialGaussMapPC K v)) ∂(volume : Measure E).toSphere =
      ∫⁻ v in omegaCone C,
        (lpOmegaWeight (g '' K) p (gS_m v) *
          (η ∩ omegaDualCone C').indicator (1 : Metric.sphere (0 : E) 1 → ℝ≥0∞)
            (radialGaussMapPC (g '' K) (gS_m v))) ∂(volume : Measure E).toSphere := by
    refine setLIntegral_congr_fun_ae (isOpen_omegaCone C).measurableSet ?_
    filter_upwards [(ae_restrict_iff' (isOpen_omegaCone C).measurableSet).mp hae_gauss]
      with v hv hv_om
    have hv_eq := hv hv_om
    dsimp [lpOmegaWeight, lpOmegaDensity]; rw [hv_eq, hsup_g, hrad_g, hpre_img]
    by_cases hmem : gS_m (radialGaussMapPC K v) ∈ η ∩ omegaDualCone C'
    · rw [Set.indicator_of_mem
          (show radialGaussMapPC K v ∈ gS_m ⁻¹' (η ∩ omegaDualCone C') from hmem),
        Set.indicator_of_mem hmem, Pi.one_apply, Pi.one_apply]
    · rw [Set.indicator_of_notMem
          (show radialGaussMapPC K v ∉ gS_m ⁻¹' (η ∩ omegaDualCone C') from hmem),
        Set.indicator_of_notMem hmem]
  change ∫⁻ a in omegaCone C',
      (lpOmegaWeight (g '' K) p a *
        (η ∩ omegaDualCone C').indicator (1 : Metric.sphere (0 : E) 1 → ℝ≥0∞)
          (radialGaussMapPC (g '' K) a)) ∂(volume : Measure E).toSphere =
    ∫⁻ v in omegaCone C,
      (lpOmegaWeight K p v *
        (gS_m ⁻¹' η ∩ omegaDualCone C).indicator (1 : Metric.sphere (0 : E) 1 → ℝ≥0∞)
          (radialGaussMapPC K v)) ∂(volume : Measure E).toSphere
  rw [hR_eq, ← lintegral_indicator (isOpen_omegaCone C).measurableSet]
  have h_ind_eq : (omegaCone C).indicator
      (fun a ↦ lpOmegaWeight (g '' K) p (gS_m a) *
        (η ∩ omegaDualCone C').indicator (1 : Metric.sphere (0 : E) 1 → ℝ≥0∞)
          (radialGaussMapPC (g '' K) (gS_m a))) =
      fun x ↦ ((omegaCone C').indicator (fun a ↦ lpOmegaWeight (g '' K) p a *
        (η ∩ omegaDualCone C').indicator (1 : Metric.sphere (0 : E) 1 → ℝ≥0∞)
          (radialGaussMapPC (g '' K) a))) (gS_m x) := by
    ext v; by_cases hv : v ∈ omegaCone C
    · have hv' : gS_m v ∈ omegaCone C' := hΩ_img ▸ ⟨v, hv, rfl⟩
      simp only [Set.indicator_of_mem hv, Set.indicator_of_mem hv']
    · have hv' : gS_m v ∉ omegaCone C' := by
        rw [hΩ_img]; rintro ⟨u, hu, heq⟩; exact hv ((gS_m.injective heq) ▸ hu)
      simp only [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv']
  rw [h_ind_eq, ← lintegral_map' _ gS_m.measurable.aemeasurable, htoSphere,
    lintegral_indicator (isOpen_omegaCone C').measurableSet]
  rw [htoSphere, aemeasurable_indicator_iff (isOpen_omegaCone C').measurableSet]
  exact (aemeasurable_lpOmegaWeight hK' p).mul
    ((measurable_one.indicator hT').comp_aemeasurable (aemeasurable_radialGaussMapPC hK'))

/-- **Reflection equivariance of `lpGaussianSurfaceAreaMeasure`** under `-K` in `-C`. -/
theorem lpGaussianSurfaceAreaMeasure_neg [Nontrivial E] {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) (p : ℝ) :
    lpGaussianSurfaceAreaMeasure (C.map (-ContinuousLinearMap.id ℝ E)) p (-K) =
      (lpGaussianSurfaceAreaMeasure C p K).map
        (Subtype.map (-ContinuousLinearMap.id ℝ E) fun x hx ↦ mem_sphere_zero_iff_norm.mpr
          (by simpa using mem_sphere_zero_iff_norm.mp hx)) := by
  let g := negLinearIsometryEquiv E
  have hg_clm : g.toContinuousLinearEquiv.toContinuousLinearMap = -ContinuousLinearMap.id ℝ E := by
    ext x; change -x = -x; rfl
  have hg_img : (g '' K) = -K := by
    ext x
    refine ⟨fun ⟨y, hy, h⟩ ↦ ?_, fun hx ↦ ⟨-x, hx, by change -(-x) = x; exact neg_neg x⟩⟩
    change -y = x at h; rw [← h, Set.mem_neg, neg_neg]; exact hy
  have hsub : (Subtype.map (⇑g) fun x (hx : x ∈ Metric.sphere (0 : E) 1) ↦
        mem_sphere_zero_iff_norm.mpr (by rw [g.norm_map]; exact mem_sphere_zero_iff_norm.mp hx)) =
      Subtype.map (-ContinuousLinearMap.id ℝ E) fun x hx ↦ mem_sphere_zero_iff_norm.mpr
        (by simpa using mem_sphere_zero_iff_norm.mp hx) := by
    ext u; rfl
  have hC_eq : C.map (-ContinuousLinearMap.id ℝ E) =
      C.map g.toContinuousLinearEquiv.toContinuousLinearMap := by rw [hg_clm]
  rw [hC_eq, ← hg_img, ← hsub]
  exact lpGaussianSurfaceAreaMeasure_map_linearIsometryEquiv hK p g

end LpGaussianSurfaceAreaMeasure

/-! ### Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section EuclideanFinTwoWitnesses

private def vecFinTwo (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

private lemma norm_vecFinTwo (a b : ℝ) : ‖vecFinTwo a b‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [vecFinTwo, Real.norm_eq_abs, sq_abs]

private lemma mem_interior_nonnegQuadrantFinTwo_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ interior (nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2))) ↔
      0 < x 0 ∧ 0 < x 1 := by
  refine ⟨fun hx ↦ ?_, fun ⟨hx0, hx1⟩ ↦ ?_⟩
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
    have hbv : ∀ a b : ℝ, Real.sqrt (a ^ 2 + b ^ 2) < r →
        x - vecFinTwo a b ∈ nonnegQuadrantFinTwo := fun a b hlt ↦ interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_vecFinTwo]; exact hlt
    have h0 := (hbv (r / 2) 0 (by
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (half_pos hr).le]; exact half_lt_self hr)).1
    have h1 := (hbv 0 (r / 2) (by
      rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (half_pos hr).le]; exact half_lt_self hr)).2
    change 0 ≤ x 0 - r / 2 at h0; change 0 ≤ x 1 - r / 2 at h1; exact ⟨by linarith, by linarith⟩
  · refine mem_interior.mpr ⟨Metric.ball x (min (x 0) (x 1)), fun y hy ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (lt_min hx0 hx1)⟩
    have hc : ∀ i : Fin 2, |y i - x i| < min (x 0) (x 1) := fun i ↦ lt_of_le_of_lt
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) i)
      (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
    exact ⟨by linarith [(abs_lt.mp (hc 0)).1, min_le_left (x 0) (x 1)],
      by linarith [(abs_lt.mp (hc 1)).1, min_le_right (x 0) (x 1)]⟩

/-- Positive non-vacuity witness: the Gaussian surface area measure of `diagWulffFinTwo` assigns
strictly positive measure to `omegaDualCone nonnegQuadrantFinTwo`. -/
theorem gaussianSurfaceAreaMeasure_omegaDualCone_diagWulffFinTwo_pos :
    0 < gaussianSurfaceAreaMeasure nonnegQuadrantFinTwo diagWulffFinTwo
      (omegaDualCone nonnegQuadrantFinTwo) := by
  have hK := isCDetermined_diagWulffFinTwo.isCPseudoCone
  rw [gaussianSurfaceAreaMeasure_apply hK (isOpen_omegaDualCone nonnegQuadrantFinTwo).measurableSet,
    Set.inter_self]
  refine mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' ?_ |>.bot_lt
  let μs : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
  set S := {v ∈ omegaCone nonnegQuadrantFinTwo |
    radialGaussMapPC diagWulffFinTwo v ∈ omegaDualCone nonnegQuadrantFinTwo}
  set f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ≥0∞ := fun v ↦
    ENNReal.ofReal (pseudoRadialFun diagWulffFinTwo v.1 ^
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1) /
      |⟪v.1, (radialGaussMapPC diagWulffFinTwo v).1⟫| *
      Real.exp (-pseudoRadialFun diagWulffFinTwo v.1 ^ 2 / 2))
  have hf_aem : AEMeasurable f (μs.restrict S) := by
    have hm_rad : AEMeasurable (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        pseudoRadialFun diagWulffFinTwo v.1) (μs.restrict S) :=
      ((continuousOn_pseudoRadialFun_omegaCone hK).aemeasurable
        (isOpen_omegaCone nonnegQuadrantFinTwo).measurableSet).mono_measure
        (Measure.restrict_mono (μ := μs) (ν := μs) (fun v (hv : v ∈ S) ↦ hv.1) le_rfl)
    have hm_in : AEMeasurable (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        |⟪v.1, (radialGaussMapPC diagWulffFinTwo v).1⟫|) (μs.restrict S) :=
      continuous_abs.measurable.comp_aemeasurable
        ((continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))).measurable.comp_aemeasurable
          (measurable_subtype_coe.aemeasurable.prodMk (measurable_subtype_coe.comp_aemeasurable
            ((aemeasurable_radialGaussMapPC hK).mono_measure
              (Measure.restrict_mono (μ := μs) (ν := μs) (fun v (hv : v ∈ S) ↦ hv.1) le_rfl)))))
    exact (((hm_rad.pow_const _).div hm_in).mul
      (((hm_rad.pow_const 2).neg.div_const 2).exp)).ennreal_ofReal
  intro hzero
  have hae_zero : ∀ᵐ v ∂(μs.restrict S), f v = 0 := (lintegral_eq_zero_iff' hf_aem).mp hzero
  rw [ae_restrict_iff'₀ (nullMeasurableSet_omegaCone_inter_radialGaussMapPC
    hK (isOpen_omegaDualCone nonnegQuadrantFinTwo).measurableSet)] at hae_zero
  have hom_pos : 0 < μs (omegaCone nonnegQuadrantFinTwo) := by
    let v₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨vecFinTwo (Real.sqrt 2)⁻¹ (Real.sqrt 2)⁻¹, by
        rw [mem_sphere_zero_iff_norm, norm_vecFinTwo, inv_pow, Real.sq_sqrt zero_le_two]
        norm_num⟩
    have hv₁ : v₁ ∈ omegaCone nonnegQuadrantFinTwo := by
      rw [mem_omegaCone, mem_interior_nonnegQuadrantFinTwo_iff]
      exact ⟨inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two),
        inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)⟩
    exact (isOpen_omegaCone nonnegQuadrantFinTwo).measure_pos _ ⟨v₁, hv₁⟩
  have hns_ae : ∀ᵐ v ∂μs, v ∉ singularRadialDirs diagWulffFinTwo :=
    measure_eq_zero_iff_ae_notMem.mp (toSphere_singularRadialDirs_eq_zero hK)
  have hne_bot : (ae (μs.restrict (omegaCone nonnegQuadrantFinTwo))).NeBot :=
    ae_neBot.mpr fun h0 ↦ hom_pos.ne' (by
      have := congrArg (fun ν : Measure _ ↦ ν Set.univ) h0
      simpa only [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] using this)
  obtain ⟨v, hv_om, hv_zero, hv_ns⟩ := ((ae_restrict_mem
    (isOpen_omegaCone nonnegQuadrantFinTwo).measurableSet).and
    ((ae_restrict_of_ae hae_zero).and (ae_restrict_of_ae hns_ae))).exists
  have hv_S : v ∈ S := ⟨hv_om, by
    have hy_if := pseudoRadialMap_mem_innerFrontier hK hv_om
    have hyL := hK.isClosed.frontier_subset hy_if.1
    by_contra hnot
    have hmem_sing : radialGaussMapPC diagWulffFinTwo v = negDiagUnitFinTwo := by
      have heq : ⟪pseudoRadialMap diagWulffFinTwo v, negDiagUnitFinTwo.1⟫ =
          pseudoSupportFun diagWulffFinTwo negDiagUnitFinTwo.1 := by
        by_contra hne
        have hle0 : ⟪pseudoRadialMap diagWulffFinTwo v, negDiagUnitFinTwo.1⟫ ≤
            pseudoSupportFun diagWulffFinTwo negDiagUnitFinTwo.1 := by
          rw [real_inner_comm]
          exact inner_le_pseudoSupportFun hK.subset
            (interior_subset mem_omegaDualCone_negDiagUnitFinTwo) hyL
        have hlt : ⟪pseudoRadialMap diagWulffFinTwo v, negDiagUnitFinTwo.1⟫ <
            pseudoSupportFun diagWulffFinTwo negDiagUnitFinTwo.1 := lt_of_le_of_ne hle0 hne
        let y := pseudoRadialMap diagWulffFinTwo v
        let δ := pseudoSupportFun diagWulffFinTwo negDiagUnitFinTwo.1 - ⟪y, negDiagUnitFinTwo.1⟫
        have hδ : 0 < δ := sub_pos.mpr hlt
        have hsub : Metric.ball y δ ∩
            interior (nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2))) ⊆
            diagWulffFinTwo := by
          rintro z ⟨hz_ball, hzC⟩
          rw [diagWulffFinTwo_def, mem_coneWulffShape]
          refine ⟨interior_subset hzC, fun u hu ↦ ?_⟩
          rw [Set.mem_singleton_iff.mp hu]
          have hcs := abs_real_inner_le_norm (z - y) negDiagUnitFinTwo.1
          rw [norm_sphere_one negDiagUnitFinTwo, mul_one] at hcs
          have hz_lt : ⟪z - y, negDiagUnitFinTwo.1⟫ < δ :=
            (le_abs_self _).trans_lt (hcs.trans_lt (mem_ball_iff_norm.mp hz_ball))
          have hsup_le : pseudoSupportFun diagWulffFinTwo negDiagUnitFinTwo.1 ≤ -1 := by
            rw [← neg_le_neg_iff, neg_neg, ← absPseudoSupportFun_def, diagWulffFinTwo_def]
            have hne_w : (coneWulffShape nonnegQuadrantFinTwo {negDiagUnitFinTwo}
                (fun _ ↦ 1)).Nonempty := by
              rw [← diagWulffFinTwo_def]; exact hK.nonempty
            exact le_absPseudoSupportFun_coneWulffShape hne_w (Set.mem_singleton _)
              (interior_subset mem_omegaDualCone_negDiagUnitFinTwo)
          rw [show ⟪z, negDiagUnitFinTwo.1⟫ = ⟪y, negDiagUnitFinTwo.1⟫ +
              ⟪z - y, negDiagUnitFinTwo.1⟫ by rw [← inner_add_left, add_sub_cancel]]
          linarith
        exact hy_if.1.2 (interior_maximal hsub (Metric.isOpen_ball.inter isOpen_interior)
          ⟨Metric.mem_ball_self hδ, hy_if.2⟩)
      exact (eq_sphericalImageMap_of_isPseudoOuterNormal ⟨hy_if.1, hv_ns⟩
        ((isPseudoOuterNormal_iff_inner_eq_pseudoSupportFun hK hy_if.1
          (subset_closure mem_omegaDualCone_negDiagUnitFinTwo)).mpr heq)).symm
    rw [hmem_sing] at hnot
    exact hnot mem_omegaDualCone_negDiagUnitFinTwo⟩
  have hf_pos : 0 < f v := ENNReal.ofReal_pos.mpr (by
    have h1 := abs_inner_radialGaussMapPC_pos hK hv_om
    have h2 := (exists_smul_eq_pseudoRadialFun hK.isPseudoCone
      (omegaCone_subset_omegaConeSet hK hv_om)).1
    exact mul_pos (div_pos (pow_pos h2 _) h1) (Real.exp_pos _))
  exact hf_pos.ne' (hv_zero hv_S)

end EuclideanFinTwoWitnesses

end Convex
