module

public import PaperLib.Geometry.Integral.GeodesicXRayTransform.AttenuatedOperator
public import PaperLib.Geometry.Integral.GeodesicXRayTransform.EuclideanDomain

/-!
# Weighted Santaló Stability Estimates and Unconditional Sign-Definite Uniqueness

Quantitative `L^1` and `L^2` continuity bounds and unconditional sign-definite / order-comparison
uniqueness for the attenuated geodesic X-ray transform on Santaló geodesic ray bundles:
1. Uniform active exit-time bounds `TauCeti.Manifold.exists_exitTime_le_of_isNonTrappingDomain` and
   `TauCeti.Manifold.IsSantaloRayBundle.exists_exitTime_le`, together with pointwise optical-depth
   bounds `|Φ_atten(q, s)| ≤ C * s ≤ C * L` and two-sided exponential weight bounds
   `exp(-C * L) ≤ exp(-Φ_atten(q, s)) ≤ exp(C * L)`.
2. Joint Borel measurability of active geodesic velocity lifts on second-countable Riemannian
   manifolds, yielding explicit Bochner `Integrable` guarantees
   `TauCeti.Manifold.integrable_baseMeasure_of_bdd` and
   `TauCeti.Manifold.integrable_attenuatedXRayTransform_of_bdd` on every Santaló ray bundle.
3. The two-sided weighted Santaló `L^1` sandwich `TauCeti.Manifold.santalo_l1_sandwich_of_nonneg`
   for nonnegative bounded measurable sources, global `L^1 → L^1` continuity
   `TauCeti.Manifold.integral_abs_attenuatedXRayTransform_le`, and Cauchy–Schwarz `L^2 → L^2`
   continuity `TauCeti.Manifold.integral_sq_attenuatedXRayTransform_le`.
4. Unconditional sign-definite and order-comparison `L^∞` uniqueness
   `TauCeti.Manifold.IsSantaloRayBundle.ae_eq_zero_of_nonneg_of_attenuatedXRayTransform_ae_eq_zero`
   and `TauCeti.Manifold.IsSantaloRayBundle.ae_eq_of_ae_le_of_attenuatedXRayTransform_ae_eq`
   without conjugate-point or foliation hypotheses, pointwise closure vanishing for continuous
   nonnegative sources, and planar straight-line non-vacuity witnesses.

## Main declarations

* `TauCeti.Manifold.exists_exitTime_le_of_isNonTrappingDomain`,
  `TauCeti.Manifold.IsSantaloRayBundle.exists_exitTime_le`,
  `TauCeti.Manifold.abs_geodesicOpticalDepth_le_mul`,
  `TauCeti.Manifold.abs_geodesicOpticalDepth_le_mul_of_exitTime_le`,
  `TauCeti.Manifold.exp_neg_mul_le_exp_neg_geodesicOpticalDepth`,
  `TauCeti.Manifold.exp_neg_geodesicOpticalDepth_le_exp_mul`,
  `TauCeti.Manifold.exp_neg_geodesicOpticalDepth_bounds`
* `TauCeti.Manifold.integrable_baseMeasure_of_bdd`,
  `TauCeti.Manifold.integrable_attenuatedXRayTransform_of_bdd`,
  `TauCeti.Manifold.santalo_l1_sandwich_of_nonneg`
* `TauCeti.Manifold.integral_abs_attenuatedXRayTransform_le`,
  `TauCeti.Manifold.integral_sq_attenuatedXRayTransform_le`
* `TauCeti.Manifold.IsSantaloRayBundle.ae_eq_zero_of_nonneg_of_attenuatedXRayTransform_ae_eq_zero`,
  `TauCeti.Manifold.IsSantaloRayBundle.ae_eq_of_ae_le_of_attenuatedXRayTransform_ae_eq`,
  `TauCeti.Manifold.IsSantaloRayBundle.eqOn_closureSet_of_nonneg_of_continuousOn`
* `TauCeti.Manifold.exists_weighted_opticalDepth_bounds_witness_euclidean2`
-/

@[expose] public noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Set
open PaperLib.Geometry.Integral.GeodesicXRayTransform
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

/-! ### Uniform Exit-Time and Optical-Depth Bounds -/

section ExitTimeBounds
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {Θ : Type*} [MeasurableSpace Θ]

/-- **Uniform active exit-time bound on non-trapping domains.**
If `R` is a boundary-to-boundary geodesic ray bundle whose domain `R.domain` is non-trapping, then
there exists a uniform finite bound `L > 0` such that `R.exitTime q ≤ L` for every active ray
`q ∈ R.activeInwardSet`. -/
theorem exists_exitTime_le_of_isNonTrappingDomain {R : GeodesicRayBundle I M Θ}
    (hR : IsBoundaryGeodesicRayBundle R) (hnt : IsNonTrappingDomain I R.domain) :
    ∃ L > (0 : ℝ), ∀ q ∈ R.activeInwardSet, R.exitTime q ≤ L := by
  rw [isNonTrappingDomain_iff] at hnt
  obtain ⟨L, hL_pos, hL_bound⟩ := hnt
  refine ⟨L, hL_pos, fun q hq ↦ ?_⟩
  obtain ⟨hpos, _, hgeo, _, _⟩ := hR.active_spec hq
  simpa only [sub_zero] using hL_bound (R.geodesic q) 0 (R.exitTime q) hpos hgeo
    fun _ ht ↦ hR.geodesic_mem_closureSet hq ht

end ExitTimeBounds

section ClosedUnitSphere
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma isClosed_unitSphereSet (D : RiemannianBoundaryDomain M) :
    IsClosed (D.unitSphereSet I) := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
    (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have hcl_proj : IsClosed {z : TangentBundle I M | z.proj ∈ D.closureSet} :=
    isClosed_closure.preimage
      (Bundle.contMDiff_proj (n := ∞) (IB := I) (F := E) (TangentSpace I)).continuous
  have hcl_norm : IsClosed {z : TangentBundle I M | ‖z.2‖ = (1 : ℝ)} :=
    isClosed_eq (TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)) continuous_const
  have heq : D.unitSphereSet I =
      {z : TangentBundle I M | z.proj ∈ D.closureSet} ∩
        {z : TangentBundle I M | ‖z.2‖ = (1 : ℝ)} := by
    ext z
    simp [RiemannianBoundaryDomain.mem_unitSphereSet_iff]
  rw [heq]
  exact hcl_proj.inter hcl_norm

end ClosedUnitSphere

section OpticalDepthBounds
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {Θ : Type*} [MeasurableSpace Θ]

/-- **Pointwise linear growth bound on optical depth.**
If `|atten z| ≤ C` on `R.domain.unitSphereSet I`, then along every active ray
`q ∈ R.activeInwardSet` and every `s ∈ [0, R.exitTime q]`,
`|geodesicOpticalDepth I R atten q s| ≤ C * s`. -/
theorem abs_geodesicOpticalDepth_le_mul {R : GeodesicRayBundle I M Θ}
    (hR : IsBoundaryGeodesicRayBundle R) {atten : TangentBundle I M → ℝ}
    (hatten : ContinuousOn atten (R.domain.unitSphereSet I))
    {C : ℝ} (hC : ∀ z ∈ R.domain.unitSphereSet I, |atten z| ≤ C)
    {q : Θ} (hq : q ∈ R.activeInwardSet) {s : ℝ} (hs : s ∈ Icc 0 (R.exitTime q)) :
    |geodesicOpticalDepth I R atten q s| ≤ C * s := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := 2) one_le_two
  rcases eq_or_lt_of_le hs.1 with rfl | _
  · rw [geodesicOpticalDepth_apply, Ioc_self, Measure.restrict_empty, integral_zero_measure,
      abs_zero, mul_zero]
  · obtain ⟨_, _, hgeo, hint, _⟩ := hR.active_spec hq
    have hint_norm : IntegrableOn
        (fun r ↦ |atten ⟨R.geodesic q r, curveVelocity I (R.geodesic q) r⟩|) (Ioo 0 s) volume :=
      IntegrableOn.mono_set (integrableOn_chord_of_continuousOn_unitSphere hR hatten hq hs).norm
        Ioo_subset_Ioc_self
    rw [geodesicOpticalDepth_apply, ← Real.norm_eq_abs]
    calc
      ‖∫ r in Ioc 0 s, atten ⟨R.geodesic q r, curveVelocity I (R.geodesic q) r⟩‖
        ≤ ∫ r in Ioc 0 s, ‖atten ⟨R.geodesic q r, curveVelocity I (R.geodesic q) r⟩‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ r in Ioo 0 s, |atten ⟨R.geodesic q r, curveVelocity I (R.geodesic q) r⟩| := by
          rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
          rfl
      _ ≤ ∫ _ in Ioo 0 s, C := by
          refine setIntegral_mono_on hint_norm
            (integrableOn_const (C := C) measure_Ioo_lt_top.ne) measurableSet_Ioo fun r hr ↦ ?_
          refine hC _ ⟨subset_closure (hint r ⟨hr.1, hr.2.trans_le hs.2⟩), ?_⟩
          change ‖curveVelocity I (R.geodesic q) r‖ = 1
          rw [← curveVelocityWithin_of_mem_nhds (Icc_mem_nhds hr.1 (hr.2.trans_le hs.2))]
          exact hgeo.norm_curveVelocityWithin (Ioo_subset_Icc_self ⟨hr.1, hr.2.trans_le hs.2⟩)
      _ = C * s := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal hs.1, smul_eq_mul, mul_comm]

/-- **Uniform chord-length bound on optical depth.**
If `0 ≤ C`, `|atten z| ≤ C` on `R.domain.unitSphereSet I`, and `R.exitTime q ≤ L`, then
`|geodesicOpticalDepth I R atten q s| ≤ C * L` for all `s ∈ [0, R.exitTime q]`. -/
theorem abs_geodesicOpticalDepth_le_mul_of_exitTime_le {R : GeodesicRayBundle I M Θ}
    (hR : IsBoundaryGeodesicRayBundle R) {atten : TangentBundle I M → ℝ}
    (hatten : ContinuousOn atten (R.domain.unitSphereSet I))
    {C L : ℝ} (hC0 : 0 ≤ C) (hC : ∀ z ∈ R.domain.unitSphereSet I, |atten z| ≤ C)
    {q : Θ} (hq : q ∈ R.activeInwardSet) (hL : R.exitTime q ≤ L)
    {s : ℝ} (hs : s ∈ Icc 0 (R.exitTime q)) :
    |geodesicOpticalDepth I R atten q s| ≤ C * L :=
  (abs_geodesicOpticalDepth_le_mul hR hatten hC hq hs).trans
    (mul_le_mul_of_nonneg_left (hs.2.trans hL) hC0)

/-- **Uniform positive lower bound on the exponential attenuation weight.** -/
theorem exp_neg_mul_le_exp_neg_geodesicOpticalDepth {R : GeodesicRayBundle I M Θ}
    (hR : IsBoundaryGeodesicRayBundle R) {atten : TangentBundle I M → ℝ}
    (hatten : ContinuousOn atten (R.domain.unitSphereSet I))
    {C L : ℝ} (hC0 : 0 ≤ C) (hC : ∀ z ∈ R.domain.unitSphereSet I, |atten z| ≤ C)
    {q : Θ} (hq : q ∈ R.activeInwardSet) (hL : R.exitTime q ≤ L)
    {s : ℝ} (hs : s ∈ Icc 0 (R.exitTime q)) :
    Real.exp (-C * L) ≤ Real.exp (-geodesicOpticalDepth I R atten q s) := by
  have habs := abs_geodesicOpticalDepth_le_mul_of_exitTime_le hR hatten hC0 hC hq hL hs
  exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp habs).2])

/-- **Uniform finite upper bound on the exponential attenuation weight.** -/
theorem exp_neg_geodesicOpticalDepth_le_exp_mul {R : GeodesicRayBundle I M Θ}
    (hR : IsBoundaryGeodesicRayBundle R) {atten : TangentBundle I M → ℝ}
    (hatten : ContinuousOn atten (R.domain.unitSphereSet I))
    {C L : ℝ} (hC0 : 0 ≤ C) (hC : ∀ z ∈ R.domain.unitSphereSet I, |atten z| ≤ C)
    {q : Θ} (hq : q ∈ R.activeInwardSet) (hL : R.exitTime q ≤ L)
    {s : ℝ} (hs : s ∈ Icc 0 (R.exitTime q)) :
    Real.exp (-geodesicOpticalDepth I R atten q s) ≤ Real.exp (C * L) := by
  have habs := abs_geodesicOpticalDepth_le_mul_of_exitTime_le hR hatten hC0 hC hq hL hs
  exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp habs).1])

/-- **Two-sided exponential weight sandwich along active geodesic chords.** -/
theorem exp_neg_geodesicOpticalDepth_bounds {R : GeodesicRayBundle I M Θ}
    (hR : IsBoundaryGeodesicRayBundle R) {atten : TangentBundle I M → ℝ}
    (hatten : ContinuousOn atten (R.domain.unitSphereSet I))
    {C L : ℝ} (hC0 : 0 ≤ C) (hC : ∀ z ∈ R.domain.unitSphereSet I, |atten z| ≤ C)
    {q : Θ} (hq : q ∈ R.activeInwardSet) (hL : R.exitTime q ≤ L)
    {s : ℝ} (hs : s ∈ Icc 0 (R.exitTime q)) :
    Real.exp (-C * L) ≤ Real.exp (-geodesicOpticalDepth I R atten q s) ∧
      Real.exp (-geodesicOpticalDepth I R atten q s) ≤ Real.exp (C * L) :=
  ⟨exp_neg_mul_le_exp_neg_geodesicOpticalDepth hR hatten hC0 hC hq hL hs,
    exp_neg_geodesicOpticalDepth_le_exp_mul hR hatten hC0 hC hq hL hs⟩

private lemma integrableOn_weighted_chord_of_bdd {R : GeodesicRayBundle I M Θ}
    (hR : IsBoundaryGeodesicRayBundle R) {atten : TangentBundle I M → ℝ}
    (hatten : ContinuousOn atten (R.domain.unitSphereSet I))
    {C L : ℝ} (hC0 : 0 ≤ C) (hC : ∀ z ∈ R.domain.unitSphereSet I, |atten z| ≤ C)
    {q : Θ} (hq : q ∈ R.activeInwardSet) (hL : R.exitTime q ≤ L)
    {S : M → ℝ} (hS_meas : Measurable S) {B : ℝ} (hS_bdd : ∀ x, ‖S x‖ ≤ B) :
    IntegrableOn (fun s ↦ S (R.geodesic q s)) (Ioc 0 (R.exitTime q)) volume ∧
      IntegrableOn
        (fun s ↦ Real.exp (-geodesicOpticalDepth I R atten q s) * S (R.geodesic q s))
        (Ioc 0 (R.exitTime q)) volume := by
  have hmeas_s : Measurable (fun s : ℝ ↦ R.geodesic q s) :=
    hR.measurable_geodesic.comp (measurable_const.prodMk measurable_id)
  have hint_S : IntegrableOn (fun s ↦ S (R.geodesic q s)) (Ioc 0 (R.exitTime q)) volume :=
    Integrable.mono' (integrableOn_const (C := max B 0) measure_Ioc_lt_top.ne)
      (hS_meas.comp hmeas_s).aestronglyMeasurable
      (ae_of_all _ fun s ↦ (hS_bdd (R.geodesic q s)).trans (le_max_left B 0))
  have hw_cont : ContinuousOn (fun s ↦ Real.exp (-geodesicOpticalDepth I R atten q s))
      (Icc 0 (R.exitTime q)) :=
    Real.continuous_exp.comp_continuousOn
      (continuousOn_geodesicOpticalDepth_of_active hR hatten hq).neg
  have hw_asm :=
    (hw_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
  have hw_bdd : ∀ᵐ s ∂(volume.restrict (Ioc 0 (R.exitTime q))),
      ‖Real.exp (-geodesicOpticalDepth I R atten q s)‖ ≤ Real.exp (C * L) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact exp_neg_geodesicOpticalDepth_le_exp_mul hR hatten hC0 hC hq hL (Ioc_subset_Icc_self hs)
  exact ⟨hint_S, Integrable.bdd_mul hint_S hw_asm hw_bdd⟩

end OpticalDepthBounds

/-! ### Measurability, Santaló `L^1`/`L^2` Continuity Estimates, and Sign-Definite Uniqueness -/

section WeightedSantaloEstimates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M]
  [SecondCountableTopology M] [BorelSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {Θ : Type*} [MeasurableSpace Θ]

/-- **Uniform active exit-time bound on a Santaló geodesic ray bundle.** -/
theorem IsSantaloRayBundle.exists_exitTime_le {R : GeodesicRayBundle I M Θ}
    (hR : IsSantaloRayBundle R) :
    ∃ L > (0 : ℝ), ∀ q ∈ R.activeInwardSet, R.exitTime q ≤ L :=
  exists_exitTime_le_of_isNonTrappingDomain hR.isBoundaryGeodesicRayBundle hR.isNonTrappingDomain

/-- Every bounded measurable scalar source `S : M → ℝ` is Bochner integrable with respect to
`R.baseMeasure` on a Santaló geodesic ray bundle. -/
theorem integrable_baseMeasure_of_bdd {R : GeodesicRayBundle I M Θ}
    (hR : IsSantaloRayBundle R) {S : M → ℝ} (hS_meas : Measurable S)
    {B : ℝ} (hS_bdd : ∀ x, ‖S x‖ ≤ B) :
    Integrable S R.baseMeasure := by
  let _ := hR.isFiniteMeasure_baseMeasure
  exact Integrable.of_bound hS_meas.aestronglyMeasurable B (ae_of_all _ hS_bdd)

private lemma exists_measurable_active_velocity_lift {R : GeodesicRayBundle I M Θ}
    (hR : IsBoundaryGeodesicRayBundle R) :
    ∃ Lf : Θ × ℝ → TangentBundle I M,
      Measurable[_, borel (TangentBundle I M)] Lf ∧
      ∀ p : Θ × ℝ, p.1 ∈ R.activeInwardSet → p.2 ∈ Ioo 0 (R.exitTime p.1) →
        Lf p = ⟨R.geodesic p.1 p.2, curveVelocity I (R.geodesic p.1) p.2⟩ := by
  classical
  let _ : MeasurableSpace (TangentBundle I M) := borel (TangentBundle I M)
  have _ : BorelSpace (TangentBundle I M) := ⟨rfl⟩
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have _ : SecondCountableTopology H := I.secondCountableTopology
  rcases isEmpty_or_nonempty M with hEmpty | hNe
  · refine ⟨fun p ↦ False.elim (hEmpty.false (R.geodesic p.1 p.2)),
      fun _ _ ↦ ?_, fun p _ _ ↦ False.elim (hEmpty.false (R.geodesic p.1 p.2))⟩
    convert MeasurableSet.empty
    ext p
    exact False.elim (hEmpty.false (R.geodesic p.1 p.2))
  obtain ⟨x_def⟩ := hNe
  obtain ⟨T_cov, hT_cnt, hT_union⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun x : M ↦ (chartAt H x).source)
      (fun x ↦ (chartAt H x).open_source)
  have hT_univ : (⋃ x ∈ T_cov, (chartAt H x).source) = univ := by
    rw [hT_union]
    exact iUnion_eq_univ_iff.mpr fun y ↦ ⟨y, mem_chart_source H y⟩
  have hT_ne : T_cov.Nonempty := by
    rcases T_cov.eq_empty_or_nonempty with rfl | hne
    · simp at hT_univ
      exact False.elim ((Set.nonempty_iff_univ_nonempty.mp ⟨x_def⟩).ne_empty hT_univ.symm)
    · exact hne
  have _ : Countable T_cov := hT_cnt.to_subtype
  let _ : Nonempty T_cov := hT_ne.to_subtype
  let Aset : Set (Θ × ℝ) :=
    (Prod.fst ⁻¹' R.activeInwardSet) ∩
      ({p : Θ × ℝ | (0 : ℝ) < p.2} ∩ {p : Θ × ℝ | p.2 < R.exitTime p.1})
  have hAset_meas : MeasurableSet Aset :=
    (hR.measurableSet_activeInwardSet.preimage measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd (hR.measurable_exitTime.comp measurable_fst)))
  let U : T_cov → Set (Θ × ℝ) := fun x ↦
    Aset ∩ (Function.uncurry R.geodesic ⁻¹' (chartAt H x.1).source)
  have hU_meas : ∀ x : T_cov, MeasurableSet (U x) := fun x ↦
    hAset_meas.inter (((chartAt H x.1).open_source.measurableSet).preimage hR.measurable_geodesic)
  let φ : M → M → E := fun x y ↦ ((chartAt H x).source).piecewise (extChartAt I x) 0 y
  have hφ_meas : ∀ x : M, Measurable (φ x) := fun x ↦ by
    have hcont : ContinuousOn (extChartAt I x) (chartAt H x).source := by
      rw [← extChartAt_source I]
      exact continuousOn_extChartAt x
    exact hcont.measurable_piecewise continuousOn_const (chartAt H x).open_source.measurableSet
  let dq : T_cov → ℕ → Θ × ℝ → E := fun x n p ↦
    ((n : ℝ) + 1) • (φ x.1 (R.geodesic p.1 (p.2 + 1 / ((n : ℝ) + 1))) -
      φ x.1 (R.geodesic p.1 p.2))
  have hdq_sm : ∀ (x : T_cov) (n : ℕ), StronglyMeasurable (dq x n) := fun x n ↦ by
    apply Measurable.stronglyMeasurable
    refine Measurable.const_smul ?_ ((n : ℝ) + 1)
    have hm1 : Measurable (fun p : Θ × ℝ ↦ R.geodesic p.1 (p.2 + 1 / ((n : ℝ) + 1))) :=
      hR.measurable_geodesic.comp (measurable_fst.prodMk (measurable_snd.add_const _))
    exact ((hφ_meas x.1).comp hm1).sub ((hφ_meas x.1).comp hR.measurable_geodesic)
  let vLim : T_cov → Θ × ℝ → E := fun x p ↦ limUnder atTop (fun n ↦ dq x n p)
  have hvLim_meas : ∀ x : T_cov, Measurable (vLim x) := fun x ↦
    (StronglyMeasurable.limUnder (hdq_sm x)).measurable
  let zDef : TangentBundle I M := ⟨x_def, 0⟩
  let gLift : T_cov → Θ × ℝ → TangentBundle I M := fun x p ↦
    let e := trivializationAt E (TangentSpace I) x.1
    e.toOpenPartialHomeomorph.target.piecewise e.toOpenPartialHomeomorph.symm (fun _ ↦ zDef)
      (R.geodesic p.1 p.2, vLim x p)
  have hgLift_meas : ∀ x : T_cov, Measurable (gLift x) := fun x ↦ by
    let e := trivializationAt E (TangentSpace I) x.1
    have hsymm_meas :
        Measurable (e.toOpenPartialHomeomorph.target.piecewise
          e.toOpenPartialHomeomorph.symm (fun _ ↦ zDef)) :=
      e.toOpenPartialHomeomorph.continuousOn_symm.measurable_piecewise
        continuousOn_const e.open_target.measurableSet
    exact hsymm_meas.comp (hR.measurable_geodesic.prodMk (hvLim_meas x))
  have hgLift_eq : ∀ (x : T_cov) (p : Θ × ℝ), p ∈ U x →
      gLift x p = ⟨R.geodesic p.1 p.2, curveVelocity I (R.geodesic p.1) p.2⟩ := by
    intro x p hp
    rcases hp with ⟨⟨hq, hr⟩, hchart⟩
    change R.geodesic p.1 p.2 ∈ (chartAt H x.1).source at hchart
    obtain ⟨_, _, hgeo, _, _⟩ := hR.active_spec hq
    have hnhds_Icc : Icc 0 (R.exitTime p.1) ∈ 𝓝 p.2 := Icc_mem_nhds hr.1 hr.2
    have hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I (R.geodesic p.1) p.2 :=
      (hgeo.isGeodesicCurveOn.mdifferentiableOn p.2 (Ioo_subset_Icc_self hr)).mdifferentiableAt
        hnhds_Icc
    let e := trivializationAt E (TangentSpace I) x.1
    have hbase : R.geodesic p.1 p.2 ∈ e.baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact hchart
    have hderiv : HasDerivAt (extChartAt I x.1 ∘ R.geodesic p.1)
        (e ⟨R.geodesic p.1 p.2, curveVelocity I (R.geodesic p.1) p.2⟩).2 p.2 := by
      rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hbase,
        TangentBundle.continuousLinearMapAt_trivializationAt hchart]
      exact hasDerivAt_comp_curve (mdifferentiableAt_extChartAt hchart)
        (hasMFDerivAt_curveVelocity hγ_diff)
    have htend_inv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat
        (Eventually.of_forall fun n ↦ one_div_ne_zero (by positivity : (n : ℝ) + 1 ≠ 0))
    have hcont_at : ContinuousAt (fun h : ℝ ↦ R.geodesic p.1 (p.2 + h)) 0 := by
      have h1 : ContinuousAt (R.geodesic p.1) (p.2 + 0) := by
        simpa only [add_zero] using hγ_diff.continuousAt
      exact h1.comp (x := (0 : ℝ)) (continuousAt_const.add continuousAt_id)
    have hev_chart : ∀ᶠ h : ℝ in 𝓝[≠] (0 : ℝ),
        R.geodesic p.1 (p.2 + h) ∈ (chartAt H x.1).source :=
      nhdsWithin_le_nhds (hcont_at.preimage_mem_nhds
        (by simpa only [add_zero] using (chartAt H x.1).open_source.mem_nhds hchart))
    have htend_dq : Tendsto (fun n : ℕ ↦ dq x n p) atTop
        (𝓝 (e ⟨R.geodesic p.1 p.2, curveVelocity I (R.geodesic p.1) p.2⟩).2) := by
      have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).comp htend_inv
      refine hslope.congr' ?_
      filter_upwards [htend_inv.eventually hev_chart] with n hn
      dsimp only [Function.comp_def, dq, φ]
      rw [piecewise_eq_of_mem _ _ _ hn, piecewise_eq_of_mem _ _ _ hchart]
      simp [one_div, inv_inv]
    have hv_eq : vLim x p = (e ⟨R.geodesic p.1 p.2, curveVelocity I (R.geodesic p.1) p.2⟩).2 :=
      htend_dq.limUnder_eq
    dsimp only [gLift]
    rw [hv_eq]
    have hsrc : (⟨R.geodesic p.1 p.2, curveVelocity I (R.geodesic p.1) p.2⟩ : TangentBundle I M)
        ∈ e.toOpenPartialHomeomorph.source := e.mem_source.mpr hbase
    have hpair : (R.geodesic p.1 p.2,
        (e ⟨R.geodesic p.1 p.2, curveVelocity I (R.geodesic p.1) p.2⟩).2) =
        e.toOpenPartialHomeomorph ⟨R.geodesic p.1 p.2, curveVelocity I (R.geodesic p.1) p.2⟩ := by
      ext1
      · exact (e.proj_toFun _ hsrc).symm
      · rfl
    rw [hpair, piecewise_eq_of_mem _ _ _ (e.toOpenPartialHomeomorph.map_source hsrc),
      e.toOpenPartialHomeomorph.left_inv hsrc]
  obtain ⟨Lf, hLf_meas, hLf_eq⟩ := exists_measurable_piecewise U hU_meas gLift hgLift_meas
    fun x y _ p ⟨hpx, hpy⟩ ↦ (hgLift_eq x p hpx).trans (hgLift_eq y p hpy).symm
  refine ⟨Lf, hLf_meas, fun p hq hr ↦ ?_⟩
  have hmem_univ : R.geodesic p.1 p.2 ∈ (univ : Set M) := mem_univ _
  rw [← hT_univ, mem_iUnion₂] at hmem_univ
  obtain ⟨x0, hx0T, hx0c⟩ := hmem_univ
  have hpU : p ∈ U ⟨x0, hx0T⟩ := ⟨⟨hq, hr⟩, hx0c⟩
  exact (hLf_eq ⟨x0, hx0T⟩ hpU).trans (hgLift_eq ⟨x0, hx0T⟩ p hpU)

private lemma aestronglyMeasurable_attenuatedXRayTransform_of_measurable
    {R : GeodesicRayBundle I M Θ} (hR : IsSantaloRayBundle R)
    {atten : TangentBundle I M → ℝ} (hatten : ContinuousOn atten (R.domain.unitSphereSet I))
    {S : M → ℝ} (hS_meas : Measurable S) :
    AEStronglyMeasurable (attenuatedXRayTransform I R atten S) R.inwardMeasure := by
  classical
  let _ : MeasurableSpace (TangentBundle I M) := borel (TangentBundle I M)
  have _ : BorelSpace (TangentBundle I M) := ⟨rfl⟩
  obtain ⟨Lf, hLf_meas, hLf_eq⟩ :=
    exists_measurable_active_velocity_lift hR.isBoundaryGeodesicRayBundle
  let attenExt : TangentBundle I M → ℝ :=
    (R.domain.unitSphereSet I).piecewise atten 0
  have hattenExt_meas : Measurable attenExt :=
    hatten.measurable_piecewise continuousOn_const (isClosed_unitSphereSet R.domain).measurableSet
  let optApprox : Θ × ℝ → ℝ := fun p ↦
    ∫ r : ℝ, (if 0 < r ∧ r ≤ p.2 then attenExt (Lf (p.1, r)) else 0)
  have hopt_meas : Measurable optApprox := by
    have hset : MeasurableSet {w : (Θ × ℝ) × ℝ | 0 < w.2 ∧ w.2 ≤ w.1.2} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))
    have hval : Measurable (fun w : (Θ × ℝ) × ℝ ↦ attenExt (Lf (w.1.1, w.2))) :=
      hattenExt_meas.comp (hLf_meas.comp ((measurable_fst.comp measurable_fst).prodMk
        measurable_snd))
    exact ((Measurable.ite hset hval measurable_const).stronglyMeasurable
      |>.integral_prod_right').measurable
  let xrayApprox : Θ → ℝ := fun q ↦
    ∫ s : ℝ, (if 0 < s ∧ s ≤ R.exitTime q then
      Real.exp (-optApprox (q, s)) * S (R.geodesic q s) else 0)
  have hxray_sm : StronglyMeasurable xrayApprox := by
    have hset : MeasurableSet {p : Θ × ℝ | 0 < p.2 ∧ p.2 ≤ R.exitTime p.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd
          (hR.isBoundaryGeodesicRayBundle.measurable_exitTime.comp measurable_fst))
    have hval : Measurable (fun p : Θ × ℝ ↦
        Real.exp (-optApprox p) * S (R.geodesic p.1 p.2)) :=
      (Real.continuous_exp.measurable.comp hopt_meas.neg).mul
        (hS_meas.comp hR.isBoundaryGeodesicRayBundle.measurable_geodesic)
    exact (Measurable.ite hset hval measurable_const).stronglyMeasurable.integral_prod_right'
  refine hxray_sm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_iff.mpr hR.inwardMeasure_compl_activeInwardSet] with q hq
  obtain ⟨_, _, hgeo, hint, _⟩ := hR.isBoundaryGeodesicRayBundle.active_spec hq
  dsimp only [xrayApprox]
  rw [attenuatedXRayTransform_apply, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  dsimp only
  by_cases hs : s ∈ Ioc 0 (R.exitTime q)
  · have hs_cond : 0 < s ∧ s ≤ R.exitTime q := hs
    simp only [hs_cond, and_self, ↓reduceIte, indicator_of_mem hs]
    congr 3
    dsimp only [optApprox]
    rw [geodesicOpticalDepth_apply, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae ?_
    have hdiff_null : volume ({s} : Set ℝ) = 0 := measure_singleton s
    filter_upwards [compl_mem_ae_iff.mpr hdiff_null] with r hrs
    have hrs_ne : r ≠ s := hrs
    by_cases hr_oo : r ∈ Ioo 0 s
    · have hr_cond : 0 < r ∧ r ≤ s := ⟨hr_oo.1, hr_oo.2.le⟩
      simp only [hr_cond, and_self, ↓reduceIte, indicator_of_mem hr_oo]
      have hr_T : r ∈ Ioo 0 (R.exitTime q) := ⟨hr_oo.1, hr_oo.2.trans_le hs.2⟩
      rw [hLf_eq (q, r) hq hr_T]
      have hz_mem : (⟨R.geodesic q r, curveVelocity I (R.geodesic q) r⟩ : TangentBundle I M)
          ∈ R.domain.unitSphereSet I := by
        refine ⟨subset_closure (hint r hr_T), ?_⟩
        change ‖curveVelocity I (R.geodesic q) r‖ = 1
        rw [← curveVelocityWithin_of_mem_nhds (Icc_mem_nhds hr_T.1 hr_T.2)]
        exact hgeo.norm_curveVelocityWithin (Ioo_subset_Icc_self hr_T)
      exact piecewise_eq_of_mem _ _ _ hz_mem
    · have hnot_cond : ¬ (0 < r ∧ r ≤ s) :=
        fun hcond ↦ hr_oo ⟨hcond.1, lt_of_le_of_ne hcond.2 hrs_ne⟩
      simp only [hnot_cond, ↓reduceIte, indicator_of_notMem hr_oo]
  · have hnot_cond : ¬ (0 < s ∧ s ≤ R.exitTime q) := hs
    simp only [hnot_cond, ↓reduceIte, indicator_of_notMem hs]

/-- **Bochner integrability of `attenuatedXRayTransform` on Santaló ray bundles.**
For every continuous sphere attenuation `atten` and every bounded measurable source `S : M → ℝ`,
`attenuatedXRayTransform I R atten S` is Bochner integrable with respect to `R.inwardMeasure`. -/
theorem integrable_attenuatedXRayTransform_of_bdd {R : GeodesicRayBundle I M Θ}
    (hR : IsSantaloRayBundle R) {atten : TangentBundle I M → ℝ}
    (hatten : ContinuousOn atten (R.domain.unitSphereSet I))
    {S : M → ℝ} (hS_meas : Measurable S) {B : ℝ} (hS_bdd : ∀ x, ‖S x‖ ≤ B) :
    Integrable (attenuatedXRayTransform I R atten S) R.inwardMeasure := by
  let _ := hR.isFiniteMeasure_inwardMeasure
  obtain ⟨C, hC⟩ :=
    (isCompact_unitSphereSet I hR.isStrictConvexBoundaryDomain.isCompact_closureSet)
      |>.exists_bound_of_continuousOn hatten
  obtain ⟨L, _, hL⟩ := IsSantaloRayBundle.exists_exitTime_le hR
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  have hB0 : 0 ≤ max B 0 := le_max_right B 0
  have hC' : ∀ z ∈ R.domain.unitSphereSet I, |atten z| ≤ max C 0 :=
    fun z hz ↦ (Real.norm_eq_abs _ ▸ hC z hz).trans (le_max_left C 0)
  refine Integrable.of_bound
    (aestronglyMeasurable_attenuatedXRayTransform_of_measurable hR hatten hS_meas)
    (L * Real.exp (max C 0 * L) * max B 0) ?_
  filter_upwards [ae_iff.mpr hR.inwardMeasure_compl_activeInwardSet] with q hq
  have hint_prod := (integrableOn_weighted_chord_of_bdd hR.isBoundaryGeodesicRayBundle hatten hC0
    hC' hq (hL q hq) hS_meas hS_bdd).2
  have hpos := (hR.isBoundaryGeodesicRayBundle.active_spec hq).1
  rw [attenuatedXRayTransform_apply]
  calc
    ‖∫ s in Ioc 0 (R.exitTime q),
        Real.exp (-geodesicOpticalDepth I R atten q s) * S (R.geodesic q s)‖
      ≤ ∫ s in Ioc 0 (R.exitTime q),
          ‖Real.exp (-geodesicOpticalDepth I R atten q s) * S (R.geodesic q s)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Ioc 0 (R.exitTime q), Real.exp (max C 0 * L) * max B 0 := by
        refine setIntegral_mono_on hint_prod.norm
          (integrableOn_const (C := Real.exp (max C 0 * L) * max B 0) measure_Ioc_lt_top.ne)
          measurableSet_Ioc fun s hs ↦ ?_
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul
          (exp_neg_geodesicOpticalDepth_le_exp_mul hR.isBoundaryGeodesicRayBundle hatten hC0 hC'
            hq (hL q hq) (Ioc_subset_Icc_self hs))
          ((hS_bdd (R.geodesic q s)).trans (le_max_left B 0))
          (norm_nonneg _) (Real.exp_pos _).le
    _ = R.exitTime q * (Real.exp (max C 0 * L) * max B 0) := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hpos.le, smul_eq_mul]
    _ ≤ L * Real.exp (max C 0 * L) * max B 0 := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (hL q hq) (mul_nonneg (Real.exp_pos _).le hB0)

/-- **Two-sided weighted Santaló `L^1` sandwich for nonnegative bounded measurable sources.**
If `|atten z| ≤ C` on `R.domain.unitSphereSet I` (`0 ≤ C`) and `R.exitTime q ≤ L` on
`R.activeInwardSet`, then for every bounded measurable source `S : M → ℝ` with `0 ≤ S x`,
the ray integral `∫_Θ (I_atten S) dμ_in` lies between `exp(-C * L)` and `exp(C * L)` times
`|S^{d-1}| * ∫_M S dμ_M`. -/
theorem santalo_l1_sandwich_of_nonneg {R : GeodesicRayBundle I M Θ}
    (hR : IsSantaloRayBundle R) {atten : TangentBundle I M → ℝ}
    (hatten : ContinuousOn atten (R.domain.unitSphereSet I))
    {C L : ℝ} (hC0 : 0 ≤ C) (hC : ∀ z ∈ R.domain.unitSphereSet I, |atten z| ≤ C)
    (hL : ∀ q ∈ R.activeInwardSet, R.exitTime q ≤ L)
    {S : M → ℝ} (hS_meas : Measurable S) {B : ℝ} (hS_bdd : ∀ x, ‖S x‖ ≤ B)
    (hS_nonneg : ∀ x, 0 ≤ S x) :
    Real.exp (-C * L) * (unitSphereSurfaceMeasure (Module.finrank ℝ E)).toReal *
        (∫ x, S x ∂R.baseMeasure) ≤
      ∫ q, attenuatedXRayTransform I R atten S q ∂R.inwardMeasure ∧
    (∫ q, attenuatedXRayTransform I R atten S q ∂R.inwardMeasure) ≤
      Real.exp (C * L) * (unitSphereSurfaceMeasure (Module.finrank ℝ E)).toReal *
        (∫ x, S x ∂R.baseMeasure) := by
  have hint_xray := integrable_attenuatedXRayTransform_of_bdd hR hatten hS_meas hS_bdd
  have h0_cont : ContinuousOn (0 : TangentBundle I M → ℝ) (R.domain.unitSphereSet I) :=
    continuousOn_const
  have hint_unatten := integrable_attenuatedXRayTransform_of_bdd hR h0_cont hS_meas hS_bdd
  have hunatten_eq : attenuatedXRayTransform I R (0 : TangentBundle I M → ℝ) S =
      fun q : Θ ↦ ∫ s in Ioc 0 (R.exitTime q), S (R.geodesic q s) := by
    ext q
    simp
  rw [hunatten_eq] at hint_unatten
  have hsantalo := hR.santalo_scalar_integral hS_meas hS_bdd
  have hae_bounds : ∀ᵐ q ∂R.inwardMeasure,
      Real.exp (-C * L) * (∫ s in Ioc 0 (R.exitTime q), S (R.geodesic q s)) ≤
        attenuatedXRayTransform I R atten S q ∧
      attenuatedXRayTransform I R atten S q ≤
        Real.exp (C * L) * (∫ s in Ioc 0 (R.exitTime q), S (R.geodesic q s)) := by
    filter_upwards [ae_iff.mpr hR.inwardMeasure_compl_activeInwardSet] with q hq
    obtain ⟨hint_S, hint_prod⟩ := integrableOn_weighted_chord_of_bdd
      hR.isBoundaryGeodesicRayBundle hatten hC0 hC hq (hL q hq) hS_meas hS_bdd
    rw [attenuatedXRayTransform_apply, ← integral_const_mul, ← integral_const_mul]
    refine ⟨setIntegral_mono_on (hint_S.const_mul _) hint_prod measurableSet_Ioc fun s hs ↦
        mul_le_mul_of_nonneg_right
          (exp_neg_mul_le_exp_neg_geodesicOpticalDepth hR.isBoundaryGeodesicRayBundle hatten hC0
            hC hq (hL q hq) (Ioc_subset_Icc_self hs))
          (hS_nonneg _),
      setIntegral_mono_on hint_prod (hint_S.const_mul _) measurableSet_Ioc fun s hs ↦
        mul_le_mul_of_nonneg_right
          (exp_neg_geodesicOpticalDepth_le_exp_mul hR.isBoundaryGeodesicRayBundle hatten hC0 hC
            hq (hL q hq) (Ioc_subset_Icc_self hs))
          (hS_nonneg _)⟩
  refine ⟨?_, ?_⟩
  · have hlow := integral_mono_ae (hint_unatten.const_mul (Real.exp (-C * L))) hint_xray
      (hae_bounds.mono fun _ h ↦ h.1)
    rwa [integral_const_mul, hsantalo, ← mul_assoc] at hlow
  · have hhigh := integral_mono_ae hint_xray (hint_unatten.const_mul (Real.exp (C * L)))
      (hae_bounds.mono fun _ h ↦ h.2)
    rwa [integral_const_mul, hsantalo, ← mul_assoc] at hhigh

/-- **Global `L^1 → L^1` continuity bound for the attenuated geodesic X-ray transform.** -/
theorem integral_abs_attenuatedXRayTransform_le {R : GeodesicRayBundle I M Θ}
    (hR : IsSantaloRayBundle R) {atten : TangentBundle I M → ℝ}
    (hatten : ContinuousOn atten (R.domain.unitSphereSet I))
    {C L : ℝ} (hC0 : 0 ≤ C) (hC : ∀ z ∈ R.domain.unitSphereSet I, |atten z| ≤ C)
    (hL : ∀ q ∈ R.activeInwardSet, R.exitTime q ≤ L)
    {S : M → ℝ} (hS_meas : Measurable S) {B : ℝ} (hS_bdd : ∀ x, ‖S x‖ ≤ B) :
    (∫ q, |attenuatedXRayTransform I R atten S q| ∂R.inwardMeasure) ≤
      Real.exp (C * L) * (unitSphereSurfaceMeasure (Module.finrank ℝ E)).toReal *
        ∫ x, |S x| ∂R.baseMeasure := by
  have hint_S := integrable_attenuatedXRayTransform_of_bdd hR hatten hS_meas hS_bdd
  have habs_meas : Measurable (fun x : M ↦ |S x|) := continuous_abs.measurable.comp hS_meas
  have habs_bdd : ∀ x : M, ‖|S x|‖ ≤ B := fun x ↦ by
    simpa only [Real.norm_eq_abs, abs_abs] using hS_bdd x
  have hint_abs := integrable_attenuatedXRayTransform_of_bdd hR hatten habs_meas habs_bdd
  have htri : ∀ q : Θ,
      |attenuatedXRayTransform I R atten S q| ≤
        attenuatedXRayTransform I R atten (fun x ↦ |S x|) q := by
    intro q
    rw [attenuatedXRayTransform_apply, attenuatedXRayTransform_apply, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
  have hmono : (∫ q, |attenuatedXRayTransform I R atten S q| ∂R.inwardMeasure) ≤
      ∫ q, attenuatedXRayTransform I R atten (fun x ↦ |S x|) q ∂R.inwardMeasure :=
    integral_mono hint_S.norm hint_abs htri
  exact hmono.trans
    (santalo_l1_sandwich_of_nonneg hR hatten hC0 hC hL habs_meas habs_bdd (fun _ ↦ abs_nonneg _)).2

private lemma sq_setIntegral_Ioc_le {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hg : IntegrableOn g (Ioc 0 T) volume) (hg2 : IntegrableOn (fun s ↦ g s ^ 2) (Ioc 0 T) volume) :
    (∫ s in Ioc 0 T, g s) ^ 2 ≤ T * ∫ s in Ioc 0 T, g s ^ 2 := by
  let m : ℝ := T⁻¹ * ∫ s in Ioc 0 T, g s
  have hm_const : IntegrableOn (fun _ : ℝ ↦ m ^ 2) (Ioc 0 T) volume :=
    integrableOn_const measure_Ioc_lt_top.ne
  have h_lin : IntegrableOn (fun s ↦ 2 * m * g s) (Ioc 0 T) volume := hg.const_mul (2 * m)
  have hnonneg : 0 ≤ ∫ s in Ioc 0 T, (g s - m) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  have hsplit : (∫ s in Ioc 0 T, (g s - m) ^ 2) =
      (∫ s in Ioc 0 T, g s ^ 2) - 2 * m * (∫ s in Ioc 0 T, g s) + T * m ^ 2 := by
    have hfun : (fun s : ℝ ↦ (g s - m) ^ 2) =
        fun s ↦ (g s ^ 2 - 2 * m * g s) + m ^ 2 := by ext s; ring
    have hadd := integral_add (μ := volume.restrict (Ioc 0 T))
      (Integrable.sub hg2 h_lin) hm_const
    have hsub := integral_sub (μ := volume.restrict (Ioc 0 T)) hg2 h_lin
    rw [hfun]
    exact hadd.trans (by
      dsimp only [Pi.sub_apply]
      rw [hsub, integral_const_mul, setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal hT.le, smul_eq_mul])
  rw [hsplit] at hnonneg
  have hcalc : (∫ s in Ioc 0 T, g s ^ 2) - 2 * m * (∫ s in Ioc 0 T, g s) + T * m ^ 2 =
      (∫ s in Ioc 0 T, g s ^ 2) - T⁻¹ * (∫ s in Ioc 0 T, g s) ^ 2 := by
    dsimp [m]
    field_simp [hT.ne']
    ring
  rw [hcalc] at hnonneg
  have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.mp hnonneg) hT.le
  rwa [← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul] at hmul

/-- **Global Cauchy–Schwarz `L^2 → L^2` continuity bound for `attenuatedXRayTransform`.** -/
theorem integral_sq_attenuatedXRayTransform_le {R : GeodesicRayBundle I M Θ}
    (hR : IsSantaloRayBundle R) {atten : TangentBundle I M → ℝ}
    (hatten : ContinuousOn atten (R.domain.unitSphereSet I))
    {C L : ℝ} (hC0 : 0 ≤ C) (hL0 : 0 ≤ L) (hC : ∀ z ∈ R.domain.unitSphereSet I, |atten z| ≤ C)
    (hL : ∀ q ∈ R.activeInwardSet, R.exitTime q ≤ L)
    {S : M → ℝ} (hS_meas : Measurable S) {B : ℝ} (hS_bdd : ∀ x, ‖S x‖ ≤ B) :
    (∫ q, |attenuatedXRayTransform I R atten S q| ^ 2 ∂R.inwardMeasure) ≤
      L * Real.exp (2 * C * L) * (unitSphereSurfaceMeasure (Module.finrank ℝ E)).toReal *
        ∫ x, |S x| ^ 2 ∂R.baseMeasure := by
  let _ := hR.isFiniteMeasure_inwardMeasure
  let B0 := max B 0
  have habs_meas : Measurable (fun x : M ↦ |S x|) := continuous_abs.measurable.comp hS_meas
  have habs_bdd : ∀ x : M, ‖|S x|‖ ≤ B0 := fun x ↦ by
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact (Real.norm_eq_abs _ ▸ hS_bdd x).trans (le_max_left B 0)
  have hsq_meas : Measurable (fun x : M ↦ |S x| ^ 2) :=
    (continuous_abs.pow 2).measurable.comp hS_meas
  have hsq_bdd : ∀ x : M, ‖|S x| ^ 2‖ ≤ B0 ^ 2 := fun x ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((Real.norm_eq_abs _ ▸ hS_bdd x).trans (le_max_left B 0)) 2
  have h0_cont : ContinuousOn (0 : TangentBundle I M → ℝ) (R.domain.unitSphereSet I) :=
    continuousOn_const
  have hint_unatten_sq := integrable_attenuatedXRayTransform_of_bdd hR h0_cont hsq_meas hsq_bdd
  have hunatten_sq_eq : attenuatedXRayTransform I R (0 : TangentBundle I M → ℝ)
      (fun x ↦ |S x| ^ 2) =
      fun q : Θ ↦ ∫ s in Ioc 0 (R.exitTime q), |S (R.geodesic q s)| ^ 2 := by
    ext q
    simp
  rw [hunatten_sq_eq] at hint_unatten_sq
  have hatten2 : ContinuousOn (fun z ↦ 2 * atten z) (R.domain.unitSphereSet I) :=
    continuousOn_const.mul hatten
  have hC2_0 : 0 ≤ 2 * C := mul_nonneg zero_le_two hC0
  have hC2 : ∀ z ∈ R.domain.unitSphereSet I, |2 * atten z| ≤ 2 * C := fun z hz ↦ by
    rw [abs_mul, abs_of_nonneg zero_le_two]
    exact mul_le_mul_of_nonneg_left (hC z hz) zero_le_two
  have hae_sq_le : ∀ᵐ q ∂R.inwardMeasure,
      |attenuatedXRayTransform I R atten S q| ^ 2 ≤
        L * Real.exp (2 * C * L) * ∫ s in Ioc 0 (R.exitTime q), |S (R.geodesic q s)| ^ 2 := by
    filter_upwards [ae_iff.mpr hR.inwardMeasure_compl_activeInwardSet] with q hq
    have hT_pos : 0 < R.exitTime q := (hR.isBoundaryGeodesicRayBundle.active_spec hq).1
    let g : ℝ → ℝ := fun s ↦
      Real.exp (-geodesicOpticalDepth I R atten q s) * |S (R.geodesic q s)|
    have hg_int : IntegrableOn g (Ioc 0 (R.exitTime q)) volume :=
      (integrableOn_weighted_chord_of_bdd hR.isBoundaryGeodesicRayBundle hatten hC0 hC hq
        (hL q hq) habs_meas habs_bdd).2
    obtain ⟨hint_sqS, hprod2⟩ := integrableOn_weighted_chord_of_bdd
      hR.isBoundaryGeodesicRayBundle hatten2 hC2_0 hC2 hq (hL q hq) hsq_meas hsq_bdd
    have hg2_int : IntegrableOn (fun s ↦ g s ^ 2) (Ioc 0 (R.exitTime q)) volume := by
      refine hprod2.congr_fun (fun s _ ↦ ?_) measurableSet_Ioc
      dsimp only [g]
      have hopt2 : geodesicOpticalDepth I R (fun z ↦ 2 * atten z) q s =
          2 * geodesicOpticalDepth I R atten q s := by
        rw [geodesicOpticalDepth_apply, geodesicOpticalDepth_apply]
        exact integral_const_mul 2 _
      rw [hopt2, mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
      ring_nf
    have htri : |attenuatedXRayTransform I R atten S q| ≤ ∫ s in Ioc 0 (R.exitTime q), g s := by
      rw [attenuatedXRayTransform_apply, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    calc
      |attenuatedXRayTransform I R atten S q| ^ 2
        ≤ (∫ s in Ioc 0 (R.exitTime q), g s) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) htri 2
      _ ≤ R.exitTime q * ∫ s in Ioc 0 (R.exitTime q), g s ^ 2 :=
          sq_setIntegral_Ioc_le hT_pos hg_int hg2_int
      _ ≤ L * ∫ s in Ioc 0 (R.exitTime q), g s ^ 2 :=
          mul_le_mul_of_nonneg_right (hL q hq)
            (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _)
      _ ≤ L * (Real.exp (2 * C * L) * ∫ s in Ioc 0 (R.exitTime q), |S (R.geodesic q s)| ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hL0
          rw [← integral_const_mul]
          refine setIntegral_mono_on hg2_int (hint_sqS.const_mul _) measurableSet_Ioc fun s hs ↦ ?_
          dsimp only [g]
          rw [mul_pow]
          have hexp := exp_neg_geodesicOpticalDepth_le_exp_mul hR.isBoundaryGeodesicRayBundle
            hatten hC0 hC hq (hL q hq) (Ioc_subset_Icc_self hs)
          have hexp2 : Real.exp (-geodesicOpticalDepth I R atten q s) ^ 2 ≤
              Real.exp (2 * C * L) := by
            calc Real.exp (-geodesicOpticalDepth I R atten q s) ^ 2
                ≤ Real.exp (C * L) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hexp 2
              _ = Real.exp ((2 : ℕ) * (C * L)) := (Real.exp_nat_mul (C * L) 2).symm
              _ = Real.exp (2 * C * L) := by rw [Nat.cast_ofNat, mul_assoc]
          exact mul_le_mul_of_nonneg_right hexp2 (sq_nonneg _)
      _ = L * Real.exp (2 * C * L) * ∫ s in Ioc 0 (R.exitTime q), |S (R.geodesic q s)| ^ 2 := by
          ring
  have hint_lhs : Integrable (fun q ↦ |attenuatedXRayTransform I R atten S q| ^ 2)
      R.inwardMeasure := by
    have hasm := ((continuous_abs.pow 2).comp_aestronglyMeasurable
      (aestronglyMeasurable_attenuatedXRayTransform_of_measurable hR hatten hS_meas))
    refine Integrable.mono' (hint_unatten_sq.const_mul (L * Real.exp (2 * C * L))) hasm ?_
    filter_upwards [hae_sq_le] with q hq
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hq
  have hmono := integral_mono_ae hint_lhs (hint_unatten_sq.const_mul (L * Real.exp (2 * C * L)))
    hae_sq_le
  rwa [integral_const_mul, hR.santalo_scalar_integral hsq_meas hsq_bdd, ← mul_assoc] at hmono

/-- **Unconditional sign-definite `L^∞` uniqueness on arbitrary Santaló geodesic ray bundles.**
Without assuming absence of conjugate points or global strictly convex foliations, if
`S ∈ L^∞(R.baseMeasure)` satisfies `0 ≤ᵐ[R.baseMeasure] S` and
`attenuatedXRayTransform I R atten S =ᵐ[R.inwardMeasure] 0`, then `S =ᵐ[R.baseMeasure] 0`. -/
theorem IsSantaloRayBundle.ae_eq_zero_of_nonneg_of_attenuatedXRayTransform_ae_eq_zero
    {R : GeodesicRayBundle I M Θ} (hR : IsSantaloRayBundle R)
    {atten : TangentBundle I M → ℝ} (hatten : ContinuousOn atten (R.domain.unitSphereSet I))
    {S : M → ℝ} (hS : MemLp S ⊤ R.baseMeasure) (hS_nonneg : 0 ≤ᵐ[R.baseMeasure] S)
    (hker : attenuatedXRayTransform I R atten S =ᵐ[R.inwardMeasure] 0) :
    S =ᵐ[R.baseMeasure] 0 := by
  obtain ⟨S₁, B, hS₁_meas, hS₁_bdd, hS₁_ae, _, hxray_eq⟩ :=
    hR.exists_bounded_measurable_ae_eq_of_memLp_top atten hS
  let S_pos : M → ℝ := fun x ↦ max (S₁ x) 0
  let S_neg : M → ℝ := fun x ↦ max (-S₁ x) 0
  have hSpos_meas : Measurable S_pos := hS₁_meas.max measurable_const
  have hSneg_meas : Measurable S_neg := hS₁_meas.neg.max measurable_const
  have hSpos_nonneg : ∀ x, 0 ≤ S_pos x := fun _ ↦ le_max_right _ _
  have hSneg_nonneg : ∀ x, 0 ≤ S_neg x := fun _ ↦ le_max_right _ _
  have hSpos_bdd : ∀ x, ‖S_pos x‖ ≤ max B 0 := fun x ↦ by
    rw [Real.norm_of_nonneg (hSpos_nonneg x)]
    exact max_le_max ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hS₁_bdd x)) le_rfl
  have hSneg_bdd : ∀ x, ‖S_neg x‖ ≤ max B 0 := fun x ↦ by
    rw [Real.norm_of_nonneg (hSneg_nonneg x)]
    exact max_le_max ((neg_le_abs _).trans (Real.norm_eq_abs _ ▸ hS₁_bdd x)) le_rfl
  have hSpos_ae : S =ᵐ[R.baseMeasure] S_pos := by
    filter_upwards [hS₁_ae, hS_nonneg] with x hx1 hx0
    exact hx1.trans (max_eq_left (hx1 ▸ hx0)).symm
  have hSneg_ae : S_neg =ᵐ[R.baseMeasure] 0 := by
    filter_upwards [hS₁_ae, hS_nonneg] with x hx1 hx0
    exact max_eq_right (neg_nonpos.mpr (hx1 ▸ hx0))
  have hsplit : S_pos = fun x ↦ 1 * S₁ x + 1 * S_neg x := by
    ext x
    dsimp only [S_pos, S_neg]
    rcases le_total 0 (S₁ x) with h | h <;> simp [h]
  have hxray_eq_pos :
      attenuatedXRayTransform I R atten S_pos =ᵐ[R.inwardMeasure]
        attenuatedXRayTransform I R atten S_neg := by
    filter_upwards [ae_iff.mpr hR.inwardMeasure_compl_activeInwardSet,
      hxray_eq.trans hker] with q hq hq0
    rw [hsplit, attenuatedXRayTransform_linear_of_active hR.isBoundaryGeodesicRayBundle hatten
      hS₁_meas hSneg_meas hS₁_bdd hSneg_bdd 1 1 hq]
    change attenuatedXRayTransform I R atten S₁ q = 0 at hq0
    linarith
  obtain ⟨C_raw, hC_raw⟩ :=
    (isCompact_unitSphereSet I hR.isStrictConvexBoundaryDomain.isCompact_closureSet)
      |>.exists_bound_of_continuousOn hatten
  let C := max C_raw 0
  have hC0 : 0 ≤ C := le_max_right C_raw 0
  have hC : ∀ z ∈ R.domain.unitSphereSet I, |atten z| ≤ C :=
    fun z hz ↦ (Real.norm_eq_abs _ ▸ hC_raw z hz).trans (le_max_left C_raw 0)
  obtain ⟨L, _, hL⟩ := IsSantaloRayBundle.exists_exitTime_le hR
  have hlow := (santalo_l1_sandwich_of_nonneg hR hatten hC0 hC hL hSpos_meas hSpos_bdd
    hSpos_nonneg).1
  have hhigh := (santalo_l1_sandwich_of_nonneg hR hatten hC0 hC hL hSneg_meas hSneg_bdd
    hSneg_nonneg).2
  rw [integral_congr_ae hxray_eq_pos] at hlow
  rw [integral_eq_zero_of_ae hSneg_ae, mul_zero] at hhigh
  have hsurf_pos : 0 < (unitSphereSurfaceMeasure (Module.finrank ℝ E)).toReal :=
    unitSphereSurfaceMeasure_toReal_pos
      (Nat.one_le_of_lt hR.isStrictConvexBoundaryDomain.two_le_finrank)
  have hcoef_pos :
      0 < Real.exp (-C * L) * (unitSphereSurfaceMeasure (Module.finrank ℝ E)).toReal :=
    mul_pos (Real.exp_pos _) hsurf_pos
  have hint_zero : ∫ x, S_pos x ∂R.baseMeasure = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right (hlow.trans hhigh) hcoef_pos)
      (integral_nonneg hSpos_nonneg)
  have hSpos_ae_zero : S_pos =ᵐ[R.baseMeasure] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hSpos_nonneg)
      (integrable_baseMeasure_of_bdd hR hSpos_meas hSpos_bdd)).mp hint_zero
  exact hSpos_ae.trans hSpos_ae_zero

/-- **Unconditional order-comparison `L^∞` uniqueness on arbitrary Santaló ray bundles.**
If `S₁, S₂ ∈ L^∞(R.baseMeasure)` satisfy `S₁ ≤ᵐ[R.baseMeasure] S₂` and
`attenuatedXRayTransform I R atten S₁ =ᵐ[R.inwardMeasure] attenuatedXRayTransform I R atten S₂`,
then `S₁ =ᵐ[R.baseMeasure] S₂`. -/
theorem IsSantaloRayBundle.ae_eq_of_ae_le_of_attenuatedXRayTransform_ae_eq
    {R : GeodesicRayBundle I M Θ} (hR : IsSantaloRayBundle R)
    {atten : TangentBundle I M → ℝ} (hatten : ContinuousOn atten (R.domain.unitSphereSet I))
    {S₁ S₂ : M → ℝ} (hS₁ : MemLp S₁ ⊤ R.baseMeasure) (hS₂ : MemLp S₂ ⊤ R.baseMeasure)
    (hle : S₁ ≤ᵐ[R.baseMeasure] S₂)
    (heq : attenuatedXRayTransform I R atten S₁ =ᵐ[R.inwardMeasure]
      attenuatedXRayTransform I R atten S₂) :
    S₁ =ᵐ[R.baseMeasure] S₂ := by
  have hdiff_nonneg : 0 ≤ᵐ[R.baseMeasure] (S₂ - S₁) := by
    filter_upwards [hle] with x hx
    exact sub_nonneg.mpr hx
  have hlin := hR.attenuatedXRayTransform_linear_ae hatten hS₂ hS₁ 1 (-1)
  have hsub : (1 : ℝ) • S₂ + (-1 : ℝ) • S₁ = S₂ - S₁ := by
    ext x
    simp [sub_eq_add_neg]
  rw [hsub] at hlin
  have hker : attenuatedXRayTransform I R atten (S₂ - S₁) =ᵐ[R.inwardMeasure] 0 := by
    refine hlin.trans ?_
    filter_upwards [heq] with q hq
    change (1 : ℝ) * attenuatedXRayTransform I R atten S₂ q +
      (-1 : ℝ) * attenuatedXRayTransform I R atten S₁ q = 0
    linarith
  filter_upwards [IsSantaloRayBundle.ae_eq_zero_of_nonneg_of_attenuatedXRayTransform_ae_eq_zero
    hR hatten (hS₂.sub hS₁) hdiff_nonneg hker] with x hx
  exact (sub_eq_zero.mp hx).symm

/-- **Pointwise vanishing on `R.domain.closureSet` for continuous nonnegative sources.** -/
theorem IsSantaloRayBundle.eqOn_closureSet_of_nonneg_of_continuousOn
    {R : GeodesicRayBundle I M Θ} (hR : IsSantaloRayBundle R)
    {atten : TangentBundle I M → ℝ} (hatten : ContinuousOn atten (R.domain.unitSphereSet I))
    {S : M → ℝ} (hS : ContinuousOn S R.domain.closureSet)
    (hS_nonneg : ∀ x ∈ R.domain.interiorSet, 0 ≤ S x)
    (hker : attenuatedXRayTransform I R atten S =ᵐ[R.inwardMeasure] 0) :
    EqOn S 0 R.domain.closureSet := by
  have hae_int : ∀ᵐ x ∂R.baseMeasure, x ∈ R.domain.interiorSet :=
    ae_iff.mpr hR.baseMeasure_compl_interiorSet
  have hae_cl : ∀ᵐ x ∂R.baseMeasure, x ∈ R.domain.closureSet :=
    hae_int.mono fun _ hx ↦ R.domain.interiorSet_subset_closureSet hx
  have hasm : AEStronglyMeasurable S R.baseMeasure :=
    Measure.restrict_eq_self_of_ae_mem hae_cl ▸
      hS.aestronglyMeasurable isClosed_closure.measurableSet
  obtain ⟨B, hB⟩ :=
    hR.isStrictConvexBoundaryDomain.isCompact_closureSet.exists_bound_of_continuousOn hS
  have hmemLp : MemLp S ⊤ R.baseMeasure :=
    memLp_top_of_bound hasm B (hae_cl.mono fun x hx ↦ hB x hx)
  have hae_nonneg : 0 ≤ᵐ[R.baseMeasure] S := hae_int.mono fun x hx ↦ hS_nonneg x hx
  have hae_zero :=
    IsSantaloRayBundle.ae_eq_zero_of_nonneg_of_attenuatedXRayTransform_ae_eq_zero hR hatten
      hmemLp hae_nonneg hker
  exact (eqOn_interiorSet_of_ae_eq_zero hR (hS.mono R.domain.interiorSet_subset_closureSet)
    hae_zero).of_subset_closure hS continuousOn_const R.domain.interiorSet_subset_closureSet
    subset_rfl

end WeightedSantaloEstimates

/-! ### Non-Vacuity Witness on the Euclidean Plane -/

section Witnesses

/-- Concrete active witness on `EuclideanSpace ℝ (Fin 2)` for the optical-depth and exponential
weight sandwich: a diametral straight-line ray across `B(0, 1)` with exit time `2` satisfies
`IsNonTrappingDomain` and `exp(-2) ≤ exp(-Φ_1(0, 1)) = exp(-1) ≤ exp(2)`. -/
theorem exists_weighted_opticalDepth_bounds_witness_euclidean2 :
    let V := EuclideanSpace ℝ (Fin 2)
    let e₀ : V := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let D := euclideanBallDomain (0 : V) 1
    let R : GeodesicRayBundle 𝓘(ℝ, V) V V :=
      ⟨D, (volume : Measure V).restrict D.interiorSet, Measure.dirac (0 : V),
        fun _ ↦ ⟨-e₀, (NormedSpace.fromTangentSpace (-e₀)).symm e₀⟩,
        fun q t ↦ if q = 0 then -e₀ + t • e₀ else 0, fun q ↦ if q = 0 then 2 else 0⟩
    IsNonTrappingDomain 𝓘(ℝ, V) R.domain ∧ (0 : V) ∈ R.activeInwardSet ∧
    geodesicOpticalDepth 𝓘(ℝ, V) R (fun _ ↦ (1 : ℝ)) 0 1 = 1 ∧
    Real.exp (-(1 : ℝ) * 2) ≤ Real.exp (-geodesicOpticalDepth 𝓘(ℝ, V) R (fun _ ↦ (1 : ℝ)) 0 1) ∧
    Real.exp (-geodesicOpticalDepth 𝓘(ℝ, V) R (fun _ ↦ (1 : ℝ)) 0 1) ≤ Real.exp ((1 : ℝ) * 2) ∧
    Real.exp (-geodesicOpticalDepth 𝓘(ℝ, V) R (fun _ ↦ (1 : ℝ)) 0 1) ≠
      Real.exp ((1 : ℝ) * 2) := by
  intro V e₀ D R
  have hnt := (isStrictConvexBoundaryDomain_euclideanBallDomain (by simp [V]) (0 : V) zero_lt_one)
    |>.isNonTrappingDomain_euclidean
  have hopt : geodesicOpticalDepth 𝓘(ℝ, V) R (fun _ ↦ (1 : ℝ)) 0 1 = 1 := by
    rw [geodesicOpticalDepth_apply, setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.ofReal_one, ENNReal.toReal_one, smul_eq_mul, mul_one]
  refine ⟨hnt, by simp [R, GeodesicRayBundle.mem_activeInwardSet_iff], hopt, ?_, ?_, ?_⟩
  · rw [hopt]; exact Real.exp_le_exp.mpr (by norm_num)
  · rw [hopt]; exact Real.exp_le_exp.mpr (by norm_num)
  · rw [hopt]; exact (Real.exp_strictMono (by norm_num : (-1 : ℝ) < (1 : ℝ) * 2)).ne

end Witnesses

end TauCeti.Manifold
