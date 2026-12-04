module

public import PaperLib.Geometry.Integral.GeodesicXRayTransform.Santalo

import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Attenuated Geodesic X-Ray Operators, Smooth Attenuations, and $L^\infty$ Uniqueness

Attenuated geodesic X-ray transforms and $L^\infty$ uniqueness on Santaló geodesic ray bundles:
1. Isotropic scalar lifts
   `PaperLib.Geometry.Integral.GeodesicXRayTransform.isotropicAttenuation`, optical depth
   `PaperLib.Geometry.Integral.GeodesicXRayTransform.geodesicOpticalDepth`, and the attenuated
   geodesic X-ray transform
   `PaperLib.Geometry.Integral.GeodesicXRayTransform.attenuatedXRayTransform`.
2. Smooth unit-sphere attenuations
   `PaperLib.Geometry.Integral.GeodesicXRayTransform.IsSmoothSphereAttenuation` and their
   algebraic closure under constants, addition, negation, real and power-law `(m - 1)` scalar
   multiples, and isotropic lifts, together with restriction congruence on `unitSphereSet` and
   raywise / `inwardMeasure`-almost-everywhere linearity.
3. Microlocal kernel smoothness
   `PaperLib.Geometry.Integral.GeodesicXRayTransform.HasSmoothAttenuatedXRayKernel`, $L^\infty$
   injectivity `PaperLib.Geometry.Integral.GeodesicXRayTransform.IsAttenuatedXRayInjective`,
   difference uniqueness, pointwise vanishing of continuous sources on `closureSet`, and planar
   positive/negative smoothness witnesses.

## Main declarations

All declarations below live in `namespace PaperLib.Geometry.Integral.GeodesicXRayTransform`:

* `isotropicAttenuation`, `geodesicOpticalDepth`, `attenuatedXRayTransform`,
  `IsSmoothSphereAttenuation`, `integrableOn_chord_of_continuousOn_unitSphere`,
  `continuousOn_geodesicOpticalDepth_of_active`, `attenuatedXRayTransform_linear_of_active`,
  `IsSantaloRayBundle.exists_bounded_measurable_ae_eq_of_memLp_top`,
  `IsSantaloRayBundle.attenuatedXRayTransform_linear_ae`
* `HasSmoothAttenuatedXRayKernel`, `IsAttenuatedXRayInjective`,
  `IsAttenuatedXRayInjective.hasSmoothAttenuatedXRayKernel`,
  `IsAttenuatedXRayInjective.ae_eq_of_sub_eq_zero`, `IsAttenuatedXRayInjective.ae_eq_of_ae_eq`,
  `eqOn_interiorSet_of_ae_eq_zero`, `IsAttenuatedXRayInjective.eqOn_closureSet_of_continuousOn`
* `exists_isSmoothSphereAttenuation_and_not_euclidean2`

## References

* V. A. Sharafutdinov, *Integral Geometry of Tensor Fields*, De Gruyter, 1994.
* F. Natterer, *The Mathematics of Computerized Tomography*, SIAM, 2001.
* G. P. Paternain, M. Salo, and G. Uhlmann, *Tensor tomography on surfaces*,
  Invent. Math. **193** (2013), 229–247.
* M. Salo and G. Uhlmann, *The attenuated ray transform on simple surfaces*,
  J. Differential Geom. **88** (2011), 161–187.
* G. Uhlmann and A. Vasy, *The inverse problem for the local geodesic ray transform*,
  Invent. Math. **205** (2016), 83–120.
-/

public noncomputable section

open Bundle CovariantDerivative MeasureTheory Metric Set TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace PaperLib.Geometry.Integral.GeodesicXRayTransform

/-! ### Attenuated Geodesic X-Ray Transform, Smooth Attenuations, Linearity, and Uniqueness -/

section IsotropicAttenuation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The **isotropic phase-space attenuation** lifted from a scalar base function `a : M → ℝ`. -/
@[expose] def isotropicAttenuation (a : M → ℝ) (z : TangentBundle I M) : ℝ :=
  a z.proj

/-- Evaluation formula for `isotropicAttenuation`. -/
@[simp, grind =]
theorem isotropicAttenuation_apply (a : M → ℝ) (z : TangentBundle I M) :
    isotropicAttenuation I a z = a z.proj := rfl

end IsotropicAttenuation

section Operators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M]
  {Θ : Type*} [MeasurableSpace Θ]

/-- The **optical depth** `Φ_atten(q, s) = ∫_{r ∈ (0, s]} atten(γ_q(r), γ̇_q(r)) dr`. -/
@[expose] def geodesicOpticalDepth (R : GeodesicRayBundle I M Θ)
    (atten : TangentBundle I M → ℝ) (q : Θ) (s : ℝ) : ℝ :=
  ∫ r in Ioc 0 s, atten ⟨R.geodesic q r, curveVelocity I (R.geodesic q) r⟩

/-- Evaluation formula for `geodesicOpticalDepth`. -/
@[simp, grind =]
theorem geodesicOpticalDepth_apply (R : GeodesicRayBundle I M Θ)
    (atten : TangentBundle I M → ℝ) (q : Θ) (s : ℝ) :
    geodesicOpticalDepth I R atten q s =
      ∫ r in Ioc 0 s, atten ⟨R.geodesic q r, curveVelocity I (R.geodesic q) r⟩ := rfl

/-- Zero attenuation produces zero optical depth along every ray and parameter. -/
theorem geodesicOpticalDepth_zero (R : GeodesicRayBundle I M Θ) (q : Θ) (s : ℝ) :
    geodesicOpticalDepth I R 0 q s = 0 := by
  simp

/-- The **attenuated geodesic X-ray transform**
`(I_atten S)(q) = ∫_{s ∈ (0, τ(q)]} exp(-Φ_atten(q, s)) S(γ_q(s)) ds`. -/
@[expose] def attenuatedXRayTransform (R : GeodesicRayBundle I M Θ)
    (atten : TangentBundle I M → ℝ) (S : M → ℝ) (q : Θ) : ℝ :=
  ∫ s in Ioc 0 (R.exitTime q),
    Real.exp (-geodesicOpticalDepth I R atten q s) * S (R.geodesic q s)

/-- Evaluation formula for `attenuatedXRayTransform`. -/
@[simp, grind =]
theorem attenuatedXRayTransform_apply (R : GeodesicRayBundle I M Θ)
    (atten : TangentBundle I M → ℝ) (S : M → ℝ) (q : Θ) :
    attenuatedXRayTransform I R atten S q =
      ∫ s in Ioc 0 (R.exitTime q),
        Real.exp (-geodesicOpticalDepth I R atten q s) * S (R.geodesic q s) := rfl

/-- Zero source produces zero attenuated geodesic X-ray transform along every ray. -/
theorem attenuatedXRayTransform_zero_source (R : GeodesicRayBundle I M Θ)
    (atten : TangentBundle I M → ℝ) (q : Θ) :
    attenuatedXRayTransform I R atten 0 q = 0 := by
  simp

end Operators

section SmoothAttenuation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- `atten` is a **smooth unit-sphere attenuation** when it is `C^∞` on `D.unitSphereSet I`. -/
@[expose] def IsSmoothSphereAttenuation (D : RiemannianBoundaryDomain M)
    (atten : TangentBundle I M → ℝ) : Prop :=
  ContMDiffOn I.tangent 𝓘(ℝ, ℝ) ∞ atten (D.unitSphereSet I)

/-- Definitional formula for `isSmoothSphereAttenuation`. -/
theorem isSmoothSphereAttenuation_def (D : RiemannianBoundaryDomain M)
    (atten : TangentBundle I M → ℝ) :
    IsSmoothSphereAttenuation I D atten =
      ContMDiffOn I.tangent 𝓘(ℝ, ℝ) ∞ atten (D.unitSphereSet I) := rfl

@[grind =]
theorem isSmoothSphereAttenuation_iff {D : RiemannianBoundaryDomain M}
    {atten : TangentBundle I M → ℝ} :
    IsSmoothSphereAttenuation I D atten ↔
      ContMDiffOn I.tangent 𝓘(ℝ, ℝ) ∞ atten (D.unitSphereSet I) := Iff.rfl

section AlgebraicClosure
variable {I} {D : RiemannianBoundaryDomain M}

/-- Constant functions on `TangentBundle I M` are smooth unit-sphere attenuations. -/
theorem IsSmoothSphereAttenuation.const (c : ℝ) :
    IsSmoothSphereAttenuation I D (fun _ ↦ c) := contMDiffOn_const

/-- The zero attenuation `0` is a smooth unit-sphere attenuation. -/
theorem IsSmoothSphereAttenuation.zero : IsSmoothSphereAttenuation I D 0 := contMDiffOn_const

/-- Pointwise sum of smooth unit-sphere attenuations. -/
theorem IsSmoothSphereAttenuation.add {atten₁ atten₂ : TangentBundle I M → ℝ}
    (h₁ : IsSmoothSphereAttenuation I D atten₁) (h₂ : IsSmoothSphereAttenuation I D atten₂) :
    IsSmoothSphereAttenuation I D (atten₁ + atten₂) := ContMDiffOn.add h₁ h₂

/-- Pointwise negation of a smooth unit-sphere attenuation. -/
theorem IsSmoothSphereAttenuation.neg {atten : TangentBundle I M → ℝ}
    (h : IsSmoothSphereAttenuation I D atten) : IsSmoothSphereAttenuation I D (-atten) :=
  ContMDiffOn.neg h

/-- Real scalar multiple `c * atten` of a smooth unit-sphere attenuation. -/
theorem IsSmoothSphereAttenuation.const_mul {atten : TangentBundle I M → ℝ}
    (h : IsSmoothSphereAttenuation I D atten) (c : ℝ) :
    IsSmoothSphereAttenuation I D (fun z ↦ c * atten z) := contMDiffOn_const.mul h

/-- Power-law shifted multiple `(m - 1) * σ` of a smooth unit-sphere attenuation. -/
theorem IsSmoothSphereAttenuation.sub_one_mul {σ : TangentBundle I M → ℝ}
    (h : IsSmoothSphereAttenuation I D σ) (m : ℝ) :
    IsSmoothSphereAttenuation I D (fun z ↦ (m - 1) * σ z) := h.const_mul (m - 1)

/-- Isotropic lift `isotropicAttenuation I a` of any smooth scalar function `a : M → ℝ`. -/
theorem IsSmoothSphereAttenuation.isotropicAttenuation {a : M → ℝ}
    (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a) :
    IsSmoothSphereAttenuation I D (isotropicAttenuation I a) :=
  (ha.comp (Bundle.contMDiff_proj (IB := I) (F := E) (TangentSpace I))).contMDiffOn

/-- Smooth unit-sphere attenuations are continuous on `D.unitSphereSet I`. -/
theorem IsSmoothSphereAttenuation.continuousOn {atten : TangentBundle I M → ℝ}
    (h : IsSmoothSphereAttenuation I D atten) : ContinuousOn atten (D.unitSphereSet I) :=
  ContMDiffOn.continuousOn h

end AlgebraicClosure
end SmoothAttenuation

section CongruenceAndLinearity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {Θ : Type*} [MeasurableSpace Θ]

/-- On an active ray `q`, optical depth up to `s ≤ R.exitTime q` depends only on `atten` on
`R.domain.unitSphereSet I`. -/
theorem geodesicOpticalDepth_congr_atten {R : GeodesicRayBundle I M Θ}
    (hR : IsBoundaryGeodesicRayBundle R) {atten₁ atten₂ : TangentBundle I M → ℝ}
    (hatten : EqOn atten₁ atten₂ (R.domain.unitSphereSet I))
    {q : Θ} (hq : q ∈ R.activeInwardSet) {s : ℝ} (hs : s ≤ R.exitTime q) :
    geodesicOpticalDepth I R atten₁ q s = geodesicOpticalDepth I R atten₂ q s := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := 2) one_le_two
  rw [geodesicOpticalDepth_apply, geodesicOpticalDepth_apply]
  rcases le_or_gt s 0 with hs0 | hs0
  · rw [Ioc_eq_empty (not_lt.mpr hs0), Measure.restrict_empty, integral_zero_measure,
      integral_zero_measure]
  · obtain ⟨_, _, hgeo, hint, _⟩ := hR.active_spec hq
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ hatten ⟨subset_closure
      (hint r ⟨hr.1, hr.2.trans_le hs⟩), ?_⟩
    change ‖curveVelocity I (R.geodesic q) r‖ = 1
    rw [← curveVelocityWithin_of_mem_nhds (Icc_mem_nhds hr.1 (hr.2.trans_le hs))]
    exact hgeo.norm_curveVelocityWithin (Ioo_subset_Icc_self ⟨hr.1, hr.2.trans_le hs⟩)

/-- On an active ray `q`, `attenuatedXRayTransform` depends only on `atten` on
`R.domain.unitSphereSet I`. -/
theorem attenuatedXRayTransform_congr_atten {R : GeodesicRayBundle I M Θ}
    (hR : IsBoundaryGeodesicRayBundle R) {atten₁ atten₂ : TangentBundle I M → ℝ}
    (hatten : EqOn atten₁ atten₂ (R.domain.unitSphereSet I))
    (S : M → ℝ) {q : Θ} (hq : q ∈ R.activeInwardSet) :
    attenuatedXRayTransform I R atten₁ S q = attenuatedXRayTransform I R atten₂ S q := by
  rw [attenuatedXRayTransform_apply, attenuatedXRayTransform_apply]
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
    rw [geodesicOpticalDepth_congr_atten hR hatten hq hs.2]

private lemma continuousOn_atten_curveVelocityLiftWithin {R : GeodesicRayBundle I M Θ}
    (hR : IsBoundaryGeodesicRayBundle R) {atten : TangentBundle I M → ℝ}
    (hatten : ContinuousOn atten (R.domain.unitSphereSet I))
    {q : Θ} (hq : q ∈ R.activeInwardSet) :
    ContinuousOn
      (fun r ↦ atten (curveVelocityLiftWithin I (R.geodesic q) (Icc 0 (R.exitTime q)) r))
      (Icc 0 (R.exitTime q)) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := 2) one_le_two
  obtain ⟨hpos, _, hgeo, _, _⟩ := hR.active_spec hq
  refine hatten.comp
    (ContMDiffOn.continuousOn_curveVelocityLiftWithin
      (hgeo.isGeodesicCurveOn.contMDiffOn.of_le one_le_two) (uniqueDiffOn_Icc hpos).uniqueMDiffOn)
    fun t ht ↦ ?_
  rw [curveVelocityLiftWithin_apply]
  exact ⟨hR.geodesic_mem_closureSet hq ht, hgeo.norm_curveVelocityWithin ht⟩

/-- Along an active ray `q ∈ R.activeInwardSet`, any continuous unit-sphere attenuation `atten`
evaluates to a Bochner-integrable chord integrand on `(0, s]` for every `s ∈ [0, R.exitTime q]`. -/
theorem integrableOn_chord_of_continuousOn_unitSphere {R : GeodesicRayBundle I M Θ}
    (hR : IsBoundaryGeodesicRayBundle R) {atten : TangentBundle I M → ℝ}
    (hatten : ContinuousOn atten (R.domain.unitSphereSet I))
    {q : Θ} (hq : q ∈ R.activeInwardSet) {s : ℝ} (hs : s ∈ Icc 0 (R.exitTime q)) :
    IntegrableOn (fun r ↦ atten ⟨R.geodesic q r, curveVelocity I (R.geodesic q) r⟩)
      (Ioc 0 s) volume := by
  rcases eq_or_lt_of_le hs.1 with rfl | _
  · simp
  · have hg_int : IntegrableOn
        (fun r ↦ atten (curveVelocityLiftWithin I (R.geodesic q) (Icc 0 (R.exitTime q)) r))
        (Ioo 0 s) volume :=
      ((continuousOn_atten_curveVelocityLiftWithin hR hatten hq).mono
        (Icc_subset_Icc_right hs.2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    refine (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mp ?_
    refine hg_int.congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [curveVelocityLiftWithin_apply,
      curveVelocityWithin_of_mem_nhds (Icc_mem_nhds hr.1 (hr.2.trans_le hs.2))]

/-- Along an active ray `q ∈ R.activeInwardSet`, the optical depth
`s ↦ geodesicOpticalDepth I R atten q s` of a continuous unit-sphere attenuation `atten` is
continuous on `[0, R.exitTime q]`. -/
theorem continuousOn_geodesicOpticalDepth_of_active {R : GeodesicRayBundle I M Θ}
    (hR : IsBoundaryGeodesicRayBundle R) {atten : TangentBundle I M → ℝ}
    (hatten : ContinuousOn atten (R.domain.unitSphereSet I))
    {q : Θ} (hq : q ∈ R.activeInwardSet) :
    ContinuousOn (geodesicOpticalDepth I R atten q) (Icc 0 (R.exitTime q)) := by
  obtain ⟨hpos, _, _, _, _⟩ := hR.active_spec hq
  let T := R.exitTime q
  let g : ℝ → ℝ := fun r ↦ atten (curveVelocityLiftWithin I (R.geodesic q) (Icc 0 T) r)
  have hg : ContinuousOn g (Icc 0 T) :=
    continuousOn_atten_curveVelocityLiftWithin hR hatten hq
  have hprim : ContinuousOn (fun s : ℝ ↦ ∫ r in (0 : ℝ)..s, g r) (Icc 0 T) := by
    have hp := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
      (hg.intervalIntegrable_of_Icc hpos.le) left_mem_uIcc
    rwa [uIcc_of_le hpos.le] at hp
  refine hprim.congr fun s hs ↦ ?_
  rw [geodesicOpticalDepth_apply]
  dsimp only
  rw [intervalIntegral.integral_of_le hs.1]
  rcases eq_or_lt_of_le hs.1 with rfl | _
  · simp
  · rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    dsimp [g]
    rw [curveVelocityLiftWithin_apply,
      curveVelocityWithin_of_mem_nhds (Icc_mem_nhds hr.1 (hr.2.trans_le hs.2))]

private lemma attenuatedXRayTransform_linear_of_integrableOn {R : GeodesicRayBundle I M Θ}
    (hR : IsBoundaryGeodesicRayBundle R) {atten : TangentBundle I M → ℝ}
    (hatten : ContinuousOn atten (R.domain.unitSphereSet I))
    {S₁ S₂ : M → ℝ} {q : Θ} (hq : q ∈ R.activeInwardSet)
    (hint₁ : IntegrableOn (fun s ↦ S₁ (R.geodesic q s)) (Ioc 0 (R.exitTime q)) volume)
    (hint₂ : IntegrableOn (fun s ↦ S₂ (R.geodesic q s)) (Ioc 0 (R.exitTime q)) volume)
    (c₁ c₂ : ℝ) :
    attenuatedXRayTransform I R atten (fun x ↦ c₁ * S₁ x + c₂ * S₂ x) q =
      c₁ * attenuatedXRayTransform I R atten S₁ q +
        c₂ * attenuatedXRayTransform I R atten S₂ q := by
  have hw_cont : ContinuousOn (fun s ↦ Real.exp (-geodesicOpticalDepth I R atten q s))
      (Icc 0 (R.exitTime q)) := Real.continuous_exp.comp_continuousOn
    (continuousOn_geodesicOpticalDepth_of_active hR hatten hq).neg
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
  have hw_asm :=
    (hw_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
  have hw_bound : ∀ᵐ s ∂(volume.restrict (Ioc 0 (R.exitTime q))),
      ‖Real.exp (-geodesicOpticalDepth I R atten q s)‖ ≤ B :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hB s (Ioc_subset_Icc_self hs)
  have hi₁ := Integrable.bdd_mul hint₁ hw_asm hw_bound
  have hi₂ := Integrable.bdd_mul hint₂ hw_asm hw_bound
  rw [attenuatedXRayTransform_apply, attenuatedXRayTransform_apply, attenuatedXRayTransform_apply]
  have hlin : (fun s ↦ Real.exp (-geodesicOpticalDepth I R atten q s) *
      (c₁ * S₁ (R.geodesic q s) + c₂ * S₂ (R.geodesic q s))) =
      fun s ↦ c₁ * (Real.exp (-geodesicOpticalDepth I R atten q s) * S₁ (R.geodesic q s)) +
        c₂ * (Real.exp (-geodesicOpticalDepth I R atten q s) * S₂ (R.geodesic q s)) := by
    ext s
    ring
  rw [hlin, integral_add (hi₁.const_mul c₁) (hi₂.const_mul c₂),
    integral_const_mul, integral_const_mul]

/-- **Raywise linearity of `attenuatedXRayTransform` for bounded measurable sources.** -/
theorem attenuatedXRayTransform_linear_of_active {R : GeodesicRayBundle I M Θ}
    (hR : IsBoundaryGeodesicRayBundle R) {atten : TangentBundle I M → ℝ}
    (hatten : ContinuousOn atten (R.domain.unitSphereSet I))
    {S₁ S₂ : M → ℝ} (hS₁_meas : Measurable S₁) (hS₂_meas : Measurable S₂)
    {C₁ C₂ : ℝ} (hS₁_bdd : ∀ x, ‖S₁ x‖ ≤ C₁) (hS₂_bdd : ∀ x, ‖S₂ x‖ ≤ C₂)
    (c₁ c₂ : ℝ) {q : Θ} (hq : q ∈ R.activeInwardSet) :
    attenuatedXRayTransform I R atten (fun x ↦ c₁ * S₁ x + c₂ * S₂ x) q =
      c₁ * attenuatedXRayTransform I R atten S₁ q +
        c₂ * attenuatedXRayTransform I R atten S₂ q := by
  have hmeas_s : Measurable (fun s : ℝ ↦ R.geodesic q s) :=
    hR.measurable_geodesic.comp (measurable_const.prodMk measurable_id)
  have hint₁ : IntegrableOn (fun s ↦ S₁ (R.geodesic q s)) (Ioc 0 (R.exitTime q)) volume :=
    Integrable.mono' (integrableOn_const (C := max C₁ 0) measure_Ioc_lt_top.ne)
      (hS₁_meas.comp hmeas_s).aestronglyMeasurable
      (ae_of_all _ fun s ↦ (hS₁_bdd (R.geodesic q s)).trans (le_max_left C₁ 0))
  have hint₂ : IntegrableOn (fun s ↦ S₂ (R.geodesic q s)) (Ioc 0 (R.exitTime q)) volume :=
    Integrable.mono' (integrableOn_const (C := max C₂ 0) measure_Ioc_lt_top.ne)
      (hS₂_meas.comp hmeas_s).aestronglyMeasurable
      (ae_of_all _ fun s ↦ (hS₂_bdd (R.geodesic q s)).trans (le_max_left C₂ 0))
  exact attenuatedXRayTransform_linear_of_integrableOn hR hatten hq hint₁ hint₂ c₁ c₂

end CongruenceAndLinearity

section InjectivityPredicates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M]
  {Θ : Type*} [MeasurableSpace Θ]

/-- `attenuatedXRayTransform I R atten` has **microlocal kernel smoothness** on `L^∞`. -/
@[expose] def HasSmoothAttenuatedXRayKernel (R : GeodesicRayBundle I M Θ)
    (atten : TangentBundle I M → ℝ) : Prop :=
  ∀ S : M → ℝ, MemLp S ⊤ R.baseMeasure →
    (attenuatedXRayTransform I R atten S =ᵐ[R.inwardMeasure] 0) →
    ∃ S₀ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ S₀ ∧ S =ᵐ[R.baseMeasure] S₀

/-- Definitional formula for `hasSmoothAttenuatedXRayKernel`. -/
theorem hasSmoothAttenuatedXRayKernel_def (R : GeodesicRayBundle I M Θ)
    (atten : TangentBundle I M → ℝ) :
    HasSmoothAttenuatedXRayKernel I R atten =
      (∀ S : M → ℝ, MemLp S ⊤ R.baseMeasure →
        (attenuatedXRayTransform I R atten S =ᵐ[R.inwardMeasure] 0) →
        ∃ S₀ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ S₀ ∧ S =ᵐ[R.baseMeasure] S₀) := rfl

@[grind =]
theorem hasSmoothAttenuatedXRayKernel_iff {R : GeodesicRayBundle I M Θ}
    {atten : TangentBundle I M → ℝ} :
    HasSmoothAttenuatedXRayKernel I R atten ↔
      ∀ S : M → ℝ, MemLp S ⊤ R.baseMeasure →
        (attenuatedXRayTransform I R atten S =ᵐ[R.inwardMeasure] 0) →
        ∃ S₀ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ S₀ ∧ S =ᵐ[R.baseMeasure] S₀ := Iff.rfl

/-- `attenuatedXRayTransform I R atten` is **injective on `L^∞(R.baseMeasure)`**. -/
@[expose] def IsAttenuatedXRayInjective (R : GeodesicRayBundle I M Θ)
    (atten : TangentBundle I M → ℝ) : Prop :=
  ∀ S : M → ℝ, MemLp S ⊤ R.baseMeasure →
    (attenuatedXRayTransform I R atten S =ᵐ[R.inwardMeasure] 0) → S =ᵐ[R.baseMeasure] 0

/-- Definitional formula for `isAttenuatedXRayInjective`. -/
theorem isAttenuatedXRayInjective_def (R : GeodesicRayBundle I M Θ)
    (atten : TangentBundle I M → ℝ) :
    IsAttenuatedXRayInjective I R atten =
      (∀ S : M → ℝ, MemLp S ⊤ R.baseMeasure →
        (attenuatedXRayTransform I R atten S =ᵐ[R.inwardMeasure] 0) →
        S =ᵐ[R.baseMeasure] 0) := rfl

@[grind =]
theorem isAttenuatedXRayInjective_iff {R : GeodesicRayBundle I M Θ}
    {atten : TangentBundle I M → ℝ} :
    IsAttenuatedXRayInjective I R atten ↔
      ∀ S : M → ℝ, MemLp S ⊤ R.baseMeasure →
        (attenuatedXRayTransform I R atten S =ᵐ[R.inwardMeasure] 0) →
        S =ᵐ[R.baseMeasure] 0 := Iff.rfl

section GeneralInjectivity
variable {I} {R : GeodesicRayBundle I M Θ} {atten : TangentBundle I M → ℝ}

/-- $L^\infty$ injectivity implies microlocal kernel smoothness via the zero smooth function. -/
theorem IsAttenuatedXRayInjective.hasSmoothAttenuatedXRayKernel
    (hinj : IsAttenuatedXRayInjective I R atten) : HasSmoothAttenuatedXRayKernel I R atten :=
  fun S hS hker ↦ ⟨0, contMDiff_const, hinj S hS hker⟩

/-- $L^\infty$ difference uniqueness when `attenuatedXRayTransform I R atten (S₁ - S₂)` vanishes
`R.inwardMeasure`-almost everywhere. -/
theorem IsAttenuatedXRayInjective.ae_eq_of_sub_eq_zero
    (hinj : IsAttenuatedXRayInjective I R atten)
    {S₁ S₂ : M → ℝ} (hS₁ : MemLp S₁ ⊤ R.baseMeasure) (hS₂ : MemLp S₂ ⊤ R.baseMeasure)
    (hsub : attenuatedXRayTransform I R atten (S₁ - S₂) =ᵐ[R.inwardMeasure] 0) :
    S₁ =ᵐ[R.baseMeasure] S₂ := by
  filter_upwards [hinj (S₁ - S₂) (hS₁.sub hS₂) hsub] with x hx
  exact sub_eq_zero.mp hx

end GeneralInjectivity
end InjectivityPredicates

section SantaloUniqueness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M]
  [SecondCountableTopology M] [BorelSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {Θ : Type*} [MeasurableSpace Θ]
  {R : GeodesicRayBundle I M Θ} {atten : TangentBundle I M → ℝ}

/-- On a Santaló geodesic ray bundle, every `L^∞(R.baseMeasure)` source `S` admits a globally
bounded measurable representative `S₁` agreeing with `S` `R.baseMeasure`-almost everywhere,
almost everywhere along `R.inwardMeasure`-almost every geodesic chord, and yielding the same
`attenuatedXRayTransform I R atten` `R.inwardMeasure`-almost everywhere. -/
theorem IsSantaloRayBundle.exists_bounded_measurable_ae_eq_of_memLp_top
    (hR : IsSantaloRayBundle R) (atten : TangentBundle I M → ℝ)
    {S : M → ℝ} (hS : MemLp S ⊤ R.baseMeasure) :
    ∃ (S₁ : M → ℝ) (C : ℝ), Measurable S₁ ∧ (∀ x, ‖S₁ x‖ ≤ C) ∧ S =ᵐ[R.baseMeasure] S₁ ∧
      (∀ᵐ q ∂R.inwardMeasure, ∀ᵐ s ∂(volume.restrict (Ioc 0 (R.exitTime q))),
        S₁ (R.geodesic q s) = S (R.geodesic q s)) ∧
      attenuatedXRayTransform I R atten S₁ =ᵐ[R.inwardMeasure]
        attenuatedXRayTransform I R atten S := by
  classical
  have hasm := hS.aestronglyMeasurable
  have hlt : eLpNormEssSup S R.baseMeasure < ⊤ := by
    simpa only [eLpNorm_exponent_top hasm] using hS.eLpNorm_lt_top
  obtain ⟨C, hC_ae⟩ :=
    (eLpNormEssSup_lt_top_iff_isBoundedUnder (f := S) (μ := R.baseMeasure)).mp hlt
  have hC_ae' : ∀ᵐ x ∂R.baseMeasure, ‖S x‖ ≤ (C : ℝ) := by
    filter_upwards [Filter.eventually_map.mp hC_ae] with x hx
    exact_mod_cast hx
  have hnull : R.baseMeasure {x | ¬ (S x = hasm.mk S x ∧ ‖S x‖ ≤ (C : ℝ))} = 0 := by
    rw [← ae_iff]
    filter_upwards [hasm.ae_eq_mk, hC_ae'] with x hx1 hx2
    exact ⟨hx1, hx2⟩
  obtain ⟨N, hsubN, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hnull
  have hgood {x : M} (hx : x ∉ N) : S x = hasm.mk S x ∧ ‖S x‖ ≤ (C : ℝ) := by
    by_contra hbad
    exact hx (hsubN hbad)
  let S₁ : M → ℝ := Nᶜ.indicator (hasm.mk S)
  have hchord : ∀ᵐ q ∂R.inwardMeasure,
      ∀ᵐ s ∂(volume.restrict (Ioc 0 (R.exitTime q))), S₁ (R.geodesic q s) = S (R.geodesic q s) := by
    have hlint := hR.santalo_scalar (measurable_one.indicator hN_meas)
    rw [lintegral_indicator_one hN_meas, hN_zero, mul_zero] at hlint
    have hq_meas := measurable_chordLIntegral hR.isBoundaryGeodesicRayBundle
      (measurable_one.indicator hN_meas)
    filter_upwards [(lintegral_eq_zero_iff hq_meas).mp hlint] with q hq0
    have hmeas_s : Measurable (fun s : ℝ ↦ R.geodesic q s) :=
      hR.isBoundaryGeodesicRayBundle.measurable_geodesic.comp
        (measurable_const.prodMk measurable_id)
    have hpre : (fun s : ℝ ↦ N.indicator (1 : M → ℝ≥0∞) (R.geodesic q s)) =
        (R.geodesic q ⁻¹' N).indicator 1 := rfl
    rw [hpre, lintegral_indicator_one (hN_meas.preimage hmeas_s)] at hq0
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hq0] with s hsN
    have hsNc : R.geodesic q s ∈ Nᶜ := hsN
    dsimp only [S₁]
    rw [indicator_of_mem hsNc, ← (hgood hsN).1]
  refine ⟨S₁, (C : ℝ), hasm.stronglyMeasurable_mk.measurable.indicator hN_meas.compl,
    fun x ↦ ?_, ?_, hchord, ?_⟩
  · by_cases hx : x ∈ Nᶜ
    · dsimp only [S₁]
      rw [indicator_of_mem hx, ← (hgood hx).1]
      exact (hgood hx).2
    · dsimp only [S₁]
      rw [indicator_of_notMem hx, norm_zero]
      exact NNReal.coe_nonneg C
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN_zero] with x hxN
    have hxNc : x ∈ Nᶜ := hxN
    dsimp only [S₁]
    rw [indicator_of_mem hxNc, ← (hgood hxN).1]
  · filter_upwards [hchord] with q hq
    rw [attenuatedXRayTransform_apply, attenuatedXRayTransform_apply]
    refine integral_congr_ae ?_
    filter_upwards [hq] with s hs
    rw [hs]

private lemma ae_integrableOn_chord_of_memLp (hR : IsSantaloRayBundle R)
    {S : M → ℝ} (hS : MemLp S ⊤ R.baseMeasure) :
    ∀ᵐ q ∂R.inwardMeasure,
      IntegrableOn (fun s ↦ S (R.geodesic q s)) (Ioc 0 (R.exitTime q)) volume := by
  obtain ⟨S₁, C, hS₁_meas, hS₁_bdd, _, hchord, _⟩ :=
    hR.exists_bounded_measurable_ae_eq_of_memLp_top 0 hS
  filter_upwards [hchord] with q hq
  have hmeas_s : Measurable (fun s : ℝ ↦ R.geodesic q s) :=
    hR.isBoundaryGeodesicRayBundle.measurable_geodesic.comp (measurable_const.prodMk measurable_id)
  have hS₁_int : IntegrableOn (fun s ↦ S₁ (R.geodesic q s)) (Ioc 0 (R.exitTime q)) volume :=
    Integrable.mono' (integrableOn_const (C := max C 0) measure_Ioc_lt_top.ne)
      (hS₁_meas.comp hmeas_s).aestronglyMeasurable
      (ae_of_all _ fun s ↦ (hS₁_bdd (R.geodesic q s)).trans (le_max_left C 0))
  exact hS₁_int.congr_fun_ae hq

/-- **`inwardMeasure`-almost-everywhere linearity of `attenuatedXRayTransform` on $L^\infty$.** -/
theorem IsSantaloRayBundle.attenuatedXRayTransform_linear_ae (hR : IsSantaloRayBundle R)
    (hatten : ContinuousOn atten (R.domain.unitSphereSet I))
    {S₁ S₂ : M → ℝ} (hS₁ : MemLp S₁ ⊤ R.baseMeasure) (hS₂ : MemLp S₂ ⊤ R.baseMeasure)
    (c₁ c₂ : ℝ) :
    attenuatedXRayTransform I R atten (c₁ • S₁ + c₂ • S₂) =ᵐ[R.inwardMeasure]
      c₁ • attenuatedXRayTransform I R atten S₁ +
        c₂ • attenuatedXRayTransform I R atten S₂ := by
  filter_upwards [ae_iff.mpr hR.inwardMeasure_compl_activeInwardSet,
    ae_integrableOn_chord_of_memLp hR hS₁, ae_integrableOn_chord_of_memLp hR hS₂] with
    q hq hint₁ hint₂
  change attenuatedXRayTransform I R atten (fun x ↦ c₁ * S₁ x + c₂ * S₂ x) q =
    c₁ * attenuatedXRayTransform I R atten S₁ q +
      c₂ * attenuatedXRayTransform I R atten S₂ q
  exact attenuatedXRayTransform_linear_of_integrableOn
    hR.isBoundaryGeodesicRayBundle hatten hq hint₁ hint₂ c₁ c₂

/-- **Uniqueness on $L^\infty$ from injectivity.** -/
theorem IsAttenuatedXRayInjective.ae_eq_of_ae_eq
    (hinj : IsAttenuatedXRayInjective I R atten) (hR : IsSantaloRayBundle R)
    (hatten : ContinuousOn atten (R.domain.unitSphereSet I))
    {S₁ S₂ : M → ℝ} (hS₁ : MemLp S₁ ⊤ R.baseMeasure) (hS₂ : MemLp S₂ ⊤ R.baseMeasure)
    (heq : attenuatedXRayTransform I R atten S₁ =ᵐ[R.inwardMeasure]
      attenuatedXRayTransform I R atten S₂) : S₁ =ᵐ[R.baseMeasure] S₂ := by
  apply hinj.ae_eq_of_sub_eq_zero hS₁ hS₂
  have hlin := hR.attenuatedXRayTransform_linear_ae hatten hS₁ hS₂ 1 (-1)
  have hsub : (1 : ℝ) • S₁ + (-1 : ℝ) • S₂ = S₁ - S₂ := by
    ext x
    simp [sub_eq_add_neg]
  rw [hsub] at hlin
  refine hlin.trans ?_
  filter_upwards [heq] with q hq
  change (1 : ℝ) * attenuatedXRayTransform I R atten S₁ q +
    (-1 : ℝ) * attenuatedXRayTransform I R atten S₂ q = 0
  linarith

/-- Continuous `R.baseMeasure`-a.e. zero sources on a Santaló bundle vanish on `interiorSet`. -/
theorem eqOn_interiorSet_of_ae_eq_zero (hR : IsSantaloRayBundle R)
    {S : M → ℝ} (hS : ContinuousOn S R.domain.interiorSet) (hae : S =ᵐ[R.baseMeasure] 0) :
    EqOn S 0 R.domain.interiorSet := by
  intro x hx
  by_contra hx0
  change S x ≠ 0 at hx0
  obtain ⟨U, hU_open, hxU, hU_sub⟩ :=
    mem_nhdsWithin.mp ((hS x hx).preimage_mem_nhdsWithin (isOpen_ne.mem_nhds hx0))
  exact (hR.baseMeasure_pos_of_isOpen
    (hU_open.inter hR.isStrictConvexBoundaryDomain.isOpen_interiorSet) ⟨x, ⟨hxU, hx⟩, hx⟩).ne'
    (measure_mono_null (fun y hy ↦ hU_sub hy) (ae_iff.mp hae))

/-- **Pointwise vanishing of continuous sources on the domain closure.** -/
theorem IsAttenuatedXRayInjective.eqOn_closureSet_of_continuousOn
    (hinj : IsAttenuatedXRayInjective I R atten) (hR : IsSantaloRayBundle R)
    {S : M → ℝ} (hS : ContinuousOn S R.domain.closureSet)
    (hker : attenuatedXRayTransform I R atten S =ᵐ[R.inwardMeasure] 0) :
    EqOn S 0 R.domain.closureSet := by
  have hae_mem : ∀ᵐ x ∂R.baseMeasure, x ∈ R.domain.closureSet :=
    ae_iff.mpr (measure_mono_null (compl_subset_compl.mpr R.domain.interiorSet_subset_closureSet)
      hR.baseMeasure_compl_interiorSet)
  have hasm : AEStronglyMeasurable S R.baseMeasure :=
    Measure.restrict_eq_self_of_ae_mem hae_mem ▸
      hS.aestronglyMeasurable isClosed_closure.measurableSet
  obtain ⟨C, hC⟩ :=
    hR.isStrictConvexBoundaryDomain.isCompact_closureSet.exists_bound_of_continuousOn hS
  exact (eqOn_interiorSet_of_ae_eq_zero hR (hS.mono R.domain.interiorSet_subset_closureSet)
    (hinj S (memLp_top_of_bound hasm C (hae_mem.mono fun x hx ↦ hC x hx)) hker)).of_subset_closure
    hS continuousOn_const R.domain.interiorSet_subset_closureSet subset_rfl

end SantaloUniqueness

/-! ### Non-Vacuity and Non-Tautology Witnesses on the Euclidean Plane -/

section Witnesses

/-- Positive and negative `IsSmoothSphereAttenuation` witnesses on `EuclideanSpace ℝ (Fin 2)`:
the isotropic squared-norm lift `z ↦ ‖z.proj‖ ^ 2` is smooth on the closed unit sphere bundle of
the unit disk, whereas the origin-fiber indicator `z ↦ if z.proj = 0 then 1 else 0` is not. -/
theorem exists_isSmoothSphereAttenuation_and_not_euclidean2 :
    let V := EuclideanSpace ℝ (Fin 2)
    let D : RiemannianBoundaryDomain V := ⟨Metric.ball 0 1, fun x ↦ ‖x‖ ^ 2 - 1⟩
    (∃ atten : TangentBundle 𝓘(ℝ, V) V → ℝ, IsSmoothSphereAttenuation 𝓘(ℝ, V) D atten) ∧
      (∃ atten : TangentBundle 𝓘(ℝ, V) V → ℝ, ¬ IsSmoothSphereAttenuation 𝓘(ℝ, V) D atten) := by
  classical
  intro V D
  let e₀ : V := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by dsimp only [V, e₀]; simp
  refine ⟨⟨isotropicAttenuation 𝓘(ℝ, V) (fun x : V ↦ ‖x‖ ^ 2),
      IsSmoothSphereAttenuation.isotropicAttenuation (contDiff_norm_sq ℝ).contMDiff⟩,
    ⟨fun z ↦ if z.proj = 0 then 1 else 0, ?_⟩⟩
  intro hsm
  have hcont : ContinuousOn (fun z : TangentBundle 𝓘(ℝ, V) V ↦ if z.proj = 0 then (1 : ℝ) else 0)
      (D.unitSphereSet 𝓘(ℝ, V)) := hsm.continuousOn
  have h0_mem : (⟨0, (NormedSpace.fromTangentSpace (0 : V)).symm e₀⟩ :
      TangentBundle 𝓘(ℝ, V) V) ∈ D.unitSphereSet 𝓘(ℝ, V) := by
    refine ⟨?_, ?_⟩
    · rw [RiemannianBoundaryDomain.mem_closureSet_iff]
      exact subset_closure (Metric.mem_ball_self zero_lt_one)
    · rw [norm_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply]
      exact he₀_norm
  let α : ℝ → TangentBundle 𝓘(ℝ, V) V :=
    fun t ↦ ⟨t • e₀, (NormedSpace.fromTangentSpace (t • e₀)).symm e₀⟩
  have hα_cont : Continuous α := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    refine ContMDiffAt.continuousAt (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, V).tangent) (n := ∞) ?_
    rw [contMDiffAt_totalSpace_iff]
    refine ⟨((contDiff_id.smul contDiff_const).contMDiff) t, ?_⟩
    have htriv : (fun s : ℝ ↦
        (trivializationAt V (TangentSpace 𝓘(ℝ, V)) (t • e₀)
          ⟨s • e₀, (NormedSpace.fromTangentSpace (s • e₀)).symm e₀⟩).2) = fun _ ↦ e₀ := by
      ext s
      simp
      rfl
    rw [htriv]
    exact contMDiffAt_const
  have hα_maps : MapsTo α (Ioo (-1 : ℝ) 1) (D.unitSphereSet 𝓘(ℝ, V)) := by
    intro t ht
    refine ⟨?_, ?_⟩
    · rw [RiemannianBoundaryDomain.mem_closureSet_iff]
      apply subset_closure
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
      exact abs_lt.mpr ht
    · rw [norm_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply]
      exact he₀_norm
  have hcomp : ContinuousAt (fun t : ℝ ↦ if (α t).proj = 0 then (1 : ℝ) else 0) 0 :=
    ((hcont.comp hα_cont.continuousOn hα_maps) 0 ⟨by norm_num, by norm_num⟩).continuousAt
      (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hev : (fun t : ℝ ↦ if (α t).proj = 0 then (1 : ℝ) else 0) =ᶠ[𝓝[≠] (0 : ℝ)] fun _ ↦ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hne : t • e₀ ≠ 0 := smul_ne_zero ht (by intro h0; simp [h0] at he₀_norm)
    simp [α, hne]
  have hlim0 : Filter.Tendsto (fun t : ℝ ↦ if (α t).proj = 0 then (1 : ℝ) else 0)
      (𝓝[≠] 0) (𝓝 0) := tendsto_const_nhds.congr' hev.symm
  have hlim1 : Filter.Tendsto (fun t : ℝ ↦ if (α t).proj = 0 then (1 : ℝ) else 0)
      (𝓝[≠] 0) (𝓝 1) := by
    have hval : (if (α 0).proj = 0 then (1 : ℝ) else 0) = 1 := by simp [α]
    have htend := hcomp.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    rwa [hval] at htend
  exact one_ne_zero (tendsto_nhds_unique hlim1 hlim0)

end Witnesses

end PaperLib.Geometry.Integral.GeodesicXRayTransform
