/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.GeodesicFlow.LiouvilleMeasure
public import PaperLib.Geometry.Riemannian.BoundedVariation.SphericalProfile
public import PaperLib.Geometry.Riemannian.BoundedVariation.TotalVariation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Topology.VectorBundle.Section

/-!
# Smooth Spherical Dual Fields and the Geodesic Spray Identity

This module constructs the `C¹` spherical dual vector field
`RiemannianBV.sphericalDualField X ε x = sphereDualProfile d (‖X x‖^2 / ε^2) • X x`
associated to a smooth unit-bounded vector field `X`, establishes its `C¹` regularity and
`sphereVolumeRatio d` norm bound, proves its pointwise geodesic spray divergence identity on the
unit tangent bundle `UnitTangentBundle I M`, and derives the single-scale geodesic
difference-quotient lower bound `RiemannianBV.ofReal_integral_mul_divergence_sphericalDualField_le`.

## Main declarations

* `RiemannianBV.sphericalDualField`, `RiemannianBV.sphericalDualField_def`,
  `RiemannianBV.norm_sphericalDualField_le`, `RiemannianBV.contMDiff_sphericalDualField`:
  definition, uniform `k_d` bound, and `C¹` regularity of the spherical dual field `Z_ε`.
* `RiemannianBV.ofReal_integral_mul_divergence_sphericalDualField_le`: single-scale geodesic
  difference-quotient lower bound for `∫ f div Z_ε dV` for every `f ∈ L¹(M)`.
-/

public section
noncomputable section
open Bundle CovariantDerivative Filter Function MeasureTheory Metric Module
  PaperLib.Geometry.Riemannian Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Real Topology

namespace RiemannianBV

/-! ### Section 1: Definition, Norm Bound, and Regularity of Spherical Dual Fields -/

section DualFieldDef

/-- The `C¹` spherical dual vector field `Z_ε(x) = sphereDualProfile d (‖X x‖^2 / ε^2) • X x`
associated to a vector field `X` and scale parameter `ε`. -/
def sphericalDualField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (X : (x : M) → TangentSpace I x) (ε : ℝ) :
    (x : M) → TangentSpace I x :=
  fun x ↦ sphereDualProfile (Module.finrank ℝ E) (‖X x‖ ^ 2 / ε ^ 2) • X x

/-- Unfolding of `RiemannianBV.sphericalDualField`. -/
theorem sphericalDualField_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (X : (x : M) → TangentSpace I x) (ε : ℝ) (x : M) :
    sphericalDualField X ε x =
      sphereDualProfile (Module.finrank ℝ E) (‖X x‖ ^ 2 / ε ^ 2) • X x := by
  rw [sphericalDualField]

/-- Pointwise norm bound `‖sphericalDualField X ε x‖ ≤ sphereVolumeRatio d` whenever
`2 ≤ finrank ℝ E` and `‖X x‖ ≤ 1`. -/
theorem norm_sphericalDualField_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hd : 2 ≤ Module.finrank ℝ E) {X : (x : M) → TangentSpace I x}
    (hX1 : ∀ x, ‖X x‖ ≤ 1) (ε : ℝ) (x : M) :
    ‖sphericalDualField X ε x‖ ≤ sphereVolumeRatio (Module.finrank ℝ E) := by
  rw [sphericalDualField_def, norm_smul, Real.norm_of_nonneg (sphereDualProfile_nonneg _ _)]
  calc
    sphereDualProfile (Module.finrank ℝ E) (‖X x‖ ^ 2 / ε ^ 2) * ‖X x‖
        ≤ sphereDualProfile (Module.finrank ℝ E) (‖X x‖ ^ 2 / ε ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left (hX1 x) (sphereDualProfile_nonneg _ _)
    _ = sphereDualProfile (Module.finrank ℝ E) (‖X x‖ ^ 2 / ε ^ 2) := mul_one _
    _ ≤ sphereVolumeRatio (Module.finrank ℝ E) :=
      sphereDualProfile_le_sphereVolumeRatio hd (by positivity)

/-- `C¹` regularity of `RiemannianBV.sphericalDualField X ε` when `1 ≤ finrank ℝ E` and `X` is
`C¹`. -/
theorem contMDiff_sphericalDualField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (hd : 1 ≤ Module.finrank ℝ E) {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) (ε : ℝ) :
    ContMDiff I I.tangent 1 (fun y ↦ (⟨y, sphericalDualField X ε y⟩ : TangentBundle I M)) := by
  have hs : ContMDiff I 𝓘(ℝ) 1 (fun y ↦ ‖X y‖ ^ 2 / ε ^ 2) := by
    have hnorm : (fun y ↦ ‖X y‖ ^ 2 / ε ^ 2) = fun y ↦ ⟪X y, X y⟫_ℝ / ε ^ 2 := by
      ext y; rw [real_inner_self_eq_norm_sq]
    rw [hnorm]
    have hin : ContMDiff I 𝓘(ℝ) 1 (fun y ↦ ⟪X y, X y⟫_ℝ) :=
      ContMDiff.inner_bundle (IB := I) (F := E)
        (E := fun x : M ↦ TangentSpace I x) (b := id) hX hX
    exact hin.div_const (ε ^ 2)
  have hprof : ContMDiff I 𝓘(ℝ) 1
      (fun y ↦ sphereDualProfile (Module.finrank ℝ E) (‖X y‖ ^ 2 / ε ^ 2)) :=
    (contDiffOn_sphereDualProfile hd).contMDiffOn.comp_contMDiff hs fun y ↦ by
      change (-1 : ℝ) < ‖X y‖ ^ 2 / ε ^ 2
      have h0 : 0 ≤ ‖X y‖ ^ 2 / ε ^ 2 := by positivity
      linarith
  exact hprof.smul_section hX

end DualFieldDef

/-! ### Section 2: Geodesic Spray Identity and Fixed-Scale Quotient Bound -/

section SprayBridge

private lemma integral_toSphere_linearIsometryEquiv
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (Φ : V ≃ₗᵢ[ℝ] W) (h : sphere (0 : W) 1 → ℝ) :
    ∫ u : sphere (0 : V) 1, h ⟨Φ u.1, by simp⟩ ∂Measure.toSphere (volume : Measure V) =
      ∫ θ : sphere (0 : W) 1, h θ ∂Measure.toSphere (volume : Measure W) := by
  have hmap := LinearIsometryEquiv.map_toSphere Φ (volume : Measure V)
  rw [Φ.measurePreserving.map_eq] at hmap
  have hemb : MeasurableEmbedding (Subtype.map Φ fun (u : V) (hu : u ∈ sphere (0 : V) 1) ↦
      mem_sphere_zero_iff_norm.mpr (by rw [Φ.norm_map]; exact mem_sphere_zero_iff_norm.mp hu)) :=
    Homeomorph.measurableEmbedding
      { toFun := Subtype.map Φ fun _ hu ↦ by simpa [Φ.norm_map] using hu
        invFun := Subtype.map Φ.symm fun _ hu ↦ by simpa [Φ.symm.norm_map] using hu
        left_inv := fun u ↦ Subtype.ext (Φ.symm_apply_apply u.1)
        right_inv := fun u ↦ Subtype.ext (Φ.apply_symm_apply u.1)
        continuous_toFun := Φ.continuous.subtype_map _
        continuous_invFun := Φ.symm.continuous.subtype_map _ }
  rw [← hmap, hemb.integral_map]; rfl

private lemma pos_measure_of_isOpen_nonempty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [SecondCountableTopology M] [ChartedSpace H M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {U : Set M} (hU : IsOpen U) (hne : U.Nonempty) : 0 < riemannianVolume I M U := by
  have _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨x₀, hx₀⟩ := hne
  let V : Set M := U ∩ (extChartAt I x₀).source
  have hV_sub : V ⊆ (extChartAt I x₀).source := inter_subset_right
  have him_eq : (extChartAt I x₀) '' V =
      (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' V := by
    ext z; refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨_, h2, (extChartAt I x₀).right_inv h1⟩⟩
    rintro ⟨x, hx, rfl⟩
    exact ⟨(extChartAt I x₀).map_source (hV_sub hx),
      by simpa only [mem_preimage, (extChartAt I x₀).left_inv (hV_sub hx)] using hx⟩
  have him_open : IsOpen ((extChartAt I x₀) '' V) := him_eq ▸
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage
      (isOpen_extChartAt_target x₀) (hU.inter (isOpen_extChartAt_source x₀))
  let _ : MeasurableSpace E := extChartAtMeasurableSpaceE (E := E)
  have _ : BorelSpace E := extChartAtBorelSpaceE (E := E)
  have hhaar : (Module.finBasis ℝ E).addHaar ((extChartAt I x₀) '' V) ≠ 0 :=
    (him_open.measure_pos (Module.finBasis ℝ E).addHaar
      ⟨_, x₀, ⟨hx₀, mem_extChartAt_source x₀⟩, rfl⟩).ne'
  exact (pos_iff_ne_zero.mpr fun h0 ↦ hhaar ((riemannianVolume_eq_zero_iff_image_of_subset
    (I := I) hV_sub (Module.finBasis ℝ E).addHaar).mp h0)).trans_le
      (measure_mono inter_subset_left)

private def testLift
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (X : (x : M) → TangentSpace I x) (ε : ℝ) (z : TangentBundle I M) : ℝ :=
  Real.sqrt (‖X z.proj‖ ^ 2 + ε ^ 2) *
    (⟪X z.proj, z.2⟫_ℝ / Real.sqrt (⟪X z.proj, z.2⟫_ℝ ^ 2 + ε ^ 2))

private lemma abs_testLift_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {X : (x : M) → TangentSpace I x} (hX1 : ∀ x, ‖X x‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (θ : UnitTangentBundle I M) :
    |testLift X ε θ.1| ≤ 1 := by
  set a := ⟪X θ.1.proj, θ.1.2⟫_ℝ
  set b := ‖X θ.1.proj‖
  have ha_le : |a| ≤ b := by
    simpa only [a, b, (mem_unitTangentSet_iff I M).mp θ.2, mul_one] using
      abs_real_inner_le_norm (X θ.1.proj) θ.1.2
  have ha2_le : a ^ 2 ≤ b ^ 2 := by
    rw [← sq_abs a]
    exact sq_le_sq' (by linarith [abs_nonneg a, norm_nonneg (X θ.1.proj)]) ha_le
  have hb2_le : b ^ 2 ≤ 1 := by
    have := hX1 θ.1.proj
    nlinarith [norm_nonneg (X θ.1.proj)]
  have hden_pos : 0 < a ^ 2 + ε ^ 2 := by positivity
  have hsq : testLift X ε θ.1 ^ 2 ≤ 1 := by
    dsimp only [testLift]
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hden_pos.le,
      mul_div_assoc', div_le_one hden_pos]
    nlinarith [sq_nonneg ε]
  exact abs_le.mpr (abs_le_of_sq_le_sq' (a := testLift X ε θ.1) (b := (1 : ℝ))
    (by rwa [one_pow]) zero_le_one)

private lemma contMDiff_testLift
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {ε : ℝ} (hε : 0 < ε) :
    ContMDiff I.tangent 𝓘(ℝ) ∞ (testLift X ε) := by
  have hXproj : ContMDiff I.tangent I.tangent ∞
      (fun z : TangentBundle I M ↦ (⟨z.proj, X z.proj⟩ : TangentBundle I M)) :=
    hX.comp (Bundle.contMDiff_proj (TangentSpace I))
  have hin0 : ContMDiff I.tangent 𝓘(ℝ) ∞
      (fun z : TangentBundle I M ↦ ⟪X z.proj, X z.proj⟫_ℝ) :=
    ContMDiff.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x)
      (b := TotalSpace.proj) hXproj hXproj
  have hsq_norm : ContMDiff I.tangent 𝓘(ℝ) ∞ (fun z : TangentBundle I M ↦ ‖X z.proj‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using hin0
  have hin : ContMDiff I.tangent 𝓘(ℝ) ∞ (fun z : TangentBundle I M ↦ ⟪X z.proj, z.2⟫_ℝ) :=
    ContMDiff.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x)
      (b := TotalSpace.proj) hXproj contMDiff_id
  have h1 : ContMDiff I.tangent 𝓘(ℝ) ∞
      (fun z : TangentBundle I M ↦ Real.sqrt (‖X z.proj‖ ^ 2 + ε ^ 2)) := fun z ↦
    (contDiffAt_id.sqrt (x := ‖X z.proj‖ ^ 2 + ε ^ 2)
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)).ne').contMDiffAt.comp z
      ((hsq_norm.add contMDiff_const) z)
  have h2 : ContMDiff I.tangent 𝓘(ℝ) ∞
      (fun z : TangentBundle I M ↦ Real.sqrt (⟪X z.proj, z.2⟫_ℝ ^ 2 + ε ^ 2)) := fun z ↦
    (contDiffAt_id.sqrt (x := ⟪X z.proj, z.2⟫_ℝ ^ 2 + ε ^ 2)
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)).ne').contMDiffAt.comp z
      (((hin.pow 2).add contMDiff_const) z)
  exact h1.mul (hin.div₀ h2 fun z ↦
    (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε))).ne')

private lemma isFiniteMeasure_riemannianVolume_of_compactSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [SecondCountableTopology M]
    [ChartedSpace H M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    IsFiniteMeasure (riemannianVolume I M) :=
  ⟨isCompact_univ.measure_lt_top⟩

private lemma hasDerivAt_comp_completeGeodesicFlow_proj
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) 1 h) (z : TangentBundle I M) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ h (completeGeodesicFlow I M s z).proj)
      (mvfderiv I h (completeGeodesicFlow I M t z).proj (completeGeodesicFlow I M t z).2) t := by
  let γ : ℝ → M := maximalGeodesic I M z.proj z.2
  have hγ_geo : IsGeodesicCurveOn I γ univ :=
    (isGeodesicCurveOnFrom_maximalGeodesic_univ_of_compactSpace
      (I := I) z.proj z.2).isGeodesicCurveOn
  have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
    (hγ_geo.contMDiffOn.contMDiffAt (mem_univ t |> IsOpen.mem_nhds isOpen_univ)).mdifferentiableAt
      two_ne_zero
  have hvel : HasMFDerivAt 𝓘(ℝ, ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocity I γ t)) :=
    hasMFDerivAt_curveVelocity hγ_md
  have hcomp := hasDerivAt_comp_curve ((hh (γ t)).mdifferentiableAt one_ne_zero) hvel
  have hpt : (fun w : TangentBundle I M ↦ mvfderiv I h w.proj w.2)
      (TotalSpace.mk' E (γ t) (curveVelocity I γ t)) =
      (fun w : TangentBundle I M ↦ mvfderiv I h w.proj w.2)
        (completeGeodesicFlow I M t z) := by
    congr 1
    exact (completeGeodesicFlow_eq_mk_curveVelocity (by
      rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_compactSpace, preimage_univ]
      exact mem_univ t)).symm
  dsimp only at hpt
  rw [hpt] at hcomp
  have hfun : (h ∘ γ) = fun s : ℝ ↦ h (completeGeodesicFlow I M s z).proj :=
    funext fun s ↦ by dsimp only [Function.comp_apply, γ]; rw [completeGeodesicFlow_proj]
  rwa [hfun] at hcomp

private lemma hasDerivAt_comp_completeGeodesicFlow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {φ : TangentBundle I M → ℝ} (hφ : ContMDiff I.tangent 𝓘(ℝ) 1 φ)
    (z : TangentBundle I M) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ φ (completeGeodesicFlow I M s z))
      (mvfderiv I.tangent φ (completeGeodesicFlow I M t z)
        (geodesicSpray I M (completeGeodesicFlow I M t z))) t := by
  let ζ : ℝ → TangentBundle I M := fun s ↦ completeGeodesicFlow I M s z
  have hdom : maximalIntegralCurveInterval (geodesicSpray I M) z = univ := by
    rw [show z = TotalSpace.mk' E z.proj z.2 from (TotalSpace.eta z).symm,
      maximalIntegralCurveInterval_geodesicSpray, geodesicInterval_eq_preimage_expDomain,
      expDomain_eq_univ_of_compactSpace, preimage_univ]
  have hmi := (isMIntegralCurveOn_maximalIntegralCurve (contMDiff_one_geodesicSpray (I := I)
    (M := M)) t (hdom.symm ▸ mem_univ t)).hasMFDerivAt (hdom.symm ▸ univ_mem)
  rw [show maximalIntegralCurve (geodesicSpray I M) z = ζ from
    funext fun s ↦ (completeGeodesicFlow_def I M s z).symm] at hmi
  exact hasDerivAt_comp_curve ((hφ (ζ t)).mdifferentiableAt one_ne_zero) hmi

section SprayBridgeThms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance instRiemBVSphericalDualContinuousBundle :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

local instance instRiemBVSphericalDualFiniteVol :
    IsFiniteMeasure (riemannianVolume I M) :=
  isFiniteMeasure_riemannianVolume_of_compactSpace

local instance instRiemBVSphericalDualCompactSM :
    CompactSpace (UnitTangentBundle I M) :=
  compactSpace_unitTangentBundle I M

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] in
private lemma continuous_mvfderiv_testLift_spray
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {ε : ℝ} (hε : 0 < ε) :
    Continuous fun z : TangentBundle I M ↦
      mvfderiv I.tangent (testLift X ε) z (geodesicSpray I M z) :=
  ((contMDiff_testLift hX hε).mvfderiv (m := 0) (n := ∞)
    (contMDiff_geodesicSpray (I := I) (M := M) (n := 0) (m := ∞) (k := ∞)
      (by simp) (by simp)) (by simp)).continuous

private lemma integral_mul_divergence_sphericalDualField
    [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
    (hd : 1 ≤ Module.finrank ℝ E)
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {ε : ℝ} (hε : 0 < ε) {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) 1 h) :
    roundSphereVolume (Module.finrank ℝ E - 1) *
        ∫ x, h x * divergence I (sphericalDualField X ε) x ∂riemannianVolume I M =
      ∫ θ : UnitTangentBundle I M,
        h θ.1.proj * mvfderiv I.tangent (testLift X ε) θ.1 (geodesicSpray I M θ.1)
        ∂unitTangentLiouvilleMeasure I M := by
  let _ : BorelSpace (UnitTangentBundle I M) :=
    Subtype.borelSpace (fun z : TangentBundle I M ↦ z ∈ unitTangentSet I M)
  let _ : IsFiniteMeasure (unitTangentLiouvilleMeasure I M) := inferInstance
  let μ_SM := unitTangentLiouvilleMeasure I M
  let vol := riemannianVolume I M
  let ψ := testLift X ε
  have hψ_sm : ContMDiff I.tangent 𝓘(ℝ) ∞ ψ := contMDiff_testLift hX hε
  let Dψ : TangentBundle I M → ℝ := fun z ↦ mvfderiv I.tangent ψ z (geodesicSpray I M z)
  have hDψ_cont : Continuous Dψ := continuous_mvfderiv_testLift_spray hX hε
  have hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p := isGeodesicallyCompleteAt_of_compactSpace
  let F₁ : ℝ → UnitTangentBundle I M → ℝ :=
    fun t θ ↦ h (completeGeodesicFlow I M t θ.1).proj * ψ θ.1
  let F₁' : ℝ → UnitTangentBundle I M → ℝ := fun t θ ↦
    mvfderiv I h (completeGeodesicFlow I M t θ.1).proj (completeGeodesicFlow I M t θ.1).2 * ψ θ.1
  have hgrad_cont : Continuous (fun z : TangentBundle I M ↦ mvfderiv I h z.proj z.2) := by
    have _ : IsManifold I ((0 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
    have _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have hgr := (contMDiff_mgradient (I := I) (n := (0 : ℕ∞ω))
      (by rwa [zero_add] : ContMDiff I 𝓘(ℝ) ((0 : ℕ∞ω) + 1) h)).continuous
    simpa only [inner_mgradient] using
      Continuous.inner_bundle (E := fun x : M ↦ TangentSpace I x) (b := TotalSpace.proj)
        (hgr.comp (FiberBundle.continuous_proj E (TangentSpace I))) continuous_id
  have hF₁'_joint : Continuous (fun p : ℝ × UnitTangentBundle I M ↦ F₁' p.1 p.2) :=
    (hgrad_cont.comp ((continuous_completeGeodesicFlow hcomp).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))).mul
      (hψ_sm.continuous.comp (continuous_subtype_val.comp continuous_snd))
  obtain ⟨M₁, hM₁⟩ :=
    (((isCompact_Icc (a := (-1 : ℝ)) (b := (1 : ℝ))).prod isCompact_univ).image
      hF₁'_joint.norm).bddAbove
  have hF₁_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F₁ t) μ_SM :=
    Eventually.of_forall fun t ↦
      ((hh.continuous.comp ((FiberBundle.continuous_proj E (TangentSpace I)).comp
        ((continuous_completeGeodesicFlow hcomp).comp
          (continuous_const.prodMk continuous_subtype_val)))).mul
        (hψ_sm.continuous.comp continuous_subtype_val)).aestronglyMeasurable
  have hF₁_int : Integrable (F₁ 0) μ_SM := by
    have hcont : Continuous (F₁ 0) :=
      ((hh.continuous.comp ((FiberBundle.continuous_proj E (TangentSpace I)).comp
        ((continuous_completeGeodesicFlow hcomp).comp
          (continuous_const.prodMk continuous_subtype_val)))).mul
        (hψ_sm.continuous.comp continuous_subtype_val))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF₁'_meas : AEStronglyMeasurable (F₁' 0) μ_SM :=
    (hF₁'_joint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hF₁_bound : ∀ᵐ θ ∂μ_SM, ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖F₁' t θ‖ ≤ M₁ :=
    ae_of_all _ fun θ t ht ↦ by
      have htabs : |t| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
      exact hM₁ ⟨(t, θ), ⟨⟨by linarith [abs_lt.mp htabs],
        by linarith [abs_lt.mp htabs]⟩, mem_univ θ⟩, rfl⟩
  have hF₁_deriv : ∀ᵐ θ ∂μ_SM, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun s ↦ F₁ s θ) (F₁' t θ) t :=
    ae_of_all _ fun θ t _ ↦ (hasDerivAt_comp_completeGeodesicFlow_proj hh θ.1 t).mul_const (ψ θ.1)
  have hderiv₁ := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) hF₁_meas hF₁_int hF₁'_meas hF₁_bound
    (integrable_const M₁) hF₁_deriv).2
  let F₂ : ℝ → UnitTangentBundle I M → ℝ :=
    fun t θ ↦ h θ.1.proj * ψ (completeGeodesicFlow I M (-t) θ.1)
  let F₂' : ℝ → UnitTangentBundle I M → ℝ :=
    fun t θ ↦ -(h θ.1.proj * Dψ (completeGeodesicFlow I M (-t) θ.1))
  have hF₂'_joint : Continuous (fun p : ℝ × UnitTangentBundle I M ↦ F₂' p.1 p.2) :=
    ((hh.continuous.comp ((FiberBundle.continuous_proj E (TangentSpace I)).comp
      (continuous_subtype_val.comp continuous_snd))).mul
      (hDψ_cont.comp ((continuous_completeGeodesicFlow hcomp).comp
        (continuous_fst.neg.prodMk (continuous_subtype_val.comp continuous_snd))))).neg
  obtain ⟨M₂, hM₂⟩ :=
    (((isCompact_Icc (a := (-1 : ℝ)) (b := (1 : ℝ))).prod isCompact_univ).image
      hF₂'_joint.norm).bddAbove
  have hF₂_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F₂ t) μ_SM :=
    Eventually.of_forall fun t ↦
      ((hh.continuous.comp ((FiberBundle.continuous_proj E (TangentSpace I)).comp
        continuous_subtype_val)).mul (hψ_sm.continuous.comp
          ((continuous_completeGeodesicFlow hcomp).comp
            (continuous_const.neg.prodMk continuous_subtype_val)))).aestronglyMeasurable
  have hF₂_int : Integrable (F₂ 0) μ_SM := by
    have hcont : Continuous (F₂ 0) :=
      ((hh.continuous.comp ((FiberBundle.continuous_proj E (TangentSpace I)).comp
        continuous_subtype_val)).mul (hψ_sm.continuous.comp
          ((continuous_completeGeodesicFlow hcomp).comp
            (continuous_const.prodMk continuous_subtype_val))))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF₂'_meas : AEStronglyMeasurable (F₂' 0) μ_SM :=
    (hF₂'_joint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hF₂_bound : ∀ᵐ θ ∂μ_SM, ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖F₂' t θ‖ ≤ M₂ :=
    ae_of_all _ fun θ t ht ↦ by
      have htabs : |t| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
      exact hM₂ ⟨(t, θ), ⟨⟨by linarith [abs_lt.mp htabs],
        by linarith [abs_lt.mp htabs]⟩, mem_univ θ⟩, rfl⟩
  have hF₂_deriv : ∀ᵐ θ ∂μ_SM, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun s ↦ F₂ s θ) (F₂' t θ) t := by
    refine ae_of_all _ fun θ t _ ↦ ?_
    have hcomp_t : HasDerivAt (fun s : ℝ ↦ ψ (completeGeodesicFlow I M (-s) θ.1))
        (-Dψ (completeGeodesicFlow I M (-t) θ.1)) t := by
      have h1 := (hasDerivAt_comp_completeGeodesicFlow (hψ_sm.of_le (by simp)) θ.1 (-t)).comp t
        (hasDerivAt_neg t)
      rw [mul_neg_one] at h1
      exact h1
    simpa only [F₂, F₂', mul_neg] using hcomp_t.const_mul (h θ.1.proj)
  have hderiv₂ := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) hF₂_meas hF₂_int hF₂'_meas hF₂_bound
    (integrable_const M₂) hF₂_deriv).2
  have hF_eq : (fun t ↦ ∫ θ, F₁ t θ ∂μ_SM) = fun t ↦ ∫ θ, F₂ t θ ∂μ_SM := by
    ext t
    have hinv := integral_unitTangentLiouvilleMeasure_comp_unitGeodesicFlow
      (I := I) (M := M) hd hcomp (-t) (fun θ ↦ h (completeGeodesicFlow I M t θ.1).proj * ψ θ.1)
    rw [← hinv]
    refine integral_congr_ae (.of_forall fun θ ↦ ?_)
    dsimp only [F₁, F₂]
    have hadd : completeGeodesicFlow I M t (unitGeodesicFlow I M (-t) θ).1 = θ.1 := by
      rw [unitGeodesicFlow_val, ← completeGeodesicFlow_add hcomp, add_neg_cancel,
        completeGeodesicFlow_zero]
    rw [hadd, unitGeodesicFlow_val]
  have hderiv_eq : ∫ θ, F₁' 0 θ ∂μ_SM = ∫ θ, F₂' 0 θ ∂μ_SM := by
    rw [hF_eq] at hderiv₁
    exact hderiv₁.unique hderiv₂
  have hF₁'_eval : ∫ θ, F₁' 0 θ ∂μ_SM =
      -(roundSphereVolume (Module.finrank ℝ E - 1) *
        ∫ x, h x * divergence I (sphericalDualField X ε) x ∂vol) := by
    have hint_f : Integrable (fun θ : UnitTangentBundle I M ↦ F₁' 0 θ) μ_SM :=
      ((hF₁'_joint.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_unitTangentLiouvilleMeasure hint_f]
    have hfib : ∀ x : M,
        (let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
         have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
         ∫ w : sphere (0 : TangentSpace I x) 1,
           F₁' 0 ⟨⟨x, w.1⟩, (mem_unitTangentSet_iff I M).mpr (mem_sphere_zero_iff_norm.mp w.2)⟩
           ∂Measure.toSphere (volume : Measure (TangentSpace I x))) =
        roundSphereVolume (Module.finrank ℝ E - 1) *
          mvfderiv I h x (sphericalDualField X ε x) := fun x ↦ by
      let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
      have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
      have hdim_x : 1 ≤ Module.finrank ℝ (TangentSpace I x) := by
        rwa [TauCeti.finrank_tangentSpace (I := I) x]
      have hid := integral_sphere_dualKernel_mul_inner hdim_x (X x) (mgradient I h x) hε
      rw [TauCeti.finrank_tangentSpace (I := I) x] at hid
      have hσ_pos : 0 < roundSphereVolume (Module.finrank ℝ E - 1) := roundSphereVolume_pos _
      have hid' : ∫ w : sphere (0 : TangentSpace I x) 1,
            testLift X ε ⟨x, w.1⟩ * ⟪mgradient I h x, w.1⟫_ℝ
            ∂Measure.toSphere (volume : Measure (TangentSpace I x)) =
          roundSphereVolume (Module.finrank ℝ E - 1) *
            (sphereDualProfile (Module.finrank ℝ E) (‖X x‖ ^ 2 / ε ^ 2) *
              ⟪X x, mgradient I h x⟫_ℝ) := by
        rw [← hid, ← mul_assoc, mul_inv_cancel₀ hσ_pos.ne', one_mul]; rfl
      have hcongr : (fun w : sphere (0 : TangentSpace I x) 1 ↦
            F₁' 0 ⟨⟨x, w.1⟩, (mem_unitTangentSet_iff I M).mpr (mem_sphere_zero_iff_norm.mp w.2)⟩) =
          fun w : sphere (0 : TangentSpace I x) 1 ↦
            testLift X ε ⟨x, w.1⟩ * ⟪mgradient I h x, w.1⟫_ℝ := by
        ext w
        dsimp only [F₁']
        rw [completeGeodesicFlow_zero, inner_mgradient, mul_comm]
      rw [hcongr, hid', sphericalDualField_def]
      congr 1
      rw [← inner_mgradient, real_inner_comm (mgradient I h x), real_inner_smul_right]
    simp_rw [hfib]
    rw [integral_const_mul]
    have _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    have _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have hZ_sm : ContMDiff I I.tangent 1
        (fun y ↦ (⟨y, sphericalDualField X ε y⟩ : TangentBundle I M)) :=
      contMDiff_sphericalDualField hd (hX.of_le (by simp)) ε
    rw [integral_mul_divergence_of_hasCompactSupport_right hh hZ_sm
      (HasCompactSupport.of_compactSpace _)]
    ring
  have hF₂'_eval : ∫ θ, F₂' 0 θ ∂μ_SM =
      -∫ θ : UnitTangentBundle I M,
        h θ.1.proj * mvfderiv I.tangent (testLift X ε) θ.1 (geodesicSpray I M θ.1) ∂μ_SM := by
    simp only [F₂', neg_zero, completeGeodesicFlow_zero, integral_neg]; rfl
  rw [hF₁'_eval, hF₂'_eval] at hderiv_eq
  linarith

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma continuous_sphereFiberAvg_of_continuous_tangentBundle
    {G : TangentBundle I M → ℝ} (hG : Continuous G) :
    Continuous fun x : M ↦
      (let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
       have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
       ∫ w : sphere (0 : TangentSpace I x) 1, G ⟨x, w.1⟩
         ∂Measure.toSphere (volume : Measure (TangentSpace I x))) := by
  set V := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  set SV := sphere (0 : V) 1
  set μ₀ := Measure.toSphere (volume : Measure V)
  let F : M → ℝ := fun x ↦
    let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
    have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
    ∫ w : sphere (0 : TangentSpace I x) 1, G ⟨x, w.1⟩
      ∂Measure.toSphere (volume : Measure (TangentSpace I x))
  rw [continuous_iff_continuousAt]
  intro x₀
  let e := trivializationAt E (TangentSpace I) x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let Ψ : e.baseSet × SV → TangentBundle I M := fun p ↦
    TotalSpace.mk' E p.1.1 ((e.orthonormalFrame (Module.finBasis ℝ E)
      (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ) p.1) p.2.1)
  have hΨ_cont : Continuous Ψ :=
    (continuous_mk_orthonormalFrame (I := I) (M := M) x₀).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  let Φ : e.baseSet → ℝ := fun p ↦ ∫ u : SV, G (Ψ (p, u)) ∂μ₀
  have hΦ_cont : Continuous Φ := by
    rw [continuous_iff_continuousAt]
    intro p₀
    have hcomp_cont : Continuous fun q : e.baseSet × SV ↦ G (Ψ q) := hG.comp hΨ_cont
    have h_bdd : BddAbove ((fun u : SV ↦ |G (Ψ (p₀, u))|) '' univ) :=
      (isCompact_univ.image (hcomp_cont.comp (continuous_const.prodMk continuous_id)).abs).bddAbove
    let M₀ : ℝ := max (sSup ((fun u : SV ↦ |G (Ψ (p₀, u))|) '' univ)) 0 + 1
    have h_loc : ∀ u : SV, ∃ (U : Set e.baseSet) (W : Set SV),
        IsOpen U ∧ IsOpen W ∧ p₀ ∈ U ∧ u ∈ W ∧
          ∀ p ∈ U, ∀ v ∈ W, |G (Ψ (p, v))| < M₀ := fun u ↦ by
      have h_le : |G (Ψ (p₀, u))| < M₀ := by
        have h1 : |G (Ψ (p₀, u))| ≤ sSup ((fun u : SV ↦ |G (Ψ (p₀, u))|) '' univ) :=
          le_csSup h_bdd (mem_image_of_mem _ (mem_univ u))
        linarith [le_max_left (sSup ((fun u : SV ↦ |G (Ψ (p₀, u))|) '' univ)) 0]
      have hev : ∀ᶠ q : e.baseSet × SV in 𝓝 (p₀, u), |G (Ψ q)| < M₀ :=
        hcomp_cont.abs.continuousAt.eventually (gt_mem_nhds h_le)
      rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev
      obtain ⟨U₀, hU₀, W₀, hW₀, hUW⟩ := hev
      obtain ⟨U, hU_sub, hU_open, hp₀U⟩ := _root_.mem_nhds_iff.mp hU₀
      obtain ⟨W, hW_sub, hW_open, huW⟩ := _root_.mem_nhds_iff.mp hW₀
      exact ⟨U, W, hU_open, hW_open, hp₀U, huW, fun p hp v hv ↦ hUW (hU_sub hp) (hW_sub hv)⟩
    choose U W hU_open hW_open hp₀U huW h_bound using h_loc
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W hW_open
      (fun u _ ↦ mem_iUnion.mpr ⟨u, huW u⟩)
    let U₀ : Set e.baseSet := ⋂ u ∈ s, U u
    have hU₀_nhds : U₀ ∈ 𝓝 p₀ :=
      (isOpen_biInter_finset fun u _ ↦ hU_open u).mem_nhds (mem_biInter fun u _ ↦ hp₀U u)
    refine continuousAt_of_dominated (bound := fun _ ↦ M₀) ?_ ?_ (integrable_const M₀) ?_
    · exact Eventually.of_forall fun p ↦
        (hcomp_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · filter_upwards [hU₀_nhds] with p hp
      refine ae_of_all _ fun v ↦ ?_
      obtain ⟨u, hu_s, hvW⟩ := mem_iUnion₂.mp (hs (mem_univ v))
      rw [Real.norm_eq_abs]
      exact (h_bound u p (Set.mem_iInter₂.mp hp u hu_s) v hvW).le
    · exact ae_of_all _ fun v ↦
        (hcomp_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hF_eq : ∀ p : e.baseSet, F p.1 = Φ p := fun p ↦ by
    dsimp only [F, Φ, Ψ]
    let _ : MeasurableSpace (TangentSpace I p.1) := borel (TangentSpace I p.1)
    have _ : BorelSpace (TangentSpace I p.1) := ⟨rfl⟩
    exact (integral_toSphere_linearIsometryEquiv
      (e.orthonormalFrame (Module.finBasis ℝ E)
        (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ) p)
      (fun w ↦ G ⟨p.1, w.1⟩)).symm
  have hF_on : ContinuousOn F e.baseSet :=
    continuousOn_iff_continuous_domRestrict.mpr
      (hΦ_cont.congr fun p ↦ by simp only [Set.domRestrict_apply]; exact (hF_eq p).symm)
  exact hF_on.continuousAt (e.open_baseSet.mem_nhds hx₀)

private lemma divergence_sphericalDualField_eq_sphereFiberAvg
    [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
    (hd : 1 ≤ Module.finrank ℝ E)
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {ε : ℝ} (hε : 0 < ε) (x : M) :
    roundSphereVolume (Module.finrank ℝ E - 1) * divergence I (sphericalDualField X ε) x =
      (let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
       have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
       ∫ w : sphere (0 : TangentSpace I x) 1,
         mvfderiv I.tangent (testLift X ε) ⟨x, w.1⟩ (geodesicSpray I M ⟨x, w.1⟩)
         ∂Measure.toSphere (volume : Measure (TangentSpace I x))) := by
  let _ : BorelSpace (UnitTangentBundle I M) :=
    Subtype.borelSpace (fun z : TangentBundle I M ↦ z ∈ unitTangentSet I M)
  let _ : IsFiniteMeasure (unitTangentLiouvilleMeasure I M) := inferInstance
  let μ_SM := unitTangentLiouvilleMeasure I M
  let vol := riemannianVolume I M
  let Dψ : TangentBundle I M → ℝ := fun z ↦
    mvfderiv I.tangent (testLift X ε) z (geodesicSpray I M z)
  have hDψ_cont : Continuous Dψ := continuous_mvfderiv_testLift_spray hX hε
  let A : M → ℝ := fun y ↦
    roundSphereVolume (Module.finrank ℝ E - 1) * divergence I (sphericalDualField X ε) y
  let B : M → ℝ := fun y ↦
    let _ : MeasurableSpace (TangentSpace I y) := borel (TangentSpace I y)
    have _ : BorelSpace (TangentSpace I y) := ⟨rfl⟩
    ∫ w : sphere (0 : TangentSpace I y) 1, Dψ ⟨y, w.1⟩
      ∂Measure.toSphere (volume : Measure (TangentSpace I y))
  have hA_cont : Continuous A := by
    have _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    have _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have hZ_sm : ContMDiff I I.tangent (0 + 1)
        (fun y ↦ (⟨y, sphericalDualField X ε y⟩ : TangentBundle I M)) := by
      simpa using contMDiff_sphericalDualField hd (hX.of_le (by simp)) ε
    exact continuous_const.mul (contMDiff_divergence (n := 0) (m := ∞) (k := ∞)
      (by simp) (by simp) hZ_sm).continuous
  have hB_cont : Continuous B := continuous_sphereFiberAvg_of_continuous_tangentBundle hDψ_cont
  have horth : ∀ {h : M → ℝ}, ContMDiff I 𝓘(ℝ) 1 h →
      ∫ y, h y * (A y - B y) ∂vol = 0 := fun {h} hh ↦ by
    have h_eq := integral_mul_divergence_sphericalDualField hd hX hε hh
    have hint_sm : Integrable (fun θ : UnitTangentBundle I M ↦ h θ.1.proj * Dψ θ.1) μ_SM :=
      ((hh.continuous.comp ((FiberBundle.continuous_proj E (TangentSpace I)).comp
        continuous_subtype_val)).mul (hDψ_cont.comp continuous_subtype_val)
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h_rhs : ∫ θ : UnitTangentBundle I M, h θ.1.proj * Dψ θ.1 ∂μ_SM =
        ∫ y, h y * B y ∂vol := by
      rw [integral_unitTangentLiouvilleMeasure hint_sm]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      let _ : MeasurableSpace (TangentSpace I y) := borel (TangentSpace I y)
      have _ : BorelSpace (TangentSpace I y) := ⟨rfl⟩
      exact integral_const_mul (h y) (fun w : sphere (0 : TangentSpace I y) 1 ↦ Dψ ⟨y, w.1⟩)
    have hintA : Integrable (fun y ↦ h y * A y) vol :=
      (hh.continuous.mul hA_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hintB : Integrable (fun y ↦ h y * B y) vol :=
      (hh.continuous.mul hB_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h_int_eq : ∫ y, h y * A y ∂vol = ∫ y, h y * B y ∂vol := by
      calc ∫ y, h y * A y ∂vol
          = roundSphereVolume (Module.finrank ℝ E - 1) *
              ∫ y, h y * divergence I (sphericalDualField X ε) y ∂vol := by
              rw [← integral_const_mul]
              exact integral_congr_ae (.of_forall fun y ↦ by dsimp only [A]; ring)
        _ = ∫ θ : UnitTangentBundle I M, h θ.1.proj * Dψ θ.1 ∂μ_SM := h_eq
        _ = ∫ y, h y * B y ∂vol := h_rhs
    have hsub_eq : (fun y ↦ h y * (A y - B y)) = fun y ↦ h y * A y - h y * B y := by
      ext y; ring
    rw [hsub_eq, integral_sub hintA hintB, h_int_eq, sub_self]
  by_contra hne
  let c : ℝ := A x - B x
  have hc_pos : 0 < c * (A x - B x) := mul_self_pos.mpr (sub_ne_zero.mpr hne)
  let U : Set M := {y : M | 0 < c * (A y - B y)}
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_const.mul (hA_cont.sub hB_cont))
  obtain ⟨ρ, hρ_sub, hρ_U⟩ := exists_contDiffBump_extChartAt_subset (I := I) hU_open hc_pos
  let _ : MeasurableSpace E := extChartAtMeasurableSpaceE (E := E)
  have _ : BorelSpace E := extChartAtBorelSpaceE (E := E)
  have hρ_cs : HasCompactSupport (ρ : E → ℝ) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
      (by rw [← ρ.tsupport_eq]; exact subset_closure)
  obtain ⟨h, hh_sm, _, hh_supp, hh_eq⟩ :=
    exists_contMDiff_comp_extChartAt_symm_eq (I := I) (M := M) (n := ∞)
      ρ.contDiff hρ_cs (ρ.tsupport_eq ▸ hρ_sub)
  have hh_nn : ∀ y : M, 0 ≤ h y := fun y ↦ by
    by_cases hy : y ∈ (extChartAt I x).symm '' tsupport (ρ : E → ℝ)
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [hh_eq z (hρ_sub (ρ.tsupport_eq ▸ hz))]
      exact ρ.nonneg
    · exact (image_eq_zero_of_notMem_tsupport fun hmem ↦ hy (hh_supp hmem)).ge
  let φ : M → ℝ := fun y ↦ c * (h y * (A y - B y))
  have hφ_nn : ∀ y : M, 0 ≤ φ y := fun y ↦ by
    by_cases hy : y ∈ U
    · change 0 < c * (A y - B y) at hy
      exact (show φ y = h y * (c * (A y - B y)) by dsimp [φ]; ring) ▸
        mul_nonneg (hh_nn y) hy.le
    · have hnot : y ∉ tsupport h := fun hmem ↦ hy (hρ_U (by
        rw [← ρ.tsupport_eq]; exact hh_supp hmem))
      have h0 : h y = 0 := image_eq_zero_of_notMem_tsupport hnot
      simp [φ, h0]
  have hφ_int : Integrable φ vol :=
    (continuous_const.mul (hh_sm.continuous.mul (hA_cont.sub hB_cont))
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hφ_zero : ∫ y, φ y ∂vol = 0 := by
    change ∫ y, c * (h y * (A y - B y)) ∂vol = 0
    rw [integral_const_mul, horth (hh_sm.of_le (by simp)), mul_zero]
  have hφ_ae : φ =ᵐ[vol] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall hφ_nn) hφ_int).mp hφ_zero
  let V : Set M :=
    (extChartAt I x).source ∩ (extChartAt I x) ⁻¹' ball (extChartAt I x x) ρ.rIn
  have hV_open : IsOpen V := isOpen_extChartAt_preimage' x isOpen_ball
  have hV_pos : 0 < vol V :=
    pos_measure_of_isOpen_nonempty (I := I) (M := M) hV_open
      ⟨x, mem_extChartAt_source x, mem_ball_self ρ.rIn_pos⟩
  have hV_null : vol V = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.mp hφ_ae)
    have hy_cl : extChartAt I x y ∈ closedBall (extChartAt I x x) ρ.rOut :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall ρ.rIn_lt_rOut.le)) hy.2
    have hy_eq : h y = 1 := by
      have hsymm := hh_eq (extChartAt I x y) (hρ_sub hy_cl)
      rw [(extChartAt I x).left_inv hy.1] at hsymm
      rw [hsymm]
      exact ρ.one_of_mem_closedBall (ball_subset_closedBall hy.2)
    have hy_U : y ∈ U := hρ_U ⟨extChartAt I x y, hy_cl, (extChartAt I x).left_inv hy.1⟩
    change φ y ≠ 0
    have hpos : 0 < φ y := by
      dsimp only [φ]
      rw [hy_eq, one_mul]
      exact hy_U
    exact hpos.ne'
  exact hV_pos.ne' hV_null

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
private lemma integrable_comp_proj_unitTangentLiouvilleMeasure
    [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
    (hd : 1 ≤ Module.finrank ℝ E) {f : M → ℝ} (hf : Integrable f (riemannianVolume I M)) :
    Integrable (fun θ : UnitTangentBundle I M ↦ f θ.1.proj) (unitTangentLiouvilleMeasure I M) := by
  let _ : BorelSpace (UnitTangentBundle I M) :=
    Subtype.borelSpace (fun z : TangentBundle I M ↦ z ∈ unitTangentSet I M)
  let μ_SM := unitTangentLiouvilleMeasure I M
  let g := hf.aestronglyMeasurable.mk f
  have hfg := hf.aestronglyMeasurable.ae_eq_mk
  have hg_meas := hf.aestronglyMeasurable.measurable_mk
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hfg
  let πp : UnitTangentBundle I M → M := fun θ ↦ θ.1.proj
  have hπ_meas : Measurable πp :=
    ((FiberBundle.continuous_proj E (TangentSpace I)).comp continuous_subtype_val).measurable
  have hae_N : ∀ᵐ x ∂riemannianVolume I M, x ∉ N :=
    ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hN_zero)
  have hpre_zero : μ_SM (πp ⁻¹' N) = 0 := by
    refine unitTangentLiouvilleMeasure_apply_eq_zero (hN_meas.preimage hπ_meas) ?_
    filter_upwards [hae_N] with x hx
    let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
    have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
    exact ae_of_all _ fun w hw ↦ hx hw
  have hae_pre : ∀ᵐ θ ∂μ_SM, θ ∉ πp ⁻¹' N := by
    dsimp only [μ_SM]
    exact ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hpre_zero)
  have hae_SM : (fun θ : UnitTangentBundle I M ↦ f θ.1.proj) =ᵐ[μ_SM] fun θ ↦ g θ.1.proj :=
    hae_pre.mono fun θ hθ ↦ not_not.mp fun hne ↦ hθ (hN_sub hne)
  refine ⟨(hg_meas.comp hπ_meas).aestronglyMeasurable.congr hae_SM.symm, ?_⟩
  have hfin_g : ∫⁻ θ : UnitTangentBundle I M, ‖g θ.1.proj‖ₑ ∂μ_SM < ⊤ := by
    change ∫⁻ θ : UnitTangentBundle I M, ((fun x ↦ ‖g x‖ₑ) ∘ πp) θ
      ∂unitTangentLiouvilleMeasure I M < ⊤
    rw [lintegral_unitTangentLiouvilleMeasure (hg_meas.eNorm.comp hπ_meas)]
    have hfib : ∀ x : M,
        (let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
         have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
         ∫⁻ w : sphere (0 : TangentSpace I x) 1,
           ((fun y ↦ ‖g y‖ₑ) ∘ πp)
             ⟨⟨x, w.1⟩, (mem_unitTangentSet_iff I M).mpr (mem_sphere_zero_iff_norm.mp w.2)⟩
           ∂Measure.toSphere (volume : Measure (TangentSpace I x))) =
        ENNReal.ofReal (roundSphereVolume (Module.finrank ℝ E - 1)) * ‖g x‖ₑ := fun x ↦ by
      let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
      have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
      dsimp only [Function.comp_apply, πp]
      rw [lintegral_const, toSphere_volume_apply_univ, TauCeti.finrank_tangentSpace (I := I) x,
        roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma (Module.finrank ℝ E - 1),
        show ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1 = (Module.finrank ℝ E : ℝ) by
          exact_mod_cast Nat.sub_add_cancel hd, mul_comm]
    rw [lintegral_congr hfib, lintegral_const_mul _ hg_meas.eNorm]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have h_en : ∫⁻ x, ‖g x‖ₑ ∂riemannianVolume I M = ∫⁻ x, ‖f x‖ₑ ∂riemannianVolume I M :=
      lintegral_congr_ae (hfg.symm.mono fun x hx ↦ by dsimp only [g]; rw [hx])
    rw [h_en]
    exact hf.2
  change ∫⁻ θ : UnitTangentBundle I M, ‖f θ.1.proj‖ₑ ∂μ_SM < ⊤
  have h_eq : ∫⁻ θ : UnitTangentBundle I M, ‖f θ.1.proj‖ₑ ∂μ_SM =
      ∫⁻ θ : UnitTangentBundle I M, ‖g θ.1.proj‖ₑ ∂μ_SM :=
    lintegral_congr_ae (hae_SM.mono fun θ hθ ↦ by dsimp only at hθ ⊢; rw [hθ])
  rwa [h_eq]

variable (I M) in
/-- **Single-scale geodesic difference-quotient lower bound for the spherical dual field:**
for `1 ≤ finrank ℝ E`, `C^∞` unit-bounded vector field `X`, scale `ε > 0`, and any `f ∈ L¹(M)`,
`ENNReal.ofReal (∫ f * div (sphericalDualField X ε) dV)` is at most
`liminf_{r → 0⁺} ENNReal.ofReal (Q_f(r))`. -/
theorem ofReal_integral_mul_divergence_sphericalDualField_le
    [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
    (hd : 1 ≤ Module.finrank ℝ E)
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hX1 : ∀ x, ‖X x‖ ≤ 1) {ε : ℝ} (hε : 0 < ε)
    {f : M → ℝ} (hf : Integrable f (riemannianVolume I M)) :
    ENNReal.ofReal (∫ x : M, f x * divergence I (sphericalDualField X ε) x
        ∂riemannianVolume I M) ≤
      liminf (fun r : ℝ ↦ ENNReal.ofReal (
        (roundSphereVolume (Module.finrank ℝ E - 1))⁻¹ * r⁻¹ *
          ∫ θ : UnitTangentBundle I M,
            |f (unitGeodesicFlow I M r θ).1.proj - f θ.1.proj|
            ∂unitTangentLiouvilleMeasure I M)) (𝓝[>] 0) := by
  let _ : BorelSpace (UnitTangentBundle I M) :=
    Subtype.borelSpace (fun z : TangentBundle I M ↦ z ∈ unitTangentSet I M)
  let _ : IsFiniteMeasure (unitTangentLiouvilleMeasure I M) := inferInstance
  have hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p := isGeodesicallyCompleteAt_of_compactSpace
  have hDψ_cont := continuous_mvfderiv_testLift_spray hX hε
  let μ_SM := unitTangentLiouvilleMeasure I M
  let vol := riemannianVolume I M
  let ψ := testLift X ε
  have hψ_sm : ContMDiff I.tangent 𝓘(ℝ) ∞ ψ := contMDiff_testLift hX hε
  let Dψ : TangentBundle I M → ℝ := fun z ↦ mvfderiv I.tangent ψ z (geodesicSpray I M z)
  have hf_proj_int : Integrable (fun θ : UnitTangentBundle I M ↦ f θ.1.proj) μ_SM :=
    integrable_comp_proj_unitTangentLiouvilleMeasure hd hf
  have hfD_int : Integrable (fun θ : UnitTangentBundle I M ↦ f θ.1.proj * Dψ θ.1) μ_SM := by
    obtain ⟨C_D, hC_D⟩ := ((isCompact_univ (X := UnitTangentBundle I M)).image
      (hDψ_cont.comp continuous_subtype_val).norm).bddAbove
    exact (hf_proj_int.bdd_mul (hDψ_cont.comp continuous_subtype_val).aestronglyMeasurable
      (ae_of_all _ fun θ ↦ hC_D ⟨θ, mem_univ θ, rfl⟩)).congr
      (ae_of_all _ fun _ ↦ mul_comm _ _)
  have h_lhs_eq : (roundSphereVolume (Module.finrank ℝ E - 1))⁻¹ *
        ∫ θ : UnitTangentBundle I M, f θ.1.proj * Dψ θ.1 ∂μ_SM =
      ∫ x : M, f x * divergence I (sphericalDualField X ε) x ∂vol := by
    rw [integral_unitTangentLiouvilleMeasure hfD_int, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
    have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
    dsimp only
    rw [integral_const_mul, mul_left_comm,
      ← divergence_sphericalDualField_eq_sphereFiberAvg hd hX hε x,
      inv_mul_cancel_left₀ (roundSphereVolume_pos _).ne']
  obtain ⟨M₀, hM₀⟩ := ((isCompact_univ (X := UnitTangentBundle I M)).image
    (hDψ_cont.comp continuous_subtype_val).norm).bddAbove
  let M_Dψ : ℝ := max M₀ 0
  have hM_Dψ_nn : 0 ≤ M_Dψ := le_max_right M₀ 0
  let Δ : ℝ → UnitTangentBundle I M → ℝ := fun r θ ↦
    (-r)⁻¹ * (ψ (completeGeodesicFlow I M (-r) θ.1) - ψ θ.1)
  have hΔ_bound : ∀ {r : ℝ}, 0 < r → ∀ θ : UnitTangentBundle I M, |Δ r θ| ≤ M_Dψ := by
    intro r hr θ
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := fun s : ℝ ↦ ψ (completeGeodesicFlow I M s θ.1)) (C := M_Dψ)
      (fun s _ ↦ (hasDerivAt_comp_completeGeodesicFlow (hψ_sm.of_le (by simp)) θ.1
        s).differentiableAt)
      (fun s _ ↦ by
        rw [(hasDerivAt_comp_completeGeodesicFlow (hψ_sm.of_le (by simp)) θ.1 s).deriv]
        change ‖Dψ (completeGeodesicFlow I M s θ.1)‖ ≤ M_Dψ
        rw [← unitGeodesicFlow_val (I := I) (M := M) s θ]
        exact (hM₀ ⟨unitGeodesicFlow I M s θ, mem_univ _, rfl⟩).trans (le_max_left M₀ 0))
      (convex_Icc (-r) 0)
      (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
    rw [completeGeodesicFlow_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      show |0 - -r| = r by rw [sub_neg_eq_add, zero_add, abs_of_pos hr]] at hmvt
    dsimp only [Δ]
    rw [abs_mul, abs_inv, abs_neg, abs_of_pos hr, ← Real.norm_eq_abs,
      norm_sub_rev (ψ (completeGeodesicFlow I M (-r) θ.1)) (ψ θ.1)]
    exact (mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr hr.le)).trans_eq
      (by rw [mul_comm M_Dψ r, inv_mul_cancel_left₀ hr.ne'])
  have hΔ_cont : ∀ r : ℝ, Continuous (Δ r) := fun r ↦
    continuous_const.mul ((hψ_sm.continuous.comp ((continuous_completeGeodesicFlow hcomp).comp
      (continuous_const.prodMk continuous_subtype_val))).sub
      (hψ_sm.continuous.comp continuous_subtype_val))
  have hΔ_tendsto : Tendsto
      (fun r : ℝ ↦ (roundSphereVolume (Module.finrank ℝ E - 1))⁻¹ *
        ∫ θ : UnitTangentBundle I M, f θ.1.proj * Δ r θ ∂μ_SM)
      (𝓝[>] 0) (𝓝 (∫ x : M, f x * divergence I (sphericalDualField X ε) x ∂vol)) := by
    rw [← h_lhs_eq]
    refine (tendsto_integral_filter_of_dominated_convergence (fun θ ↦ M_Dψ * |f θ.1.proj|)
      ?_ ?_ (hf_proj_int.norm.const_mul M_Dψ) ?_).const_mul _
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      exact (hf_proj_int.bdd_mul (hΔ_cont r).aestronglyMeasurable
        (ae_of_all _ fun θ ↦ (Real.norm_eq_abs _).symm ▸
          hΔ_bound hr.1 θ)).aestronglyMeasurable.congr (ae_of_all _ fun _ ↦ mul_comm _ _)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      refine ae_of_all _ fun θ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, mul_comm |f θ.1.proj|]
      exact mul_le_mul_of_nonneg_right (hΔ_bound hr.1 θ) (abs_nonneg _)
    · refine ae_of_all _ fun θ ↦ ?_
      have hd0 : HasDerivAt (fun s : ℝ ↦ ψ (completeGeodesicFlow I M s θ.1)) (Dψ θ.1) 0 := by
        have h0 := hasDerivAt_comp_completeGeodesicFlow (hψ_sm.of_le (by simp)) θ.1 0
        rw [completeGeodesicFlow_zero] at h0
        exact h0
      have hsl := hasDerivAt_iff_tendsto_slope.mp hd0
      have hneg : Tendsto (fun r : ℝ ↦ -r) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa only [neg_zero] using
            (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ neg_ne_zero.mpr hr.ne')
      have hlim := hsl.comp hneg
      have hcongr : (slope (fun s : ℝ ↦ ψ (completeGeodesicFlow I M s θ.1)) 0 ∘ fun r : ℝ ↦ -r) =
          fun r : ℝ ↦ Δ r θ := funext fun r ↦ by
        simp only [Function.comp_apply, slope, vsub_eq_sub, sub_zero,
          completeGeodesicFlow_zero, smul_eq_mul, Δ]
      rw [hcongr] at hlim
      exact tendsto_const_nhds.mul hlim
  have hΔ_le : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (roundSphereVolume (Module.finrank ℝ E - 1))⁻¹ *
          ∫ θ : UnitTangentBundle I M, f θ.1.proj * Δ r θ ∂μ_SM ≤
        (roundSphereVolume (Module.finrank ℝ E - 1))⁻¹ * r⁻¹ *
          ∫ θ : UnitTangentBundle I M,
            |f (unitGeodesicFlow I M r θ).1.proj - f θ.1.proj| ∂μ_SM := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have h2_int : Integrable (fun θ : UnitTangentBundle I M ↦ f θ.1.proj * ψ θ.1) μ_SM :=
      (hf_proj_int.bdd_mul (hψ_sm.continuous.comp continuous_subtype_val).aestronglyMeasurable
        (ae_of_all _ fun θ ↦ (Real.norm_eq_abs _).symm ▸ abs_testLift_le hX1 hε θ)).congr
        (ae_of_all _ fun _ ↦ mul_comm _ _)
    have hshift_int : Integrable (fun θ : UnitTangentBundle I M ↦
        f θ.1.proj * ψ (completeGeodesicFlow I M (-r) θ.1)) μ_SM :=
      (hf_proj_int.bdd_mul (hψ_sm.continuous.comp ((continuous_completeGeodesicFlow hcomp).comp
        (continuous_const.prodMk continuous_subtype_val))).aestronglyMeasurable
        (ae_of_all _ fun θ ↦ by
          rw [Real.norm_eq_abs]
          change |ψ (completeGeodesicFlow I M (-r) θ.1)| ≤ 1
          rw [← unitGeodesicFlow_val (-r) θ]
          exact abs_testLift_le hX1 hε (unitGeodesicFlow I M (-r) θ))).congr
        (ae_of_all _ fun _ ↦ mul_comm _ _)
    have hrew1 : ∫ θ : UnitTangentBundle I M, f θ.1.proj * Δ r θ ∂μ_SM =
        (-r)⁻¹ * ∫ θ : UnitTangentBundle I M,
          (f θ.1.proj * ψ (completeGeodesicFlow I M (-r) θ.1) - f θ.1.proj * ψ θ.1) ∂μ_SM := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun θ ↦ by dsimp only [Δ]; ring)
    have hrew2 : ∫ θ : UnitTangentBundle I M,
          f θ.1.proj * ψ (completeGeodesicFlow I M (-r) θ.1) ∂μ_SM =
        ∫ θ : UnitTangentBundle I M, f (unitGeodesicFlow I M r θ).1.proj * ψ θ.1 ∂μ_SM := by
      rw [← integral_unitTangentLiouvilleMeasure_comp_unitGeodesicFlow hd hcomp r
        (fun θ ↦ f θ.1.proj * ψ (completeGeodesicFlow I M (-r) θ.1))]
      refine integral_congr_ae (.of_forall fun θ ↦ ?_)
      have hadd : completeGeodesicFlow I M (-r) (unitGeodesicFlow I M r θ).1 = θ.1 := by
        rw [unitGeodesicFlow_val, ← completeGeodesicFlow_add hcomp, neg_add_cancel,
          completeGeodesicFlow_zero]
      change f (unitGeodesicFlow I M r θ).1.proj *
          ψ (completeGeodesicFlow I M (-r) (unitGeodesicFlow I M r θ).1) =
        f (unitGeodesicFlow I M r θ).1.proj * ψ θ.1
      rw [hadd]
    have hme : MeasurableEmbedding (unitGeodesicFlow I M r) := by
      have he : unitGeodesicFlow I M r = ⇑((unitTangentGeodesicFlow I M hcomp).toHomeomorph r) :=
        funext fun θ ↦ (unitTangentGeodesicFlow_apply hcomp r θ).symm
      rw [he]
      exact ((unitTangentGeodesicFlow I M hcomp).toHomeomorph r).measurableEmbedding
    have hf_r_int : Integrable (fun θ : UnitTangentBundle I M ↦
        f (unitGeodesicFlow I M r θ).1.proj) μ_SM :=
      (measurePreserving_unitGeodesicFlow hd hcomp r).integrable_comp_emb hme |>.mpr hf_proj_int
    have h2_r_int : Integrable (fun θ : UnitTangentBundle I M ↦
        f (unitGeodesicFlow I M r θ).1.proj * ψ θ.1) μ_SM :=
      (hf_r_int.bdd_mul (hψ_sm.continuous.comp continuous_subtype_val).aestronglyMeasurable
        (ae_of_all _ fun θ ↦ (Real.norm_eq_abs _).symm ▸ abs_testLift_le hX1 hε θ)).congr
        (ae_of_all _ fun _ ↦ mul_comm _ _)
    have hrew3 : ∫ θ : UnitTangentBundle I M,
          (f θ.1.proj * ψ (completeGeodesicFlow I M (-r) θ.1) - f θ.1.proj * ψ θ.1) ∂μ_SM =
        ∫ θ : UnitTangentBundle I M,
          (f (unitGeodesicFlow I M r θ).1.proj - f θ.1.proj) * ψ θ.1 ∂μ_SM := by
      rw [integral_sub hshift_int h2_int, hrew2, ← integral_sub h2_r_int h2_int]
      exact integral_congr_ae (.of_forall fun θ ↦ by ring)
    have hneg_le : -∫ θ : UnitTangentBundle I M,
          (f (unitGeodesicFlow I M r θ).1.proj - f θ.1.proj) * ψ θ.1 ∂μ_SM ≤
        ∫ θ : UnitTangentBundle I M,
          |f (unitGeodesicFlow I M r θ).1.proj - f θ.1.proj| ∂μ_SM := by
      rw [← integral_neg]
      refine integral_mono ((h2_r_int.sub h2_int).congr
          (ae_of_all _ fun θ ↦ by dsimp only [Pi.sub_apply]; ring)).neg
        (hf_r_int.sub hf_proj_int).norm fun θ ↦ ?_
      dsimp only [Pi.neg_apply]
      calc -((f (unitGeodesicFlow I M r θ).1.proj - f θ.1.proj) * ψ θ.1)
          ≤ |(f (unitGeodesicFlow I M r θ).1.proj - f θ.1.proj) * ψ θ.1| := neg_le_abs _
        _ = |f (unitGeodesicFlow I M r θ).1.proj - f θ.1.proj| * |ψ θ.1| := abs_mul _ _
        _ ≤ |f (unitGeodesicFlow I M r θ).1.proj - f θ.1.proj| * 1 :=
            mul_le_mul_of_nonneg_left (abs_testLift_le hX1 hε θ) (abs_nonneg _)
        _ = |f (unitGeodesicFlow I M r θ).1.proj - f θ.1.proj| := mul_one _
    have hσ_nn : 0 ≤ (roundSphereVolume (Module.finrank ℝ E - 1))⁻¹ :=
      inv_nonneg.mpr (roundSphereVolume_pos _).le
    rw [hrew1, hrew3, inv_neg, neg_mul]
    have hprod_le : r⁻¹ * -∫ θ : UnitTangentBundle I M,
          (f (unitGeodesicFlow I M r θ).1.proj - f θ.1.proj) * ψ θ.1 ∂μ_SM ≤
        r⁻¹ * ∫ θ : UnitTangentBundle I M,
          |f (unitGeodesicFlow I M r θ).1.proj - f θ.1.proj| ∂μ_SM :=
      mul_le_mul_of_nonneg_left hneg_le (inv_nonneg.mpr hr.le)
    calc (roundSphereVolume (Module.finrank ℝ E - 1))⁻¹ *
          -(r⁻¹ * ∫ θ : UnitTangentBundle I M,
            (f (unitGeodesicFlow I M r θ).1.proj - f θ.1.proj) * ψ θ.1 ∂μ_SM)
        = (roundSphereVolume (Module.finrank ℝ E - 1))⁻¹ * (r⁻¹ * -∫ θ : UnitTangentBundle I M,
            (f (unitGeodesicFlow I M r θ).1.proj - f θ.1.proj) * ψ θ.1 ∂μ_SM) := by ring
      _ ≤ (roundSphereVolume (Module.finrank ℝ E - 1))⁻¹ * (r⁻¹ * ∫ θ : UnitTangentBundle I M,
            |f (unitGeodesicFlow I M r θ).1.proj - f θ.1.proj| ∂μ_SM) :=
          mul_le_mul_of_nonneg_left hprod_le hσ_nn
      _ = (roundSphereVolume (Module.finrank ℝ E - 1))⁻¹ * r⁻¹ * ∫ θ : UnitTangentBundle I M,
            |f (unitGeodesicFlow I M r θ).1.proj - f θ.1.proj| ∂μ_SM := by ring
  have hENN_lim : Tendsto (fun r : ℝ ↦ ENNReal.ofReal
      ((roundSphereVolume (Module.finrank ℝ E - 1))⁻¹ *
        ∫ θ : UnitTangentBundle I M, f θ.1.proj * Δ r θ ∂μ_SM)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (∫ x : M, f x * divergence I (sphericalDualField X ε) x ∂vol))) :=
    (ENNReal.continuous_ofReal.continuousAt.tendsto).comp hΔ_tendsto
  rw [← hENN_lim.liminf_eq]
  exact liminf_le_liminf (hΔ_le.mono fun r hr ↦ ENNReal.ofReal_le_ofReal hr)

end SprayBridgeThms
end SprayBridge

end RiemannianBV
