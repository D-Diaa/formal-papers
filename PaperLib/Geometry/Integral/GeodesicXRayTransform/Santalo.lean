module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
public import PaperLib.Geometry.Integral.GeodesicXRayTransform.Basic

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Geodesic Ray Bundles, Liouville Integrals, and Santaló's Formula

Phase-space Liouville–Santaló integration on smooth finite-dimensional Riemannian manifolds:
1. Parameterized geodesic ray bundles
   `PaperLib.Geometry.Integral.GeodesicXRayTransform.GeodesicRayBundle`, Euclidean unit-sphere
   surface area `PaperLib.Geometry.Integral.GeodesicXRayTransform.unitSphereSurfaceMeasure`, and
   Riemannian unit-sphere fiber and Liouville integrals
   (`PaperLib.Geometry.Integral.GeodesicXRayTransform.riemannianSphereFiberLIntegral`,
   `PaperLib.Geometry.Integral.GeodesicXRayTransform.liouvilleLIntegral`).
2. Identification
   `PaperLib.Geometry.Integral.GeodesicXRayTransform.riemannianVolume_vectorSpace_eq_volume` of
   `TauCeti.riemannianVolume` with Haar–Lebesgue `volume` on finite-dimensional real inner product
   spaces.
3. Boundary-to-boundary ray bundles
   `PaperLib.Geometry.Integral.GeodesicXRayTransform.IsBoundaryGeodesicRayBundle`, Santaló
   geodesic ray bundles `PaperLib.Geometry.Integral.GeodesicXRayTransform.IsSantaloRayBundle`,
   finiteness and open-set positivity of `R.baseMeasure`, and footpoint-scalar Santaló formulas in
   both `ℝ≥0∞` and real Bochner forms.

## Main declarations

All declarations below live in `namespace PaperLib.Geometry.Integral.GeodesicXRayTransform`:

* `GeodesicRayBundle`, `unitSphereSurfaceMeasure`, `riemannianSphereFiberLIntegral`,
  `liouvilleLIntegral`, `riemannianVolume_vectorSpace_eq_volume`
* `IsBoundaryGeodesicRayBundle`, `IsSantaloRayBundle`, `IsSantaloRayBundle.santalo_scalar`,
  `IsSantaloRayBundle.santalo_scalar_integral`,
  `IsSantaloRayBundle.isFiniteMeasure_baseMeasure`,
  `IsSantaloRayBundle.baseMeasure_pos_of_isOpen`

## References

* L. A. Santaló, *Integral Geometry and Geometric Probability*, Cambridge University Press, 2004.
* V. A. Sharafutdinov, *Integral Geometry of Tensor Fields*, De Gruyter, 1994.
* G. P. Paternain, M. Salo, and G. Uhlmann, *Geometric Inverse Problems*,
  Cambridge University Press, 2023.
-/

public noncomputable section

open Bundle CovariantDerivative MeasureTheory Metric Set TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace PaperLib.Geometry.Integral.GeodesicXRayTransform

/-! ### Geodesic Ray Bundles, Sphere Fiber Integrals, and Santaló Formula -/

/-- A **geodesic ray bundle** over `domain` in `M`, indexed by `Θ`, packages base and inward
measures, initial ray map, geodesic family, and exit time. -/
@[ext, grind]
structure GeodesicRayBundle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M]
    (Θ : Type*) [MeasurableSpace Θ] where
  /-- The underlying Riemannian boundary domain in `M`. -/
  domain : RiemannianBoundaryDomain M
  /-- The interior base measure on `M`. -/
  baseMeasure : Measure M
  /-- The inward boundary flux measure on `Θ`. -/
  inwardMeasure : Measure Θ
  /-- The initial phase-space map `Θ → TangentBundle I M` at entry time `0`. -/
  inwardRay : Θ → TangentBundle I M
  /-- The parameterized family of curves `Θ → ℝ → M`. -/
  geodesic : Θ → ℝ → M
  /-- The boundary exit time `Θ → ℝ` of each ray. -/
  exitTime : Θ → ℝ

namespace GeodesicRayBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M]
  {Θ : Type*} [MeasurableSpace Θ] (D : RiemannianBoundaryDomain M) (μ : Measure M) (ν : Measure Θ)
  (ι : Θ → TangentBundle I M) (γ : Θ → ℝ → M) (τ : Θ → ℝ)

@[simp]
theorem mk_domain : (mk (I := I) D μ ν ι γ τ).domain = D := rfl

@[simp]
theorem mk_baseMeasure : (mk (I := I) D μ ν ι γ τ).baseMeasure = μ := rfl

@[simp]
theorem mk_inwardMeasure : (mk (I := I) D μ ν ι γ τ).inwardMeasure = ν := rfl

@[simp]
theorem mk_inwardRay : (mk (I := I) D μ ν ι γ τ).inwardRay = ι := rfl

@[simp]
theorem mk_geodesic : (mk (I := I) D μ ν ι γ τ).geodesic = γ := rfl

@[simp]
theorem mk_exitTime : (mk (I := I) D μ ν ι γ τ).exitTime = τ := rfl

/-- The set of active inward ray parameters `{q : Θ | 0 < R.exitTime q}`. -/
@[expose] def activeInwardSet (R : GeodesicRayBundle I M Θ) : Set Θ :=
  {q | 0 < R.exitTime q}

/-- Definitional formula for `activeInwardSet`. -/
theorem activeInwardSet_def (R : GeodesicRayBundle I M Θ) :
    R.activeInwardSet = {q | 0 < R.exitTime q} := rfl

@[simp, grind =]
theorem mem_activeInwardSet_iff {R : GeodesicRayBundle I M Θ} {q : Θ} :
    q ∈ R.activeInwardSet ↔ 0 < R.exitTime q := Iff.rfl

end GeodesicRayBundle

section SphereLiouville

/-- Total spherical surface measure `|S^{d-1}|` of the unit sphere in `EuclideanSpace ℝ (Fin d)`
via `Measure.toSphere`. -/
@[expose] def unitSphereSurfaceMeasure (d : ℕ) : ℝ≥0∞ :=
  Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin d))) univ

/-- Definitional formula for `unitSphereSurfaceMeasure`. -/
theorem unitSphereSurfaceMeasure_def (d : ℕ) :
    unitSphereSurfaceMeasure d =
      Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin d))) univ := rfl

@[simp]
theorem unitSphereSurfaceMeasure_apply (d : ℕ) :
    Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin d))) univ =
      unitSphereSurfaceMeasure d := rfl

/-- Finiteness `unitSphereSurfaceMeasure d < ⊤` in every dimension `d : ℕ`. -/
theorem unitSphereSurfaceMeasure_lt_top (d : ℕ) : unitSphereSurfaceMeasure d < ⊤ :=
  unitSphereSurfaceMeasure_def d ▸ measure_lt_top _ _

/-- Strict positivity `0 < unitSphereSurfaceMeasure d` for `1 ≤ d`. -/
theorem unitSphereSurfaceMeasure_pos {d : ℕ} (hd : 1 ≤ d) : 0 < unitSphereSurfaceMeasure d := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    apply Module.nontrivial_of_finrank_pos (R := ℝ)
    rw [finrank_euclideanSpace_fin]
    omega
  rw [unitSphereSurfaceMeasure_def]
  exact Measure.measure_univ_pos.mpr (Measure.toSphere_ne_zero _)

/-- Strict positivity of `(unitSphereSurfaceMeasure d).toReal` for `1 ≤ d`. -/
theorem unitSphereSurfaceMeasure_toReal_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < (unitSphereSurfaceMeasure d).toReal :=
  ENNReal.toReal_pos (unitSphereSurfaceMeasure_pos hd).ne' (unitSphereSurfaceMeasure_lt_top d).ne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The **Riemannian unit-sphere fiber lower Lebesgue integral** at `p : M`. -/
@[expose] def riemannianSphereFiberLIntegral (F : TangentBundle I M → ℝ≥0∞) (p : M) : ℝ≥0∞ :=
  let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
  have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
  ∫⁻ v : Metric.sphere (0 : TangentSpace I p) 1,
    F ⟨p, (v : TangentSpace I p)⟩ ∂(Measure.toSphere (volume : Measure (TangentSpace I p)))

/-- Definitional formula for `riemannianSphereFiberLIntegral`. -/
theorem riemannianSphereFiberLIntegral_def (F : TangentBundle I M → ℝ≥0∞) (p : M) :
    riemannianSphereFiberLIntegral I F p =
      (let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
       have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
       ∫⁻ v : Metric.sphere (0 : TangentSpace I p) 1, F ⟨p, (v : TangentSpace I p)⟩
         ∂(Measure.toSphere (volume : Measure (TangentSpace I p)))) := rfl

/-- Integrating `z ↦ f z.proj` over the unit tangent sphere at `p` yields `|S^{d-1}| * f p`. -/
theorem riemannianSphereFiberLIntegral_comp_proj (f : M → ℝ≥0∞) (p : M) :
    riemannianSphereFiberLIntegral I (fun z ↦ f z.proj) p =
      unitSphereSurfaceMeasure (Module.finrank ℝ E) * f p := by
  let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
  have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
  dsimp only [riemannianSphereFiberLIntegral]
  rw [lintegral_const, mul_comm]
  congr 1
  let L : TangentSpace I p ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    ((stdOrthonormalBasis ℝ (TangentSpace I p)).reindex
      (finCongr (TauCeti.finrank_tangentSpace (I := I) p))).repr
  have hmap := LinearIsometryEquiv.map_toSphere L (volume : Measure (TangentSpace I p))
  rw [L.measurePreserving.map_eq] at hmap
  rw [unitSphereSurfaceMeasure_def, ← hmap,
    Measure.map_apply (L.continuous.measurable.subtype_map _) MeasurableSet.univ, preimage_univ]

/-- On any finite-dimensional real inner product space `V`, `riemannianSphereFiberLIntegral`
coincides with integration against `Measure.toSphere volume`. -/
theorem riemannianSphereFiberLIntegral_model_space
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (F : TangentBundle 𝓘(ℝ, V) V → ℝ≥0∞) (x : V) :
    riemannianSphereFiberLIntegral 𝓘(ℝ, V) F x = ∫⁻ v : Metric.sphere (0 : V) 1,
      F ⟨x, (NormedSpace.fromTangentSpace x).symm (v : V)⟩
        ∂(Measure.toSphere (volume : Measure V)) := by
  let _ : MeasurableSpace (TangentSpace 𝓘(ℝ, V) x) := borel (TangentSpace 𝓘(ℝ, V) x)
  have _ : BorelSpace (TangentSpace 𝓘(ℝ, V) x) := ⟨rfl⟩
  dsimp only [riemannianSphereFiberLIntegral]
  let L : TangentSpace 𝓘(ℝ, V) x ≃ₗᵢ[ℝ] V :=
    { toLinearEquiv := (NormedSpace.fromTangentSpace x).toLinearEquiv
      norm_map' := fun _ ↦ norm_tangentSpace_vectorSpace.symm }
  have hmap := LinearIsometryEquiv.map_toSphere L (volume : Measure (TangentSpace 𝓘(ℝ, V) x))
  rw [L.measurePreserving.map_eq] at hmap
  let g : Metric.sphere (0 : TangentSpace 𝓘(ℝ, V) x) 1 → Metric.sphere (0 : V) 1 :=
    Subtype.map L fun _ hu ↦ by simpa using hu
  have hg : MeasurableEmbedding g := Homeomorph.measurableEmbedding
    { toFun := g, invFun := Subtype.map L.symm fun _ hu ↦ by simpa using hu
      left_inv := fun u ↦ Subtype.ext (L.symm_apply_apply u)
      right_inv := fun u ↦ Subtype.ext (L.apply_symm_apply u)
      continuous_toFun := L.continuous.subtype_map _
      continuous_invFun := L.symm.continuous.subtype_map _ }
  rw [← hmap, hg.lintegral_map]
  rfl

/-- The **phase-space Liouville lower Lebesgue integral** on a geodesic ray bundle `R`. -/
@[expose] def liouvilleLIntegral [MeasurableSpace M] {Θ : Type*} [MeasurableSpace Θ]
    (R : GeodesicRayBundle I M Θ) (F : TangentBundle I M → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, riemannianSphereFiberLIntegral I F x ∂R.baseMeasure

/-- Definitional formula for `liouvilleLIntegral`. -/
theorem liouvilleLIntegral_def [MeasurableSpace M] {Θ : Type*} [MeasurableSpace Θ]
    (R : GeodesicRayBundle I M Θ) (F : TangentBundle I M → ℝ≥0∞) :
    liouvilleLIntegral I R F = ∫⁻ x, riemannianSphereFiberLIntegral I F x ∂R.baseMeasure := rfl

@[simp, grind =]
theorem liouvilleLIntegral_apply [MeasurableSpace M] {Θ : Type*} [MeasurableSpace Θ]
    (R : GeodesicRayBundle I M Θ) (F : TangentBundle I M → ℝ≥0∞) :
    (∫⁻ x, riemannianSphereFiberLIntegral I F x ∂R.baseMeasure) = liouvilleLIntegral I R F := rfl

end SphereLiouville

section RayBundlePredicates

/-- On any finite-dimensional real inner product space `V`, `TauCeti.riemannianVolume 𝓘(ℝ, V) V`
agrees identically with Haar–Lebesgue `volume : Measure V`. -/
theorem riemannianVolume_vectorSpace_eq_volume
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] :
    (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, V))
      (n := (∞ : ℕ∞ω)) (F := V) (V := fun x : V ↦ TangentSpace 𝓘(ℝ, V) x)
     TauCeti.riemannianVolume 𝓘(ℝ, V) V) = (volume : Measure V) := by
  have hms : (‹MeasurableSpace V›) = borel V := BorelSpace.measurable_eq
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, V))
    (n := (∞ : ℕ∞ω)) (F := V) (V := fun x : V ↦ TangentSpace 𝓘(ℝ, V) x)
  symm
  rw [TauCeti.eq_riemannianVolume_iff]
  intro α
  ext s hs
  rw [Measure.restrict_apply hs, TauCeti.chartRiemannianVolume_apply (I := 𝓘(ℝ, V)) α hs]
  have hsymm (x y v : V) :
      (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x).symmL ℝ y v = v := by
    rw [TangentBundle.symmL_model_space]
    rfl
  have hhaar := TauCeti.map_addHaar_eq_chartVolumeDensity_inv_smul_volume (I := 𝓘(ℝ, V)) (M := V)
    α (ContinuousLinearEquiv.refl ℝ V) fun v w ↦ by rw [hsymm, hsymm]; rfl
  have hdens (y : V) : TauCeti.chartVolumeDensity (I := 𝓘(ℝ, V)) α y =
      TauCeti.chartVolumeDensity (I := 𝓘(ℝ, V)) α α := by
    simp only [TauCeti.chartVolumeDensity_def]
    congr 2
    ext i j
    simp only [Riemannian.Tensor.chartGramMatrix_apply, Riemannian.Tensor.chartLocalFrame_eq_symmL,
      hsymm]
    rfl
  rw [show (chartAt V α).source = univ by simp, show (extChartAt 𝓘(ℝ, V) α).source = univ by simp,
    inter_univ, show (extChartAt 𝓘(ℝ, V) α) '' s = s by simp]
  simp_rw [hdens]
  rw [MeasureTheory.setLIntegral_const (μ := @Module.Basis.addHaar _ V _ _ _
    (TauCeti.extChartAtMeasurableSpaceE (E := V))
    (TauCeti.extChartAtBorelSpaceE (E := V)) (Module.finBasis ℝ V))]
  have hm := congrArg (fun μ : Measure V ↦ μ s) hhaar
  have hmeas : @Measurable V V (TauCeti.extChartAtMeasurableSpaceE (E := V)) ‹MeasurableSpace V›
      ⇑(ContinuousLinearEquiv.refl ℝ V) := fun _ ht ↦ by
    change MeasurableSet[borel V] _
    rwa [← hms]
  rw [Measure.map_apply hmeas hs] at hm
  change volume s = ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓘(ℝ, V)) α α) *
    (@Module.Basis.addHaar _ V _ _ _ (TauCeti.extChartAtMeasurableSpaceE (E := V))
      (TauCeti.extChartAtBorelSpaceE (E := V)) (Module.finBasis ℝ V)
      (⇑(ContinuousLinearEquiv.refl ℝ V) ⁻¹' s))
  rw [hm, smul_apply]
  have hpos := TauCeti.chartVolumeDensity_pos α
    (FiberBundle.mem_baseSet_trivializationAt V (TangentSpace 𝓘(ℝ, V)) α)
  change volume s = ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓘(ℝ, V)) α α) *
    (ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓘(ℝ, V)) α α)⁻¹ * volume s)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one,
    one_mul]

section BoundaryBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {Θ : Type*} [MeasurableSpace Θ]

/-- `R` is a **boundary-to-boundary geodesic ray bundle**. -/
@[expose] def IsBoundaryGeodesicRayBundle (R : GeodesicRayBundle I M Θ) : Prop :=
  MeasurableSet R.activeInwardSet ∧
    R.domain.inwardBoundarySet I ⊆ R.inwardRay '' R.activeInwardSet ∧
    Measurable (Function.uncurry R.geodesic) ∧ Measurable R.exitTime ∧
    ∀ q ∈ R.activeInwardSet, 0 < R.exitTime q ∧
      TotalSpace.mk' E (R.geodesic q 0)
        (curveVelocityWithin I (R.geodesic q) (Icc 0 (R.exitTime q)) 0) = R.inwardRay q ∧
      IsUnitSpeedGeodesicOn I (R.geodesic q) (Icc 0 (R.exitTime q)) ∧
      (∀ s ∈ Ioo 0 (R.exitTime q), R.geodesic q s ∈ R.domain.interiorSet) ∧
      R.geodesic q (R.exitTime q) ∈ R.domain.boundarySet

/-- Definitional formula for `isBoundaryGeodesicRayBundle`. -/
theorem isBoundaryGeodesicRayBundle_def (R : GeodesicRayBundle I M Θ) :
    IsBoundaryGeodesicRayBundle R = (MeasurableSet R.activeInwardSet ∧
      R.domain.inwardBoundarySet I ⊆ R.inwardRay '' R.activeInwardSet ∧
      Measurable (Function.uncurry R.geodesic) ∧ Measurable R.exitTime ∧
      ∀ q ∈ R.activeInwardSet, 0 < R.exitTime q ∧
        TotalSpace.mk' E (R.geodesic q 0)
          (curveVelocityWithin I (R.geodesic q) (Icc 0 (R.exitTime q)) 0) = R.inwardRay q ∧
        IsUnitSpeedGeodesicOn I (R.geodesic q) (Icc 0 (R.exitTime q)) ∧
        (∀ s ∈ Ioo 0 (R.exitTime q), R.geodesic q s ∈ R.domain.interiorSet) ∧
        R.geodesic q (R.exitTime q) ∈ R.domain.boundarySet) := rfl

@[grind =]
theorem isBoundaryGeodesicRayBundle_iff {R : GeodesicRayBundle I M Θ} :
    IsBoundaryGeodesicRayBundle R ↔ MeasurableSet R.activeInwardSet ∧
      R.domain.inwardBoundarySet I ⊆ R.inwardRay '' R.activeInwardSet ∧
      Measurable (Function.uncurry R.geodesic) ∧ Measurable R.exitTime ∧
      ∀ q ∈ R.activeInwardSet, 0 < R.exitTime q ∧
        TotalSpace.mk' E (R.geodesic q 0)
          (curveVelocityWithin I (R.geodesic q) (Icc 0 (R.exitTime q)) 0) = R.inwardRay q ∧
        IsUnitSpeedGeodesicOn I (R.geodesic q) (Icc 0 (R.exitTime q)) ∧
        (∀ s ∈ Ioo 0 (R.exitTime q), R.geodesic q s ∈ R.domain.interiorSet) ∧
        R.geodesic q (R.exitTime q) ∈ R.domain.boundarySet := Iff.rfl

section BoundaryBundleProps
variable {R : GeodesicRayBundle I M Θ}

/-- Measurability of `R.activeInwardSet` on a boundary geodesic ray bundle. -/
theorem IsBoundaryGeodesicRayBundle.measurableSet_activeInwardSet
    (h : IsBoundaryGeodesicRayBundle R) : MeasurableSet R.activeInwardSet := h.1

/-- Coverage of `R.domain.inwardBoundarySet I` by active inward rays. -/
theorem IsBoundaryGeodesicRayBundle.inwardBoundarySet_subset
    (h : IsBoundaryGeodesicRayBundle R) :
    R.domain.inwardBoundarySet I ⊆ R.inwardRay '' R.activeInwardSet := h.2.1

/-- Joint measurability of `(q, s) ↦ R.geodesic q s`. -/
theorem IsBoundaryGeodesicRayBundle.measurable_geodesic
    (h : IsBoundaryGeodesicRayBundle R) : Measurable (Function.uncurry R.geodesic) := h.2.2.1

/-- Measurability of `R.exitTime`. -/
theorem IsBoundaryGeodesicRayBundle.measurable_exitTime
    (h : IsBoundaryGeodesicRayBundle R) : Measurable R.exitTime := h.2.2.2.1

/-- Active-ray trajectory specification on `[0, R.exitTime q]`. -/
theorem IsBoundaryGeodesicRayBundle.active_spec
    (h : IsBoundaryGeodesicRayBundle R) {q : Θ} (hq : q ∈ R.activeInwardSet) :
    0 < R.exitTime q ∧ TotalSpace.mk' E (R.geodesic q 0)
      (curveVelocityWithin I (R.geodesic q) (Icc 0 (R.exitTime q)) 0) = R.inwardRay q ∧
      IsUnitSpeedGeodesicOn I (R.geodesic q) (Icc 0 (R.exitTime q)) ∧
      (∀ s ∈ Ioo 0 (R.exitTime q), R.geodesic q s ∈ R.domain.interiorSet) ∧
      R.geodesic q (R.exitTime q) ∈ R.domain.boundarySet := h.2.2.2.2 q hq

/-- Active rays map `[0, R.exitTime q]` into `R.domain.closureSet`. -/
theorem IsBoundaryGeodesicRayBundle.geodesic_mem_closureSet
    (h : IsBoundaryGeodesicRayBundle R) {q : Θ} (hq : q ∈ R.activeInwardSet)
    {t : ℝ} (ht : t ∈ Icc 0 (R.exitTime q)) :
    R.geodesic q t ∈ R.domain.closureSet := by
  obtain ⟨hpos, _, hgeo, hint, hbdy⟩ := h.active_spec hq
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · exact R.domain.boundarySet_subset_closureSet hbdy
  · rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
    · have hcl : (0 : ℝ) ∈ closure (Ioo 0 (R.exitTime q)) := by
        rw [closure_Ioo hpos.ne]
        exact left_mem_Icc.mpr hpos.le
      have hsub : closure (Ioo 0 (R.exitTime q)) ⊆ Icc 0 (R.exitTime q) := by
        rw [closure_Ioo hpos.ne]
      have himg : R.geodesic q '' Ioo 0 (R.exitTime q) ⊆ R.domain.closureSet := by
        rintro _ ⟨s, hs, rfl⟩
        exact subset_closure (hint s hs)
      exact (isClosed_closure.closure_subset_iff.mpr himg)
        ((hgeo.isGeodesicCurveOn.continuousOn.mono hsub).image_closure ⟨0, hcl, rfl⟩)
    · exact subset_closure (hint t ⟨ht_gt, ht_lt⟩)

/-- Measurability of the nonnegative chord integral along `R.geodesic`. -/
theorem measurable_chordLIntegral (hR : IsBoundaryGeodesicRayBundle R)
    {g : M → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun q : Θ ↦ ∫⁻ s in Ioc 0 (R.exitTime q), g (R.geodesic q s)) := by
  have hset : MeasurableSet {p : Θ × ℝ | p.2 ∈ Ioc 0 (R.exitTime p.1)} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hR.measurable_exitTime.comp measurable_fst))
  have hjoint : Measurable (fun p : Θ × ℝ ↦
      (if p.2 ∈ Ioc 0 (R.exitTime p.1) then (1 : ℝ≥0∞) else 0) * g (R.geodesic p.1 p.2)) :=
    (Measurable.ite hset measurable_const measurable_const).mul (hg.comp hR.measurable_geodesic)
  have hcongr : (fun q : Θ ↦ ∫⁻ s in Ioc 0 (R.exitTime q), g (R.geodesic q s)) =
      fun q : Θ ↦ ∫⁻ s : ℝ, (if s ∈ Ioc 0 (R.exitTime q) then (1 : ℝ≥0∞) else 0) *
        g (R.geodesic q s) := by
    funext q
    rw [← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : s ∈ Ioc 0 (R.exitTime q) <;> simp [hs]
  rw [hcongr]
  exact hjoint.lintegral_prod_right

end BoundaryBundleProps
end BoundaryBundle

section SantaloBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M]
  [SecondCountableTopology M] [BorelSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {Θ : Type*} [MeasurableSpace Θ]

/-- `R` is a **Santaló geodesic ray bundle** satisfying the Liouville–Santaló identity. -/
@[expose] def IsSantaloRayBundle (R : GeodesicRayBundle I M Θ) : Prop :=
  IsStrictConvexBoundaryDomain I R.domain ∧ IsNonTrappingDomain I R.domain ∧
    IsBoundaryGeodesicRayBundle R ∧
    R.baseMeasure =
      (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
        (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
       (TauCeti.riemannianVolume I M).restrict R.domain.interiorSet) ∧
    IsFiniteMeasure R.inwardMeasure ∧ R.inwardMeasure R.activeInwardSetᶜ = 0 ∧
    (∀ W : Set (TangentBundle I M), IsOpen W → (W ∩ R.domain.inwardBoundarySet I).Nonempty →
      ∃ A : Set Θ, MeasurableSet A ∧ A ⊆ R.inwardRay ⁻¹' W ∩ R.activeInwardSet ∧
        0 < R.inwardMeasure A) ∧
    ∀ F : TangentBundle I M → ℝ≥0∞, Measurable[borel (TangentBundle I M)] F →
      ∫⁻ q, (∫⁻ s in Ioc 0 (R.exitTime q),
        F ⟨R.geodesic q s, curveVelocity I (R.geodesic q) s⟩) ∂R.inwardMeasure =
        liouvilleLIntegral I R F

/-- Definitional formula for `isSantaloRayBundle`. -/
theorem isSantaloRayBundle_def (R : GeodesicRayBundle I M Θ) :
    IsSantaloRayBundle R =
      (IsStrictConvexBoundaryDomain I R.domain ∧ IsNonTrappingDomain I R.domain ∧
        IsBoundaryGeodesicRayBundle R ∧
        R.baseMeasure =
          (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
            (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
           (TauCeti.riemannianVolume I M).restrict R.domain.interiorSet) ∧
        IsFiniteMeasure R.inwardMeasure ∧ R.inwardMeasure R.activeInwardSetᶜ = 0 ∧
        (∀ W : Set (TangentBundle I M), IsOpen W → (W ∩ R.domain.inwardBoundarySet I).Nonempty →
          ∃ A : Set Θ, MeasurableSet A ∧ A ⊆ R.inwardRay ⁻¹' W ∩ R.activeInwardSet ∧
            0 < R.inwardMeasure A) ∧
        ∀ F : TangentBundle I M → ℝ≥0∞, Measurable[borel (TangentBundle I M)] F →
          ∫⁻ q, (∫⁻ s in Ioc 0 (R.exitTime q),
            F ⟨R.geodesic q s, curveVelocity I (R.geodesic q) s⟩) ∂R.inwardMeasure =
            liouvilleLIntegral I R F) := rfl

@[grind =]
theorem isSantaloRayBundle_iff {R : GeodesicRayBundle I M Θ} :
    IsSantaloRayBundle R ↔ IsStrictConvexBoundaryDomain I R.domain ∧
      IsNonTrappingDomain I R.domain ∧ IsBoundaryGeodesicRayBundle R ∧
      R.baseMeasure =
        (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
          (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
         (TauCeti.riemannianVolume I M).restrict R.domain.interiorSet) ∧
      IsFiniteMeasure R.inwardMeasure ∧ R.inwardMeasure R.activeInwardSetᶜ = 0 ∧
      (∀ W : Set (TangentBundle I M), IsOpen W → (W ∩ R.domain.inwardBoundarySet I).Nonempty →
        ∃ A : Set Θ, MeasurableSet A ∧ A ⊆ R.inwardRay ⁻¹' W ∩ R.activeInwardSet ∧
          0 < R.inwardMeasure A) ∧
      ∀ F : TangentBundle I M → ℝ≥0∞, Measurable[borel (TangentBundle I M)] F →
        ∫⁻ q, (∫⁻ s in Ioc 0 (R.exitTime q),
          F ⟨R.geodesic q s, curveVelocity I (R.geodesic q) s⟩) ∂R.inwardMeasure =
          liouvilleLIntegral I R F := Iff.rfl

section SantaloProps
variable {R : GeodesicRayBundle I M Θ}

/-- Strictly convex boundary domain of a Santaló ray bundle. -/
theorem IsSantaloRayBundle.isStrictConvexBoundaryDomain (h : IsSantaloRayBundle R) :
    IsStrictConvexBoundaryDomain I R.domain := h.1

/-- Non-trapping property of a Santaló ray bundle. -/
theorem IsSantaloRayBundle.isNonTrappingDomain (h : IsSantaloRayBundle R) :
    IsNonTrappingDomain I R.domain := h.2.1

/-- Boundary geodesic ray bundle property of a Santaló ray bundle. -/
theorem IsSantaloRayBundle.isBoundaryGeodesicRayBundle (h : IsSantaloRayBundle R) :
    IsBoundaryGeodesicRayBundle R := h.2.2.1

/-- Formula identifying `R.baseMeasure` with restricted `TauCeti.riemannianVolume`. -/
theorem IsSantaloRayBundle.baseMeasure_eq (h : IsSantaloRayBundle R) :
    R.baseMeasure =
      (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
        (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
       (TauCeti.riemannianVolume I M).restrict R.domain.interiorSet) := h.2.2.2.1

/-- Finiteness of `R.inwardMeasure`. -/
theorem IsSantaloRayBundle.isFiniteMeasure_inwardMeasure (h : IsSantaloRayBundle R) :
    IsFiniteMeasure R.inwardMeasure := h.2.2.2.2.1

/-- Inactive ray parameters have zero `R.inwardMeasure`. -/
theorem IsSantaloRayBundle.inwardMeasure_compl_activeInwardSet (h : IsSantaloRayBundle R) :
    R.inwardMeasure R.activeInwardSetᶜ = 0 := h.2.2.2.2.2.1

/-- Open subsets of `TangentBundle I M` meeting `inwardBoundarySet` carry positive inward flux. -/
theorem IsSantaloRayBundle.exists_measurableSet_inwardMeasure_pos (h : IsSantaloRayBundle R)
    {W : Set (TangentBundle I M)} (hW : IsOpen W)
    (hne : (W ∩ R.domain.inwardBoundarySet I).Nonempty) :
    ∃ A : Set Θ, MeasurableSet A ∧ A ⊆ R.inwardRay ⁻¹' W ∩ R.activeInwardSet ∧
      0 < R.inwardMeasure A := h.2.2.2.2.2.2.1 W hW hne

/-- Phase-space Liouville–Santaló identity for nonnegative Borel-measurable integrands. -/
theorem IsSantaloRayBundle.santalo_lintegral (h : IsSantaloRayBundle R)
    {F : TangentBundle I M → ℝ≥0∞} (hF : Measurable[borel (TangentBundle I M)] F) :
    ∫⁻ q, (∫⁻ s in Ioc 0 (R.exitTime q),
      F ⟨R.geodesic q s, curveVelocity I (R.geodesic q) s⟩) ∂R.inwardMeasure =
      liouvilleLIntegral I R F := h.2.2.2.2.2.2.2 F hF

/-- On a Santaló geodesic ray bundle, `R.baseMeasure` vanishes outside `R.domain.interiorSet`. -/
theorem IsSantaloRayBundle.baseMeasure_compl_interiorSet (h : IsSantaloRayBundle R) :
    R.baseMeasure R.domain.interiorSetᶜ = 0 := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
    (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
  rw [h.baseMeasure_eq, Measure.restrict_apply
    h.isStrictConvexBoundaryDomain.isOpen_interiorSet.isClosed_compl.measurableSet,
    compl_inter_self, measure_empty]

/-- Every open set `U ⊆ M` meeting `R.domain.interiorSet` has strictly positive `R.baseMeasure`. -/
theorem IsSantaloRayBundle.baseMeasure_pos_of_isOpen (h : IsSantaloRayBundle R)
    {U : Set M} (hU : IsOpen U) (hne : (U ∩ R.domain.interiorSet).Nonempty) :
    0 < R.baseMeasure U := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
    (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
  rw [h.baseMeasure_eq, Measure.restrict_apply hU.measurableSet]
  exact (hU.inter h.isStrictConvexBoundaryDomain.isOpen_interiorSet).measure_pos
    (TauCeti.riemannianVolume I M) hne

/-- The interior base measure `R.baseMeasure` of a Santaló geodesic ray bundle is nonzero. -/
theorem IsSantaloRayBundle.baseMeasure_ne_zero (h : IsSantaloRayBundle R) :
    R.baseMeasure ≠ 0 := by
  intro hzero
  have hpos : 0 < R.baseMeasure univ := h.baseMeasure_pos_of_isOpen isOpen_univ
    (by simpa only [univ_inter] using h.isStrictConvexBoundaryDomain.interiorSet_nonempty)
  rw [hzero] at hpos
  exact lt_irrefl 0 hpos

/-- **Footpoint-scalar Santaló formula (`ℝ≥0∞` form).** -/
theorem IsSantaloRayBundle.santalo_scalar (h : IsSantaloRayBundle R)
    {f : M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, (∫⁻ s in Ioc 0 (R.exitTime q), f (R.geodesic q s)) ∂R.inwardMeasure =
      unitSphereSurfaceMeasure (Module.finrank ℝ E) * ∫⁻ x, f x ∂R.baseMeasure := by
  have hproj : @Measurable (TangentBundle I M) M (borel (TangentBundle I M)) (borel M)
      TotalSpace.proj := ((Bundle.contMDiff_proj (n := (∞ : ℕ∞ω)) (IB := I) (F := E)
    (TangentSpace I)).continuous).borel_measurable
  have hms : (‹MeasurableSpace M›) = borel M := BorelSpace.measurable_eq
  have hF : Measurable[borel (TangentBundle I M)] (fun z : TangentBundle I M ↦ f z.proj) :=
    (hms ▸ hf : @Measurable M ℝ≥0∞ (borel M) _ f).comp hproj
  rw [h.santalo_lintegral hF, liouvilleLIntegral_def]
  simp_rw [riemannianSphereFiberLIntegral_comp_proj]
  exact lintegral_const_mul' _ _ (unitSphereSurfaceMeasure_lt_top _).ne

/-- On a Santaló geodesic ray bundle, `R.baseMeasure` is finite. -/
theorem IsSantaloRayBundle.isFiniteMeasure_baseMeasure (h : IsSantaloRayBundle R) :
    IsFiniteMeasure R.baseMeasure := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
    (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
  rw [h.baseMeasure_eq]
  refine ⟨?_⟩
  calc ((TauCeti.riemannianVolume I M).restrict R.domain.interiorSet) univ
      = TauCeti.riemannianVolume I M R.domain.interiorSet := Measure.restrict_apply_univ _
    _ ≤ TauCeti.riemannianVolume I M R.domain.closureSet :=
        measure_mono R.domain.interiorSet_subset_closureSet
    _ < ⊤ := h.isStrictConvexBoundaryDomain.isCompact_closureSet.measure_lt_top

/-- **Footpoint-scalar Santaló formula (real Bochner integral form).** For every bounded
measurable function `f : M → ℝ` on a Santaló geodesic ray bundle, the iterated chord
integral of `f` equals `|S^{d-1}| * ∫ x, f x ∂R.baseMeasure`. -/
theorem IsSantaloRayBundle.santalo_scalar_integral (h : IsSantaloRayBundle R)
    {f : M → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    ∫ q, (∫ s in Ioc 0 (R.exitTime q), f (R.geodesic q s)) ∂R.inwardMeasure =
      (unitSphereSurfaceMeasure (Module.finrank ℝ E)).toReal * ∫ x, f x ∂R.baseMeasure := by
  let _ := h.isFiniteMeasure_baseMeasure
  let _ := h.isFiniteMeasure_inwardMeasure
  let fPos : M → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x)
  let fNeg : M → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (-f x)
  have hfPos : Measurable fPos := hf.ennreal_ofReal
  have hfNeg : Measurable fNeg := hf.neg.ennreal_ofReal
  have hf_int_base : Integrable f R.baseMeasure :=
    Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  have hbase_pos_lt : (∫⁻ x, fPos x ∂R.baseMeasure) < ⊤ :=
    (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
      ((le_abs_self (f x)).trans (hC x))).trans_lt
      (by rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
  have hbase_neg_lt : (∫⁻ x, fNeg x ∂R.baseMeasure) < ⊤ :=
    (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
      ((neg_le_abs (f x)).trans (hC x))).trans_lt
      (by rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
  let gPos : Θ → ℝ≥0∞ := fun q ↦ ∫⁻ s in Ioc 0 (R.exitTime q), fPos (R.geodesic q s)
  let gNeg : Θ → ℝ≥0∞ := fun q ↦ ∫⁻ s in Ioc 0 (R.exitTime q), fNeg (R.geodesic q s)
  have hgPos_meas : Measurable gPos := measurable_chordLIntegral h.isBoundaryGeodesicRayBundle hfPos
  have hgNeg_meas : Measurable gNeg := measurable_chordLIntegral h.isBoundaryGeodesicRayBundle hfNeg
  have hgPos_lint := h.santalo_scalar hfPos
  have hgNeg_lint := h.santalo_scalar hfNeg
  have hgPos_lt : (∫⁻ q, gPos q ∂R.inwardMeasure) < ⊤ := by
    rw [hgPos_lint]
    exact ENNReal.mul_lt_top (unitSphereSurfaceMeasure_lt_top _) hbase_pos_lt
  have hgNeg_lt : (∫⁻ q, gNeg q ∂R.inwardMeasure) < ⊤ := by
    rw [hgNeg_lint]
    exact ENNReal.mul_lt_top (unitSphereSurfaceMeasure_lt_top _) hbase_neg_lt
  have hgPos_ae_lt : ∀ᵐ q ∂R.inwardMeasure, gPos q < ⊤ :=
    ae_lt_top hgPos_meas hgPos_lt.ne
  have hgNeg_ae_lt : ∀ᵐ q ∂R.inwardMeasure, gNeg q < ⊤ :=
    ae_lt_top hgNeg_meas hgNeg_lt.ne
  have hgPos_int : Integrable (fun q ↦ (gPos q).toReal) R.inwardMeasure :=
    integrable_toReal_of_lintegral_ne_top hgPos_meas.aemeasurable hgPos_lt.ne
  have hgNeg_int : Integrable (fun q ↦ (gNeg q).toReal) R.inwardMeasure :=
    integrable_toReal_of_lintegral_ne_top hgNeg_meas.aemeasurable hgNeg_lt.ne
  have hchord_eq : ∀ q : Θ,
      ∫ s in Ioc 0 (R.exitTime q), f (R.geodesic q s) = (gPos q).toReal - (gNeg q).toReal := by
    intro q
    have hq_meas : Measurable (fun s : ℝ ↦ f (R.geodesic q s)) :=
      hf.comp (h.isBoundaryGeodesicRayBundle.measurable_geodesic.comp
        (measurable_const.prodMk measurable_id))
    have hq_int : IntegrableOn (fun s ↦ f (R.geodesic q s)) (Ioc 0 (R.exitTime q)) volume :=
      Integrable.mono' (integrableOn_const (C := max C 0) measure_Ioc_lt_top.ne)
        hq_meas.aestronglyMeasurable
        (ae_of_all _ fun s ↦ (hC (R.geodesic q s)).trans (le_max_left C 0))
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hq_int
  simp_rw [hchord_eq]
  rw [integral_sub hgPos_int hgNeg_int,
    integral_toReal hgPos_meas.aemeasurable hgPos_ae_lt,
    integral_toReal hgNeg_meas.aemeasurable hgNeg_ae_lt,
    hgPos_lint, hgNeg_lint,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ← mul_sub,
    ← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf_int_base]

end SantaloProps
end SantaloBundle
end RayBundlePredicates

end PaperLib.Geometry.Integral.GeodesicXRayTransform
