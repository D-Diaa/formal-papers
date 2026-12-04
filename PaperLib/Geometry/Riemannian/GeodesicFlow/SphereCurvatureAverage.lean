/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.GeodesicFlow.LiouvilleMeasure
public import PaperLib.Geometry.Riemannian.ConjugateIndex

import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Sphere Curvature Averages, Geodesic-Flow Fubini Upgrades, and Polar Volume Bridges

Unit-sphere fiber trace identities for bilinear forms and Ricci curvature, the shifted Ricci
curvature `shiftedRicci` on `UnitTangentBundle I M` with negative-part fiber bounds, geodesic-flow
invariance and 1D/2D Fubini–Tonelli upgrades, geodesic sphere area `geodesicSphereArea` and
Liouville disintegration of `radialAreaDensity`, and closed-ball polar volume bridges up to
`firstConjugateTime`, formalized under standard Lean axioms.

## Main definitions

* `PaperLib.Geometry.Riemannian.shiftedRicci`: shifted Ricci curvature on `UnitTangentBundle I M`.
* `PaperLib.Geometry.Riemannian.geodesicSphereArea`: unit-sphere fiber integral of
  `radialAreaDensity`.

## Main results

* Fiber trace & shifted Ricci: `PaperLib.Geometry.Riemannian.integral_toSphere_bilin_diag`,
  `PaperLib.Geometry.Riemannian.integral_toSphere_ricciTensor`,
  `PaperLib.Geometry.Riemannian.continuous_shiftedRicci`,
  `PaperLib.Geometry.Riemannian.integral_toSphere_shiftedRicci`,
  `PaperLib.Geometry.Riemannian.negPart_scalarCurvature_sub_le_integral_toSphere`,
  `PaperLib.Geometry.Riemannian.lintegral_negPart_scalarCurvature_sub_lt_top`,
  `PaperLib.Geometry.Riemannian.integrable_negPart_scalarCurvature_sub`.
* Geodesic-flow invariance & Fubini upgrades:
  `PaperLib.Geometry.Riemannian.integrable_scalarCurvature_sub_of_integrable_shiftedRicci`,
  `PaperLib.Geometry.Riemannian.integral_shiftedRicci_eq`,
  `PaperLib.Geometry.Riemannian.integral_shiftedRicci_comp_unitGeodesicFlow_eq`,
  `PaperLib.Geometry.Riemannian.integrable_shiftedRicci_of_intervalIntegral_le`,
  `PaperLib.Geometry.Riemannian.integrable_shiftedRicci_of_triangleIntegral_le`.
* Geodesic sphere area & polar volume:
  `PaperLib.Geometry.Riemannian.continuous_radialAreaDensity_unitTangent`,
  `PaperLib.Geometry.Riemannian.continuous_geodesicSphereArea`,
  `PaperLib.Geometry.Riemannian.lintegral_unitTangentLiouvilleMeasure_radialAreaDensity`,
  `PaperLib.Geometry.Riemannian.integral_radialAreaDensity_eq_integral_geodesicSphereArea`,
  `PaperLib.Geometry.Riemannian.riemannianVolume_closedBall_eq_riemannianVolume_ball`,
  `PaperLib.Geometry.Riemannian.riemannianVolume_closedBall_le_lintegral_firstConjugateTime`,
  `PaperLib.Geometry.Riemannian.riemannianVolume_closedBall_le_lintegral_geodesicSphereArea`.

## References

* Isaac Chavel (2006), *Riemannian Geometry*, Cambridge University Press,
  doi:10.1017/cbo9780511616822.
* Gabriel P. Paternain (1999), *Geodesic Flows*, Birkhäuser, doi:10.1007/978-1-4612-1600-1.
* John M. Lee (2018), *Introduction to Riemannian Manifolds*, Springer,
  doi:10.1007/978-3-319-91755-9.
* Werner Ballmann, Misha Brin, and Patrick Eberlein (1985), *Structure of Manifolds of Nonpositive
  Curvature. I*, Annals of Mathematics, doi:10.2307/1971373.
* Gerhard Knieper (1998), *The Uniqueness of the Measure of Maximal Entropy for Geodesic Flows on
  Rank 1 Manifolds*, Annals of Mathematics, doi:10.2307/120995.
* Yakov B. Pesin (1977), *Characteristic Lyapunov exponents and smooth ergodic theory*, Russian
  Mathematical Surveys, doi:10.1070/rm1977v032n04abeh001639.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Metric Module Set
open PaperLib.Geometry.Integral.GeodesicXRayTransform TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal Topology

namespace PaperLib.Geometry.Riemannian

/-! ### Section 1: Unit-sphere fiber trace identities and `shiftedRicci` -/

section SphereBilinTrace

private abbrev toContRiem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
    (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)

private lemma continuous_mk_unitTangent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (p : M) :
    Continuous fun θ : Metric.sphere (0 : TangentSpace I p) 1 ↦
      (⟨⟨p, θ.1⟩, (mem_unitTangentSet_iff I M).mpr (mem_sphere_zero_iff_norm.mp θ.2)⟩ :
        UnitTangentBundle I M) :=
  Continuous.subtype_mk
    ((FiberBundle.continuous_totalSpaceMk E (TangentSpace I) p).comp continuous_subtype_val) _

private lemma sphereMeasurableEmbedding
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [MeasurableSpace W] [BorelSpace W] (Φ : V ≃ₗᵢ[ℝ] W) :
    MeasurableEmbedding (Subtype.map Φ fun (u : V) (hu : u ∈ Metric.sphere (0 : V) 1) ↦
      mem_sphere_zero_iff_norm.mpr (by rw [Φ.norm_map]; exact mem_sphere_zero_iff_norm.mp hu)) :=
  Homeomorph.measurableEmbedding
    { toFun := Subtype.map Φ fun _ hu ↦ by simpa [Φ.norm_map] using hu
      invFun := Subtype.map Φ.symm fun _ hu ↦ by simpa [Φ.symm.norm_map] using hu
      left_inv := fun u ↦ Subtype.ext (Φ.symm_apply_apply u.1)
      right_inv := fun u ↦ Subtype.ext (Φ.apply_symm_apply u.1)
      continuous_toFun := Φ.continuous.subtype_map _
      continuous_invFun := Φ.symm.continuous.subtype_map _ }

private lemma integral_toSphere_linearIsometryEquiv
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] (Φ : V ≃ₗᵢ[ℝ] W) (h : Metric.sphere (0 : W) 1 → ℝ) :
    ∫ u : Metric.sphere (0 : V) 1, h ⟨Φ u.1, by simp⟩ ∂Measure.toSphere (volume : Measure V) =
      ∫ θ : Metric.sphere (0 : W) 1, h θ ∂Measure.toSphere (volume : Measure W) := by
  have hmap := LinearIsometryEquiv.map_toSphere Φ (volume : Measure V)
  rw [Φ.measurePreserving.map_eq] at hmap
  rw [← hmap, (sphereMeasurableEmbedding Φ).integral_map]; rfl

private lemma lintegral_toSphere_linearIsometryEquiv
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] (Φ : V ≃ₗᵢ[ℝ] W) (h : Metric.sphere (0 : W) 1 → ℝ≥0∞) :
    ∫⁻ u : Metric.sphere (0 : V) 1, h ⟨Φ u.1, by simp⟩ ∂Measure.toSphere (volume : Measure V) =
      ∫⁻ θ : Metric.sphere (0 : W) 1, h θ ∂Measure.toSphere (volume : Measure W) := by
  have hmap := LinearIsometryEquiv.map_toSphere Φ (volume : Measure V)
  rw [Φ.measurePreserving.map_eq] at hmap
  rw [← hmap, (sphereMeasurableEmbedding Φ).lintegral_map]; rfl

private lemma toSphere_volume_real_univ
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] :
    (Measure.toSphere (volume : Measure V)).real univ = unitSphereVolume (Module.finrank ℝ V) := by
  let Φ : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := (stdOrthonormalBasis ℝ V).repr
  have hmap := LinearIsometryEquiv.map_toSphere Φ (volume : Measure V)
  rw [Φ.measurePreserving.map_eq] at hmap
  rw [measureReal_def, ← unitSphereSurfaceMeasure_toReal, unitSphereSurfaceMeasure_def, ← hmap,
    Measure.map_apply (Φ.continuous.measurable.subtype_map _) MeasurableSet.univ, preimage_univ]

private def coordNegEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι where
  toFun x := WithLp.toLp 2 (Function.update x.ofLp i (-x i))
  invFun x := WithLp.toLp 2 (Function.update x.ofLp i (-x i))
  map_add' x y := by ext j; by_cases hj : j = i <;> simp [hj]; ring
  map_smul' c x := by ext j; by_cases hj : j = i <;> simp [hj]
  left_inv x := by ext j; by_cases hj : j = i <;> simp [hj]
  right_inv x := by ext j; by_cases hj : j = i <;> simp [hj]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    exact congrArg Real.sqrt <| Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j = i <;> simp [hj]

private lemma integral_toSphere_coord_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 1 ≤ Fintype.card ι) (i j : ι) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
        u.1 i * u.1 j ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ ι)) =
      if i = j then unitSphereVolume (Fintype.card ι) / (Fintype.card ι : ℝ) else 0 := by
  split_ifs with hij
  · subst hij
    have hswap (k : ι) :
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, u.1 k * u.1 k ∂volume.toSphere =
          ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, u.1 i * u.1 i ∂volume.toSphere := by
      rw [← integral_toSphere_linearIsometryEquiv
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i k))
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦ u.1 k * u.1 k)]
      exact integral_congr_ae (ae_of_all _ fun u ↦ by
        simp [LinearIsometryEquiv.piLpCongrLeft_apply])
    have hsum : ∑ k : ι, ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
        u.1 k * u.1 k ∂volume.toSphere = unitSphereVolume (Fintype.card ι) := by
      rw [← integral_finsetSum _ fun k _ ↦
        (((EuclideanSpace.proj k).continuous.comp continuous_subtype_val).mul
          ((EuclideanSpace.proj k).continuous.comp continuous_subtype_val)
          ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
      have hone : (fun u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦ ∑ k : ι, u.1 k * u.1 k) =
          fun _ ↦ (1 : ℝ) := funext fun u ↦ by
        have hsq := EuclideanSpace.real_norm_sq_eq u.1
        rw [mem_sphere_zero_iff_norm.mp u.2, one_pow] at hsq; simpa only [sq] using hsq.symm
      rw [hone, integral_const, smul_eq_mul, mul_one, toSphere_volume_real_univ,
        finrank_euclideanSpace]
    have hmul : (Fintype.card ι : ℝ) * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
        u.1 i * u.1 i ∂volume.toSphere = unitSphereVolume (Fintype.card ι) := by
      rw [← hsum, ← Finset.sum_congr rfl fun k _ ↦ (hswap k).symm, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
    exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (by omega)) (by linarith)
  · have h := integral_toSphere_linearIsometryEquiv (coordNegEquiv i)
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦ u.1 i * u.1 j)
    have hneg :
        (∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
            (coordNegEquiv i u.1) i * (coordNegEquiv i u.1) j ∂volume.toSphere) =
          -(∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, u.1 i * u.1 j ∂volume.toSphere) := by
      rw [← integral_neg]; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only
      have hi : (coordNegEquiv i u.1) i = -u.1 i := by
        change Function.update u.1.ofLp i (-u.1 i) i = -u.1 i; simp
      have hj : (coordNegEquiv i u.1) j = u.1 j := by
        change Function.update u.1.ofLp i (-u.1 i) j = u.1 j; simp [Ne.symm hij]
      rw [hi, hj, neg_mul]
    linarith

private lemma continuous_finsetSum_local {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha, Function.comp_def] using continuous_add.comp
      ((hf a (by simp)).prodMk (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma continuousAt_finsetSum_local {X ι : Type*} [TopologicalSpace X] {x : X} (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha, Function.comp_def] using continuous_add.continuousAt.comp
      ((hf a (by simp)).prodMk (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- **Unit-sphere fiber trace identity for bilinear forms.** On a finite-dimensional real inner
product space `V` with `1 ≤ finrank ℝ V`, integrating `θ ↦ B θ θ` over the unit sphere against
`Measure.toSphere volume` equals `(unitSphereVolume n / n) * ∑ i, B (b i) (b i)` for any
orthonormal basis `b`. -/
theorem integral_toSphere_bilin_diag
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {ι : Type*} [Fintype ι] (hd : 1 ≤ Module.finrank ℝ V)
    (b : OrthonormalBasis ι ℝ V) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    ∫ θ : Metric.sphere (0 : V) 1, B θ.1 θ.1 ∂Measure.toSphere (volume : Measure V) =
      (unitSphereVolume (Module.finrank ℝ V) / (Module.finrank ℝ V : ℝ)) *
        ∑ i : ι, B (b i) (b i) := by
  classical
  have hcard : Fintype.card ι = Module.finrank ℝ V := (Module.finrank_eq_card_basis b.toBasis).symm
  have hexpand (θ : Metric.sphere (0 : V) 1) :
      B θ.1 θ.1 = ∑ i : ι, ∑ j : ι, (b.repr θ.1 i * b.repr θ.1 j) * B (b i) (b j) := by
    conv_lhs => rw [← b.sum_repr' θ.1]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      OrthonormalBasis.repr_apply_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hcont_ij (i j : ι) : Continuous fun θ : Metric.sphere (0 : V) 1 ↦
      (b.repr θ.1 i * b.repr θ.1 j) * B (b i) (b j) :=
    (((EuclideanSpace.proj i).continuous.comp (b.repr.continuous.comp continuous_subtype_val)).mul
      ((EuclideanSpace.proj j).continuous.comp (b.repr.continuous.comp continuous_subtype_val))).mul
      continuous_const
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun i _ ↦ (continuous_finsetSum_local _ fun j _ ↦
    hcont_ij i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  have hinner (i : ι) :
      ∫ θ : Metric.sphere (0 : V) 1,
          (∑ j : ι, (b.repr θ.1 i * b.repr θ.1 j) * B (b i) (b j)) ∂volume.toSphere =
        (unitSphereVolume (Module.finrank ℝ V) / (Module.finrank ℝ V : ℝ)) * B (b i) (b i) := by
    rw [integral_finsetSum _ fun j _ ↦
      (hcont_ij i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    have hterm (j : ι) :
        ∫ θ : Metric.sphere (0 : V) 1, (b.repr θ.1 i * b.repr θ.1 j) * B (b i) (b j)
            ∂volume.toSphere =
          (if i = j then unitSphereVolume (Module.finrank ℝ V) / (Module.finrank ℝ V : ℝ) else 0) *
            B (b i) (b j) := by
      rw [integral_mul_const]; congr 1
      rw [integral_toSphere_linearIsometryEquiv b.repr
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦ u.1 i * u.1 j),
        integral_toSphere_coord_mul (hcard ▸ hd), hcard]
    simp_rw [hterm, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [hinner, ← Finset.mul_sum]

end SphereBilinTrace

section ShiftedRicciFiber

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Unit-sphere fiber trace identity for Ricci curvature.** In dimension `n = finrank ℝ E ≥ 1`,
integrating `θ ↦ Ric_p(θ, θ)` over the unit tangent sphere `S_p M` equals
`(unitSphereVolume n / n) * scalarCurvature p`. -/
theorem integral_toSphere_ricciTensor (hd : 1 ≤ Module.finrank ℝ E) (p : M)
    [MeasurableSpace (TangentSpace I p)] [BorelSpace (TangentSpace I p)] :
    ∫ θ : Metric.sphere (0 : TangentSpace I p) 1, (leviCivitaConnection I M).ricciTensor p θ.1 θ.1
        ∂Measure.toSphere (volume : Measure (TangentSpace I p)) =
      (unitSphereVolume (Module.finrank ℝ E) / (Module.finrank ℝ E : ℝ)) *
        (leviCivitaConnection I M).scalarCurvature p := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I p)
  have hd' : 1 ≤ Module.finrank ℝ (TangentSpace I p) := by
    rwa [TauCeti.finrank_tangentSpace (I := I) p]
  rw [integral_toSphere_bilin_diag hd' b ((leviCivitaConnection I M).ricciTensor p),
    ← (leviCivitaConnection I M).scalarCurvature_eq_sum p b,
    TauCeti.finrank_tangentSpace (I := I) p]

variable (I M) in
/-- The **shifted Ricci curvature** `w ↦ Ric(w, w) - (n - 1) k` on `UnitTangentBundle I M`. -/
def shiftedRicci (k : ℝ) (w : UnitTangentBundle I M) : ℝ :=
  (leviCivitaConnection I M).ricciTensor w.1.proj w.1.2 w.1.2 - ((Module.finrank ℝ E : ℝ) - 1) * k

/-- Definitional formula for `shiftedRicci`. -/
theorem shiftedRicci_def (k : ℝ) (w : UnitTangentBundle I M) :
    shiftedRicci I M k w =
      (leviCivitaConnection I M).ricciTensor w.1.proj w.1.2 w.1.2 -
        ((Module.finrank ℝ E : ℝ) - 1) * k := by
  rw [shiftedRicci]

/-- `shiftedRicci I M k` is continuous on `UnitTangentBundle I M`. -/
theorem continuous_shiftedRicci (k : ℝ) : Continuous (shiftedRicci I M k) := by
  rw [continuous_iff_continuousAt]; intro w₀
  set p₀ := w₀.1.proj; set e := trivializationAt E (TangentSpace I) p₀; set b := Module.finBasis ℝ E
  have hp₀ : p₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p₀
  have hproj : Continuous fun w : UnitTangentBundle I M ↦ w.1.proj :=
    (FiberBundle.continuous_proj E (TangentSpace I)).comp continuous_subtype_val
  have he_c : ContinuousAt (fun w : UnitTangentBundle I M ↦ (e w.1).2) w₀ :=
    continuous_snd.continuousAt.comp
      ((e.continuousOn.continuousAt (e.open_source.mem_nhds (e.mem_source.mpr hp₀))).comp
        continuous_subtype_val.continuousAt)
  have hcoord (i : Fin (Module.finrank ℝ E)) :
      ContinuousAt (fun w : UnitTangentBundle I M ↦ b.repr (e w.1).2 i) w₀ :=
    ((continuous_apply i).comp b.equivFun.toContinuousLinearEquiv.continuous).continuousAt.comp he_c
  have hric (i j : Fin (Module.finrank ℝ E)) : ContinuousAt (fun w : UnitTangentBundle I M ↦
      (leviCivitaConnection I M).ricciTensor w.1.proj
        (Riemannian.Tensor.chartLocalFrame (I := I) p₀ i w.1.proj)
        (Riemannian.Tensor.chartLocalFrame (I := I) p₀ j w.1.proj)) w₀ :=
    ContinuousAt.comp (g := fun x : M ↦ (leviCivitaConnection I M).ricciTensor x
        (Riemannian.Tensor.chartLocalFrame (I := I) p₀ i x)
        (Riemannian.Tensor.chartLocalFrame (I := I) p₀ j x))
      (((leviCivitaConnection I M).contMDiffOn_ricciTensor_chartLocalFrame p₀ i j
        ).continuousOn.continuousAt ((chartAt H p₀).open_source.mem_nhds (mem_chart_source H p₀)))
      hproj.continuousAt
  have hsum : ContinuousAt (fun w : UnitTangentBundle I M ↦
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        (b.repr (e w.1).2 i * b.repr (e w.1).2 j) *
          (leviCivitaConnection I M).ricciTensor w.1.proj
            (Riemannian.Tensor.chartLocalFrame (I := I) p₀ i w.1.proj)
            (Riemannian.Tensor.chartLocalFrame (I := I) p₀ j w.1.proj)) w₀ :=
    continuousAt_finsetSum_local Finset.univ fun i _ ↦
      continuousAt_finsetSum_local Finset.univ fun j _ ↦
        continuous_mul.continuousAt.comp
          ((continuous_mul.continuousAt.comp ((hcoord i).prodMk (hcoord j))).prodMk (hric i j))
  refine (continuous_sub.continuousAt.comp
    (hsum.prodMk (continuousAt_const (y := ((Module.finrank ℝ E : ℝ) - 1) * k)))).congr ?_
  filter_upwards [(e.open_baseSet.preimage hproj).mem_nhds hp₀] with w hw
  have hw2 : w.1.2 = ∑ i : Fin (Module.finrank ℝ E),
      b.repr (e w.1).2 i • Riemannian.Tensor.chartLocalFrame (I := I) p₀ i w.1.proj := by
    have htriv : e.symmL ℝ w.1.proj (e w.1).2 = w.1.2 := by
      conv_rhs => rw [← TotalSpace.eta w.1]
      rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hw, e.symmL_continuousLinearMapAt hw]
    have hrep : (e w.1).2 = ∑ i : Fin (Module.finrank ℝ E), b.repr (e w.1).2 i • b i :=
      (b.sum_repr (e w.1).2).symm
    conv_lhs => rw [← htriv, hrep, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, Riemannian.Tensor.chartLocalFrame_eq_symmL]
  dsimp only [Function.comp_def]; rw [shiftedRicci_def]; congr 1; conv_rhs => rw [hw2]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Unit-sphere fiber average of `shiftedRicci`.** -/
theorem integral_toSphere_shiftedRicci (hd : 1 ≤ Module.finrank ℝ E) (k : ℝ) (p : M)
    [MeasurableSpace (TangentSpace I p)] [BorelSpace (TangentSpace I p)] :
    ∫ θ : Metric.sphere (0 : TangentSpace I p) 1,
        shiftedRicci I M k ⟨⟨p, θ.1⟩,
          (mem_unitTangentSet_iff I M).mpr (mem_sphere_zero_iff_norm.mp θ.2)⟩
        ∂Measure.toSphere (volume : Measure (TangentSpace I p)) =
      (unitSphereVolume (Module.finrank ℝ E) / (Module.finrank ℝ E : ℝ)) *
        ((leviCivitaConnection I M).scalarCurvature p -
          (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * k) := by
  have hcont : Continuous fun θ : Metric.sphere (0 : TangentSpace I p) 1 ↦
      (leviCivitaConnection I M).ricciTensor p θ.1 θ.1 :=
    ((continuous_shiftedRicci (I := I) (M := M) 0).comp (continuous_mk_unitTangent I M p)).congr
      fun θ ↦ by simp [shiftedRicci_def]
  simp_rw [shiftedRicci_def]
  rw [integral_sub (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const _), integral_toSphere_ricciTensor hd p, integral_const, smul_eq_mul,
    toSphere_volume_real_univ, TauCeti.finrank_tangentSpace (I := I) p]
  have hn : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn]

/-- **Fiberwise negative-part bound** for `scalarCurvature p - n (n - 1) k` in terms of
`shiftedRicci I M k`. -/
theorem negPart_scalarCurvature_sub_le_integral_toSphere (hd : 1 ≤ Module.finrank ℝ E) (k : ℝ)
    (p : M) [MeasurableSpace (TangentSpace I p)] [BorelSpace (TangentSpace I p)] :
    (unitSphereVolume (Module.finrank ℝ E) / (Module.finrank ℝ E : ℝ)) *
        max (-((leviCivitaConnection I M).scalarCurvature p -
          (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * k)) 0 ≤
      ∫ θ : Metric.sphere (0 : TangentSpace I p) 1,
        max (-shiftedRicci I M k ⟨⟨p, θ.1⟩,
          (mem_unitTangentSet_iff I M).mpr (mem_sphere_zero_iff_norm.mp θ.2)⟩) 0
        ∂Measure.toSphere (volume : Measure (TangentSpace I p)) := by
  have hc : 0 < unitSphereVolume (Module.finrank ℝ E) / (Module.finrank ℝ E : ℝ) :=
    div_pos (unitSphereVolume_pos hd) (by exact_mod_cast (show 0 < Module.finrank ℝ E by omega))
  have hcont := (continuous_shiftedRicci (I := I) (M := M) k).comp (continuous_mk_unitTangent I M p)
  rw [mul_max_of_nonneg _ _ hc.le, mul_zero]
  refine max_le ?_ (integral_nonneg fun _ ↦ le_max_right _ _)
  calc (unitSphereVolume (Module.finrank ℝ E) / (Module.finrank ℝ E : ℝ)) *
          -((leviCivitaConnection I M).scalarCurvature p -
            (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * k)
      = -(∫ θ : Metric.sphere (0 : TangentSpace I p) 1, shiftedRicci I M k ⟨⟨p, θ.1⟩,
          (mem_unitTangentSet_iff I M).mpr (mem_sphere_zero_iff_norm.mp θ.2)⟩
          ∂volume.toSphere) := by rw [integral_toSphere_shiftedRicci hd k p, mul_neg]
    _ = ∫ θ : Metric.sphere (0 : TangentSpace I p) 1, -shiftedRicci I M k ⟨⟨p, θ.1⟩,
          (mem_unitTangentSet_iff I M).mpr (mem_sphere_zero_iff_norm.mp θ.2)⟩
          ∂volume.toSphere := (integral_neg _).symm
    _ ≤ _ := integral_mono
        (hcont.neg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hcont.neg.max continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) fun _ ↦ le_max_left _ _

end ShiftedRicciFiber

section ShiftedRicciLiouville

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma lt_top_of_mul_lt_top {a b : ℝ≥0∞} (ha : a ≠ 0) (hab : a * b < ⊤) : b < ⊤ := by
  by_contra h; rw [not_lt, top_le_iff] at h; rw [h, ENNReal.mul_top ha] at hab; exact hab.false

private lemma sFinite_unitTangentLiouvilleMeasure : SFinite (unitTangentLiouvilleMeasure I M) := by
  let _ := toContRiem I M
  have _ : SecondCountableTopology E :=
    (ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm :
      E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)).toHomeomorph.secondCountableTopology
  have _ : SecondCountableTopology (TangentBundle I M) := secondCountableTopology_tangentBundle I M
  have _ : T2Space (TangentBundle I M) := TauCeti.FiberBundle.t2Space_totalSpace
  have _ : LocallyCompactSpace (TangentBundle I M) :=
    Manifold.locallyCompact_of_finiteDimensional I.tangent
  have _ : SigmaCompactSpace (UnitTangentBundle I M) :=
    (isClosed_unitTangentSet I M).sigmaCompactSpace
  infer_instance

omit [T2Space M] in
private theorem lintegral_unitTangentLiouvilleMeasure_ofReal_continuous
    {f : UnitTangentBundle I M → ℝ} (hf_c : Continuous f) (hf_nn : ∀ w, 0 ≤ f w) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
      (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
    ∫⁻ w, ENNReal.ofReal (f w) ∂unitTangentLiouvilleMeasure I M =
      ∫⁻ p : M, ENNReal.ofReal
        (let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
         have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
         ∫ θ : Metric.sphere (0 : TangentSpace I p) 1,
           f ⟨⟨p, θ.1⟩, (mem_unitTangentSet_iff I M).mpr (mem_sphere_zero_iff_norm.mp θ.2)⟩
           ∂Measure.toSphere (volume : Measure (TangentSpace I p)))
        ∂TauCeti.riemannianVolume I M := by
  let _ := toContRiem I M; dsimp only
  have _ : BorelSpace (UnitTangentBundle I M) := Subtype.borelSpace _
  refine (lintegral_unitTangentLiouvilleMeasure (I := I) (M := M)
    (ENNReal.measurable_ofReal.comp hf_c.measurable)).trans (lintegral_congr fun p ↦ ?_)
  let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
  have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
  have hcp : Continuous fun θ : Metric.sphere (0 : TangentSpace I p) 1 ↦
      f ⟨⟨p, θ.1⟩, (mem_unitTangentSet_iff I M).mpr (mem_sphere_zero_iff_norm.mp θ.2)⟩ :=
    hf_c.comp (continuous_mk_unitTangent I M p)
  exact (ofReal_integral_eq_lintegral_ofReal
    (hcp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (ae_of_all _ fun _ ↦ hf_nn _)).symm

/-- **Global negative-part finiteness for scalar curvature.** Finite negative-part `lintegral` of
`shiftedRicci I M k` on `SM` implies finite negative-part `lintegral` of
`p ↦ scalarCurvature p - n (n - 1) k` against `TauCeti.riemannianVolume I M`. -/
theorem lintegral_negPart_scalarCurvature_sub_lt_top (hd : 1 ≤ Module.finrank ℝ E) (k : ℝ)
    (hneg : ∫⁻ w, ENNReal.ofReal (max (-shiftedRicci I M k w) 0)
      ∂unitTangentLiouvilleMeasure I M < ⊤) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
      (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
    ∫⁻ p : M, ENNReal.ofReal (max (-((leviCivitaConnection I M).scalarCurvature p -
        (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * k)) 0)
        ∂TauCeti.riemannianVolume I M < ⊤ := by
  let _ := toContRiem I M; dsimp only
  set c : ℝ := unitSphereVolume (Module.finrank ℝ E) / (Module.finrank ℝ E : ℝ)
  have hc : 0 < c :=
    div_pos (unitSphereVolume_pos hd) (by exact_mod_cast (show 0 < Module.finrank ℝ E by omega))
  have hm_p : Measurable fun p : M ↦ ENNReal.ofReal (max (-((leviCivitaConnection I M
      ).scalarCurvature p - (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * k)) 0) :=
    ENNReal.measurable_ofReal.comp
      ((((leviCivitaConnection I M).continuous_scalarCurvature.sub continuous_const).neg).max
        continuous_const).measurable
  refine lt_top_of_mul_lt_top (ENNReal.ofReal_pos.mpr hc).ne' ?_
  calc ENNReal.ofReal c * _
      = ∫⁻ p : M, ENNReal.ofReal c * ENNReal.ofReal (max (-((leviCivitaConnection I M
          ).scalarCurvature p - (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * k)) 0)
          ∂TauCeti.riemannianVolume I M := (lintegral_const_mul _ hm_p).symm
    _ ≤ ∫⁻ w, ENNReal.ofReal (max (-shiftedRicci I M k w) 0) ∂unitTangentLiouvilleMeasure I M := by
        have hc_neg : Continuous fun w : UnitTangentBundle I M ↦ max (-shiftedRicci I M k w) 0 :=
          (continuous_shiftedRicci (I := I) (M := M) k).neg.max continuous_const
        rw [lintegral_unitTangentLiouvilleMeasure_ofReal_continuous hc_neg
          fun _ ↦ le_max_right _ _]
        refine lintegral_mono fun p ↦ ?_
        let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
        have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
        rw [← ENNReal.ofReal_mul hc.le]
        exact ENNReal.ofReal_le_ofReal (negPart_scalarCurvature_sub_le_integral_toSphere hd k p)
    _ < ⊤ := hneg

/-- **Integrability of the negative part of shifted scalar curvature.** -/
theorem integrable_negPart_scalarCurvature_sub (hd : 1 ≤ Module.finrank ℝ E) (k : ℝ)
    (hneg : ∫⁻ w, ENNReal.ofReal (max (-shiftedRicci I M k w) 0)
      ∂unitTangentLiouvilleMeasure I M < ⊤) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
      (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
    Integrable (fun p : M ↦ max (-((leviCivitaConnection I M).scalarCurvature p -
        (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * k)) 0)
      (TauCeti.riemannianVolume I M) := by
  let _ := toContRiem I M; dsimp only
  refine ⟨((((leviCivitaConnection I M).continuous_scalarCurvature.sub continuous_const).neg).max
    continuous_const).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, show (fun p : M ↦ ‖max (-((leviCivitaConnection I M).scalarCurvature p -
      (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * k)) 0‖ₑ) = fun p ↦
      ENNReal.ofReal (max (-((leviCivitaConnection I M).scalarCurvature p -
        (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * k)) 0) from
    funext fun _ ↦ Real.eNorm_eq_ofReal (le_max_right _ _)]
  exact lintegral_negPart_scalarCurvature_sub_lt_top hd k hneg

/-- Integrability of `shiftedRicci I M k` on `SM` implies integrability of
`p ↦ scalarCurvature p - n (n - 1) k` against `TauCeti.riemannianVolume I M`. -/
theorem integrable_scalarCurvature_sub_of_integrable_shiftedRicci
    (hd : 1 ≤ Module.finrank ℝ E) (k : ℝ)
    (hInt : Integrable (shiftedRicci I M k) (unitTangentLiouvilleMeasure I M)) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
      (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
    Integrable (fun p : M ↦ (leviCivitaConnection I M).scalarCurvature p -
        (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * k)
      (TauCeti.riemannianVolume I M) := by
  let _ := toContRiem I M; dsimp only
  set c : ℝ := unitSphereVolume (Module.finrank ℝ E) / (Module.finrank ℝ E : ℝ)
  have hc : 0 < c :=
    div_pos (unitSphereVolume_pos hd) (by exact_mod_cast (show 0 < Module.finrank ℝ E by omega))
  have hcont : Continuous fun p : M ↦ (leviCivitaConnection I M).scalarCurvature p -
      (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * k :=
    (leviCivitaConnection I M).continuous_scalarCurvature.sub continuous_const
  refine ⟨hcont.aestronglyMeasurable, ?_⟩; rw [HasFiniteIntegral]
  refine lt_top_of_mul_lt_top (ENNReal.ofReal_pos.mpr hc).ne' ?_
  calc ENNReal.ofReal c * _
      = ∫⁻ p : M, ENNReal.ofReal c * ‖(leviCivitaConnection I M).scalarCurvature p -
          (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * k‖ₑ
          ∂TauCeti.riemannianVolume I M := (lintegral_const_mul _ hcont.eNorm.measurable).symm
    _ ≤ ∫⁻ w, ‖shiftedRicci I M k w‖ₑ ∂unitTangentLiouvilleMeasure I M := by
        rw [show (fun w : UnitTangentBundle I M ↦ ‖shiftedRicci I M k w‖ₑ) =
            fun w ↦ ENNReal.ofReal ‖shiftedRicci I M k w‖ from funext fun _ ↦ (ofReal_norm _).symm,
          lintegral_unitTangentLiouvilleMeasure_ofReal_continuous
            (continuous_shiftedRicci (I := I) (M := M) k).norm fun _ ↦ norm_nonneg _]
        refine lintegral_mono fun p ↦ ?_
        let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
        have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
        rw [← ofReal_norm, ← ENNReal.ofReal_mul hc.le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.norm_of_nonneg hc.le, ← norm_mul, ← integral_toSphere_shiftedRicci hd k p]
        exact norm_integral_le_integral_norm _
    _ < ⊤ := hInt.2

/-- **Liouville disintegration of `shiftedRicci`.** -/
theorem integral_shiftedRicci_eq (hd : 1 ≤ Module.finrank ℝ E) (k : ℝ)
    (hInt : Integrable (shiftedRicci I M k) (unitTangentLiouvilleMeasure I M)) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
      (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
    ∫ w, shiftedRicci I M k w ∂unitTangentLiouvilleMeasure I M =
      (unitSphereVolume (Module.finrank ℝ E) / (Module.finrank ℝ E : ℝ)) *
        ∫ p : M, ((leviCivitaConnection I M).scalarCurvature p -
          (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * k)
          ∂TauCeti.riemannianVolume I M := by
  let _ := toContRiem I M; dsimp only
  rw [integral_unitTangentLiouvilleMeasure hInt, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
  have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
  exact integral_toSphere_shiftedRicci hd k p

/-- On a compact smooth Riemannian manifold, `shiftedRicci I M k` is integrable against
`unitTangentLiouvilleMeasure I M`. -/
theorem integrable_shiftedRicci_of_compactSpace [CompactSpace M] (k : ℝ) :
    Integrable (shiftedRicci I M k) (unitTangentLiouvilleMeasure I M) := by
  let _ := toContRiem I M
  have _ : CompactSpace (UnitTangentBundle I M) := compactSpace_unitTangentBundle I M
  exact (continuous_shiftedRicci (I := I) (M := M) k).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-! ### Section 2: Geodesic-flow invariance and Fubini–Tonelli upgrades for `shiftedRicci` -/

section GeodesicFlowFubini

variable [I.Boundaryless]

/-- Geodesic-flow invariance of the positive-part `lintegral` of `shiftedRicci`. -/
theorem lintegral_posPart_shiftedRicci_comp_unitGeodesicFlow
    (hd : 1 ≤ Module.finrank ℝ E) (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) (k t : ℝ) :
    ∫⁻ w, ENNReal.ofReal (max (shiftedRicci I M k (unitGeodesicFlow I M t w)) 0)
        ∂unitTangentLiouvilleMeasure I M =
      ∫⁻ w, ENNReal.ofReal (max (shiftedRicci I M k w) 0) ∂unitTangentLiouvilleMeasure I M :=
  lintegral_unitTangentLiouvilleMeasure_comp_unitGeodesicFlow hd hcomp t
    (fun w ↦ ENNReal.ofReal (max (shiftedRicci I M k w) 0))

/-- Geodesic-flow invariance of the negative-part `lintegral` of `shiftedRicci`. -/
theorem lintegral_negPart_shiftedRicci_comp_unitGeodesicFlow
    (hd : 1 ≤ Module.finrank ℝ E) (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) (k t : ℝ) :
    ∫⁻ w, ENNReal.ofReal (max (-shiftedRicci I M k (unitGeodesicFlow I M t w)) 0)
        ∂unitTangentLiouvilleMeasure I M =
      ∫⁻ w, ENNReal.ofReal (max (-shiftedRicci I M k w) 0) ∂unitTangentLiouvilleMeasure I M :=
  lintegral_unitTangentLiouvilleMeasure_comp_unitGeodesicFlow hd hcomp t
    (fun w ↦ ENNReal.ofReal (max (-shiftedRicci I M k w) 0))

/-- **Geodesic-flow integral identity for `shiftedRicci`.** -/
theorem integral_shiftedRicci_comp_unitGeodesicFlow_eq
    (hd : 1 ≤ Module.finrank ℝ E) (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p)
    (k t : ℝ) (hInt : Integrable (shiftedRicci I M k) (unitTangentLiouvilleMeasure I M)) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
      (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
    ∫ w, shiftedRicci I M k (unitGeodesicFlow I M t w) ∂unitTangentLiouvilleMeasure I M =
      (unitSphereVolume (Module.finrank ℝ E) / (Module.finrank ℝ E : ℝ)) *
        ∫ p : M, ((leviCivitaConnection I M).scalarCurvature p -
          (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * k)
          ∂TauCeti.riemannianVolume I M :=
  (integral_unitTangentLiouvilleMeasure_comp_unitGeodesicFlow hd hcomp t
    (shiftedRicci I M k)).trans (integral_shiftedRicci_eq hd k hInt)

/-- Compact-manifold specialization of `integral_shiftedRicci_comp_unitGeodesicFlow_eq`. -/
theorem integral_shiftedRicci_comp_unitGeodesicFlow_eq_of_compactSpace [CompactSpace M]
    (hd : 1 ≤ Module.finrank ℝ E) (k t : ℝ) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
      (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
    ∫ w, shiftedRicci I M k (unitGeodesicFlow I M t w) ∂unitTangentLiouvilleMeasure I M =
      (unitSphereVolume (Module.finrank ℝ E) / (Module.finrank ℝ E : ℝ)) *
        ∫ p : M, ((leviCivitaConnection I M).scalarCurvature p -
          (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * k)
          ∂TauCeti.riemannianVolume I M :=
  integral_shiftedRicci_comp_unitGeodesicFlow_eq hd
    (fun p ↦ isGeodesicallyCompleteAt_of_compactSpace p) k t
    (integrable_shiftedRicci_of_compactSpace k)

private theorem integrable_shiftedRicci_of_weighted_lintegral_lt_top
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [SFinite ν]
    (hd : 1 ≤ Module.finrank ℝ E) (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) (k : ℝ)
    {time : α → ℝ} (htime : Measurable time) {R : ℝ} (htime_bdd : ∀ᵐ a ∂ν, time a ∈ Icc 0 R)
    {ψ : α → ℝ} (hψ_int : Integrable ψ ν) (hψ_nn : ∀ᵐ a ∂ν, 0 ≤ ψ a) (hψ_pos : 0 < ∫ a, ψ a ∂ν)
    (hneg : ∫⁻ w, ENNReal.ofReal (max (-shiftedRicci I M k w) 0)
      ∂unitTangentLiouvilleMeasure I M < ⊤)
    (hpos : ∫⁻ w, ENNReal.ofReal
      (∫ a, ψ a * shiftedRicci I M k (unitGeodesicFlow I M (time a) w) ∂ν)
      ∂unitTangentLiouvilleMeasure I M < ⊤) :
    Integrable (shiftedRicci I M k) (unitTangentLiouvilleMeasure I M) := by
  have _ : BorelSpace (UnitTangentBundle I M) := Subtype.borelSpace _
  have _ : SFinite (unitTangentLiouvilleMeasure I M) := sFinite_unitTangentLiouvilleMeasure
  set r := shiftedRicci I M k; set rPos : UnitTangentBundle I M → ℝ := fun w ↦ max (r w) 0
  set rNeg : UnitTangentBundle I M → ℝ := fun w ↦ max (-r w) 0
  have hr_c : Continuous r := continuous_shiftedRicci (I := I) (M := M) k
  have hrP_c : Continuous rPos := hr_c.max continuous_const
  have hrN_c : Continuous rNeg := hr_c.neg.max continuous_const
  have hfl_c := continuous_unitGeodesicFlow (I := I) (M := M) hcomp
  have hprod_int (g : UnitTangentBundle I M → ℝ) (hg : Continuous g) (w : UnitTangentBundle I M) :
      Integrable (fun a ↦ ψ a * g (unitGeodesicFlow I M (time a) w)) ν := by
    have hgc : Continuous fun t : ℝ ↦ g (unitGeodesicFlow I M t w) :=
      hg.comp (hfl_c.comp (continuous_id.prodMk continuous_const))
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc.continuousOn
    refine Integrable.mono' (hψ_int.norm.mul_const C)
      (hψ_int.aestronglyMeasurable.mul (hgc.measurable.comp htime).aestronglyMeasurable) ?_
    filter_upwards [htime_bdd] with a ha
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC _ ha) (norm_nonneg _)
  have htonelli (g : UnitTangentBundle I M → ℝ) (hg : Continuous g) (hg0 : ∀ w, 0 ≤ g w) :
      ∫⁻ w, ENNReal.ofReal (∫ a, ψ a * g (unitGeodesicFlow I M (time a) w) ∂ν)
          ∂unitTangentLiouvilleMeasure I M =
        ENNReal.ofReal (∫ a, ψ a ∂ν) * ∫⁻ w, ENNReal.ofReal (g w)
          ∂unitTangentLiouvilleMeasure I M := by
    have hcongr (w : UnitTangentBundle I M) :
        ENNReal.ofReal (∫ a, ψ a * g (unitGeodesicFlow I M (time a) w) ∂ν) =
          ∫⁻ a, ENNReal.ofReal (ψ a) * ENNReal.ofReal (g (unitGeodesicFlow I M (time a) w)) ∂ν := by
      rw [ofReal_integral_eq_lintegral_ofReal (hprod_int g hg w)
        (hψ_nn.mono fun a ha ↦ mul_nonneg ha (hg0 _))]
      exact lintegral_congr_ae (hψ_nn.mono fun a ha ↦ ENNReal.ofReal_mul ha)
    simp_rw [hcongr]
    rw [lintegral_lintegral_swap ((ENNReal.measurable_ofReal.comp_aemeasurable
      hψ_int.aestronglyMeasurable.aemeasurable.comp_snd).mul (ENNReal.measurable_ofReal.comp
        (hg.measurable.comp (hfl_c.measurable.comp
          ((htime.comp measurable_snd).prodMk measurable_fst)))).aemeasurable)]
    have hinner (a : α) :
        ∫⁻ w, ENNReal.ofReal (ψ a) * ENNReal.ofReal (g (unitGeodesicFlow I M (time a) w))
            ∂unitTangentLiouvilleMeasure I M =
          ENNReal.ofReal (ψ a) * ∫⁻ w, ENNReal.ofReal (g w) ∂unitTangentLiouvilleMeasure I M := by
      have hm : Measurable fun w ↦ ENNReal.ofReal (g (unitGeodesicFlow I M (time a) w)) :=
        ENNReal.measurable_ofReal.comp
          (hg.measurable.comp (hfl_c.measurable.comp (measurable_const.prodMk measurable_id)))
      rw [lintegral_const_mul _ hm,
        lintegral_unitTangentLiouvilleMeasure_comp_unitGeodesicFlow hd hcomp (time a)
          (fun w ↦ ENNReal.ofReal (g w))]
    simp_rw [hinner]
    have hψ_ae : AEMeasurable (fun a ↦ ENNReal.ofReal (ψ a)) ν :=
      ENNReal.measurable_ofReal.comp_aemeasurable hψ_int.aestronglyMeasurable.aemeasurable
    rw [lintegral_mul_const'' _ hψ_ae, ← ofReal_integral_eq_lintegral_ofReal hψ_int hψ_nn]
  have hpoint_le (w : UnitTangentBundle I M) :
      ENNReal.ofReal (∫ a, ψ a * rPos (unitGeodesicFlow I M (time a) w) ∂ν) ≤
        ENNReal.ofReal (∫ a, ψ a * r (unitGeodesicFlow I M (time a) w) ∂ν) +
          ENNReal.ofReal (∫ a, ψ a * rNeg (unitGeodesicFlow I M (time a) w) ∂ν) := by
    have hsplit : (fun a ↦ ψ a * rPos (unitGeodesicFlow I M (time a) w)) =
        fun a ↦ ψ a * r (unitGeodesicFlow I M (time a) w) +
          ψ a * rNeg (unitGeodesicFlow I M (time a) w) := funext fun a ↦ by
      dsimp only [rPos, rNeg]; rcases le_total 0 (r (unitGeodesicFlow I M (time a) w)) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), mul_zero, add_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    rw [hsplit, integral_add (hprod_int r hr_c w) (hprod_int rNeg hrN_c w)]
    exact ENNReal.ofReal_add_le
  have hm_neg_ae : AEMeasurable (fun w ↦
      ENNReal.ofReal (∫ a, ψ a * rNeg (unitGeodesicFlow I M (time a) w) ∂ν))
      (unitTangentLiouvilleMeasure I M) := by
    rw [show (fun w ↦ ENNReal.ofReal (∫ a, ψ a * rNeg (unitGeodesicFlow I M (time a) w) ∂ν)) =
        fun w ↦ ∫⁻ a, ENNReal.ofReal (ψ a) * ENNReal.ofReal (rNeg (unitGeodesicFlow I M (time a) w))
          ∂ν from funext fun w ↦ by
      rw [ofReal_integral_eq_lintegral_ofReal (hprod_int rNeg hrN_c w)
        (hψ_nn.mono fun a ha ↦ mul_nonneg ha (le_max_right _ _))]
      exact lintegral_congr_ae (hψ_nn.mono fun a ha ↦ ENNReal.ofReal_mul ha)]
    exact ((ENNReal.measurable_ofReal.comp_aemeasurable
      hψ_int.aestronglyMeasurable.aemeasurable.comp_snd).mul
      (ENNReal.measurable_ofReal.comp (hrN_c.measurable.comp
        (hfl_c.measurable.comp ((htime.comp measurable_snd).prodMk measurable_fst)))).aemeasurable
      ).lintegral_prod_right'
  have hpos_lt : ∫⁻ w, ENNReal.ofReal (rPos w) ∂unitTangentLiouvilleMeasure I M < ⊤ :=
    lt_top_of_mul_lt_top (ENNReal.ofReal_pos.mpr hψ_pos).ne' <| by
      calc ENNReal.ofReal (∫ a, ψ a ∂ν) * ∫⁻ w, ENNReal.ofReal (rPos w)
              ∂unitTangentLiouvilleMeasure I M
          = ∫⁻ w, ENNReal.ofReal (∫ a, ψ a * rPos (unitGeodesicFlow I M (time a) w) ∂ν)
              ∂unitTangentLiouvilleMeasure I M :=
            (htonelli rPos hrP_c fun _ ↦ le_max_right _ _).symm
        _ ≤ ∫⁻ w, (ENNReal.ofReal (∫ a, ψ a * r (unitGeodesicFlow I M (time a) w) ∂ν) +
              ENNReal.ofReal (∫ a, ψ a * rNeg (unitGeodesicFlow I M (time a) w) ∂ν))
              ∂unitTangentLiouvilleMeasure I M := lintegral_mono hpoint_le
        _ = (∫⁻ w, ENNReal.ofReal (∫ a, ψ a * r (unitGeodesicFlow I M (time a) w) ∂ν)
              ∂unitTangentLiouvilleMeasure I M) +
            ENNReal.ofReal (∫ a, ψ a ∂ν) * ∫⁻ w, ENNReal.ofReal (rNeg w)
              ∂unitTangentLiouvilleMeasure I M := by
            rw [lintegral_add_right' _ hm_neg_ae, htonelli rNeg hrN_c fun _ ↦ le_max_right _ _]
        _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hpos, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hneg⟩
  refine ⟨hr_c.aestronglyMeasurable, ?_⟩; rw [HasFiniteIntegral]
  have hle_norm (w : UnitTangentBundle I M) :
      ‖r w‖ₑ ≤ ENNReal.ofReal (rPos w) + ENNReal.ofReal (rNeg w) := by
    rcases le_total 0 (r w) with h | h
    · rw [Real.eNorm_eq_ofReal h]; dsimp only [rPos]; rw [max_eq_left h]; exact le_self_add
    · rw [← eNorm_neg, Real.eNorm_eq_ofReal (neg_nonneg.mpr h)]
      dsimp only [rNeg]; rw [max_eq_left (neg_nonneg.mpr h)]; exact le_add_self
  have hm_rP : Measurable fun w ↦ ENNReal.ofReal (rPos w) :=
    ENNReal.measurable_ofReal.comp hrP_c.measurable
  exact (lintegral_mono hle_norm).trans_lt <| by
    rw [lintegral_add_left hm_rP]; exact ENNReal.add_lt_top.mpr ⟨hpos_lt, hneg⟩

private theorem integral_weighted_shiftedRicci_eq
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [SFinite ν]
    (hd : 1 ≤ Module.finrank ℝ E) (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) (k : ℝ)
    {time : α → ℝ} (htime : Measurable time) {ψ : α → ℝ} (hψ_int : Integrable ψ ν)
    (hInt : Integrable (shiftedRicci I M k) (unitTangentLiouvilleMeasure I M)) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
      (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
    ∫ w, (∫ a, ψ a * shiftedRicci I M k (unitGeodesicFlow I M (time a) w) ∂ν)
        ∂unitTangentLiouvilleMeasure I M =
      (∫ a, ψ a ∂ν) * (unitSphereVolume (Module.finrank ℝ E) / (Module.finrank ℝ E : ℝ)) *
        ∫ p : M, ((leviCivitaConnection I M).scalarCurvature p -
          (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * k)
          ∂TauCeti.riemannianVolume I M := by
  let _ := toContRiem I M; dsimp only
  have _ : BorelSpace (UnitTangentBundle I M) := Subtype.borelSpace _
  have _ : SFinite (unitTangentLiouvilleMeasure I M) := sFinite_unitTangentLiouvilleMeasure
  have hr_c : Continuous (shiftedRicci I M k) := continuous_shiftedRicci (I := I) (M := M) k
  have hfl_c := continuous_unitGeodesicFlow (I := I) (M := M) hcomp
  have hjoint_int : Integrable (Function.uncurry fun (w : UnitTangentBundle I M) (a : α) ↦
      ψ a * shiftedRicci I M k (unitGeodesicFlow I M (time a) w))
      ((unitTangentLiouvilleMeasure I M).prod ν) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry fun (w : UnitTangentBundle I M) (a : α) ↦
        ψ a * shiftedRicci I M k (unitGeodesicFlow I M (time a) w))
        ((unitTangentLiouvilleMeasure I M).prod ν) :=
      hψ_int.aestronglyMeasurable.comp_snd.mul (hr_c.measurable.comp
        (hfl_c.measurable.comp ((htime.comp measurable_snd).prodMk measurable_fst))
        ).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩; rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas.eNorm]
    have hinner (a : α) : ∫⁻ w, ‖ψ a * shiftedRicci I M k (unitGeodesicFlow I M (time a) w)‖ₑ
        ∂unitTangentLiouvilleMeasure I M =
        ‖ψ a‖ₑ * ∫⁻ w, ‖shiftedRicci I M k w‖ₑ ∂unitTangentLiouvilleMeasure I M := by
      have hm : Measurable fun w ↦ ‖shiftedRicci I M k (unitGeodesicFlow I M (time a) w)‖ₑ :=
        hr_c.eNorm.measurable.comp (hfl_c.measurable.comp (measurable_const.prodMk measurable_id))
      simp_rw [eNorm_mul]
      rw [lintegral_const_mul _ hm,
        lintegral_unitTangentLiouvilleMeasure_comp_unitGeodesicFlow hd hcomp (time a)
          (fun w ↦ ‖shiftedRicci I M k w‖ₑ)]
    simp_rw [Function.uncurry_apply_pair, hinner]
    rw [lintegral_mul_const'' _ hψ_int.aestronglyMeasurable.eNorm]
    exact ENNReal.mul_lt_top hψ_int.2 hInt.2
  rw [integral_integral_swap hjoint_int]
  simp_rw [integral_const_mul, integral_shiftedRicci_comp_unitGeodesicFlow_eq hd hcomp k _ hInt,
    integral_mul_const, mul_assoc]

/-- **1D Fubini–Tonelli integrability upgrade for `shiftedRicci`.** -/
theorem integrable_shiftedRicci_of_intervalIntegral_lintegral_lt_top
    (hd : 1 ≤ Module.finrank ℝ E) (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p)
    (k : ℝ) {l : ℝ} (hl : 0 ≤ l) {φ : ℝ → ℝ}
    (hφ_nn : ∀ t ∈ Icc 0 l, 0 ≤ φ t) (hφ_int : IntegrableOn φ (Icc 0 l) volume)
    (hφ_pos : 0 < ∫ t in (0 : ℝ)..l, φ t)
    (hneg : ∫⁻ w, ENNReal.ofReal (max (-shiftedRicci I M k w) 0)
      ∂unitTangentLiouvilleMeasure I M < ⊤)
    (hpos : ∫⁻ w, ENNReal.ofReal
      (∫ t in (0 : ℝ)..l, φ t * shiftedRicci I M k (unitGeodesicFlow I M t w))
      ∂unitTangentLiouvilleMeasure I M < ⊤) :
    Integrable (shiftedRicci I M k) (unitTangentLiouvilleMeasure I M) :=
  integrable_shiftedRicci_of_weighted_lintegral_lt_top hd hcomp k measurable_id
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ Ioc_subset_Icc_self ht)
    (hφ_int.mono_set Ioc_subset_Icc_self)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hφ_nn t (Ioc_subset_Icc_self ht))
    (by rwa [← intervalIntegral.integral_of_le hl]) hneg
    (by simpa only [intervalIntegral.integral_of_le hl, id_eq] using hpos)

/-- **1D swapped integral formula for `shiftedRicci`.** -/
theorem integral_intervalIntegral_shiftedRicci_eq
    (hd : 1 ≤ Module.finrank ℝ E) (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p)
    (k : ℝ) {l : ℝ} (hl : 0 ≤ l) {φ : ℝ → ℝ} (hφ_int : IntegrableOn φ (Icc 0 l) volume)
    (hInt : Integrable (shiftedRicci I M k) (unitTangentLiouvilleMeasure I M)) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
      (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
    ∫ w, (∫ t in (0 : ℝ)..l, φ t * shiftedRicci I M k (unitGeodesicFlow I M t w))
        ∂unitTangentLiouvilleMeasure I M =
      (∫ t in (0 : ℝ)..l, φ t) *
        (unitSphereVolume (Module.finrank ℝ E) / (Module.finrank ℝ E : ℝ)) *
        ∫ p : M, ((leviCivitaConnection I M).scalarCurvature p -
          (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * k)
          ∂TauCeti.riemannianVolume I M := by
  simpa only [intervalIntegral.integral_of_le hl, id_eq] using
    integral_weighted_shiftedRicci_eq hd hcomp k measurable_id
      (hφ_int.mono_set Ioc_subset_Icc_self) hInt

/-- **1D Fubini–Tonelli upgrade from a pointwise upper bound on finite-volume manifolds.** -/
theorem integrable_shiftedRicci_of_intervalIntegral_le
    [IsFiniteMeasure (unitTangentLiouvilleMeasure I M)]
    (hd : 1 ≤ Module.finrank ℝ E) (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p)
    (k : ℝ) {l c₂ : ℝ} (hl : 0 ≤ l) {φ : ℝ → ℝ}
    (hφ_nn : ∀ t ∈ Icc 0 l, 0 ≤ φ t) (hφ_int : IntegrableOn φ (Icc 0 l) volume)
    (hφ_pos : 0 < ∫ t in (0 : ℝ)..l, φ t)
    (hneg : ∫⁻ w, ENNReal.ofReal (max (-shiftedRicci I M k w) 0)
      ∂unitTangentLiouvilleMeasure I M < ⊤)
    (hbd : ∀ w : UnitTangentBundle I M,
      ∫ t in (0 : ℝ)..l, φ t * shiftedRicci I M k (unitGeodesicFlow I M t w) ≤ c₂) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
      (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
    Integrable (shiftedRicci I M k) (unitTangentLiouvilleMeasure I M) ∧
      Integrable (fun p : M ↦ (leviCivitaConnection I M).scalarCurvature p -
        (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * k)
        (TauCeti.riemannianVolume I M) ∧
      ∫ w, (∫ t in (0 : ℝ)..l, φ t * shiftedRicci I M k (unitGeodesicFlow I M t w))
          ∂unitTangentLiouvilleMeasure I M =
        (∫ t in (0 : ℝ)..l, φ t) *
          (unitSphereVolume (Module.finrank ℝ E) / (Module.finrank ℝ E : ℝ)) *
          ∫ p : M, ((leviCivitaConnection I M).scalarCurvature p -
            (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * k)
            ∂TauCeti.riemannianVolume I M := by
  let _ := toContRiem I M
  have hpos : ∫⁻ w, ENNReal.ofReal
      (∫ t in (0 : ℝ)..l, φ t * shiftedRicci I M k (unitGeodesicFlow I M t w))
      ∂unitTangentLiouvilleMeasure I M < ⊤ :=
    (lintegral_mono fun w ↦ ENNReal.ofReal_le_ofReal (hbd w)).trans_lt <| by
      rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hInt := integrable_shiftedRicci_of_intervalIntegral_lintegral_lt_top hd hcomp k hl
    hφ_nn hφ_int hφ_pos hneg hpos
  exact ⟨hInt, integrable_scalarCurvature_sub_of_integrable_shiftedRicci hd k hInt,
    integral_intervalIntegral_shiftedRicci_eq hd hcomp k hl hφ_int hInt⟩

private def triangleSet (r : ℝ) : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Ioo 0 r ∧ p.2 ∈ Ioo 0 p.1}

private lemma isOpen_triangleSet (r : ℝ) : IsOpen (triangleSet r) :=
  (isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_Ioi.preimage continuous_snd).inter (isOpen_lt continuous_snd continuous_fst))

private lemma integral_triangleSet_eq_iterated {r : ℝ} (hr : 0 ≤ r) {g : ℝ → ℝ → ℝ}
    (hg : IntegrableOn (Function.uncurry g) (triangleSet r) volume) :
    ∫ p in triangleSet r, Function.uncurry g p =
      ∫ τ in (0 : ℝ)..r, ∫ t in (0 : ℝ)..τ, g τ t := by
  have hmeas : MeasurableSet (triangleSet r) := (isOpen_triangleSet r).measurableSet
  have hind : Integrable ((triangleSet r).indicator (Function.uncurry g))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    simpa [Measure.volume_eq_prod] using hg.integrable_indicator hmeas
  rw [← integral_indicator hmeas]
  change ∫ p, (triangleSet r).indicator (Function.uncurry g) p
      ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) = _
  rw [MeasureTheory.integral_prod _ hind, intervalIntegral.integral_of_le hr,
    ← restrict_Ioo_eq_restrict_Ioc, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_); dsimp only
  by_cases hτ : τ ∈ Ioo 0 r
  · rw [indicator_of_mem hτ, intervalIntegral.integral_of_le hτ.1.le,
      ← restrict_Ioo_eq_restrict_Ioc, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); dsimp only
    by_cases ht : t ∈ Ioo 0 τ
    · rw [indicator_of_mem (show (τ, t) ∈ triangleSet r from ⟨hτ, ht⟩), indicator_of_mem ht]; rfl
    · rw [indicator_of_notMem (fun h : (τ, t) ∈ triangleSet r ↦ ht h.2), indicator_of_notMem ht]
  · rw [indicator_of_notMem hτ]
    have hz : (fun t : ℝ ↦ (triangleSet r).indicator (Function.uncurry g) (τ, t)) = fun _ ↦ 0 :=
      funext fun t ↦ indicator_of_notMem (fun h : (τ, t) ∈ triangleSet r ↦ hτ h.1) _
    rw [hz, integral_zero]

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)] in
private lemma triangle_shiftedRicci_eq_iterated
    (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) (k : ℝ) {r : ℝ} (hr : 0 ≤ r)
    {φ : ℝ → ℝ → ℝ} (hφ_int : IntegrableOn (Function.uncurry φ) (triangleSet r) volume)
    (w : UnitTangentBundle I M) :
    ∫ p in triangleSet r, Function.uncurry φ p * shiftedRicci I M k (unitGeodesicFlow I M p.2 w) =
      ∫ τ in (0 : ℝ)..r, ∫ t in (0 : ℝ)..τ,
        φ τ t * shiftedRicci I M k (unitGeodesicFlow I M t w) := by
  have hrc : Continuous fun t : ℝ ↦ shiftedRicci I M k (unitGeodesicFlow I M t w) :=
    (continuous_shiftedRicci (I := I) (M := M) k).comp
      ((continuous_unitGeodesicFlow hcomp).comp (continuous_id.prodMk continuous_const))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hrc.continuousOn
  have hgw : IntegrableOn (Function.uncurry fun τ t ↦
      φ τ t * shiftedRicci I M k (unitGeodesicFlow I M t w)) (triangleSet r) volume := by
    refine Integrable.mono' (hφ_int.norm.mul_const C)
      (hφ_int.aestronglyMeasurable.mul (hrc.measurable.comp measurable_snd).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (isOpen_triangleSet r).measurableSet] with p hp
    rw [Function.uncurry_apply_pair, norm_mul]
    exact mul_le_mul_of_nonneg_left (hC p.2 ⟨hp.2.1.le, hp.2.2.le.trans hp.1.2.le⟩) (norm_nonneg _)
  exact integral_triangleSet_eq_iterated hr hgw

/-- **2D Fubini–Tonelli integrability upgrade for `shiftedRicci` on `{0 < τ < r, 0 < t < τ}`.** -/
theorem integrable_shiftedRicci_of_triangleIntegral_lintegral_lt_top
    (hd : 1 ≤ Module.finrank ℝ E) (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p)
    (k : ℝ) {r : ℝ} (hr : 0 ≤ r) {φ : ℝ → ℝ → ℝ}
    (hφ_nn : ∀ τ ∈ Ioo 0 r, ∀ t ∈ Ioo 0 τ, 0 ≤ φ τ t)
    (hφ_int : IntegrableOn (Function.uncurry φ)
      {p : ℝ × ℝ | p.1 ∈ Ioo 0 r ∧ p.2 ∈ Ioo 0 p.1} volume)
    (hφ_pos : 0 < ∫ τ in (0 : ℝ)..r, ∫ t in (0 : ℝ)..τ, φ τ t)
    (hneg : ∫⁻ w, ENNReal.ofReal (max (-shiftedRicci I M k w) 0)
      ∂unitTangentLiouvilleMeasure I M < ⊤)
    (hpos : ∫⁻ w, ENNReal.ofReal
      (∫ τ in (0 : ℝ)..r, ∫ t in (0 : ℝ)..τ,
        φ τ t * shiftedRicci I M k (unitGeodesicFlow I M t w))
      ∂unitTangentLiouvilleMeasure I M < ⊤) :
    Integrable (shiftedRicci I M k) (unitTangentLiouvilleMeasure I M) := by
  have hT_meas : MeasurableSet (triangleSet r) := (isOpen_triangleSet r).measurableSet
  refine integrable_shiftedRicci_of_weighted_lintegral_lt_top hd hcomp k measurable_snd
    ((ae_restrict_mem hT_meas).mono fun p hp ↦ ⟨hp.2.1.le, hp.2.2.le.trans hp.1.2.le⟩)
    hφ_int ((ae_restrict_mem hT_meas).mono fun p hp ↦ hφ_nn p.1 hp.1 p.2 hp.2)
    (by rwa [integral_triangleSet_eq_iterated hr hφ_int]) hneg ?_
  simpa only [triangle_shiftedRicci_eq_iterated hcomp k hr hφ_int] using hpos

/-- **2D swapped integral formula for `shiftedRicci` on `{0 < τ < r, 0 < t < τ}`.** -/
theorem integral_triangleIntegral_shiftedRicci_eq
    (hd : 1 ≤ Module.finrank ℝ E) (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p)
    (k : ℝ) {r : ℝ} (hr : 0 ≤ r) {φ : ℝ → ℝ → ℝ}
    (hφ_int : IntegrableOn (Function.uncurry φ)
      {p : ℝ × ℝ | p.1 ∈ Ioo 0 r ∧ p.2 ∈ Ioo 0 p.1} volume)
    (hInt : Integrable (shiftedRicci I M k) (unitTangentLiouvilleMeasure I M)) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
      (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
    ∫ w, (∫ τ in (0 : ℝ)..r, ∫ t in (0 : ℝ)..τ,
        φ τ t * shiftedRicci I M k (unitGeodesicFlow I M t w))
        ∂unitTangentLiouvilleMeasure I M =
      (∫ τ in (0 : ℝ)..r, ∫ t in (0 : ℝ)..τ, φ τ t) *
        (unitSphereVolume (Module.finrank ℝ E) / (Module.finrank ℝ E : ℝ)) *
        ∫ p : M, ((leviCivitaConnection I M).scalarCurvature p -
          (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * k)
          ∂TauCeti.riemannianVolume I M := by
  let _ := toContRiem I M; dsimp only
  have hmain := integral_weighted_shiftedRicci_eq hd hcomp k measurable_snd
    (ν := volume.restrict (triangleSet r)) hφ_int hInt
  simp_rw [triangle_shiftedRicci_eq_iterated hcomp k hr hφ_int] at hmain
  rwa [integral_triangleSet_eq_iterated hr hφ_int] at hmain

/-- **2D Fubini–Tonelli upgrade from a pointwise upper bound on finite-volume manifolds.** -/
theorem integrable_shiftedRicci_of_triangleIntegral_le
    [IsFiniteMeasure (unitTangentLiouvilleMeasure I M)]
    (hd : 1 ≤ Module.finrank ℝ E) (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p)
    (k : ℝ) {r c₂ : ℝ} (hr : 0 ≤ r) {φ : ℝ → ℝ → ℝ}
    (hφ_nn : ∀ τ ∈ Ioo 0 r, ∀ t ∈ Ioo 0 τ, 0 ≤ φ τ t)
    (hφ_int : IntegrableOn (Function.uncurry φ)
      {p : ℝ × ℝ | p.1 ∈ Ioo 0 r ∧ p.2 ∈ Ioo 0 p.1} volume)
    (hφ_pos : 0 < ∫ τ in (0 : ℝ)..r, ∫ t in (0 : ℝ)..τ, φ τ t)
    (hneg : ∫⁻ w, ENNReal.ofReal (max (-shiftedRicci I M k w) 0)
      ∂unitTangentLiouvilleMeasure I M < ⊤)
    (hbd : ∀ w : UnitTangentBundle I M,
      ∫ τ in (0 : ℝ)..r, ∫ t in (0 : ℝ)..τ,
        φ τ t * shiftedRicci I M k (unitGeodesicFlow I M t w) ≤ c₂) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
      (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
    Integrable (shiftedRicci I M k) (unitTangentLiouvilleMeasure I M) ∧
      Integrable (fun p : M ↦ (leviCivitaConnection I M).scalarCurvature p -
        (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * k)
        (TauCeti.riemannianVolume I M) ∧
      ∫ w, (∫ τ in (0 : ℝ)..r, ∫ t in (0 : ℝ)..τ,
          φ τ t * shiftedRicci I M k (unitGeodesicFlow I M t w))
          ∂unitTangentLiouvilleMeasure I M =
        (∫ τ in (0 : ℝ)..r, ∫ t in (0 : ℝ)..τ, φ τ t) *
          (unitSphereVolume (Module.finrank ℝ E) / (Module.finrank ℝ E : ℝ)) *
          ∫ p : M, ((leviCivitaConnection I M).scalarCurvature p -
            (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * k)
            ∂TauCeti.riemannianVolume I M := by
  let _ := toContRiem I M
  have hpos : ∫⁻ w, ENNReal.ofReal
      (∫ τ in (0 : ℝ)..r, ∫ t in (0 : ℝ)..τ,
        φ τ t * shiftedRicci I M k (unitGeodesicFlow I M t w))
      ∂unitTangentLiouvilleMeasure I M < ⊤ :=
    (lintegral_mono fun w ↦ ENNReal.ofReal_le_ofReal (hbd w)).trans_lt <| by
      rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hInt := integrable_shiftedRicci_of_triangleIntegral_lintegral_lt_top hd hcomp k hr
    hφ_nn hφ_int hφ_pos hneg hpos
  exact ⟨hInt, integrable_scalarCurvature_sub_of_integrable_shiftedRicci hd k hInt,
    integral_triangleIntegral_shiftedRicci_eq hd hcomp k hr hφ_int hInt⟩

end GeodesicFlowFubini
end ShiftedRicciLiouville

/-! ### Section 3: Geodesic sphere area and closed-ball polar volume bridges -/

section GeodesicSphereArea

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The **geodesic sphere area** (untruncated radial Jacobian area integral) at `p : M` and radius
`r : ℝ`, defined as the unit-sphere fiber integral of `radialAreaDensity I M p θ.1 r`. -/
def geodesicSphereArea (p : M) (r : ℝ) : ℝ :=
  let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
  have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
  ∫ θ : Metric.sphere (0 : TangentSpace I p) 1, radialAreaDensity I M p θ.1 r
    ∂Measure.toSphere (volume : Measure (TangentSpace I p))

/-- Definitional formula for `geodesicSphereArea`. -/
theorem geodesicSphereArea_def (p : M) (r : ℝ) :
    geodesicSphereArea I M p r =
      (let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
       have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
       ∫ θ : Metric.sphere (0 : TangentSpace I p) 1, radialAreaDensity I M p θ.1 r
         ∂Measure.toSphere (volume : Measure (TangentSpace I p))) := by rw [geodesicSphereArea]

variable {I M}

/-- For `0 ≤ r`, `geodesicSphereArea I M p r` is nonnegative. -/
theorem geodesicSphereArea_nonneg (p : M) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ geodesicSphereArea I M p r := by
  rw [geodesicSphereArea_def]; let _ : MeasurableSpace (TangentSpace I p) := borel _
  have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
  exact integral_nonneg fun θ ↦ radialAreaDensity_nonneg p θ.1 hr

private theorem continuous_normDet_mfderiv_riemannianExp_totalSpace
    [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M] :
    Continuous fun z : TangentBundle I M ↦ LinearMap.normDet
        (mfderiv 𝓘(ℝ, TangentSpace I z.proj) I (riemannianExp I M z.proj) z.2).toLinearMap := by
  let _ := toContRiem I M
  have _ : IsManifold I (0 + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
  rw [continuous_iff_continuousAt]; intro z₀
  set α := z₀.proj; set e := trivializationAt E (TangentSpace I) α
  set zBase := zeroSection E (TangentSpace I) α; set n := Module.finrank ℝ E
  set bE := Module.finBasis ℝ E; set F := EuclideanSpace ℝ (Fin n)
  set bF := EuclideanSpace.basisFun (Fin n) ℝ
  let L_FE : F ≃L[ℝ] E := (bF.toBasis.equiv bE (Equiv.refl _)).toContinuousLinearEquiv
  have hz₀_src : z₀ ∈ (extChartAt I.tangent zBase).source := by
    rw [extChartAt_source, TangentBundle.mem_chart_source_iff]; exact mem_chart_source H α
  let G : E × E → M := fun u ↦
    (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.2)
      ((extChartAt I.tangent zBase).symm u)
  have hG_smooth : ContMDiffOn 𝓘(ℝ, E × E) I ∞ G (extChartAt I.tangent zBase).target := by
    have hexp : ContMDiff I.tangent I ∞
        (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.2) := by
      rw [← contMDiffOn_univ]
      exact contMDiffOn_riemannianExp_tangentBundle.mono fun z _ ↦ by
        change z.2 ∈ expDomain I M z.proj
        rw [expDomain_eq_univ_of_completeSpace (I := I) z.proj]; exact mem_univ _
    exact hexp.comp_contMDiffOn (contMDiffOn_extChartAt_symm zBase)
  have hG_open : IsOpen (extChartAt I.tangent zBase).target := isOpen_extChartAt_target zBase
  have hnum : ContinuousAt (fun z : TangentBundle I M ↦
      Real.sqrt ((Matrix.of fun i j : Fin n ↦
        ⟪mfderiv 𝓘(ℝ, E × E) I G (extChartAt I.tangent zBase z) (0, bE i),
          mfderiv 𝓘(ℝ, E × E) I G (extChartAt I.tangent zBase z) (0, bE j)⟫_ℝ).det)) z₀ :=
    (Real.continuous_sqrt.comp continuous_id.matrix_det).continuousAt.comp <|
      ((continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
        (hG_smooth.contDiffOn_inner_mfderiv (m := 0) (by simp) hG_open (0, bE i)
          (0, bE j)).continuousOn).continuousAt (hG_open.mem_nhds
            ((extChartAt I.tangent zBase).map_source hz₀_src))).comp
        ((continuousOn_extChartAt zBase).continuousAt
          ((isOpen_extChartAt_source zBase).mem_nhds hz₀_src))
  have hα : α ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) α
  have hden : ContinuousAt (fun z : TangentBundle I M ↦
      TauCeti.chartVolumeDensity (I := I) α z.proj) z₀ :=
    ((contMDiffOn_chartVolumeDensity (I := I) (n := 0) α).continuousOn.continuousAt
      (e.open_baseSet.mem_nhds hα)).comp
      (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt
  refine (hnum.div hden (TauCeti.chartVolumeDensity_pos (I := I) α hα).ne').congr ?_
  filter_upwards [(isOpen_extChartAt_source zBase).mem_nhds hz₀_src] with z hz
  have hz_tgt := (extChartAt I.tangent zBase).map_source hz
  have hz_proj : z.proj ∈ (chartAt H α).source := by
    rw [extChartAt_source, TangentBundle.mem_chart_source_iff] at hz; exact hz
  have hz_base : z.proj ∈ e.baseSet := by
    dsimp only [e]; rwa [TangentBundle.trivializationAt_baseSet]
  set q := extChartAt I α z.proj; set vE := (e z).2
  have hchart_eq (z' : TangentBundle I M) :
      extChartAt I.tangent zBase z' = (extChartAt I α z'.proj, (e z').2) := by
    apply Prod.ext; · rfl
    · change (chartAt (ModelProd H E) zBase z').2 = (e z').2
      rw [TangentBundle.coe_chartAt_snd, TangentBundle.trivializationAt_apply_tangentCoordChange]
      rfl
  have hchart_z : extChartAt I.tangent zBase z = (q, vE) := hchart_eq z
  have hslice_eq (wE : E) : G (q, wE) = riemannianExp I M z.proj (e.symmL ℝ z.proj wE) := by
    set z' : TangentBundle I M := TotalSpace.mk' E z.proj (e.symmL ℝ z.proj wE)
    have hz'_src : z' ∈ (extChartAt I.tangent zBase).source := by
      rw [extChartAt_source, TangentBundle.mem_chart_source_iff]; exact hz_proj
    have hqz' : extChartAt I.tangent zBase z' = (q, wE) := by
      rw [hchart_eq z']; refine Prod.ext rfl ?_
      change (e ⟨z.proj, e.symmL ℝ z.proj wE⟩).2 = wE
      rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hz_base,
        e.continuousLinearMapAt_symmL hz_base]
    dsimp only [G]; rw [← hqz', (extChartAt I.tangent zBase).left_inv hz'_src]
  have hvE_eq : e.symmL ℝ z.proj vE = z.2 := by
    change e.symmL ℝ z.proj (e ⟨z.proj, z.2⟩).2 = z.2
    rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hz_base,
      e.symmL_continuousLinearMapAt hz_base]
  have hderiv_vec (u : E) : mfderiv 𝓘(ℝ, E × E) I G (q, vE) (0, u) =
      mfderiv 𝓘(ℝ, TangentSpace I z.proj) I (riemannianExp I M z.proj) z.2
        (e.symmL ℝ z.proj u) := by
    have hmd_G : MDifferentiableAt 𝓘(ℝ, E × E) I G (q, vE) :=
      (hG_smooth.contMDiffAt (hG_open.mem_nhds (hchart_z ▸ hz_tgt))).mdifferentiableAt (by simp)
    have hmd_exp : MDifferentiableAt 𝓘(ℝ, TangentSpace I z.proj) I (riemannianExp I M z.proj) z.2 :=
      ((contMDiffOn_riemannianExp z.proj).contMDiffAt
        (by rw [expDomain_eq_univ_of_completeSpace (I := I) z.proj]; exact univ_mem)
        ).mdifferentiableAt (by simp)
    have h1 := hmd_G.hasMFDerivAt.comp vE (hasMFDerivAt_iff_hasFDerivAt.mpr
      ((hasFDerivAt_const q vE).prodMk (hasFDerivAt_id vE)))
    have h2 := (hvE_eq ▸ hmd_exp.hasMFDerivAt).comp vE
      (hasMFDerivAt_iff_hasFDerivAt.mpr (e.symmL ℝ z.proj).hasFDerivAt)
    have hfun : G ∘ (fun w : E ↦ (q, w)) = riemannianExp I M z.proj ∘ e.symmL ℝ z.proj :=
      funext hslice_eq
    have h12u := DFunLike.congr_fun ((h1.mfderiv.symm.trans (by rw [hfun])).trans h2.mfderiv) u
    change mfderiv 𝓘(ℝ, E × E) I G (q, vE) (0, u) =
      mfderiv 𝓘(ℝ, TangentSpace I z.proj) I (riemannianExp I M z.proj) (e.symmL ℝ z.proj vE)
        (e.symmL ℝ z.proj u) at h12u
    rwa [hvE_eq] at h12u
  let S : F →ₗ[ℝ] TangentSpace I z.proj := (e.symmL ℝ z.proj).toLinearMap.comp L_FE.toLinearMap
  let T : TangentSpace I z.proj →ₗ[ℝ] TangentSpace I (riemannianExp I M z.proj z.2) :=
    (mfderiv 𝓘(ℝ, TangentSpace I z.proj) I (riemannianExp I M z.proj) z.2).toLinearMap
  have hSb (i : Fin n) : S (bF i) = e.symmL ℝ z.proj (bE i) := by
    change e.symmL ℝ z.proj ((bF.toBasis.equiv bE (Equiv.refl _)) (bF.toBasis i)) = _
    rw [bF.toBasis.equiv_apply i bE (Equiv.refl _)]; rfl
  have hS_det : LinearMap.normDet S = TauCeti.chartVolumeDensity (I := I) α z.proj := by
    have hsq := LinearMap.normDet_sq_eq_det_gram S bF
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hsq
    refine (sq_eq_sq₀ (LinearMap.normDet_nonneg S)
      (TauCeti.chartVolumeDensity_nonneg α z.proj)).mp ?_
    rw [hsq, TauCeti.chartVolumeDensity_sq]
    exact congrArg Matrix.det <| by
      ext i j; simp [Matrix.gram_apply, Riemannian.Tensor.chartGramMatrix_apply,
        Riemannian.Tensor.chartLocalFrame_eq_symmL, hSb]; rfl
  have hTS_det : LinearMap.normDet (T.comp S) =
      Real.sqrt ((Matrix.of fun i j : Fin n ↦
        ⟪mfderiv 𝓘(ℝ, E × E) I G (extChartAt I.tangent zBase z) (0, bE i),
          mfderiv 𝓘(ℝ, E × E) I G (extChartAt I.tangent zBase z) (0, bE j)⟫_ℝ).det) := by
    have hsq := LinearMap.normDet_sq_eq_det_gram (T.comp S) bF
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hsq
    rw [← Real.sqrt_sq (LinearMap.normDet_nonneg (T.comp S)), hsq]
    have hG_eq : G (q, vE) = riemannianExp I M z.proj z.2 := (hslice_eq vE).trans (by rw [hvE_eq])
    have hmat : Matrix.gram ℝ (fun i : Fin n ↦ (T.comp S) (bF i)) =
        Matrix.of fun i j : Fin n ↦
          ⟪mfderiv 𝓘(ℝ, E × E) I G (q, vE) (0, bE i),
            mfderiv 𝓘(ℝ, E × E) I G (q, vE) (0, bE j)⟫_ℝ := by
      ext i j
      change ⟪T (S (bF i)), T (S (bF j))⟫_ℝ =
        ⟪mfderiv 𝓘(ℝ, E × E) I G (q, vE) (0, bE i), mfderiv 𝓘(ℝ, E × E) I G (q, vE) (0, bE j)⟫_ℝ
      rw [hSb i, hSb j, hderiv_vec (bE i), hderiv_vec (bE j)]
      generalize G (q, vE) = y at hG_eq ⊢; cases hG_eq; rfl
    rw [hmat]; generalize extChartAt I.tangent zBase z = u at hchart_z ⊢; cases hchart_z; rfl
  dsimp only [Pi.div_apply]
  rw [← hTS_det, LinearMap.normDet_comp_of_finrank_eq S T (by
      simp [F, n, TauCeti.finrank_tangentSpace]),
    hS_det, mul_div_cancel_right₀ _ (TauCeti.chartVolumeDensity_pos (I := I) α hz_base).ne']; rfl

/-- Joint continuity of `(w, r) ↦ radialAreaDensity I M w.1.proj w.1.2 r` on
`UnitTangentBundle I M × ℝ` for complete boundaryless smooth Riemannian manifolds. -/
theorem continuous_radialAreaDensity_unitTangent
    [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M] :
    Continuous fun p : UnitTangentBundle I M × ℝ ↦
      radialAreaDensity I M p.1.1.proj p.1.1.2 p.2 := by
  have hsmul : Continuous fun p : UnitTangentBundle I M × ℝ ↦
      (TotalSpace.mk' E p.1.1.proj (p.2 • p.1.1.2) : TangentBundle I M) := by
    rw [continuous_iff_continuousAt]; intro ⟨w₀, r₀⟩
    set α := w₀.1.proj; set e := trivializationAt E (TangentSpace I) α
    have hw₀ : α ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) α
    have hproj : Continuous fun p : UnitTangentBundle I M × ℝ ↦ p.1.1.proj :=
      (FiberBundle.continuous_proj E (TangentSpace I)).comp
        (continuous_subtype_val.comp continuous_fst)
    have he_at : ContinuousAt (fun p : UnitTangentBundle I M × ℝ ↦ (e p.1.1).2) (w₀, r₀) :=
      continuous_snd.continuousAt.comp <| ContinuousAt.comp (g := (e : TangentBundle I M → M × E))
        (e.continuousOn.continuousAt (e.open_source.mem_nhds (e.mem_source.mpr hw₀)))
        (continuous_subtype_val.comp continuous_fst).continuousAt
    refine ((e.continuousOn_symm.continuousAt
        ((e.open_baseSet.prod isOpen_univ).mem_nhds ⟨hw₀, mem_univ _⟩)).comp
        (hproj.continuousAt.prodMk (continuous_snd.continuousAt.smul he_at))).congr_of_eventuallyEq
      ?_
    filter_upwards [(e.open_baseSet.preimage hproj).mem_nhds hw₀] with p hp
    have hlin : p.2 • (e p.1.1).2 = (e ⟨p.1.1.proj, p.2 • p.1.1.2⟩).2 := by
      rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hp,
        ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hp, map_smul]
    change (⟨p.1.1.proj, p.2 • p.1.1.2⟩ : TangentBundle I M) =
      ⟨p.1.1.proj, e.symm p.1.1.proj (p.2 • (e p.1.1).2)⟩
    rw [hlin, e.symm_apply_apply_mk hp]
  exact ((continuous_snd.pow (Module.finrank ℝ E - 1)).mul
    ((continuous_normDet_mfderiv_riemannianExp_totalSpace (I := I) (M := M)).comp hsmul)).congr
    fun _ ↦ by rw [radialAreaDensity_def]; rfl

/-- Joint continuity of `(p, r) ↦ geodesicSphereArea I M p r` on `M × ℝ` for complete
boundaryless smooth Riemannian manifolds. -/
theorem continuous_geodesicSphereArea
    [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M] :
    Continuous fun q : M × ℝ ↦ geodesicSphereArea I M q.1 q.2 := by
  let _ := toContRiem I M; rw [continuous_iff_continuousAt]; intro ⟨p₀, r₀⟩
  set e := trivializationAt E (TangentSpace I) p₀; set c := Module.finBasis ℝ E
  set V := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  set bV := EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ; set SV := Metric.sphere (0 : V) 1
  have hp₀ : p₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p₀
  let Ψ : e.baseSet × SV → UnitTangentBundle I M := fun x ↦
    ⟨⟨x.1.1, (e.orthonormalFrame c bV x.1) x.2.1⟩, (mem_unitTangentSet_iff I M).mpr (by simp)⟩
  have hΨ : Continuous Ψ := Continuous.subtype_mk
    ((continuous_mk_orthonormalFrame (I := I) (M := M) p₀).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _
  let F_loc : (e.baseSet × ℝ) × SV → ℝ := fun q ↦
    radialAreaDensity I M (Ψ (q.1.1, q.2)).1.proj (Ψ (q.1.1, q.2)).1.2 q.1.2
  have hF : Continuous F_loc := (continuous_radialAreaDensity_unitTangent (I := I) (M := M)).comp
    ((hΨ.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
      (continuous_snd.comp continuous_fst))
  have hint_c : Continuous fun pr : e.baseSet × ℝ ↦
      ∫ u : SV, F_loc (pr, u) ∂Measure.toSphere (volume : Measure V) := by
    rw [continuous_iff_continuousAt]; intro pr₀
    have _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
    have _ : LocallyCompactSpace e.baseSet := e.open_baseSet.locallyCompactSpace
    obtain ⟨K, hK_c, hK_nhds⟩ := exists_compact_mem_nhds pr₀
    obtain ⟨C, hC⟩ := (hK_c.prod isCompact_univ).exists_bound_of_continuousOn hF.continuousOn
    exact (MeasureTheory.continuousOn_of_dominated (bound := fun _ : SV ↦ C)
      (fun pr _ ↦ (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun pr hpr ↦ ae_of_all _ fun u ↦ hC (pr, u) ⟨hpr, mem_univ u⟩) (integrable_const C)
      (ae_of_all _ fun u ↦ (hF.comp (continuous_id.prodMk continuous_const)).continuousOn)
      ).continuousAt hK_nhds
  have hsub :
      ContinuousOn (fun q : M × ℝ ↦ geodesicSphereArea I M q.1 q.2) (e.baseSet ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hint_c.comp (Continuous.prodMk
      (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) fun q ↦ q.2.1)
      (continuous_snd.comp continuous_subtype_val))).congr fun q ↦ ?_
    change ∫ u : SV, radialAreaDensity I M q.1.1 ((e.orthonormalFrame c bV ⟨q.1.1, q.2.1⟩) u.1)
        q.1.2 ∂Measure.toSphere (volume : Measure V) = geodesicSphereArea I M q.1.1 q.1.2
    rw [geodesicSphereArea_def]
    let _ : MeasurableSpace (TangentSpace I q.1.1) := borel _
    have _ : BorelSpace (TangentSpace I q.1.1) := ⟨rfl⟩
    exact integral_toSphere_linearIsometryEquiv (e.orthonormalFrame c bV ⟨q.1.1, q.2.1⟩)
      (fun θ ↦ radialAreaDensity I M q.1.1 θ.1 q.1.2)
  exact hsub.continuousAt ((e.open_baseSet.prod isOpen_univ).mem_nhds ⟨hp₀, mem_univ r₀⟩)

section SphereAreaDisintegration

variable [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]

/-- **Bochner disintegration of `radialAreaDensity` into `geodesicSphereArea`.** -/
theorem integral_radialAreaDensity_eq_integral_geodesicSphereArea (r : ℝ)
    (hInt : Integrable (fun w : UnitTangentBundle I M ↦ radialAreaDensity I M w.1.proj w.1.2 r)
      (unitTangentLiouvilleMeasure I M)) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
      (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
    ∫ w, radialAreaDensity I M w.1.proj w.1.2 r ∂unitTangentLiouvilleMeasure I M =
      ∫ p : M, geodesicSphereArea I M p r ∂TauCeti.riemannianVolume I M := by
  let _ := toContRiem I M; dsimp only; exact integral_unitTangentLiouvilleMeasure hInt

variable [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M]

/-- **Tonelli disintegration of `radialAreaDensity` into `geodesicSphereArea`.** -/
theorem lintegral_unitTangentLiouvilleMeasure_radialAreaDensity {r : ℝ} (hr : 0 ≤ r) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
      (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
    ∫⁻ w, ENNReal.ofReal (radialAreaDensity I M w.1.proj w.1.2 r)
        ∂unitTangentLiouvilleMeasure I M =
      ∫⁻ p : M, ENNReal.ofReal (geodesicSphereArea I M p r) ∂TauCeti.riemannianVolume I M := by
  let _ := toContRiem I M; dsimp only
  have hcont_r : Continuous fun w : UnitTangentBundle I M ↦
      radialAreaDensity I M w.1.proj w.1.2 r :=
    (continuous_radialAreaDensity_unitTangent (I := I) (M := M)).comp
      (continuous_id.prodMk continuous_const)
  simpa only [geodesicSphereArea_def] using
    lintegral_unitTangentLiouvilleMeasure_ofReal_continuous (I := I) (M := M) hcont_r
      fun w ↦ radialAreaDensity_nonneg w.1.proj w.1.2 hr

/-- **Disintegration of `radialAreaDensity` into the Bochner integral of `geodesicSphereArea`.** -/
theorem lintegral_unitTangentLiouvilleMeasure_radialAreaDensity_eq_integral_geodesicSphereArea
    {r : ℝ} (hr : 0 ≤ r)
    (hInt :
      let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
        (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
      Integrable (fun p : M ↦ geodesicSphereArea I M p r) (TauCeti.riemannianVolume I M)) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
      (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
    ∫⁻ w, ENNReal.ofReal (radialAreaDensity I M w.1.proj w.1.2 r)
        ∂unitTangentLiouvilleMeasure I M =
      ENNReal.ofReal (∫ p : M, geodesicSphereArea I M p r ∂TauCeti.riemannianVolume I M) := by
  let _ := toContRiem I M; dsimp only at hInt ⊢
  rw [lintegral_unitTangentLiouvilleMeasure_radialAreaDensity hr,
    ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun p ↦ geodesicSphereArea_nonneg p hr)]

end SphereAreaDisintegration

section ClosedBallPolar

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M]

/-- **Closed geodesic balls and open geodesic balls have equal Riemannian volume** in every
positive dimension `1 ≤ finrank ℝ E` on a complete boundaryless smooth Riemannian manifold. -/
theorem riemannianVolume_closedBall_eq_riemannianVolume_ball
    (hdim : 1 ≤ Module.finrank ℝ E) (p : M) (r : ℝ) :
    (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
       (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
     TauCeti.riemannianVolume I M (Metric.closedBall p r)) =
      (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
         (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
       TauCeti.riemannianVolume I M (Metric.ball p r)) := by
  let _ := toContRiem I M; dsimp only
  rw [riemannianVolume_ball_eq_lintegral_radialAreaDensity hdim p r]
  have h1 := lintegral_riemannianVolume_eq_polar (I := I) hdim p
    (φ := (Metric.closedBall p r).indicator 1)
    (measurable_const.indicator Metric.isClosed_closedBall.measurableSet)
  rw [lintegral_indicator_one Metric.isClosed_closedBall.measurableSet] at h1
  rw [h1]; refine lintegral_congr fun v ↦ ?_
  set u := tangentEquivEuclidean (I := I) p v.1
  have hv1 : ‖u‖ = 1 := by rw [LinearIsometryEquiv.norm_map, mem_sphere_zero_iff_norm.mp v.2]
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun t ↦ ?_
  by_cases ht0 : 0 < t
  · have hmem (hcut : ENNReal.ofReal t < cutTime I M p u) :
        riemannianExp I M p (t • u) ∈ Metric.closedBall p r ↔ t ≤ r := by
      rw [mem_closedBall, dist_comm, dist_riemannianExp_eq_of_le_cutTime hv1 ht0.le hcut.le]
    by_cases htr : t ≤ r
    · simp only [indicator_of_mem (mem_Ioi.mpr ht0),
        indicator_of_mem (show t ∈ Ioc 0 r from ⟨ht0, htr⟩)]
      split_ifs with hcut
      · simp [indicator_of_mem ((hmem hcut).mpr htr)]
      · rfl
    · simp only [indicator_of_mem (mem_Ioi.mpr ht0),
        indicator_of_notMem (fun h : t ∈ Ioc 0 r ↦ htr h.2)]
      split_ifs with hcut
      · simp [indicator_of_notMem (mt (hmem hcut).mp htr)]
      · rfl
  · simp [indicator_of_notMem (fun h : t ∈ Ioi 0 ↦ ht0 h),
      indicator_of_notMem (fun h : t ∈ Ioc 0 r ↦ ht0 h.1)]

/-- **Closed-ball polar volume upper bound up to `firstConjugateTime`.** -/
theorem riemannianVolume_closedBall_le_lintegral_firstConjugateTime
    (hdim : 1 ≤ Module.finrank ℝ E) (p : M) (R : ℝ) :
    (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
       (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
     TauCeti.riemannianVolume I M (Metric.closedBall p R)) ≤
      (let _ : MeasurableSpace (TangentSpace I p) := borel _
       have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
       ∫⁻ θ : Metric.sphere (0 : TangentSpace I p) 1, ∫⁻ r in Ioo (0 : ℝ) R,
         (if ENNReal.ofReal r < firstConjugateTime I M p θ.1
          then ENNReal.ofReal (radialAreaDensity I M p θ.1 r) else 0)
         ∂volume ∂Measure.toSphere (volume : Measure (TangentSpace I p))) := by
  let _ := toContRiem I M; dsimp only
  let _ : MeasurableSpace (TangentSpace I p) := borel _
  have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
  rw [riemannianVolume_closedBall_eq_riemannianVolume_ball hdim p R,
    riemannianVolume_ball_eq_lintegral_radialAreaDensity hdim p R,
    ← lintegral_toSphere_linearIsometryEquiv (tangentEquivEuclidean (I := I) p)]
  refine lintegral_mono fun v ↦ setLIntegral_mono' measurableSet_Ioo fun r _ ↦ ?_
  have hu : ‖tangentEquivEuclidean (I := I) p v.1‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, mem_sphere_zero_iff_norm.mp v.2]
  split_ifs with hcut hconj
  · exact le_rfl
  · exact absurd (hcut.trans_le (cutTime_le_firstConjugateTime p hu)) hconj
  · exact zero_le
  · exact le_rfl

/-- **Closed-ball volume upper bound by integrating `geodesicSphereArea`.** -/
theorem riemannianVolume_closedBall_le_lintegral_geodesicSphereArea
    (hdim : 1 ≤ Module.finrank ℝ E) (p : M) (R : ℝ) :
    (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
       (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
     TauCeti.riemannianVolume I M (Metric.closedBall p R)) ≤
      ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (geodesicSphereArea I M p r) ∂volume := by
  let _ := toContRiem I M
  let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
  have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
  have hcont_rad : Continuous fun q : Metric.sphere (0 : TangentSpace I p) 1 × ℝ ↦
      radialAreaDensity I M p q.1.1 q.2 :=
    (continuous_radialAreaDensity_unitTangent (I := I) (M := M)).comp
      (((continuous_mk_unitTangent I M p).comp continuous_fst).prodMk continuous_snd)
  calc TauCeti.riemannianVolume I M (Metric.closedBall p R)
      ≤ ∫⁻ θ : Metric.sphere (0 : TangentSpace I p) 1,
          ∫⁻ r in Ioo (0 : ℝ) R,
            (if ENNReal.ofReal r < firstConjugateTime I M p θ.1
             then ENNReal.ofReal (radialAreaDensity I M p θ.1 r) else 0)
          ∂volume ∂Measure.toSphere (volume : Measure (TangentSpace I p)) :=
        riemannianVolume_closedBall_le_lintegral_firstConjugateTime hdim p R
    _ ≤ ∫⁻ θ : Metric.sphere (0 : TangentSpace I p) 1,
          ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (radialAreaDensity I M p θ.1 r)
          ∂volume ∂Measure.toSphere (volume : Measure (TangentSpace I p)) :=
        lintegral_mono fun _ ↦ setLIntegral_mono' measurableSet_Ioo fun _ _ ↦ by split_ifs <;> simp
    _ = ∫⁻ r in Ioo (0 : ℝ) R, ∫⁻ θ : Metric.sphere (0 : TangentSpace I p) 1,
            ENNReal.ofReal (radialAreaDensity I M p θ.1 r)
          ∂Measure.toSphere (volume : Measure (TangentSpace I p)) ∂volume :=
        lintegral_lintegral_swap (ENNReal.measurable_ofReal.comp hcont_rad.measurable).aemeasurable
    _ = ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (geodesicSphereArea I M p r) ∂volume := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        have hcp : Continuous fun θ : Metric.sphere (0 : TangentSpace I p) 1 ↦
            radialAreaDensity I M p θ.1 r :=
          hcont_rad.comp (continuous_id.prodMk (continuous_const (y := r)))
        rw [geodesicSphereArea_def]
        exact (ofReal_integral_eq_lintegral_ofReal
          (hcp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (ae_of_all _ fun θ ↦ radialAreaDensity_nonneg p θ.1 hr.1.le)).symm

end ClosedBallPolar

end GeodesicSphereArea

/-! ### Section 4: Concrete `[Nontrivial]` examples -/

section Examples

example :
    let B : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      ⟨⟨fun x ↦ ⟨⟨fun y ↦ 2 * x 0 * y 0 + 5 * x 1 * y 1, fun _ _ ↦ by simp; ring⟩,
          fun _ _ ↦ by simp; ring⟩, fun _ _ ↦ by ext; simp; ring⟩, fun _ _ ↦ by ext; simp; ring⟩
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, B θ.1 θ.1
        ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))) =
      (unitSphereVolume 2 / 2) * 7 := by
  intro B
  have h := integral_toSphere_bilin_diag (V := EuclideanSpace ℝ (Fin 2))
    (by simp) (EuclideanSpace.basisFun (Fin 2) ℝ) B
  rw [finrank_euclideanSpace_fin, Fin.sum_univ_two] at h
  simpa [B] using h.trans (by norm_num [B])

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact in
example (w : UnitTangentBundle (𝓡 2)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    shiftedRicci (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 0 w = 1 ∧
      (let _ : MeasurableSpace (TangentSpace (𝓡 2) w.1.proj) := borel _
       have _ : BorelSpace (TangentSpace (𝓡 2) w.1.proj) := ⟨rfl⟩
       ∫ θ : Metric.sphere (0 : TangentSpace (𝓡 2) w.1.proj) 1,
         (leviCivitaConnection (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).ricciTensor
           w.1.proj θ.1 θ.1
         ∂Measure.toSphere (volume : Measure (TangentSpace (𝓡 2) w.1.proj))) =
        unitSphereVolume 2 := by
  constructor
  · rw [shiftedRicci_def, TauCeti.ricciTensor_sphere, real_inner_self_eq_norm_sq,
      (mem_unitTangentSet_iff (𝓡 2) _).mp w.2]; norm_num
  · let _ : MeasurableSpace (TangentSpace (𝓡 2) w.1.proj) := borel _
    have _ : BorelSpace (TangentSpace (𝓡 2) w.1.proj) := ⟨rfl⟩
    rw [integral_toSphere_ricciTensor (I := 𝓡 2) (by simp) w.1.proj,
      finrank_euclideanSpace_fin, TauCeti.scalarCurvature_sphere]; norm_num

example (r : ℝ) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 2)
      (n := (∞ : ℕ∞ω)) (F := EuclideanSpace ℝ (Fin 2))
      (V := fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace (𝓡 2) x)
    geodesicSphereArea (𝓡 2) (EuclideanSpace ℝ (Fin 2)) 0 r = r * unitSphereVolume 2 ∧
      TauCeti.riemannianVolume (𝓡 2) (EuclideanSpace ℝ (Fin 2)) (Metric.closedBall 0 r) =
      TauCeti.riemannianVolume (𝓡 2) (EuclideanSpace ℝ (Fin 2)) (Metric.ball 0 r) := by
  let _ := toContRiem (𝓡 2) (EuclideanSpace ℝ (Fin 2)); dsimp only; constructor
  · rw [geodesicSphereArea_def]
    let _ : MeasurableSpace (TangentSpace (𝓡 2) (0 : EuclideanSpace ℝ (Fin 2))) := borel _
    have _ : BorelSpace (TangentSpace (𝓡 2) (0 : EuclideanSpace ℝ (Fin 2))) := ⟨rfl⟩
    have hrad (θ : Metric.sphere (0 : TangentSpace (𝓡 2) (0 : EuclideanSpace ℝ (Fin 2))) 1) :
        radialAreaDensity (𝓡 2) (EuclideanSpace ℝ (Fin 2)) 0 θ.1 r = r := by
      rw [radialAreaDensity_def, finrank_euclideanSpace_fin]; simp only [Nat.reduceSub, pow_one]
      let iso : TangentSpace 𝓘(ℝ, TangentSpace (𝓡 2) (0 : EuclideanSpace ℝ (Fin 2))) (r • θ.1)
          →ₗᵢ[ℝ] TangentSpace (𝓡 2) (riemannianExp (𝓡 2) (EuclideanSpace ℝ (Fin 2)) 0 (r • θ.1)) :=
        { toLinearMap := (mfderiv 𝓘(ℝ, TangentSpace (𝓡 2) (0 : EuclideanSpace ℝ (Fin 2))) (𝓡 2)
            (riemannianExp (𝓡 2) (EuclideanSpace ℝ (Fin 2)) 0) (r • θ.1)).toLinearMap
          norm_map' := fun v ↦ by
            let v' : TangentSpace (𝓡 2) (0 : EuclideanSpace ℝ (Fin 2)) := v
            have h := inner_mfderiv_riemannianExp_model_space
              (F := EuclideanSpace ℝ (Fin 2)) 0 (r • θ.1) v' v'
            rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
            exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h }
      change r * LinearMap.normDet iso.toLinearMap = r; rw [iso.normDet_eq_one, mul_one]
    dsimp only; simp_rw [hrad]
    rw [integral_const, smul_eq_mul, toSphere_volume_real_univ,
      TauCeti.finrank_tangentSpace (I := 𝓡 2) (0 : EuclideanSpace ℝ (Fin 2)),
      finrank_euclideanSpace_fin, mul_comm]
  · exact riemannianVolume_closedBall_eq_riemannianVolume_ball
      (I := 𝓡 2) (M := EuclideanSpace ℝ (Fin 2)) (by simp) 0 r

end Examples
end PaperLib.Geometry.Riemannian
