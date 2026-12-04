/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.GeodesicFlow.TangentLiouville

import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Unit-Tangent Liouville Measure and Geodesic Flow Invariance

The canonical Liouville (kinematic) measure on the unit tangent bundle `SM` of a smooth
finite-dimensional Riemannian manifold `(M, g)`, its fibered Tonelli and Fubini–Bochner
disintegration formulas, null-set characterization, total volume on compact manifolds, local
finiteness and strict open-set positivity in positive dimension, and Liouville's theorem for the
unit-speed geodesic flow `unitGeodesicFlow`, formalized under standard Lean axioms.

## Main definitions

* `PaperLib.Geometry.Riemannian.unitTangentLiouvilleMeasure`: canonical Liouville (kinematic)
  measure on `UnitTangentBundle I M`.

## Main results

* `PaperLib.Geometry.Riemannian.unitTangentLiouvilleMeasure_def`,
  `PaperLib.Geometry.Riemannian.unitTangentLiouvilleMeasure_apply_eq_zero_iff`,
  `PaperLib.Geometry.Riemannian.unitTangentLiouvilleMeasure_apply_eq_zero`,
  `PaperLib.Geometry.Riemannian.lintegral_unitTangentLiouvilleMeasure`,
  `PaperLib.Geometry.Riemannian.integral_unitTangentLiouvilleMeasure`: null-set characterization
  and fibered Tonelli and Fubini–Bochner disintegration formulas.
* `PaperLib.Geometry.Riemannian.unitTangentLiouvilleMeasure_univ`,
  `PaperLib.Geometry.Riemannian.unitTangentLiouvilleMeasure_real_univ`,
  `PaperLib.Geometry.Riemannian.isFiniteMeasure_unitTangentLiouvilleMeasure`,
  `PaperLib.Geometry.Riemannian.isLocallyFiniteMeasure_unitTangentLiouvilleMeasure`,
  `PaperLib.Geometry.Riemannian.isOpenPosMeasure_unitTangentLiouvilleMeasure`: total mass,
  finiteness, local finiteness, and open-set positivity of `unitTangentLiouvilleMeasure`.
* `PaperLib.Geometry.Riemannian.measurePreserving_unitGeodesicFlow`,
  `PaperLib.Geometry.Riemannian.unitTangentLiouvilleMeasure_map_unitGeodesicFlow`,
  `PaperLib.Geometry.Riemannian.unitTangentLiouvilleMeasure_preimage_unitGeodesicFlow`,
  `PaperLib.Geometry.Riemannian.lintegral_unitTangentLiouvilleMeasure_comp_unitGeodesicFlow`,
  `PaperLib.Geometry.Riemannian.integral_unitTangentLiouvilleMeasure_comp_unitGeodesicFlow`:
  Liouville's theorem for `unitGeodesicFlow` on geodesically complete boundaryless Hausdorff
  Riemannian manifolds and its pushforward, preimage, and integral invariance corollaries.

## References

* Gabriel P. Paternain (1999), *Geodesic Flows*, Birkhäuser, doi:10.1007/978-1-4612-1600-1.
* Isaac Chavel (2006), *Riemannian Geometry*, Cambridge University Press,
  doi:10.1017/cbo9780511616822.
* Anatole Katok and Boris Hasselblatt (1995), *Introduction to the Modern Theory of Dynamical
  Systems*, Cambridge University Press, doi:10.1017/cbo9780511809187.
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
open scoped CompactlySupported ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

namespace PaperLib.Geometry.Riemannian

section Helpers

private abbrev mkUnitTangent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (p : M) (θ : Metric.sphere (0 : TangentSpace I p) 1) : UnitTangentBundle I M :=
  ⟨⟨p, θ.1⟩, (mem_unitTangentSet_iff I M).mpr (mem_sphere_zero_iff_norm.mp θ.2)⟩

private abbrev unitNormalize
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {z : TangentBundle I M} (hz : 0 < ‖z.2‖) : UnitTangentBundle I M :=
  ⟨TotalSpace.mk' E z.proj (‖z.2‖⁻¹ • z.2), by
    rw [mem_unitTangentSet_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hz,
      inv_mul_cancel₀ hz.ne']⟩

private abbrev toContRiem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
    (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)

private abbrev mkOrthonormalUnitTangent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (α : M) (y : (trivializationAt E (TangentSpace I) α).baseSet)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1) :
    UnitTangentBundle I M :=
  mkUnitTangent I M y.1
    ⟨((trivializationAt E (TangentSpace I) α).orthonormalFrame (Module.finBasis ℝ E)
        (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ) y) u.1, by simp⟩

@[irreducible]
private def sphereFiberLIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (F : UnitTangentBundle I M → ℝ≥0∞) (p : M) : ℝ≥0∞ :=
  let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
  have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
  ∫⁻ θ : Metric.sphere (0 : TangentSpace I p) 1,
    F (mkUnitTangent I M p θ) ∂Measure.toSphere (volume : Measure (TangentSpace I p))

private theorem sphereFiberLIntegral_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (F : UnitTangentBundle I M → ℝ≥0∞) (p : M) :
    sphereFiberLIntegral I M F p =
      (let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
       have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
       ∫⁻ θ : Metric.sphere (0 : TangentSpace I p) 1,
         F (mkUnitTangent I M p θ) ∂Measure.toSphere (volume : Measure (TangentSpace I p))) := by
  rw [sphereFiberLIntegral]

private theorem measurable_mk_unitTangent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (p : M) :
    let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
    have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
    Measurable fun θ : Metric.sphere (0 : TangentSpace I p) 1 ↦ mkUnitTangent I M p θ := by
  let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
  have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
  have _ : BorelSpace (UnitTangentBundle I M) :=
    Subtype.borelSpace (fun z : TangentBundle I M ↦ z ∈ unitTangentSet I M)
  exact (Continuous.subtype_mk
    ((FiberBundle.continuous_totalSpaceMk E (TangentSpace I) p).comp continuous_subtype_val)
    _).measurable

private theorem lintegral_toSphere_linearIsometryEquiv
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    (Φ : V ≃ₗᵢ[ℝ] W) (h : Metric.sphere (0 : W) 1 → ℝ≥0∞) :
    ∫⁻ u : Metric.sphere (0 : V) 1,
        h ⟨Φ u.1, by simp⟩ ∂Measure.toSphere (volume : Measure V) =
      ∫⁻ θ : Metric.sphere (0 : W) 1, h θ ∂Measure.toSphere (volume : Measure W) := by
  have hmap := LinearIsometryEquiv.map_toSphere Φ (volume : Measure V)
  rw [Φ.measurePreserving.map_eq] at hmap
  let g_sph : Metric.sphere (0 : V) 1 → Metric.sphere (0 : W) 1 :=
    Subtype.map Φ fun _ hu ↦ mem_sphere_zero_iff_norm.mpr
      (by rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.mp hu)
  have hg_emb : MeasurableEmbedding g_sph := Homeomorph.measurableEmbedding
    { toFun := g_sph
      invFun := Subtype.map Φ.symm fun _ hu ↦ mem_sphere_zero_iff_norm.mpr
        (by rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.mp hu)
      left_inv := fun u ↦ Subtype.ext (Φ.symm_apply_apply u)
      right_inv := fun u ↦ Subtype.ext (Φ.apply_symm_apply u)
      continuous_toFun := Φ.continuous.subtype_map _
      continuous_invFun := Φ.symm.continuous.subtype_map _ }
  rw [← hmap, hg_emb.lintegral_map]
  rfl

private theorem continuous_mk_unitOrthonormalFrame
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (α : M) :
    let _ := toContRiem I M
    Continuous fun p : (trivializationAt E (TangentSpace I) α).baseSet ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1 ↦
      mkOrthonormalUnitTangent I M α p.1 p.2 := by
  let _ := toContRiem I M
  exact Continuous.subtype_mk
    ((continuous_mk_orthonormalFrame (I := I) (M := M) α).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _

private theorem measurable_sphereFiberLIntegral_prod
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (G : UnitTangentBundle I M × ℝ → ℝ≥0∞) (hG : Measurable G) :
    Measurable fun q : M × ℝ ↦ sphereFiberLIntegral I M (fun w ↦ G (w, q.2)) q.1 := by
  let _ := toContRiem I M
  have _ : BorelSpace (UnitTangentBundle I M) :=
    Subtype.borelSpace (fun z : TangentBundle I M ↦ z ∈ unitTangentSet I M)
  set V := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  set SV := Metric.sphere (0 : V) 1
  obtain ⟨t_cov, ht_cnt, hcover⟩ := LindelofSpace.elim_nhds_subcover
    (fun α : M ↦ (trivializationAt E (TangentSpace I) α).baseSet)
    fun α ↦ (trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) α)
  have _ : Countable t_cov := ht_cnt.to_subtype
  let U_cov : t_cov → Set (M × ℝ) :=
    fun α ↦ (trivializationAt E (TangentSpace I) α.1).baseSet ×ˢ univ
  have hU_univ : ⋃ α : t_cov, U_cov α = univ := by
    ext ⟨p, r⟩
    simp only [mem_iUnion, U_cov, mem_prod, mem_univ, and_true, iff_true]
    obtain ⟨α, hα, hp⟩ := mem_iUnion₂.mp (hcover ▸ mem_univ p)
    exact ⟨⟨α, hα⟩, hp⟩
  let k_loc : ∀ α : t_cov, U_cov α → ℝ≥0∞ :=
    fun _ pr ↦ sphereFiberLIntegral I M (fun w ↦ G (w, pr.1.2)) pr.1.1
  have hk_loc_meas : ∀ α : t_cov, Measurable (k_loc α) := fun α ↦ by
    have hmap_cont : Continuous fun q : U_cov α × SV ↦
        (mkOrthonormalUnitTangent I M α.1 ⟨q.1.1.1, q.1.2.1⟩ q.2, q.1.1.2) :=
      ((continuous_mk_unitOrthonormalFrame I M α.1).comp
        ((Continuous.subtype_mk
          (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)) _).prodMk
          continuous_snd)).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
    have hm_int : Measurable fun pr : U_cov α ↦
        ∫⁻ x : SV, G (mkOrthonormalUnitTangent I M α.1 ⟨pr.1.1, pr.2.1⟩ x, pr.1.2)
          ∂Measure.toSphere (volume : Measure V) :=
      (hG.comp hmap_cont.measurable).lintegral_prod_right'
    have hfun : (fun pr : U_cov α ↦
        ∫⁻ x : SV, G (mkOrthonormalUnitTangent I M α.1 ⟨pr.1.1, pr.2.1⟩ x, pr.1.2)
          ∂Measure.toSphere (volume : Measure V)) = k_loc α := by
      funext pr
      change ∫⁻ x : SV, G (mkOrthonormalUnitTangent I M α.1 ⟨pr.1.1, pr.2.1⟩ x, pr.1.2)
          ∂Measure.toSphere (volume : Measure V) =
        sphereFiberLIntegral I M (fun w ↦ G (w, pr.1.2)) pr.1.1
      rw [sphereFiberLIntegral_def]
      let _ : MeasurableSpace (TangentSpace I pr.1.1) := borel (TangentSpace I pr.1.1)
      have _ : BorelSpace (TangentSpace I pr.1.1) := ⟨rfl⟩
      exact lintegral_toSphere_linearIsometryEquiv
        ((trivializationAt E (TangentSpace I) α.1).orthonormalFrame (Module.finBasis ℝ E)
          (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ) ⟨pr.1.1, pr.2.1⟩)
        (fun θ ↦ G (mkUnitTangent I M pr.1.1 θ, pr.1.2))
    rwa [← hfun]
  have hcov_eq : Set.liftCover U_cov k_loc (fun _ _ _ _ _ ↦ rfl) hU_univ =
      fun q : M × ℝ ↦ sphereFiberLIntegral I M (fun w ↦ G (w, q.2)) q.1 :=
    funext fun pr ↦ Set.liftCover_of_mem
      (mem_univ pr |> hU_univ.symm.subset |> mem_iUnion.mp |>.choose_spec)
  exact hcov_eq ▸ measurable_liftCover U_cov
    (fun α ↦ ((trivializationAt E (TangentSpace I) α.1).open_baseSet.measurableSet).prod
      MeasurableSet.univ)
    k_loc hk_loc_meas (fun _ _ _ _ _ ↦ rfl) hU_univ

private theorem completeGeodesicFlow_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [I.Boundaryless] [T2Space M]
    (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) (r t : ℝ) (z : TangentBundle I M) :
    completeGeodesicFlow I M t (TotalSpace.mk' E z.proj (r • z.2)) =
      TotalSpace.mk' E (completeGeodesicFlow I M (r * t) z).proj
        (r • (completeGeodesicFlow I M (r * t) z).2) := by
  have hdom : ∀ (p : M) (w : TangentSpace I p), geodesicInterval I M p w = univ := fun p w ↦ by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_iff.2 (hcomp p), preimage_univ]
  have ht1 : t ∈ geodesicInterval I M z.proj (r • z.2) := hdom _ _ ▸ mem_univ t
  have ht2 : r * t ∈ geodesicInterval I M z.proj z.2 := hdom _ _ ▸ mem_univ (r * t)
  have hgeo : maximalGeodesic I M z.proj (r • z.2) =
      maximalGeodesic I M z.proj z.2 ∘ fun s : ℝ ↦ r * s :=
    funext fun s ↦ maximalGeodesic_smul (hdom _ _ ▸ mem_univ s)
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I (maximalGeodesic I M z.proj z.2) (r * t) :=
    ((isGeodesicCurveOnFrom_maximalGeodesic z.proj z.2).isGeodesicCurveOn.contMDiffOn.contMDiffAt
      (isOpen_geodesicInterval.mem_nhds ht2)).mdifferentiableAt two_ne_zero
  rw [completeGeodesicFlow_eq_mk_curveVelocity ht1, completeGeodesicFlow_eq_mk_curveVelocity ht2,
    hgeo, Function.comp_apply, curveVelocity_comp (hasDerivAt_const_mul r (x := t)) hmd]

private def radShellIntegrand
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (ε : ℝ) (g : C_c(UnitTangentBundle I M, ℝ)) (z : TangentBundle I M) : ℝ≥0∞ :=
  if hz : ‖z.2‖ ∈ Ioo 1 (1 + ε) then
    ENNReal.ofReal (g (unitNormalize I M (zero_lt_one.trans hz.1)))
  else 0

private theorem measurable_radShellIntegrand
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (ε : ℝ) (g : C_c(UnitTangentBundle I M, ℝ)) :
    let _ := toContRiem I M
    Measurable (radShellIntegrand I M ε g) := by
  let _ := toContRiem I M
  dsimp only
  let U : Set (TangentBundle I M) := {z | ‖z.2‖ ∈ Ioo 1 (1 + ε)}
  have hU_open : IsOpen U :=
    isOpen_Ioo.preimage (TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x))
  have hrad_cont : Continuous fun z : U ↦ unitNormalize I M (zero_lt_one.trans z.2.1) := by
    refine Continuous.subtype_mk ?_ _
    have hn_cont : Continuous (fun z : U ↦ ‖z.1.2‖⁻¹) :=
      ((TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)).comp
        continuous_subtype_val).inv₀ fun z ↦ (zero_lt_one.trans z.2.1).ne'
    rw [continuous_iff_continuousAt]
    intro z₀
    set e := trivializationAt E (TangentSpace I) z₀.1.proj
    have hz₀_base := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) z₀.1.proj
    have hproj_cont : Continuous (fun z : U ↦ z.1.proj) :=
      (FiberBundle.continuous_proj E (TangentSpace I)).comp continuous_subtype_val
    have htriv_cont : ContinuousAt
        (fun z : U ↦ (⟨z.1.proj, e.symm z.1.proj (‖z.1.2‖⁻¹ • (e z.1).2)⟩ : TangentBundle I M))
        z₀ :=
      (e.continuousOn_symm.continuousAt
        ((e.open_baseSet.prod isOpen_univ).mem_nhds ⟨hz₀_base, mem_univ _⟩)).comp
        (hproj_cont.continuousAt.prodMk (hn_cont.continuousAt.smul (continuous_snd.continuousAt.comp
          ((e.continuousOn.continuousAt (e.open_source.mem_nhds
            (e.mem_source.mpr hz₀_base))).comp continuous_subtype_val.continuousAt))))
    refine htriv_cont.congr_of_eventuallyEq ?_
    filter_upwards [(e.open_baseSet.preimage hproj_cont).mem_nhds hz₀_base] with z hz
    have hlin : ‖z.1.2‖⁻¹ • (e z.1).2 = (e ⟨z.1.proj, ‖z.1.2‖⁻¹ • z.1.2⟩).2 := by
      rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hz,
        ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hz, map_smul]
    rw [hlin, e.symm_apply_apply_mk hz]
  have hcOn : ContinuousOn (radShellIntegrand I M ε g) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (ENNReal.continuous_ofReal.comp (g.continuous.comp hrad_cont)).congr fun z ↦ ?_
    dsimp only [Function.comp_apply, Set.domRestrict_apply, radShellIntegrand]
    split_ifs with hz
    · rfl
    · exact absurd z.2 hz
  have hpiece : U.piecewise (radShellIntegrand I M ε g) 0 = radShellIntegrand I M ε g :=
    funext fun z ↦ by
      by_cases hz : z ∈ U
      · exact Set.piecewise_eq_of_mem _ _ _ hz
      · rw [Set.piecewise_eq_of_notMem _ _ _ hz, Pi.zero_apply]
        dsimp only [radShellIntegrand]
        split_ifs with hz'
        · exact absurd hz' hz
        · rfl
  exact hpiece ▸ hcOn.measurable_piecewise continuousOn_const hU_open.measurableSet

private theorem measurableEmbedding_unitGeodesicFlow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [I.Boundaryless] [T2Space M]
    [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
    (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) (t : ℝ) :
    MeasurableEmbedding (unitGeodesicFlow I M t) := by
  have _ : BorelSpace (UnitTangentBundle I M) :=
    Subtype.borelSpace (fun z : TangentBundle I M ↦ z ∈ unitTangentSet I M)
  have hΦ : ⇑((unitTangentGeodesicFlow I M hcomp).toHomeomorph t) = unitGeodesicFlow I M t :=
    funext fun w ↦ unitTangentGeodesicFlow_apply hcomp t w
  exact hΦ ▸ ((unitTangentGeodesicFlow I M hcomp).toHomeomorph t).measurableEmbedding

private theorem ray_lintegral_completeGeodesicFlow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [I.Boundaryless] [T2Space M]
    (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) (ε : ℝ)
    (g : C_c(UnitTangentBundle I M, ℝ)) (s : ℝ) (p : M)
    (θ : Metric.sphere (0 : TangentSpace I p) 1) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
        radShellIntegrand I M ε g (completeGeodesicFlow I M s ⟨p, r • θ.1⟩)) =
      ∫⁻ r in Ioo 1 (1 + ε), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
        ENNReal.ofReal (g (unitGeodesicFlow I M (r * s) (mkUnitTangent I M p θ))) := by
  set n := Module.finrank ℝ E
  have hθ_norm : ‖(θ : TangentSpace I p)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hcongr : ∀ r ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (n - 1)) *
          radShellIntegrand I M ε g (completeGeodesicFlow I M s ⟨p, r • θ.1⟩) =
        (Ioo 1 (1 + ε)).indicator (fun u ↦ ENNReal.ofReal (u ^ (n - 1)) *
          ENNReal.ofReal (g (unitGeodesicFlow I M (u * s) (mkUnitTangent I M p θ)))) r := by
    intro r hr_pos
    have hnorm_flow : ‖(completeGeodesicFlow I M s ⟨p, r • θ.1⟩).2‖ = r := by
      rw [completeGeodesicFlow_norm_snd, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr_pos, hθ_norm, mul_one]
    dsimp only [radShellIntegrand]
    by_cases hr_mem : r ∈ Ioo 1 (1 + ε)
    · have hz_mem : ‖(completeGeodesicFlow I M s ⟨p, r • θ.1⟩).2‖ ∈ Ioo 1 (1 + ε) := by
        rw [hnorm_flow]; exact hr_mem
      split_ifs with h_if
      · rw [indicator_of_mem hr_mem]
        congr 3
        apply Subtype.ext
        rw [unitGeodesicFlow_val]
        change TotalSpace.mk' E (completeGeodesicFlow I M s ⟨p, r • θ.1⟩).proj
            (‖(completeGeodesicFlow I M s ⟨p, r • θ.1⟩).2‖⁻¹ •
              (completeGeodesicFlow I M s ⟨p, r • θ.1⟩).2) =
          completeGeodesicFlow I M (r * s) ⟨p, θ.1⟩
        rw [hnorm_flow]
        change TotalSpace.mk' E
            (completeGeodesicFlow I M s (TotalSpace.mk' E p (r • θ.1))).proj
            (r⁻¹ • (completeGeodesicFlow I M s (TotalSpace.mk' E p (r • θ.1))).2) =
          completeGeodesicFlow I M (r * s) ⟨p, θ.1⟩
        rw [completeGeodesicFlow_smul hcomp r s ⟨p, θ.1⟩, inv_smul_smul₀ hr_pos.ne']
      · exact absurd hz_mem h_if
    · have hz_not : ‖(completeGeodesicFlow I M s ⟨p, r • θ.1⟩).2‖ ∉ Ioo 1 (1 + ε) := by
        rw [hnorm_flow]; exact hr_mem
      split_ifs with h_if
      · exact absurd h_if hz_not
      · rw [indicator_of_notMem hr_mem, mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
    setLIntegral_indicator measurableSet_Ioo,
    inter_eq_left.mpr fun (r : ℝ) (hr : r ∈ Ioo 1 (1 + ε)) ↦ zero_lt_one.trans hr.1]

end Helpers

/-! ### Section 3: Canonical Liouville measure on `SM` and Liouville's theorem -/

section UnitTangentLiouville

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

attribute [local instance] secondCountableTopology_tangentBundle

private theorem measurable_sphereFiberLIntegral
    {F : UnitTangentBundle I M → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun p : M ↦ sphereFiberLIntegral I M F p :=
  (measurable_sphereFiberLIntegral_prod I M
    (fun q : UnitTangentBundle I M × ℝ ↦ F q.1) (hF.comp measurable_fst)).comp
    (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))

/-- The canonical **Liouville (kinematic) measure** on the unit tangent bundle
`UnitTangentBundle I M`, constructed via disintegration over `TauCeti.riemannianVolume I M` and the
Riemannian unit-sphere surface measures `Measure.toSphere volume` in each tangent fiber. -/
def unitTangentLiouvilleMeasure : Measure (UnitTangentBundle I M) :=
  let _ := toContRiem I M
  Measure.ofMeasurable
    (fun s _ ↦ ∫⁻ p : M, sphereFiberLIntegral I M (s.indicator 1) p ∂TauCeti.riemannianVolume I M)
    (by simp [sphereFiberLIntegral_def])
    (by
      intro f hf hdisj
      have hfib : ∀ p : M,
          sphereFiberLIntegral I M ((⋃ i, f i).indicator 1) p =
            ∑' i, sphereFiberLIntegral I M ((f i).indicator 1) p := fun p ↦ by
        simp only [sphereFiberLIntegral_def]
        let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
        have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
        have hind : (fun θ : Metric.sphere (0 : TangentSpace I p) 1 ↦
            (⋃ i, f i).indicator (1 : UnitTangentBundle I M → ℝ≥0∞) (mkUnitTangent I M p θ)) =
            fun θ ↦ ∑' i,
              (f i).indicator (1 : UnitTangentBundle I M → ℝ≥0∞) (mkUnitTangent I M p θ) := by
          funext θ
          by_cases h : ∃ i, mkUnitTangent I M p θ ∈ f i
          · rcases h with ⟨i, hi⟩
            rw [indicator_of_mem (mem_iUnion.mpr ⟨i, hi⟩), Pi.one_apply,
              tsum_eq_single i fun j hji ↦
                indicator_of_notMem (Set.disjoint_left.mp (hdisj hji.symm) hi) _,
              indicator_of_mem hi, Pi.one_apply]
          · rw [indicator_of_notMem (by simpa [mem_iUnion] using h)]
            simp [indicator_of_notMem (fun hi ↦ h ⟨_, hi⟩)]
        rw [hind]
        exact lintegral_tsum fun i ↦
          ((measurable_const.indicator (hf i)).comp (measurable_mk_unitTangent I M p)).aemeasurable
      simp_rw [hfib]
      exact lintegral_tsum fun i ↦
        (measurable_sphereFiberLIntegral I M (measurable_const.indicator (hf i))).aemeasurable)

/-- Definitional formula for `unitTangentLiouvilleMeasure` on measurable sets. -/
theorem unitTangentLiouvilleMeasure_def {s : Set (UnitTangentBundle I M)} (hs : MeasurableSet s) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
      (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
    unitTangentLiouvilleMeasure I M s =
      ∫⁻ p : M,
        (let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
         have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
         ∫⁻ θ : Metric.sphere (0 : TangentSpace I p) 1,
           s.indicator 1 ⟨⟨p, θ.1⟩,
             (mem_unitTangentSet_iff I M).mpr (mem_sphere_zero_iff_norm.mp θ.2)⟩
           ∂Measure.toSphere (volume : Measure (TangentSpace I p)))
        ∂TauCeti.riemannianVolume I M := by
  let _ := toContRiem I M
  rw [unitTangentLiouvilleMeasure, Measure.ofMeasurable_apply s hs]
  simp_rw [sphereFiberLIntegral_def]

variable {I M}

/-- Characterization of measurable null sets for `unitTangentLiouvilleMeasure`: `s` has measure
zero if and only if for `riemannianVolume`-almost every `p : M`, `Measure.toSphere volume`-almost
every unit tangent vector at `p` lies outside `s`. -/
theorem unitTangentLiouvilleMeasure_apply_eq_zero_iff
    {s : Set (UnitTangentBundle I M)} (hs : MeasurableSet s) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
      (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
    unitTangentLiouvilleMeasure I M s = 0 ↔
      ∀ᵐ p : M ∂TauCeti.riemannianVolume I M,
        (let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
         have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
         ∀ᵐ θ : Metric.sphere (0 : TangentSpace I p) 1
           ∂Measure.toSphere (volume : Measure (TangentSpace I p)),
           (⟨⟨p, θ.1⟩, (mem_unitTangentSet_iff I M).mpr (mem_sphere_zero_iff_norm.mp θ.2)⟩ :
             UnitTangentBundle I M) ∉ s) := by
  let _ := toContRiem I M
  have h1_meas : Measurable (s.indicator (1 : UnitTangentBundle I M → ℝ≥0∞)) :=
    measurable_const.indicator hs
  rw [unitTangentLiouvilleMeasure, Measure.ofMeasurable_apply s hs,
    lintegral_eq_zero_iff (measurable_sphereFiberLIntegral I M h1_meas)]
  refine eventually_congr (ae_of_all _ fun p ↦ ?_)
  simp only [sphereFiberLIntegral_def, Pi.zero_apply]
  let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
  have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
  have hm_p : Measurable fun θ : Metric.sphere (0 : TangentSpace I p) 1 ↦
      s.indicator (1 : UnitTangentBundle I M → ℝ≥0∞) (mkUnitTangent I M p θ) :=
    h1_meas.comp (measurable_mk_unitTangent I M p)
  rw [lintegral_eq_zero_iff hm_p]
  exact eventually_congr (ae_of_all _ fun θ ↦
    by by_cases hθ : mkUnitTangent I M p θ ∈ s <;> simp [hθ])

/-- A measurable subset of `UnitTangentBundle I M` whose intersection with `riemannianVolume`-almost
every tangent sphere has `Measure.toSphere volume`-measure zero has `unitTangentLiouvilleMeasure`
zero. -/
theorem unitTangentLiouvilleMeasure_apply_eq_zero
    {s : Set (UnitTangentBundle I M)} (hs : MeasurableSet s)
    (hzero :
      let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
        (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
      ∀ᵐ p : M ∂TauCeti.riemannianVolume I M,
        (let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
         have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
         ∀ᵐ θ : Metric.sphere (0 : TangentSpace I p) 1
           ∂Measure.toSphere (volume : Measure (TangentSpace I p)),
           (⟨⟨p, θ.1⟩, (mem_unitTangentSet_iff I M).mpr (mem_sphere_zero_iff_norm.mp θ.2)⟩ :
             UnitTangentBundle I M) ∉ s)) :
    unitTangentLiouvilleMeasure I M s = 0 :=
  (unitTangentLiouvilleMeasure_apply_eq_zero_iff hs).mpr hzero

/-- **Tonelli disintegration of `unitTangentLiouvilleMeasure` (`lintegral` form).** -/
theorem lintegral_unitTangentLiouvilleMeasure
    {F : UnitTangentBundle I M → ℝ≥0∞} (hF : Measurable F) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
      (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
    ∫⁻ w, F w ∂unitTangentLiouvilleMeasure I M =
      ∫⁻ p : M,
        (let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
         have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
         ∫⁻ θ : Metric.sphere (0 : TangentSpace I p) 1,
           F ⟨⟨p, θ.1⟩, (mem_unitTangentSet_iff I M).mpr (mem_sphere_zero_iff_norm.mp θ.2)⟩
           ∂Measure.toSphere (volume : Measure (TangentSpace I p)))
        ∂TauCeti.riemannianVolume I M := by
  let _ := toContRiem I M
  simp_rw [← sphereFiberLIntegral_def]
  refine Measurable.ennreal_induction
    (motive := fun G ↦ ∫⁻ w, G w ∂unitTangentLiouvilleMeasure I M =
      ∫⁻ p : M, sphereFiberLIntegral I M G p ∂TauCeti.riemannianVolume I M) ?_ ?_ ?_ hF
  · intro c s hs
    have h1 : Measurable (s.indicator (1 : UnitTangentBundle I M → ℝ≥0∞)) :=
      measurable_const.indicator hs
    rw [lintegral_indicator hs, setLIntegral_const, unitTangentLiouvilleMeasure,
      Measure.ofMeasurable_apply s hs,
      ← lintegral_const_mul c (measurable_sphereFiberLIntegral I M h1)]
    refine lintegral_congr fun p ↦ ?_
    simp only [sphereFiberLIntegral_def]
    let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
    have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
    have hm_p : Measurable fun θ : Metric.sphere (0 : TangentSpace I p) 1 ↦
        s.indicator (1 : UnitTangentBundle I M → ℝ≥0∞) (mkUnitTangent I M p θ) :=
      h1.comp (measurable_mk_unitTangent I M p)
    rw [← lintegral_const_mul c hm_p]
    exact lintegral_congr fun θ ↦ by by_cases hθ : mkUnitTangent I M p θ ∈ s <;> simp [hθ]
  · intro f g _ hf _ hf_eq hg_eq
    simp only [Pi.add_apply]
    rw [lintegral_add_left hf, hf_eq, hg_eq,
      ← lintegral_add_left (measurable_sphereFiberLIntegral I M hf)]
    refine lintegral_congr fun p ↦ ?_
    simp only [sphereFiberLIntegral_def]
    let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
    have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
    exact (lintegral_add_left (hf.comp (measurable_mk_unitTangent I M p)) _).symm
  · intro f hf hmono hf_eq
    rw [lintegral_iSup hf hmono]
    simp_rw [hf_eq]
    have hsfib_mono : Monotone fun i p ↦ sphereFiberLIntegral I M (f i) p := fun i j hij p ↦ by
      simp only [sphereFiberLIntegral_def]
      exact lintegral_mono fun θ ↦ hmono hij _
    rw [← lintegral_iSup (fun i ↦ measurable_sphereFiberLIntegral I M (hf i)) hsfib_mono]
    refine lintegral_congr fun p ↦ ?_
    simp only [sphereFiberLIntegral_def]
    let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
    have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
    exact (lintegral_iSup (fun i ↦ (hf i).comp (measurable_mk_unitTangent I M p))
      (fun i j hij θ ↦ hmono hij _)).symm

/-- **Fubini–Bochner disintegration of `unitTangentLiouvilleMeasure`.** -/
theorem integral_unitTangentLiouvilleMeasure
    {f : UnitTangentBundle I M → ℝ} (hf : Integrable f (unitTangentLiouvilleMeasure I M)) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
      (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
    ∫ w, f w ∂unitTangentLiouvilleMeasure I M =
      ∫ p : M,
        (let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
         have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
         ∫ θ : Metric.sphere (0 : TangentSpace I p) 1,
           f ⟨⟨p, θ.1⟩, (mem_unitTangentSet_iff I M).mpr (mem_sphere_zero_iff_norm.mp θ.2)⟩
           ∂Measure.toSphere (volume : Measure (TangentSpace I p)))
        ∂TauCeti.riemannianVolume I M := by
  let _ := toContRiem I M
  set g := hf.aestronglyMeasurable.mk f
  have hfg := hf.aestronglyMeasurable.ae_eq_mk
  have hg_meas := hf.aestronglyMeasurable.measurable_mk
  have hg_int := hf.congr hfg
  have hae_fib : ∀ᵐ p : M ∂TauCeti.riemannianVolume I M,
      (let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
       have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
       ∀ᵐ θ : Metric.sphere (0 : TangentSpace I p) 1
         ∂Measure.toSphere (volume : Measure (TangentSpace I p)),
         f (mkUnitTangent I M p θ) = g (mkUnitTangent I M p θ)) := by
    obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hfg
    filter_upwards [(unitTangentLiouvilleMeasure_apply_eq_zero_iff hN_meas).mp hN_zero] with p hp
    let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
    have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
    exact hp.mono fun θ hθ ↦ not_not.mp fun hne ↦ hθ (hN_sub hne)
  have hm_pos : Measurable fun w ↦ ENNReal.ofReal (g w) := ENNReal.measurable_ofReal.comp hg_meas
  have hm_neg : Measurable fun w ↦ ENNReal.ofReal (-g w) :=
    ENNReal.measurable_ofReal.comp hg_meas.neg
  set P : M → ℝ≥0∞ := sphereFiberLIntegral I M fun w ↦ ENNReal.ofReal (g w)
  set Q : M → ℝ≥0∞ := sphereFiberLIntegral I M fun w ↦ ENNReal.ofReal (-g w)
  have hg_pos_lin : ∫⁻ w, ENNReal.ofReal (g w) ∂unitTangentLiouvilleMeasure I M =
      ∫⁻ p, P p ∂TauCeti.riemannianVolume I M := by
    simpa only [P, sphereFiberLIntegral_def] using lintegral_unitTangentLiouvilleMeasure hm_pos
  have hg_neg_lin : ∫⁻ w, ENNReal.ofReal (-g w) ∂unitTangentLiouvilleMeasure I M =
      ∫⁻ p, Q p ∂TauCeti.riemannianVolume I M := by
    simpa only [Q, sphereFiberLIntegral_def] using lintegral_unitTangentLiouvilleMeasure hm_neg
  have hP_meas := measurable_sphereFiberLIntegral I M hm_pos
  have hQ_meas := measurable_sphereFiberLIntegral I M hm_neg
  have hP_lt : ∫⁻ p, P p ∂TauCeti.riemannianVolume I M < ⊤ :=
    hg_pos_lin ▸ (lintegral_ofReal_le_lintegral_eNorm g).trans_lt hg_int.2
  have hQ_lt : ∫⁻ p, Q p ∂TauCeti.riemannianVolume I M < ⊤ :=
    hg_neg_lin ▸ (lintegral_ofReal_le_lintegral_eNorm (-g)).trans_lt hg_int.neg.2
  have hP_ae := ae_lt_top hP_meas hP_lt.ne
  have hQ_ae := ae_lt_top hQ_meas hQ_lt.ne
  rw [integral_congr_ae hfg, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg_int,
    hg_pos_lin, hg_neg_lin, ← integral_toReal hP_meas.aemeasurable hP_ae,
    ← integral_toReal hQ_meas.aemeasurable hQ_ae,
    ← integral_sub (integrable_toReal_of_lintegral_ne_top hP_meas.aemeasurable hP_lt.ne)
      (integrable_toReal_of_lintegral_ne_top hQ_meas.aemeasurable hQ_lt.ne)]
  refine integral_congr_ae ?_
  filter_upwards [hae_fib, hP_ae, hQ_ae] with p hp_eq hpP hpQ
  let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
  have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
  have hg_fib_meas : Measurable fun θ : Metric.sphere (0 : TangentSpace I p) 1 ↦
      g (mkUnitTangent I M p θ) := hg_meas.comp (measurable_mk_unitTangent I M p)
  have hm_p_pos : Measurable fun θ : Metric.sphere (0 : TangentSpace I p) 1 ↦
      ENNReal.ofReal (g (mkUnitTangent I M p θ)) := ENNReal.measurable_ofReal.comp hg_fib_meas
  have hg_fib_int : Integrable (fun θ : Metric.sphere (0 : TangentSpace I p) 1 ↦
      g (mkUnitTangent I M p θ))
      (Measure.toSphere (volume : Measure (TangentSpace I p))) := by
    have hle : ∀ θ : Metric.sphere (0 : TangentSpace I p) 1,
        ‖g (mkUnitTangent I M p θ)‖ₑ ≤
          ENNReal.ofReal (g (mkUnitTangent I M p θ)) +
            ENNReal.ofReal (-g (mkUnitTangent I M p θ)) := fun θ ↦ by
      rcases le_total 0 (g (mkUnitTangent I M p θ)) with hy | hy
      · rw [Real.eNorm_eq_ofReal hy]; exact le_self_add
      · rw [← eNorm_neg, Real.eNorm_eq_ofReal (neg_nonneg.mpr hy)]; exact le_add_self
    refine ⟨hg_fib_meas.aestronglyMeasurable, (lintegral_mono hle).trans_lt ?_⟩
    rw [lintegral_add_left hm_p_pos]
    simpa only [P, Q, sphereFiberLIntegral_def] using ENNReal.add_lt_top.mpr ⟨hpP, hpQ⟩
  change (P p).toReal - (Q p).toReal =
    ∫ θ : Metric.sphere (0 : TangentSpace I p) 1,
      f (mkUnitTangent I M p θ) ∂Measure.toSphere (volume : Measure (TangentSpace I p))
  rw [integral_congr_ae hp_eq, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg_fib_int]
  simp [P, Q, sphereFiberLIntegral_def]

variable (I M) in
/-- Total mass of `unitTangentLiouvilleMeasure` in `ℝ≥0∞`:
`unitTangentLiouvilleMeasure I M univ = unitSphereSurfaceMeasure n * riemannianVolume I M univ`. -/
theorem unitTangentLiouvilleMeasure_univ :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
      (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
    unitTangentLiouvilleMeasure I M univ =
      unitSphereSurfaceMeasure (Module.finrank ℝ E) * TauCeti.riemannianVolume I M univ := by
  let _ := toContRiem I M
  rw [unitTangentLiouvilleMeasure_def I M MeasurableSet.univ]
  have hconst : ∀ p : M,
      (let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
       have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
       ∫⁻ θ : Metric.sphere (0 : TangentSpace I p) 1,
         (univ : Set (UnitTangentBundle I M)).indicator
           (1 : UnitTangentBundle I M → ℝ≥0∞) (mkUnitTangent I M p θ)
         ∂Measure.toSphere (volume : Measure (TangentSpace I p))) =
      unitSphereSurfaceMeasure (Module.finrank ℝ E) := fun p ↦ by
    have h := riemannianSphereFiberLIntegral_comp_proj (I := I) (M := M) (fun _ ↦ 1) p
    rw [mul_one, riemannianSphereFiberLIntegral_def] at h
    simpa only [indicator_univ, Pi.one_apply] using h
  simp_rw [hconst, lintegral_const]

variable (I M) in
/-- Real-valued total volume of `UnitTangentBundle I M` over a compact Riemannian manifold:
`(unitTangentLiouvilleMeasure I M).real univ = unitSphereVolume n * riemannianTotalVolume I M`. -/
theorem unitTangentLiouvilleMeasure_real_univ [CompactSpace M] :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
      (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
    (unitTangentLiouvilleMeasure I M).real univ =
      unitSphereVolume (Module.finrank ℝ E) * TauCeti.riemannianTotalVolume I M := by
  let _ := toContRiem I M
  rw [measureReal_def, unitTangentLiouvilleMeasure_univ, ENNReal.toReal_mul,
    unitSphereSurfaceMeasure_toReal, ← measureReal_def, ← riemannianTotalVolume_def]

/-- When `riemannianVolume I M` is a finite measure, `unitTangentLiouvilleMeasure I M` is also a
finite measure. -/
instance isFiniteMeasure_unitTangentLiouvilleMeasure
    [hfin : IsFiniteMeasure
      (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := I) (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
       TauCeti.riemannianVolume I M)] :
    IsFiniteMeasure (unitTangentLiouvilleMeasure I M) := by
  let _ := toContRiem I M
  refine ⟨?_⟩
  rw [unitTangentLiouvilleMeasure_univ]
  exact ENNReal.mul_lt_top (unitSphereSurfaceMeasure_lt_top _) (measure_lt_top _ _)

/-- `unitTangentLiouvilleMeasure I M` is locally finite on `UnitTangentBundle I M`. -/
instance isLocallyFiniteMeasure_unitTangentLiouvilleMeasure :
    IsLocallyFiniteMeasure (unitTangentLiouvilleMeasure I M) := by
  let _ := toContRiem I M
  refine ⟨fun w ↦ ?_⟩
  obtain ⟨U, hU_nhds, hU_fin⟩ := (TauCeti.riemannianVolume I M).finiteAt_nhds w.1.proj
  obtain ⟨V, hV_sub, hV_open, hwV⟩ := mem_nhds_iff.mp hU_nhds
  let W : Set (UnitTangentBundle I M) := (fun u : UnitTangentBundle I M ↦ u.1.proj) ⁻¹' V
  have hW_open : IsOpen W :=
    hV_open.preimage ((FiberBundle.continuous_proj E (TangentSpace I)).comp continuous_subtype_val)
  refine ⟨W, hW_open.mem_nhds hwV, ?_⟩
  rw [unitTangentLiouvilleMeasure_def I M hW_open.measurableSet]
  have hle : ∀ p : M,
      (let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
       have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
       ∫⁻ θ : Metric.sphere (0 : TangentSpace I p) 1,
         W.indicator (1 : UnitTangentBundle I M → ℝ≥0∞) (mkUnitTangent I M p θ)
         ∂Measure.toSphere (volume : Measure (TangentSpace I p))) ≤
      V.indicator (fun _ ↦ unitSphereSurfaceMeasure (Module.finrank ℝ E)) p := fun p ↦ by
    by_cases hp : p ∈ V
    · have h := riemannianSphereFiberLIntegral_comp_proj (I := I) (M := M) (fun _ ↦ 1) p
      rw [mul_one, riemannianSphereFiberLIntegral_def] at h
      simpa [hp, W] using le_of_eq h
    · simp [hp, W]
  calc ∫⁻ p : M, _ ∂TauCeti.riemannianVolume I M
      ≤ ∫⁻ p : M, V.indicator (fun _ ↦ unitSphereSurfaceMeasure (Module.finrank ℝ E)) p
          ∂TauCeti.riemannianVolume I M := lintegral_mono hle
    _ = unitSphereSurfaceMeasure (Module.finrank ℝ E) * TauCeti.riemannianVolume I M V := by
        rw [lintegral_indicator hV_open.measurableSet, setLIntegral_const]
    _ ≤ unitSphereSurfaceMeasure (Module.finrank ℝ E) * TauCeti.riemannianVolume I M U :=
        mul_le_mul_of_nonneg_left (measure_mono hV_sub) bot_le
    _ < ⊤ := ENNReal.mul_lt_top (unitSphereSurfaceMeasure_lt_top _) hU_fin

/-- In positive dimension (`1 ≤ finrank ℝ E`), `unitTangentLiouvilleMeasure I M` is strictly
positive on every nonempty open subset of `UnitTangentBundle I M`. -/
theorem isOpenPosMeasure_unitTangentLiouvilleMeasure (hd : 1 ≤ Module.finrank ℝ E) :
    (unitTangentLiouvilleMeasure I M).IsOpenPosMeasure := by
  let _ := toContRiem I M
  refine ⟨fun W hW ⟨w₀, hw₀⟩ ↦ ?_⟩
  set α := w₀.1.proj
  set e := trivializationAt E (TangentSpace I) α
  set V := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  set SV := Metric.sphere (0 : V) 1
  have _ : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    change 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    rw [finrank_euclideanSpace_fin]; exact hd)
  set c := Module.finBasis ℝ E
  set bV := EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ
  let Ψ : e.baseSet × SV → UnitTangentBundle I M :=
    fun p ↦ mkOrthonormalUnitTangent I M α p.1 p.2
  let y₀ : e.baseSet := ⟨α, FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) α⟩
  let u₀ : SV := ⟨(e.orthonormalFrame c bV y₀).symm w₀.1.2, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact (mem_unitTangentSet_iff I M).mp w₀.2⟩
  have hΨ_pt : Ψ (y₀, u₀) = w₀ := by
    apply Subtype.ext
    change TotalSpace.mk' E α
      ((e.orthonormalFrame c bV y₀) ((e.orthonormalFrame c bV y₀).symm w₀.1.2)) = w₀.1
    rw [LinearIsometryEquiv.apply_symm_apply]
  obtain ⟨A, B, hA_open, hB_open, hyA, huB, hAB⟩ :=
    isOpen_prod_iff.mp (hW.preimage (continuous_mk_unitOrthonormalFrame I M α)) y₀ u₀
      (by change mkOrthonormalUnitTangent I M α y₀ u₀ ∈ W; dsimp only [Ψ] at hΨ_pt; rwa [hΨ_pt])
  have hA_open_M := e.open_baseSet.isOpenMap_subtype_val A hA_open
  have hvol_pos := hA_open_M.measure_pos (TauCeti.riemannianVolume I M) ⟨α, y₀, hyA, rfl⟩
  have hB_pos := hB_open.measure_pos (Measure.toSphere (volume : Measure V)) ⟨u₀, huB⟩
  refine ((ENNReal.mul_pos hB_pos.ne' hvol_pos.ne').trans_le ?_).ne'
  rw [unitTangentLiouvilleMeasure_def I M hW.measurableSet,
    ← setLIntegral_const ((Subtype.val : e.baseSet → M) '' A)
      (Measure.toSphere (volume : Measure V) B)]
  refine (setLIntegral_mono' hA_open_M.measurableSet ?_).trans (setLIntegral_le_lintegral _ _)
  rintro p ⟨y, hyA', rfl⟩
  let _ : MeasurableSpace (TangentSpace I y.1) := borel (TangentSpace I y.1)
  have _ : BorelSpace (TangentSpace I y.1) := ⟨rfl⟩
  have hB_eq : Measure.toSphere (volume : Measure V) B =
      ∫⁻ u : SV, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) u
        ∂Measure.toSphere (volume : Measure V) := by
    rw [lintegral_indicator hB_open.measurableSet, setLIntegral_const, one_mul]
  rw [← lintegral_toSphere_linearIsometryEquiv (e.orthonormalFrame c bV y), hB_eq]
  refine lintegral_mono fun u ↦ ?_
  by_cases hu : u ∈ B
  · rw [indicator_of_mem hu,
      indicator_of_mem (show Ψ (y, u) ∈ W from hAB (mk_mem_prod hyA' hu)), Pi.one_apply]
  · rw [indicator_of_notMem hu]; exact zero_le

private theorem integrable_comp_unitGeodesicFlow [I.Boundaryless] [T2Space M]
    (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p)
    (g : C_c(UnitTangentBundle I M, ℝ)) (s : ℝ) :
    Integrable (fun w ↦ g (unitGeodesicFlow I M s w)) (unitTangentLiouvilleMeasure I M) := by
  let φ := (unitTangentGeodesicFlow I M hcomp).toHomeomorph s
  exact ((g.continuous.comp φ.continuous).integrable_of_hasCompactSupport
    (g.hasCompactSupport.comp_homeomorph φ)).congr (ae_of_all _ fun w ↦ by simp [φ])

private theorem continuous_integral_unitGeodesicFlow [I.Boundaryless] [T2Space M]
    (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p)
    (g : C_c(UnitTangentBundle I M, ℝ)) (hg0 : ∀ w, 0 ≤ g w) :
    Continuous fun s : ℝ ↦
      ∫ w, g (unitGeodesicFlow I M s w) ∂unitTangentLiouvilleMeasure I M := by
  let μ := unitTangentLiouvilleMeasure I M
  rw [continuous_iff_continuousAt]
  intro t₀
  let K_sweep : Set (UnitTangentBundle I M) :=
    (fun p : ℝ × UnitTangentBundle I M ↦ unitGeodesicFlow I M (-p.1) p.2) ''
      (Icc (t₀ - 1) (t₀ + 1) ×ˢ tsupport g)
  have hK_sweep_compact : IsCompact K_sweep :=
    (isCompact_Icc.prod g.hasCompactSupport).image
      ((continuous_unitGeodesicFlow hcomp).comp
        ((continuous_neg.comp continuous_fst).prodMk continuous_snd))
  obtain ⟨M_bound, hM_bound⟩ := (g.hasCompactSupport.image g.continuous).bddAbove
  let bound : UnitTangentBundle I M → ℝ := K_sweep.indicator (fun _ ↦ max M_bound 0)
  have hbound_int : Integrable bound μ :=
    (integrableOn_const hK_sweep_compact.measure_lt_top.ne).integrable_indicator
      hK_sweep_compact.isClosed.measurableSet
  have hcontOn : ContinuousOn
      (fun s : ℝ ↦ ∫ w, g (unitGeodesicFlow I M s w) ∂μ) (Icc (t₀ - 1) (t₀ + 1)) := by
    refine MeasureTheory.continuousOn_of_dominated (bound := bound)
      (fun s _ ↦ (integrable_comp_unitGeodesicFlow hcomp g s).aestronglyMeasurable)
      (fun s hs ↦ ae_of_all μ fun w ↦ ?_) hbound_int (ae_of_all μ fun w ↦ ?_)
    · by_cases hw : unitGeodesicFlow I M s w ∈ tsupport g
      · have hw_sweep : w ∈ K_sweep := ⟨(s, unitGeodesicFlow I M s w), ⟨hs, hw⟩, by
          dsimp only
          rw [← unitGeodesicFlow_add hcomp, neg_add_cancel, unitGeodesicFlow_zero]⟩
        dsimp only [bound]
        rw [indicator_of_mem hw_sweep, Real.norm_of_nonneg (hg0 _)]
        exact (hM_bound ⟨_, hw, rfl⟩).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hw, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ le_max_right _ _) w
    · exact (g.continuous.comp ((continuous_unitGeodesicFlow hcomp).comp
        (continuous_id.prodMk continuous_const))).continuousOn
  exact hcontOn.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

private theorem shell_lintegral_completeGeodesicFlow_eq [I.Boundaryless] [T2Space M]
    (hd : 1 ≤ Module.finrank ℝ E)
    (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) (ε : ℝ)
    (g : C_c(UnitTangentBundle I M, ℝ)) (hg0 : ∀ w, 0 ≤ g w) (s : ℝ) :
    let _ := toContRiem I M
    ∫⁻ z, radShellIntegrand I M ε g (completeGeodesicFlow I M s z)
        ∂tangentLiouvilleMeasure I M =
      ∫⁻ r in Ioo 1 (1 + ε), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
        ENNReal.ofReal (∫ w, g (unitGeodesicFlow I M (r * s) w)
          ∂unitTangentLiouvilleMeasure I M) := by
  let _ := toContRiem I M
  dsimp only
  set μ := unitTangentLiouvilleMeasure I M
  set n := Module.finrank ℝ E
  have hcomp_meas : Measurable (fun z ↦ radShellIntegrand I M ε g (completeGeodesicFlow I M s z)) :=
    (measurable_radShellIntegrand I M ε g).comp ((continuous_completeGeodesicFlow hcomp).comp
      (continuous_const.prodMk continuous_id)).measurable
  rw [lintegral_tangentLiouvilleMeasure hcomp_meas]
  have hfib : ∀ p : M,
      (let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
       have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
       ∫⁻ v : TangentSpace I p, radShellIntegrand I M ε g (completeGeodesicFlow I M s ⟨p, v⟩)
         ∂(volume : Measure (TangentSpace I p))) =
      ∫⁻ r in Ioo 1 (1 + ε), ENNReal.ofReal (r ^ (n - 1)) *
        sphereFiberLIntegral I M
          (fun w ↦ ENNReal.ofReal (g (unitGeodesicFlow I M (r * s) w))) p := fun p ↦ by
    let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
    have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
    have _ : Nontrivial (TangentSpace I p) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (TauCeti.finrank_tangentSpace (I := I) p ▸ hd)
    have hm_p : Measurable (fun v : TangentSpace I p ↦
        radShellIntegrand I M ε g (completeGeodesicFlow I M s ⟨p, v⟩)) :=
      hcomp_meas.comp (FiberBundle.continuous_totalSpaceMk E (TangentSpace I) p).measurable
    have hjoint : Measurable (Function.uncurry fun (θ : Metric.sphere (0 : TangentSpace I p) 1)
        (r : ℝ) ↦ ENNReal.ofReal (r ^ (n - 1)) *
          ENNReal.ofReal (g (unitGeodesicFlow I M (r * s) (mkUnitTangent I M p θ)))) :=
      ((measurable_snd.pow_const _).ennreal_ofReal).mul
        (ENNReal.measurable_ofReal.comp <| g.continuous.measurable.comp <|
          (continuous_unitGeodesicFlow hcomp).measurable.comp <|
            (measurable_snd.mul measurable_const).prodMk
              ((measurable_mk_unitTangent I M p).comp measurable_fst))
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hm_p,
      TauCeti.finrank_tangentSpace (I := I) p]
    simp_rw [ray_lintegral_completeGeodesicFlow I M hcomp ε g s p]
    rw [lintegral_lintegral_swap hjoint.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
    have hm_r : Measurable fun θ : Metric.sphere (0 : TangentSpace I p) 1 ↦
        ENNReal.ofReal (g (unitGeodesicFlow I M (r * s) (mkUnitTangent I M p θ))) :=
      (ENNReal.measurable_ofReal.comp (g.continuous.comp ((continuous_unitGeodesicFlow hcomp).comp
        (continuous_const.prodMk continuous_id))).measurable).comp (measurable_mk_unitTangent I M p)
    rw [sphereFiberLIntegral_def, ← lintegral_const_mul _ hm_r]
  simp_rw [hfib]
  have hfib_meas : Measurable fun q : M × ℝ ↦
      sphereFiberLIntegral I M (fun w ↦ ENNReal.ofReal (g (unitGeodesicFlow I M (q.2 * s) w)))
        q.1 :=
    measurable_sphereFiberLIntegral_prod I M
      (fun q : UnitTangentBundle I M × ℝ ↦
        ENNReal.ofReal (g (unitGeodesicFlow I M (q.2 * s) q.1)))
      (ENNReal.measurable_ofReal.comp (g.continuous.comp
        ((continuous_unitGeodesicFlow hcomp).comp
          ((continuous_snd.mul continuous_const).prodMk continuous_fst))).measurable)
  have hshell_meas : Measurable (Function.uncurry fun (p : M) (r : ℝ) ↦
      ENNReal.ofReal (r ^ (n - 1)) *
        sphereFiberLIntegral I M
          (fun w ↦ ENNReal.ofReal (g (unitGeodesicFlow I M (r * s) w))) p) :=
    ((measurable_snd.pow_const _).ennreal_ofReal).mul hfib_meas
  rw [lintegral_lintegral_swap hshell_meas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
  have hm_rs : Measurable (fun w ↦ ENNReal.ofReal (g (unitGeodesicFlow I M (r * s) w))) :=
    ENNReal.measurable_ofReal.comp (g.continuous.comp
      ((continuous_unitGeodesicFlow hcomp).comp
        (continuous_const.prodMk continuous_id))).measurable
  have hdis : ∫⁻ w, ENNReal.ofReal (g (unitGeodesicFlow I M (r * s) w)) ∂μ =
      ∫⁻ p, sphereFiberLIntegral I M
        (fun w ↦ ENNReal.ofReal (g (unitGeodesicFlow I M (r * s) w))) p
        ∂TauCeti.riemannianVolume I M := by
    simpa only [sphereFiberLIntegral_def] using lintegral_unitTangentLiouvilleMeasure hm_rs
  rw [lintegral_const_mul _ (measurable_sphereFiberLIntegral I M hm_rs), ← hdis,
    ofReal_integral_eq_lintegral_ofReal
      (integrable_comp_unitGeodesicFlow hcomp g (r * s)) (ae_of_all _ fun w ↦ hg0 _)]

private theorem shell_lintegral_unitGeodesicFlow [I.Boundaryless] [T2Space M]
    (hd : 1 ≤ Module.finrank ℝ E)
    (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) (t : ℝ)
    (g : C_c(UnitTangentBundle I M, ℝ)) (hg0 : ∀ w, 0 ≤ g w) {ε : ℝ} :
    ∫⁻ r in Ioo 1 (1 + ε), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
        ENNReal.ofReal (∫ w, g (unitGeodesicFlow I M (r * t) w)
          ∂unitTangentLiouvilleMeasure I M) =
      (∫⁻ r in Ioo 1 (1 + ε), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1))) *
        ENNReal.ofReal (∫ w, g w ∂unitTangentLiouvilleMeasure I M) := by
  let _ := toContRiem I M
  have hG_meas := measurable_radShellIntegrand I M ε g
  have hshell_at := shell_lintegral_completeGeodesicFlow_eq hd hcomp ε g hg0
  have hrhs : ∫⁻ z, radShellIntegrand I M ε g (completeGeodesicFlow I M 0 z)
        ∂tangentLiouvilleMeasure I M =
      (∫⁻ r in Ioo 1 (1 + ε), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1))) *
        ENNReal.ofReal (∫ w, g w ∂unitTangentLiouvilleMeasure I M) := by
    rw [hshell_at 0]
    simp only [mul_zero, unitGeodesicFlow_zero]
    exact lintegral_mul_const _ (measurable_id.pow_const _).ennreal_ofReal
  exact (hshell_at t).symm.trans
    (((measurePreserving_completeGeodesicFlow hcomp t).lintegral_comp hG_meas).trans
      (((measurePreserving_completeGeodesicFlow hcomp 0).lintegral_comp hG_meas).symm.trans hrhs))

private theorem integral_unitGeodesicFlow_eq_of_nonneg [I.Boundaryless] [T2Space M]
    (hd : 1 ≤ Module.finrank ℝ E)
    (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) (t : ℝ)
    (g : C_c(UnitTangentBundle I M, ℝ)) (hg0 : ∀ w, 0 ≤ g w) :
    ∫ w, g (unitGeodesicFlow I M t w) ∂unitTangentLiouvilleMeasure I M =
      ∫ w, g w ∂unitTangentLiouvilleMeasure I M := by
  set μ := unitTangentLiouvilleMeasure I M
  set n := Module.finrank ℝ E
  let H_fn : ℝ → ℝ := fun s ↦ ∫ w, g (unitGeodesicFlow I M s w) ∂μ
  have hH_cont := continuous_integral_unitGeodesicFlow hcomp g hg0
  have hH_nonneg : ∀ s : ℝ, 0 ≤ H_fn s := fun s ↦ integral_nonneg fun w ↦ hg0 _
  have hpow_int : ∀ {ε : ℝ}, IntegrableOn (fun r : ℝ ↦ r ^ (n - 1)) (Ioo 1 (1 + ε)) volume :=
    fun {ε} ↦
      (continuous_id.pow (n - 1)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hprod_int : ∀ {ε : ℝ},
      IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * H_fn (r * t)) (Ioo 1 (1 + ε)) volume := fun {ε} ↦
    ((continuous_id.pow (n - 1)).mul (hH_cont.comp (continuous_id.mul continuous_const))
      ).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hshell_eq : ∀ {ε : ℝ}, 0 < ε →
      (∫ r in Ioo 1 (1 + ε), r ^ (n - 1)) * H_fn 0 =
        ∫ r in Ioo 1 (1 + ε), r ^ (n - 1) * H_fn (r * t) := fun {ε} _ ↦ by
    have hlin := shell_lintegral_unitGeodesicFlow hd hcomp t g hg0 (ε := ε)
    have hpow_nn : 0 ≤ᵐ[volume.restrict (Ioo 1 (1 + ε))] fun r : ℝ ↦ r ^ (n - 1) :=
      (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ pow_nonneg (zero_lt_one.trans hr.1).le _
    have hprod_nn :
        0 ≤ᵐ[volume.restrict (Ioo 1 (1 + ε))] fun r : ℝ ↦ r ^ (n - 1) * H_fn (r * t) :=
      hpow_nn.mono fun r hr ↦ mul_nonneg hr (hH_nonneg _)
    have hI_nn := integral_nonneg_of_ae hpow_nn
    rw [setLIntegral_congr_fun measurableSet_Ioo
        (fun r hr ↦ (ENNReal.ofReal_mul (pow_nonneg (zero_lt_one.trans hr.1).le _)).symm),
      ← ofReal_integral_eq_lintegral_ofReal hprod_int hprod_nn,
      ← ofReal_integral_eq_lintegral_ofReal hpow_int hpow_nn,
      ← ENNReal.ofReal_mul hI_nn, show ∫ w, g w ∂μ = H_fn 0 by simp [H_fn]] at hlin
    exact ((ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hprod_nn)
      (mul_nonneg hI_nn (hH_nonneg 0))).1 hlin).symm
  have hHt_eq : H_fn t = H_fn 0 := by
    refine eq_of_forall_dist_le fun δ hδ ↦ ?_
    obtain ⟨ε, hε, hε_dist⟩ := Metric.continuousAt_iff.mp
      ((hH_cont.comp (continuous_id.mul continuous_const)).continuousAt (x := 1)) δ hδ
    set I_ε : ℝ := ∫ r in Ioo 1 (1 + ε), r ^ (n - 1)
    have h1_eq : ∫ _ in Ioo 1 (1 + ε), (1 : ℝ) = ε := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (by linarith)), add_sub_cancel_left]
    have hI_pos : 0 < I_ε := hε.trans_le (h1_eq ▸
      setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne) hpow_int measurableSet_Ioo
        fun r hr ↦ one_le_pow₀ hr.1.le)
    have hconst_int : IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * H_fn t) (Ioo 1 (1 + ε)) volume :=
      hpow_int.mul_const (H_fn t)
    have hdiff_eq :
        I_ε * (H_fn t - H_fn 0) =
          ∫ r in Ioo 1 (1 + ε), r ^ (n - 1) * (H_fn t - H_fn (r * t)) := by
      simp_rw [mul_sub]
      rw [integral_sub hconst_int hprod_int, integral_mul_const, ← hshell_eq hε, ← mul_sub]
    have hbound :
        ‖∫ r in Ioo 1 (1 + ε), r ^ (n - 1) * (H_fn t - H_fn (r * t))‖ ≤ I_ε * δ := by
      calc ‖∫ r in Ioo 1 (1 + ε), r ^ (n - 1) * (H_fn t - H_fn (r * t))‖
          ≤ ∫ r in Ioo 1 (1 + ε), ‖r ^ (n - 1) * (H_fn t - H_fn (r * t))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ r in Ioo 1 (1 + ε), r ^ (n - 1) * δ := by
            refine setIntegral_mono_on
              (IntegrableOn.congr_fun (hconst_int.sub hprod_int).norm
                (fun r _ ↦ by dsimp only [Pi.sub_apply]; rw [mul_sub]) measurableSet_Ioo)
              (hpow_int.mul_const δ) measurableSet_Ioo fun r hr ↦ ?_
            have hr_pos : 0 < r := zero_lt_one.trans hr.1
            have hr_dist : dist r 1 < ε := by
              rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr.1)]; linarith [hr.2]
            have hH_dist : ‖H_fn t - H_fn (r * t)‖ ≤ δ := by
              simpa [Real.dist_eq, dist_comm] using (hε_dist hr_dist).le
            rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hr_pos.le _)]
            exact mul_le_mul_of_nonneg_left hH_dist (pow_nonneg hr_pos.le _)
        _ = I_ε * δ := integral_mul_const δ _
    rw [← hdiff_eq, norm_mul, Real.norm_of_nonneg hI_pos.le] at hbound
    rw [Real.dist_eq, ← Real.norm_eq_abs]
    exact le_of_mul_le_mul_left hbound hI_pos
  simpa only [H_fn, unitGeodesicFlow_zero] using hHt_eq

/-- **Liouville's theorem on the unit tangent bundle `SM`.** On a geodesically complete
boundaryless Hausdorff smooth Riemannian manifold of dimension `1 ≤ finrank ℝ E`, every time-`t`
map of `unitGeodesicFlow I M` preserves `unitTangentLiouvilleMeasure I M`. -/
theorem measurePreserving_unitGeodesicFlow [I.Boundaryless] [T2Space M]
    (hd : 1 ≤ Module.finrank ℝ E)
    (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) (t : ℝ) :
    MeasurePreserving (unitGeodesicFlow I M t)
      (unitTangentLiouvilleMeasure I M) (unitTangentLiouvilleMeasure I M) := by
  let _ := toContRiem I M
  have _ : SecondCountableTopology E :=
    (ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm :
      E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)).toHomeomorph.secondCountableTopology
  have _ : T2Space (TangentBundle I M) := TauCeti.FiberBundle.t2Space_totalSpace
  have _ : LocallyCompactSpace (TangentBundle I M) :=
    Manifold.locallyCompact_of_finiteDimensional I.tangent
  have _ : SigmaCompactSpace (TangentBundle I M) := inferInstance
  have _ : SigmaCompactSpace (UnitTangentBundle I M) :=
    (isClosed_unitTangentSet I M).sigmaCompactSpace
  have _ : LocallyCompactSpace (UnitTangentBundle I M) :=
    (isClosed_unitTangentSet I M).locallyCompactSpace
  have _ : BorelSpace (UnitTangentBundle I M) :=
    Subtype.borelSpace (fun z : TangentBundle I M ↦ z ∈ unitTangentSet I M)
  set μ := unitTangentLiouvilleMeasure I M
  let Φ_homeo : UnitTangentBundle I M ≃ₜ UnitTangentBundle I M :=
    (unitTangentGeodesicFlow I M hcomp).toHomeomorph t
  have hΦ_coe : ⇑Φ_homeo = unitGeodesicFlow I M t :=
    funext (unitTangentGeodesicFlow_apply hcomp t)
  have _ : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  have hmap_reg : (Measure.map Φ_homeo μ).Regular := Measure.Regular.map Φ_homeo
  rw [← hΦ_coe]
  refine ⟨Φ_homeo.measurable, ?_⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported_nnreal
  intro f
  rw [Φ_homeo.measurableEmbedding.integral_map, hΦ_coe]
  simpa only [CompactlySupportedContinuousMap.toReal_apply] using
    integral_unitGeodesicFlow_eq_of_nonneg hd hcomp t f.toReal (fun w ↦ f.toReal_nonneg w)

/-- Pushing forward `unitTangentLiouvilleMeasure` by `unitGeodesicFlow I M t` leaves it
invariant. -/
@[simp]
theorem unitTangentLiouvilleMeasure_map_unitGeodesicFlow [I.Boundaryless] [T2Space M]
    (hd : 1 ≤ Module.finrank ℝ E)
    (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) (t : ℝ) :
    Measure.map (unitGeodesicFlow I M t) (unitTangentLiouvilleMeasure I M) =
      unitTangentLiouvilleMeasure I M :=
  (measurePreserving_unitGeodesicFlow hd hcomp t).map_eq

/-- Preimages under `unitGeodesicFlow I M t` preserve `unitTangentLiouvilleMeasure`. -/
@[simp]
theorem unitTangentLiouvilleMeasure_preimage_unitGeodesicFlow [I.Boundaryless] [T2Space M]
    (hd : 1 ≤ Module.finrank ℝ E)
    (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) (t : ℝ)
    (s : Set (UnitTangentBundle I M)) :
    unitTangentLiouvilleMeasure I M (unitGeodesicFlow I M t ⁻¹' s) =
      unitTangentLiouvilleMeasure I M s :=
  (measurePreserving_unitGeodesicFlow hd hcomp t).measure_preimage_emb
    (measurableEmbedding_unitGeodesicFlow I M hcomp t) s

/-- Lower Lebesgue integrals against `unitTangentLiouvilleMeasure` are invariant under
`unitGeodesicFlow I M t`. -/
@[simp]
theorem lintegral_unitTangentLiouvilleMeasure_comp_unitGeodesicFlow
    [I.Boundaryless] [T2Space M] (hd : 1 ≤ Module.finrank ℝ E)
    (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) (t : ℝ)
    (f : UnitTangentBundle I M → ℝ≥0∞) :
    ∫⁻ w, f (unitGeodesicFlow I M t w) ∂unitTangentLiouvilleMeasure I M =
      ∫⁻ w, f w ∂unitTangentLiouvilleMeasure I M :=
  (measurePreserving_unitGeodesicFlow hd hcomp t).lintegral_comp_emb
    (measurableEmbedding_unitGeodesicFlow I M hcomp t) f

/-- Bochner integrals against `unitTangentLiouvilleMeasure` are invariant under
`unitGeodesicFlow I M t`. -/
@[simp]
theorem integral_unitTangentLiouvilleMeasure_comp_unitGeodesicFlow
    [I.Boundaryless] [T2Space M] (hd : 1 ≤ Module.finrank ℝ E)
    (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) (t : ℝ)
    (f : UnitTangentBundle I M → ℝ) :
    ∫ w, f (unitGeodesicFlow I M t w) ∂unitTangentLiouvilleMeasure I M =
      ∫ w, f w ∂unitTangentLiouvilleMeasure I M :=
  ((measurableEmbedding_unitGeodesicFlow I M hcomp t).integral_map f).symm.trans <| by
    rw [unitTangentLiouvilleMeasure_map_unitGeodesicFlow hd hcomp t]

end UnitTangentLiouville

end PaperLib.Geometry.Riemannian
