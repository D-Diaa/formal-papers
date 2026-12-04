/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BoundedVariation.RadialMollifier

import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.BishopGromovPolar
import PaperLib.Geometry.Riemannian.GeodesicFlow.LiouvilleMeasure
import PaperLib.Geometry.Riemannian.GeodesicFlow.UnitTangent
import PaperLib.Geometry.Riemannian.BoundedVariation.GeodesicQuotient
import PaperLib.Geometry.Riemannian.BoundedVariation.SphereJacobian
import PaperLib.Geometry.Riemannian.ConjugateIndex
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Sphere.Connected
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Kreuml--Mordhorst Non-Local Characterization of `BV(M)`

This module proves the Kreuml--Mordhorst characterization of functions of bounded variation on
compact connected boundaryless smooth Riemannian manifolds of dimension `d ≥ 2`: for every
`f ∈ L¹(M)` and every radial mollifier family `(ρ_s)_{s ∈ (0, 1)}` in dimension `d`,
`mollifiedVariation I M (ρ s) f → ENNReal.ofReal (sphereVolumeRatio d) * totalVariation I M f` in
`ℝ≥0∞` as `s → 0⁺`, including the infinite-variation case `totalVariation I M f = ⊤`, together with
a concrete witness on the round unit `2`-sphere `S²`.

## Main declarations

* `RiemannianBV.tendsto_mordhorst_kreuml`: Kreuml--Mordhorst non-local characterization of `BV(M)`
  in `ℝ≥0∞` on compact connected boundaryless smooth Riemannian manifolds of dimension `≥ 2`.
* `RiemannianBV.mordhorst_kreuml_sphereTwo_witness`: concrete `S²` witness using the height
  function `q ↦ q₀` and `indicatorRadialMollifier 2`.
-/

public section
noncomputable section
open Bundle ContinuousLinearMap Filter Function MeasureTheory Metric Module
  PaperLib.Geometry.Riemannian Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Real Topology

namespace RiemannianBV

section MordhorstKreuml

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
  [SecondCountableTopology M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance instRiemBVKMContinuousBundle :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

private abbrev mkUnitTangentKM (p : M)
    (θ : sphere (0 : TangentSpace I p) 1) : UnitTangentBundle I M :=
  ⟨⟨p, θ.1⟩, (mem_unitTangentSet_iff I M).mpr (mem_sphere_zero_iff_norm.mp θ.2)⟩

private abbrev mkOrthonormalUnitTangentKM (α : M)
    (y : (trivializationAt E (TangentSpace I) α).baseSet)
    (u : sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1) : UnitTangentBundle I M :=
  mkUnitTangentKM y.1
    ⟨((trivializationAt E (TangentSpace I) α).orthonormalFrame (Module.finBasis ℝ E)
        (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ) y) u.1, by simp⟩

private lemma lintegral_toSphere_linearIsometryEquiv_km
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    (Φ : V ≃ₗᵢ[ℝ] W) (h : sphere (0 : W) 1 → ℝ≥0∞) :
    ∫⁻ u : sphere (0 : V) 1,
        h ⟨Φ u.1, by simp⟩ ∂Measure.toSphere (volume : Measure V) =
      ∫⁻ θ : sphere (0 : W) 1, h θ ∂Measure.toSphere (volume : Measure W) := by
  have hmap := LinearIsometryEquiv.map_toSphere Φ (volume : Measure V)
  rw [Φ.measurePreserving.map_eq] at hmap
  let g_sph : sphere (0 : V) 1 → sphere (0 : W) 1 :=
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

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [PreconnectedSpace M] in
private lemma measurable_sphereFiberLIntegral_prod_km
    [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
    (G : UnitTangentBundle I M × ℝ → ℝ≥0∞) (hG : Measurable G) :
    Measurable fun q : M × ℝ ↦
      (let _ := borel (TangentSpace I q.1); have _ : BorelSpace (TangentSpace I q.1) := ⟨rfl⟩
       ∫⁻ w : sphere (0 : TangentSpace I q.1) 1, G (mkUnitTangentKM q.1 w, q.2)
         ∂Measure.toSphere (volume : Measure (TangentSpace I q.1))) := by
  have _ : BorelSpace (UnitTangentBundle I M) :=
    Subtype.borelSpace (fun z : TangentBundle I M ↦ z ∈ unitTangentSet I M)
  set V := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  set SV := sphere (0 : V) 1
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
  let F_out : M × ℝ → ℝ≥0∞ := fun q ↦
    let _ := borel (TangentSpace I q.1); have _ : BorelSpace (TangentSpace I q.1) := ⟨rfl⟩
    ∫⁻ w : sphere (0 : TangentSpace I q.1) 1, G (mkUnitTangentKM q.1 w, q.2)
      ∂Measure.toSphere (volume : Measure (TangentSpace I q.1))
  let k_loc : ∀ α : t_cov, U_cov α → ℝ≥0∞ := fun _ pr ↦ F_out pr.1
  have hk_loc_meas : ∀ α : t_cov, Measurable (k_loc α) := fun α ↦ by
    have hcont_orb : Continuous fun p : (trivializationAt E (TangentSpace I) α.1).baseSet × SV ↦
        mkOrthonormalUnitTangentKM α.1 p.1 p.2 :=
      Continuous.subtype_mk
        ((continuous_mk_orthonormalFrame (I := I) (M := M) α.1).comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _
    have hmap_cont : Continuous fun q : U_cov α × SV ↦
        (mkOrthonormalUnitTangentKM α.1 ⟨q.1.1.1, q.1.2.1⟩ q.2, q.1.1.2) :=
      (hcont_orb.comp ((Continuous.subtype_mk
          (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)) _).prodMk
          continuous_snd)).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
    have hm_int : Measurable fun pr : U_cov α ↦
        ∫⁻ x : SV, G (mkOrthonormalUnitTangentKM α.1 ⟨pr.1.1, pr.2.1⟩ x, pr.1.2)
          ∂Measure.toSphere (volume : Measure V) :=
      (hG.comp hmap_cont.measurable).lintegral_prod_right'
    have hfun : (fun pr : U_cov α ↦
        ∫⁻ x : SV, G (mkOrthonormalUnitTangentKM α.1 ⟨pr.1.1, pr.2.1⟩ x, pr.1.2)
          ∂Measure.toSphere (volume : Measure V)) = k_loc α := by
      funext pr
      dsimp only [k_loc, F_out]
      let _ := borel (TangentSpace I pr.1.1)
      have _ : BorelSpace (TangentSpace I pr.1.1) := ⟨rfl⟩
      exact lintegral_toSphere_linearIsometryEquiv_km
        ((trivializationAt E (TangentSpace I) α.1).orthonormalFrame (Module.finBasis ℝ E)
          (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ) ⟨pr.1.1, pr.2.1⟩)
        (fun θ ↦ G (mkUnitTangentKM pr.1.1 θ, pr.1.2))
    rwa [← hfun]
  have hcov_eq : Set.liftCover U_cov k_loc (fun _ _ _ _ _ ↦ rfl) hU_univ = F_out :=
    funext fun pr ↦ Set.liftCover_of_mem
      (mem_univ pr |> hU_univ.symm.subset |> mem_iUnion.mp |>.choose_spec)
  change Measurable F_out
  rw [← hcov_eq]
  exact measurable_liftCover U_cov
    (fun α ↦ ((trivializationAt E (TangentSpace I) α.1).open_baseSet.measurableSet).prod
      MeasurableSet.univ)
    k_loc hk_loc_meas (fun _ _ _ _ _ ↦ rfl) hU_univ

private lemma setLIntegral_ball_eq_polar_km
    (hd : 2 ≤ Module.finrank ℝ E)
    (y : M) {R : ℝ} (hR : 0 < R)
    (hR_inj : let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
      let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
      ENNReal.ofReal R ≤ injectivityRadiusAt I M y)
    {F : M → ℝ≥0∞} (hF : Measurable F) :
    let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
    let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
    ∫⁻ x in ball y R, F x ∂riemannianVolume I M =
      ∫⁻ r in Ioo 0 R,
        (let _ := borel (TangentSpace I y); have _ : BorelSpace (TangentSpace I y) := ⟨rfl⟩
         ∫⁻ w : sphere (0 : TangentSpace I y) 1,
           ENNReal.ofReal (expJacobian I M y (r • w.1) * r ^ (Module.finrank ℝ E - 1)) *
             F (riemannianExp I M y (r • w.1))
           ∂Measure.toSphere (volume : Measure (TangentSpace I y)))
        ∂volume := by
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  have _ : CompleteSpace M :=
    (completeSpace_iff_isGeodesicallyCompleteAt (I := I) y).mpr
      (isGeodesicallyCompleteAt_of_compactSpace y)
  let _ := borel (TangentSpace I y); have _ : BorelSpace (TangentSpace I y) := ⟨rfl⟩
  have hpol := lintegral_riemannianVolume_eq_polar (I := I) (by omega) y
    (φ := (ball y R).indicator F) (hF.indicator isOpen_ball.measurableSet)
  rw [lintegral_indicator isOpen_ball.measurableSet] at hpol
  refine hpol.trans ?_
  trans ∫⁻ v : sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1,
      ∫⁻ r in Ioo 0 R,
        ENNReal.ofReal (expJacobian I M y (r • tangentEquivEuclidean (I := I) y v.1) *
          r ^ (Module.finrank ℝ E - 1)) *
          F (riemannianExp I M y (r • tangentEquivEuclidean (I := I) y v.1)) ∂volume
        ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
  · refine lintegral_congr fun v ↦ ?_
    set u := tangentEquivEuclidean (I := I) y v.1
    have hu : ‖u‖ = 1 := by rw [LinearIsometryEquiv.norm_map, mem_sphere_zero_iff_norm.mp v.2]
    have hR_cut : ENNReal.ofReal R ≤ cutTime I M y u :=
      hR_inj.trans (injectivityRadiusAt_le_cutTime y hu)
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun r ↦ ?_
    by_cases hr0 : 0 < r
    · by_cases hrR : r < R
      · have hcut : ENNReal.ofReal r < cutTime I M y u :=
          ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hrR).trans_le hR_cut
        have hmem : riemannianExp I M y (r • u) ∈ ball y R := by
          rw [mem_ball, dist_comm, dist_riemannianExp_eq_of_le_cutTime hu hr0.le hcut.le]
          exact hrR
        rw [indicator_of_mem (mem_Ioi.mpr hr0),
          indicator_of_mem (show r ∈ Ioo 0 R from ⟨hr0, hrR⟩)]
        simp only [hcut, ↓reduceIte, indicator_of_mem hmem,
          radialAreaDensity_eq_rpow_mul_expJacobian]
        rw [mul_comm (r ^ _)]
      · rw [indicator_of_mem (mem_Ioi.mpr hr0),
          indicator_of_notMem (fun h : r ∈ Ioo 0 R ↦ hrR h.2)]
        split_ifs with hcut
        · have hnot : riemannianExp I M y (r • u) ∉ ball y R := by
            rw [mem_ball, dist_comm, dist_riemannianExp_eq_of_le_cutTime hu hr0.le hcut.le]
            exact hrR
          simp [indicator_of_notMem hnot]
        · rfl
    · simp [indicator_of_notMem (fun h : r ∈ Ioi 0 ↦ hr0 h),
        indicator_of_notMem (fun h : r ∈ Ioo 0 R ↦ hr0 h.1)]
  · have hcomp_exp : Continuous (riemannianExp I M y) := by
      rw [← continuousOn_univ, ← expDomain_eq_univ_of_compactSpace (I := I) y]
      exact (contMDiffOn_riemannianExp y).continuousOn
    have hcomp_jac : Continuous (fun v : TangentSpace I y ↦ expJacobian I M y v) := by
      let e := tangentEquivEuclidean (I := I) y
      refine ((continuous_normDet_mfderiv_riemannianExp (I := I) y).comp
        e.symm.continuous).congr fun v ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← expJacobian_def I M y (e (e.symm v)), e.apply_symm_apply]
    have hsmul : Continuous (fun p : sphere (0 : TangentSpace I y) 1 × ℝ ↦ p.2 • p.1.1) :=
      continuous_snd.smul (continuous_subtype_val.comp continuous_fst)
    have hjoint : Measurable (Function.uncurry fun (w : sphere (0 : TangentSpace I y) 1)
        (r : ℝ) ↦ ENNReal.ofReal (expJacobian I M y (r • w.1) * r ^ (Module.finrank ℝ E - 1)) *
          F (riemannianExp I M y (r • w.1))) :=
      (ENNReal.measurable_ofReal.comp
        (((hcomp_jac.comp hsmul).measurable).mul (measurable_snd.pow_const _))).mul
        (hF.comp ((hcomp_exp.comp hsmul).measurable))
    exact (lintegral_toSphere_linearIsometryEquiv_km (tangentEquivEuclidean (I := I) y)
      (fun w ↦ ∫⁻ r in Ioo 0 R,
        ENNReal.ofReal (expJacobian I M y (r • w.1) * r ^ (Module.finrank ℝ E - 1)) *
          F (riemannianExp I M y (r • w.1)) ∂volume)).trans
      (lintegral_lintegral_swap hjoint.aemeasurable)

private lemma inner_ball_mollified_bounds
    [Nonempty M] [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
    (hd : 2 ≤ Module.finrank ℝ E)
    {g : M → ℝ} (hg_meas : Measurable g) (hg_int : Integrable g (riemannianVolume I M))
    {ρ : ℝ → ℝ → ℝ} (hρ : IsRadialMollifier (Module.finrank ℝ E) ρ)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {δ J_lo J_up : ℝ} (hδ : 0 < δ)
    (hδ_inj : let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
      let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
      ENNReal.ofReal δ ≤ injectivityRadius I M)
    (hJ_bd : ∀ (x : M) (w : TangentSpace I x), ‖w‖ = 1 → ∀ r ∈ Ioo 0 δ,
      J_lo ≤ expJacobian I M x (r • w) ∧ expJacobian I M x (r • w) ≤ J_up) :
    let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
    let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
    let I_pol : ℝ≥0∞ := ∫⁻ r in Ioo 0 δ,
      ENNReal.ofReal (roundSphereVolume (Module.finrank ℝ E - 1) * ρ s r *
        r ^ (Module.finrank ℝ E - 1)) *
      ENNReal.ofReal (r⁻¹ * ∫ x : M, (roundSphereVolume (Module.finrank ℝ E - 1))⁻¹ *
        (let _ := borel (TangentSpace I x); have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
         ∫ w : sphere (0 : TangentSpace I x) 1,
           |g (riemannianExp I M x (r • w.1)) - g x|
           ∂Measure.toSphere (volume : Measure (TangentSpace I x)))
        ∂riemannianVolume I M) ∂volume
    let I_ball : ℝ≥0∞ := ∫⁻ x : M, ∫⁻ y in ball x δ,
      ENNReal.ofReal (|g x - g y| / dist x y * ((Ioi (0 : ℝ)).indicator (ρ s) (dist x y)))
      ∂riemannianVolume I M ∂riemannianVolume I M
    ENNReal.ofReal J_lo * I_pol ≤ I_ball ∧ I_ball ≤ ENNReal.ofReal J_up * I_pol := by
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  have _ : CompleteSpace M :=
    (completeSpace_iff_isGeodesicallyCompleteAt (I := I) (Classical.arbitrary M)).mpr
      (isGeodesicallyCompleteAt_of_compactSpace (Classical.arbitrary M))
  let _ : BorelSpace (UnitTangentBundle I M) :=
    Subtype.borelSpace (fun z : TangentBundle I M ↦ z ∈ unitTangentSet I M)
  have hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p := isGeodesicallyCompleteAt_of_compactSpace
  let d := Module.finrank ℝ E
  let ρind : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (ρ s)
  have hρind_meas : Measurable ρind :=
    measurable_indicator_Ioi_of_antitoneOn (hρ.nonneg s hs) (hρ.antitone s hs)
  have hρind_nn : ∀ r : ℝ, 0 ≤ ρind r := fun r ↦ by
    dsimp only [ρind]
    by_cases hr : (0 : ℝ) < r
    · rw [indicator_of_mem hr]; exact hρ.nonneg s hs r hr
    · rw [indicator_of_notMem hr]
  have h_pol_rw : ∀ x : M,
      ∫⁻ y in ball x δ, ENNReal.ofReal (|g x - g y| / dist x y * ρind (dist x y))
        ∂riemannianVolume I M =
      ∫⁻ r in Ioo 0 δ,
        (let _ := borel (TangentSpace I x); have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
         ∫⁻ w : sphere (0 : TangentSpace I x) 1,
           ENNReal.ofReal (expJacobian I M x (r • w.1)) *
             ENNReal.ofReal (ρind r * r ^ (d - 1) * r⁻¹) *
             ENNReal.ofReal |g (riemannianExp I M x (r • w.1)) - g x|
           ∂Measure.toSphere (volume : Measure (TangentSpace I x))) ∂volume := fun x ↦ by
    have hFx_meas : Measurable fun y : M ↦
        ENNReal.ofReal (|g x - g y| / dist x y * ρind (dist x y)) :=
      ENNReal.measurable_ofReal.comp
        (((continuous_abs.measurable.comp (measurable_const.sub hg_meas)).div
          (continuous_const.dist continuous_id).measurable).mul
          (hρind_meas.comp (continuous_const.dist continuous_id).measurable))
    rw [setLIntegral_ball_eq_polar_km hd x hδ
      (hδ_inj.trans (injectivityRadius_le_injectivityRadiusAt x)) hFx_meas]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    let _ := borel (TangentSpace I x); have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
    refine lintegral_congr fun w ↦ ?_
    have hw1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    have hr_cut : ENNReal.ofReal r ≤ cutTime I M x w.1 :=
      ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr hr.2).le.trans
        (hδ_inj.trans (injectivityRadius_le_cutTime x hw1))
    have hdist_r : dist x (riemannianExp I M x (r • w.1)) = r :=
      dist_riemannianExp_eq_of_le_cutTime hw1 hr.1.le hr_cut
    rw [hdist_r, abs_sub_comm (g x)]
    have h1 : 0 ≤ expJacobian I M x (r • w.1) := expJacobian_nonneg x (r • w.1)
    have h2 : 0 ≤ r ^ (d - 1) := pow_nonneg hr.1.le _
    have h3 : 0 ≤ ρind r * r ^ (d - 1) * r⁻¹ :=
      mul_nonneg (mul_nonneg (hρind_nn r) h2) (inv_nonneg.mpr hr.1.le)
    rw [← ENNReal.ofReal_mul (mul_nonneg h1 h2), ← ENNReal.ofReal_mul h1,
      ← ENNReal.ofReal_mul (mul_nonneg h1 h3)]
    congr 1; dsimp only [d]; ring
  let G : UnitTangentBundle I M × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal |g (unitGeodesicFlow I M p.2 p.1).1.proj - g p.1.1.proj|
  have hG_meas : Measurable G := by
    refine ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp ?_)
    have h1 : Measurable fun p : UnitTangentBundle I M × ℝ ↦
        g (unitGeodesicFlow I M p.2 p.1).1.proj :=
      hg_meas.comp ((FiberBundle.continuous_proj E (TangentSpace I)).comp
        (continuous_subtype_val.comp
          ((continuous_unitGeodesicFlow hcomp).comp continuous_swap))).measurable
    have h2 : Measurable fun p : UnitTangentBundle I M × ℝ ↦ g p.1.1.proj :=
      hg_meas.comp ((FiberBundle.continuous_proj E (TangentSpace I)).comp
        (continuous_subtype_val.comp continuous_fst)).measurable
    exact h1.sub h2
  have h_fib_meas : Measurable fun q : M × ℝ ↦
      (let _ := borel (TangentSpace I q.1); have _ : BorelSpace (TangentSpace I q.1) := ⟨rfl⟩
       ∫⁻ w : sphere (0 : TangentSpace I q.1) 1,
         ENNReal.ofReal |g (riemannianExp I M q.1 (q.2 • w.1)) - g q.1|
         ∂Measure.toSphere (volume : Measure (TangentSpace I q.1))) := by
    have heq :
        (fun q : M × ℝ ↦
          (let _ := borel (TangentSpace I q.1)
           have _ : BorelSpace (TangentSpace I q.1) := ⟨rfl⟩
           ∫⁻ w : sphere (0 : TangentSpace I q.1) 1,
             G (mkUnitTangentKM q.1 w, q.2)
             ∂Measure.toSphere (volume : Measure (TangentSpace I q.1)))) =
        (fun q : M × ℝ ↦
          (let _ := borel (TangentSpace I q.1)
           have _ : BorelSpace (TangentSpace I q.1) := ⟨rfl⟩
           ∫⁻ w : sphere (0 : TangentSpace I q.1) 1,
             ENNReal.ofReal |g (riemannianExp I M q.1 (q.2 • w.1)) - g q.1|
             ∂Measure.toSphere (volume : Measure (TangentSpace I q.1)))) :=
      funext fun q ↦ by
        let _ := borel (TangentSpace I q.1); have _ : BorelSpace (TangentSpace I q.1) := ⟨rfl⟩
        refine lintegral_congr fun w ↦ ?_
        dsimp only [G, mkUnitTangentKM]
        rw [unitGeodesicFlow_val, completeGeodesicFlow_proj, riemannianExp_smul]
    rw [← heq]
    exact measurable_sphereFiberLIntegral_prod_km G hG_meas
  let W_fn : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (ρind r * r ^ (d - 1) * r⁻¹)
  have hW_meas : Measurable W_fn :=
    ENNReal.measurable_ofReal.comp ((hρind_meas.mul (measurable_id.pow_const _)).mul measurable_inv)
  let M_fib : M × ℝ → ℝ≥0∞ := fun q ↦
    W_fn q.2 * (let _ := borel (TangentSpace I q.1)
      have _ : BorelSpace (TangentSpace I q.1) := ⟨rfl⟩
      ∫⁻ w : sphere (0 : TangentSpace I q.1) 1,
        ENNReal.ofReal |g (riemannianExp I M q.1 (q.2 • w.1)) - g q.1|
        ∂Measure.toSphere (volume : Measure (TangentSpace I q.1)))
  have hM_meas : Measurable M_fib := (hW_meas.comp measurable_snd).mul h_fib_meas
  have h_swap : ∫⁻ x : M, ∫⁻ r in Ioo 0 δ, M_fib (x, r) ∂volume ∂riemannianVolume I M =
      ∫⁻ r in Ioo 0 δ,
        ENNReal.ofReal (roundSphereVolume (d - 1) * ρ s r * r ^ (d - 1)) *
        ENNReal.ofReal (r⁻¹ * ∫ x : M, (roundSphereVolume (d - 1))⁻¹ *
          (let _ := borel (TangentSpace I x); have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
           ∫ w : sphere (0 : TangentSpace I x) 1,
             |g (riemannianExp I M x (r • w.1)) - g x|
             ∂Measure.toSphere (volume : Measure (TangentSpace I x)))
          ∂riemannianVolume I M) ∂volume := by
    rw [lintegral_lintegral_swap hM_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have h_inner_eq : ∫⁻ x : M, M_fib (x, r) ∂riemannianVolume I M =
        W_fn r * ∫⁻ x : M,
          (let _ := borel (TangentSpace I x); have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
           ∫⁻ w : sphere (0 : TangentSpace I x) 1,
             ENNReal.ofReal |g (riemannianExp I M x (r • w.1)) - g x|
             ∂Measure.toSphere (volume : Measure (TangentSpace I x)))
          ∂riemannianVolume I M := by
      dsimp only [M_fib]
      exact lintegral_const_mul _ (h_fib_meas.comp (measurable_id.prodMk measurable_const))
    have h_sm_eq : ∫⁻ x : M,
          (let _ := borel (TangentSpace I x); have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
           ∫⁻ w : sphere (0 : TangentSpace I x) 1,
             ENNReal.ofReal |g (riemannianExp I M x (r • w.1)) - g x|
             ∂Measure.toSphere (volume : Measure (TangentSpace I x)))
          ∂riemannianVolume I M =
        ENNReal.ofReal (roundSphereVolume (d - 1) * r *
          (r⁻¹ * ∫ x : M, (roundSphereVolume (d - 1))⁻¹ *
            (let _ := borel (TangentSpace I x); have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
             ∫ w : sphere (0 : TangentSpace I x) 1,
               |g (riemannianExp I M x (r • w.1)) - g x|
               ∂Measure.toSphere (volume : Measure (TangentSpace I x)))
            ∂riemannianVolume I M)) := by
      have h_int_sm := integrable_diff_unitGeodesicFlow I M (by omega) hg_int r
      have h_lhs_sm : ∫⁻ x : M,
            (let _ := borel (TangentSpace I x); have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
             ∫⁻ w : sphere (0 : TangentSpace I x) 1,
               ENNReal.ofReal |g (riemannianExp I M x (r • w.1)) - g x|
               ∂Measure.toSphere (volume : Measure (TangentSpace I x)))
            ∂riemannianVolume I M =
          ∫⁻ θ : UnitTangentBundle I M,
            ENNReal.ofReal |g (unitGeodesicFlow I M r θ).1.proj - g θ.1.proj|
            ∂unitTangentLiouvilleMeasure I M := by
        have hm_G : Measurable fun θ : UnitTangentBundle I M ↦ G (θ, r) :=
          hG_meas.comp (measurable_id.prodMk measurable_const)
        change _ = ∫⁻ θ : UnitTangentBundle I M, G (θ, r) ∂unitTangentLiouvilleMeasure I M
        rw [lintegral_unitTangentLiouvilleMeasure hm_G]
        refine lintegral_congr fun x ↦ ?_
        let _ := borel (TangentSpace I x); have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
        refine lintegral_congr fun w ↦ ?_
        dsimp only [G]; rw [unitGeodesicFlow_val, completeGeodesicFlow_proj, riemannianExp_smul]
      rw [h_lhs_sm,
        ← ofReal_integral_eq_lintegral_ofReal h_int_sm (ae_of_all _ fun _ ↦ abs_nonneg _),
        expQuotient_eq_unitGeodesicFlow I M hd hg_int r]
      have hσ_ne : roundSphereVolume (d - 1) ≠ 0 := (roundSphereVolume_pos (d - 1)).ne'
      congr 1; dsimp only [d] at hσ_ne ⊢; field_simp [hσ_ne, hr.1.ne']
    have hσ_nn : 0 ≤ roundSphereVolume (d - 1) := (roundSphereVolume_pos (d - 1)).le
    rw [h_inner_eq, h_sm_eq]
    dsimp only [W_fn, ρind]
    rw [indicator_of_mem hr.1]
    have hW_nn : 0 ≤ ρ s r * r ^ (d - 1) * r⁻¹ :=
      mul_nonneg (mul_nonneg (hρ.nonneg s hs r hr.1) (pow_nonneg hr.1.le _))
        (inv_nonneg.mpr hr.1.le)
    rw [← ENNReal.ofReal_mul hW_nn,
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hσ_nn (hρ.nonneg s hs r hr.1))
        (pow_nonneg hr.1.le _))]
    congr 1; field_simp [hr.1.ne']
  have h_pt_bounds : ∀ x : M,
      ENNReal.ofReal J_lo * (∫⁻ r in Ioo 0 δ, M_fib (x, r) ∂volume) ≤
        ∫⁻ y in ball x δ, ENNReal.ofReal (|g x - g y| / dist x y * ρind (dist x y))
          ∂riemannianVolume I M ∧
      ∫⁻ y in ball x δ, ENNReal.ofReal (|g x - g y| / dist x y * ρind (dist x y))
          ∂riemannianVolume I M ≤
        ENNReal.ofReal J_up * (∫⁻ r in Ioo 0 δ, M_fib (x, r) ∂volume) := fun x ↦ by
    have hm_r : Measurable (fun r ↦ M_fib (x, r)) :=
      hM_meas.comp (measurable_const.prodMk measurable_id)
    rw [h_pol_rw x, ← lintegral_const_mul _ hm_r, ← lintegral_const_mul _ hm_r]
    have hcomp_exp : Continuous (riemannianExp I M x) := by
      rw [← continuousOn_univ, ← expDomain_eq_univ_of_compactSpace (I := I) x]
      exact (contMDiffOn_riemannianExp x).continuousOn
    let _ := borel (TangentSpace I x); have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
    have hm_w : ∀ r : ℝ, Measurable fun w : sphere (0 : TangentSpace I x) 1 ↦
        ENNReal.ofReal |g (riemannianExp I M x (r • w.1)) - g x| := fun r ↦
      ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp ((hg_meas.comp ((hcomp_exp.comp
          ((continuous_const (y := r)).smul continuous_subtype_val)).measurable)).sub
          measurable_const))
    refine ⟨setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_,
      setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_⟩
    · dsimp only [M_fib]
      rw [← mul_assoc, ← lintegral_const_mul _ (hm_w r)]
      refine lintegral_mono fun w ↦ ?_
      dsimp only [W_fn]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal (hJ_bd x w.1 (mem_sphere_zero_iff_norm.mp w.2) r hr).1)
          bot_le)
        bot_le
    · dsimp only [M_fib]
      rw [← mul_assoc, ← lintegral_const_mul _ (hm_w r)]
      refine lintegral_mono fun w ↦ ?_
      dsimp only [W_fn]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal (hJ_bd x w.1 (mem_sphere_zero_iff_norm.mp w.2) r hr).2)
          bot_le)
        bot_le
  have hM_x : Measurable fun x : M ↦ ∫⁻ r in Ioo 0 δ, M_fib (x, r) ∂volume :=
    hM_meas.lintegral_prod_right'
  refine ⟨?_, ?_⟩
  · calc ENNReal.ofReal J_lo * _
        = ENNReal.ofReal J_lo * ∫⁻ x : M, ∫⁻ r in Ioo 0 δ, M_fib (x, r) ∂volume
            ∂riemannianVolume I M := by rw [h_swap]
      _ = ∫⁻ x : M, ENNReal.ofReal J_lo * ∫⁻ r in Ioo 0 δ, M_fib (x, r) ∂volume
            ∂riemannianVolume I M := (lintegral_const_mul _ hM_x).symm
      _ ≤ _ := lintegral_mono fun x ↦ (h_pt_bounds x).1
  · calc _ ≤ ∫⁻ x : M, ENNReal.ofReal J_up * ∫⁻ r in Ioo 0 δ, M_fib (x, r) ∂volume
            ∂riemannianVolume I M := lintegral_mono fun x ↦ (h_pt_bounds x).2
      _ = ENNReal.ofReal J_up * ∫⁻ x : M, ∫⁻ r in Ioo 0 δ, M_fib (x, r) ∂volume
            ∂riemannianVolume I M := lintegral_const_mul _ hM_x
      _ = ENNReal.ofReal J_up * _ := by rw [h_swap]

/-- **Kreuml--Mordhorst non-local characterization of `BV(M)`**: for every `f ∈ L¹(M)` on a compact
connected boundaryless smooth Hausdorff second-countable Riemannian manifold of dimension `d ≥ 2`
and every radial mollifier family `(ρ_s)_{s ∈ (0, 1)}` in dimension `d`,
`mollifiedVariation I M (ρ s) f → ENNReal.ofReal (sphereVolumeRatio d) * totalVariation I M f` in
`ℝ≥0∞` as `s → 0⁺`. -/
theorem tendsto_mordhorst_kreuml
    (hd : 2 ≤ Module.finrank ℝ E) {f : M → ℝ} (hf : Integrable f (riemannianVolume I M))
    {ρ : ℝ → ℝ → ℝ} (hρ : IsRadialMollifier (Module.finrank ℝ E) ρ) :
    Tendsto (fun s : ℝ ↦ mollifiedVariation I M (ρ s) f) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (sphereVolumeRatio (Module.finrank ℝ E)) * totalVariation I M f)) := by
  rcases isEmpty_or_nonempty M with _ | hne
  · have hmv : ∀ s : ℝ, mollifiedVariation I M (ρ s) f = 0 := fun s ↦ by
      rw [mollifiedVariation_def]; exact lintegral_of_isEmpty _ _
    have htv : totalVariation I M f = 0 := by
      rw [totalVariation_def]
      refine le_antisymm (iSup_le fun X ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦
        by simp [integral_of_isEmpty]) bot_le
    simp_rw [hmv, htv, mul_zero]; exact tendsto_const_nhds
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  have _ : CompleteSpace M :=
    (completeSpace_iff_isGeodesicallyCompleteAt (I := I) (Classical.arbitrary M)).mpr
      (isGeodesicallyCompleteAt_of_compactSpace (Classical.arbitrary M))
  let _ : MeasurableSpace (TangentBundle I M) := borel (TangentBundle I M)
  have _ : BorelSpace (TangentBundle I M) := ⟨rfl⟩
  let _ : IsFiniteMeasure (riemannianVolume I M) := ⟨isCompact_univ.measure_lt_top⟩
  let d := Module.finrank ℝ E
  let vol := riemannianVolume I M
  let k_d := sphereVolumeRatio d
  have hk_pos : 0 < k_d := sphereVolumeRatio_pos hd
  have hσ_pos : 0 < roundSphereVolume (d - 1) := roundSphereVolume_pos (d - 1)
  let g := hf.aestronglyMeasurable.mk f
  have hfg := hf.aestronglyMeasurable.ae_eq_mk
  have hg_meas := hf.aestronglyMeasurable.measurable_mk
  have hg_int : Integrable g vol := hf.congr hfg
  have hm_congr : (fun s : ℝ ↦ mollifiedVariation I M (ρ s) f) =
      fun s : ℝ ↦ mollifiedVariation I M (ρ s) g :=
    funext fun s ↦ mollifiedVariation_congr_ae hfg (ρ s)
  rw [hm_congr, totalVariation_congr_ae hfg]
  have h_dist_rew : ∀ (s : ℝ) (x y : M),
      |g x - g y| / (Manifold.riemannianEDist I x y).toReal *
        ρ s (Manifold.riemannianEDist I x y).toReal =
      |g x - g y| / dist x y * ((Ioi (0 : ℝ)).indicator (ρ s) (dist x y)) := fun s x y ↦ by
    rw [← IsRiemannianManifold.dist_eq_toReal_riemannianEDist I x y]
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [indicator_of_mem (mem_Ioi.mpr (dist_pos.mpr hxy))]
  obtain ⟨r₁, hr₁, C, hC, hjac_bd⟩ := exists_pos_abs_expJacobian_sub_one_le_mul_sq (I := I) (M := M)
  have hinj_pos : 0 < injectivityRadius I M := injectivityRadius_pos_of_compactSpace (I := I)
  let r₀ : ℝ :=
    if injectivityRadius I M = ⊤ then r₁ else min r₁ ((injectivityRadius I M).toReal / 2)
  have hr₀_pos : 0 < r₀ := by
    dsimp only [r₀]; split_ifs with htop
    · exact hr₁
    · exact lt_min hr₁ (half_pos (ENNReal.toReal_pos hinj_pos.ne' htop))
  have hr₀_le : r₀ ≤ r₁ := by dsimp only [r₀]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]
  have hr₀_inj : ENNReal.ofReal r₀ ≤ injectivityRadius I M := by
    dsimp only [r₀]; split_ifs with htop
    · rw [htop]; exact le_top
    · have hreal : 0 < (injectivityRadius I M).toReal := ENNReal.toReal_pos hinj_pos.ne' htop
      conv_rhs => rw [← ENNReal.ofReal_toReal htop]
      exact ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (half_lt_self hreal).le)
  have h_mass_tendsto : ∀ {δ : ℝ} (hδ : 0 < δ),
      Tendsto (fun s : ℝ ↦ roundSphereVolume (d - 1) * ∫ r in Ioo 0 δ, ρ s r * r ^ (d - 1))
        (𝓝[>] 0) (𝓝 1) := fun {δ} hδ ↦ by
    have heq : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        roundSphereVolume (d - 1) * ∫ r in Ioo 0 δ, ρ s r * r ^ (d - 1) =
          1 - roundSphereVolume (d - 1) * ∫ r in Ioi δ, ρ s r * r ^ (d - 1) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      have hint := hρ.integrable s hs
      have hadd := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hδ.le))
      rw [Ioc_union_Ioi_eq_Ioi hδ.le, hρ.integral_eq s hs] at hadd
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc]
      have hmul := congrArg (roundSphereVolume (d - 1) * ·) hadd
      rw [mul_add, mul_inv_cancel₀ hσ_pos.ne'] at hmul
      linarith
    have htail : Tendsto
        (fun s : ℝ ↦ 1 - roundSphereVolume (d - 1) * ∫ r in Ioi δ, ρ s r * r ^ (d - 1))
        (𝓝[>] 0) (𝓝 1) := by
      simpa only [mul_zero, sub_zero] using
        tendsto_const_nhds.sub ((hρ.tail_tendsto δ hδ).const_mul (roundSphereVolume (d - 1)))
    exact htail.congr' (heq.mono fun _ h ↦ h.symm)
  have h_liminf : ENNReal.ofReal k_d * totalVariation I M g ≤
      liminf (fun s : ℝ ↦ mollifiedVariation I M (ρ s) g) (𝓝[>] 0) := by
    refine le_of_forall_lt fun c hc ↦ ?_
    obtain ⟨b, hcb, hbL⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hc
    obtain ⟨a, hca, hab⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hcb
    have hab_nn : a < b := ENNReal.coe_lt_coe.mp hab
    have hb_pos : (0 : ℝ) < (b : ℝ) := NNReal.coe_pos.mpr (bot_le.trans_lt hab_nn)
    let η : ℝ := (1 - (a : ℝ) / (b : ℝ)) / 2
    have hlt_ab : (a : ℝ) / (b : ℝ) < 1 := (div_lt_one hb_pos).mpr (NNReal.coe_lt_coe.mpr hab_nn)
    have hη_pos : 0 < η := by dsimp only [η]; linarith
    have h_ab : (a : ℝ) < (1 - η) * (b : ℝ) := by
      have h1 : (a : ℝ) / (b : ℝ) < 1 - η := by dsimp only [η]; linarith
      exact (div_lt_iff₀ hb_pos).mp h1
    have h_low_q := totalVariation_le_liminf_expQuotient (I := I) (M := M) hd hg_int
    have hev_q : ∀ᶠ r in 𝓝[>] (0 : ℝ), (b : ℝ≥0∞) < ENNReal.ofReal (
        r⁻¹ * ∫ x : M, (roundSphereVolume (d - 1))⁻¹ *
          (let _ := borel (TangentSpace I x); have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
           ∫ w : sphere (0 : TangentSpace I x) 1,
             |g (riemannianExp I M x (r • w.1)) - g x|
             ∂Measure.toSphere (volume : Measure (TangentSpace I x)))
          ∂riemannianVolume I M) :=
      Filter.eventually_lt_of_lt_liminf (hbL.trans_le h_low_q)
    obtain ⟨δ₀, hδ₀_pos, hδ₀_prop⟩ := Metric.mem_nhdsWithin_iff.mp hev_q
    let δ₁ : ℝ := min (min r₀ δ₀) (Real.sqrt (η / (2 * C)))
    have hδ₁_pos : 0 < δ₁ := lt_min (lt_min hr₀_pos hδ₀_pos) (Real.sqrt_pos.mpr (by positivity))
    have hδ₁_le_r₀ : δ₁ ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
    have hδ₁_le_δ₀ : δ₁ ≤ δ₀ := (min_le_left _ _).trans (min_le_right _ _)
    have hδ₁_sq : C * δ₁ ^ 2 ≤ η / 2 := by
      have hle_sq : δ₁ ≤ Real.sqrt (η / (2 * C)) := min_le_right _ _
      have hsq : δ₁ ^ 2 ≤ η / (2 * C) := by
        rw [← Real.sqrt_sq hδ₁_pos.le] at hle_sq
        exact (Real.sqrt_le_sqrt_iff (by positivity)).mp hle_sq
      calc C * δ₁ ^ 2 ≤ C * (η / (2 * C)) := mul_le_mul_of_nonneg_left hsq hC.le
        _ = η / 2 := by field_simp [hC.ne']
    have hJ_lo : ∀ (x : M) (w : TangentSpace I x), ‖w‖ = 1 → ∀ r ∈ Ioo 0 δ₁,
        1 - η / 2 ≤ expJacobian I M x (r • w) ∧ expJacobian I M x (r • w) ≤ 1 + η / 2 :=
      fun x w hw r hr ↦ by
        have hr_r1 : |r| ≤ r₁ := by
          rw [abs_of_pos hr.1]; exact hr.2.le.trans (hδ₁_le_r₀.trans hr₀_le)
        have hcr : C * r ^ 2 ≤ η / 2 :=
          (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [hr.1]) hr.2.le) hC.le).trans hδ₁_sq
        have habs := abs_sub_le_iff.mp ((hjac_bd x w hw r hr_r1).2.trans hcr)
        exact ⟨by linarith [habs.2], by linarith [habs.1]⟩
    have h_ratio_lim :
        Tendsto (fun s : ℝ ↦ (1 - η / 2) *
            (roundSphereVolume (d - 1) * ∫ r in Ioo 0 δ₁, ρ s r * r ^ (d - 1)))
          (𝓝[>] 0) (𝓝 (1 - η / 2)) := by
      simpa only [mul_one] using (h_mass_tendsto hδ₁_pos).const_mul (1 - η / 2)
    have h_ev_eta : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        1 - η < (1 - η / 2) *
          (roundSphereVolume (d - 1) * ∫ r in Ioo 0 δ₁, ρ s r * r ^ (d - 1)) :=
      h_ratio_lim.eventually (lt_mem_nhds (by linarith))
    have h_ev_c : ∀ᶠ s in 𝓝[>] (0 : ℝ), (a : ℝ≥0∞) ≤ mollifiedVariation I M (ρ s) g := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one, h_ev_eta] with s hs hs_eta
      have h_in := (inner_ball_mollified_bounds hd hg_meas hg_int hρ hs hδ₁_pos
        ((ENNReal.ofReal_le_ofReal hδ₁_le_r₀).trans hr₀_inj) hJ_lo).1
      have h_b_le : (b : ℝ≥0∞) * ∫⁻ r in Ioo 0 δ₁,
            ENNReal.ofReal (roundSphereVolume (d - 1) * ρ s r * r ^ (d - 1)) ∂volume ≤
          ∫⁻ r in Ioo 0 δ₁,
            ENNReal.ofReal (roundSphereVolume (d - 1) * ρ s r * r ^ (d - 1)) *
            ENNReal.ofReal (r⁻¹ * ∫ x : M, (roundSphereVolume (d - 1))⁻¹ *
              (let _ := borel (TangentSpace I x); have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
               ∫ w : sphere (0 : TangentSpace I x) 1,
                 |g (riemannianExp I M x (r • w.1)) - g x|
                 ∂Measure.toSphere (volume : Measure (TangentSpace I x)))
              ∂riemannianVolume I M) ∂volume := by
        have hm_rho : Measurable fun r : ℝ ↦
            ENNReal.ofReal (roundSphereVolume (d - 1) * ((Ioi (0 : ℝ)).indicator (ρ s) r) *
              r ^ (d - 1)) :=
          ENNReal.measurable_ofReal.comp ((measurable_const.mul
            (measurable_indicator_Ioi_of_antitoneOn (hρ.nonneg s hs) (hρ.antitone s hs))).mul
            (measurable_id.pow_const _))
        have h_rew_ind : ∫⁻ r in Ioo 0 δ₁,
              ENNReal.ofReal (roundSphereVolume (d - 1) * ρ s r * r ^ (d - 1)) ∂volume =
            ∫⁻ r in Ioo 0 δ₁, ENNReal.ofReal (roundSphereVolume (d - 1) *
              ((Ioi (0 : ℝ)).indicator (ρ s) r) * r ^ (d - 1)) ∂volume :=
          setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by rw [indicator_of_mem hr.1]
        rw [h_rew_ind, ← lintegral_const_mul _ hm_rho]
        refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
        rw [indicator_of_mem hr.1, mul_comm (b : ℝ≥0∞)]
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        have hr_mem : r ∈ Metric.ball (0 : ℝ) δ₀ ∩ Ioi 0 :=
          ⟨by simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr.1]
              exact hr.2.trans_le hδ₁_le_δ₀,
            hr.1⟩
        exact (hδ₀_prop hr_mem).le
      have h_lin_mass : ∫⁻ r in Ioo 0 δ₁,
            ENNReal.ofReal (roundSphereVolume (d - 1) * ρ s r * r ^ (d - 1)) ∂volume =
          ENNReal.ofReal (roundSphereVolume (d - 1) * ∫ r in Ioo 0 δ₁, ρ s r * r ^ (d - 1)) := by
        have hint_sub : IntegrableOn (fun r : ℝ ↦ ρ s r * r ^ (d - 1)) (Ioo 0 δ₁) volume :=
          (hρ.integrable s hs).mono_set Ioo_subset_Ioi_self
        have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) δ₁)] fun r : ℝ ↦ ρ s r * r ^ (d - 1) :=
          (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
            mul_nonneg (hρ.nonneg s hs r hr.1) (pow_nonneg hr.1.le _)
        rw [← integral_const_mul,
          ofReal_integral_eq_lintegral_ofReal (hint_sub.const_mul _)
            (hnn.mono fun r hr ↦ mul_nonneg hσ_pos.le hr)]
        refine setLIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by rw [mul_assoc]
      have h_ball_le_full : ∫⁻ x : M, ∫⁻ y in ball x δ₁,
            ENNReal.ofReal (|g x - g y| / dist x y * ((Ioi (0 : ℝ)).indicator (ρ s) (dist x y)))
            ∂vol ∂vol ≤ mollifiedVariation I M (ρ s) g := by
        rw [mollifiedVariation_def]
        refine lintegral_mono fun x ↦ ?_
        calc ∫⁻ y in ball x δ₁,
              ENNReal.ofReal (|g x - g y| / dist x y * ((Ioi (0 : ℝ)).indicator (ρ s) (dist x y)))
              ∂vol
            ≤ ∫⁻ y : M, ENNReal.ofReal (|g x - g y| / dist x y *
                ((Ioi (0 : ℝ)).indicator (ρ s) (dist x y))) ∂vol := setLIntegral_le_lintegral _ _
          _ = ∫⁻ y : M, ENNReal.ofReal (|g x - g y| / (Manifold.riemannianEDist I x y).toReal *
                ρ s (Manifold.riemannianEDist I x y).toReal) ∂vol :=
              lintegral_congr fun y ↦ by rw [h_dist_rew s x y]
      have hη_le : η ≤ 1 / 2 := by
        have hdiv_nn : (0 : ℝ) ≤ (a : ℝ) / (b : ℝ) := div_nonneg a.2 hb_pos.le
        dsimp only [η]; linarith
      have h_a_lt : (a : ℝ≥0∞) < ENNReal.ofReal (1 - η) * (b : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal (p := b), ← ENNReal.ofReal_coe_nnreal (p := a),
          ← ENNReal.ofReal_mul (by linarith)]
        exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by linarith) hb_pos)).mpr h_ab
      calc (a : ℝ≥0∞) ≤ ENNReal.ofReal (1 - η) * (b : ℝ≥0∞) := h_a_lt.le
        _ ≤ (ENNReal.ofReal (1 - η / 2) *
              ENNReal.ofReal (roundSphereVolume (d - 1) * ∫ r in Ioo 0 δ₁, ρ s r * r ^ (d - 1))) *
              (b : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_mul (by linarith)]
            exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hs_eta.le) bot_le
        _ = ENNReal.ofReal (1 - η / 2) *
              ((b : ℝ≥0∞) * ∫⁻ r in Ioo 0 δ₁,
                ENNReal.ofReal (roundSphereVolume (d - 1) * ρ s r * r ^ (d - 1)) ∂volume) := by
            rw [← h_lin_mass, mul_assoc, mul_comm (b : ℝ≥0∞)]
        _ ≤ _ := mul_le_mul_of_nonneg_left h_b_le bot_le
        _ ≤ _ := h_in
        _ ≤ mollifiedVariation I M (ρ s) g := h_ball_le_full
    exact hca.trans_le (le_liminf_of_le (hf := by isBoundedDefault) h_ev_c)
  rcases eq_top_or_lt_top (totalVariation I M g) with htop | hlt
  · have hL_top : ENNReal.ofReal k_d * totalVariation I M g = ⊤ := by
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hk_pos).ne']
    rw [hL_top] at h_liminf ⊢
    exact tendsto_of_le_liminf_of_limsup_le h_liminf le_top
  let V : ℝ := (totalVariation I M g).toReal
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  have hL_eq : ENNReal.ofReal k_d * totalVariation I M g = ENNReal.ofReal (k_d * V) := by
    rw [← ENNReal.ofReal_toReal hlt.ne, ← ENNReal.ofReal_mul hk_pos.le]
  rw [hL_eq] at h_liminf ⊢
  have h_limsup : limsup (fun s : ℝ ↦ mollifiedVariation I M (ρ s) g) (𝓝[>] 0) ≤
      ENNReal.ofReal (k_d * V) := by
    have h_eps : ∀ ε > (0 : ℝ),
        limsup (fun s : ℝ ↦ mollifiedVariation I M (ρ s) g) (𝓝[>] 0) ≤
          ENNReal.ofReal (k_d * V + ε) := fun ε hε ↦ by
      let η : ℝ := min (1 / 2) (ε / (4 * (k_d * V + 1)))
      have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
      have hη_mul : η * (k_d * V) < ε / 2 := by
        calc η * (k_d * V) ≤ (ε / (4 * (k_d * V + 1))) * (k_d * V) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (mul_nonneg hk_pos.le hV_nn)
          _ < ε / 2 := by
              rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
              nlinarith [mul_nonneg hk_pos.le hV_nn]
      let δ : ℝ := min r₀ (Real.sqrt (η / C))
      have hδ_pos : 0 < δ := lt_min hr₀_pos (Real.sqrt_pos.mpr (by positivity))
      have hδ_le_r₀ : δ ≤ r₀ := min_le_left _ _
      have hδ_sq : C * δ ^ 2 ≤ η := by
        have hle_sq : δ ≤ Real.sqrt (η / C) := min_le_right _ _
        have hsq : δ ^ 2 ≤ η / C := by
          rw [← Real.sqrt_sq hδ_pos.le] at hle_sq
          exact (Real.sqrt_le_sqrt_iff (by positivity)).mp hle_sq
        calc C * δ ^ 2 ≤ C * (η / C) := mul_le_mul_of_nonneg_left hsq hC.le
          _ = η := by field_simp [hC.ne']
      have hJ_bd : ∀ (x : M) (w : TangentSpace I x), ‖w‖ = 1 → ∀ r ∈ Ioo 0 δ,
          0 ≤ expJacobian I M x (r • w) ∧ expJacobian I M x (r • w) ≤ 1 + η :=
        fun x w hw r hr ↦ by
          have hr_r1 : |r| ≤ r₁ := by
            rw [abs_of_pos hr.1]; exact hr.2.le.trans (hδ_le_r₀.trans hr₀_le)
          have hcr : C * r ^ 2 ≤ η :=
            (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [hr.1]) hr.2.le) hC.le).trans hδ_sq
          exact ⟨expJacobian_nonneg x (r • w),
            by linarith [(abs_sub_le_iff.mp ((hjac_bd x w hw r hr_r1).2.trans hcr)).1]⟩
      let M_vol : ℝ := vol.real univ
      let L1_g : ℝ := ∫ z : M, |g z| ∂vol
      have h_outer_lim : Tendsto
          (fun s : ℝ ↦ 2 * M_vol * L1_g * δ⁻¹ * ρ s δ) (𝓝[>] 0) (𝓝 0) := by
        simpa only [mul_zero] using (hρ.tendsto_at_pos (by omega) hδ_pos).const_mul _
      have h_ev_out : ∀ᶠ s in 𝓝[>] (0 : ℝ), 2 * M_vol * L1_g * δ⁻¹ * ρ s δ ≤ ε / 2 :=
        h_outer_lim.eventually (Iic_mem_nhds (half_pos hε))
      have h_ev_up : ∀ᶠ s in 𝓝[>] (0 : ℝ),
          mollifiedVariation I M (ρ s) g ≤ ENNReal.ofReal (k_d * V + ε) := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one, h_ev_out] with s hs hs_out
        have h_in := (inner_ball_mollified_bounds hd hg_meas hg_int hρ hs hδ_pos
          ((ENNReal.ofReal_le_ofReal hδ_le_r₀).trans hr₀_inj) hJ_bd).2
        have h_in_le : ∫⁻ x : M, ∫⁻ y in ball x δ,
              ENNReal.ofReal (|g x - g y| / dist x y * ((Ioi (0 : ℝ)).indicator (ρ s) (dist x y)))
              ∂vol ∂vol ≤ ENNReal.ofReal (k_d * V + ε / 2) := by
          have h_q_le : ∫⁻ r in Ioo 0 δ,
                ENNReal.ofReal (roundSphereVolume (d - 1) * ρ s r * r ^ (d - 1)) *
                ENNReal.ofReal (r⁻¹ * ∫ x : M, (roundSphereVolume (d - 1))⁻¹ *
                  (let _ := borel (TangentSpace I x)
                   have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
                   ∫ w : sphere (0 : TangentSpace I x) 1,
                     |g (riemannianExp I M x (r • w.1)) - g x|
                     ∂Measure.toSphere (volume : Measure (TangentSpace I x)))
                  ∂riemannianVolume I M) ∂volume ≤
              (∫⁻ r in Ioo 0 δ,
                ENNReal.ofReal (roundSphereVolume (d - 1) * ρ s r * r ^ (d - 1)) ∂volume) *
              ENNReal.ofReal (k_d * V) := by
            have hm_rho : Measurable fun r : ℝ ↦
                ENNReal.ofReal (roundSphereVolume (d - 1) * ((Ioi (0 : ℝ)).indicator (ρ s) r) *
                  r ^ (d - 1)) :=
              ENNReal.measurable_ofReal.comp ((measurable_const.mul
                (measurable_indicator_Ioi_of_antitoneOn (hρ.nonneg s hs) (hρ.antitone s hs))).mul
                (measurable_id.pow_const _))
            have h_rew_ind : ∫⁻ r in Ioo 0 δ,
                  ENNReal.ofReal (roundSphereVolume (d - 1) * ρ s r * r ^ (d - 1)) ∂volume =
                ∫⁻ r in Ioo 0 δ, ENNReal.ofReal (roundSphereVolume (d - 1) *
                  ((Ioi (0 : ℝ)).indicator (ρ s) r) * r ^ (d - 1)) ∂volume :=
              setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by rw [indicator_of_mem hr.1]
            rw [h_rew_ind, ← lintegral_mul_const _ hm_rho]
            refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
            rw [indicator_of_mem hr.1]
            refine mul_le_mul_of_nonneg_left ?_ bot_le
            have hq := expQuotient_le_totalVariation hd hg_int hr.1
            rwa [← hL_eq]
          have h_mass_le : ∫⁻ r in Ioo 0 δ,
                ENNReal.ofReal (roundSphereVolume (d - 1) * ρ s r * r ^ (d - 1)) ∂volume ≤ 1 := by
            have hint_pos := hρ.integrable s hs
            have hnn_pos : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun r : ℝ ↦
                roundSphereVolume (d - 1) * (ρ s r * r ^ (d - 1)) :=
              (ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦
                mul_nonneg hσ_pos.le (mul_nonneg (hρ.nonneg s hs r hr) (pow_nonneg hr.le _))
            have h_eq1 : ∫⁻ r in Ioi (0 : ℝ),
                  ENNReal.ofReal (roundSphereVolume (d - 1) * ρ s r * r ^ (d - 1)) ∂volume = 1 := by
              have hval : ∫ r in Ioi (0 : ℝ),
                    roundSphereVolume (d - 1) * (ρ s r * r ^ (d - 1)) = 1 := by
                rw [integral_const_mul, hρ.integral_eq s hs, mul_inv_cancel₀ hσ_pos.ne']
              rw [← ENNReal.ofReal_one, ← hval,
                ofReal_integral_eq_lintegral_ofReal (hint_pos.const_mul _) hnn_pos]
              refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by rw [mul_assoc]
            rw [← h_eq1]
            exact lintegral_mono_set Ioo_subset_Ioi_self
          calc ∫⁻ x : M, ∫⁻ y in ball x δ,
                ENNReal.ofReal (|g x - g y| / dist x y * ((Ioi (0 : ℝ)).indicator (ρ s) (dist x y)))
                ∂vol ∂vol
              ≤ ENNReal.ofReal (1 + η) * _ := h_in
            _ ≤ ENNReal.ofReal (1 + η) * ((∫⁻ r in Ioo 0 δ,
                  ENNReal.ofReal (roundSphereVolume (d - 1) * ρ s r * r ^ (d - 1)) ∂volume) *
                  ENNReal.ofReal (k_d * V)) := mul_le_mul_of_nonneg_left h_q_le bot_le
            _ ≤ ENNReal.ofReal (1 + η) * (1 * ENNReal.ofReal (k_d * V)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_mass_le bot_le) bot_le
            _ = ENNReal.ofReal ((1 + η) * (k_d * V)) := by
                rw [one_mul, ← ENNReal.ofReal_mul (by linarith)]
            _ ≤ ENNReal.ofReal (k_d * V + ε / 2) :=
                ENNReal.ofReal_le_ofReal (by nlinarith)
        have h_out_le : ∫⁻ x : M, ∫⁻ y in (ball x δ)ᶜ,
              ENNReal.ofReal (|g x - g y| / dist x y * ((Ioi (0 : ℝ)).indicator (ρ s) (dist x y)))
              ∂vol ∂vol ≤ ENNReal.ofReal (ε / 2) := by
          have h_pt : ∀ x : M, ∫⁻ y in (ball x δ)ᶜ,
                ENNReal.ofReal (|g x - g y| / dist x y * ((Ioi (0 : ℝ)).indicator (ρ s) (dist x y)))
                ∂vol ≤
              ENNReal.ofReal (δ⁻¹ * ρ s δ) *
                (ENNReal.ofReal |g x| * vol univ + ∫⁻ y : M, ENNReal.ofReal |g y| ∂vol) := by
            intro x
            have h_mono_in : ∀ y ∈ (ball x δ)ᶜ,
                ENNReal.ofReal (|g x - g y| / dist x y *
                  ((Ioi (0 : ℝ)).indicator (ρ s) (dist x y))) ≤
                ENNReal.ofReal (δ⁻¹ * ρ s δ) * (ENNReal.ofReal |g x| + ENNReal.ofReal |g y|) := by
              intro y hy
              have hδ_le_d : δ ≤ dist x y := by simpa [mem_compl_iff, mem_ball, dist_comm] using hy
              have hd_pos : 0 < dist x y := hδ_pos.trans_le hδ_le_d
              have hρ_le : ρ s (dist x y) ≤ ρ s δ := hρ.antitone s hs hδ_pos hd_pos hδ_le_d
              have hρ_nn : 0 ≤ ρ s δ := hρ.nonneg s hs δ hδ_pos
              rw [indicator_of_mem hd_pos, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
                ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hδ_pos.le) hρ_nn)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hdiv_le : |g x - g y| / dist x y ≤ δ⁻¹ * (|g x| + |g y|) := by
                rw [div_eq_mul_inv, mul_comm _ (dist x y)⁻¹]
                exact mul_le_mul (inv_anti₀ hδ_pos hδ_le_d)
                  (abs_sub _ _)
                  (abs_nonneg _) (inv_nonneg.mpr hδ_pos.le)
              calc |g x - g y| / dist x y * ρ s (dist x y)
                  ≤ (δ⁻¹ * (|g x| + |g y|)) * ρ s δ :=
                    mul_le_mul hdiv_le hρ_le (hρ.nonneg s hs _ hd_pos)
                      (mul_nonneg (inv_nonneg.mpr hδ_pos.le) (by positivity))
                _ = δ⁻¹ * ρ s δ * (|g x| + |g y|) := by ring
            calc ∫⁻ y in (ball x δ)ᶜ, ENNReal.ofReal (|g x - g y| / dist x y *
                  ((Ioi (0 : ℝ)).indicator (ρ s) (dist x y))) ∂vol
                ≤ ∫⁻ y in (ball x δ)ᶜ,
                    ENNReal.ofReal (δ⁻¹ * ρ s δ) * (ENNReal.ofReal |g x| + ENNReal.ofReal |g y|)
                    ∂vol := setLIntegral_mono' Metric.isOpen_ball.measurableSet.compl h_mono_in
              _ ≤ ∫⁻ y : M, ENNReal.ofReal (δ⁻¹ * ρ s δ) *
                    (ENNReal.ofReal |g x| + ENNReal.ofReal |g y|) ∂vol :=
                  setLIntegral_le_lintegral _ _
              _ = ENNReal.ofReal (δ⁻¹ * ρ s δ) *
                    (∫⁻ y : M, ENNReal.ofReal |g x| + ENNReal.ofReal |g y| ∂vol) :=
                  lintegral_const_mul _ (measurable_const.add
                    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hg_meas)))
              _ = ENNReal.ofReal (δ⁻¹ * ρ s δ) *
                    (ENNReal.ofReal |g x| * vol univ + ∫⁻ y : M, ENNReal.ofReal |g y| ∂vol) := by
                  rw [lintegral_add_left measurable_const, lintegral_const]
          have h_outer_sum : ∫⁻ x : M,
                ENNReal.ofReal (δ⁻¹ * ρ s δ) *
                  (ENNReal.ofReal |g x| * vol univ + ∫⁻ y : M, ENNReal.ofReal |g y| ∂vol) ∂vol =
              ENNReal.ofReal (2 * M_vol * L1_g * δ⁻¹ * ρ s δ) := by
            have hga : Measurable (fun x : M ↦ ENNReal.ofReal |g x|) :=
              ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hg_meas)
            have hm_outer : Measurable fun x : M ↦
                ENNReal.ofReal |g x| * vol univ + ∫⁻ y : M, ENNReal.ofReal |g y| ∂vol :=
              (hga.mul measurable_const).add measurable_const
            have hL1_enn : ∫⁻ z : M, ENNReal.ofReal |g z| ∂vol = ENNReal.ofReal L1_g :=
              (ofReal_integral_eq_lintegral_ofReal hg_int.abs
                (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
            have hvol_enn : vol univ = ENNReal.ofReal M_vol := by
              dsimp only [M_vol]
              rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top vol univ)]
            have hL1_nn : 0 ≤ L1_g := integral_nonneg fun _ ↦ abs_nonneg _
            rw [lintegral_const_mul _ hm_outer, lintegral_add_right _ measurable_const,
              lintegral_mul_const _ hga, lintegral_const, hL1_enn, hvol_enn,
              ← ENNReal.ofReal_mul hL1_nn,
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hδ_pos.le)
                (hρ.nonneg s hs δ hδ_pos))]
            congr 1; dsimp only [L1_g]; ring
          calc ∫⁻ x : M, ∫⁻ y in (ball x δ)ᶜ,
                ENNReal.ofReal (|g x - g y| / dist x y * ((Ioi (0 : ℝ)).indicator (ρ s) (dist x y)))
                ∂vol ∂vol
              ≤ ∫⁻ x : M, ENNReal.ofReal (δ⁻¹ * ρ s δ) *
                  (ENNReal.ofReal |g x| * vol univ + ∫⁻ y : M, ENNReal.ofReal |g y| ∂vol) ∂vol :=
                  lintegral_mono h_pt
            _ = ENNReal.ofReal (2 * M_vol * L1_g * δ⁻¹ * ρ s δ) := h_outer_sum
            _ ≤ ENNReal.ofReal (ε / 2) := ENNReal.ofReal_le_ofReal hs_out
        have h_split : mollifiedVariation I M (ρ s) g =
            (∫⁻ x : M, ∫⁻ y in ball x δ,
              ENNReal.ofReal (|g x - g y| / dist x y * ((Ioi (0 : ℝ)).indicator (ρ s) (dist x y)))
              ∂vol ∂vol) +
            (∫⁻ x : M, ∫⁻ y in (ball x δ)ᶜ,
              ENNReal.ofReal (|g x - g y| / dist x y * ((Ioi (0 : ℝ)).indicator (ρ s) (dist x y)))
              ∂vol ∂vol) := by
          rw [mollifiedVariation_def]
          have h_inner_split : ∀ x : M,
              (∫⁻ y : M, ENNReal.ofReal (|g x - g y| / (Manifold.riemannianEDist I x y).toReal *
                  ρ s (Manifold.riemannianEDist I x y).toReal) ∂vol) =
              (∫⁻ y in ball x δ, ENNReal.ofReal (|g x - g y| / dist x y *
                  ((Ioi (0 : ℝ)).indicator (ρ s) (dist x y))) ∂vol) +
              (∫⁻ y in (ball x δ)ᶜ, ENNReal.ofReal (|g x - g y| / dist x y *
                  ((Ioi (0 : ℝ)).indicator (ρ s) (dist x y))) ∂vol) := fun x ↦ by
            simp_rw [h_dist_rew s x]
            exact (lintegral_add_compl _ isOpen_ball.measurableSet).symm
          have h_ker_meas : Measurable fun p : M × M ↦ ENNReal.ofReal
              (|g p.1 - g p.2| / dist p.1 p.2 * ((Ioi (0 : ℝ)).indicator (ρ s) (dist p.1 p.2))) :=
            ENNReal.measurable_ofReal.comp
              (((continuous_abs.measurable.comp
                  ((hg_meas.comp measurable_fst).sub (hg_meas.comp measurable_snd))).div
                  (continuous_fst.dist continuous_snd).measurable).mul
                ((measurable_indicator_Ioi_of_antitoneOn (hρ.nonneg s hs) (hρ.antitone s hs)).comp
                  (continuous_fst.dist continuous_snd).measurable))
          have h_meas1 : Measurable fun x : M ↦ ∫⁻ y in ball x δ,
              ENNReal.ofReal (|g x - g y| / dist x y *
                ((Ioi (0 : ℝ)).indicator (ρ s) (dist x y))) ∂vol := by
            have hjoint : Measurable fun p : M × M ↦
                if dist p.1 p.2 < δ then
                  ENNReal.ofReal (|g p.1 - g p.2| / dist p.1 p.2 *
                    ((Ioi (0 : ℝ)).indicator (ρ s) (dist p.1 p.2)))
                else 0 :=
              Measurable.ite
                (measurableSet_lt (continuous_fst.dist continuous_snd).measurable
                  (measurable_const (a := δ)))
                h_ker_meas (measurable_const (a := (0 : ℝ≥0∞)))
            have h_rew : (fun x : M ↦ ∫⁻ y in ball x δ,
                  ENNReal.ofReal (|g x - g y| / dist x y *
                    ((Ioi (0 : ℝ)).indicator (ρ s) (dist x y))) ∂vol) =
                (fun x : M ↦ ∫⁻ y : M,
                  (if dist x y < δ then
                    ENNReal.ofReal (|g x - g y| / dist x y *
                      ((Ioi (0 : ℝ)).indicator (ρ s) (dist x y)))
                  else 0) ∂vol) := funext fun x ↦ by
              rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
              refine lintegral_congr fun y ↦ ?_
              by_cases hy : y ∈ ball x δ
              · have hy' : dist x y < δ := by simpa [mem_ball, dist_comm] using hy
                simp only [indicator_of_mem hy, hy', ↓reduceIte]
              · have hy' : ¬ dist x y < δ := by simpa [mem_ball, dist_comm] using hy
                simp only [indicator_of_notMem hy, hy', ↓reduceIte]
            rw [h_rew]
            exact hjoint.lintegral_prod_right'
          change ∫⁻ x : M, ∫⁻ y : M, ENNReal.ofReal (|g x - g y| /
              (Manifold.riemannianEDist I x y).toReal * ρ s (Manifold.riemannianEDist I x y).toReal)
              ∂vol ∂vol = _
          simp_rw [h_inner_split]
          exact lintegral_add_left h_meas1 _
        rw [h_split]
        calc _ ≤ ENNReal.ofReal (k_d * V + ε / 2) + ENNReal.ofReal (ε / 2) :=
              add_le_add h_in_le h_out_le
          _ = ENNReal.ofReal (k_d * V + ε) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
      exact limsup_le_of_le (hf := by isBoundedDefault) h_ev_up
    have h_lt_top : limsup (fun s : ℝ ↦ mollifiedVariation I M (ρ s) g) (𝓝[>] 0) < ⊤ :=
      (h_eps 1 zero_lt_one).trans_lt ENNReal.ofReal_lt_top
    rw [← ENNReal.ofReal_toReal h_lt_top.ne]
    refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h_eps (ε / 2) (half_pos hε))
    rw [ENNReal.toReal_ofReal (by positivity)] at h1
    linarith
  exact tendsto_of_le_liminf_of_limsup_le h_liminf h_limsup

end MordhorstKreuml

section SphereWitness
open scoped EuclideanSpace

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact in
/-- Concrete Kreuml--Mordhorst realization on the round unit `2`-sphere `S²` for the height
function `q ↦ q₀` and truncated indicator mollifier `indicatorRadialMollifier 2`. -/
theorem mordhorst_kreuml_sphereTwo_witness :
    let S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let f : S2 → ℝ := fun q ↦ (q : EuclideanSpace ℝ (Fin 3)) 0
    0 < totalVariation (𝓡 2) S2 f ∧ totalVariation (𝓡 2) S2 f < ⊤ ∧
      Tendsto (fun s : ℝ ↦ mollifiedVariation (𝓡 2) S2 (indicatorRadialMollifier 2 s) f)
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal (2 / Real.pi) * totalVariation (𝓡 2) S2 f)) := by
  intro S2 f
  have _ : NeZero 2 := ⟨by omega⟩
  have _ : ConnectedSpace S2 := connectedSpace_sphere 2
  have _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : S2 ↦ TangentSpace (𝓡 2) x) := inferInstance
  have hf_eq : f = fun q : S2 ↦
      inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) (q : EuclideanSpace ℝ (Fin 3)) := funext fun q ↦ by
    simp [f, EuclideanSpace.inner_single_left]
  have hmem : MemBV (𝓡 2) S2 f := by rw [hf_eq]; exact memBV_height_sphere_two
  have hpos : 0 < totalVariation (𝓡 2) S2 f := by
    rw [hf_eq]; exact zero_lt_totalVariation_height_sphere_two
  have hrad : IsRadialMollifier (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))
      (indicatorRadialMollifier 2) := by
    rw [finrank_euclideanSpace_fin]; exact isRadialMollifier_indicatorRadialMollifier 2
  have hlim := tendsto_mordhorst_kreuml (I := 𝓡 2) (M := S2) (by simp) hmem.integrable hrad
  simp only [finrank_euclideanSpace_fin, sphereVolumeRatio_two] at hlim
  exact ⟨hpos, hmem.totalVariation_lt_top, hlim⟩

end SphereWitness

end RiemannianBV
