module

public import PaperLib.Geometry.Riemannian.GeodesicConvex.GeodesicFlow
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

import PaperLib.Geometry.Riemannian.HessianComparison
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Geometry.Manifold.Riemannian.Curve.Speed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Extension
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Length
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.Hessian.NormSq
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Regularity
import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Whitehead's Convexity Radius Theorem and Radial Distance Monotonicity

This module proves Whitehead's theorem on the positivity of the geodesic convexity radius
`convexityRadius`, establishes Cheeger–Gromoll's uniform radial monotonicity lemma on compact sets,
and proves stability of `IsLocallyGeodesicConvex` under strong convexity, closures, and sublevel
sets of geodesically convex functions:

1. **Joint strict Hessian positivity of squared distance near the diagonal**:
   for every `p₀ : M` there exist open neighborhoods `W₁, W₂ ∋ p₀` such that on `W₁ × W₂`,
   `q ↦ ‖Φ(p, q)‖²` has Riemannian Hessian `≥ ‖v‖²`.
2. **Whitehead's theorem & Cheeger–Gromoll radial monotonicity**:
   * `convexityRadius_pos`, `normalRadius_pos`, `exists_pos_lt_convexityRadius_and_le`.
   * `exists_pos_forall_strictMonoOn_dist_of_isCompact`: uniform radius `ε_A > 0` on any compact
     `A ⊆ M` along which nonconstant geodesics in `B_M(p, r)` with nonnegative initial radial
     angle have strictly increasing distance from `p`.
3. **Closure, intersection, and sublevel-set stability** of `IsLocallyGeodesicConvex`.

## Main declarations

* `GeodesicConvex.hasDerivAt_deriv_comp_geodesic_open`
* `GeodesicConvex.convexityRadius_pos`,
  `GeodesicConvex.normalRadius_pos`,
  `GeodesicConvex.exists_pos_lt_convexityRadius_and_le`,
  `GeodesicConvex.exists_pos_forall_strictMonoOn_dist_of_isCompact`
* `GeodesicConvex.IsStronglyGeodesicConvex.isLocallyGeodesicConvex`,
  `GeodesicConvex.IsLocallyGeodesicConvex.closure`,
  `GeodesicConvex.IsGeodesicConvexFun.isLocallyGeodesicConvex_sublevel`,
  `GeodesicConvex.isLocallyGeodesicConvex_iInter_sublevel`
-/

@[expose] public section

open Bundle CovariantDerivative Filter Function Manifold Metric Set TauCeti.Manifold Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

noncomputable section

namespace GeodesicConvex

/-! ### 1. Joint strict Hessian positivity and Whitehead's convexity radius -/

section Whitehead

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] in
/-- First and second derivatives of `f ∘ γ` along a geodesic `γ` on an open parameter set `s`. -/
theorem hasDerivAt_deriv_comp_geodesic_open {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ) 2 f U) {γ : ℝ → M} {s : Set ℝ} (hs : IsOpen s)
    (hγ : IsGeodesicCurveOn I γ s) {t : ℝ} (ht : t ∈ s) (hγU : ∀ r ∈ s, γ r ∈ U) :
    HasDerivAt (f ∘ γ) (⟪mgradient I f (γ t), curveVelocity I γ t⟫_ℝ) t ∧
      HasDerivAt (deriv (f ∘ γ))
        (hessian I f (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) t := by
  have hγ_open := (isGeodesicCurveOn_iff_of_isOpen hs).mp hγ
  have hγ2 : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s := hγ_open.1
  have hacc : ∀ r ∈ s, acceleration (leviCivitaConnection I M) γ r = 0 := hγ_open.2
  have hfirst : ∀ r ∈ s,
      HasDerivAt (f ∘ γ) (⟪mgradient I f (γ r), curveVelocity I γ r⟫_ℝ) r := fun r hr ↦ by
    have hfr : MDifferentiableAt I 𝓘(ℝ) f (γ r) :=
      (hf.contMDiffAt (hU.mem_nhds (hγU r hr))).mdifferentiableAt (by norm_num)
    have hγr : MDifferentiableAt 𝓘(ℝ, ℝ) I γ r :=
      (hγ2.contMDiffAt (hs.mem_nhds hr)).mdifferentiableAt (by norm_num)
    have h1 := hasDerivAt_comp_curve hfr (hasMFDerivAt_curveVelocity hγr)
    rwa [← inner_mgradient (curveVelocity I γ r)] at h1
  refine ⟨hfirst t ht, ?_⟩
  have hgrad_diff : ContMDiffAt I I.tangent 1
      (fun x ↦ (⟨x, mgradient I f x⟩ : TangentBundle I M)) (γ t) := by
    have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
    simpa only [one_add_one_eq_two] using
      contMDiffAt_mgradient (I := I) (n := 1)
        (by simpa only [one_add_one_eq_two] using hf.contMDiffAt (hU.mem_nhds (hγU t ht)))
  have hγt_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
    (hγ2.contMDiffAt (hs.mem_nhds ht)).mdifferentiableAt (by norm_num)
  have hgrad_sec : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) γ (fun r ↦ mgradient I f (γ r)) (γ t)) t := by
    have hcomp : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
        (fun r ↦ (⟨γ r, mgradient I f (γ r)⟩ : TangentBundle I M)) t :=
      (hgrad_diff.mdifferentiableAt one_ne_zero).comp t hγt_diff
    exact differentiableAt_sectionCoord γ (fun r ↦ mgradient I f (γ r)) hcomp
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hvel_sec : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (curveVelocity I γ) (γ t)) t :=
    differentiableAt_sectionCoord_curveVelocity (I := I) (E := E) (γ := γ) hγ2 hs ht
  have hmetric := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)
    ).hasDerivAt_inner_alongCurve hγt_diff hgrad_sec hvel_sec
  have hpull : alongCurve (leviCivitaConnection I M) γ (fun r ↦ mgradient I f (γ r)) t =
      leviCivitaConnection I M (mgradient I f) (γ t) (curveVelocity I γ t) :=
    alongCurve_pullback (leviCivitaConnection I M) γ (mgradient I f)
      (hasMFDerivAt_curveVelocity hγt_diff) (hgrad_diff.mdifferentiableAt one_ne_zero)
  have hacc_t : alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t = 0 := by
    rw [← acceleration_def]
    exact hacc t ht
  rw [hpull, hacc_t, inner_zero_right, add_zero, ← hessian_def] at hmetric
  exact hmetric.congr_of_eventuallyEq (Filter.eventually_of_mem (hs.mem_nhds ht) fun r hr ↦
    (hfirst r hr).deriv)

omit [I.Boundaryless] in
/-- Local equality of `hessian` for two `C²` functions agreeing on a neighborhood of `q`. -/
private theorem hessian_congr_nhds {f g : M → ℝ} {q : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f q) (hg : ContMDiffAt I 𝓘(ℝ) 2 g q)
    (hfg : f =ᶠ[𝓝 q] g) (v w : TangentSpace I q) :
    hessian I f q v w = hessian I g q v w := by
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hGf : MDiffAt (T% (mgradient I f)) q :=
    (contMDiffAt_mgradient (n := 1)
      (by simpa only [one_add_one_eq_two] using hf)).mdifferentiableAt one_ne_zero
  have hGg : MDiffAt (T% (mgradient I g)) q :=
    (contMDiffAt_mgradient (n := 1)
      (by simpa only [one_add_one_eq_two] using hg)).mdifferentiableAt one_ne_zero
  have hgrad_ev : mgradient I f =ᶠ[𝓝 q] mgradient I g := by
    filter_upwards [hfg.eventuallyEq_nhds] with x hx
    refine @ext_inner_right ℝ (TangentSpace I x) _ _ _ _ _ fun u ↦ ?_
    rw [inner_mgradient, inner_mgradient, hx.mvfderiv_eq]
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hGf hGg Filter.univ_mem hgrad_ev
  rw [hessian_def, hessian_def, hcov]

omit [I.Boundaryless] in
/-- On `M × M` with the product Riemannian metric, the Hessian of a `C²` function `F : M × M → ℝ`
at `(p, q)` along vertical vectors `(0, v)` equals the Hessian of `y ↦ F (p, y)` at `q` along
`v`. -/
private theorem hessian_prod_snd_diag {F : M × M → ℝ} {p q : M}
    (hF : ContMDiffAt (I.prod I) 𝓘(ℝ) 2 F (p, q)) (v : TangentSpace I q) :
    hessian (I.prod I) F (p, q)
      ((tangentSpaceProdEquiv (I := I) (J := I) (p, q)).symm (0, v))
      ((tangentSpaceProdEquiv (I := I) (J := I) (p, q)).symm (0, v)) =
      hessian I (fun y ↦ F (p, y)) q v v := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (I.prod I) 2 (M × M) := inferInstance
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle (I.prod I) 1 (E × E)
      (fun x : M × M ↦ TangentSpace (I.prod I) x) := inferInstance
  obtain ⟨W, hW_sm, hWq⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hW_c1 : ContMDiffAt I I.tangent 1 (T% W) q := (hW_sm q).of_le (by simp)
  have hW_diff : MDiffAt (T% W) q := hW_c1.mdifferentiableAt one_ne_zero
  let Z : (x : M) → TangentSpace I x := fun _ ↦ 0
  have hZ_c1 : ContMDiffAt I I.tangent 1 (T% Z) p :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace I : M → Type _) (n := 1)).contMDiffAt
  have hZ_diff : MDiffAt (T% Z) p := hZ_c1.mdifferentiableAt one_ne_zero
  let Wp := prodVectorField Z W
  have hWp_c1 : ContMDiffAt (I.prod I) (I.prod I).tangent 1 (T% Wp) (p, q) :=
    contMDiffAt_prodVectorField hZ_c1 hW_c1
  have hWp_diff : MDiffAt (T% Wp) (p, q) := hWp_c1.mdifferentiableAt one_ne_zero
  have hWp_at : Wp (p, q) = (tangentSpaceProdEquiv (p, q)).symm (0, v) := by
    apply (tangentSpaceProdEquiv (p, q)).injective
    rw [tangentSpaceProdEquiv_prodVectorField, ContinuousLinearEquiv.apply_symm_apply]
    simp [Z, hWq]
  let ι : M → M × M := fun y ↦ (p, y)
  have hι_at : ∀ y : M, HasMFDerivAt I (I.prod I) ι y
      ((0 : TangentSpace I y →L[ℝ] TangentSpace I p).prod (ContinuousLinearMap.id ℝ _)) :=
    fun y ↦ (hasMFDerivAt_const p y).prodMk (hasMFDerivAt_id y)
  have hι_vec : ∀ (y : M) (u : TangentSpace I y),
      mfderiv I (I.prod I) ι y u = (tangentSpaceProdEquiv (p, y)).symm (0, u) := fun y u ↦ by
    rw [(hι_at y).mfderiv, tangentSpaceProdEquiv_symm_apply]; rfl
  have hFp_c2 : ContMDiffAt I 𝓘(ℝ) 2 (F ∘ ι) q :=
    hF.comp q (contMDiffAt_const.prodMk contMDiffAt_id)
  have hsub_prod := hessian_apply_eq_mvfderiv_sub (I := I.prod I) (p, q) hF Wp Wp hWp_diff
  have hsub_M := hessian_apply_eq_mvfderiv_sub (I := I) q hFp_c2 W W hW_diff
  rw [hWq] at hsub_M
  have hcov_eq : (leviCivitaConnection (I.prod I) (M × M)) Wp (p, q) (Wp (p, q)) =
      mfderiv I (I.prod I) ι q ((leviCivitaConnection I M) W q (W q)) := by
    rw [hι_vec q]
    apply (tangentSpaceProdEquiv (p, q)).injective
    rw [leviCivitaConnection_prodVectorField hZ_diff hW_diff,
      tangentSpaceProdEquiv_prodVectorField, ContinuousLinearEquiv.apply_symm_apply]
    have hzero := ((leviCivitaConnection I M).isCovariantDerivativeOn (s := univ)).zero
      (mem_univ p)
    change ((leviCivitaConnection I M) 0 p 0, _) = (0, _)
    rw [hzero, zero_apply]
  have hterm2 : mvfderiv (I.prod I) F (p, q)
      ((leviCivitaConnection (I.prod I) (M × M)) Wp (p, q) (Wp (p, q))) =
      mvfderiv I (F ∘ ι) q ((leviCivitaConnection I M) W q v) := by
    rw [hcov_eq, hWq]
    exact (mfderiv_comp_apply q (hF.mdifferentiableAt two_ne_zero)
      (hι_at q).mdifferentiableAt ((leviCivitaConnection I M) W q v)).symm
  have hF_ev : ∀ᶠ z in 𝓝 (p, q), MDifferentiableAt (I.prod I) 𝓘(ℝ) F z := by
    have hopen := TauCeti.isOpen_setOfPred_contMDiffAt (I := I.prod I) (I' := 𝓘(ℝ)) (n := 2)
      (f := F) (by simp)
    filter_upwards [hopen.mem_nhds hF] with z hz
    exact hz.mdifferentiableAt two_ne_zero
  have hdg_ev : (fun z ↦ mvfderiv (I.prod I) F z (Wp z)) ∘ ι =ᶠ[𝓝 q]
      fun y ↦ mvfderiv I (F ∘ ι) y (W y) := by
    filter_upwards [(hι_at q).continuousAt.preimage_mem_nhds hF_ev] with y hy
    have hWy : Wp (p, y) = mfderiv I (I.prod I) ι y (W y) := by
      rw [hι_vec y]
      apply (tangentSpaceProdEquiv (p, y)).injective
      rw [tangentSpaceProdEquiv_prodVectorField, ContinuousLinearEquiv.apply_symm_apply]
    change mfderiv (I.prod I) 𝓘(ℝ) F (p, y) (Wp (p, y)) =
      mfderiv I 𝓘(ℝ) (F ∘ ι) y (W y)
    rw [hWy, mfderiv_comp_apply y hy (hι_at y).mdifferentiableAt (W y)]
  have hdg_mdiff : MDifferentiableAt (I.prod I) 𝓘(ℝ)
      (fun z ↦ mvfderiv (I.prod I) F z (Wp z)) (p, q) := by
    have hmvf := (hF.contMDiffAt_mvfderiv_apply (m := 1) (by norm_num)).comp (p, q) hWp_c1
    exact hmvf.mdifferentiableAt one_ne_zero
  have hterm1 : mvfderiv (I.prod I) (fun z ↦ mvfderiv (I.prod I) F z (Wp z))
      (p, q) (Wp (p, q)) = mvfderiv I (fun y ↦ mvfderiv I (F ∘ ι) y (W y)) q v := by
    rw [← hdg_ev.mvfderiv_eq, hWp_at, ← hι_vec q v]
    exact (mfderiv_comp_apply q hdg_mdiff (hι_at q).mdifferentiableAt v).symm
  have hFι_eq : F ∘ ι = fun y ↦ F (p, y) := rfl
  rw [← hFι_eq, ← hWp_at, hsub_prod, hsub_M, hterm1, hterm2]

/-- **Joint strict positivity of the vertical Hessian of `‖Φ(p, ·)‖²` near `(p₀, p₀)`**:
around any `p₀ : M` there exist open neighborhoods `W₁, W₂` of `p₀` with `W₁ ×ˢ W₂ ⊆
geodesicLogDomainPair I M` such that for all `p ∈ W₁`, `q ∈ W₂`, and `v : TangentSpace I q`,
`‖v‖ ^ 2 ≤ hessian I (fun y ↦ ‖(bundleLog I M (p, y)).2‖ ^ 2) q v v`. -/
private theorem exists_open_prod_hessian_norm_sq_bundleLog_ge (p₀ : M) :
    ∃ W₁ W₂ : Set M, IsOpen W₁ ∧ IsOpen W₂ ∧ p₀ ∈ W₁ ∧ p₀ ∈ W₂ ∧
      W₁ ×ˢ W₂ ⊆ (geodesicLogDomainPair I M : Set (M × M)) ∧
      ∀ p ∈ W₁, ∀ q ∈ W₂, ∀ v : TangentSpace I q,
        ‖v‖ ^ 2 ≤ hessian I (fun y ↦ ‖(bundleLog I M (p, y)).2‖ ^ 2) q v v := by
  let Vpair : Set (M × M) := (geodesicLogDomainPair I M : Set (M × M))
  have hVopen : IsOpen Vpair := (geodesicLogDomainPair I M).isOpen
  have hp₀V : (p₀, p₀) ∈ Vpair := self_mem_geodesicLogDomainPair p₀
  let F : M × M → ℝ := fun pq ↦ ‖(bundleLog I M pq).2‖ ^ 2
  have hFsmooth : ContMDiffOn (I.prod I) 𝓘(ℝ) ∞ F Vpair := contMDiffOn_norm_sq_bundleLog
  let e := trivializationAt E (TangentSpace I) p₀
  have hp₀e : p₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p₀
  let ρ₀ := geodesicNormalRadius I M p₀
  have hN₀ : IsNormalDomain I M p₀ (Metric.ball 0 ρ₀) := isNormalDomain_ball_geodesicNormalRadius p₀
  have hev_p₀ : (fun y ↦ F (p₀, y)) =ᶠ[𝓝 p₀]
      fun y ↦ ‖riemannianLog I M p₀ (Metric.ball 0 ρ₀) y‖ ^ 2 := by
    have hVslice : {y : M | (p₀, y) ∈ Vpair} ∈ 𝓝 p₀ :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hVopen.mem_nhds hp₀V)
    filter_upwards [hN₀.isOpen_image.mem_nhds hN₀.self_mem_image, hVslice] with y hy _
    obtain ⟨w, hw, rfl⟩ := hy
    have hz : (⟨p₀, w⟩ : TangentBundle I M) ∈ geodesicExpDomainBundle I M :=
      mem_ball_zero_iff.mp hw
    have hb : bundleLog I M (p₀, riemannianExp I M p₀ w) = ⟨p₀, w⟩ :=
      bundleLog_bundleProdExp (I := I) (M := M) hz
    dsimp only [F]
    rw [hb, hN₀.riemannianLog_riemannianExp hw]
  have hhess_p₀ : ∀ v : TangentSpace I p₀,
      hessian I (fun y ↦ F (p₀, y)) p₀ v v = 2 * ‖v‖ ^ 2 := fun v ↦ by
    have hF_c2 : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ F (p₀, y)) p₀ := by
      have hp : ContMDiffAt I (I.prod I) ∞ (fun y ↦ (p₀, y)) p₀ :=
        contMDiffAt_const.prodMk contMDiffAt_id
      exact ((hFsmooth.contMDiffAt (hVopen.mem_nhds hp₀V)).comp p₀ hp).of_le (by simp)
    have hlog_c2 : ContMDiffAt I 𝓘(ℝ, TangentSpace I p₀) 2
        (riemannianLog I M p₀ (Metric.ball 0 ρ₀)) p₀ :=
      (hN₀.contMDiffOn_riemannianLog.contMDiffAt hN₀.image_mem_nhds).of_le (by simp)
    have hG_c2 : ContMDiffAt I 𝓘(ℝ) 2
        (fun y ↦ ‖riemannianLog I M p₀ (Metric.ball 0 ρ₀) y‖ ^ 2) p₀ :=
      (contDiff_norm_sq ℝ).contDiffAt.contMDiffAt.comp p₀ hlog_c2
    have hmvf : mvfderiv I (riemannianLog I M p₀ (Metric.ball 0 ρ₀)) p₀ v = v := by
      have hcomp := hN₀.mfderiv_riemannianLog_comp_mfderiv_riemannianExp hN₀.zero_mem
      rw [riemannianExp_zero, mfderiv_riemannianExp_zero] at hcomp
      exact DFunLike.congr_fun hcomp v
    rw [hessian_congr_nhds hF_c2 hG_c2 hev_p₀ v v,
      hessian_norm_sq_comp_of_eq_zero hlog_c2 hN₀.riemannianLog_self v v, hmvf,
      real_inner_self_eq_norm_sq]
  let DomPQ : Set (M × M) := Vpair ∩ (univ ×ˢ e.baseSet)
  have hDomPQ_open : IsOpen DomPQ := hVopen.inter (isOpen_univ.prod e.open_baseSet)
  have hp₀Dom : (p₀, p₀) ∈ DomPQ := ⟨hp₀V, trivial, hp₀e⟩
  let Hfun : (M × M) × E → ℝ := fun z ↦
    hessian I (fun y ↦ F (z.1.1, y)) z.1.2 (e.symmL ℝ z.1.2 z.2) (e.symmL ℝ z.1.2 z.2) -
      ‖e.symmL ℝ z.1.2 z.2‖ ^ 2
  have hH_cont : ContinuousOn Hfun (DomPQ ×ˢ (univ : Set E)) := by
    rintro ⟨⟨p, q⟩, u⟩ ⟨⟨hpqV, _, hqe⟩, _⟩
    have hsecM : ContMDiffAt ((I.prod I).prod 𝓘(ℝ, E)) I.tangent 0
        (fun z : (M × M) × E ↦ TotalSpace.mk' E z.1.2 (e.symmL ℝ z.1.2 z.2)) ((p, q), u) := by
      have hq_map : ContMDiffAt ((I.prod I).prod 𝓘(ℝ, E)) I ∞ (fun z ↦ z.1.2) ((p, q), u) :=
        contMDiffAt_snd.comp ((p, q), u) contMDiffAt_fst
      have hu_map : ContMDiffAt ((I.prod I).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ Prod.snd ((p, q), u) :=
        contMDiffAt_snd
      have hsec' : ContMDiffAt ((I.prod I).prod 𝓘(ℝ, E)) I.tangent ∞
          (fun z : (M × M) × E ↦ TotalSpace.mk' E z.1.2 (e.symmL ℝ z.1.2 z.2)) ((p, q), u) := by
        rw [contMDiffAt_totalSpace_iff]
        refine ⟨hq_map, ?_⟩
        let tr := trivializationAt E (TangentSpace I) q
        have htr : q ∈ tr.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) q
        have hnhds : e.baseSet ∩ tr.baseSet ∈ 𝓝 q :=
          (e.open_baseSet.inter tr.open_baseSet).mem_nhds ⟨hqe, htr⟩
        have hnhds_z : (fun z : (M × M) × E ↦ z.1.2) ⁻¹' (e.baseSet ∩ tr.baseSet) ∈
            𝓝 ((p, q), u) :=
          hq_map.continuousAt.preimage_mem_nhds hnhds
        have hclm : ContMDiffAt ((I.prod I).prod 𝓘(ℝ, E)) 𝓘(ℝ, E →L[ℝ] E) ∞
            (fun z : (M × M) × E ↦ tr.continuousLinearMapAt ℝ z.1.2 ∘L e.symmL ℝ z.1.2)
            ((p, q), u) := by
          have htrans := contMDiffOn_coordChangeL (n := ∞) (IB := I) (F := E)
            (E := TangentSpace I) e tr
          have hc := (htrans.contMDiffAt hnhds).comp ((p, q), u) hq_map
          refine hc.congr_of_eventuallyEq ?_
          filter_upwards [hnhds_z] with z hz
          ext w
          simp [Trivialization.coordChangeL_apply e tr hz,
            Trivialization.continuousLinearMapAt_apply, Trivialization.symmL_apply, hz.1, hz.2]
        exact (hclm.clm_apply hu_map).congr_of_eventuallyEq (by
          filter_upwards [hnhds_z] with z hz
          simp only [ContinuousLinearMap.comp_apply, tr,
            Trivialization.continuousLinearMapAt_apply]
          exact (congrFun (tr.coe_linearMapAt_of_mem hz.2) _).symm)
      exact hsec'.of_le (by simp)
    have hp_map : ContMDiffAt ((I.prod I).prod 𝓘(ℝ, E)) I 0 (fun z ↦ z.1.1) ((p, q), u) :=
      contMDiffAt_fst.comp ((p, q), u) contMDiffAt_fst
    have hsec0 : ContMDiffAt ((I.prod I).prod 𝓘(ℝ, E)) I.tangent 0
        (fun z : (M × M) × E ↦
          TotalSpace.mk' E z.1.1 (0 : TangentSpace I z.1.1)) ((p, q), u) :=
      ((Bundle.contMDiff_zeroSection ℝ (TangentSpace I : M → Type _) (n := 0)).contMDiffAt).comp
        ((p, q), u) hp_map
    have hsecProd : ContMDiffAt ((I.prod I).prod 𝓘(ℝ, E)) (I.prod I).tangent 0
        (fun z : (M × M) × E ↦
          TotalSpace.mk' (E × E) z.1
            ((tangentSpaceProdEquiv (I := I) (J := I) z.1).symm
              (0, e.symmL ℝ z.1.2 z.2))) ((p, q), u) := by
      have hpair := hsec0.prodMk hsecM
      refine ((contMDiff_equivTangentBundleProd_symm (I := I) (M := M) (I' := I) (M' := M)
        (n := 0) (⟨p, (0 : TangentSpace I p)⟩, ⟨q, e.symmL ℝ q u⟩)).comp ((p, q), u)
        hpair).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
      refine TotalSpace.ext (by simp [equivTangentBundleProd_symm_apply_proj]) ?_
      simp [tangentSpaceProdEquiv_symm_apply, equivTangentBundleProd_symm_apply_snd]
      rfl
    have hH1 : ContMDiffAt ((I.prod I).prod 𝓘(ℝ, E)) 𝓘(ℝ) 0
        (fun z : (M × M) × E ↦
          hessian (I.prod I) F z.1
            ((tangentSpaceProdEquiv (I := I) (J := I) z.1).symm (0, e.symmL ℝ z.1.2 z.2))
            ((tangentSpaceProdEquiv (I := I) (J := I) z.1).symm (0, e.symmL ℝ z.1.2 z.2)))
        ((p, q), u) :=
      contMDiffAt_hessian_pair (I := I.prod I) (n := 0) (m := ∞) (k := ∞) (by simp) (by simp)
        hVopen (hFsmooth.of_le (by simp)) hpqV hsecProd hsecProd
    have hnorm_cont : ContinuousAt
        (fun z : (M × M) × E ↦ ‖e.symmL ℝ z.1.2 z.2‖ ^ 2) ((p, q), u) := by
      have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
        (V := fun x : M ↦ TangentSpace I x)
      have hn : ContinuousAt
          (fun z : (M × M) × E ↦ ‖e.symmL ℝ z.1.2 z.2‖) ((p, q), u) :=
        (TauCeti.continuous_norm_bundle E (TangentSpace I)).continuousAt.comp
          hsecM.continuousAt
      exact hn.pow 2
    have hsub_cont : ContinuousAt
        (fun z : (M × M) × E ↦
          hessian (I.prod I) F z.1
              ((tangentSpaceProdEquiv (I := I) (J := I) z.1).symm (0, e.symmL ℝ z.1.2 z.2))
              ((tangentSpaceProdEquiv (I := I) (J := I) z.1).symm (0, e.symmL ℝ z.1.2 z.2)) -
            ‖e.symmL ℝ z.1.2 z.2‖ ^ 2) ((p, q), u) :=
      hH1.continuousAt.sub hnorm_cont
    refine (hsub_cont.congr ?_).continuousWithinAt
    filter_upwards [((contMDiffAt_fst : ContMDiffAt ((I.prod I).prod 𝓘(ℝ, E)) (I.prod I) ∞
      Prod.fst ((p, q), u)).continuousAt).preimage_mem_nhds (hVopen.mem_nhds hpqV)] with z hz
    have hFz : ContMDiffAt (I.prod I) 𝓘(ℝ) 2 F z.1 :=
      (hFsmooth.contMDiffAt (hVopen.mem_nhds hz)).of_le (by simp)
    dsimp only [Hfun]
    rw [hessian_prod_snd_diag hFz]
  have hH_pos : ∀ u ∈ Metric.sphere (0 : E) 1, 0 < Hfun ((p₀, p₀), u) := fun u hu ↦ by
    dsimp only [Hfun]
    rw [hhess_p₀]
    have hne : e.symmL ℝ p₀ u ≠ 0 := by
      intro h0
      have h1 := congrArg (e.continuousLinearMapAt ℝ p₀) h0
      rw [map_zero, e.continuousLinearMapAt_symmL hp₀e] at h1
      have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
      rw [h1, norm_zero] at hu1
      norm_num at hu1
    have hpos : 0 < ‖e.symmL ℝ p₀ u‖ := norm_pos_iff.mpr hne
    nlinarith
  have hopen_pos : IsOpen ((DomPQ ×ˢ (univ : Set E)) ∩ Hfun ⁻¹' Ioi 0) :=
    hH_cont.isOpen_inter_preimage (hDomPQ_open.prod isOpen_univ) isOpen_Ioi
  obtain ⟨U_pq, U_u, hUpq_open, _, hp₀Upq, hSUu, hUU⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (p₀, p₀))) (isCompact_sphere (0 : E) 1) hopen_pos (by
      rintro ⟨pq, u⟩ ⟨hpq, hu⟩
      rw [mem_singleton_iff] at hpq
      subst hpq
      exact ⟨⟨hp₀Dom, mem_univ u⟩, hH_pos u hu⟩)
  have hnhds_pq : U_pq ∩ DomPQ ∈ 𝓝 (p₀, p₀) :=
    (hUpq_open.inter hDomPQ_open).mem_nhds ⟨hp₀Upq (mem_singleton _), hp₀Dom⟩
  obtain ⟨W₁', hW₁'_nhds, W₂', hW₂'_nhds, hWprod⟩ := mem_nhds_prod_iff.mp hnhds_pq
  obtain ⟨W₁, hW₁_sub, hW₁_open, hp₀W₁⟩ := _root_.mem_nhds_iff.mp hW₁'_nhds
  obtain ⟨W₂, hW₂_sub, hW₂_open, hp₀W₂⟩ := _root_.mem_nhds_iff.mp hW₂'_nhds
  refine ⟨W₁, W₂, hW₁_open, hW₂_open, hp₀W₁, hp₀W₂, fun pq hpq ↦ ?_, fun p hp q hq v ↦ ?_⟩
  · exact (hWprod (mk_mem_prod (hW₁_sub hpq.1) (hW₂_sub hpq.2))).2.1
  · rcases eq_or_ne v 0 with rfl | hv
    · simp [hessian_def]
    · have hpq_in := hWprod (mk_mem_prod (hW₁_sub hp) (hW₂_sub hq))
      have hqe : q ∈ e.baseSet := hpq_in.2.2.2
      let u : E := e.continuousLinearMapAt ℝ q v
      have hu_ne : u ≠ 0 := by
        intro h0
        have h1 := congrArg (e.symmL ℝ q) h0
        rw [map_zero, e.symmL_continuousLinearMapAt hqe] at h1
        exact hv h1
      have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
      let u0 : E := ‖u‖⁻¹ • u
      have hu0 : u0 ∈ Metric.sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hnorm_pos.ne']
      have hv_eq : v = ‖u‖ • e.symmL ℝ q u0 := by
        rw [map_smul, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
        exact (e.symmL_continuousLinearMapAt hqe v).symm
      have hpos : 0 < Hfun ((p, q), u0) := (hUU (a := ((p, q), u0)) ⟨hpq_in.1, hSUu hu0⟩).2
      dsimp only [Hfun] at hpos
      have hbilin : hessian I (fun y ↦ F (p, y)) q v v =
          ‖u‖ ^ 2 * hessian I (fun y ↦ F (p, y)) q (e.symmL ℝ q u0) (e.symmL ℝ q u0) := by
        conv_lhs => rw [hv_eq]
        simp only [hessian_def, map_smul, real_inner_smul_left, real_inner_smul_right]
        ring
      have hnorm_v : ‖v‖ ^ 2 = ‖u‖ ^ 2 * ‖e.symmL ℝ q u0‖ ^ 2 := by
        conv_lhs => rw [hv_eq]
        rw [norm_smul, Real.norm_of_nonneg hnorm_pos.le, mul_pow]
      rw [hbilin, hnorm_v]
      nlinarith [sq_nonneg ‖u‖]

variable [IsRiemannianManifold I M]

omit [IsRiemannianManifold I M] in
/-- Extending a geodesic `γ` on `Icc a b` (`a < b`) to an open interval `Ioo c d` (`c < a`, `b < d`)
and translating so `a` becomes `0` shows `γ` is a radial geodesic from `γ a`. -/
private theorem exists_open_ext_geodesic_on_Icc {a b : ℝ} (hab : a < b) {γ : ℝ → M}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) :
    ∃ c < a, ∃ d > b, ∃ δ : ℝ → M, IsGeodesicCurveOn I δ (Ioo c d) ∧ EqOn δ γ (Icc a b) :=
  (hγ.mono isOpen_Ioo.uniqueDiffOn
    Ioo_subset_Icc_self).exists_isGeodesicCurveOn_Ioo_of_continuousOn_Icc hab hγ.continuousOn

/-- Quadratic midpoint bound: if `g` is continuous on `[a, b]` (`a < b`) and `t ↦ g t - c² / 2 * t²`
is convex on `[a, b]`, then `g ((a + b) / 2) + c² * (b - a)² / 8 ≤ (g a + g b) / 2`. -/
private theorem midpoint_add_sq_le_of_convexOn_sub_sq {a b c : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Icc a b) (fun t ↦ g t - c ^ 2 / 2 * t ^ 2)) :
    g ((a + b) / 2) + c ^ 2 * (b - a) ^ 2 / 8 ≤ (g a + g b) / 2 := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have h := hconv.2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hmid : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = (a + b) / 2 := by
    simp only [smul_eq_mul]; ring
  rw [hmid] at h
  simp only [smul_eq_mul] at h
  linarith

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x]
  [IsRiemannianManifold I M] in
/-- Helper: transport a tangent vector across a base-point equality in `TangentBundle I M`. -/
private theorem mk_eq_cast_eq {x y : M} (hxy : x = y) (v : TangentSpace I x) :
    TotalSpace.mk' E y (hxy ▸ v : TangentSpace I y) = TotalSpace.mk' E x v := by
  subst hxy; rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x]
  [IsRiemannianManifold I M] in
/-- Helper: inner product is invariant under casting both vectors along a base-point equality. -/
private theorem inner_cast_eq {x y : M} (hxy : x = y) (u v : TangentSpace I x) :
    ⟪(hxy ▸ u : TangentSpace I y), (hxy ▸ v : TangentSpace I y)⟫_ℝ = ⟪u, v⟫_ℝ := by
  subst hxy; rfl

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- Helper: along any geodesic `η : Ioo c d → M` staying inside `U` where `f` is `C^∞` with
`hessian I f y v v ≥ ‖v‖²`, `t ↦ f (η t) - ‖η'(a)‖² / 2 * t²` is convex on `[a, b] ⊆ Ioo c d`. -/
private theorem convexOn_sub_norm_sq_along_geodesic {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf_sm : ContMDiffOn I 𝓘(ℝ) ∞ f U)
    (hf_hess : ∀ y ∈ U, ∀ v : TangentSpace I y, ‖v‖ ^ 2 ≤ hessian I f y v v)
    {c d a b : ℝ} {η : ℝ → M} (hη : IsGeodesicCurveOn I η (Ioo c d))
    (hsub : Icc a b ⊆ Ioo c d) (hηU : ∀ t ∈ Icc a b, η t ∈ U) :
    ConvexOn ℝ (Icc a b) (fun t ↦ f (η t) - ‖curveVelocity I η a‖ ^ 2 / 2 * t ^ 2) := by
  let spd := ‖curveVelocity I η a‖
  rcases lt_or_ge b a with hba | hab
  · rw [Icc_eq_empty hba.not_ge]
    exact ⟨convex_empty, by simp⟩
  let s : Set ℝ := Ioo c d ∩ η ⁻¹' U
  have hs_open : IsOpen s := hη.continuousOn.isOpen_inter_preimage isOpen_Ioo hU
  have hsub_s : Icc a b ⊆ s := fun t ht ↦ ⟨hsub ht, hηU t ht⟩
  have hη_s : IsGeodesicCurveOn I η s := hη.mono hs_open.uniqueDiffOn inter_subset_left
  have hd_all : ∀ t ∈ s,
      HasDerivAt (f ∘ η) (⟪mgradient I f (η t), curveVelocity I η t⟫_ℝ) t ∧
      HasDerivAt (deriv (f ∘ η))
        (hessian I f (η t) (curveVelocity I η t) (curveVelocity I η t)) t := fun t ht ↦
    hasDerivAt_deriv_comp_geodesic_open hU (hf_sm.of_le (by simp)) hs_open hη_s ht (fun _ hr ↦ hr.2)
  have hspeed_eq : ∀ t ∈ Icc a b, ‖curveVelocity I η t‖ = spd := fun t ht ↦ by
    have h1 := hη.norm_curveVelocityWithin_eq isPreconnected_Ioo (hsub ht) (hsub ⟨le_rfl, hab⟩)
    rwa [curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds (hsub ht)),
      curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds (hsub ⟨le_rfl, hab⟩))] at h1
  let g : ℝ → ℝ := fun t ↦ f (η t) - spd ^ 2 / 2 * t ^ 2
  have hg1 : ∀ t ∈ s, HasDerivAt g
      (⟪mgradient I f (η t), curveVelocity I η t⟫_ℝ - spd ^ 2 * t) t := fun t ht ↦ by
    have hquad : HasDerivAt (fun r : ℝ ↦ spd ^ 2 / 2 * r ^ 2) (spd ^ 2 * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (spd ^ 2 / 2) using 1
      ring
    exact (hd_all t ht).1.sub hquad
  have hg_deriv_eq : ∀ t ∈ s, deriv g t = deriv (f ∘ η) t - spd ^ 2 * t := fun t ht ↦ by
    rw [(hg1 t ht).deriv, (hd_all t ht).1.deriv]
  have hg2 : ∀ t ∈ s, HasDerivAt (deriv g)
      (hessian I f (η t) (curveVelocity I η t) (curveVelocity I η t) - spd ^ 2) t :=
    fun t ht ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ spd ^ 2 * r) (spd ^ 2) t := by
        simpa using (hasDerivAt_id t).const_mul (spd ^ 2)
      exact ((hd_all t ht).2.sub hlin).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hs_open.mem_nhds ht) fun r hr ↦ hg_deriv_eq r hr)
  refine convexOn_of_deriv2_nonneg' (convex_Icc a b)
    (fun t ht ↦ (hg1 t (hsub_s ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hg2 t (hsub_s ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ ?_)
  change 0 ≤ deriv (deriv g) t
  rw [(hg2 t (hsub_s ht)).deriv]
  have hle := hf_hess (η t) (hηU t ht) (curveVelocity I η t)
  rw [hspeed_eq t ht] at hle
  linarith

/-- Helper: minimality of all geodesics in `Metric.ball p r` when `F_p = dist p · ^ 2` on
`Metric.ball p R` (`3 * r < R ≤ R₁`) has Hessian `≥ ‖v‖²` and `Metric.ball 0 R₁` is normal at
every point of `Metric.ball p r`. -/
private theorem everyGeodesicInIsMinimal_ball_of_hessian_ge {p : M} {r R R₁ : ℝ}
    (_hr : 0 < r) (h3r : 3 * r < R) (hRR₁ : R ≤ R₁)
    (hN_all : ∀ q ∈ Metric.ball p r, IsNormalDomain I M q (Metric.ball 0 R₁))
    {fp : M → ℝ} (hfp_sm : ContMDiffOn I 𝓘(ℝ) ∞ fp (Metric.ball p R))
    (hfp_eq : ∀ y ∈ Metric.ball p R, fp y = dist p y ^ 2)
    (hfp_hess : ∀ y ∈ Metric.ball p R, ∀ v : TangentSpace I y, ‖v‖ ^ 2 ≤ hessian I fp y v v) :
    EveryGeodesicInIsMinimal I (Metric.ball p r) := by
  intro a b hab γ hγ hγ_ball
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  obtain ⟨c, hca, d, hbd, η, hη, hη_eq⟩ := exists_open_ext_geodesic_on_Icc hab_lt hγ
  have hsub_cd : Icc a b ⊆ Ioo c d := fun t ht ↦ ⟨hca.trans_le ht.1, ht.2.trans_lt hbd⟩
  have hr_lt_R : r < R := by linarith
  have hη_R : ∀ t ∈ Icc a b, η t ∈ Metric.ball p R := fun t ht ↦ by
    rw [hη_eq ht]; exact Metric.ball_subset_ball hr_lt_R.le (hγ_ball ht)
  let spd := ‖curveVelocity I η a‖
  have hconv := convexOn_sub_norm_sq_along_geodesic Metric.isOpen_ball hfp_sm hfp_hess hη
    hsub_cd hη_R
  have hmid := midpoint_add_sq_le_of_convexOn_sub_sq hab hconv
  have hFa : fp (η a) < r ^ 2 := by
    rw [hfp_eq (η a) (hη_R a ⟨le_rfl, hab⟩), hη_eq ⟨le_rfl, hab⟩]
    have hd : dist p (γ a) < r := by
      simpa [dist_comm] using Metric.mem_ball.mp (hγ_ball ⟨le_rfl, hab⟩)
    nlinarith [dist_nonneg (x := p) (y := γ a)]
  have hFb : fp (η b) < r ^ 2 := by
    rw [hfp_eq (η b) (hη_R b ⟨hab, le_rfl⟩), hη_eq ⟨hab, le_rfl⟩]
    have hd : dist p (γ b) < r := by
      simpa [dist_comm] using Metric.mem_ball.mp (hγ_ball ⟨hab, le_rfl⟩)
    nlinarith [dist_nonneg (x := p) (y := γ b)]
  have hFm_nonneg : 0 ≤ fp (η ((a + b) / 2)) := by
    rw [hfp_eq (η ((a + b) / 2)) (hη_R _ ⟨by linarith, by linarith⟩)]; positivity
  have hlen_lt_R₁ : spd * (b - a) < R₁ := by
    have hlen_sq : spd ^ 2 * (b - a) ^ 2 < 8 * r ^ 2 := by linarith
    have h9 : 8 * r ^ 2 < (3 * r) ^ 2 := by nlinarith
    have hsq : (spd * (b - a)) ^ 2 < R₁ ^ 2 := by
      calc (spd * (b - a)) ^ 2 = spd ^ 2 * (b - a) ^ 2 := by ring
        _ < (3 * r) ^ 2 := lt_trans hlen_sq h9
        _ < R₁ ^ 2 := sq_lt_sq' (by linarith) (lt_of_lt_of_le h3r hRR₁)
    nlinarith [norm_nonneg (curveVelocity I η a), sub_pos.mpr hab_lt]
  have hN_ηa : IsNormalDomain I M (η a) (Metric.ball 0 R₁) := by
    rw [hη_eq ⟨le_rfl, hab⟩]; exact hN_all (γ a) (hγ_ball ⟨le_rfl, hab⟩)
  have ha_cd : a ∈ Ioo c d := ⟨hca, hab_lt.trans hbd⟩
  let u₀ : TangentSpace I (η a) := (b - a) • curveVelocity I η a
  have hscaled := (hη.isGeodesicCurveOnFrom_comp_add_const ha_cd).comp_mul_left (b - a)
    (uniqueDiffOn_Icc zero_lt_one)
    (fun s hs ↦ ⟨by nlinarith [hs.1, hca], by nlinarith [hs.2, hbd]⟩) ⟨le_rfl, zero_le_one⟩
  have hu₀_norm : ‖u₀‖ < R₁ := by
    dsimp only [u₀]; rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hab), mul_comm]
    exact hlen_lt_R₁
  have heq_max := hscaled.eqOn_maximalGeodesic_of_subset isPreconnected_Icc fun s hs ↦
    hN_ηa.mem_geodesicInterval (mem_ball_zero_iff.mpr hu₀_norm) hs.1 hs.2
  let φ : ℝ → ℝ := fun s ↦ (b - a) * s + a
  have hφ_mono : MonotoneOn φ (Icc 0 1) := fun s₁ _ s₂ _ hs ↦ by
    dsimp only [φ]; nlinarith [sub_nonneg.mpr hab]
  have hφ_diff : DifferentiableOn ℝ φ (Icc 0 1) := by fun_prop
  have hcomp_len : pathELength I (γ ∘ φ) 0 1 = pathELength I γ a b := by
    have h := Manifold.pathELength_comp_of_monotoneOn (I := I) (γ := γ)
      zero_le_one hφ_mono hφ_diff (by simpa [φ] using hγ.mdifferentiableOn)
    simpa [φ] using h
  have hφ0 : φ 0 = a := by simp [φ]
  have hφ1 : φ 1 = b := by simp [φ]
  have hcongr_γ : EqOn (γ ∘ φ) (fun s : ℝ ↦ riemannianExp I M (η a) (s • u₀)) (Icc 0 1) := by
    intro s hs
    have hφs : φ s ∈ Icc a b := ⟨by dsimp [φ]; nlinarith [hs.1], by dsimp [φ]; nlinarith [hs.2]⟩
    calc (γ ∘ φ) s = η ((b - a) * s + a) := (hη_eq hφs).symm
      _ = maximalGeodesic I M (η a) u₀ s := (heq_max hs).symm
      _ = riemannianExp I M (η a) (s • u₀) := (riemannianExp_smul (η a) u₀ s).symm
  rw [← hcomp_len, pathELength_congr hcongr_γ,
    hN_ηa.pathELength_riemannianExp_smul_eq_edist_of_mem_ball Subset.rfl
      (mem_ball_zero_iff.mpr hu₀_norm)]
  have h1 := hcongr_γ ⟨zero_le_one, le_rfl⟩
  dsimp only [Function.comp_apply] at h1
  rw [hφ1, one_smul] at h1
  rw [← h1, hη_eq ⟨le_rfl, hab⟩]

/-- Helper: strong geodesic convexity of `Metric.ball p r` under Hessian positivity of `fp`. -/
private theorem isStronglyGeodesicConvex_ball_of_hessian_ge {p : M} {r R R₁ : ℝ}
    (_hr : 0 < r) (h3r : 3 * r < R) (h2r_R₁ : 2 * r < R₁)
    (hN_all : ∀ q ∈ Metric.ball p r, IsNormalDomain I M q (Metric.ball 0 R₁))
    (hρ_all : ∀ q ∈ Metric.ball p r, 2 * r < geodesicNormalRadius I M q)
    {fp : M → ℝ} (hfp_sm : ContMDiffOn I 𝓘(ℝ) ∞ fp (Metric.ball p R))
    (hfp_eq : ∀ y ∈ Metric.ball p R, fp y = dist p y ^ 2)
    (hfp_hess : ∀ y ∈ Metric.ball p R, ∀ v : TangentSpace I y, ‖v‖ ^ 2 ≤ hessian I fp y v v) :
    IsStronglyGeodesicConvex I (Metric.ball p r) := by
  refine ⟨fun x hx y hy ↦ ?_, fun x hx y hy γ₁ γ₂ hγ₁ hγ₂ ↦ ?_⟩
  · have hN_x : IsNormalDomain I M x (Metric.ball 0 R₁) := hN_all x hx
    have hd_xy : dist x y < 2 * r := by
      linarith [Metric.mem_ball.mp hx, Metric.mem_ball.mp hy, dist_triangle x p y, dist_comm y p]
    have hy_R₁ : y ∈ Metric.ball x R₁ := by rw [Metric.mem_ball, dist_comm]; linarith
    let v : TangentSpace I x := riemannianLog I M x (Metric.ball 0 R₁) y
    have hv_mem : v ∈ Metric.ball (0 : TangentSpace I x) R₁ :=
      riemannianLog_mem (mem_image_riemannianExp_ball_of_mem_ball hN_x hy_R₁)
    have hv_norm : ‖v‖ = dist x y := norm_riemannianLog_eq_dist hN_x hy_R₁
    have hexp_v : riemannianExp I M x v = y :=
      riemannianExp_riemannianLog (mem_image_riemannianExp_ball_of_mem_ball hN_x hy_R₁)
    let γ : ℝ → M := fun t ↦ riemannianExp I M x (t • v)
    have hγ_geo : IsGeodesicCurveOn I γ (Icc 0 1) := by
      have hcurve : γ = maximalGeodesic I M x v := funext (riemannianExp_smul x v)
      rw [hcurve]
      exact (isGeodesicCurveOnFrom_maximalGeodesic x v).isGeodesicCurveOn.mono
        (uniqueDiffOn_Icc zero_lt_one) fun t ht ↦ hN_x.mem_geodesicInterval hv_mem ht.1 ht.2
    have hγ_min : IsMinimalGeodesicFromTo I γ x y := by
      refine ⟨hγ_geo, by simp [γ], by simpa [γ] using hexp_v, ?_⟩
      rw [hN_x.pathELength_riemannianExp_smul_eq_edist_of_mem_ball Subset.rfl hv_mem, hexp_v]
    refine ⟨γ, hγ_min, fun t ht ↦ ?_⟩
    have hγ_R : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ Metric.ball p R := fun s hs ↦ by
      have hsv : s • v ∈ Metric.ball (0 : TangentSpace I x) R₁ := hN_x.smul_mem hv_mem hs.1 hs.2
      have hd_xs : dist x (γ s) = ‖s • v‖ :=
        hN_x.dist_riemannianExp_eq_of_mem_ball Subset.rfl hsv
      rw [norm_smul, Real.norm_of_nonneg hs.1, hv_norm] at hd_xs
      have hs_le : s * dist x y ≤ 1 * dist x y := mul_le_mul_of_nonneg_right hs.2 dist_nonneg
      exact Metric.mem_ball.mpr (by
        linarith [Metric.mem_ball.mp hx, dist_triangle (γ s) x p, dist_comm x (γ s)])
    obtain ⟨c, hca, d, hbd, η, hη, hη_eq⟩ := exists_open_ext_geodesic_on_Icc zero_lt_one hγ_geo
    have hsub_cd : Icc (0 : ℝ) 1 ⊆ Ioo c d := fun s hs ↦ ⟨hca.trans_le hs.1, hs.2.trans_lt hbd⟩
    have hη_R : ∀ s ∈ Icc (0 : ℝ) 1, η s ∈ Metric.ball p R := fun s hs ↦ by
      rw [hη_eq hs]; exact hγ_R s hs
    have hconv_sub := convexOn_sub_norm_sq_along_geodesic Metric.isOpen_ball hfp_sm hfp_hess hη
      hsub_cd hη_R
    have hconv_F : ConvexOn ℝ (Icc 0 1) (fun s ↦ fp (η s)) := by
      have hquad_conv : ConvexOn ℝ (Icc 0 1)
          (fun s : ℝ ↦ ‖curveVelocity I η 0‖ ^ 2 / 2 * s ^ 2) := by
        refine ⟨convex_Icc 0 1, fun s₁ _ s₂ _ a b ha hb hab ↦ ?_⟩
        simp only [smul_eq_mul]
        have hsq : (a * s₁ + b * s₂) ^ 2 ≤ a * s₁ ^ 2 + b * s₂ ^ 2 := by
          have : a * s₁ ^ 2 + b * s₂ ^ 2 - (a * s₁ + b * s₂) ^ 2 = a * b * (s₁ - s₂) ^ 2 := by
            linear_combination (a * s₁ ^ 2 + b * s₂ ^ 2) * hab.symm
          nlinarith [mul_nonneg ha hb, sq_nonneg (s₁ - s₂)]
        have hc0 : 0 ≤ ‖curveVelocity I η 0‖ ^ 2 / 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hsq hc0]
      have hsum := hconv_sub.add hquad_conv
      refine ⟨convex_Icc 0 1, fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ ?_⟩
      have h := hsum.2 hs₁ hs₂ ha hb hab
      simpa only [Pi.add_apply, sub_add_cancel] using h
    have hF0 : fp (η 0) < r ^ 2 := by
      rw [hfp_eq (η 0) (hη_R 0 ⟨le_rfl, zero_le_one⟩), hη_eq ⟨le_rfl, zero_le_one⟩]
      dsimp only [γ]; rw [zero_smul, riemannianExp_zero, dist_comm]
      nlinarith [Metric.mem_ball.mp hx, dist_nonneg (x := x) (y := p)]
    have hF1 : fp (η 1) < r ^ 2 := by
      rw [hfp_eq (η 1) (hη_R 1 ⟨zero_le_one, le_rfl⟩), hη_eq ⟨zero_le_one, le_rfl⟩]
      dsimp only [γ]; rw [one_smul, hexp_v, dist_comm]
      nlinarith [Metric.mem_ball.mp hy, dist_nonneg (x := y) (y := p)]
    have hFt_le := hconv_F.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      (sub_nonneg.mpr ht.2) ht.1 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hFt_le
    have hFt_lt : fp (η t) < r ^ 2 := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simpa using hF0
      · rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · simpa using hF1
        · have hlin : (1 - t) * fp (η 0) + t * fp (η 1) < (1 - t) * r ^ 2 + t * r ^ 2 :=
            add_lt_add (mul_lt_mul_of_pos_left hF0 (sub_pos.mpr ht1))
              (mul_lt_mul_of_pos_left hF1 ht0)
          linarith
    rw [hfp_eq (η t) (hη_R t ht), hη_eq ht] at hFt_lt
    rw [Metric.mem_ball, dist_comm]
    nlinarith [dist_nonneg (x := p) (y := γ t)]
  · have hd_xy : dist x y < 2 * r := by
      linarith [Metric.mem_ball.mp hx, Metric.mem_ball.mp hy, dist_triangle x p y, dist_comm y p]
    have hxy_V : (x, y) ∈ geodesicLogDomainPair I M := by
      have hN_x := isNormalDomain_ball_geodesicNormalRadius (I := I) x
      have hy_ball : y ∈ Metric.ball x (geodesicNormalRadius I M x) := by
        rw [Metric.mem_ball, dist_comm]; exact hd_xy.trans (hρ_all x hx)
      obtain ⟨v, hv_mem, rfl⟩ := mem_image_riemannianExp_ball_of_mem_ball hN_x hy_ball
      exact mem_geodesicLogDomainPair_iff.mpr ⟨v, mem_ball_zero_iff.mp hv_mem, rfl⟩
    let z := bundleLog I M (x, y)
    have hz_mem : z ∈ geodesicExpDomainBundle I M := bundleLog_mem hxy_V
    have hz_proj : z.proj = x := bundleLog_proj hxy_V
    have hz_exp : riemannianExp I M z.proj z.2 = y := riemannianExp_bundleLog hxy_V
    have heq1 := eqOn_riemannianExp_smul_of_mem_geodesicExpDomainBundle hz_mem hγ₁.1
      (hγ₁.2.1.trans hz_proj.symm) (hγ₁.2.2.1.trans hz_exp.symm)
      (by rw [hz_exp, hz_proj, hγ₁.2.2.2])
    have heq2 := eqOn_riemannianExp_smul_of_mem_geodesicExpDomainBundle hz_mem hγ₂.1
      (hγ₂.2.1.trans hz_proj.symm) (hγ₂.2.2.1.trans hz_exp.symm)
      (by rw [hz_exp, hz_proj, hγ₂.2.2.2])
    exact heq1.trans heq2.symm

/-- Helper: strict radial monotonicity along a nonconstant geodesic in `Metric.ball p r`. -/
private theorem strictMonoOn_dist_of_hessian_ge {p : M} {r R : ℝ}
    (hr_lt_R : r < R) (hr_lt_ρ : r < geodesicNormalRadius I M p)
    {fp : M → ℝ} (hfp_sm : ContMDiffOn I 𝓘(ℝ) ∞ fp (Metric.ball p R))
    (hfp_eq : ∀ y ∈ Metric.ball p R, fp y = dist p y ^ 2)
    (hfp_p : fp =ᶠ[𝓝 p]
      fun y ↦ ‖riemannianLog I M p (Metric.ball 0 (geodesicNormalRadius I M p)) y‖ ^ 2)
    (hfp_hess : ∀ y ∈ Metric.ball p R, ∀ v : TangentSpace I y, ‖v‖ ^ 2 ≤ hessian I fp y v v)
    {b : ℝ} (hb : 0 < b) {γ γ₀ : ℝ → M}
    (hγ : IsGeodesicCurveOn I γ (Icc 0 b))
    (hγ_ball : MapsTo γ (Icc 0 b) (Metric.ball p r))
    (hvel_ne : curveVelocityWithin I γ (Icc 0 b) 0 ≠ 0)
    (hγ₀ : IsMinimalGeodesicFromTo I γ₀ p (γ 0))
    (hangle : 0 ≤ ⟪curveVelocityWithin I γ (Icc 0 b) 0,
      hγ₀.2.2.1 ▸ curveVelocityWithin I γ₀ (Icc 0 1) 1⟫_ℝ) :
    StrictMonoOn (fun t ↦ dist (γ t) p) (Icc 0 b) := by
  obtain ⟨c, hca, d, hbd, η, hη, hη_eq⟩ := exists_open_ext_geodesic_on_Icc hb hγ
  have hsub_cd : Icc 0 b ⊆ Ioo c d := fun t ht ↦ ⟨hca.trans_le ht.1, ht.2.trans_lt hbd⟩
  have hη_R : ∀ t ∈ Icc 0 b, η t ∈ Metric.ball p R := fun t ht ↦ by
    rw [hη_eq ht]; exact Metric.ball_subset_ball hr_lt_R.le (hγ_ball ht)
  let s : Set ℝ := Ioo c d ∩ η ⁻¹' Metric.ball p R
  have hs_open : IsOpen s := hη.continuousOn.isOpen_inter_preimage isOpen_Ioo Metric.isOpen_ball
  have hsub_s : Icc 0 b ⊆ s := fun t ht ↦ ⟨hsub_cd ht, hη_R t ht⟩
  have hη_s : IsGeodesicCurveOn I η s := hη.mono hs_open.uniqueDiffOn inter_subset_left
  have hd_all : ∀ t ∈ s,
      HasDerivAt (fp ∘ η) (⟪mgradient I fp (η t), curveVelocity I η t⟫_ℝ) t ∧
      HasDerivAt (deriv (fp ∘ η))
        (hessian I fp (η t) (curveVelocity I η t) (curveVelocity I η t)) t := fun t ht ↦
    hasDerivAt_deriv_comp_geodesic_open Metric.isOpen_ball (hfp_sm.of_le (by simp))
      hs_open hη_s ht (fun _ hr ↦ hr.2)
  have h0_mem : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb.le⟩
  have hη0_eq : η 0 = γ 0 := hη_eq h0_mem
  have hl_eq : curveVelocityLiftWithin I η (Icc 0 b) 0 =
      curveVelocityLiftWithin I γ (Icc 0 b) 0 :=
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin hη_eq).curveVelocityLiftWithin_eq hη0_eq
  have hη_vel0_within : curveVelocityWithin I η (Icc 0 b) 0 = curveVelocity I η 0 := by
    have hη_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) I η 0 :=
      (hη.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds (hsub_cd h0_mem))).mdifferentiableAt
        two_ne_zero
    exact curveVelocityWithin_eq_of_hasMFDerivWithinAt
      (hasMFDerivAt_curveVelocity hη_mdiff).hasMFDerivWithinAt (uniqueDiffOn_Icc hb 0 h0_mem)
  have hvel_eq : (hη0_eq ▸ curveVelocity I η 0 : TangentSpace I (γ 0)) =
      curveVelocityWithin I γ (Icc 0 b) 0 := by
    refine (TotalSpace.mk_inj (F := E)).mp ?_
    rw [mk_eq_cast_eq hη0_eq, ← hη_vel0_within, ← curveVelocityLiftWithin_apply, hl_eq,
      curveVelocityLiftWithin_apply]
  have hspd_pos : 0 < ‖curveVelocity I η 0‖ := by
    have hnorm_cast : ∀ {q₁ q₂ : M} (hq : q₁ = q₂) (w : TangentSpace I q₁),
        ‖(hq ▸ w : TangentSpace I q₂)‖ = ‖w‖ := by
      intro q₁ q₂ hq w; subst hq; rfl
    rw [← hnorm_cast hη0_eq (curveVelocity I η 0), hvel_eq]
    exact norm_pos_iff.mpr hvel_ne
  have hderiv0_nonneg : 0 ≤ deriv (fp ∘ η) 0 := by
    rw [(hd_all 0 (hsub_s h0_mem)).1.deriv]
    rcases eq_or_ne (γ 0) p with hγ0p | hγ0_ne
    · have hη0p : η 0 = p := hη0_eq.trans hγ0p
      have hcrit_p : mvfderiv I fp p = 0 := by
        ext w
        have hN_p := isNormalDomain_ball_geodesicNormalRadius (I := I) p
        rw [hfp_p.mvfderiv_eq]
        have hlog_md : MDifferentiableAt I 𝓘(ℝ, TangentSpace I p)
            (riemannianLog I M p (Metric.ball 0 (geodesicNormalRadius I M p))) p :=
          hN_p.mdifferentiableAt_riemannianLog hN_p.self_mem_image
        simpa only [Function.comp_def, fderiv_norm_sq_apply, hN_p.riemannianLog_self, map_zero,
          smul_zero, zero_apply] using
          TauCeti.mvfderiv_comp_apply_of_differentiableAt
            (φ := fun z : TangentSpace I p ↦ ‖z‖ ^ 2)
            ((contDiff_norm_sq ℝ (n := 2)).differentiable two_ne_zero).differentiableAt hlog_md w
      have hcrit : mvfderiv I fp (η 0) = 0 := by
        have : ∀ (q : M) (hq : q = p), mvfderiv I fp q = 0 := fun q hq ↦ hq ▸ hcrit_p
        exact this (η 0) hη0p
      rw [mgradient_eq_zero_iff.mpr hcrit, inner_zero_left]
    · have hq0_ball : γ 0 ∈ Metric.ball p r := hγ_ball h0_mem
      have hq0_R : γ 0 ∈ Metric.ball p R := Metric.ball_subset_ball hr_lt_R.le hq0_ball
      have hN_p := isNormalDomain_ball_geodesicNormalRadius (I := I) p
      have hq0_ρ : γ 0 ∈ Metric.ball p (geodesicNormalRadius I M p) :=
        Metric.ball_subset_ball hr_lt_ρ.le hq0_ball
      let v₀ : TangentSpace I p :=
        riemannianLog I M p (Metric.ball 0 (geodesicNormalRadius I M p)) (γ 0)
      have hv₀_mem : v₀ ∈ Metric.ball (0 : TangentSpace I p) (geodesicNormalRadius I M p) :=
        riemannianLog_mem (mem_image_riemannianExp_ball_of_mem_ball hN_p hq0_ρ)
      have hexp_v₀ : riemannianExp I M p v₀ = γ 0 :=
        riemannianExp_riemannianLog (mem_image_riemannianExp_ball_of_mem_ball hN_p hq0_ρ)
      have hv₀_norm : ‖v₀‖ = dist p (γ 0) := norm_riemannianLog_eq_dist hN_p hq0_ρ
      have hd_pos : 0 < dist p (γ 0) := dist_pos.mpr hγ0_ne.symm
      let z₀ : TangentBundle I M := ⟨p, v₀⟩
      have hz₀_mem : z₀ ∈ geodesicExpDomainBundle I M := mem_ball_zero_iff.mp hv₀_mem
      let σ : ℝ → M := fun s ↦ riemannianExp I M p (s • v₀)
      have hγ₀_eq_σ : EqOn γ₀ σ (Icc 0 1) :=
        eqOn_riemannianExp_smul_of_mem_geodesicExpDomainBundle hz₀_mem hγ₀.1 hγ₀.2.1
          (hγ₀.2.2.1.trans hexp_v₀.symm) (by rw [hγ₀.2.2.2, hexp_v₀])
      have h1_mem : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
      have hσ1 : σ 1 = γ 0 := by dsimp [σ]; rw [one_smul, hexp_v₀]
      have hl_γ₀ : curveVelocityLiftWithin I γ₀ (Icc 0 1) 1 =
          curveVelocityLiftWithin I σ (Icc 0 1) 1 :=
        (Filter.eventuallyEq_of_mem self_mem_nhdsWithin hγ₀_eq_σ).curveVelocityLiftWithin_eq
          (hγ₀.2.2.1.trans hσ1.symm)
      have hσ_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) I σ 1 := by
        have hcurve : σ = maximalGeodesic I M p v₀ := funext (riemannianExp_smul p v₀)
        rw [hcurve]
        have h1_int : (1 : ℝ) ∈ geodesicInterval I M p v₀ :=
          hN_p.mem_geodesicInterval hv₀_mem zero_le_one le_rfl
        have hmax := (isGeodesicCurveOnFrom_maximalGeodesic p v₀).isGeodesicCurveOn.contMDiffOn
        exact (hmax.contMDiffAt
          (isOpen_geodesicInterval.mem_nhds h1_int)).mdifferentiableAt two_ne_zero
      have hσ_vel1_within : curveVelocityWithin I σ (Icc 0 1) 1 = curveVelocity I σ 1 :=
        curveVelocityWithin_eq_of_hasMFDerivWithinAt
          (hasMFDerivAt_curveVelocity hσ_mdiff).hasMFDerivWithinAt
          (uniqueDiffOn_Icc zero_lt_one 1 h1_mem)
      have hσ_vel1 : curveVelocity I σ 1 =
          mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((1 : ℝ) • v₀) v₀ :=
        curveVelocity_riemannianExp_smul
          (by simpa only [one_smul] using hN_p.subset_expDomain hv₀_mem)
      have hFp_grad : mgradient I fp (γ 0) =
          (2 * dist p (γ 0)) • mgradient I (dist p) (γ 0) := by
        have hev_F : fp =ᶠ[𝓝 (γ 0)] (fun t : ℝ ↦ t ^ 2) ∘ dist p := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hq0_R] with y hy
          exact hfp_eq y hy
        have hdist_md : MDifferentiableAt I 𝓘(ℝ) (dist p) (γ 0) :=
          (contMDiffAt_dist_of_mem_ball_ne hN_p hq0_ρ hγ0_ne).mdifferentiableAt (by simp)
        have hgrad_congr : mgradient I fp (γ 0) =
            mgradient I ((fun t : ℝ ↦ t ^ 2) ∘ dist p) (γ 0) := by
          refine ext_inner_right ℝ fun w ↦ ?_
          rw [inner_mgradient, inner_mgradient, hev_F.mvfderiv_eq]
        have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * dist p (γ 0)) (dist p (γ 0)) := by
          simpa using hasDerivAt_pow 2 (dist p (γ 0))
        rw [hgrad_congr, mgradient_comp_hasDerivAt hpow hdist_md]
      have hdist_grad := mgradient_dist_eq_mfderiv_riemannianExp hN_p hq0_ρ hγ0_ne
      dsimp only at hdist_grad
      have hgrad_eq_two_vel : mgradient I fp (γ 0) =
          (2 : ℝ) • (hγ₀.2.2.1 ▸ curveVelocityWithin I γ₀ (Icc 0 1) 1 : TangentSpace I (γ 0)) := by
        have hcast1 : (hγ₀.2.2.1 ▸ curveVelocityWithin I γ₀ (Icc 0 1) 1 : TangentSpace I (γ 0)) =
            (hσ1 ▸ curveVelocity I σ 1 : TangentSpace I (γ 0)) := by
          refine (TotalSpace.mk_inj (F := E)).mp ?_
          rw [mk_eq_cast_eq hγ₀.2.2.1, mk_eq_cast_eq hσ1, ← hσ_vel1_within,
            ← curveVelocityLiftWithin_apply, ← curveVelocityLiftWithin_apply, hl_γ₀]
        rw [hcast1, hFp_grad, hdist_grad]
        have hσ_vel_v₀ : (hσ1 ▸ curveVelocity I σ 1 : TangentSpace I (γ 0)) =
            (hexp_v₀ ▸ mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v₀ v₀ :
              TangentSpace I (γ 0)) := by
          refine (TotalSpace.mk_inj (F := E)).mp ?_
          rw [mk_eq_cast_eq hσ1, mk_eq_cast_eq hexp_v₀, hσ_vel1]
          exact congrArg (fun u : TangentSpace I p ↦
            TotalSpace.mk' E (riemannianExp I M p u)
              (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) u v₀)) (one_smul ℝ v₀)
        rw [hσ_vel_v₀]
        let L : TangentSpace I p →L[ℝ] TangentSpace I (riemannianExp I M p v₀) :=
          mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v₀
        have hLv : L (‖v₀‖⁻¹ • v₀) = ‖v₀‖⁻¹ • L v₀ := L.map_smul ‖v₀‖⁻¹ v₀
        change (2 * dist p (γ 0)) • (hexp_v₀ ▸ L (‖v₀‖⁻¹ • v₀) : TangentSpace I (γ 0)) =
          (2 : ℝ) • (hexp_v₀ ▸ L v₀ : TangentSpace I (γ 0))
        rw [hLv]
        have hcast_smul : ∀ (q : M) (hq : riemannianExp I M p v₀ = q) (c₁ c₂ : ℝ)
            (w : TangentSpace I (riemannianExp I M p v₀)),
            c₁ * c₂ = 2 →
            c₁ • (hq ▸ (c₂ • w) : TangentSpace I q) = (2 : ℝ) • (hq ▸ w : TangentSpace I q) := by
          intro q hq c₁ c₂ w hc
          subst hq
          rw [smul_smul, hc]
        exact hcast_smul (γ 0) hexp_v₀ (2 * dist p (γ 0)) ‖v₀‖⁻¹ (L v₀)
          (by rw [hv₀_norm, mul_assoc, mul_inv_cancel₀ hd_pos.ne', mul_one])
      have hinner_eq : ⟪mgradient I fp (η 0), curveVelocity I η 0⟫_ℝ =
          ⟪mgradient I fp (γ 0), curveVelocityWithin I γ (Icc 0 b) 0⟫_ℝ := by
        have hgrad_cast : (hη0_eq ▸ mgradient I fp (η 0) : TangentSpace I (γ 0)) =
            mgradient I fp (γ 0) := by
          have : ∀ (q₁ q₂ : M) (hq : q₁ = q₂),
              (hq ▸ mgradient I fp q₁ : TangentSpace I q₂) = mgradient I fp q₂ := by
            intro q₁ q₂ hq; subst hq; rfl
          exact this (η 0) (γ 0) hη0_eq
        rw [← inner_cast_eq hη0_eq, hgrad_cast, hvel_eq]
      rw [hinner_eq, hgrad_eq_two_vel, real_inner_smul_left, real_inner_comm]
      linarith
  have hderiv_pos_Ioo : ∀ t ∈ Ioo 0 b, 0 < deriv (fp ∘ η) t := by
    intro t ht
    have hsub_0t : Icc 0 t ⊆ s := fun r hr ↦ hsub_s ⟨hr.1, hr.2.trans ht.2.le⟩
    have hd_strict : StrictMonoOn (deriv (fp ∘ η)) (Icc 0 t) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 t) ?_ fun r hr ↦ ?_
      · exact fun r hr ↦
          (hd_all r (hsub_0t hr)).2.differentiableAt.continuousAt.continuousWithinAt
      · rw [interior_Icc] at hr
        rw [(hd_all r (hsub_0t (Ioo_subset_Icc_self hr))).2.deriv]
        have hle := hfp_hess (η r) (hη_R r ⟨hr.1.le, hr.2.le.trans ht.2.le⟩) (curveVelocity I η r)
        have hspd_r : ‖curveVelocity I η r‖ = ‖curveVelocity I η 0‖ := by
          have h1 := hη.norm_curveVelocityWithin_eq isPreconnected_Ioo
            (hsub_cd ⟨hr.1.le, hr.2.le.trans ht.2.le⟩) (hsub_cd h0_mem)
          rwa [curveVelocityWithin_of_mem_nhds
              (isOpen_Ioo.mem_nhds (hsub_cd ⟨hr.1.le, hr.2.le.trans ht.2.le⟩)),
            curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds (hsub_cd h0_mem))] at h1
        rw [hspd_r] at hle
        exact lt_of_lt_of_le (sq_pos_of_pos hspd_pos) hle
    exact lt_of_le_of_lt hderiv0_nonneg (hd_strict ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1)
  have hF_strictMono : StrictMonoOn (fp ∘ η) (Icc 0 b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 b) ?_ fun t ht ↦ ?_
    · exact fun t ht ↦ (hd_all t (hsub_s ht)).1.differentiableAt.continuousAt.continuousWithinAt
    · rw [interior_Icc] at ht
      exact hderiv_pos_Ioo t ht
  intro t₁ ht₁ t₂ ht₂ hlt
  have hsq_lt : (dist (γ t₁) p) ^ 2 < (dist (γ t₂) p) ^ 2 := by
    have h := hF_strictMono ht₁ ht₂ hlt
    dsimp only [Function.comp_apply] at h
    rwa [hfp_eq (η t₁) (hη_R t₁ ht₁), hfp_eq (η t₂) (hη_R t₂ ht₂),
      hη_eq ht₁, hη_eq ht₂, dist_comm p (γ t₁), dist_comm p (γ t₂)] at h
  nlinarith [dist_nonneg (x := γ t₁) (y := p), dist_nonneg (x := γ t₂) (y := p)]

/-- **Local uniform Whitehead neighborhood around `p₀`**. -/
private theorem exists_nhds_uniform_whitehead_and_strictMono (p₀ : M) :
    ∃ U₀ : Set M, IsOpen U₀ ∧ p₀ ∈ U₀ ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ p ∈ U₀, ∀ r : ℝ, 0 < r → r ≤ δ₀ →
        IsNormalDomain I M p (Metric.ball 0 r) ∧
        IsStronglyGeodesicConvex I (Metric.ball p r) ∧
        EveryGeodesicInIsMinimal I (Metric.ball p r) ∧
        (∀ b : ℝ, 0 < b → ∀ γ γ₀ : ℝ → M,
          IsGeodesicCurveOn I γ (Icc 0 b) →
          MapsTo γ (Icc 0 b) (Metric.ball p r) →
          curveVelocityWithin I γ (Icc 0 b) 0 ≠ 0 →
          (hγ₀ : IsMinimalGeodesicFromTo I γ₀ p (γ 0)) →
          0 ≤ ⟪curveVelocityWithin I γ (Icc 0 b) 0,
            hγ₀.2.2.1 ▸ curveVelocityWithin I γ₀ (Icc 0 1) 1⟫_ℝ →
          StrictMonoOn (fun t ↦ dist (γ t) p) (Icc 0 b)) := by
  obtain ⟨W₁, W₂, hW₁_open, hW₂_open, hp₀W₁, hp₀W₂, hW_sub_V, hW_hess⟩ :=
    exists_open_prod_hessian_norm_sq_bundleLog_ge (I := I) p₀
  obtain ⟨R₁, hR₁_pos, W₃, hW₃_nhds, hW₃_norm⟩ :=
    exists_mem_nhds_forall_isNormalDomain_ball (I := I) (M := M) p₀
  let ρ₀ := geodesicNormalRadius I M p₀
  have hρ₀_pos : 0 < ρ₀ := geodesicNormalRadius_pos p₀
  have hρ_ev : {x : M | ρ₀ / 2 < geodesicNormalRadius I M x} ∈ 𝓝 p₀ :=
    (isOpen_lt continuous_const (continuous_geodesicNormalRadius (I := I) (M := M))).mem_nhds
      (half_lt_self hρ₀_pos)
  have hnhds_all : W₁ ∩ W₂ ∩ W₃ ∩ {x : M | ρ₀ / 2 < geodesicNormalRadius I M x} ∈ 𝓝 p₀ :=
    Filter.inter_mem
      (Filter.inter_mem (Filter.inter_mem (hW₁_open.mem_nhds hp₀W₁) (hW₂_open.mem_nhds hp₀W₂))
        hW₃_nhds) hρ_ev
  obtain ⟨radW, hradW_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp hnhds_all
  let R₀ := min R₁ (ρ₀ / 2)
  have hR₀_pos : 0 < R₀ := lt_min hR₁_pos (half_pos hρ₀_pos)
  let δ₀ := min (radW / 8) (R₀ / 4)
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
  let U₀ := Metric.ball p₀ (radW / 2)
  have hsub_4δ₀ : ∀ p ∈ U₀, ∀ q ∈ Metric.ball p (4 * δ₀),
      q ∈ W₁ ∧ q ∈ W₂ ∧ q ∈ W₃ ∧ R₀ < geodesicNormalRadius I M q := by
    intro p hp q hq
    have hd_qp₀ : dist q p₀ < radW := by
      have hd1 : dist q p < 4 * δ₀ := Metric.mem_ball.mp hq
      have hd2 : dist p p₀ < radW / 2 := Metric.mem_ball.mp hp
      have hδ_le : δ₀ ≤ radW / 8 := min_le_left _ _
      linarith [dist_triangle q p p₀]
    have hmem := hball_sub (Metric.mem_ball.mpr hd_qp₀)
    exact ⟨hmem.1.1.1, hmem.1.1.2, hmem.1.2, (min_le_right R₁ (ρ₀ / 2)).trans_lt hmem.2⟩
  refine ⟨U₀, Metric.isOpen_ball, Metric.mem_ball_self (half_pos hradW_pos), δ₀, hδ₀_pos,
    fun p hp r hr_pos hr_le ↦ ?_⟩
  have hp_in := hsub_4δ₀ p hp p (Metric.mem_ball_self (by positivity))
  let fp : M → ℝ := fun y ↦ ‖(bundleLog I M (p, y)).2‖ ^ 2
  have hpair_in : ∀ y ∈ Metric.ball p (4 * δ₀), (p, y) ∈ geodesicLogDomainPair I M := fun y hy ↦
    hW_sub_V ⟨hp_in.1, (hsub_4δ₀ p hp y hy).2.1⟩
  have hfp_sm : ContMDiffOn I 𝓘(ℝ) ∞ fp (Metric.ball p (4 * δ₀)) := fun y hy ↦
    (((contMDiffOn_norm_sq_bundleLog (I := I) (M := M)).contMDiffAt
      ((geodesicLogDomainPair I M).isOpen.mem_nhds (hpair_in y hy))).comp y
        (contMDiffAt_const.prodMk contMDiffAt_id)).contMDiffWithinAt
  have hfp_eq : ∀ y ∈ Metric.ball p (4 * δ₀), fp y = dist p y ^ 2 := fun y hy ↦ by
    dsimp only [fp]; rw [norm_bundleLog_eq_dist (hpair_in y hy)]
  have hfp_hess : ∀ y ∈ Metric.ball p (4 * δ₀), ∀ v : TangentSpace I y,
      ‖v‖ ^ 2 ≤ hessian I fp y v v := fun y hy v ↦
    hW_hess p hp_in.1 y (hsub_4δ₀ p hp y hy).2.1 v
  have hr_lt_R₀ : r < R₀ := by have := min_le_right (radW / 8) (R₀ / 4); linarith
  have hr_lt_ρ : r < geodesicNormalRadius I M p := hr_lt_R₀.trans hp_in.2.2.2
  have h4δ₀_le_R₁ : 4 * δ₀ ≤ R₁ := by
    have : δ₀ ≤ R₀ / 4 := min_le_right _ _
    have : R₀ ≤ R₁ := min_le_left _ _
    linarith
  have h3r_lt : 3 * r < 4 * δ₀ := by linarith
  have h2r_R₁ : 2 * r < R₁ := by linarith
  have hN_all : ∀ q ∈ Metric.ball p r, IsNormalDomain I M q (Metric.ball 0 R₁) := fun q hq ↦
    (hW₃_norm q (hsub_4δ₀ p hp q (Metric.ball_subset_ball (by linarith) hq)).2.2.1).1
  have hρ_all : ∀ q ∈ Metric.ball p r, 2 * r < geodesicNormalRadius I M q := fun q hq ↦ by
    have hq_in := hsub_4δ₀ p hp q (Metric.ball_subset_ball (by linarith) hq)
    have : δ₀ ≤ R₀ / 4 := min_le_right _ _
    linarith [hq_in.2.2.2]
  have hfp_p : fp =ᶠ[𝓝 p]
      fun y ↦ ‖riemannianLog I M p (Metric.ball 0 (geodesicNormalRadius I M p)) y‖ ^ 2 := by
    have hN_p := isNormalDomain_ball_geodesicNormalRadius (I := I) p
    have hpair_nhds : {y : M | (p, y) ∈ geodesicLogDomainPair I M} ∈ 𝓝 p :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        ((geodesicLogDomainPair I M).isOpen.mem_nhds (self_mem_geodesicLogDomainPair p))
    filter_upwards [hN_p.isOpen_image.mem_nhds hN_p.self_mem_image, hpair_nhds] with y hy _
    obtain ⟨u, hu, rfl⟩ := hy
    have hz : (⟨p, u⟩ : TangentBundle I M) ∈ geodesicExpDomainBundle I M := mem_ball_zero_iff.mp hu
    have hb : bundleLog I M (p, riemannianExp I M p u) = ⟨p, u⟩ :=
      bundleLog_bundleProdExp (I := I) (M := M) hz
    dsimp only [fp]
    rw [hb, hN_p.riemannianLog_riemannianExp hu]
  exact ⟨(isNormalDomain_ball_geodesicNormalRadius p).ball
      (Metric.ball_subset_ball hr_lt_ρ.le) hr_pos,
    isStronglyGeodesicConvex_ball_of_hessian_ge hr_pos h3r_lt h2r_R₁ hN_all hρ_all hfp_sm hfp_eq
      hfp_hess,
    everyGeodesicInIsMinimal_ball_of_hessian_ge hr_pos h3r_lt h4δ₀_le_R₁ hN_all hfp_sm hfp_eq
      hfp_hess,
    fun b hb γ γ₀ hγ hγ_ball hvel hγ₀ ha ↦
      strictMonoOn_dist_of_hessian_ge (by linarith) hr_lt_ρ hfp_sm hfp_eq hfp_p hfp_hess hb hγ
        hγ_ball hvel hγ₀ ha⟩

/-- **Whitehead's Theorem**: at every point `p` of a smooth finite-dimensional boundaryless
Riemannian manifold, the geodesic convexity radius `convexityRadius I M p` is strictly positive. -/
theorem convexityRadius_pos (p : M) : 0 < convexityRadius I M p := by
  obtain ⟨U₀, _, hpU₀, δ₀, hδ₀_pos, hprop⟩ :=
    exists_nhds_uniform_whitehead_and_strictMono (I := I) p
  have hmem : ENNReal.ofReal δ₀ ∈ {r : ℝ≥0∞ | ∀ s : ℝ, 0 < s → ENNReal.ofReal s ≤ r →
      IsNormalDomain I M p (Metric.ball 0 s) ∧
      IsStronglyGeodesicConvex I (Metric.ball p s) ∧
      EveryGeodesicInIsMinimal I (Metric.ball p s)} := by
    intro s hs_pos hs_le
    have hs_δ₀ : s ≤ δ₀ := (ENNReal.ofReal_le_ofReal_iff hδ₀_pos.le).mp hs_le
    have h := hprop p hpU₀ s hs_pos hs_δ₀
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  exact (ENNReal.ofReal_pos.mpr hδ₀_pos).trans_le (le_sSup hmem)

/-- Positivity of the normal radius `normalRadius I M p` at every `p : M`. -/
theorem normalRadius_pos (p : M) : 0 < normalRadius I M p :=
  (convexityRadius_pos (I := I) p).trans_le (convexityRadius_le_normalRadius p)

/-- **Uniform radial distance monotonicity on compact sets (Cheeger–Gromoll, Lemma 2.3)**:
for every compact subset `A ⊆ M`, there exists `ε_A > 0` such that for all `p ∈ A`:
1. `ENNReal.ofReal ε_A < convexityRadius I M p` (so every `r ∈ (0, ε_A]` satisfies `r < r(p)`);
2. for every `r ∈ (0, ε_A]`, `b > 0`, nonconstant geodesic `γ : [0, b] → Metric.ball p r`, and
   minimal geodesic `γ₀ : [0, 1] → M` from `p` to `γ 0`, if
   `0 ≤ ⟪γ'(0), γ₀'(1)⟫`, then `t ↦ dist (γ t) p` is strictly increasing on `[0, b]`. -/
theorem exists_pos_forall_strictMonoOn_dist_of_isCompact {A : Set M} (hA : IsCompact A) :
    ∃ ε_A : ℝ, 0 < ε_A ∧
      (∀ p ∈ A, ENNReal.ofReal ε_A < convexityRadius I M p) ∧
      ∀ p ∈ A, ∀ r : ℝ, 0 < r → r ≤ ε_A → ∀ b : ℝ, 0 < b → ∀ γ γ₀ : ℝ → M,
        IsGeodesicCurveOn I γ (Icc 0 b) →
        MapsTo γ (Icc 0 b) (Metric.ball p r) →
        curveVelocityWithin I γ (Icc 0 b) 0 ≠ 0 →
        (hγ₀ : IsMinimalGeodesicFromTo I γ₀ p (γ 0)) →
        0 ≤ ⟪curveVelocityWithin I γ (Icc 0 b) 0,
          hγ₀.2.2.1 ▸ curveVelocityWithin I γ₀ (Icc 0 1) 1⟫_ℝ →
        StrictMonoOn (fun t ↦ dist (γ t) p) (Icc 0 b) := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨1, one_pos, by simp, by simp⟩
  choose! U hU_open hpU δ hδ_pos hUδ using
    fun q : M ↦ exists_nhds_uniform_whitehead_and_strictMono (I := I) q
  obtain ⟨t, ht_cov⟩ := hA.elim_finite_subcover U hU_open fun q _ ↦ mem_iUnion.mpr ⟨q, hpU q⟩
  have ht_ne : t.Nonempty := by
    obtain ⟨p₀, hp₀A⟩ := hAne
    have hx := ht_cov hp₀A
    rw [mem_iUnion₂] at hx
    obtain ⟨q, hqt, _⟩ := hx
    exact ⟨q, hqt⟩
  let δ_min : ℝ := t.inf' ht_ne δ
  have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff ht_ne).mpr fun q _ ↦ hδ_pos q
  let ε_A : ℝ := δ_min / 2
  have hε_pos : 0 < ε_A := half_pos hδ_min_pos
  refine ⟨ε_A, hε_pos, fun p hpA ↦ ?_,
    fun p hpA r hr_pos hr_le b hb γ γ₀ hγ hγ_ball hvel hγ₀ ha ↦ ?_⟩
  · have hx := ht_cov hpA
    rw [mem_iUnion₂] at hx
    obtain ⟨q, hqt, hpUq⟩ := hx
    have hδq_ge : δ_min ≤ δ q := Finset.inf'_le δ hqt
    have hmem : ENNReal.ofReal (δ q) ≤ convexityRadius I M p := by
      refine le_sSup ?_
      intro s hs_pos hs_le
      have hs_δ : s ≤ δ q := (ENNReal.ofReal_le_ofReal_iff (hδ_pos q).le).mp hs_le
      have h := hUδ q p hpUq s hs_pos hs_δ
      exact ⟨h.1, h.2.1, h.2.2.1⟩
    have hlt : ENNReal.ofReal ε_A < ENNReal.ofReal (δ q) :=
      (ENNReal.ofReal_lt_ofReal_iff (hδ_pos q)).mpr (by dsimp [ε_A]; linarith)
    exact hlt.trans_le hmem
  · have hx := ht_cov hpA
    rw [mem_iUnion₂] at hx
    obtain ⟨q, hqt, hpUq⟩ := hx
    have hδq_ge : δ_min ≤ δ q := Finset.inf'_le δ hqt
    have hr_le_δq : r ≤ δ q := by dsimp [ε_A] at hr_le; linarith
    exact (hUδ q p hpUq r hr_pos hr_le_δq).2.2.2 b hb γ γ₀ hγ hγ_ball hvel hγ₀ ha

/-! ### 2. Stability of `IsLocallyGeodesicConvex` under strong convexity, closure, and sublevels -/

/-- Every strongly geodesically convex set `C ⊆ M` is locally geodesically convex. -/
theorem IsStronglyGeodesicConvex.isLocallyGeodesicConvex {C : Set M}
    (hC : IsStronglyGeodesicConvex I C) : IsLocallyGeodesicConvex I C := by
  intro p _
  obtain ⟨r, hr_pos, hr_lt⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < convexityRadius I M p := by
    have hpos := convexityRadius_pos (I := I) p
    rcases eq_or_ne (convexityRadius I M p) ⊤ with htop | hne
    · exact ⟨1, one_pos, by simp [htop]⟩
    · let c := (convexityRadius I M p).toReal
      have hc_pos : 0 < c := ENNReal.toReal_pos hpos.ne' hne
      refine ⟨c / 2, half_pos hc_pos, ?_⟩
      rw [← ENNReal.ofReal_toReal hne]
      exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr (half_lt_self hc_pos)
  exact ⟨r, hr_pos, hr_lt,
    hC.inter (isStronglyGeodesicConvex_ball_of_lt_convexityRadius hr_pos hr_lt)⟩

/-- Helper: extract a finite radius `0 < r < r(p)` bounded above by a given `R > 0`. -/
theorem exists_pos_lt_convexityRadius_and_le (p : M) {R : ℝ} (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ENNReal.ofReal r < convexityRadius I M p := by
  have hpos := convexityRadius_pos (I := I) p
  rcases eq_or_ne (convexityRadius I M p) ⊤ with htop | hne
  · exact ⟨R, hR, le_rfl, by simp [htop]⟩
  · let c := (convexityRadius I M p).toReal
    have hc_pos : 0 < c := ENNReal.toReal_pos hpos.ne' hne
    let r := min R (c / 2)
    refine ⟨r, lt_min hR (half_pos hc_pos), min_le_left _ _, ?_⟩
    rw [← ENNReal.ofReal_toReal hne]
    exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr
      ((min_le_right _ _).trans_lt (half_lt_self hc_pos))

/-- **Closure stability of local geodesic convexity**: if `C ⊆ M` is locally geodesically convex,
then `closure C` is locally geodesically convex. -/
theorem IsLocallyGeodesicConvex.closure {C : Set M} (hC : IsLocallyGeodesicConvex I C) :
    IsLocallyGeodesicConvex I (_root_.closure C) := by
  intro p hp_cl
  rw [closure_closure] at hp_cl
  obtain ⟨ε₀, hε₀_pos, hε₀_lt, hC_ball⟩ := hC p hp_cl
  let ρ_p := geodesicNormalRadius I M p
  have hρ_ev : {x : M | ρ_p / 2 < geodesicNormalRadius I M x} ∈ 𝓝 p :=
    (isOpen_lt continuous_const (continuous_geodesicNormalRadius (I := I) (M := M))).mem_nhds
      (half_lt_self (geodesicNormalRadius_pos p))
  obtain ⟨δ_ρ, hδ_ρ_pos, hδ_ρ_sub⟩ := Metric.mem_nhds_iff.mp hρ_ev
  let ε := min (ε₀ / 2) (min (δ_ρ / 2) (ρ_p / 6))
  have hε_pos : 0 < ε := lt_min (half_pos hε₀_pos)
    (lt_min (half_pos hδ_ρ_pos) (by linarith [geodesicNormalRadius_pos (I := I) p]))
  have hε_lt_ε₀ : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀_pos)
  have hε_lt_r : ENNReal.ofReal ε < convexityRadius I M p :=
    ((ENNReal.ofReal_lt_ofReal_iff hε₀_pos).mpr hε_lt_ε₀).trans hε₀_lt
  refine ⟨ε, hε_pos, hε_lt_r, ?_⟩
  have hball_strong : IsStronglyGeodesicConvex I (Metric.ball p ε) :=
    isStronglyGeodesicConvex_ball_of_lt_convexityRadius hε_pos hε_lt_r
  refine ⟨fun x ⟨hx_cl, hx_ball⟩ y ⟨hy_cl, hy_ball⟩ ↦ ?_,
    fun x hx y hy γ₁ γ₂ h1 h2 ↦ hball_strong.2 hx.2 hy.2 h1 h2⟩
  have hpair_V : ∀ a ∈ Metric.ball p ε, ∀ b ∈ Metric.ball p ε,
      (a, b) ∈ geodesicLogDomainPair I M := by
    intro a ha b hb
    have ha_δ : a ∈ Metric.ball p δ_ρ :=
      Metric.ball_subset_ball ((min_le_right _ _).trans ((min_le_left _ _).trans
        (half_le_self hδ_ρ_pos.le))) ha
    have hρ_a : ρ_p / 2 < geodesicNormalRadius I M a := hδ_ρ_sub ha_δ
    have hd_ab : dist a b < 2 * ε := by
      linarith [Metric.mem_ball.mp ha, Metric.mem_ball.mp hb, dist_triangle a p b, dist_comm b p]
    have h2ε_lt : 2 * ε < geodesicNormalRadius I M a := by
      have : ε ≤ ρ_p / 6 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    have hb_ball : b ∈ Metric.ball a (geodesicNormalRadius I M a) := by
      rw [Metric.mem_ball, dist_comm]; linarith
    obtain ⟨v, hv_mem, rfl⟩ :=
      mem_image_riemannianExp_ball_of_mem_ball (isNormalDomain_ball_geodesicNormalRadius a) hb_ball
    exact mem_geodesicLogDomainPair_iff.mpr ⟨v, mem_ball_zero_iff.mp hv_mem, rfl⟩
  obtain ⟨xn, hxn_mem, hxn_lim⟩ := mem_closure_iff_seq_limit.mp hx_cl
  obtain ⟨yn, hyn_mem, hyn_lim⟩ := mem_closure_iff_seq_limit.mp hy_cl
  have hxn_ev : ∀ᶠ n in atTop, xn n ∈ Metric.ball p ε :=
    hxn_lim.eventually (Metric.isOpen_ball.mem_nhds hx_ball)
  have hyn_ev : ∀ᶠ n in atTop, yn n ∈ Metric.ball p ε :=
    hyn_lim.eventually (Metric.isOpen_ball.mem_nhds hy_ball)
  obtain ⟨γ, hγ_min, hγ_ball⟩ := hball_strong.1 hx_ball hy_ball
  refine ⟨γ, hγ_min, fun t ht ↦ ⟨?_, hγ_ball ht⟩⟩
  have hxy_V := hpair_V x hx_ball y hy_ball
  let z0 := bundleLog I M (x, y)
  have hz0_mem : z0 ∈ geodesicExpDomainBundle I M := bundleLog_mem hxy_V
  have hz0_proj : z0.proj = x := bundleLog_proj hxy_V
  have hz0_exp : riemannianExp I M z0.proj z0.2 = y := riemannianExp_bundleLog hxy_V
  have hγ_eq : EqOn γ (fun s : ℝ ↦ riemannianExp I M z0.proj (s • z0.2)) (Icc 0 1) :=
    eqOn_riemannianExp_smul_of_mem_geodesicExpDomainBundle hz0_mem hγ_min.1
      (hγ_min.2.1.trans hz0_proj.symm)
      (hγ_min.2.2.1.trans hz0_exp.symm)
      (by rw [hz0_exp, hz0_proj, hγ_min.2.2.2])
  let zn : ℕ → TangentBundle I M := fun n ↦ bundleLog I M (xn n, yn n)
  have hzn_lim : Tendsto zn atTop (𝓝 z0) :=
    tendsto_bundleLog_of_mem_geodesicLogDomainPair hxy_V hxn_lim hyn_lim
  let wn : ℕ → TangentBundle I M := fun n ↦ TotalSpace.mk' E (zn n).proj (t • (zn n).2)
  let w0 : TangentBundle I M := TotalSpace.mk' E z0.proj (t • z0.2)
  have hw0_mem : w0 ∈ geodesicExpDomainBundle I M :=
    smul_mem_geodesicExpDomainBundle hz0_mem ht.1 ht.2
  have hsmul_cont : Continuous (fun z : TangentBundle I M ↦ TotalSpace.mk' E z.proj (t • z.2)) :=
    (contMDiff_const.smul_totalSpace (contMDiff_id (I := I.tangent) (n := 0))).continuous
  have hwn_lim : Tendsto wn atTop (𝓝 w0) := (hsmul_cont.tendsto z0).comp hzn_lim
  have hexp_cont : ContinuousAt (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.2) w0 :=
    (contMDiffOn_riemannianExp_tangentBundle.contMDiffAt
      (isOpen_setOfPred_mem_expDomain.mem_nhds
        (mem_expDomain_of_mem_geodesicExpDomainBundle hw0_mem))).continuousAt
  have hpt_lim : Tendsto (fun n ↦ riemannianExp I M (zn n).proj (t • (zn n).2)) atTop
      (𝓝 (γ t)) := by
    rw [hγ_eq ht]
    exact hexp_cont.tendsto.comp hwn_lim
  refine mem_closure_of_tendsto hpt_lim ?_
  filter_upwards [hxn_ev, hyn_ev] with n hxn_b hyn_b
  have hpair_n := hpair_V (xn n) hxn_b (yn n) hyn_b
  have hzn_mem : zn n ∈ geodesicExpDomainBundle I M := bundleLog_mem hpair_n
  have hzn_proj : (zn n).proj = xn n := bundleLog_proj hpair_n
  have hzn_exp : riemannianExp I M (zn n).proj (zn n).2 = yn n := riemannianExp_bundleLog hpair_n
  have hx_Cε₀ : xn n ∈ C ∩ Metric.ball p ε₀ :=
    ⟨hxn_mem n, Metric.ball_subset_ball hε_lt_ε₀.le hxn_b⟩
  have hy_Cε₀ : yn n ∈ C ∩ Metric.ball p ε₀ :=
    ⟨hyn_mem n, Metric.ball_subset_ball hε_lt_ε₀.le hyn_b⟩
  obtain ⟨γn, hγn_min, hγn_C⟩ := hC_ball.1 hx_Cε₀ hy_Cε₀
  have hγn_eq := eqOn_riemannianExp_smul_of_mem_geodesicExpDomainBundle hzn_mem hγn_min.1
    (hγn_min.2.1.trans hzn_proj.symm)
    (hγn_min.2.2.1.trans hzn_exp.symm)
    (by rw [hzn_exp, hzn_proj, hγn_min.2.2.2])
  have hval : riemannianExp I M (zn n).proj (t • (zn n).2) = γn t := (hγn_eq ht).symm
  rw [hval]
  exact (hγn_C ht).1

/-- Any sublevel set `{x | g x ≤ c}` of a geodesically convex function `g : M → ℝ` is locally
geodesically convex (every intersection `{g ≤ c} ∩ Metric.ball p r` for `r < r(p)` is strongly
geodesically convex). -/
theorem IsGeodesicConvexFun.isLocallyGeodesicConvex_sublevel {g : M → ℝ}
    (hg : IsGeodesicConvexFun I g) (c : ℝ) :
    IsLocallyGeodesicConvex I {x : M | g x ≤ c} := by
  intro p _
  obtain ⟨r, hr_pos, -, hr_lt⟩ := exists_pos_lt_convexityRadius_and_le (I := I) p one_pos
  have hball := isStronglyGeodesicConvex_ball_of_lt_convexityRadius hr_pos hr_lt
  refine ⟨r, hr_pos, hr_lt, ?_⟩
  refine ⟨fun x ⟨hxg, hxb⟩ y ⟨hyg, hyb⟩ ↦ ?_,
    fun x hx y hy γ₁ γ₂ h1 h2 ↦ hball.2 hx.2 hy.2 h1 h2⟩
  obtain ⟨γ, hγ_min, hγ_ball⟩ := hball.1 hxb hyb
  refine ⟨γ, hγ_min, fun t ht ↦ ⟨?_, hγ_ball ht⟩⟩
  have hconv := isGeodesicConvexFun_iff.mp hg zero_le_one hγ_min.1
  have hle := hconv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    (sub_nonneg.mpr ht.2) ht.1 (by ring)
  simp only [Function.comp_apply, smul_eq_mul, mul_zero, zero_add, mul_one,
    hγ_min.2.1, hγ_min.2.2.1] at hle
  have hxg' : g x ≤ c := hxg
  have hyg' : g y ≤ c := hyg
  have hbound : (1 - t) * g x + t * g y ≤ c := by
    calc (1 - t) * g x + t * g y ≤ (1 - t) * c + t * c :=
        add_le_add (mul_le_mul_of_nonneg_left hxg' (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left hyg' ht.1)
      _ = c := by ring
  exact hle.trans hbound

/-- Any intersection `⋂ i, {x | g i x ≤ c i}` of sublevel sets of geodesically convex functions is
locally geodesically convex. -/
theorem isLocallyGeodesicConvex_iInter_sublevel {ι : Type*} {g : ι → M → ℝ} {c : ι → ℝ}
    (hg : ∀ i, IsGeodesicConvexFun I (g i)) :
    IsLocallyGeodesicConvex I (⋂ i, {x : M | g i x ≤ c i}) := by
  intro p _
  obtain ⟨r, hr_pos, -, hr_lt⟩ := exists_pos_lt_convexityRadius_and_le (I := I) p one_pos
  have hball := isStronglyGeodesicConvex_ball_of_lt_convexityRadius hr_pos hr_lt
  refine ⟨r, hr_pos, hr_lt, ?_⟩
  refine ⟨fun x ⟨hxg, hxb⟩ y ⟨hyg, hyb⟩ ↦ ?_,
    fun x hx y hy γ₁ γ₂ h1 h2 ↦ hball.2 hx.2 hy.2 h1 h2⟩
  obtain ⟨γ, hγ_min, hγ_ball⟩ := hball.1 hxb hyb
  refine ⟨γ, hγ_min, fun t ht ↦ ⟨mem_iInter.mpr fun i ↦ ?_, hγ_ball ht⟩⟩
  have hconv := isGeodesicConvexFun_iff.mp (hg i) zero_le_one hγ_min.1
  have hle := hconv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    (sub_nonneg.mpr ht.2) ht.1 (by ring)
  simp only [Function.comp_apply, smul_eq_mul, mul_zero, zero_add, mul_one,
    hγ_min.2.1, hγ_min.2.2.1] at hle
  have hxi : g i x ≤ c i := mem_iInter.mp hxg i
  have hyi : g i y ≤ c i := mem_iInter.mp hyg i
  have hbound : (1 - t) * g i x + t * g i y ≤ c i := by
    calc (1 - t) * g i x + t * g i y ≤ (1 - t) * c i + t * c i :=
        add_le_add (mul_le_mul_of_nonneg_left hxi (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left hyi ht.1)
      _ = c i := by ring
  exact hle.trans hbound

end Whitehead

/-! ### 3. Concrete witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- On `EuclideanSpace ℝ (Fin 2)`, the closed unit ball is locally geodesically convex (via closure
stability of the open unit ball) and admits a uniform Cheeger–Gromoll radial monotonicity radius
`ε_A > 0`. -/
theorem exists_uniform_whitehead_euclidean2_witness :
    IsLocallyGeodesicConvex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
    ∃ ε_A : ℝ, 0 < ε_A ∧
      ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ENNReal.ofReal ε_A <
          convexityRadius 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) p := by
  have hopen : IsLocallyGeodesicConvex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (isStronglyGeodesicConvex_iff_convex_model_space.mpr (convex_ball 0 1)).isLocallyGeodesicConvex
  have hclosed : IsLocallyGeodesicConvex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    simpa [closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero] using hopen.closure
  obtain ⟨ε_A, hε_pos, hε_lt, -⟩ :=
    exists_pos_forall_strictMonoOn_dist_of_isCompact (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  exact ⟨hclosed, ε_A, hε_pos, hε_lt⟩

end Witnesses

end GeodesicConvex

end
