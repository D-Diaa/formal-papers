module

public import PaperLib.Geometry.Lorentzian.ContinuousLength

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
import TauCeti.Geometry.Manifold.IntegralCurve.Regularity
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Global Causality, Inextendible Curves, and Compact Length Bounds for `C^0` Spacetimes

This module establishes unit-speed `C¹` timelike integral curves and inextendible causal
extensions on complete `C^0` Lorentzian spacetimes, strong causality and global hyperbolicity
definitions (`IsC0CausalSpacetime`, `IsC0StronglyCausal`, `c0CausalDiamond`,
`IsC0GloballyHyperbolic`), and compact Riemannian and Lorentzian arc-length bounds.

## Main declarations

* `Lorentzian.exists_c0UnitSpeed_futureTimelike_curve_of_complete`,
  `Lorentzian.exists_c0Inextendible_extension_Ici`.
* `Lorentzian.IsC0CausalSpacetime`, `Lorentzian.IsC0StronglyCausal`,
  `Lorentzian.c0CausalDiamond`, `Lorentzian.IsC0GloballyHyperbolic`,
  `Lorentzian.IsC0StronglyCausal.isC0CausalSpacetime`.
* `Lorentzian.isLocalLipschitzCurveOn_absolutelyContinuousOnInterval_extChartAt`,
  `Lorentzian.norm_curveVelocity_toWithMetric_eq`,
  `Lorentzian.norm_curveVelocity_withMetric_le_of_lipschitzOnWith`,
  `Lorentzian.exists_nhds_pathELength_le_one`,
  `Lorentzian.exists_c0Length_bound_of_stronglyCausal_compact`,
  `Lorentzian.exists_metric_abs_le_mul_riemannian_of_isCompact`,
  `Lorentzian.c0LorentzianLength_le_mul_of_lipschitzOnWith_compact`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace Lorentzian

open TauCeti (WithMetric)

/-! ### 1. Unit-Speed `C¹` Timelike Integral Curves and Inextendible Causal Extensions -/

section TimelikeExtensions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local instance instT2SpaceWithMetricContGlobal
    {g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} [T2Space M] :
    T2Space (WithMetric g_R) := (WithMetric.homeomorph g_R).symm.t2Space

local instance instPreconnectedSpaceWithMetricContGlobal
    {g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    [PreconnectedSpace M] : PreconnectedSpace (WithMetric g_R) :=
  PreconnectedSpace.mk <| by
    rw [← (WithMetric.homeomorph g_R).symm.surjective.range_eq, ← image_univ]
    exact isPreconnected_univ.image _ (WithMetric.homeomorph g_R).symm.continuous.continuousOn

local instance instT3SpaceWithMetricContGlobal
    {g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} [T2Space M] :
    T3Space (WithMetric g_R) := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have : LocallyCompactSpace (WithMetric g_R) :=
    (WithMetric.homeomorph g_R).locallyCompactSpace_iff.mpr this
  infer_instance

private def c0UnitTimeField {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    TangentSpace I x :=
  (Real.sqrt (g_R.inner x (τ_or.timeField x) (τ_or.timeField x)))⁻¹ • τ_or.timeField x

omit [FiniteDimensional ℝ E] in
private theorem contMDiff_c0UnitTimeField {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    ContMDiff I I.tangent 1
      (fun x : M ↦ TotalSpace.mk' E x (c0UnitTimeField τ_or g_R x)) := by
  have hsq : ContMDiff I 𝓘(ℝ, ℝ) 1
      (fun x : M ↦ g_R.inner x (τ_or.timeField x) (τ_or.timeField x)) := by
    have hpair := (g_R.contMDiff.of_le (by simp)).clm_bundle_apply₂ τ_or.contMDiff τ_or.contMDiff
    exact fun x ↦ (contMDiffAt_totalSpace_iff.mp (hpair x)).2
  have hpos : ∀ x : M, 0 < g_R.inner x (τ_or.timeField x) (τ_or.timeField x) := fun x ↦
    g_R.pos x _ (τ_or.apply_ne_zero x)
  have hnorm : ContMDiff I 𝓘(ℝ, ℝ) 1
      (fun x : M ↦ Real.sqrt (g_R.inner x (τ_or.timeField x) (τ_or.timeField x))) := fun x ↦
    (Real.contDiffAt_sqrt (hpos x).ne').contMDiffAt.comp x (hsq x)
  exact (hnorm.inv₀ fun x ↦ (Real.sqrt_pos.mpr (hpos x)).ne').smul_section τ_or.contMDiff

omit [FiniteDimensional ℝ E] in
private theorem c0UnitTimeField_inner_self {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    g_R.inner x (c0UnitTimeField τ_or g_R x) (c0UnitTimeField τ_or g_R x) = 1 := by
  have hpos : 0 < g_R.inner x (τ_or.timeField x) (τ_or.timeField x) :=
    g_R.pos x _ (τ_or.apply_ne_zero x)
  simp only [c0UnitTimeField, map_smul, smul_apply, smul_eq_mul]
  calc (Real.sqrt (g_R.inner x (τ_or.timeField x) (τ_or.timeField x)))⁻¹ *
        ((Real.sqrt (g_R.inner x (τ_or.timeField x) (τ_or.timeField x)))⁻¹ *
          g_R.inner x (τ_or.timeField x) (τ_or.timeField x))
      = ((Real.sqrt (g_R.inner x (τ_or.timeField x) (τ_or.timeField x))) ^ 2)⁻¹ *
          g_R.inner x (τ_or.timeField x) (τ_or.timeField x) := by ring
    _ = (g_R.inner x (τ_or.timeField x) (τ_or.timeField x))⁻¹ *
          g_R.inner x (τ_or.timeField x) (τ_or.timeField x) := by rw [Real.sq_sqrt hpos.le]
    _ = 1 := inv_mul_cancel₀ hpos.ne'

omit [FiniteDimensional ℝ E] in
private theorem isC0FutureTimelikeVector_c0UnitTimeField
    {g : ContinuousNondegenerateMetric I M} (τ_or : C1TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    IsC0FutureTimelikeVector τ_or x (c0UnitTimeField τ_or g_R x) :=
  (τ_or.isC0FutureTimelikeVector_self x).smul
    (inv_pos.mpr (Real.sqrt_pos.mpr (g_R.pos x _ (τ_or.apply_ne_zero x))))

private theorem norm_curveVelocity_withMetric_eq_one_of_isMIntegralCurveOn
    {g : ContinuousNondegenerateMetric I M} (τ_or : C1TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {γ : ℝ → M} {s : Set ℝ} (hs : IsOpen s)
    (hγ : IsMIntegralCurveOn γ (c0UnitTimeField τ_or g_R) s)
    {t : ℝ} (ht : t ∈ s) :
    ‖TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t‖ = 1 := by
  have hhas_γ : HasMFDerivAt 𝓘(ℝ, ℝ) I γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (c0UnitTimeField τ_or g_R (γ t))) :=
    (hγ t ht).hasMFDerivAt (hs.mem_nhds ht)
  have hhas_w := (WithMetric.hasMFDerivAt_toWithMetric (γ t) (g := g_R)).comp t hhas_γ
  have hvel_w : TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t =
      c0UnitTimeField τ_or g_R (γ t) := by
    rw [← TauCeti.Manifold.curveVelocityWithin_univ]
    refine TauCeti.Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt ?_
      uniqueDiffWithinAt_univ
    exact hhas_w.hasMFDerivWithinAt.congr_mfderiv <| ContinuousLinearMap.ext fun z ↦ by
      change ContinuousLinearMap.id ℝ (TangentSpace I (γ t))
        ((1 : ℝ →L[ℝ] ℝ) z • c0UnitTimeField τ_or g_R (γ t)) =
        (1 : ℝ →L[ℝ] ℝ) z • c0UnitTimeField τ_or g_R (γ t)
      rfl
  have hsq : ‖TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_apply]
    change g_R.inner (γ t)
        (TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t)
        (TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t) = 1
    rw [hvel_w]
    exact c0UnitTimeField_inner_self τ_or g_R (γ t)
  nlinarith [norm_nonneg (TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t)]

omit [FiniteDimensional ℝ E] in
private theorem not_tendsto_atTop_of_c0UnitTimeField_isMIntegralCurve
    {g : ContinuousNondegenerateMetric I M} (τ_or : C1TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ (c0UnitTimeField τ_or g_R)) :
    ¬ ∃ p : M, Tendsto γ atTop (𝓝 p) := by
  rintro ⟨p, hp⟩
  let V := c0UnitTimeField τ_or g_R
  have hV := contMDiff_c0UnitTimeField τ_or g_R
  let e := trivializationAt E (fun y : M ↦ TangentSpace I y) p
  let ℓ : E →L[ℝ] ℝ := g_R.inner p (V p)
  let w : M → ℝ := fun x ↦ ℓ ((e (TotalSpace.mk' E x (V x))).2)
  have hw_contAt : ∀ x ∈ (chartAt H p).source, ContinuousAt w x := fun x hx ↦ by
    have hx_b : TotalSpace.mk' E x (V x) ∈ e.source := by
      rw [e.mem_source]; exact TangentBundle.trivializationAt_baseSet (I := I) p ▸ hx
    exact ℓ.continuous.continuousAt.comp ((continuousAt_snd.comp (e.continuousAt hx_b)).comp
      (f := fun y : M ↦ TotalSpace.mk' E y (V y)) hV.continuous.continuousAt)
  have hwp : w p = 1 := by
    change ℓ (e (TotalSpace.mk' E p (V p))).2 = 1
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e
        (TangentBundle.trivializationAt_baseSet (I := I) p ▸ mem_chart_source H p) (V p),
      TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self]
    exact c0UnitTimeField_inner_self τ_or g_R p
  have hev : ∀ᶠ x in 𝓝 p, x ∈ (chartAt H p).source ∧ 1 / 2 < w x :=
    Filter.Eventually.and (chart_source_mem_nhds H p)
      ((hw_contAt p (mem_chart_source H p)).eventually (Ioi_mem_nhds (by rw [hwp]; norm_num)))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hp.eventually hev)
  let u : ℝ → ℝ := fun t ↦ ℓ (extChartAt I p (γ t))
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hγ t).continuousAt
  have hu_deriv : ∀ t ≥ T₀, HasDerivAt u (w (γ t)) t := fun t ht ↦ by
    have hsrc : γ t ∈ (chartAt H p).source := (hT₀ t ht).1
    have hV_eq : TauCeti.Manifold.curveVelocity I γ t = V (γ t) := by
      rw [← TauCeti.Manifold.curveVelocityWithin_univ]
      exact TauCeti.Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt
        (hγ t).hasMFDerivWithinAt uniqueDiffWithinAt_univ
    have hd_chart : HasDerivAt (extChartAt I p ∘ γ)
        (mfderiv I 𝓘(ℝ, E) (extChartAt I p) (γ t) (V (γ t))) t := by
      rw [← hV_eq]
      exact TauCeti.Manifold.hasDerivAt_comp_curve (mdifferentiableAt_extChartAt hsrc)
        (TauCeti.Manifold.hasMFDerivAt_curveVelocity (hγ t).mdifferentiableAt)
    have heq : mfderiv I 𝓘(ℝ, E) (extChartAt I p) (γ t) (V (γ t)) =
        (e (TotalSpace.mk' E (γ t) (V (γ t)))).2 := by
      have hbase : γ t ∈ e.baseSet := TangentBundle.trivializationAt_baseSet (I := I) p ▸ hsrc
      rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hbase (V (γ t)),
        TangentBundle.continuousLinearMapAt_trivializationAt hsrc]
      rfl
    dsimp only [w, u]; rw [← heq]; exact ℓ.hasFDerivAt.comp_hasDerivAt t hd_chart
  have hbound : ∀ n : ℕ, u T₀ + (n : ℝ) / 2 ≤ u (T₀ + n) := fun n ↦ by
    have hint_w : IntervalIntegrable (fun t ↦ w (γ t)) volume T₀ (T₀ + n) :=
      ContinuousOn.intervalIntegrable_of_Icc (by linarith) fun t ht ↦
        ((hw_contAt (γ t) (hT₀ t ht.1).1).comp hγ_cont.continuousAt).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hu_deriv t ((uIcc_of_le (by linarith : T₀ ≤ T₀ + n) ▸ ht).1)) hint_w
    have hle : (n : ℝ) / 2 ≤ ∫ t in T₀..(T₀ + n), w (γ t) := by
      calc (n : ℝ) / 2 = ∫ _ in T₀..(T₀ + n), (1 / 2 : ℝ) := by
            simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]; ring
        _ ≤ ∫ t in T₀..(T₀ + n), w (γ t) := intervalIntegral.integral_mono_on (by linarith)
            intervalIntegrable_const hint_w fun t ht ↦ (hT₀ t ht.1).2.le
    linarith
  have hu_tend : Tendsto (fun n : ℕ ↦ u (T₀ + n)) atTop (𝓝 (ℓ (extChartAt I p p))) :=
    (ℓ.continuous.continuousAt.comp (continuousAt_extChartAt p)).tendsto.comp
      (hp.comp (tendsto_atTop_add_const_left atTop T₀ tendsto_natCast_atTop_atTop))
  have htop : Tendsto (fun n : ℕ ↦ u T₀ + (n : ℝ) / 2) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_div_const two_pos)
  exact not_tendsto_atTop_of_tendsto_nhds hu_tend (tendsto_atTop_mono hbound htop)

/-- On a spacetime with a continuous nondegenerate metric `g`, a `C¹` time orientation `τ_or`, and
a complete Riemannian metric `g_R`, through every point `q` there passes a globally `C¹`
unit-`g_R`-speed future-pointing timelike curve `γ : ℝ → M` (`γ 0 = q`) that is `1`-Lipschitz
on `[0, ∞)` into `WithMetric g_R`, has `pathELength` `ENNReal.ofReal (t - s)` for `0 ≤ s ≤ t`,
and does not converge as `t → +∞`. -/
theorem exists_c0UnitSpeed_futureTimelike_curve_of_complete
    [T2Space M] [PreconnectedSpace M] [I.Boundaryless]
    {g : ContinuousNondegenerateMetric I M} (τ_or : C1TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) :=
        TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R))
    (q : M) :
    ∃ γ : ℝ → M,
      γ 0 = q ∧ ContMDiff 𝓘(ℝ, ℝ) I 1 γ ∧
      (∀ a b : ℝ, a < b → IsC0FutureTimelikeCurveOn τ_or γ a b) ∧
      (let _ : MetricSpace (WithMetric g_R) :=
          TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R);
        LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ) (Ici 0)) ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t →
        Manifold.pathELength I (WithMetric.toWithMetric g_R ∘ γ) s t = ENNReal.ofReal (t - s)) ∧
      (∀ s : ℝ, ‖TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) s‖ = 1) ∧
      ¬ ∃ p : M, Tendsto γ atTop (𝓝 p) := by
  let _ : MetricSpace (WithMetric g_R) :=
    TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  have _ : ProperSpace (WithMetric g_R) := TauCeti.Manifold.properSpace_of_completeSpace I
  let V := c0UnitTimeField τ_or g_R
  have hV₁ : ContMDiff I I.tangent 1 (fun x : M ↦ TotalSpace.mk' E x (V x)) :=
    contMDiff_c0UnitTimeField τ_or g_R
  let J := maximalIntegralCurveInterval V q
  let γ := maximalIntegralCurve V q
  have h0J : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval hV₁.contMDiffAt
  have hγ_int : IsMIntegralCurveOn γ V J := isMIntegralCurveOn_maximalIntegralCurve hV₁
  have hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ J := by
    let _ : IsManifold I (0 + 1 : ℕ) M := IsManifold.of_le (n := ∞) (by simp)
    exact mod_cast TauCeti.Manifold.contMDiffOn_succ_of_isMIntegralCurveOn 0
      isOpen_maximalIntegralCurveInterval.uniqueDiffOn hγ_int
      (fun _ _ ↦ BoundarylessManifold.isInteriorPoint)
      (fun _ _ ↦ (hV₁.of_le (by simp)).contMDiffAt)
  have hlip_interval : ∀ {s : Set ℝ}, s.OrdConnected → s ⊆ J →
      LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ) s := fun hs hsub ↦
    TauCeti.IsRiemannianManifold.lipschitzOnWith_of_norm_curveVelocity_le hs
      (fun t ht ↦ ((WithMetric.contMDiff_toWithMetric (k := ∞) (γ t)).of_le (by simp)).comp t
        (hγ_sm.contMDiffAt (isOpen_maximalIntegralCurveInterval.mem_nhds (hsub ht))))
      (fun t ht ↦ (norm_curveVelocity_withMetric_eq_one_of_isMIntegralCurveOn τ_or g_R
        isOpen_maximalIntegralCurveInterval hγ_int (hsub ht)).le)
  have hnot_up : ¬ BddAbove J := fun hbdd ↦ by
    have hlub := isLUB_csSup ⟨0, h0J⟩ hbdd
    obtain ⟨_, _, hb0, _⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB hlub
    let K : Set M := WithMetric.ofWithMetric '' closedBall (WithMetric.toWithMetric g_R q) (sSup J)
    have hIoo_lt : ∀ᶠ t in 𝓝[<] (sSup J), t ∈ Ioo 0 (sSup J) := Ioo_mem_nhdsLT hb0
    obtain ⟨t, ht_oo, htK⟩ := (hIoo_lt.and
      (eventually_notMem_nhdsLT_maximalIntegralCurve hV₁ hlub
        ((isCompact_closedBall (WithMetric.toWithMetric g_R q) (sSup J)).image
          (WithMetric.continuous_ofWithMetric (g := g_R))))).exists
    obtain ⟨s, hsJ, hts, -⟩ := hlub.exists_between ht_oo.2
    have hdist := (hlip_interval ordConnected_Icc fun _ hr ↦
        ordConnected_maximalIntegralCurveInterval.out h0J hsJ ⟨hr.1, hr.2.trans hts.le⟩)
      (left_mem_Icc.mpr ht_oo.1.le) (right_mem_Icc.mpr ht_oo.1.le)
    rw [edist_dist, edist_dist, Function.comp_apply, Function.comp_apply,
      show γ 0 = q from maximalIntegralCurve_zero, ENNReal.coe_one, one_mul, Real.dist_eq,
      zero_sub, abs_neg, abs_of_nonneg ht_oo.1.le, ENNReal.ofReal_le_ofReal_iff ht_oo.1.le,
      dist_comm] at hdist
    exact htK ⟨WithMetric.toWithMetric g_R (γ t), hdist.trans ht_oo.2.le, rfl⟩
  have hnot_low : ¬ BddBelow J := fun hbdd ↦ by
    have hglb := isGLB_csInf ⟨0, h0J⟩ hbdd
    obtain ⟨_, _, ha0, _⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isGLB hglb
    let K : Set M := WithMetric.ofWithMetric '' closedBall (WithMetric.toWithMetric g_R q) (-sInf J)
    have hIoo_gt : ∀ᶠ t in 𝓝[>] (sInf J), t ∈ Ioo (sInf J) 0 := Ioo_mem_nhdsGT ha0
    obtain ⟨t, ht_oo, htK⟩ := (hIoo_gt.and
      (eventually_notMem_nhdsGT_maximalIntegralCurve hV₁ hglb
        ((isCompact_closedBall (WithMetric.toWithMetric g_R q) (-sInf J)).image
          (WithMetric.continuous_ofWithMetric (g := g_R))))).exists
    obtain ⟨s, hsJ, -, hst⟩ := hglb.exists_between ht_oo.1
    have hdist := (hlip_interval ordConnected_Icc fun _ hr ↦
        ordConnected_maximalIntegralCurveInterval.out hsJ h0J ⟨hst.le.trans hr.1, hr.2⟩)
      (right_mem_Icc.mpr ht_oo.2.le) (left_mem_Icc.mpr ht_oo.2.le)
    rw [edist_dist, edist_dist, Function.comp_apply, Function.comp_apply,
      show γ 0 = q from maximalIntegralCurve_zero, ENNReal.coe_one, one_mul, Real.dist_eq,
      zero_sub, abs_of_pos (neg_pos.mpr ht_oo.2),
      ENNReal.ofReal_le_ofReal_iff (neg_pos.mpr ht_oo.2).le, dist_comm] at hdist
    exact htK ⟨WithMetric.toWithMetric g_R (γ t), hdist.trans (neg_le_neg ht_oo.1.le), rfl⟩
  have hJ_univ : J = univ :=
    maximalIntegralCurveInterval_eq_univ_of_not_bddAbove_not_bddBelow hnot_up hnot_low
  have hγ_global : IsMIntegralCurve γ V :=
    TauCeti.isMIntegralCurve_maximalIntegralCurve_of_eq_univ hV₁ hJ_univ
  have hγ_cont : ContMDiff 𝓘(ℝ, ℝ) I 1 γ := contMDiffOn_univ.mp (hJ_univ ▸ hγ_sm)
  have htl : ∀ a b : ℝ, a < b → IsC0FutureTimelikeCurveOn τ_or γ a b := fun a b hab ↦
    (IsC0PiecewiseC1TimelikeCurveOn.of_contMDiffOn hab hγ_cont.contMDiffOn fun t ht ↦ by
      have hvel : TauCeti.Manifold.curveVelocityWithin I γ (Icc a b) t = V (γ t) := by
        rw [TauCeti.Manifold.curveVelocityWithin_subset (subset_univ (Icc a b))
          (uniqueDiffOn_Icc hab t ht)
          (hγ_cont.mdifferentiable (by simp) t).mdifferentiableWithinAt]
        exact TauCeti.Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt
          (hγ_global t).hasMFDerivWithinAt uniqueDiffWithinAt_univ
      rw [hvel]; exact isC0FutureTimelikeVector_c0UnitTimeField τ_or g_R (γ t)
    ).isC0FutureTimelikeCurveOn
  have hvel : ∀ r : ℝ, ‖TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) r‖ = 1 :=
    fun r ↦ norm_curveVelocity_withMetric_eq_one_of_isMIntegralCurveOn τ_or g_R isOpen_univ
      (hγ_global.isMIntegralCurveOn univ) (mem_univ r)
  exact ⟨γ, maximalIntegralCurve_zero, hγ_cont, htl,
    hlip_interval ordConnected_Ici (hJ_univ ▸ subset_univ _),
    fun _ _ _ _ ↦ TauCeti.Manifold.pathELength_eq_of_norm_curveVelocity_eq_one fun r _ ↦ hvel r,
    hvel, not_tendsto_atTop_of_c0UnitTimeField_isMIntegralCurve τ_or g_R hγ_global⟩

omit [FiniteDimensional ℝ E] in
private theorem lipschitzOnWith_one_union {Y : Type*} [PseudoMetricSpace Y]
    {f : ℝ → Y} {s₁ s₂ : Set ℝ} {b : ℝ} (hb₁ : b ∈ s₁) (hb₂ : b ∈ s₂)
    (hs₁ : ∀ x ∈ s₁, x ≤ b) (hs₂ : ∀ y ∈ s₂, b ≤ y)
    (h₁ : LipschitzOnWith 1 f s₁) (h₂ : LipschitzOnWith 1 f s₂) :
    LipschitzOnWith 1 f (s₁ ∪ s₂) := by
  have hcross : ∀ {u v : ℝ}, u ∈ s₁ → v ∈ s₂ → edist (f u) (f v) ≤ 1 * edist u v :=
    fun {u v} hu hv ↦ by
      have htri := (edist_triangle (f u) (f b) (f v)).trans (add_le_add (h₁ hu hb₁) (h₂ hb₂ hv))
      simp only [ENNReal.coe_one, one_mul, edist_dist] at htri ⊢
      rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg] at htri
      refine htri.trans_eq (congrArg ENNReal.ofReal ?_)
      rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hs₁ u hu)),
        abs_of_nonpos (sub_nonpos.mpr (hs₂ v hv)),
        abs_of_nonpos (sub_nonpos.mpr ((hs₁ u hu).trans (hs₂ v hv)))]
      ring
  rintro x (hx | hx) y (hy | hy)
  · exact h₁ hx hy
  · exact hcross hx hy
  · rw [edist_comm (f x) (f y), edist_comm x y]; exact hcross hy hx
  · exact h₂ hx hy

/-- Every `1`-Lipschitz unit-speed future-pointing causal curve `γ` on `[0, L]` (`L > 0`) in a
complete Riemannian spacetime extends to a future-inextendible `1`-Lipschitz unit-speed
future-pointing causal curve on `[0, ∞)`. -/
theorem exists_c0Inextendible_extension_Ici
    [T2Space M] [PreconnectedSpace M] [I.Boundaryless]
    {g : ContinuousNondegenerateMetric I M} (τ_or : C1TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) :=
        TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R))
    {γ : ℝ → M} {L : ℝ} (hL : 0 < L) (hγ : IsC0FutureCausalCurveOn τ_or γ 0 L)
    (hlip :
      let _ : MetricSpace (WithMetric g_R) :=
        TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ) (Icc 0 L))
    (hlen : ∀ s t, 0 ≤ s → s ≤ t → t ≤ L →
      Manifold.pathELength I (WithMetric.toWithMetric g_R ∘ γ) s t = ENNReal.ofReal (t - s)) :
    ∃ γ_ext : ℝ → M,
      EqOn γ_ext γ (Icc 0 L) ∧
      (∀ a b : ℝ, 0 ≤ a → a < b → IsC0FutureCausalCurveOn τ_or γ_ext a b) ∧
      (let _ : MetricSpace (WithMetric g_R) :=
          TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R);
        LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ_ext) (Ici 0)) ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t →
        Manifold.pathELength I (WithMetric.toWithMetric g_R ∘ γ_ext) s t = ENNReal.ofReal (t - s)) ∧
      ¬ ∃ p : M, Tendsto γ_ext atTop (𝓝 p) := by
  let _ : MetricSpace (WithMetric g_R) :=
    TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  obtain ⟨σ, hσ0, hσ_sm, hσ_tl, hσ_lip, _, hσ_vel, hσ_not⟩ :=
    exists_c0UnitSpeed_futureTimelike_curve_of_complete τ_or g_R hcomp (γ L)
  let γ_ext : ℝ → M := fun t ↦ if t ≤ L then γ t else σ (t - L)
  have heq_Icc : EqOn γ_ext γ (Icc 0 L) := fun _ ht ↦ ite_eq_left_iff.mpr fun h ↦ (h ht.2).elim
  have heq_Ici : EqOn γ_ext (fun t ↦ σ (t - L)) (Ici L) := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | hlt
    · simp [γ_ext, hσ0]
    · exact ite_eq_right_iff.mpr fun h ↦ (hlt.not_ge h).elim
  have hfc_right : ∀ a b : ℝ, L ≤ a → a < b → IsC0FutureCausalCurveOn τ_or γ_ext a b :=
    fun a b ha hab ↦ by
      have h1 := ((hσ_tl (a - L) (b - L) (sub_lt_sub_right hab L)).isC0FutureCausalCurveOn
        ).comp_add_const (c := -L)
      have h2 : IsC0FutureCausalCurveOn τ_or (fun t ↦ σ (t - L)) a b := by
        simpa only [← sub_eq_add_neg, sub_neg_eq_add, sub_add_cancel] using h1
      exact h2.congr (heq_Ici.mono fun _ ht ↦ ha.trans ht.1)
  have hfc_all : ∀ a b : ℝ, 0 ≤ a → a < b → IsC0FutureCausalCurveOn τ_or γ_ext a b :=
    fun a b ha hab ↦ by
      rcases le_or_gt b L with hbL | hLb
      · exact (hγ.mono ha hab hbL).congr (heq_Icc.mono (Icc_subset_Icc ha hbL))
      rcases le_or_gt L a with hLa | haL
      · exact hfc_right a b hLa hab
      · exact ((hγ.mono ha haL le_rfl).congr (heq_Icc.mono (Icc_subset_Icc_left ha))).trans
          (hfc_right L b le_rfl hLb)
  have hlip_ext : LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ_ext) (Ici 0) := by
    have hunion : Icc 0 L ∪ Ici L = Ici 0 := by
      ext t; simp only [mem_union, mem_Icc, mem_Ici]
      exact ⟨fun h ↦ h.elim (·.1) (fun ht ↦ hL.le.trans ht),
        fun ht ↦ (le_or_gt t L).imp (fun h ↦ ⟨ht, h⟩) (fun h ↦ h.le)⟩
    rw [← hunion]
    exact lipschitzOnWith_one_union (right_mem_Icc.mpr hL.le) self_mem_Ici
      (fun _ h ↦ h.2) (fun _ h ↦ h)
      (fun s hs t ht ↦ by simpa only [Function.comp_apply, heq_Icc hs, heq_Icc ht] using hlip hs ht)
      fun s hs t ht ↦ by
        simpa only [Function.comp_apply, heq_Ici hs, heq_Ici ht, edist_dist, Real.dist_eq,
          sub_sub_sub_cancel_right] using hσ_lip (sub_nonneg.mpr hs) (sub_nonneg.mpr ht)
  have hlen_right : ∀ s t : ℝ, L ≤ s → s ≤ t →
      Manifold.pathELength I (WithMetric.toWithMetric g_R ∘ γ_ext) s t = ENNReal.ofReal (t - s) :=
    fun s t hs hst ↦ by
      rcases hst.eq_or_lt with rfl | _
      · simp
      rw [Manifold.pathELength_congr_Ioo (I := I)
        (γ := WithMetric.toWithMetric g_R ∘ γ_ext)
        (γ' := WithMetric.toWithMetric g_R ∘ (fun u ↦ σ (u - L)))
        (a := s) (b := t) fun _ hr ↦ congrArg _ (heq_Ici (hs.trans hr.1.le))]
      refine TauCeti.Manifold.pathELength_eq_of_norm_curveVelocity_eq_one fun r _ ↦ ?_
      have hmd_σ : MDifferentiableAt 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_R ∘ σ) (r - L) :=
        ((WithMetric.hasMFDerivAt_toWithMetric (σ (r - L)) (g := g_R)).mdifferentiableAt).comp
          (r - L) (hσ_sm.mdifferentiable one_ne_zero (r - L))
      have hvel := TauCeti.Manifold.curveVelocity_comp (γ := WithMetric.toWithMetric g_R ∘ σ)
        ((hasDerivAt_id' r).sub_const L) hmd_σ
      change TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ fun u ↦ σ (u - L)) r =
        _ at hvel
      rw [hvel, one_smul]; exact hσ_vel (r - L)
  have hlen_ext : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      Manifold.pathELength I (WithMetric.toWithMetric g_R ∘ γ_ext) s t = ENNReal.ofReal (t - s) :=
    fun s t hs hst ↦ by
      rcases le_or_gt t L with htL | hLt
      · rw [Manifold.pathELength_congr (I := I) (γ := WithMetric.toWithMetric g_R ∘ γ_ext)
          (γ' := WithMetric.toWithMetric g_R ∘ γ) (a := s) (b := t)
          fun _ hr ↦ congrArg _ (heq_Icc ⟨hs.trans hr.1, hr.2.trans htL⟩)]
        exact hlen s t hs hst htL
      rcases le_or_gt L s with hLs | hsL
      · exact hlen_right s t hLs hst
      · rw [← Manifold.pathELength_add hsL.le hLt.le,
          Manifold.pathELength_congr (I := I) (γ := WithMetric.toWithMetric g_R ∘ γ_ext)
            (γ' := WithMetric.toWithMetric g_R ∘ γ) (a := s) (b := L)
            fun _ hr ↦ congrArg _ (heq_Icc ⟨hs.trans hr.1, hr.2⟩),
          hlen s L hs hsL.le le_rfl, hlen_right L t le_rfl hLt.le,
          ← ENNReal.ofReal_add (sub_nonneg.mpr hsL.le) (sub_nonneg.mpr hLt.le)]
        ring_nf
  refine ⟨γ_ext, heq_Icc, hfc_all, hlip_ext, hlen_ext, fun ⟨p, hp⟩ ↦ hσ_not ⟨p, ?_⟩⟩
  have hev : (fun u : ℝ ↦ γ_ext (u + L)) =ᶠ[atTop] σ :=
    eventually_atTop.mpr ⟨(1 : ℝ), fun u hu ↦ by simp [γ_ext, show ¬ u + L ≤ L by linarith]⟩
  exact (hp.comp (tendsto_atTop_add_const_right atTop L tendsto_id)).congr' hev

end TimelikeExtensions

/-! ### 2. Strong Causality, Global Hyperbolicity, and Compact Length Bounds -/

section CausalityAndBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContinuousNondegenerateMetric I M}

/-- A continuous Lorentzian spacetime with `C¹` time orientation `τ_or` is **causal** if it
admits no closed locally Lipschitz future-pointing causal curves. -/
def IsC0CausalSpacetime (τ_or : C1TimeOrientation g) : Prop :=
  ∀ (γ : ℝ → M) (a b : ℝ), IsC0FutureCausalCurveOn τ_or γ a b → γ a ≠ γ b

theorem isC0CausalSpacetime_def (τ_or : C1TimeOrientation g) :
    IsC0CausalSpacetime τ_or ↔
      ∀ (γ : ℝ → M) (a b : ℝ), IsC0FutureCausalCurveOn τ_or γ a b → γ a ≠ γ b := Iff.rfl

@[simp, grind =]
theorem isC0CausalSpacetime_iff (τ_or : C1TimeOrientation g) :
    IsC0CausalSpacetime τ_or ↔
      ∀ (γ : ℝ → M) (a b : ℝ), IsC0FutureCausalCurveOn τ_or γ a b → γ a ≠ γ b := Iff.rfl

/-- A continuous Lorentzian spacetime with `C¹` time orientation `τ_or` is **strongly causal** if
every point `p` has arbitrarily small neighborhoods `V ⊆ U` such that every locally Lipschitz
future-pointing causal curve starting and ending in `V` stays inside `U`. -/
def IsC0StronglyCausal (τ_or : C1TimeOrientation g) : Prop :=
  ∀ p : M, ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧
    ∀ (γ : ℝ → M) (a b : ℝ), IsC0FutureCausalCurveOn τ_or γ a b →
      γ a ∈ V → γ b ∈ V → MapsTo γ (Icc a b) U

theorem isC0StronglyCausal_def (τ_or : C1TimeOrientation g) :
    IsC0StronglyCausal τ_or ↔
      ∀ p : M, ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧
        ∀ (γ : ℝ → M) (a b : ℝ), IsC0FutureCausalCurveOn τ_or γ a b →
          γ a ∈ V → γ b ∈ V → MapsTo γ (Icc a b) U := Iff.rfl

@[simp, grind =]
theorem isC0StronglyCausal_iff (τ_or : C1TimeOrientation g) :
    IsC0StronglyCausal τ_or ↔
      ∀ p : M, ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧
        ∀ (γ : ℝ → M) (a b : ℝ), IsC0FutureCausalCurveOn τ_or γ a b →
          γ a ∈ V → γ b ∈ V → MapsTo γ (Icc a b) U := Iff.rfl

/-- The **causal diamond** `J^+(p) ∩ J^-(q)` between `p` and `q` for `τ_or`. -/
def c0CausalDiamond (τ_or : C1TimeOrientation g) (p q : M) : Set M :=
  c0CausalFuture τ_or p ∩ c0CausalPast τ_or q

theorem c0CausalDiamond_def (τ_or : C1TimeOrientation g) (p q : M) :
    c0CausalDiamond τ_or p q = c0CausalFuture τ_or p ∩ c0CausalPast τ_or q := by rfl

@[simp, grind =]
theorem mem_c0CausalDiamond_iff (τ_or : C1TimeOrientation g) (p q z : M) :
    z ∈ c0CausalDiamond τ_or p q ↔ z ∈ c0CausalFuture τ_or p ∧ z ∈ c0CausalPast τ_or q := Iff.rfl

/-- A continuous Lorentzian spacetime with `C¹` time orientation `τ_or` is **globally hyperbolic**
if it is causal and every causal diamond `c0CausalDiamond τ_or p q` is compact. -/
def IsC0GloballyHyperbolic (τ_or : C1TimeOrientation g) : Prop :=
  IsC0CausalSpacetime τ_or ∧ ∀ p q : M, IsCompact (c0CausalDiamond τ_or p q)

theorem isC0GloballyHyperbolic_def (τ_or : C1TimeOrientation g) :
    IsC0GloballyHyperbolic τ_or ↔
      IsC0CausalSpacetime τ_or ∧ ∀ p q : M, IsCompact (c0CausalDiamond τ_or p q) := Iff.rfl

@[simp, grind =]
theorem isC0GloballyHyperbolic_iff (τ_or : C1TimeOrientation g) :
    IsC0GloballyHyperbolic τ_or ↔
      IsC0CausalSpacetime τ_or ∧ ∀ p q : M, IsCompact (c0CausalDiamond τ_or p q) := Iff.rfl

/-- Strong causality implies causality on Hausdorff continuous Lorentzian spacetimes, since a
future-pointing causal curve cannot be constant on a nondegenerate interval `[a, b]`. -/
theorem IsC0StronglyCausal.isC0CausalSpacetime [T2Space M] {τ_or : C1TimeOrientation g}
    (hsc : IsC0StronglyCausal τ_or) : IsC0CausalSpacetime τ_or := by
  intro γ a b hγ hab
  have hconst : EqOn γ (fun _ ↦ γ a) (Icc a b) := fun t ht ↦ by
    by_contra hne
    obtain ⟨V, hV_nhds, -, hstay⟩ :=
      hsc (γ a) ({γ t}ᶜ) (isClosed_singleton.compl_mem_nhds (Ne.symm hne))
    have haV : γ a ∈ V := mem_of_mem_nhds hV_nhds
    exact hstay γ a b hγ haV (hab ▸ haV) ht rfl
  have : (ae (MeasureTheory.volume.restrict (Ioo a b))).NeBot := ae_neBot.mpr (by
    simpa [Measure.restrict_apply measurableSet_Ioo, Real.volume_Ioo] using sub_pos.mpr hγ.lt)
  have hae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Ioo a b)), False := by
    have hae_fc := (isC0FutureCausalCurveOn_iff τ_or γ a b).mp hγ |>.2.2
    filter_upwards [ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hae_fc,
      ae_restrict_mem measurableSet_Ioo] with t ⟨_, hfc⟩ ht
    exact hfc.ne_zero ((eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2)
      hconst).curveVelocity_eq.trans (TauCeti.Manifold.curveVelocity_const _))
  exact hae.exists.choose_spec

/-- Reading a locally Lipschitz curve `γ` in a chart containing `γ([s₁, s₂])` yields an
absolutely continuous coordinate map on `[s₁, s₂]`. -/
theorem isLocalLipschitzCurveOn_absolutelyContinuousOnInterval_extChartAt [I.Boundaryless]
    {γ : ℝ → M} {a b s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (hsub : Icc s₁ s₂ ⊆ Icc a b)
    (hγ : TauCeti.Manifold.IsLocalLipschitzCurveOn I γ (Icc a b)) {x₀ : M}
    (hsrc : MapsTo γ (Icc s₁ s₂) (chartAt H x₀).source) :
    AbsolutelyContinuousOnInterval (extChartAt I x₀ ∘ γ) s₁ s₂ := by
  have hγ' := (TauCeti.Manifold.isLocalLipschitzCurveOn_iff I _ _).mp (hγ.mono hsub)
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hloc : ∀ t₀ ∈ Icc s₁ s₂, ∃ K : ℝ≥0, ∃ u ∈ 𝓝[Icc s₁ s₂] t₀,
      LipschitzOnWith K (extChartAt I x₀ ∘ γ) u := fun t₀ ht₀ ↦ by
    obtain ⟨u, C₀, hu, hmaps, hlip₀⟩ := hγ'.2 t₀ ht₀
    have hcomp_cd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1
        (extChartAt I x₀ ∘ (extChartAt I (γ t₀)).symm) (extChartAt I (γ t₀) (γ t₀)) :=
      (contMDiffAt_extChartAt' (I := I) (by simpa using hsrc ht₀)).comp _
        ((contMDiffWithinAt_extChartAt_symm_target_self (γ t₀)).contMDiffAt
          (extChartAt_target_mem_nhds (γ t₀)))
    obtain ⟨K₁, V, hV, hlip₁⟩ := hcomp_cd.contDiffAt.exists_lipschitzOnWith
    refine ⟨K₁ * C₀, _, nhdsWithin_le_of_mem hu (inter_mem self_mem_nhdsWithin
      ((hlip₀.continuousOn t₀ (mem_of_mem_nhdsWithin ht₀ hu)).preimage_mem_nhdsWithin hV)),
      fun s hsm t htm ↦ ?_⟩
    have hinv {q} (hq : q ∈ u) :
        (extChartAt I x₀ ∘ (extChartAt I (γ t₀)).symm) (extChartAt I (γ t₀) (γ q)) =
          (extChartAt I x₀ ∘ γ) q := by
      simp only [Function.comp_apply, (extChartAt I (γ t₀)).left_inv (hmaps hq)]
    rw [← hinv hsm.1, ← hinv htm.1]
    exact (hlip₁ hsm.2 htm.2).trans <|
      (mul_le_mul_of_nonneg_left (hlip₀ hsm.1 htm.1) zero_le).trans_eq
        (by rw [ENNReal.coe_mul, mul_assoc])
  obtain ⟨K, hlip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc hloc
  rw [← uIcc_of_le hs] at hlip
  exact hlip.absolutelyContinuousOnInterval

/-- The Riemannian velocity norm of `WithMetric.toWithMetric g_R ∘ γ` equals
`Real.sqrt (g_R.inner (γ t) (curveVelocity I γ t) (curveVelocity I γ t))`. -/
theorem norm_curveVelocity_toWithMetric_eq [FiniteDimensional ℝ E]
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (γ : ℝ → M) (t : ℝ) :
    ‖TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t‖ =
      Real.sqrt (g_R.inner (γ t) (TauCeti.Manifold.curveVelocity I γ t)
        (TauCeti.Manifold.curveVelocity I γ t)) := by
  let γ_w : ℝ → WithMetric g_R := WithMetric.toWithMetric g_R ∘ γ
  have hmd_iff : MDifferentiableAt 𝓘(ℝ, ℝ) I γ_w t ↔ MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
    ⟨fun h ↦ (WithMetric.hasMFDerivAt_ofWithMetric (γ_w t)).mdifferentiableAt.comp t h,
     fun h ↦ (WithMetric.hasMFDerivAt_toWithMetric (γ t)).mdifferentiableAt.comp t h⟩
  by_cases hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t
  · have hv : TauCeti.Manifold.curveVelocity I γ_w t =
        mfderiv I I (WithMetric.toWithMetric g_R) (γ t)
          (TauCeti.Manifold.curveVelocity I γ t) := by
      rw [TauCeti.Manifold.curveVelocity_apply, TauCeti.Manifold.curveVelocity_apply,
        mfderiv_comp t (WithMetric.hasMFDerivAt_toWithMetric (γ t)).mdifferentiableAt hmd]
      rfl
    have hv_of : mfderiv I I WithMetric.ofWithMetric (γ_w t)
        (TauCeti.Manifold.curveVelocity I γ_w t) = TauCeti.Manifold.curveVelocity I γ t := by
      rw [hv]; exact WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric (γ t) _
    rw [norm_eq_sqrt_real_inner, WithMetric.inner_def, hv_of]; rfl
  · have hv1 : TauCeti.Manifold.curveVelocity I γ_w t = 0 := by
      rw [TauCeti.Manifold.curveVelocity_apply,
        mfderiv_zero_of_not_mdifferentiableAt (hmd_iff.not.mpr hmd)]; rfl
    have hv2 : TauCeti.Manifold.curveVelocity I γ t = 0 := by
      rw [TauCeti.Manifold.curveVelocity_apply, mfderiv_zero_of_not_mdifferentiableAt hmd]; rfl
    rw [hv1, hv2]; simp

/-- If `γ_w : ℝ → WithMetric g_R` is `K`-Lipschitz on `[a, b]` and differentiable at `t ∈ (a, b)`,
then its Riemannian velocity norm at `t` is bounded above by `K`. -/
theorem norm_curveVelocity_withMetric_le_of_lipschitzOnWith [FiniteDimensional ℝ E]
    [T2Space M] [PreconnectedSpace M]
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {γ_w : ℝ → WithMetric g_R} {a b t : ℝ} {K : ℝ≥0}
    (hlip :
      let _ : MetricSpace (WithMetric g_R) :=
        TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      LipschitzOnWith K γ_w (Icc a b))
    (ht : t ∈ Ioo a b) (hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ_w t) :
    ‖TauCeti.Manifold.curveVelocity I γ_w t‖ ≤ K := by
  let _ : MetricSpace (WithMetric g_R) :=
    TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  rcases eq_or_lt_of_le K.coe_nonneg with hK0 | hKpos
  · have hK0' : K = 0 := NNReal.coe_eq_zero.mp hK0.symm
    have hconst : γ_w =ᶠ[𝓝 t] fun _ ↦ γ_w t := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      have hd := hlip ⟨ht.1.le, ht.2.le⟩ hs
      rw [hK0', ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero, edist_eq_zero] at hd
      exact hd.symm
    rw [hconst.curveVelocity_eq, TauCeti.Manifold.curveVelocity_const, norm_zero]
    linarith [K.coe_nonneg]
  · have hrpos : 0 < r := hKpos.trans hr
    have hev := TauCeti.Manifold.eventually_enorm_apply_extChartAt_sub_le (I := I) (γ_w t)
      ((one_lt_div hKpos).mpr hr) (F := TangentSpace I (γ_w t))
    have hcomp : Tendsto (fun h : ℝ ↦ γ_w (t + h)) (𝓝[>] (0 : ℝ)) (𝓝 (γ_w t)) :=
      (hmd.continuousAt.tendsto.comp
        ((continuous_const_add t).tendsto' 0 t (add_zero t))).mono_left nhdsWithin_le_nhds
    have hmem : ∀ᶠ h : ℝ in 𝓝[>] 0, t + h ∈ Icc a b := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.2)] with h hh
      exact ⟨by linarith [ht.1, hh.1], by linarith [hh.2]⟩
    have hchart : HasDerivAt (extChartAt I (γ_w t) ∘ γ_w)
        (TauCeti.Manifold.curveVelocity I γ_w t) t :=
      TauCeti.Manifold.hasDerivAt_extChartAt_comp_curve
        (TauCeti.Manifold.hasMFDerivAt_curveVelocity hmd)
    let L : E →L[ℝ] TangentSpace I (γ_w t) :=
      (LinearMap.id : E →ₗ[ℝ] TangentSpace I (γ_w t)).toContinuousLinearMap
    have hslope : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • L (extChartAt I (γ_w t) (γ_w (t + h)) -
        extChartAt I (γ_w t) (γ_w t))‖)
        (𝓝[>] 0) (𝓝 ‖TauCeti.Manifold.curveVelocity I γ_w t‖) := by
      have htr : Tendsto (fun h : ℝ ↦ slope (extChartAt I (γ_w t) ∘ γ_w) t (t + h))
          (𝓝[>] 0) (𝓝 (TauCeti.Manifold.curveVelocity I γ_w t)) :=
        (hasDerivAt_iff_tendsto_slope.mp hchart).comp <|
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((continuous_const_add t).tendsto' 0 t (add_zero t) |>.mono_left nhdsWithin_le_nhds)
            (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ by
              simp only [mem_compl_iff, mem_singleton_iff]; linarith)
      have htr' := (L.continuous.continuousAt.tendsto.comp htr).norm
      have hL_eq : L (TauCeti.Manifold.curveVelocity I γ_w t) =
          TauCeti.Manifold.curveVelocity I γ_w t := rfl
      rw [hL_eq] at htr'
      simpa only [Function.comp_apply, slope_def_module, add_sub_cancel_left, L.map_smul] using htr'
    refine le_of_tendsto hslope ?_
    filter_upwards [hcomp.eventually hev, hmem, self_mem_nhdsWithin] with h hh hth (hpos : 0 < h)
    have hbound := hh (ContinuousLinearMap.id ℝ (TangentSpace I (γ_w t)))
    have hdist : edist (γ_w t) (γ_w (t + h)) ≤ (K : ℝ≥0∞) * ENNReal.ofReal h := by
      refine (hlip ⟨ht.1.le, ht.2.le⟩ hth).trans ?_
      rw [edist_dist, Real.dist_eq, show t - (t + h) = -h by ring, abs_neg, abs_of_pos hpos]
    have hid_le : ‖ContinuousLinearMap.id ℝ (TangentSpace I (γ_w t))‖ₑ ≤ 1 := by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr ContinuousLinearMap.norm_id_le
    have hle : ‖L (extChartAt I (γ_w t) (γ_w (t + h)) -
        extChartAt I (γ_w t) (γ_w t))‖ₑ ≤ ENNReal.ofReal (r * h) := by
      have hL_ap : ∀ z : E,
          ContinuousLinearMap.id ℝ (TangentSpace I (γ_w t)) z = L z := fun _ ↦ rfl
      have h1 : ‖L (extChartAt I (γ_w t) (γ_w (t + h)) -
            extChartAt I (γ_w t) (γ_w t))‖ₑ ≤
          ENNReal.ofReal (r / K) * 1 * ((K : ℝ≥0∞) * ENNReal.ofReal h) := by
        calc ‖L (extChartAt I (γ_w t) (γ_w (t + h)) - extChartAt I (γ_w t) (γ_w t))‖ₑ
            ≤ ENNReal.ofReal (r / K) *
                ‖ContinuousLinearMap.id ℝ (TangentSpace I (γ_w t))‖ₑ *
                edist (γ_w t) (γ_w (t + h)) := by
              simpa only [hL_ap] using hbound
          _ ≤ ENNReal.ofReal (r / K) * 1 * ((K : ℝ≥0∞) * ENNReal.ofReal h) := by gcongr
      refine h1.trans_eq ?_
      rw [mul_one, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, div_mul_cancel₀ _ hKpos.ne']
    have hle' : ‖L (extChartAt I (γ_w t) (γ_w (t + h)) -
        extChartAt I (γ_w t) (γ_w t))‖ ≤ r * h := by
      rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (mul_pos hrpos hpos).le] at hle; exact hle
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    calc h⁻¹ * ‖L (extChartAt I (γ_w t) (γ_w (t + h)) - extChartAt I (γ_w t) (γ_w t))‖
        ≤ h⁻¹ * (r * h) := mul_le_mul_of_nonneg_left hle' (inv_nonneg.mpr hpos.le)
      _ = r := by field_simp [hpos.ne']

/-- Near any point `x₀`, there exists an open neighborhood `U` on which every locally Lipschitz
future-pointing causal curve has `g_R`-arc length at most `1`. -/
theorem exists_nhds_pathELength_le_one [FiniteDimensional ℝ E] [I.Boundaryless]
    (hg : g.IsLorentzian) (τ_or : C1TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x₀ : M) :
    ∃ U ∈ 𝓝 x₀, IsOpen U ∧ ∀ (γ : ℝ → M) (a b : ℝ),
      IsC0FutureCausalCurveOn τ_or γ a b → MapsTo γ (Icc a b) U →
      Manifold.pathELength I (WithMetric.toWithMetric g_R ∘ γ) a b ≤ 1 := by
  obtain ⟨U₀, c₁, hU₀_nhds, hU₀_src, hc₁_pos, hcone⟩ :=
    exists_nhds_c0Chart_cone_bounds hg τ_or g_R x₀ one_pos
  let ℓ : E →L[ℝ] ℝ := -(g x₀ (τ_or x₀))
  let W : Set M := {y : M | |ℓ (extChartAt I x₀ y - extChartAt I x₀ x₀)| < c₁ / 2}
  have hW_nhds : W ∈ 𝓝 x₀ :=
    (continuous_abs.continuousAt.comp (ℓ.continuous.continuousAt.comp
      ((continuousAt_extChartAt x₀).sub continuousAt_const))).eventually
      (Iio_mem_nhds (by simp [half_pos hc₁_pos]))
  let U : Set M := interior (U₀ ∩ W)
  refine ⟨U, interior_mem_nhds.mpr (inter_mem hU₀_nhds hW_nhds), isOpen_interior,
    fun γ a b hγ hmaps ↦ ?_⟩
  have hmaps_U₀ : MapsTo γ (Icc a b) U₀ :=
    hmaps.mono_right (interior_subset.trans inter_subset_left)
  have hmaps_W : MapsTo γ (Icc a b) W :=
    hmaps.mono_right (interior_subset.trans inter_subset_right)
  let φ : ℝ → E := extChartAt I x₀ ∘ γ
  have hAC := isLocalLipschitzCurveOn_absolutelyContinuousOnInterval_extChartAt hγ.lt.le Subset.rfl
    hγ.isLocalLipschitzCurveOn (hmaps_U₀.mono_right hU₀_src)
  have hint_deriv := hAC.intervalIntegrable_deriv_of_finiteDimensional
  have hint_ℓ : IntegrableOn (fun r ↦ c₁⁻¹ * ℓ (deriv φ r)) (Ioo a b) volume :=
    ((ℓ.integrable_comp ((intervalIntegrable_iff_integrableOn_Ioc_of_le hγ.lt.le).mp
      hint_deriv)).const_mul c₁⁻¹).mono_measure
      (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl)
  have hae_le_real : ∀ᵐ r ∂(volume.restrict (Ioo a b)),
      ‖mfderiv 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_R ∘ γ) r 1‖ ≤ c₁⁻¹ * ℓ (deriv φ r) ∧
      0 ≤ c₁⁻¹ * ℓ (deriv φ r) := by
    have hae_fc := ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
      ((isC0FutureCausalCurveOn_iff τ_or γ a b).mp hγ).2.2
    filter_upwards [hae_fc, ae_restrict_mem measurableSet_Ioo] with r ⟨hmd, hfc⟩ hr_oo
    have hr_cc : r ∈ Icc a b := Ioo_subset_Icc_self hr_oo
    have hd : HasDerivAt φ
        (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (γ r) (TauCeti.Manifold.curveVelocity I γ r)) r :=
      TauCeti.Manifold.hasDerivAt_comp_curve
        (mdifferentiableAt_extChartAt (hU₀_src (hmaps_U₀ hr_cc)))
        (TauCeti.Manifold.hasMFDerivAt_curveVelocity hmd)
    have hcone_r := (hcone (γ r) (hmaps_U₀ hr_cc) (TauCeti.Manifold.curveVelocity I γ r) hfc).1
    have hnorm_eq : ‖mfderiv 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_R ∘ γ) r 1‖ =
        Real.sqrt (g_R.inner (γ r) (TauCeti.Manifold.curveVelocity I γ r)
          (TauCeti.Manifold.curveVelocity I γ r)) := by
      have h_eq := norm_curveVelocity_toWithMetric_eq g_R γ r
      rw [TauCeti.Manifold.curveVelocity_apply] at h_eq; exact h_eq
    rw [hd.deriv]
    have hinv : ‖mfderiv 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_R ∘ γ) r 1‖ ≤
        c₁⁻¹ * ℓ (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (γ r)
          (TauCeti.Manifold.curveVelocity I γ r)) := by
      rw [hnorm_eq]
      change c₁ * _ ≤ ℓ _ at hcone_r
      exact (le_inv_mul_iff₀ hc₁_pos).mpr hcone_r
    exact ⟨hinv, le_trans (norm_nonneg _) hinv⟩
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
  refine (lintegral_mono_ae (f := fun r ↦ ‖mfderiv 𝓘(ℝ, ℝ) I
      (WithMetric.toWithMetric g_R ∘ γ) r 1‖ₑ)
    (g := fun r ↦ ENNReal.ofReal (c₁⁻¹ * ℓ (deriv φ r)))
    (hae_le_real.mono fun _ ⟨h1, _⟩ ↦ by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal h1)).trans ?_
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_ℓ (hae_le_real.mono fun _ h ↦ h.2),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hγ.lt.le,
    intervalIntegral.integral_const_mul, ℓ.intervalIntegral_comp_comm hint_deriv,
    hAC.integral_deriv_eq_sub_of_finiteDimensional]
  have hℓ_sub : ℓ (φ b - φ a) ≤ c₁ := by
    rw [show φ b - φ a = (φ b - extChartAt I x₀ x₀) - (φ a - extChartAt I x₀ x₀) by abel, map_sub]
    calc ℓ (φ b - extChartAt I x₀ x₀) - ℓ (φ a - extChartAt I x₀ x₀)
        ≤ |ℓ (φ b - extChartAt I x₀ x₀)| + |ℓ (φ a - extChartAt I x₀ x₀)| := by
          linarith [le_abs_self (ℓ (φ b - extChartAt I x₀ x₀)),
            neg_le_abs (ℓ (φ a - extChartAt I x₀ x₀))]
      _ ≤ c₁ / 2 + c₁ / 2 := add_le_add (hmaps_W (right_mem_Icc.mpr hγ.lt.le)).le
            (hmaps_W (left_mem_Icc.mpr hγ.lt.le)).le
      _ = c₁ := add_halves c₁
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hℓ_sub
    (inv_nonneg.mpr hc₁_pos.le))).trans_eq (by rw [inv_mul_cancel₀ hc₁_pos.ne', ENNReal.ofReal_one])

/-- In a strongly causal continuous Lorentzian spacetime, every compact set `K` admits a uniform
finite upper bound `N : ℕ` on the `g_R`-arc length of all locally Lipschitz future-pointing
causal curves remaining inside `K`. -/
theorem exists_c0Length_bound_of_stronglyCausal_compact [FiniteDimensional ℝ E] [I.Boundaryless]
    (hg : g.IsLorentzian) (τ_or : C1TimeOrientation g) (hsc : IsC0StronglyCausal τ_or)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {K : Set M} (hK : IsCompact K) :
    ∃ N : ℕ, ∀ (γ : ℝ → M) (a b : ℝ), IsC0FutureCausalCurveOn τ_or γ a b →
      MapsTo γ (Icc a b) K → Manifold.pathELength I (WithMetric.toWithMetric g_R ∘ γ) a b ≤ N := by
  classical
  have hcover : ∀ x : M, ∃ U V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∀ (γ : ℝ → M) (a b : ℝ), IsC0FutureCausalCurveOn τ_or γ a b →
        γ a ∈ V → γ b ∈ V → MapsTo γ (Icc a b) U ∧
        Manifold.pathELength I (WithMetric.toWithMetric g_R ∘ γ) a b ≤ 1 := fun x ↦ by
    obtain ⟨U, hU_nhds, _, hU_len⟩ := exists_nhds_pathELength_le_one hg τ_or g_R x
    obtain ⟨V', hV'_nhds, hV'_sub, hV'_stay⟩ := hsc x U hU_nhds
    refine ⟨U, interior V', isOpen_interior, mem_interior_iff_mem_nhds.mpr hV'_nhds,
      interior_subset.trans hV'_sub, fun γ a b hγ ha hb ↦ ?_⟩
    have hmaps := hV'_stay γ a b hγ (interior_subset ha) (interior_subset hb)
    exact ⟨hmaps, hU_len γ a b hγ hmaps⟩
  choose U V hV_open hxV hVU hV_prop using hcover
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover V hV_open fun x _ ↦ mem_iUnion.mpr ⟨x, hxV x⟩
  refine ⟨S.card, ?_⟩
  have hind : ∀ (n : ℕ) (S' : Finset M), S'.card ≤ n →
      ∀ (γ : ℝ → M) (a b : ℝ), IsC0FutureCausalCurveOn τ_or γ a b →
        MapsTo γ (Icc a b) (⋃ x ∈ S', V x) →
        Manifold.pathELength I (WithMetric.toWithMetric g_R ∘ γ) a b ≤ n := by
    intro n
    induction n with
    | zero =>
      intro S' hcard γ a b hγ hmaps
      rw [Nat.le_zero, Finset.card_eq_zero] at hcard; subst hcard
      have h0 := hmaps (left_mem_Icc.mpr hγ.lt.le); simp at h0
    | succ n ih =>
      intro S' hcard γ a b hγ hmaps
      obtain ⟨x₀, hx₀S', hγaV⟩ := mem_iUnion₂.mp (hmaps (left_mem_Icc.mpr hγ.lt.le))
      let Tset : Set ℝ := {t ∈ Icc a b | γ t ∈ V x₀}
      have haT : a ∈ Tset := ⟨left_mem_Icc.mpr hγ.lt.le, hγaV⟩
      have hTbdd : BddAbove Tset := ⟨b, fun _ ht ↦ ht.1.2⟩
      let t₁ : ℝ := sSup Tset
      have ht₁_le : t₁ ≤ b := csSup_le ⟨a, haT⟩ fun _ ht ↦ ht.1.2
      have hexit_right : ∀ {c : ℝ}, a ≤ c → c < b → γ c ∈ V x₀ →
          ∃ t₂ ∈ Tset, c < t₂ := fun {c} hac hcb hcV ↦ by
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp
          ((hγ.continuousOn c ⟨hac, hcb.le⟩).preimage_mem_nhdsWithin ((hV_open x₀).mem_nhds hcV))
        let t₂ : ℝ := min b (c + δ / 2)
        have hc_lt : c < t₂ := lt_min hcb (by linarith)
        have hball : t₂ ∈ Metric.ball c δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hc_lt.le)]
          linarith [min_le_right b (c + δ / 2)]
        exact ⟨t₂, ⟨⟨hac.trans hc_lt.le, min_le_left _ _⟩,
          hδ_sub ⟨hball, ⟨hac.trans hc_lt.le, min_le_left _ _⟩⟩⟩, hc_lt⟩
      have ha_lt_t₁ : a < t₁ :=
        let ⟨_, ht₂T, halt⟩ := hexit_right le_rfl hγ.lt hγaV
        halt.trans_le (le_csSup hTbdd ht₂T)
      have hlen₁ : Manifold.pathELength I (WithMetric.toWithMetric g_R ∘ γ) a t₁ ≤ 1 := by
        by_cases ht₁_mem : t₁ ∈ Tset
        · exact (hV_prop x₀ γ a t₁ (hγ.mono le_rfl ha_lt_t₁ ht₁_le) hγaV ht₁_mem.2).2
        have hq : ∀ m : ℕ, ∃ q ∈ Tset, max a (t₁ - 1 / ((m : ℝ) + 1)) < q := fun m ↦
          exists_lt_of_lt_csSup ⟨a, haT⟩ (max_lt ha_lt_t₁ (sub_lt_self t₁ (by positivity)))
        choose q hqT hq_gt using hq
        let Q : ℕ → ℝ := fun m ↦ (Finset.range (m + 1)).sup' ⟨0, by simp⟩ q
        have hQ_mem : ∀ m : ℕ, Q m ∈ Tset := fun m ↦ by
          obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (m + 1)) ⟨0, by simp⟩ q
          rw [show Q m = q k from hk]; exact hqT k
        have hQ_mono : Monotone Q := fun _ _ hmn ↦
          Finset.sup'_mono _ (Finset.range_mono (Nat.succ_le_succ hmn)) _
        have hQ_gt : ∀ m : ℕ, max a (t₁ - 1 / ((m : ℝ) + 1)) < Q m := fun m ↦
          (hq_gt m).trans_le (Finset.le_sup' q (Finset.mem_range.mpr (Nat.lt_succ_self m)))
        have hQ_le : ∀ m : ℕ, Q m ≤ t₁ := fun m ↦ le_csSup hTbdd (hQ_mem m)
        have hQ_tend : Tendsto Q atTop (𝓝 t₁) := tendsto_of_tendsto_of_tendsto_of_le_of_le
          (by simpa only [sub_zero] using
            (tendsto_const_nhds (x := t₁)).sub tendsto_one_div_add_atTop_nhds_zero_nat)
          (tendsto_const_nhds (x := t₁))
          (fun m ↦ ((le_max_right a _).trans_lt (hQ_gt m)).le) hQ_le
        have hIoo_eq : Ioo a t₁ = ⋃ m : ℕ, Ioo a (Q m) := by
          ext r; refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
          · obtain ⟨m, hm⟩ := (hQ_tend.eventually (Ioi_mem_nhds hr.2)).exists
            exact mem_iUnion.mpr ⟨m, hr.1, hm⟩
          · obtain ⟨m, hr⟩ := mem_iUnion.mp hr; exact ⟨hr.1, hr.2.trans_le (hQ_le m)⟩
        let sQ : ℕ → Set ℝ := fun m ↦ Ioo a (Q m)
        have hdir : Directed (· ⊆ ·) sQ :=
          Monotone.directed_le fun _ _ h ↦ Ioo_subset_Ioo_right (hQ_mono h)
        have hlen_sup : ∫⁻ r in ⋃ m : ℕ, sQ m,
            ‖mfderiv 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_R ∘ γ) r 1‖ₑ =
            ⨆ m : ℕ, ∫⁻ r in sQ m,
              ‖mfderiv 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_R ∘ γ) r 1‖ₑ :=
          setLIntegral_iUnion_of_directed
            (fun r ↦ ‖mfderiv 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_R ∘ γ) r 1‖ₑ) hdir
        rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo, hIoo_eq]
        change ∫⁻ r in ⋃ m : ℕ, sQ m,
            ‖mfderiv 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_R ∘ γ) r 1‖ₑ ≤ 1
        rw [hlen_sup]
        refine iSup_le fun m ↦ ?_
        change ∫⁻ r in Ioo a (Q m),
            ‖mfderiv 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_R ∘ γ) r 1‖ₑ ≤ 1
        rw [← Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
        exact (hV_prop x₀ γ a (Q m)
          (hγ.mono le_rfl ((le_max_left a _).trans_lt (hQ_gt m)) ((hQ_le m).trans ht₁_le))
          hγaV (hQ_mem m).2).2
      rcases ht₁_le.eq_or_lt with htb | ht₁_lt
      · rw [htb] at hlen₁
        exact hlen₁.trans (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
      · have hnotV : ∀ t ∈ Icc t₁ b, γ t ∉ V x₀ := fun t ht hVt ↦ by
          rcases ht.1.eq_or_lt with rfl | hlt
          · obtain ⟨t₂, ht₂T, hgt⟩ := hexit_right ha_lt_t₁.le ht₁_lt hVt
            exact absurd (le_csSup hTbdd ht₂T) (not_le_of_gt hgt)
          · exact absurd (le_csSup hTbdd ⟨⟨ha_lt_t₁.le.trans ht.1, ht.2⟩, hVt⟩)
              (not_le_of_gt hlt)
        have hmaps₂ : MapsTo γ (Icc t₁ b) (⋃ x ∈ S'.erase x₀, V x) := fun t ht ↦ by
          obtain ⟨x, hxS', hVx⟩ := mem_iUnion₂.mp (hmaps ⟨ha_lt_t₁.le.trans ht.1, ht.2⟩)
          exact mem_iUnion₂.mpr
            ⟨x, Finset.mem_erase.mpr ⟨fun hEq ↦ hnotV t ht (by subst hEq; exact hVx), hxS'⟩, hVx⟩
        have hlen₂ := ih (S'.erase x₀)
          (by have := Finset.card_erase_of_mem hx₀S'; omega)
          γ t₁ b (hγ.mono ha_lt_t₁.le ht₁_lt le_rfl) hmaps₂
        rw [← Manifold.pathELength_add ha_lt_t₁.le ht₁_lt.le]
        exact (add_le_add hlen₁ hlen₂).trans_eq (by push_cast; ring)
  exact fun γ a b hγ hmaps ↦ hind S.card S le_rfl γ a b hγ (hmaps.mono_right hS)

/-- On a compact set `K`, a continuous nondegenerate metric `g` is uniformly bounded in absolute
value by a nonnegative constant multiple `C_K` of a smooth Riemannian metric `g_R`. -/
theorem exists_metric_abs_le_mul_riemannian_of_isCompact [FiniteDimensional ℝ E]
    (g : ContinuousNondegenerateMetric I M)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {K : Set M} (hK : IsCompact K) :
    ∃ C_K : ℝ, 0 ≤ C_K ∧
      ∀ y ∈ K, ∀ v : TangentSpace I y, |g y v v| ≤ C_K * g_R.inner y v v := by
  have hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ y ∈ U, ∀ v : TangentSpace I y, |g y v v| ≤ C₀ * g_R.inner y v v := fun x₀ ↦ by
    let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
    let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    let e := trivializationAt E (fun z : M ↦ TangentSpace I z) x₀
    let G : M → (E →L[ℝ] E →L[ℝ] ℝ) := fun y ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x₀ ⟨y, g y⟩).2
    let G_R : M → (E →L[ℝ] E →L[ℝ] ℝ) := fun y ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x₀ ⟨y, g_R.inner y⟩).2
    let gE_R : E →L[ℝ] E →L[ℝ] ℝ := g_R.inner x₀
    let gE : E →L[ℝ] E →L[ℝ] ℝ := g x₀
    obtain ⟨hG_cont, hG0, hG_eval⟩ := continuousAt_chartTriv_bilin (fun y ↦ g y) g.continuous x₀
    obtain ⟨hGR_cont, hGR0, hGR_eval⟩ :=
      continuousAt_chartTriv_bilin (fun y ↦ g_R.inner y) g_R.contMDiff.continuous x₀
    obtain ⟨m_R, hm_R_pos, hm_R⟩ : ∃ m_R > 0, ∀ w : E, m_R * ‖w‖ ^ 2 ≤ gE_R w w := by
      by_cases hS : (Metric.sphere (0 : E) 1).Nonempty
      · obtain ⟨u₀, hu₀, hu₀_min⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hS
          (gE_R.continuous₂.comp (continuous_id.prodMk continuous_id)).continuousOn
        have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
          have h1 : dist u₀ 0 = 1 := Metric.mem_sphere.mp hu₀
          simp only [h0, dist_zero_left, norm_zero] at h1; norm_num at h1
        refine ⟨gE_R u₀ u₀, g_R.pos x₀ u₀ hu₀_ne, fun w ↦ ?_⟩
        by_cases hw0 : w = 0
        · subst hw0; simp
        · have hu_mem : (‖w‖⁻¹ • w) ∈ Metric.sphere (0 : E) 1 := by
            rw [Metric.mem_sphere, dist_zero_right, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
          have hlin : gE_R (‖w‖⁻¹ • w) (‖w‖⁻¹ • w) = ‖w‖⁻¹ ^ 2 * gE_R w w := by
            simp only [map_smul, smul_apply, smul_eq_mul]; ring
          have h1 := (hu₀_min hu_mem).trans_eq hlin
          rwa [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hw0))] at h1
      · refine ⟨1, one_pos, fun w ↦ ?_⟩
        by_cases hw0 : w = 0
        · subst hw0; simp
        · exact absurd ⟨‖w‖⁻¹ • w, by
            rw [Metric.mem_sphere, dist_zero_right, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]⟩ hS
    have hev_GR : ∀ᶠ y in 𝓝 x₀, ‖G_R y - gE_R‖ < m_R / 2 :=
      (Metric.tendsto_nhds.mp (show Tendsto G_R (𝓝 x₀) (𝓝 gE_R) by
        convert hGR_cont.tendsto; exact hGR0.symm) (m_R / 2) (half_pos hm_R_pos)).mono
        fun _ hy ↦ by simpa only [dist_eq_norm] using hy
    have hev_G : ∀ᶠ y in 𝓝 x₀, ‖G y‖ < ‖gE‖ + 1 :=
      hG_cont.norm.eventually (Iio_mem_nhds (by
        change ‖G x₀‖ < ‖gE‖ + 1; dsimp only [G]; rw [hG0]; linarith))
    refine ⟨(chartAt H x₀).source ∩ ({y | ‖G_R y - gE_R‖ < m_R / 2} ∩
        {y | ‖G y‖ < ‖gE‖ + 1}),
      inter_mem (chart_source_mem_nhds H x₀) (inter_mem hev_GR hev_G),
      (‖gE‖ + 1) / (m_R / 2), by positivity, ?_⟩
    rintro y ⟨hy_src, hyGR, hyG⟩ v
    have hy_base : y ∈ e.baseSet := TangentBundle.trivializationAt_baseSet (I := I) x₀ ▸ hy_src
    set w : E := e.continuousLinearMapAt ℝ y v
    have hv_eq : e.symmL ℝ y w = v :=
      Trivialization.symmL_continuousLinearMapAt (R := ℝ) e hy_base v
    have hG_err : |G y w w| ≤ (‖gE‖ + 1) * ‖w‖ ^ 2 :=
      ((by simpa only [Real.norm_eq_abs] using
          (by nlinarith only [(G y w).le_opNorm w, (G y).le_opNorm w, norm_nonneg w] :
            ‖(G y w) w‖ ≤ ‖G y‖ * ‖w‖ ^ 2) :
          |G y w w| ≤ ‖G y‖ * ‖w‖ ^ 2)).trans
        (mul_le_mul_of_nonneg_right hyG.le (sq_nonneg _))
    have hGR_err : |G_R y w w - gE_R w w| ≤ (m_R / 2) * ‖w‖ ^ 2 :=
      ((by simpa only [sub_apply, Real.norm_eq_abs] using
          (by nlinarith only [((G_R y - gE_R) w).le_opNorm w,
            (G_R y - gE_R).le_opNorm w, norm_nonneg w] :
            ‖((G_R y - gE_R) w) w‖ ≤ ‖G_R y - gE_R‖ * ‖w‖ ^ 2) :
          |G_R y w w - gE_R w w| ≤ ‖G_R y - gE_R‖ * ‖w‖ ^ 2)).trans
        (mul_le_mul_of_nonneg_right hyGR.le (sq_nonneg _))
    have hGR_low : (m_R / 2) * ‖w‖ ^ 2 ≤ G_R y w w := by
      linarith only [hm_R w, (abs_le.mp hGR_err).1]
    rw [← hv_eq, ← hG_eval y hy_src w w, ← hGR_eval y hy_src w w]
    calc |G y w w| ≤ (‖gE‖ + 1) * ‖w‖ ^ 2 := hG_err
      _ = ((‖gE‖ + 1) / (m_R / 2)) * ((m_R / 2) * ‖w‖ ^ 2) := by field_simp [hm_R_pos.ne']
      _ ≤ ((‖gE‖ + 1) / (m_R / 2)) * G_R y w w := mul_le_mul_of_nonneg_left hGR_low (by positivity)
  choose U hU_nhds C₀ hC₀_nn hC₀_bd using hloc
  obtain ⟨S, -, hS⟩ := hK.elim_nhds_subcover U (fun x _ ↦ hU_nhds x)
  have hfold := (Finset.fold_max_le (b := (0 : ℝ)) (c := S.fold max 0 C₀)).mp le_rfl
  refine ⟨S.fold max 0 C₀, hfold.1, fun y hy v ↦ ?_⟩
  obtain ⟨x, hxS, hyU⟩ := mem_iUnion₂.mp (hS hy)
  have hgr_nn : 0 ≤ g_R.inner y v v := by
    by_cases hv : v = 0; · subst hv; simp
    · exact (g_R.pos y v hv).le
  exact (hC₀_bd x y hyU v).trans (mul_le_mul_of_nonneg_right (hfold.2 x hxS) hgr_nn)

/-- On a compact set `K`, the Lorentzian arc length of any future-pointing causal curve `γ` that is
`C`-Lipschitz into `WithMetric g_R` on `[a, b]` is bounded above by `M_K * (b - a)` for a constant
`M_K ≥ 0` depending only on `K`, `g`, `g_R`, and `C`. -/
theorem c0LorentzianLength_le_mul_of_lipschitzOnWith_compact
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [PreconnectedSpace M]
    {g : ContinuousNondegenerateMetric I M} (τ_or : C1TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {K : Set M} (hK : IsCompact K) {C : ℝ≥0} :
    ∃ M_K : ℝ, 0 ≤ M_K ∧ ∀ (γ : ℝ → M) (a b : ℝ),
      IsC0FutureCausalCurveOn τ_or γ a b → MapsTo γ (Icc a b) K →
      (let _ : MetricSpace (WithMetric g_R) :=
          TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R);
        LipschitzOnWith C (WithMetric.toWithMetric g_R ∘ γ) (Icc a b)) →
      c0LorentzianLength g γ a b ≤ M_K * (b - a) := by
  let _ : MetricSpace (WithMetric g_R) :=
    TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  obtain ⟨C_K, hCK_nn, hCK_bd⟩ := exists_metric_abs_le_mul_riemannian_of_isCompact g g_R hK
  refine ⟨Real.sqrt C_K * C, by positivity, fun γ a b hγ hmaps hlip ↦ ?_⟩
  have hint_l : IntervalIntegrable (fun t ↦
      Real.sqrt (-g (γ t) (TauCeti.Manifold.curveVelocity I γ t)
        (TauCeti.Manifold.curveVelocity I γ t))) volume a b :=
    intervalIntegrable_sqrt_neg_metric_curveVelocity hγ
  have hint_r : IntervalIntegrable (fun _ : ℝ ↦ Real.sqrt C_K * (C : ℝ)) volume a b :=
    intervalIntegrable_const
  rw [c0LorentzianLength_def, intervalIntegral.integral_of_le hγ.lt.le,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hae : ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      Real.sqrt (-g (γ t) (TauCeti.Manifold.curveVelocity I γ t)
        (TauCeti.Manifold.curveVelocity I γ t)) ≤ Real.sqrt C_K * C := by
    filter_upwards [ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
        ((isC0FutureCausalCurveOn_iff τ_or γ a b).mp hγ).2.2,
      ae_restrict_mem measurableSet_Ioo] with t ⟨hmd, _⟩ ht_oo
    have h1 : -g (γ t) (TauCeti.Manifold.curveVelocity I γ t)
        (TauCeti.Manifold.curveVelocity I γ t) ≤
        C_K * g_R.inner (γ t) (TauCeti.Manifold.curveVelocity I γ t)
          (TauCeti.Manifold.curveVelocity I γ t) :=
      (neg_le_abs _).trans (hCK_bd (γ t) (hmaps (Ioo_subset_Icc_self ht_oo)) _)
    have h2 : Real.sqrt (-g (γ t) (TauCeti.Manifold.curveVelocity I γ t)
        (TauCeti.Manifold.curveVelocity I γ t)) ≤ Real.sqrt C_K *
          ‖TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t‖ := by
      rw [norm_curveVelocity_toWithMetric_eq g_R γ t, ← Real.sqrt_mul hCK_nn]
      exact Real.sqrt_le_sqrt h1
    have hmd_w : MDifferentiableAt 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_R ∘ γ) t :=
      (WithMetric.hasMFDerivAt_toWithMetric (γ t)).mdifferentiableAt.comp t hmd
    exact h2.trans (mul_le_mul_of_nonneg_left
      (norm_curveVelocity_withMetric_le_of_lipschitzOnWith g_R hlip ht_oo hmd_w)
      (Real.sqrt_nonneg _))
  calc ∫ t in Ioo a b, Real.sqrt (-g (γ t) (TauCeti.Manifold.curveVelocity I γ t)
        (TauCeti.Manifold.curveVelocity I γ t))
      ≤ ∫ _ in Ioo a b, Real.sqrt C_K * (C : ℝ) :=
        setIntegral_mono_ae_restrict ((intervalIntegrable_iff_integrableOn_Ioc_of_le hγ.lt.le).mp
          hint_l |>.mono_set Ioo_subset_Ioc_self)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hγ.lt.le).mp hint_r |>.mono_set
            Ioo_subset_Ioc_self) hae
    _ = Real.sqrt C_K * C * (b - a) := by
        rw [setIntegral_const, Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hγ.lt.le),
          smul_eq_mul]; ring

end CausalityAndBounds

end Lorentzian

end
