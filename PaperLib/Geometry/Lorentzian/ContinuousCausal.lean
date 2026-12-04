module

public import PaperLib.Geometry.Lorentzian.ContinuousCurves

import Mathlib.Analysis.Convex.Integral
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Openness of Timelike Futures, Chord Smoothing, and Closure Relations

This module establishes the fundamental topological and approximation properties of timelike
futures and pasts for continuous (`C^0`) Lorentzian metrics equipped with a `C¹` time
orientation on boundaryless smooth manifolds:

* Local chart timelike neighborhoods (`Lorentzian.exists_c0FutureTimelike_chart_ball`),
  straight-line chart segments (`Lorentzian.c0PiecewiseC1TimelikeFuture_of_chart_segment`), and
  timelike reachability at differentiability points
  (`Lorentzian.mem_c0PiecewiseC1TimelikeFuture_of_hasDerivAt_timelike`).
* Piecewise-`C¹` chord smoothing (`I⁺ = I⁺_{C¹}`): every locally Lipschitz uniformly timelike
  curve shares its endpoints with a piecewise `C¹` future-pointing timelike curve
  (`Lorentzian.c0TimelikeFuture_eq_c0PiecewiseC1TimelikeFuture`,
  `Lorentzian.c0TimelikePast_eq_c0PiecewiseC1TimelikePast`).
* Openness of `c0PiecewiseC1TimelikeFuture`, `c0TimelikeFuture`, `c0TimelikePast`, and the
  product timelike relation, together with reflexivity and transitivity on closures
  (`Lorentzian.self_mem_closure_c0TimelikeFuture`,
  `Lorentzian.c0TimelikeFuture_subset_of_mem_closure_c0TimelikeFuture`,
  `Lorentzian.mem_closure_c0TimelikeFuture_trans`).

## Main declarations

* `Lorentzian.exists_c0FutureTimelike_chart_ball`,
  `Lorentzian.c0PiecewiseC1TimelikeFuture_of_chart_segment`,
  `Lorentzian.mem_c0PiecewiseC1TimelikeFuture_of_hasDerivAt_timelike`.
* `Lorentzian.c0TimelikeFuture_eq_c0PiecewiseC1TimelikeFuture`,
  `Lorentzian.c0TimelikePast_eq_c0PiecewiseC1TimelikePast`.
* `Lorentzian.isOpen_c0PiecewiseC1TimelikeFuture`, `Lorentzian.isOpen_c0TimelikeFuture`,
  `Lorentzian.isOpen_c0TimelikePast`, `Lorentzian.isOpen_c0TimelikeFuture_prod`.
* `Lorentzian.self_mem_closure_c0TimelikeFuture`, `Lorentzian.self_mem_closure_c0TimelikePast`,
  `Lorentzian.c0TimelikeFuture_subset_of_mem_closure_c0TimelikeFuture`,
  `Lorentzian.c0TimelikePast_subset_of_mem_closure_c0TimelikePast`,
  `Lorentzian.mem_closure_c0TimelikeFuture_trans`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open scoped ContDiff Manifold NNReal

namespace Lorentzian

section ChartTrivAux

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private def chartBilin (g : ContinuousNondegenerateMetric I M) (x₀ y : M) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x₀ ⟨y, g y⟩).2

private def chartTimeField {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g) (x₀ y : M) : E :=
  (trivializationAt E (fun z : M ↦ TangentSpace I z) x₀ ⟨y, τ_or.timeField y⟩).2

private theorem chartBilin_continuousAt (g : ContinuousNondegenerateMetric I M) (x₀ : M) :
    ContinuousAt (chartBilin g x₀) x₀ ∧
    chartBilin g x₀ x₀ = (g x₀ : E →L[ℝ] E →L[ℝ] ℝ) ∧
    ∀ y ∈ (chartAt H x₀).source, ∀ u v : E,
      chartBilin g x₀ y u v =
        g y ((trivializationAt E (fun z : M ↦ TangentSpace I z) x₀).symmL ℝ y u)
          ((trivializationAt E (fun z : M ↦ TangentSpace I z) x₀).symmL ℝ y v) :=
  continuousAt_chartTriv_bilin (fun y ↦ g y) g.continuous x₀

private theorem chartTimeField_continuousAt {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g) (x₀ : M) :
    ContinuousAt (chartTimeField τ_or x₀) x₀ ∧
    chartTimeField τ_or x₀ x₀ = (show E from τ_or x₀) ∧
    ∀ y ∈ (chartAt H x₀).source,
      (trivializationAt E (fun z : M ↦ TangentSpace I z) x₀).symmL ℝ y
        (chartTimeField τ_or x₀ y) = τ_or.timeField y := by
  let e := trivializationAt E (fun z : M ↦ TangentSpace I z) x₀
  refine ⟨?_, ?_, ?_⟩
  · exact (continuousAt_snd.comp (e.continuousAt (by
      rw [e.mem_source, TangentBundle.trivializationAt_baseSet (I := I) x₀]
      exact mem_chart_source H x₀))).comp τ_or.continuous.continuousAt
  · change (e (TotalSpace.mk' E x₀ (τ_or.timeField x₀))).2 = (show E from τ_or x₀)
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e
        (TangentBundle.trivializationAt_baseSet (I := I) x₀ ▸ mem_chart_source H x₀),
      TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self]
  · intro y hy
    have hy_base : y ∈ e.baseSet := TangentBundle.trivializationAt_baseSet (I := I) x₀ ▸ hy
    have h1 : e.continuousLinearMapAt ℝ y (τ_or.timeField y) = chartTimeField τ_or x₀ y :=
      Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hy_base (τ_or.timeField y)
    rw [← h1]
    exact Trivialization.symmL_continuousLinearMapAt (R := ℝ) e hy_base (τ_or.timeField y)

end ChartTrivAux

section LocalChartBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContinuousNondegenerateMetric I M}

private theorem mfderiv_extChartAt_symm_eq_symmL [I.Boundaryless] (z : M) {y : E}
    (hy : y ∈ (extChartAt I z).target) :
    mfderiv 𝓘(ℝ, E) I (extChartAt I z).symm y =
      (trivializationAt E (fun x : M ↦ TangentSpace I x) z).symmL ℝ
        ((extChartAt I z).symm y) := by
  have hx_src : (extChartAt I z).symm y ∈ (chartAt H z).source := by
    rw [← extChartAt_source I z]; exact (extChartAt I z).map_target hy
  have htriv := TangentBundle.symmL_trivializationAt (I := I) (x₀ := z) hx_src
  have hright : extChartAt I z ((extChartAt I z).symm y) = y := (extChartAt I z).right_inv hy
  rw [I.range_eq_univ, mfderivWithin_univ] at htriv
  rw [htriv, hright]

private theorem isC0PiecewiseC1TimelikeCurveOn_chartLine [I.Boundaryless]
    {τ_or : C1TimeOrientation g} {z : M} {y₁ w : E} {a' b' : ℝ} (ha'b' : a' < b')
    (htarget : ∀ t ∈ Icc a' b', y₁ + (t - a') • w ∈ (extChartAt I z).target)
    (hvel : ∀ t ∈ Icc a' b', IsC0FutureTimelikeVector τ_or
      ((extChartAt I z).symm (y₁ + (t - a') • w))
      (mfderiv 𝓘(ℝ, E) I (extChartAt I z).symm (y₁ + (t - a') • w) w)) :
    IsC0PiecewiseC1TimelikeCurveOn τ_or
      (fun t ↦ (extChartAt I z).symm (y₁ + (t - a') • w)) a' b' := by
  let η : ℝ → E := fun t ↦ y₁ + (t - a') • w
  have hη_sm : ContDiff ℝ 1 η :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) I 1 ((extChartAt I z).symm ∘ η) (Icc a' b') :=
    ((contMDiffOn_extChartAt_symm (n := 1) z).comp hη_sm.contMDiff.contMDiffOn htarget)
  refine .of_contMDiffOn ha'b' hsm fun t ht ↦ ?_
  have hmd_symm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I z).symm (η t) :=
    (mdifferentiableWithinAt_extChartAt_symm (htarget t ht)).mdifferentiableAt
      (by rw [I.range_eq_univ]; exact univ_mem)
  have hderiv : HasDerivAt η w t := by
    simpa only [sub_zero, one_smul] using
      (((hasDerivAt_id' t).sub_const a').smul_const w).const_add y₁
  have hmd_comp : MDifferentiableAt 𝓘(ℝ, ℝ) I ((extChartAt I z).symm ∘ η) t :=
    hmd_symm.comp t hderiv.differentiableAt.mdifferentiableAt
  have hvel_eq :
      TauCeti.Manifold.curveVelocityWithin I ((extChartAt I z).symm ∘ η) (Icc a' b') t =
        mfderiv 𝓘(ℝ, E) I (extChartAt I z).symm (η t) w := by
    rw [TauCeti.Manifold.curveVelocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc ha'b' t ht)
      hmd_comp.mdifferentiableWithinAt, TauCeti.Manifold.curveVelocityWithin_univ]
    exact MDifferentiableAt.curveVelocity_comp_mfderiv hmd_symm hderiv
  change IsC0FutureTimelikeVector τ_or ((extChartAt I z).symm (η t))
    (TauCeti.Manifold.curveVelocityWithin I ((extChartAt I z).symm ∘ η) (Icc a' b') t)
  rw [hvel_eq]
  exact hvel t ht

/-! ### 1. Local Chart Timelike Balls and Differentiability-Point Reachability -/

/-- Around any point `z` and any future-pointing timelike tangent vector `w₀` at `z`, there
exist chart coordinate and velocity radii `r, δ > 0` such that every chart-coordinate point
`y ∈ ball (extChartAt I z z) r` and direction `w ∈ ball (show E from w₀) δ` push forward to a
future-pointing timelike tangent vector at `(extChartAt I z).symm y`. -/
theorem exists_c0FutureTimelike_chart_ball [I.Boundaryless]
    {τ_or : C1TimeOrientation g} {z : M} {w₀ : TangentSpace I z}
    (hw₀ : IsC0FutureTimelikeVector τ_or z w₀) :
    ∃ r > 0, ∃ δ > 0,
      Metric.ball (extChartAt I z z) r ⊆ (extChartAt I z).target ∧
      ∀ y ∈ Metric.ball (extChartAt I z z) r, ∀ w ∈ Metric.ball (show E from w₀) δ,
        IsC0FutureTimelikeVector τ_or ((extChartAt I z).symm y)
          (mfderiv 𝓘(ℝ, E) I (extChartAt I z).symm y w) := by
  let p₀ : E := extChartAt I z z
  let w₀E : E := w₀
  obtain ⟨hG_cont, hG0, hG_eval⟩ := chartBilin_continuousAt g z
  obtain ⟨hTe_cont, hTe0, hTe_eval⟩ := chartTimeField_continuousAt τ_or z
  have hsymm_cont : ContinuousAt (extChartAt I z).symm p₀ := continuousAt_extChartAt_symm z
  have hsymm0 : (extChartAt I z).symm p₀ = z := extChartAt_to_inv z
  have hG_symm : ContinuousAt (fun y : E ↦ chartBilin g z ((extChartAt I z).symm y)) p₀ :=
    hG_cont.comp_of_eq hsymm_cont hsymm0
  have hTe_symm : ContinuousAt (fun y : E ↦ chartTimeField τ_or z ((extChartAt I z).symm y)) p₀ :=
    hTe_cont.comp_of_eq hsymm_cont hsymm0
  let f₁ : E × E → ℝ := fun p ↦ chartBilin g z ((extChartAt I z).symm p.1) p.2 p.2
  let f₂ : E × E → ℝ := fun p ↦ chartBilin g z ((extChartAt I z).symm p.1) p.2
    (chartTimeField τ_or z ((extChartAt I z).symm p.1))
  have hG_fst : ContinuousAt (fun p : E × E ↦ chartBilin g z ((extChartAt I z).symm p.1))
      (p₀, w₀E) :=
    ContinuousAt.comp (g := fun y : E ↦ chartBilin g z ((extChartAt I z).symm y))
      (f := (Prod.fst : E × E → E)) hG_symm continuousAt_fst
  have hTe_fst : ContinuousAt (fun p : E × E ↦ chartTimeField τ_or z ((extChartAt I z).symm p.1))
      (p₀, w₀E) :=
    ContinuousAt.comp (g := fun y : E ↦ chartTimeField τ_or z ((extChartAt I z).symm y))
      (f := (Prod.fst : E × E → E)) hTe_symm continuousAt_fst
  have hf₁_cont : ContinuousAt f₁ (p₀, w₀E) :=
    (hG_fst.clm_apply continuousAt_snd).clm_apply continuousAt_snd
  have hf₂_cont : ContinuousAt f₂ (p₀, w₀E) :=
    (hG_fst.clm_apply continuousAt_snd).clm_apply hTe_fst
  have hf₁0 : f₁ (p₀, w₀E) < 0 := by
    dsimp only [f₁]; rw [hsymm0, hG0]; exact ((isC0FutureTimelikeVector_iff _ _ _).mp hw₀).1
  have hf₂0 : f₂ (p₀, w₀E) < 0 := by
    dsimp only [f₂]; rw [hsymm0, hG0, hTe0]; exact ((isC0FutureTimelikeVector_iff _ _ _).mp hw₀).2
  have hprod_mem :
      {p : E × E | p.1 ∈ (extChartAt I z).target ∧ f₁ p < 0 ∧ f₂ p < 0} ∈ 𝓝 (p₀, w₀E) := by
    have htgt : {p : E × E | p.1 ∈ (extChartAt I z).target} ∈ 𝓝 (p₀, w₀E) :=
      continuousAt_fst.preimage_mem_nhds (extChartAt_target_mem_nhds z)
    exact inter_mem htgt (inter_mem (hf₁_cont.eventually (Iio_mem_nhds hf₁0))
      (hf₂_cont.eventually (Iio_mem_nhds hf₂0)))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hprod_mem
  obtain ⟨U, hU, V, hV, hUV⟩ := hprod_mem
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨r, hr, δ, hδ,
    fun y hy ↦ (hUV (show (y, w₀E) ∈ U ×ˢ V from ⟨hrU hy, hδV (Metric.mem_ball_self hδ)⟩)).1,
    fun y hy w hw ↦ ?_⟩
  have hmem := hUV (show (y, w) ∈ U ×ˢ V from ⟨hrU hy, hδV hw⟩)
  have hy_tgt : y ∈ (extChartAt I z).target := hmem.1
  set x : M := (extChartAt I z).symm y
  have hx_src : x ∈ (chartAt H z).source := by
    rw [← extChartAt_source I z]; exact (extChartAt I z).map_target hy_tgt
  have hmf : mfderiv 𝓘(ℝ, E) I (extChartAt I z).symm y w =
      (trivializationAt E (fun u : M ↦ TangentSpace I u) z).symmL ℝ x w := by
    rw [mfderiv_extChartAt_symm_eq_symmL z hy_tgt]; rfl
  rw [isC0FutureTimelikeVector_iff, hmf]
  refine ⟨?_, ?_⟩
  · rw [← hG_eval x hx_src w w]; exact hmem.2.1
  · rw [← hTe_eval x hx_src, ← hG_eval x hx_src w (chartTimeField τ_or z x)]; exact hmem.2.2

/-- Any straight line in a chart coordinate ball `ball (extChartAt I z z) r` with direction `w`
witnessing future-timelike pushforwards is a `C¹` future-pointing timelike curve segment and
puts its terminal endpoint in `c0PiecewiseC1TimelikeFuture τ_or` of its initial endpoint. -/
theorem c0PiecewiseC1TimelikeFuture_of_chart_segment [I.Boundaryless]
    {τ_or : C1TimeOrientation g} {z : M} {w₀ : TangentSpace I z} {r δ : ℝ}
    (hr_sub : Metric.ball (extChartAt I z z) r ⊆ (extChartAt I z).target)
    (hball : ∀ y ∈ Metric.ball (extChartAt I z z) r, ∀ w ∈ Metric.ball (show E from w₀) δ,
      IsC0FutureTimelikeVector τ_or ((extChartAt I z).symm y)
        (mfderiv 𝓘(ℝ, E) I (extChartAt I z).symm y w))
    {y₁ y₂ : E} (hy₁ : y₁ ∈ Metric.ball (extChartAt I z z) r)
    (hy₂ : y₂ ∈ Metric.ball (extChartAt I z z) r)
    {a' b' : ℝ} (ha'b' : a' < b')
    (hw : (b' - a')⁻¹ • (y₂ - y₁) ∈ Metric.ball (show E from w₀) δ) :
    IsC0PiecewiseC1TimelikeCurveOn τ_or
      (fun t ↦ (extChartAt I z).symm (y₁ + (t - a') • ((b' - a')⁻¹ • (y₂ - y₁)))) a' b' ∧
      (extChartAt I z).symm y₂ ∈ c0PiecewiseC1TimelikeFuture τ_or ((extChartAt I z).symm y₁) := by
  set w : E := (b' - a')⁻¹ • (y₂ - y₁)
  let η : ℝ → E := fun t ↦ y₁ + (t - a') • w
  have hba_pos : 0 < b' - a' := sub_pos.mpr ha'b'
  have hη_ball : ∀ t ∈ Icc a' b', η t ∈ Metric.ball (extChartAt I z z) r := fun t ht ↦ by
    set u : ℝ := (t - a') / (b' - a')
    have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr ht.1) hba_pos.le
    have hu1 : u ≤ 1 := (div_le_one hba_pos).mpr (sub_le_sub_right ht.2 a')
    have hη_eq : η t = (1 - u) • y₁ + u • y₂ := by
      have huw : (t - a') • w = u • (y₂ - y₁) := by
        dsimp only [w, u]; rw [smul_smul, div_eq_mul_inv]
      dsimp only [η]
      rw [huw, sub_smul, one_smul, smul_sub]
      abel
    rw [hη_eq]
    exact (convex_ball (extChartAt I z z) r) hy₁ hy₂ (sub_nonneg.mpr hu1) hu0 (sub_add_cancel 1 u)
  have hpc1 := isC0PiecewiseC1TimelikeCurveOn_chartLine ha'b' (fun t ht ↦ hr_sub (hη_ball t ht))
    fun t ht ↦ hball (η t) (hη_ball t ht) w hw
  have ha'_eq : (extChartAt I z).symm (η a') = (extChartAt I z).symm y₁ := by
    simp only [η, sub_self, zero_smul, add_zero]
  have hb'_eq : (extChartAt I z).symm (η b') = (extChartAt I z).symm y₂ := by
    have hw_eq : (b' - a') • w = y₂ - y₁ := by
      dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hba_pos.ne', one_smul]
    simp only [η, hw_eq, add_sub_cancel]
  exact ⟨hpc1, (mem_c0PiecewiseC1TimelikeFuture_iff _ _ _).mpr
    ⟨(extChartAt I z).symm ∘ η, a', b', hpc1, ha'_eq, hb'_eq⟩⟩

/-- At any parameter `t₀` where a curve `γ` is manifold-differentiable with future-pointing
timelike velocity, `γ s ∈ c0PiecewiseC1TimelikeFuture τ_or (γ t₀)` for `s` slightly greater than
`t₀`, and `γ t₀ ∈ c0PiecewiseC1TimelikeFuture τ_or (γ s)` for `s` slightly less than `t₀`. -/
theorem mem_c0PiecewiseC1TimelikeFuture_of_hasDerivAt_timelike [I.Boundaryless]
    {τ_or : C1TimeOrientation g} {γ : ℝ → M} {t₀ : ℝ}
    (hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t₀)
    (htl : IsC0FutureTimelikeVector τ_or (γ t₀) (TauCeti.Manifold.curveVelocity I γ t₀)) :
    (∀ᶠ s in 𝓝[>] t₀, γ s ∈ c0PiecewiseC1TimelikeFuture τ_or (γ t₀)) ∧
      (∀ᶠ s in 𝓝[<] t₀, γ t₀ ∈ c0PiecewiseC1TimelikeFuture τ_or (γ s)) := by
  set z : M := γ t₀
  set w₀ : TangentSpace I z := TauCeti.Manifold.curveVelocity I γ t₀
  obtain ⟨r, hr, δ, hδ, hr_sub, hball⟩ := exists_c0FutureTimelike_chart_ball htl
  let φ : ℝ → E := extChartAt I z ∘ γ
  have hφ_deriv : HasDerivAt φ (show E from w₀) t₀ :=
    TauCeti.Manifold.hasDerivAt_extChartAt_comp_curve
      (TauCeti.Manifold.hasMFDerivAt_curveVelocity hmd)
  have hev_src : ∀ᶠ s in 𝓝 t₀, γ s ∈ (extChartAt I z).source :=
    hmd.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds z)
  have hev_ball : ∀ᶠ s in 𝓝 t₀, φ s ∈ Metric.ball (extChartAt I z z) r :=
    hφ_deriv.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (extChartAt I z z) hr)
  have hev_slope : ∀ᶠ s in 𝓝[≠] t₀, slope φ t₀ s ∈ Metric.ball (show E from w₀) δ :=
    (hasDerivAt_iff_tendsto_slope.mp hφ_deriv).eventually
      (Metric.ball_mem_nhds (show E from w₀) hδ)
  have hz0 : (extChartAt I z).symm (extChartAt I z z) = z := extChartAt_to_inv z
  refine ⟨?_, ?_⟩
  · have hle_ne : 𝓝[>] t₀ ≤ 𝓝[≠] t₀ := nhdsWithin_mono t₀ fun _ h ↦ ne_of_gt h
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev_src, nhdsWithin_le_nhds hev_ball,
      hle_ne hev_slope] with s hs_gt hs_src hs_ball hs_slope
    have hsl : (s - t₀)⁻¹ • (φ s - extChartAt I z z) = slope φ t₀ s := by
      rw [slope_def_module]; rfl
    have hmem := (c0PiecewiseC1TimelikeFuture_of_chart_segment hr_sub hball
      (Metric.mem_ball_self hr) hs_ball hs_gt (hsl ▸ hs_slope)).2
    dsimp only [φ, Function.comp_apply] at hmem
    rwa [hz0, (extChartAt I z).left_inv hs_src] at hmem
  · have hle_ne : 𝓝[<] t₀ ≤ 𝓝[≠] t₀ := nhdsWithin_mono t₀ fun _ h ↦ ne_of_lt h
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev_src, nhdsWithin_le_nhds hev_ball,
      hle_ne hev_slope] with s hs_lt hs_src hs_ball hs_slope
    have hsl : (t₀ - s)⁻¹ • (extChartAt I z z - φ s) = slope φ t₀ s := by
      rw [slope_def_module, show φ t₀ = extChartAt I z z from rfl,
        show s - t₀ = -(t₀ - s) by ring,
        show φ s - extChartAt I z z = -(extChartAt I z z - φ s) by abel, inv_neg, neg_smul_neg]
    have hmem := (c0PiecewiseC1TimelikeFuture_of_chart_segment hr_sub hball
      hs_ball (Metric.mem_ball_self hr) hs_lt (hsl ▸ hs_slope)).2
    dsimp only [φ, Function.comp_apply] at hmem
    rwa [hz0, (extChartAt I z).left_inv hs_src] at hmem

end LocalChartBall

section ChordSmoothing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContinuousNondegenerateMetric I M}

private theorem ortho_cauchy_schwarz_of_isLorentzian (hg : g.IsLorentzian) {x : M}
    {T P Q : TangentSpace I x} (hT : g x T T < 0) (hP : g x T P = 0) (hQ : g x T Q = 0) :
    g x P Q ^ 2 ≤ g x P P * g x Q Q := by
  by_cases hP0 : P = 0
  · subst hP0; simp
  have hPP : 0 < g x P P := hg.pos_of_ortho_timelike hT hP hP0
  set t : ℝ := -g x P Q / g x P P
  have hnn := hg.nonneg_of_ortho_timelike hT (u := t • P + Q) (by
    simp only [map_add, map_smul, smul_eq_mul, hP, hQ, mul_zero, add_zero])
  have hexp : g x (t • P + Q) (t • P + Q) = t ^ 2 * g x P P + 2 * t * g x P Q + g x Q Q := by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, g.apply_comm x Q P]; ring
  have hcalc : (t ^ 2 * g x P P + 2 * t * g x P Q + g x Q Q) * g x P P =
      g x P P * g x Q Q - g x P Q ^ 2 := by dsimp only [t]; field_simp [hPP.ne']; ring
  nlinarith

private theorem apply_le_neg_of_cone_slice (hg : g.IsLorentzian) (τ_or : C1TimeOrientation g)
    (x : M) {r : ℝ} (hr : 0 < r) {v w : TangentSpace I x}
    (hv1 : g x v v ≤ -r) (hv2 : g x v (τ_or x) ≤ -Real.sqrt ((-g x (τ_or x) (τ_or x)) * r))
    (hw1 : g x w w ≤ -r) (hw2 : g x w (τ_or x) ≤ -Real.sqrt ((-g x (τ_or x) (τ_or x)) * r)) :
    g x v w ≤ -r := by
  set T : TangentSpace I x := τ_or x
  have hT : g x T T < 0 := τ_or.timelike x
  set a₀ : ℝ := -g x T T
  have ha₀ : 0 < a₀ := neg_pos.mpr hT
  set c_T : ℝ := Real.sqrt (a₀ * r)
  set α : ℝ := -g x v T / a₀
  set β : ℝ := -g x w T / a₀
  set P : TangentSpace I x := v - α • T
  set Q : TangentSpace I x := w - β • T
  have hP : g x T P = 0 := by
    simp only [P, map_sub, map_smul, smul_eq_mul, α, a₀, g.apply_comm x T v]
    field_simp [hT.ne]; ring
  have hQ : g x T Q = 0 := by
    simp only [Q, map_sub, map_smul, smul_eq_mul, β, a₀, g.apply_comm x T w]
    field_simp [hT.ne]; ring
  have hPP_nn : 0 ≤ g x P P := hg.nonneg_of_ortho_timelike hT hP
  have hQQ_nn : 0 ≤ g x Q Q := hg.nonneg_of_ortho_timelike hT hQ
  have hcs := ortho_cauchy_schwarz_of_isLorentzian hg hT hP hQ
  have hv_eq : g x v v = -a₀ * α ^ 2 + g x P P := by
    conv_lhs => rw [show v = α • T + P by simp [P]]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hP, g.apply_comm x P T, a₀]
    ring
  have hw_eq : g x w w = -a₀ * β ^ 2 + g x Q Q := by
    conv_lhs => rw [show w = β • T + Q by simp [Q]]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hQ, g.apply_comm x Q T, a₀]
    ring
  have hvw_eq : g x v w = -a₀ * α * β + g x P Q := by
    conv_lhs => rw [show v = α • T + P by simp [P], show w = β • T + Q by simp [Q]]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hP, hQ, g.apply_comm x P T,
      a₀]
    ring
  have h1 : g x P P ≤ a₀ * α ^ 2 - r := by linarith
  have h2 : g x Q Q ≤ a₀ * β ^ 2 - r := by linarith
  have hc1 : c_T ≤ a₀ * α := by
    have : a₀ * α = -g x v T := by dsimp only [α]; field_simp [ha₀.ne']
    linarith [hv2]
  have hc2 : c_T ≤ a₀ * β := by
    have : a₀ * β = -g x w T := by dsimp only [β]; field_simp [ha₀.ne']
    linarith [hw2]
  have hcT_nn : 0 ≤ c_T := Real.sqrt_nonneg _
  have hcT2 : c_T ^ 2 = a₀ * r := Real.sq_sqrt (by positivity)
  have hprod_ab : r ≤ a₀ * α * β := by
    have hmul : a₀ * r ≤ (a₀ * α) * (a₀ * β) := by
      calc a₀ * r = c_T * c_T := by linarith [sq c_T]
        _ ≤ (a₀ * α) * (a₀ * β) := mul_le_mul hc1 hc2 hcT_nn (by linarith)
    nlinarith
  have hsq_pq : g x P Q ^ 2 ≤ (a₀ * α * β - r) ^ 2 := by
    have hmul : g x P P * g x Q Q ≤ (a₀ * α ^ 2 - r) * (a₀ * β ^ 2 - r) :=
      mul_le_mul h1 h2 hQQ_nn (by linarith)
    have hdiff : (a₀ * α * β - r) ^ 2 - (a₀ * α ^ 2 - r) * (a₀ * β ^ 2 - r) =
        r * a₀ * (α - β) ^ 2 := by ring
    have hdiff_nn : 0 ≤ r * a₀ * (α - β) ^ 2 := by positivity
    linarith
  have hpq_le : g x P Q ≤ a₀ * α * β - r := by nlinarith
  linarith

private theorem convex_isClosed_c0TimelikeCone_bound (hg : g.IsLorentzian)
    (τ_or : C1TimeOrientation g) (x : M) {r C : ℝ} (hr : 0 < r) :
    let gE : E →L[ℝ] E →L[ℝ] ℝ := g x
    let T₀ : E := τ_or x
    let c_T : ℝ := Real.sqrt ((-gE T₀ T₀) * r)
    let S : Set E := {w : E | gE w w ≤ -r ∧ gE w T₀ ≤ -c_T ∧ ‖w‖ ≤ C}
    Convex ℝ S ∧ IsClosed S := by
  intro gE T₀ c_T S
  refine ⟨?_, ?_⟩
  · intro v hv w hw a b ha hb hab
    have hvw : gE v w ≤ -r :=
      apply_le_neg_of_cone_slice hg τ_or x hr hv.1 hv.2.1 hw.1 hw.2.1
    refine ⟨?_, ?_, ?_⟩
    · have hexp : gE (a • v + b • w) (a • v + b • w) =
          a ^ 2 * gE v v + 2 * a * b * gE v w + b ^ 2 * gE w w := by
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
          show gE w v = gE v w from g.apply_comm x w v]
        ring
      have hterm1 : a ^ 2 * gE v v ≤ a ^ 2 * (-r) :=
        mul_le_mul_of_nonneg_left hv.1 (sq_nonneg a)
      have hterm2 : 2 * a * b * gE v w ≤ 2 * a * b * (-r) :=
        mul_le_mul_of_nonneg_left hvw (by positivity)
      have hterm3 : b ^ 2 * gE w w ≤ b ^ 2 * (-r) :=
        mul_le_mul_of_nonneg_left hw.1 (sq_nonneg b)
      have hsum : a ^ 2 * (-r) + 2 * a * b * (-r) + b ^ 2 * (-r) = -r := by
        calc a ^ 2 * (-r) + 2 * a * b * (-r) + b ^ 2 * (-r)
            = (a + b) ^ 2 * (-r) := by ring
          _ = 1 ^ 2 * (-r) := by rw [hab]
          _ = -r := by ring
      linarith
    · have hexp : gE (a • v + b • w) T₀ = a * gE v T₀ + b * gE w T₀ := by
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      have h1 : a * gE v T₀ ≤ a * (-c_T) := mul_le_mul_of_nonneg_left hv.2.1 ha
      have h2 : b * gE w T₀ ≤ b * (-c_T) := mul_le_mul_of_nonneg_left hw.2.1 hb
      have hsum : a * (-c_T) + b * (-c_T) = -c_T := by
        calc a * (-c_T) + b * (-c_T) = (a + b) * (-c_T) := by ring
          _ = 1 * (-c_T) := by rw [hab]
          _ = -c_T := by ring
      linarith
    · calc ‖a • v + b • w‖ ≤ ‖a • v‖ + ‖b • w‖ := norm_add_le _ _
        _ = a * ‖v‖ + b * ‖w‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * C + b * C := by gcongr; exacts [hv.2.2, hw.2.2]
        _ = C := by rw [← add_mul, hab, one_mul]
  · have h1 : IsClosed {w : E | gE w w ≤ -r} := isClosed_le
      (gE.continuous₂.comp (continuous_id.prodMk continuous_id)) continuous_const
    have h2 : IsClosed {w : E | gE w T₀ ≤ -c_T} := isClosed_le
      (gE.flip T₀).continuous continuous_const
    have h3 : IsClosed {w : E | ‖w‖ ≤ C} := isClosed_le continuous_norm continuous_const
    exact h1.inter (h2.inter h3)

private theorem chord_step_c0PiecewiseC1TimelikeFuture [I.Boundaryless] (hg : g.IsLorentzian)
    {τ_or : C1TimeOrientation g} {γ : ℝ → M} {a b ε : ℝ} (hε : 0 < ε)
    (hae : ∀ᵐ t ∂(volume.restrict (Icc a b)),
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧
        IsC0FutureCausalVector τ_or (γ t) (TauCeti.Manifold.curveVelocity I γ t))
    (htl : ∀ᵐ t ∂(volume.restrict (Icc a b)),
      g (γ t) (TauCeti.Manifold.curveVelocity I γ t) (TauCeti.Manifold.curveVelocity I γ t) < -ε)
    {t₀ s₁ s₂ : ℝ} (hs₁₂ : s₁ < s₂) (hs₁a : a ≤ s₁) (hs₂b : s₂ ≤ b)
    {u₀ : Set ℝ} {C₀ : ℝ≥0} (hu₀_sub : Icc s₁ s₂ ⊆ u₀)
    (hlip : LipschitzOnWith C₀ (extChartAt I (γ t₀) ∘ γ) u₀)
    {r₀ : ℝ}
    (hr₀_sub : Metric.ball (extChartAt I (γ t₀) (γ t₀)) r₀ ⊆ (extChartAt I (γ t₀)).target)
    (hchart_ball : ∀ t ∈ Icc s₁ s₂,
      γ t ∈ (extChartAt I (γ t₀)).source ∧
      extChartAt I (γ t₀) (γ t) ∈ Metric.ball (extChartAt I (γ t₀) (γ t₀)) r₀)
    (hG_bound : ∀ y ∈ Metric.ball (extChartAt I (γ t₀) (γ t₀)) r₀,
      let x₀ := γ t₀
      let gE : E →L[ℝ] E →L[ℝ] ℝ := g x₀
      let T₀ : E := τ_or x₀
      let C : ℝ := max (C₀ : ℝ) 1
      let a₀ : ℝ := -gE T₀ T₀
      let c_T : ℝ := Real.sqrt (a₀ * (3 * ε / 4))
      let z := (extChartAt I x₀).symm y
      z ∈ (chartAt H x₀).source ∧
      ‖chartBilin g x₀ z - gE‖ < ε / (4 * C ^ 2) ∧
      ‖chartBilin g x₀ z (chartTimeField τ_or x₀ z) - gE T₀‖ < c_T / (2 * C)) :
    γ s₂ ∈ c0PiecewiseC1TimelikeFuture τ_or (γ s₁) := by
  set x₀ : M := γ t₀
  set p₀ : E := extChartAt I x₀ x₀
  set gE : E →L[ℝ] E →L[ℝ] ℝ := g x₀
  set T₀ : E := τ_or x₀
  set C : ℝ := max (C₀ : ℝ) 1
  set a₀ : ℝ := -gE T₀ T₀
  set c_T : ℝ := Real.sqrt (a₀ * (3 * ε / 4))
  have ha₀ : 0 < a₀ := neg_pos.mpr (τ_or.timelike x₀)
  have hcT : 0 < c_T := Real.sqrt_pos.mpr (by positivity)
  have hC_pos : 0 < C := by positivity
  have hC₀_le : (C₀ : ℝ) ≤ C := le_max_left _ _
  obtain ⟨-, -, hG_eval⟩ := chartBilin_continuousAt g x₀
  obtain ⟨-, -, hTe_eval⟩ := chartTimeField_continuousAt τ_or x₀
  let φ : ℝ → E := extChartAt I x₀ ∘ γ
  have hIcc_sub : Icc s₁ s₂ ⊆ Icc a b := Icc_subset_Icc hs₁a hs₂b
  have hφ_ac : AbsolutelyContinuousOnInterval φ s₁ s₂ := by
    have hlip_uIcc : LipschitzOnWith C₀ φ (uIcc s₁ s₂) := by
      rw [uIcc_of_le hs₁₂.le]; exact hlip.mono hu₀_sub
    exact hlip_uIcc.absolutelyContinuousOnInterval
  set S : Set E := {w : E | gE w w ≤ -(3 * ε / 4) ∧ gE w T₀ ≤ -c_T ∧ ‖w‖ ≤ C}
  obtain ⟨hS_conv, hS_closed⟩ :=
    convex_isClosed_c0TimelikeCone_bound hg τ_or x₀ (r := 3 * ε / 4) (C := C) (by positivity)
  have hae_S : ∀ᵐ t ∂(volume.restrict (Ioc s₁ s₂)), deriv φ t ∈ S := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    have hae_sub :=
      ae_mono (Measure.restrict_mono (Ioo_subset_Icc_self.trans hIcc_sub) le_rfl) hae
    have htl_sub :=
      ae_mono (Measure.restrict_mono (Ioo_subset_Icc_self.trans hIcc_sub) le_rfl) htl
    filter_upwards [hae_sub, htl_sub, ae_restrict_mem measurableSet_Ioo] with t ⟨hmd, hfc⟩ hlt ht
    have ht_icc : t ∈ Icc s₁ s₂ := Ioo_subset_Icc_self ht
    obtain ⟨ht_src, ht_ball⟩ := hchart_ball t ht_icc
    have hyt_eq : (extChartAt I x₀).symm (extChartAt I x₀ (γ t)) = γ t :=
      (extChartAt I x₀).left_inv ht_src
    have hG_t := hG_bound (extChartAt I x₀ (γ t)) ht_ball
    dsimp only at hG_t
    rw [hyt_eq] at hG_t
    obtain ⟨ht_csrc, hG_norm, hGT_norm⟩ := hG_t
    set v : TangentSpace I (γ t) := TauCeti.Manifold.curveVelocity I γ t
    have hφ_d : HasDerivAt φ (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (γ t) v) t := by
      have h1 := TauCeti.Manifold.hasDerivAt_comp_curve (mdifferentiableAt_extChartAt ht_csrc)
        (TauCeti.Manifold.hasMFDerivAt_curveVelocity hmd)
      simpa only [mvfderiv_apply_eq_mfderiv_apply] using h1
    set w : E := deriv φ t
    have hw_eq : w = mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (γ t) v := hφ_d.deriv
    let e := trivializationAt E (fun z : M ↦ TangentSpace I z) x₀
    have hsymm_w : e.symmL ℝ (γ t) w = v := by
      have hbase : γ t ∈ e.baseSet :=
        TangentBundle.trivializationAt_baseSet (I := I) x₀ ▸ ht_csrc
      have h1 : e.continuousLinearMapAt ℝ (γ t) v = w := by
        rw [hw_eq, ← TangentBundle.continuousLinearMapAt_trivializationAt (I := I) ht_csrc]; rfl
      rw [← h1]; exact Trivialization.symmL_continuousLinearMapAt (R := ℝ) e hbase v
    have hw_norm : ‖w‖ ≤ C := by
      have hu₀_nhds : u₀ ∈ 𝓝 t := Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2)
        (Ioo_subset_Icc_self.trans hu₀_sub)
      exact (norm_deriv_le_of_lipschitzOn hu₀_nhds hlip).trans hC₀_le
    have hGww : chartBilin g x₀ (γ t) w w < -ε := by
      rw [hG_eval (γ t) ht_csrc w w, hsymm_w]; exact hlt
    have hG_err : |gE w w - chartBilin g x₀ (γ t) w w| ≤
        ‖chartBilin g x₀ (γ t) - gE‖ * ‖w‖ ^ 2 := by
      have h3 : ‖((chartBilin g x₀ (γ t) - gE) w) w‖ ≤
          ‖chartBilin g x₀ (γ t) - gE‖ * ‖w‖ ^ 2 := by
        nlinarith only [((chartBilin g x₀ (γ t) - gE) w).le_opNorm w,
          (chartBilin g x₀ (γ t) - gE).le_opNorm w, norm_nonneg w]
      simpa only [sub_apply, Real.norm_eq_abs, abs_sub_comm] using h3
    have hG_err2 : ‖chartBilin g x₀ (γ t) - gE‖ * ‖w‖ ^ 2 < ε / 4 := by
      calc ‖chartBilin g x₀ (γ t) - gE‖ * ‖w‖ ^ 2
          ≤ ‖chartBilin g x₀ (γ t) - gE‖ * C ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw_norm 2) (norm_nonneg _)
        _ < (ε / (4 * C ^ 2)) * C ^ 2 := mul_lt_mul_of_pos_right hG_norm (sq_pos_of_pos hC_pos)
        _ = ε / 4 := by field_simp
    have hgww : gE w w ≤ -(3 * ε / 4) := by
      linarith only [hGww, (abs_le.mp hG_err).2, hG_err2]
    have hGTw : chartBilin g x₀ (γ t) (chartTimeField τ_or x₀ (γ t)) w < 0 := by
      rw [hG_eval (γ t) ht_csrc (chartTimeField τ_or x₀ (γ t)) w, hTe_eval (γ t) ht_csrc, hsymm_w,
        g.apply_comm]
      exact ((isC0FutureCausalVector_iff _ _ _).mp hfc).2
    have hGT_err : |gE T₀ w - chartBilin g x₀ (γ t) (chartTimeField τ_or x₀ (γ t)) w| ≤
        ‖chartBilin g x₀ (γ t) (chartTimeField τ_or x₀ (γ t)) - gE T₀‖ * ‖w‖ := by
      simpa only [sub_apply, Real.norm_eq_abs, abs_sub_comm] using
        (chartBilin g x₀ (γ t) (chartTimeField τ_or x₀ (γ t)) - gE T₀).le_opNorm w
    have hGT_err2 : ‖chartBilin g x₀ (γ t) (chartTimeField τ_or x₀ (γ t)) - gE T₀‖ * ‖w‖ <
        c_T / 2 := by
      calc ‖chartBilin g x₀ (γ t) (chartTimeField τ_or x₀ (γ t)) - gE T₀‖ * ‖w‖
          ≤ ‖chartBilin g x₀ (γ t) (chartTimeField τ_or x₀ (γ t)) - gE T₀‖ * C :=
            mul_le_mul_of_nonneg_left hw_norm (norm_nonneg _)
        _ < (c_T / (2 * C)) * C := mul_lt_mul_of_pos_right hGT_norm hC_pos
        _ = c_T / 2 := by field_simp
    have hgTw_ub : gE T₀ w < c_T := by
      linarith only [hGTw, (abs_le.mp hGT_err).2, hGT_err2, hcT]
    have hgTw_sq : c_T ^ 2 ≤ gE T₀ w ^ 2 := by
      set α : ℝ := -gE T₀ w / a₀
      set P : E := w - α • T₀
      have hP : gE T₀ P = 0 := by
        have hT0 : gE T₀ T₀ ≠ 0 := (τ_or.timelike x₀).ne
        simp only [P, map_sub, map_smul, smul_eq_mul, α, a₀]
        rw [neg_div_neg_eq, div_mul_cancel₀ _ hT0, sub_self]
      have hPP_nn : 0 ≤ gE P P := hg.nonneg_of_ortho_timelike (τ_or.timelike x₀) hP
      have hsplit : gE w w = -a₀ * α ^ 2 + gE P P := by
        conv_lhs => rw [show w = α • T₀ + P by simp [P]]
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hP,
          show gE P T₀ = gE T₀ P from g.apply_comm x₀ P (τ_or x₀), a₀]
        ring
      have hα_sq : 3 * ε / 4 ≤ a₀ * α ^ 2 := by linarith only [hgww, hPP_nn, hsplit]
      have h_eq : a₀ * (a₀ * α ^ 2) = gE T₀ w ^ 2 := by
        dsimp only [α]; field_simp [ha₀.ne']
      have hcT2 : c_T ^ 2 = a₀ * (3 * ε / 4) := Real.sq_sqrt (by positivity)
      nlinarith only [hα_sq, h_eq, hcT2, ha₀]
    have hgTw_lb : gE w T₀ ≤ -c_T := by
      rw [show gE w T₀ = gE T₀ w from g.apply_comm x₀ w (τ_or x₀)]
      nlinarith only [hgTw_ub, hgTw_sq, hcT]
    exact ⟨hgww, hgTw_lb, hw_norm⟩
  have hvol_ne0 : volume (Ioc s₁ s₂) ≠ 0 := by
    rw [Real.volume_Ioc, ne_eq, ENNReal.ofReal_eq_zero]; linarith [hs₁₂]
  have havg_mem : (s₂ - s₁)⁻¹ • (φ s₂ - φ s₁) ∈ S := by
    have havg := hS_conv.set_average_mem hS_closed hvol_ne0 measure_Ioc_lt_top.ne hae_S
      hφ_ac.integrableOn_deriv_Ioc
    rw [MeasureTheory.setAverage_eq, Real.volume_real_Ioc_of_le hs₁₂.le,
      ← intervalIntegral.integral_of_le hs₁₂.le,
      hφ_ac.integral_deriv_eq_sub_of_finiteDimensional] at havg
    exact havg
  set wBar : E := (s₂ - s₁)⁻¹ • (φ s₂ - φ s₁)
  set y₁ : E := φ s₁
  set y₂ : E := φ s₂
  have hy₁_ball : y₁ ∈ Metric.ball p₀ r₀ := (hchart_ball s₁ (left_mem_Icc.mpr hs₁₂.le)).2
  have hy₂_ball : y₂ ∈ Metric.ball p₀ r₀ := (hchart_ball s₂ (right_mem_Icc.mpr hs₁₂.le)).2
  let η : ℝ → E := fun t ↦ y₁ + (t - s₁) • wBar
  have hη_ball : ∀ t ∈ Icc s₁ s₂, η t ∈ Metric.ball p₀ r₀ := fun t ht ↦ by
    set u : ℝ := (t - s₁) / (s₂ - s₁)
    have hba_pos : 0 < s₂ - s₁ := sub_pos.mpr hs₁₂
    have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr ht.1) hba_pos.le
    have hu1 : u ≤ 1 := (div_le_one hba_pos).mpr (sub_le_sub_right ht.2 s₁)
    have hη_eq : η t = (1 - u) • y₁ + u • y₂ := by
      have huw : (t - s₁) • wBar = u • (y₂ - y₁) := by
        dsimp only [wBar, u, y₁, y₂]; rw [smul_smul, div_eq_mul_inv]
      dsimp only [η]
      rw [huw, sub_smul, one_smul, smul_sub]
      abel
    rw [hη_eq]
    exact (convex_ball p₀ r₀) hy₁_ball hy₂_ball (sub_nonneg.mpr hu1) hu0 (sub_add_cancel 1 u)
  have hpc1 : IsC0PiecewiseC1TimelikeCurveOn τ_or ((extChartAt I x₀).symm ∘ η) s₁ s₂ := by
    refine isC0PiecewiseC1TimelikeCurveOn_chartLine hs₁₂ (fun t ht ↦ hr₀_sub (hη_ball t ht))
      fun t ht ↦ ?_
    have hy_ball : η t ∈ Metric.ball p₀ r₀ := hη_ball t ht
    have hy_tgt : η t ∈ (extChartAt I x₀).target := hr₀_sub hy_ball
    set z : M := (extChartAt I x₀).symm (η t)
    obtain ⟨hz_csrc, hz_G, hz_GT⟩ := hG_bound (η t) hy_ball
    have hmf : mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm (η t) wBar =
        (trivializationAt E (fun u : M ↦ TangentSpace I u) x₀).symmL ℝ z wBar := by
      rw [mfderiv_extChartAt_symm_eq_symmL x₀ hy_tgt]; rfl
    rw [isC0FutureTimelikeVector_iff, hmf, ← hG_eval z hz_csrc wBar wBar,
      ← hTe_eval z hz_csrc, ← hG_eval z hz_csrc wBar (chartTimeField τ_or x₀ z)]
    have hG_err : |chartBilin g x₀ z wBar wBar - gE wBar wBar| ≤
        ‖chartBilin g x₀ z - gE‖ * ‖wBar‖ ^ 2 := by
      have h3 : ‖((chartBilin g x₀ z - gE) wBar) wBar‖ ≤
          ‖chartBilin g x₀ z - gE‖ * ‖wBar‖ ^ 2 := by
        nlinarith only [((chartBilin g x₀ z - gE) wBar).le_opNorm wBar,
          (chartBilin g x₀ z - gE).le_opNorm wBar, norm_nonneg wBar]
      simpa only [sub_apply, Real.norm_eq_abs] using h3
    have hG_err2 : ‖chartBilin g x₀ z - gE‖ * ‖wBar‖ ^ 2 < ε / 4 := by
      calc ‖chartBilin g x₀ z - gE‖ * ‖wBar‖ ^ 2
          ≤ ‖chartBilin g x₀ z - gE‖ * C ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg wBar) havg_mem.2.2 2)
              (norm_nonneg _)
        _ < (ε / (4 * C ^ 2)) * C ^ 2 := mul_lt_mul_of_pos_right hz_G (sq_pos_of_pos hC_pos)
        _ = ε / 4 := by field_simp
    have h1 : chartBilin g x₀ z wBar wBar < 0 := by
      linarith only [havg_mem.1, (abs_le.mp hG_err).2, hG_err2, hε]
    have hGT_err : |chartBilin g x₀ z (chartTimeField τ_or x₀ z) wBar - gE T₀ wBar| ≤
        ‖chartBilin g x₀ z (chartTimeField τ_or x₀ z) - gE T₀‖ * ‖wBar‖ := by
      simpa only [sub_apply, Real.norm_eq_abs] using
        (chartBilin g x₀ z (chartTimeField τ_or x₀ z) - gE T₀).le_opNorm wBar
    have hGT_err2 : ‖chartBilin g x₀ z (chartTimeField τ_or x₀ z) - gE T₀‖ * ‖wBar‖ <
        c_T / 2 := by
      calc ‖chartBilin g x₀ z (chartTimeField τ_or x₀ z) - gE T₀‖ * ‖wBar‖
          ≤ ‖chartBilin g x₀ z (chartTimeField τ_or x₀ z) - gE T₀‖ * C :=
            mul_le_mul_of_nonneg_left havg_mem.2.2 (norm_nonneg _)
        _ < (c_T / (2 * C)) * C := mul_lt_mul_of_pos_right hz_GT hC_pos
        _ = c_T / 2 := by field_simp
    have h2 : chartBilin g x₀ z wBar (chartTimeField τ_or x₀ z) < 0 := by
      have hcomm1 : chartBilin g x₀ z wBar (chartTimeField τ_or x₀ z) =
          chartBilin g x₀ z (chartTimeField τ_or x₀ z) wBar := by
        rw [hG_eval z hz_csrc wBar (chartTimeField τ_or x₀ z),
          hG_eval z hz_csrc (chartTimeField τ_or x₀ z) wBar, g.apply_comm]
      have hcomm2 : gE T₀ wBar = gE wBar T₀ := g.apply_comm x₀ _ _
      linarith only [hcomm1, hcomm2, havg_mem.2.1, (abs_le.mp hGT_err).2, hGT_err2, hcT]
    exact ⟨h1, h2⟩
  have hs₁_eq : ((extChartAt I x₀).symm ∘ η) s₁ = γ s₁ := by
    simp only [Function.comp_apply, η, sub_self, zero_smul, add_zero, y₁, φ]
    exact (extChartAt I x₀).left_inv (hchart_ball s₁ (left_mem_Icc.mpr hs₁₂.le)).1
  have hs₂_eq : ((extChartAt I x₀).symm ∘ η) s₂ = γ s₂ := by
    have hw_eq : (s₂ - s₁) • wBar = y₂ - y₁ := by
      dsimp only [wBar]; rw [smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr hs₁₂.ne'), one_smul]
    simp only [Function.comp_apply, η, hw_eq, add_sub_cancel, y₂, φ]
    exact (extChartAt I x₀).left_inv (hchart_ball s₂ (right_mem_Icc.mpr hs₁₂.le)).1
  exact (mem_c0PiecewiseC1TimelikeFuture_iff _ _ _).mpr
    ⟨(extChartAt I x₀).symm ∘ η, s₁, s₂, hpc1, hs₁_eq, hs₂_eq⟩

/-! ### 2. Piecewise-`C¹` Chord Smoothing (`I⁺ = I⁺_{C¹}`) -/

/-- **Piecewise-`C¹` chord smoothing (`I⁺ = I⁺_{C¹}`).** On a finite-dimensional boundaryless
Lorentzian spacetime, a point `q` is reachable from `p` by a locally Lipschitz uniformly
future-pointing timelike curve if and only if it is reachable by a piecewise `C¹` future-pointing
timelike curve. -/
theorem c0TimelikeFuture_eq_c0PiecewiseC1TimelikeFuture [I.Boundaryless]
    (hg : g.IsLorentzian) (τ_or : C1TimeOrientation g) (p : M) :
    c0TimelikeFuture τ_or p = c0PiecewiseC1TimelikeFuture τ_or p := by
  refine Subset.antisymm ?_ (c0PiecewiseC1TimelikeFuture_subset_c0TimelikeFuture τ_or p)
  intro q hq
  rw [mem_c0TimelikeFuture_iff] at hq
  obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := hq
  obtain ⟨hfc, ε, hε, htl⟩ := (isC0FutureTimelikeCurveOn_iff τ_or γ a b).mp hγ
  have hab : a < b := hfc.lt
  have hloc := hfc.isLocalLipschitzCurveOn
  have hae := ((isC0FutureCausalCurveOn_iff τ_or γ a b).mp hfc).2.2
  have hcover : ∀ t₀ : Icc a b, ∃ ρ > 0, ∃ (u₀ : Set ℝ) (C₀ : ℝ≥0) (r₀ : ℝ),
      Icc a b ∩ Metric.ball t₀.1 ρ ⊆ u₀ ∧
      LipschitzOnWith C₀ (extChartAt I (γ t₀.1) ∘ γ) u₀ ∧
      Metric.ball (extChartAt I (γ t₀.1) (γ t₀.1)) r₀ ⊆ (extChartAt I (γ t₀.1)).target ∧
      (∀ t ∈ Icc a b ∩ Metric.ball t₀.1 ρ,
        γ t ∈ (extChartAt I (γ t₀.1)).source ∧
        extChartAt I (γ t₀.1) (γ t) ∈ Metric.ball (extChartAt I (γ t₀.1) (γ t₀.1)) r₀) ∧
      ∀ y ∈ Metric.ball (extChartAt I (γ t₀.1) (γ t₀.1)) r₀,
        let x₀ := γ t₀.1
        let gE : E →L[ℝ] E →L[ℝ] ℝ := g x₀
        let T₀ : E := τ_or x₀
        let C : ℝ := max (C₀ : ℝ) 1
        let a₀ : ℝ := -gE T₀ T₀
        let c_T : ℝ := Real.sqrt (a₀ * (3 * ε / 4))
        let z := (extChartAt I x₀).symm y
        z ∈ (chartAt H x₀).source ∧
        ‖chartBilin g x₀ z - gE‖ < ε / (4 * C ^ 2) ∧
        ‖chartBilin g x₀ z (chartTimeField τ_or x₀ z) - gE T₀‖ < c_T / (2 * C) := by
    rintro ⟨t₀, ht₀⟩
    obtain ⟨u₀, C₀, hu₀, -, hlip₀⟩ :=
      ((TauCeti.Manifold.isLocalLipschitzCurveOn_iff I γ (Icc a b)).mp hloc).2 t₀ ht₀
    let x₀ : M := γ t₀
    let p₀ : E := extChartAt I x₀ x₀
    let gE : E →L[ℝ] E →L[ℝ] ℝ := g x₀
    let T₀ : E := τ_or x₀
    obtain ⟨hG_cont, hG0, -⟩ := chartBilin_continuousAt g x₀
    obtain ⟨hTe_cont, hTe0, -⟩ := chartTimeField_continuousAt τ_or x₀
    have hGT_cont : ContinuousAt (fun z ↦ chartBilin g x₀ z (chartTimeField τ_or x₀ z)) x₀ :=
      hG_cont.clm_apply hTe_cont
    let C : ℝ := max (C₀ : ℝ) 1
    let a₀ : ℝ := -gE T₀ T₀
    have ha₀ : 0 < a₀ := neg_pos.mpr (τ_or.timelike x₀)
    let c_T : ℝ := Real.sqrt (a₀ * (3 * ε / 4))
    have hcT : 0 < c_T := Real.sqrt_pos.mpr (by positivity)
    have hC_pos : 0 < C := by positivity
    have hηG : 0 < ε / (4 * C ^ 2) := by positivity
    have hηGT : 0 < c_T / (2 * C) := by positivity
    have hev_x : ∀ᶠ z in 𝓝 x₀, z ∈ (chartAt H x₀).source ∧
        ‖chartBilin g x₀ z - gE‖ < ε / (4 * C ^ 2) ∧
        ‖chartBilin g x₀ z (chartTimeField τ_or x₀ z) - gE T₀‖ < c_T / (2 * C) := by
      refine Filter.Eventually.and (chart_source_mem_nhds H x₀) (Filter.Eventually.and ?_ ?_)
      · have hG_tend : Tendsto (chartBilin g x₀) (𝓝 x₀) (𝓝 gE) := by
          have h := hG_cont.tendsto; rwa [hG0] at h
        exact (Metric.tendsto_nhds.mp hG_tend _ hηG).mono fun z hz ↦ by
          change dist (chartBilin g x₀ z) gE < ε / (4 * C ^ 2) at hz
          rwa [dist_eq_norm] at hz
      · have hGT_tend : Tendsto (fun z ↦ chartBilin g x₀ z (chartTimeField τ_or x₀ z))
            (𝓝 x₀) (𝓝 (gE T₀)) := by
          have h := hGT_cont.tendsto; rwa [hG0, hTe0] at h
        exact (Metric.tendsto_nhds.mp hGT_tend _ hηGT).mono fun z hz ↦ by
          change dist (chartBilin g x₀ z (chartTimeField τ_or x₀ z)) (gE T₀) < c_T / (2 * C) at hz
          rwa [dist_eq_norm] at hz
    have hsymm_tend : Tendsto (extChartAt I x₀).symm (𝓝 p₀) (𝓝 x₀) := by
      have h := (continuousAt_extChartAt_symm (I := I) x₀).tendsto
      rwa [extChartAt_to_inv x₀] at h
    have hev_y : ∀ᶠ y in 𝓝 p₀, y ∈ (extChartAt I x₀).target ∧
        (extChartAt I x₀).symm y ∈ (chartAt H x₀).source ∧
        ‖chartBilin g x₀ ((extChartAt I x₀).symm y) - gE‖ < ε / (4 * C ^ 2) ∧
        ‖chartBilin g x₀ ((extChartAt I x₀).symm y)
          (chartTimeField τ_or x₀ ((extChartAt I x₀).symm y)) - gE T₀‖ < c_T / (2 * C) :=
      Filter.Eventually.and (extChartAt_target_mem_nhds x₀) (hsymm_tend.eventually hev_x)
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hev_y
    let V₀ : Set M := (extChartAt I x₀).source ∩ (extChartAt I x₀) ⁻¹' Metric.ball p₀ r₀
    have hV₀_open : IsOpen V₀ := isOpen_extChartAt_preimage' x₀ Metric.isOpen_ball
    have hx₀_V₀ : x₀ ∈ V₀ := ⟨mem_extChartAt_source x₀, Metric.mem_ball_self hr₀⟩
    have hpre_mem : γ ⁻¹' V₀ ∈ 𝓝[Icc a b] t₀ :=
      (hloc.continuousOn t₀ ht₀).preimage_mem_nhdsWithin (hV₀_open.mem_nhds hx₀_V₀)
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhdsWithin_iff.mp (inter_mem hu₀ hpre_mem)
    refine ⟨ρ, hρ, u₀, C₀, r₀, fun t ht ↦ (hρ_sub ⟨ht.2, ht.1⟩).1, hlip₀,
      fun y hy ↦ (hr₀_sub hy).1, fun t ht ↦ (hρ_sub ⟨ht.2, ht.1⟩).2,
      fun y hy ↦ (hr₀_sub hy).2⟩
  choose ρ hρ_pos u₀ C₀ r₀ hu₀_sub hlip₀ hr₀_sub hchart_ball hG_bound using hcover
  obtain ⟨δ_L, hδL_pos, hlebesgue⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (c := fun t₀ : Icc a b ↦ Metric.ball t₀.1 (ρ t₀)) (fun _ ↦ Metric.isOpen_ball)
    fun t ht ↦ mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hρ_pos ⟨t, ht⟩)⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ_L)
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hΔ_lt : (b - a) / ((N : ℝ) + 1) < δ_L := by
    rw [div_lt_iff₀ hN1_pos]
    have h1 : b - a < (N : ℝ) * δ_L := (div_lt_iff₀ hδL_pos).mp hN
    linarith [mul_lt_mul_of_pos_left (lt_add_one (N : ℝ)) hδL_pos,
      show (N : ℝ) * δ_L = δ_L * N from mul_comm _ _]
  let s : ℕ → ℝ := fun k ↦ a + (k : ℝ) * ((b - a) / ((N : ℝ) + 1))
  have hs_step : ∀ k : ℕ, s k < s (k + 1) := fun k ↦ by
    dsimp only [s]; push_cast
    have hΔ_pos : 0 < (b - a) / ((N : ℝ) + 1) := div_pos (sub_pos.mpr hab) hN1_pos
    linarith
  have hs_icc : ∀ k : ℕ, k ≤ N + 1 → s k ∈ Icc a b := fun k hk ↦ by
    have hΔ_pos : 0 < (b - a) / ((N : ℝ) + 1) := div_pos (sub_pos.mpr hab) hN1_pos
    have hk_le : (k : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hk
    refine ⟨by dsimp only [s]; nlinarith [Nat.cast_nonneg (α := ℝ) k], ?_⟩
    calc s k = a + (k : ℝ) * ((b - a) / ((N : ℝ) + 1)) := rfl
      _ ≤ a + ((N : ℝ) + 1) * ((b - a) / ((N : ℝ) + 1)) := by gcongr
      _ = b := by field_simp [hN1_pos.ne']; ring
  have hstep_future : ∀ i : ℕ, i < N + 1 →
      γ (s (i + 1)) ∈ c0PiecewiseC1TimelikeFuture τ_or (γ (s i)) := fun i hi ↦ by
    set m : ℝ := (s i + s (i + 1)) / 2
    have hm_mem : m ∈ Icc a b := by
      have ha_le : a ≤ s i := (hs_icc i hi.le).1
      have hb_le : s (i + 1) ≤ b := (hs_icc (i + 1) hi).2
      dsimp only [m]
      exact ⟨by linarith [hs_step i], by linarith [hs_step i]⟩
    obtain ⟨t₀, ht₀_ball⟩ := hlebesgue m hm_mem
    have hIcc_in_ball : Icc (s i) (s (i + 1)) ⊆ Icc a b ∩ Metric.ball t₀.1 (ρ t₀) :=
      fun t ht ↦ ⟨⟨(hs_icc i hi.le).1.trans ht.1, ht.2.trans (hs_icc (i + 1) hi).2⟩,
        ht₀_ball (by
          rw [Metric.mem_ball, Real.dist_eq]
          have hsub : s (i + 1) - s i = (b - a) / ((N : ℝ) + 1) := by
            dsimp only [s]; push_cast; ring
          have habs : |t - m| ≤ (s (i + 1) - s i) / 2 := abs_le.mpr
            ⟨by dsimp only [m]; linarith [ht.1], by dsimp only [m]; linarith [ht.2]⟩
          linarith)⟩
    exact chord_step_c0PiecewiseC1TimelikeFuture hg hε hae htl (hs_step i)
      (hs_icc i hi.le).1 (hs_icc (i + 1) hi).2
      (fun t ht ↦ hu₀_sub t₀ (hIcc_in_ball ht)) (hlip₀ t₀) (hr₀_sub t₀)
      (fun t ht ↦ hchart_ball t₀ t (hIcc_in_ball ht)) (hG_bound t₀)
  have hind : ∀ k : ℕ, k ≤ N + 1 → 0 < k →
      γ (s k) ∈ c0PiecewiseC1TimelikeFuture τ_or (γ a) := by
    intro k hk_le hk_pos
    induction k with
    | zero => exact absurd hk_pos (lt_irrefl 0)
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simpa only [s, Nat.cast_zero, zero_mul, add_zero] using hstep_future 0 (Nat.succ_pos N)
      · exact mem_c0PiecewiseC1TimelikeFuture_trans (ih (Nat.le_of_succ_le hk_le) hk0)
          (hstep_future k hk_le)
  have hsN1 : s (N + 1) = b := by
    dsimp only [s]; push_cast; field_simp [hN1_pos.ne']; ring
  simpa only [hsN1] using hind (N + 1) le_rfl (Nat.succ_pos N)

/-- Time-dual chord smoothing: the uniform past timelike cone `c0TimelikePast τ_or p` coincides
with `c0PiecewiseC1TimelikeFuture τ_or.neg p`. -/
theorem c0TimelikePast_eq_c0PiecewiseC1TimelikePast [I.Boundaryless]
    (hg : g.IsLorentzian) (τ_or : C1TimeOrientation g) (p : M) :
    c0TimelikePast τ_or p = c0PiecewiseC1TimelikeFuture τ_or.neg p := by
  rw [c0TimelikePast_def]
  exact c0TimelikeFuture_eq_c0PiecewiseC1TimelikeFuture hg τ_or.neg p

end ChordSmoothing

section TopologicalProperties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContinuousNondegenerateMetric I M}

/-! ### 3. Openness and Closure Properties of Timelike Cones -/

/-- On a boundaryless smooth manifold, the piecewise `C¹` timelike future
`c0PiecewiseC1TimelikeFuture` is open. -/
theorem isOpen_c0PiecewiseC1TimelikeFuture [I.Boundaryless]
    (τ_or : C1TimeOrientation g) (p : M) : IsOpen (c0PiecewiseC1TimelikeFuture τ_or p) := by
  refine isOpen_iff_mem_nhds.mpr fun q hq ↦ ?_
  rw [mem_c0PiecewiseC1TimelikeFuture_iff] at hq
  obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := hq
  obtain ⟨k, pt, hpa, hpb, hpt, hsm, hvel⟩ :=
    (isC0PiecewiseC1TimelikeCurveOn_iff τ_or γ a b).mp hγ
  set u : ℝ := pt (Fin.last k).castSucc
  have hub : u < b := by
    have h := hpt (Fin.last k); rwa [Fin.succ_last, hpb] at h
  have hau : a ≤ u := by
    rw [← hpa]
    exact (Fin.strictMono_iff_lt_succ.mpr hpt).monotone (Fin.zero_le _)
  have hsm_last : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc u b) := by
    have h := hsm (Fin.last k); rwa [Fin.succ_last, hpb] at h
  have hvel_last : ∀ t ∈ Icc u b, IsC0FutureTimelikeVector τ_or (γ t)
      (TauCeti.Manifold.curveVelocityWithin I γ (Icc u b) t) := by
    have h := hvel (Fin.last k); rwa [Fin.succ_last, hpb] at h
  set w₀ : TangentSpace I (γ b) := TauCeti.Manifold.curveVelocityWithin I γ (Icc u b) b
  obtain ⟨r, hr, δ, hδ, hr_sub, hball⟩ :=
    exists_c0FutureTimelike_chart_ball (hvel_last b (right_mem_Icc.mpr hub.le))
  let φ : ℝ → E := extChartAt I (γ b) ∘ γ
  have hmd_b : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ (Icc u b) b :=
    hsm_last.mdifferentiableOn one_ne_zero b (right_mem_Icc.mpr hub.le)
  have hφ_deriv : HasDerivWithinAt φ (show E from w₀) (Icc u b) b :=
    TauCeti.Manifold.hasDerivWithinAt_extChartAt_comp_curve
      (TauCeti.Manifold.hasMFDerivWithinAt_curveVelocityWithin hmd_b)
  have hle_icc : 𝓝[<] b ≤ 𝓝[Icc u b] b :=
    nhdsWithin_le_of_mem (mem_of_superset (Ico_mem_nhdsLT hub) Ico_subset_Icc_self)
  have hle_diff : 𝓝[<] b ≤ 𝓝[Icc u b \ {b}] b :=
    nhdsWithin_le_of_mem (mem_of_superset (Ico_mem_nhdsLT hub)
      fun _ hs ↦ ⟨Ico_subset_Icc_self hs, hs.2.ne⟩)
  have hev_oo : ∀ᶠ s in 𝓝[<] b, s ∈ Ioo u b := Ioo_mem_nhdsLT hub
  have hev_src : ∀ᶠ s in 𝓝[<] b, γ s ∈ (extChartAt I (γ b)).source :=
    hle_icc ((hsm_last.continuousOn b (right_mem_Icc.mpr hub.le)).preimage_mem_nhdsWithin
      (extChartAt_source_mem_nhds (γ b)))
  have hev_ball : ∀ᶠ s in 𝓝[<] b, φ s ∈ Metric.ball (extChartAt I (γ b) (γ b)) (r / 2) :=
    hle_icc (hφ_deriv.continuousWithinAt.preimage_mem_nhdsWithin
      (Metric.ball_mem_nhds (extChartAt I (γ b) (γ b)) (by positivity)))
  have hev_slope : ∀ᶠ s in 𝓝[<] b, slope φ b s ∈ Metric.ball (show E from w₀) (δ / 2) :=
    hle_diff ((hasDerivWithinAt_iff_tendsto_slope.mp hφ_deriv).eventually
      (Metric.ball_mem_nhds (show E from w₀) (by positivity)))
  obtain ⟨s, hs_oo, hs_src, hs_ball, hs_slope⟩ :=
    (hev_oo.and (hev_src.and (hev_ball.and hev_slope))).exists
  have hγs_fut : γ s ∈ c0PiecewiseC1TimelikeFuture τ_or (γ a) :=
    (mem_c0PiecewiseC1TimelikeFuture_iff _ _ _).mpr
      ⟨γ, a, s, hγ.mono le_rfl (hau.trans_lt hs_oo.1) hs_oo.2.le, rfl, rfl⟩
  have hε₀ : 0 < min (r / 2) ((b - s) * (δ / 2)) := by
    have : 0 < b - s := sub_pos.mpr hs_oo.2
    positivity
  set ε₀ : ℝ := min (r / 2) ((b - s) * (δ / 2))
  let V : Set M := (extChartAt I (γ b)).source ∩
    (extChartAt I (γ b)) ⁻¹' Metric.ball (extChartAt I (γ b) (γ b)) ε₀
  refine mem_nhds_iff.mpr ⟨V, ?_, isOpen_extChartAt_preimage' (γ b) Metric.isOpen_ball,
    ⟨mem_extChartAt_source (γ b), Metric.mem_ball_self hε₀⟩⟩
  rintro q' ⟨hq'_src, hq'_ball⟩
  have hs_ball_r : φ s ∈ Metric.ball (extChartAt I (γ b) (γ b)) r :=
    Metric.ball_subset_ball (by linarith) hs_ball
  have hq'_ball_r : extChartAt I (γ b) q' ∈ Metric.ball (extChartAt I (γ b) (γ b)) r :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (by linarith)) hq'_ball
  have hdir_ball : (b - s)⁻¹ • (extChartAt I (γ b) q' - φ s) ∈
      Metric.ball (show E from w₀) δ := by
    have hsplit : (b - s)⁻¹ • (extChartAt I (γ b) q' - φ s) - (show E from w₀) =
        (b - s)⁻¹ • (extChartAt I (γ b) q' - extChartAt I (γ b) (γ b)) +
          (slope φ b s - (show E from w₀)) := by
      have hsl : slope φ b s = (b - s)⁻¹ • (extChartAt I (γ b) (γ b) - φ s) := by
        rw [slope_def_module, show φ b = extChartAt I (γ b) (γ b) from rfl,
          show s - b = -(b - s) by ring,
          show φ s - extChartAt I (γ b) (γ b) = -(extChartAt I (γ b) (γ b) - φ s) by abel,
          inv_neg, neg_smul_neg]
      rw [hsl, show extChartAt I (γ b) q' - φ s =
        (extChartAt I (γ b) q' - extChartAt I (γ b) (γ b)) +
          (extChartAt I (γ b) (γ b) - φ s) by abel, smul_add]
      abel
    have h1 : ‖(b - s)⁻¹ • (extChartAt I (γ b) q' - extChartAt I (γ b) (γ b))‖ < δ / 2 := by
      have hbs : 0 < b - s := sub_pos.mpr hs_oo.2
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hbs.le)]
      have hdist : ‖extChartAt I (γ b) q' - extChartAt I (γ b) (γ b)‖ < (b - s) * (δ / 2) := by
        have hq' := Metric.mem_ball.mp hq'_ball
        rw [dist_eq_norm] at hq'
        exact hq'.trans_le (min_le_right (r / 2) ((b - s) * (δ / 2)))
      calc (b - s)⁻¹ * ‖extChartAt I (γ b) q' - extChartAt I (γ b) (γ b)‖
          < (b - s)⁻¹ * ((b - s) * (δ / 2)) := mul_lt_mul_of_pos_left hdist (inv_pos.mpr hbs)
        _ = δ / 2 := by field_simp
    have h2 : ‖slope φ b s - (show E from w₀)‖ < δ / 2 := by
      have hs' := Metric.mem_ball.mp hs_slope
      rwa [dist_eq_norm] at hs'
    rw [Metric.mem_ball, dist_eq_norm, hsplit]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hseg := (c0PiecewiseC1TimelikeFuture_of_chart_segment hr_sub hball hs_ball_r hq'_ball_r
    hs_oo.2 hdir_ball).2
  dsimp only [φ, Function.comp_apply] at hseg
  rw [(extChartAt I (γ b)).left_inv hq'_src, (extChartAt I (γ b)).left_inv hs_src] at hseg
  exact mem_c0PiecewiseC1TimelikeFuture_trans hγs_fut hseg

/-- On a finite-dimensional boundaryless Lorentzian spacetime, the timelike future
`c0TimelikeFuture τ_or p` is open. -/
theorem isOpen_c0TimelikeFuture [FiniteDimensional ℝ E] [I.Boundaryless]
    (hg : g.IsLorentzian) (τ_or : C1TimeOrientation g) (p : M) :
    IsOpen (c0TimelikeFuture τ_or p) := by
  rw [c0TimelikeFuture_eq_c0PiecewiseC1TimelikeFuture hg τ_or p]
  exact isOpen_c0PiecewiseC1TimelikeFuture τ_or p

/-- On a finite-dimensional boundaryless Lorentzian spacetime, the timelike past
`c0TimelikePast τ_or p` is open. -/
theorem isOpen_c0TimelikePast [FiniteDimensional ℝ E] [I.Boundaryless]
    (hg : g.IsLorentzian) (τ_or : C1TimeOrientation g) (p : M) :
    IsOpen (c0TimelikePast τ_or p) := by
  rw [c0TimelikePast_def]
  exact isOpen_c0TimelikeFuture hg τ_or.neg p

/-- On a finite-dimensional boundaryless Lorentzian spacetime, the chronological relation
`{(p, q) | q ∈ c0TimelikeFuture τ_or p}` is open in `M × M`. -/
theorem isOpen_c0TimelikeFuture_prod [FiniteDimensional ℝ E] [I.Boundaryless]
    (hg : g.IsLorentzian) (τ_or : C1TimeOrientation g) :
    IsOpen {r : M × M | r.2 ∈ c0TimelikeFuture τ_or r.1} := by
  refine isOpen_iff_mem_nhds.mpr fun ⟨p₀, q₀⟩ hq₀ ↦ ?_
  change q₀ ∈ c0TimelikeFuture τ_or p₀ at hq₀
  rw [mem_c0TimelikeFuture_iff] at hq₀
  obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := hq₀
  let m : M := γ ((a + b) / 2)
  have h1 : m ∈ c0TimelikeFuture τ_or (γ a) := (mem_c0TimelikeFuture_iff _ _ _).mpr
    ⟨γ, a, (a + b) / 2, hγ.mono le_rfl (by linarith [hγ.lt]) (by linarith [hγ.lt]), rfl, rfl⟩
  have h2 : γ b ∈ c0TimelikeFuture τ_or m := (mem_c0TimelikeFuture_iff _ _ _).mpr
    ⟨γ, (a + b) / 2, b, hγ.mono (by linarith [hγ.lt]) (by linarith [hγ.lt]) le_rfl, rfl, rfl⟩
  have hm1 : γ a ∈ c0TimelikePast τ_or m :=
    (mem_c0TimelikeFuture_iff_mem_c0TimelikePast τ_or (γ a) m).mp h1
  refine mem_nhds_iff.mpr ⟨c0TimelikePast τ_or m ×ˢ c0TimelikeFuture τ_or m, ?_,
    (isOpen_c0TimelikePast hg τ_or m).prod (isOpen_c0TimelikeFuture hg τ_or m), ⟨hm1, h2⟩⟩
  rintro ⟨p, q⟩ ⟨hp, hq⟩
  exact mem_c0TimelikeFuture_trans
    ((mem_c0TimelikeFuture_iff_mem_c0TimelikePast τ_or p m).mpr hp) hq

/-- Every point `p` lies in the closure of its timelike future `c0TimelikeFuture τ_or p`. -/
theorem self_mem_closure_c0TimelikeFuture [I.Boundaryless]
    (τ_or : C1TimeOrientation g) (p : M) : p ∈ closure (c0TimelikeFuture τ_or p) := by
  refine mem_closure_iff.mpr fun U hU hpU ↦ ?_
  obtain ⟨r, hr, δ, hδ, hr_sub, hball⟩ :=
    exists_c0FutureTimelike_chart_ball (τ_or.isC0FutureTimelikeVector_self p)
  let p₀ : E := extChartAt I p p
  let T₀ : E := τ_or p
  have hpre : (extChartAt I p).symm ⁻¹' U ∈ 𝓝 p₀ :=
    (continuousAt_extChartAt_symm p).preimage_mem_nhds
      (by rw [extChartAt_to_inv]; exact hU.mem_nhds hpU)
  obtain ⟨r₁, hr₁, hr₁_sub⟩ :=
    Metric.mem_nhds_iff.mp (inter_mem (Metric.ball_mem_nhds p₀ hr) hpre)
  have hT_pos : 0 < ‖T₀‖ := norm_pos_iff.mpr (τ_or.apply_ne_zero p)
  set t : ℝ := r₁ / (2 * ‖T₀‖)
  have ht_pos : 0 < t := by positivity
  set y₂ : E := p₀ + t • T₀
  have hy₂_r₁ : y₂ ∈ Metric.ball p₀ r₁ := by
    rw [Metric.mem_ball, dist_eq_norm, show y₂ - p₀ = t • T₀ by simp [y₂],
      norm_smul, Real.norm_of_nonneg ht_pos.le]
    calc t * ‖T₀‖ = r₁ / 2 := by dsimp only [t]; field_simp
      _ < r₁ := half_lt_self hr₁
  have hy₂_ball : y₂ ∈ Metric.ball p₀ r := (hr₁_sub hy₂_r₁).1
  have hdir : (t - 0)⁻¹ • (y₂ - p₀) ∈ Metric.ball T₀ δ := by
    have heq : (t - 0)⁻¹ • (y₂ - p₀) = T₀ := by
      rw [sub_zero, show y₂ - p₀ = t • T₀ by simp [y₂], smul_smul,
        inv_mul_cancel₀ ht_pos.ne', one_smul]
    rw [heq]
    exact Metric.mem_ball_self hδ
  have hseg := (c0PiecewiseC1TimelikeFuture_of_chart_segment hr_sub hball
    (Metric.mem_ball_self hr) hy₂_ball ht_pos hdir).2
  rw [extChartAt_to_inv] at hseg
  exact ⟨(extChartAt I p).symm y₂, (hr₁_sub hy₂_r₁).2,
    c0PiecewiseC1TimelikeFuture_subset_c0TimelikeFuture τ_or p hseg⟩

/-- Every point `p` lies in the closure of its timelike past `c0TimelikePast τ_or p`. -/
theorem self_mem_closure_c0TimelikePast [I.Boundaryless]
    (τ_or : C1TimeOrientation g) (p : M) : p ∈ closure (c0TimelikePast τ_or p) := by
  rw [c0TimelikePast_def]
  exact self_mem_closure_c0TimelikeFuture τ_or.neg p

/-- If `q ∈ closure (c0TimelikeFuture τ_or p)` and `r ∈ c0TimelikeFuture τ_or q`, then
`r ∈ c0TimelikeFuture τ_or p`. -/
theorem c0TimelikeFuture_subset_of_mem_closure_c0TimelikeFuture
    [FiniteDimensional ℝ E] [I.Boundaryless] (hg : g.IsLorentzian)
    (τ_or : C1TimeOrientation g) {p q r : M}
    (hpq : q ∈ closure (c0TimelikeFuture τ_or p)) (hqr : r ∈ c0TimelikeFuture τ_or q) :
    r ∈ c0TimelikeFuture τ_or p := by
  have hqp : q ∈ c0TimelikePast τ_or r :=
    (mem_c0TimelikeFuture_iff_mem_c0TimelikePast τ_or q r).mp hqr
  obtain ⟨x, hxr, hpx⟩ := mem_closure_iff.mp hpq (c0TimelikePast τ_or r)
    (isOpen_c0TimelikePast hg τ_or r) hqp
  exact mem_c0TimelikeFuture_trans hpx
    ((mem_c0TimelikeFuture_iff_mem_c0TimelikePast τ_or x r).mpr hxr)

/-- If `p ∈ closure (c0TimelikePast τ_or q)` and `x ∈ c0TimelikePast τ_or p`, then
`x ∈ c0TimelikePast τ_or q`. -/
theorem c0TimelikePast_subset_of_mem_closure_c0TimelikePast
    [FiniteDimensional ℝ E] [I.Boundaryless] (hg : g.IsLorentzian)
    (τ_or : C1TimeOrientation g) {p q x : M}
    (hpq : p ∈ closure (c0TimelikePast τ_or q)) (hxp : x ∈ c0TimelikePast τ_or p) :
    x ∈ c0TimelikePast τ_or q := by
  rw [c0TimelikePast_def] at hpq hxp ⊢
  exact c0TimelikeFuture_subset_of_mem_closure_c0TimelikeFuture hg τ_or.neg hpq hxp

/-- Transitivity of the closure of the timelike future relation: if
`q ∈ closure (c0TimelikeFuture τ_or p)` and `r ∈ closure (c0TimelikeFuture τ_or q)`, then
`r ∈ closure (c0TimelikeFuture τ_or p)`. -/
theorem mem_closure_c0TimelikeFuture_trans [FiniteDimensional ℝ E] [I.Boundaryless]
    (hg : g.IsLorentzian) (τ_or : C1TimeOrientation g) {p q r : M}
    (hpq : q ∈ closure (c0TimelikeFuture τ_or p))
    (hqr : r ∈ closure (c0TimelikeFuture τ_or q)) :
    r ∈ closure (c0TimelikeFuture τ_or p) :=
  mem_closure_iff.mpr fun U hU hrU ↦
    let ⟨y, hyU, hyq⟩ := mem_closure_iff.mp hqr U hU hrU
    ⟨y, hyU, c0TimelikeFuture_subset_of_mem_closure_c0TimelikeFuture hg τ_or hpq hyq⟩

end TopologicalProperties

end Lorentzian

end
