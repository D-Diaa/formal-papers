module

public import PaperLib.Geometry.Lorentzian.ContinuousGlobalCausality

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Local Coordinate Cone Comparison and Integrability Bounds for `C^0` Metrics

This module establishes the coordinate reverse-Minkowski integral inequality for future-pointing
causal curves, local chart upper-semicontinuity cone and Riemannian comparison bounds, and
integrability of the Lorentzian speed integrand for uniformly Riemannian-Lipschitz curves.

## Main declarations

* `Lorentzian.c0_reverse_minkowski_integral_bound`: coordinate integral reverse-Minkowski
  inequality for future-pointing causal curves inside a chart cone neighborhood.
* `Lorentzian.exists_c0Chart_length_upper_bounds`: around any point `x₀`, existence of an open
  chart neighborhood `U` and constants `δ`, `C₀`, `M_g` giving uniform cone comparison and
  Lorentzian integrand upper bounds in terms of coordinate velocities.
* `Lorentzian.ae_deriv_norm_le_and_integrableOn_sqrt_neg_metric_of_chart_bound`: almost-everywhere
  coordinate derivative bound and local integrability of `√(-g(γ', γ'))` for curves uniformly
  Lipschitz into `WithMetric g_R`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace Lorentzian

open TauCeti (WithMetric)

section ChartBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local instance instT2SpaceWithMetricContChart
    {g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} [T2Space M] :
    T2Space (WithMetric g_R) := (WithMetric.homeomorph g_R).symm.t2Space

local instance instPreconnectedSpaceWithMetricContChart
    {g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    [PreconnectedSpace M] : PreconnectedSpace (WithMetric g_R) :=
  PreconnectedSpace.mk <| by
    rw [← (WithMetric.homeomorph g_R).symm.surjective.range_eq, ← image_univ]
    exact isPreconnected_univ.image _ (WithMetric.homeomorph g_R).symm.continuous.continuousOn

local instance instT3SpaceWithMetricContChart [FiniteDimensional ℝ E]
    {g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} [T2Space M] :
    T3Space (WithMetric g_R) := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have : LocallyCompactSpace (WithMetric g_R) :=
    (WithMetric.homeomorph g_R).locallyCompactSpace_iff.mpr this
  infer_instance

private theorem c0_ortho_seminorm_integral_le [FiniteDimensional ℝ E]
    {g : ContinuousNondegenerateMetric I M}
    (hg : g.IsLorentzian) (τ_or : C1TimeOrientation g) (x₀ : M) {a b : ℝ} (hab : a ≤ b)
    {z : ℝ → E} (hz_int : IntegrableOn z (Ioc a b))
    (hz_perp : ∀ r ∈ Ioc a b, g x₀ (τ_or x₀) (z r) = 0) :
    Real.sqrt (g x₀ (∫ r in a..b, z r : E) (∫ r in a..b, z r : E)) ≤
      ∫ r in a..b, Real.sqrt (g x₀ (z r) (z r)) := by
  let gE : E →L[ℝ] E →L[ℝ] ℝ := g x₀
  let T₀ : E := τ_or x₀
  have hT : gE T₀ T₀ < 0 := τ_or.timelike x₀
  have hcs : ∀ u w : E, gE T₀ u = 0 → gE T₀ w = 0 → gE u w ^ 2 ≤ gE u u * gE w w :=
    fun u w hu hw ↦ by
      by_cases hu0 : u = 0; · subst hu0; simp
      have huu : 0 < gE u u := hg.pos_of_ortho_timelike hT hu hu0
      set t : ℝ := -gE u w / gE u u
      have hperp : gE T₀ (t • u + w) = 0 := by
        simp only [map_add, map_smul, smul_eq_mul, hu, hw, mul_zero, add_zero]
      have hnn : 0 ≤ gE (t • u + w) (t • u + w) := hg.nonneg_of_ortho_timelike hT hperp
      have hcomm : gE w u = gE u w := g.apply_comm x₀ w u
      have hexpand : gE (t • u + w) (t • u + w) = t ^ 2 * gE u u + 2 * t * gE u w + gE w w := by
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hcomm]; ring
      have hcalc : (t ^ 2 * gE u u + 2 * t * gE u w + gE w w) * gE u u =
          gE u u * gE w w - gE u w ^ 2 := by dsimp only [t]; field_simp [huu.ne']; ring
      rw [hexpand] at hnn; nlinarith
  set Z : E := ∫ r in a..b, z r
  have hZ_perp : gE T₀ Z = 0 := by
    let L : E →L[ℝ] ℝ := gE T₀
    change L (∫ r in a..b, z r) = 0
    rw [← L.intervalIntegral_comp_comm
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hz_int),
      intervalIntegral.integral_of_le hab]
    exact setIntegral_eq_zero_of_forall_eq_zero hz_perp
  have hZ_nn : 0 ≤ gE Z Z := hg.nonneg_of_ortho_timelike hT hZ_perp
  rcases eq_or_lt_of_le hZ_nn with hZ0 | hZ_pos
  · change Real.sqrt (gE Z Z) ≤ _
    rw [← hZ0, Real.sqrt_zero, intervalIntegral.integral_of_le hab]
    exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ Real.sqrt_nonneg _
  · set ℓ : E →L[ℝ] ℝ := gE Z
    have hℓ_bound : ∀ r ∈ Ioc a b,
        ℓ (z r) ≤ Real.sqrt (gE Z Z) * Real.sqrt (gE (z r) (z r)) := fun r hr ↦ by
      have hzr_nn : 0 ≤ gE (z r) (z r) := hg.nonneg_of_ortho_timelike hT (hz_perp r hr)
      have hmul : ℓ (z r) ^ 2 ≤ (Real.sqrt (gE Z Z) * Real.sqrt (gE (z r) (z r))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hZ_nn, Real.sq_sqrt hzr_nn]
        exact hcs Z (z r) hZ_perp (hz_perp r hr)
      exact (abs_le_of_sq_le_sq' hmul (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2
    have hint_norm : IntegrableOn (fun r ↦ Real.sqrt (gE (z r) (z r))) (Ioc a b) := by
      refine (hz_int.norm.const_mul (Real.sqrt ‖gE‖)).mono'
        ((gE.continuous₂.comp (continuous_id.prodMk continuous_id)).sqrt.comp_aestronglyMeasurable
          hz_int.aestronglyMeasurable) (Eventually.of_forall fun r ↦ ?_)
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have h3 : ‖(gE (z r)) (z r)‖ ≤ ‖gE‖ * ‖z r‖ ^ 2 := by
        nlinarith only [(gE (z r)).le_opNorm (z r), gE.le_opNorm (z r), norm_nonneg (z r)]
      refine (Real.sqrt_le_sqrt ((le_abs_self _).trans
        (by simpa [Real.norm_eq_abs] using h3))).trans_eq ?_
      rw [Real.sqrt_mul (ContinuousLinearMap.opNorm_nonneg gE), Real.sqrt_sq (norm_nonneg _)]
    have hmono : gE Z Z ≤ ∫ r in a..b, Real.sqrt (gE Z Z) * Real.sqrt (gE (z r) (z r)) := by
      have hℓ_int : ∫ r in a..b, ℓ (z r) = gE Z Z := by
        change ∫ r in a..b, ℓ (z r) = ℓ Z
        rw [← ℓ.intervalIntegral_comp_comm
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hz_int)]
      nth_rw 1 [← hℓ_int]
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      exact setIntegral_mono_on (ℓ.integrable_comp hz_int)
        (hint_norm.const_mul (Real.sqrt (gE Z Z))) measurableSet_Ioc hℓ_bound
    rw [intervalIntegral.integral_const_mul] at hmono
    exact le_of_mul_le_mul_left (hmono.trans_eq' (Real.mul_self_sqrt hZ_nn).symm)
      (Real.sqrt_pos.mpr hZ_pos)

/-- Coordinate reverse-Minkowski integral inequality for the `g x₀`-cone quadratic form along a
future-pointing causal curve `γ` mapped into a chart neighborhood `U`. -/
theorem c0_reverse_minkowski_integral_bound [FiniteDimensional ℝ E] [I.Boundaryless]
    {g : ContinuousNondegenerateMetric I M} (hg : g.IsLorentzian) (τ_or : C1TimeOrientation g)
    {x₀ : M} {U : Set M} {δ s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (hδ : 0 < δ)
    (hU_src : U ⊆ (chartAt H x₀).source)
    (hcone : ∀ y ∈ U, ∀ v : TangentSpace I y, IsC0FutureCausalVector τ_or y v →
      let w : E := mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y v
      let T₀ : E := τ_or x₀
      let a₀ : ℝ := -g x₀ T₀ T₀
      let α : ℝ := (-g x₀ T₀ w) / a₀
      let P : E := w - α • T₀
      0 ≤ -g x₀ T₀ w ∧ Real.sqrt (g x₀ P P) ≤ (1 + δ) * Real.sqrt a₀ * α)
    {γ : ℝ → M} (hγ : IsC0FutureCausalCurveOn τ_or γ s₁ s₂) (hmaps : MapsTo γ (Icc s₁ s₂) U) :
    let φ : ℝ → E := extChartAt I x₀ ∘ γ
    let T₀ : E := τ_or x₀
    let gE : E →L[ℝ] E →L[ℝ] ℝ := g x₀
    let a₀ : ℝ := -gE T₀ T₀
    let α_op : E →L[ℝ] ℝ := a₀⁻¹ • (-(gE T₀))
    let P_op : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - α_op.smulRight T₀
    let Δ : E := φ s₂ - φ s₁
    ∫ r in s₁..s₂,
        Real.sqrt (max (((1 + δ) * Real.sqrt a₀ * α_op (deriv φ r)) ^ 2 -
          gE (P_op (deriv φ r)) (P_op (deriv φ r))) 0) ≤
      Real.sqrt (max (((1 + δ) * Real.sqrt a₀ * α_op Δ) ^ 2 -
        gE (P_op Δ) (P_op Δ)) 0) := by
  intro φ T₀ gE a₀ α_op P_op Δ
  have ha₀ : 0 < a₀ := neg_pos.mpr (τ_or.timelike x₀)
  have hAC := isLocalLipschitzCurveOn_absolutelyContinuousOnInterval_extChartAt hs Subset.rfl
    hγ.isLocalLipschitzCurveOn (hmaps.mono_right hU_src)
  have hint_deriv := hAC.intervalIntegrable_deriv_of_finiteDimensional
  have hint_Ioc := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mp hint_deriv
  have hftc : ∫ r in s₁..s₂, deriv φ r = Δ := hAC.integral_deriv_eq_sub_of_finiteDimensional
  let u_fn : E → ℝ := fun w ↦ (1 + δ) * Real.sqrt a₀ * α_op w
  let q_fn : E → ℝ := fun w ↦ Real.sqrt (gE (P_op w) (P_op w))
  let s_fn : E → ℝ := fun w ↦ Real.sqrt (max (u_fn w ^ 2 - gE (P_op w) (P_op w)) 0)
  have hP_perp : ∀ w : E, gE T₀ (P_op w) = 0 := fun w ↦ by
    change gE T₀ (w - (a₀⁻¹ * -(gE T₀ w)) • T₀) = 0
    rw [map_sub, map_smul, smul_eq_mul, show (gE T₀) T₀ = -a₀ from (neg_neg _).symm]
    field_simp [ha₀.ne']; ring
  have hP_nn : ∀ w : E, 0 ≤ gE (P_op w) (P_op w) := fun w ↦
    hg.nonneg_of_ortho_timelike (τ_or.timelike x₀) (hP_perp w)
  have hu_cont : Continuous u_fn :=
    continuous_const.mul α_op.continuous
  have hq_cont : Continuous q_fn :=
    (gE.continuous₂.comp (P_op.continuous.prodMk P_op.continuous)).sqrt
  have hs_cont : Continuous s_fn :=
    ((hu_cont.pow 2 |>.sub (gE.continuous₂.comp
      (P_op.continuous.prodMk P_op.continuous))).max continuous_const).sqrt
  have hs_le_abs : ∀ w : E, s_fn w ≤ |u_fn w| := fun w ↦ by
    have hmax : max (u_fn w ^ 2 - gE (P_op w) (P_op w)) 0 ≤ u_fn w ^ 2 :=
      max_le (sub_le_self _ (hP_nn w)) (sq_nonneg _)
    exact (Real.sqrt_le_sqrt hmax).trans_eq (Real.sqrt_sq_eq_abs _)
  have hq_le_norm : ∀ w : E, q_fn w ≤ Real.sqrt ‖gE‖ * ‖P_op w‖ := fun w ↦ by
    have h3 : ‖(gE (P_op w)) (P_op w)‖ ≤ ‖gE‖ * ‖P_op w‖ ^ 2 := by
      nlinarith only [(gE (P_op w)).le_opNorm (P_op w), gE.le_opNorm (P_op w), norm_nonneg (P_op w)]
    refine (Real.sqrt_le_sqrt ((le_abs_self _).trans
      (by simpa [Real.norm_eq_abs] using h3))).trans_eq ?_
    rw [Real.sqrt_mul (ContinuousLinearMap.opNorm_nonneg gE), Real.sqrt_sq (norm_nonneg _)]
  have hint_u : IntegrableOn (fun r ↦ u_fn (deriv φ r)) (Ioc s₁ s₂) := by
    have hu_eq : (fun r ↦ u_fn (deriv φ r)) =
        fun r ↦ ((1 + δ) * Real.sqrt a₀) * α_op (deriv φ r) := rfl
    rw [hu_eq]
    exact (α_op.integrable_comp hint_Ioc).const_mul ((1 + δ) * Real.sqrt a₀)
  have hint_P : IntegrableOn (fun r ↦ P_op (deriv φ r)) (Ioc s₁ s₂) :=
    P_op.integrable_comp hint_Ioc
  have hint_q : IntegrableOn (fun r ↦ q_fn (deriv φ r)) (Ioc s₁ s₂) := by
    refine (hint_P.norm.const_mul (Real.sqrt ‖gE‖)).mono'
      (hq_cont.comp_aestronglyMeasurable hint_Ioc.aestronglyMeasurable)
      (Eventually.of_forall fun r ↦ ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact hq_le_norm (deriv φ r)
  have hint_s : IntegrableOn (fun r ↦ s_fn (deriv φ r)) (Ioc s₁ s₂) := by
    refine hint_u.norm.mono'
      (hs_cont.comp_aestronglyMeasurable hint_Ioc.aestronglyMeasurable)
      (Eventually.of_forall fun r ↦ ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
    exact hs_le_abs (deriv φ r)
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let F : ℝ → EuclideanSpace ℝ (Fin 2) := fun r ↦
    s_fn (deriv φ r) • e₀ + q_fn (deriv φ r) • e₁
  have hF0 : ∀ r, F r 0 = s_fn (deriv φ r) := fun r ↦ by simp [F, e₀, e₁]
  have hF1 : ∀ r, F r 1 = q_fn (deriv φ r) := fun r ↦ by simp [F, e₀, e₁]
  have hint_F : IntegrableOn F (Ioc s₁ s₂) :=
    (hint_s.smul_const e₀).add (hint_q.smul_const e₁)
  have hint_F_int : IntervalIntegrable F volume s₁ s₂ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mpr hint_F
  have hae_cone : ∀ᵐ r ∂(volume.restrict (Ioc s₁ s₂)),
      0 ≤ u_fn (deriv φ r) ∧ q_fn (deriv φ r) ≤ u_fn (deriv φ r) := by
    have hsub : Ioc s₁ s₂ ⊆ Icc s₁ s₂ := Ioc_subset_Icc_self
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl)
        ((isC0FutureCausalCurveOn_iff τ_or γ s₁ s₂).mp hγ).2.2,
      ae_restrict_mem measurableSet_Ioc] with r ⟨hmd, hfc⟩ hr
    have hd := TauCeti.Manifold.hasDerivAt_comp_curve
      (mdifferentiableAt_extChartAt (hU_src (hmaps (hsub hr))))
      (TauCeti.Manifold.hasMFDerivAt_curveVelocity hmd)
    rw [hd.deriv]
    have hcr := hcone (γ r) (hmaps (hsub hr)) (TauCeti.Manifold.curveVelocity I γ r) hfc
    set w : E := mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (γ r) (TauCeti.Manifold.curveVelocity I γ r)
    have hαw : α_op w = (-g x₀ T₀ w) / a₀ := by
      dsimp only [α_op, gE]
      simp only [smul_apply, neg_apply, smul_eq_mul, div_eq_inv_mul, mul_neg]
      rfl
    have hPw : P_op w = w - ((-g x₀ T₀ w) / a₀) • T₀ := by
      simp only [P_op, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        hαw]
    have hu_nn : 0 ≤ u_fn w := by
      dsimp only [u_fn]; rw [hαw]
      exact mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
        (div_nonneg hcr.1 ha₀.le)
    refine ⟨hu_nn, ?_⟩
    change q_fn w ≤ u_fn w
    dsimp only [q_fn, u_fn]; rw [hPw, hαw]; exact hcr.2
  have hae_norm : ∀ᵐ r ∂(volume.restrict (Ioc s₁ s₂)), ‖F r‖ = u_fn (deriv φ r) := by
    filter_upwards [hae_cone] with r ⟨hu_nn, hqu⟩
    set w := deriv φ r
    have hq_nn : 0 ≤ q_fn w := Real.sqrt_nonneg _
    have hsq_q : q_fn w ^ 2 = gE (P_op w) (P_op w) := Real.sq_sqrt (hP_nn w)
    have hle_sq : gE (P_op w) (P_op w) ≤ u_fn w ^ 2 :=
      hsq_q ▸ pow_le_pow_left₀ hq_nn hqu 2
    have hsq_s : s_fn w ^ 2 = u_fn w ^ 2 - gE (P_op w) (P_op w) := by
      rw [show s_fn w = Real.sqrt (max (u_fn w ^ 2 - gE (P_op w) (P_op w)) 0) from rfl,
        Real.sq_sqrt (le_max_right _ _), max_eq_left (sub_nonneg.mpr hle_sq)]
    have hF_sq : ‖F r‖ ^ 2 = u_fn w ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hF0, hF1, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs, hsq_s, hsq_q]
      ring
    exact ((Real.sqrt_sq (norm_nonneg (F r))).symm.trans (congrArg Real.sqrt hF_sq)).trans
      (Real.sqrt_sq hu_nn)
  set I_F : EuclideanSpace ℝ (Fin 2) := ∫ r in s₁..s₂, F r
  have hI_norm : ‖I_F‖ ≤ u_fn Δ := by
    have h1 : ‖I_F‖ ≤ ∫ r in s₁..s₂, ‖F r‖ := intervalIntegral.norm_integral_le_integral_norm hs
    have h2 : ∫ r in s₁..s₂, ‖F r‖ = ∫ r in s₁..s₂, u_fn (deriv φ r) := by
      rw [intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le hs]
      exact setIntegral_congr_ae measurableSet_Ioc
        ((ae_restrict_iff' measurableSet_Ioc).mp hae_norm)
    have h3 : ∫ r in s₁..s₂, u_fn (deriv φ r) = u_fn Δ := by
      let u_clm : E →L[ℝ] ℝ := ((1 + δ) * Real.sqrt a₀) • α_op
      have hu_eq : ∀ w : E, u_fn w = u_clm w := fun w ↦ by
        change (1 + δ) * Real.sqrt a₀ * α_op w = ((1 + δ) * Real.sqrt a₀) * α_op w; rfl
      simp_rw [hu_eq]
      rw [u_clm.intervalIntegral_comp_comm hint_deriv, hftc]
    linarith
  have hI0 : I_F 0 = ∫ r in s₁..s₂, s_fn (deriv φ r) := by
    have h :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).intervalIntegral_comp_comm hint_F_int).symm
    change I_F 0 = ∫ r in s₁..s₂, F r 0 at h
    simpa only [hF0] using h
  have hI1 : I_F 1 = ∫ r in s₁..s₂, q_fn (deriv φ r) := by
    have h :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).intervalIntegral_comp_comm hint_F_int).symm
    change I_F 1 = ∫ r in s₁..s₂, F r 1 at h
    simpa only [hF1] using h
  have h_perp : ∀ r ∈ Ioc s₁ s₂, g x₀ (τ_or x₀) (P_op (deriv φ r)) = 0 := fun r _ ↦ by
    change gE T₀ (deriv φ r - (a₀⁻¹ * -(gE T₀ (deriv φ r))) • T₀) = 0
    rw [map_sub, map_smul, smul_eq_mul, show (gE T₀) T₀ = -a₀ from (neg_neg _).symm]
    field_simp [ha₀.ne']; ring
  have h_ortho := c0_ortho_seminorm_integral_le hg τ_or x₀ hs hint_P h_perp
  rw [P_op.intervalIntegral_comp_comm hint_deriv, hftc] at h_ortho
  change Real.sqrt (gE (P_op Δ) (P_op Δ)) ≤ ∫ r in s₁..s₂, q_fn (deriv φ r) at h_ortho
  rw [← hI1] at h_ortho
  have hP_sq : gE (P_op Δ) (P_op Δ) ≤ I_F 1 ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h_ortho 2
    rwa [Real.sq_sqrt (hP_nn Δ)] at h1
  have hIF_sq : I_F 0 ^ 2 + I_F 1 ^ 2 ≤ u_fn Δ ^ 2 := by
    have h1 : ‖I_F‖ ^ 2 ≤ u_fn Δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hI_norm 2
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs] at h1
  have hI0_sq : I_F 0 ^ 2 ≤ max (u_fn Δ ^ 2 - gE (P_op Δ) (P_op Δ)) 0 :=
    le_trans (by linarith only [hP_sq, hIF_sq]) (le_max_left _ _)
  have hI0_nn : 0 ≤ I_F 0 := by
    rw [hI0]; exact intervalIntegral.integral_nonneg hs fun _ _ ↦ Real.sqrt_nonneg _
  change ∫ r in s₁..s₂, s_fn (deriv φ r) ≤ Real.sqrt (max (u_fn Δ ^ 2 - gE (P_op Δ) (P_op Δ)) 0)
  rw [← hI0, ← Real.sqrt_sq hI0_nn]
  exact Real.sqrt_le_sqrt hI0_sq

/-- Around any point `x₀`, there exists an open chart neighborhood `U` and constants `δ, C₀, M_g`
such that the constant-coefficient chart quadratic form `(1 + δ)^2 a₀ α^2 - g_{x₀}(P, P)`
brackets `√(-g_y(v, v))` both for future-pointing causal vectors `v` (above) and for arbitrary
tangent vectors `v` up to `(ε₀ / (C₀ + 1)) ‖w‖` (below), while bounding `‖w‖` and `|g_y(v, v)|`. -/
theorem exists_c0Chart_length_upper_bounds [FiniteDimensional ℝ E]
    {g : ContinuousNondegenerateMetric I M} (hg : g.IsLorentzian) (τ_or : C1TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x₀ : M) (C : ℝ≥0) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (U : Set M) (δ C₀ M_g : ℝ),
      IsOpen U ∧ x₀ ∈ U ∧ U ⊆ (chartAt H x₀).source ∧ 0 < δ ∧ 0 < C₀ ∧ 0 ≤ M_g ∧
      (∀ y ∈ U, ∀ v : TangentSpace I y, IsC0FutureCausalVector τ_or y v →
        let w : E := mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y v
        let T₀ : E := τ_or x₀
        let a₀ : ℝ := -g x₀ T₀ T₀
        let α : ℝ := (-g x₀ T₀ w) / a₀
        let P : E := w - α • T₀
        0 ≤ -g x₀ T₀ w ∧
        Real.sqrt (g x₀ P P) ≤ (1 + δ) * Real.sqrt a₀ * α ∧
        Real.sqrt (-g y v v) ≤
          Real.sqrt (max (((1 + δ) * Real.sqrt a₀ * α) ^ 2 - g x₀ P P) 0)) ∧
      (∀ y ∈ U, ∀ v : TangentSpace I y,
        let w : E := mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y v
        let T₀ : E := τ_or x₀
        let a₀ : ℝ := -g x₀ T₀ T₀
        let α : ℝ := (-g x₀ T₀ w) / a₀
        let P : E := w - α • T₀
        (Real.sqrt (g_R.inner y v v) ≤ C → ‖w‖ ≤ C₀) ∧
        Real.sqrt (max (((1 + δ) * Real.sqrt a₀ * α) ^ 2 - g x₀ P P) 0) ≤
          Real.sqrt (-g y v v) + (ε₀ / (C₀ + 1)) * ‖w‖ ∧
        |g y v v| ≤ M_g * ‖w‖ ^ 2) := by
  let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let e := trivializationAt E (fun z : M ↦ TangentSpace I z) x₀
  let G : M → (E →L[ℝ] E →L[ℝ] ℝ) := fun y ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x₀ ⟨y, g y⟩).2
  let G_R : M → (E →L[ℝ] E →L[ℝ] ℝ) := fun y ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x₀ ⟨y, g_R.inner y⟩).2
  let gE : E →L[ℝ] E →L[ℝ] ℝ := g x₀
  let gRE : E →L[ℝ] E →L[ℝ] ℝ := g_R.inner x₀
  let T₀ : E := τ_or x₀
  let a₀ : ℝ := -gE T₀ T₀
  have ha₀ : 0 < a₀ := neg_pos.mpr (τ_or.timelike x₀)
  let α_op : E →L[ℝ] ℝ := a₀⁻¹ • (-(gE T₀))
  obtain ⟨hG_cont, hG0, hG_eval⟩ := continuousAt_chartTriv_bilin (fun y ↦ g y) g.continuous x₀
  obtain ⟨hGR_cont, hGR0, hGR_eval⟩ :=
    continuousAt_chartTriv_bilin (fun y ↦ g_R.inner y) g_R.contMDiff.continuous x₀
  obtain ⟨m_R₀, hm_R₀_pos, hm_R₀⟩ : ∃ m_R > 0, ∀ w : E, m_R * ‖w‖ ^ 2 ≤ gRE w w := by
    by_cases hS : (Metric.sphere (0 : E) 1).Nonempty
    · obtain ⟨u₀, hu₀, hu₀_min⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hS
        (gRE.continuous₂.comp (continuous_id.prodMk continuous_id)).continuousOn
      have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
        have h1 : dist u₀ 0 = 1 := Metric.mem_sphere.mp hu₀
        simp only [h0, dist_zero_left, norm_zero] at h1; norm_num at h1
      refine ⟨gRE u₀ u₀, g_R.pos x₀ u₀ hu₀_ne, fun w ↦ ?_⟩
      by_cases hw0 : w = 0
      · subst hw0; simp
      · have hu_mem : (‖w‖⁻¹ • w) ∈ Metric.sphere (0 : E) 1 := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
        have hlin : gRE (‖w‖⁻¹ • w) (‖w‖⁻¹ • w) = ‖w‖⁻¹ ^ 2 * gRE w w := by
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
  let m_R : ℝ := m_R₀ / 2
  have hm_R_pos : 0 < m_R := half_pos hm_R₀_pos
  let C₀ : ℝ := ((C : ℝ) + 1) / Real.sqrt m_R
  have hC₀_pos : 0 < C₀ := div_pos (by positivity) (Real.sqrt_pos.mpr hm_R_pos)
  let B : ℝ := ε₀ / (2 * (C₀ + 1))
  have hB_pos : 0 < B := by positivity
  let K_α : ℝ := a₀ * ‖α_op‖ ^ 2 + 1
  have hK_α_pos : 0 < K_α := by positivity
  let δ : ℝ := min (1 / 2) (B ^ 2 / (3 * K_α))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_mul : (2 * δ + δ ^ 2) * a₀ * ‖α_op‖ ^ 2 ≤ B ^ 2 := by
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_bd : δ ≤ B ^ 2 / (3 * K_α) := min_le_right _ _
    have h23 : 2 * δ + δ ^ 2 ≤ 3 * δ := by nlinarith only [hδ_pos, hδ_half]
    have h3 : (2 * δ + δ ^ 2) * K_α ≤ B ^ 2 := calc
      (2 * δ + δ ^ 2) * K_α ≤ 3 * δ * K_α := mul_le_mul_of_nonneg_right h23 hK_α_pos.le
      _ ≤ 3 * (B ^ 2 / (3 * K_α)) * K_α := by gcongr
      _ = B ^ 2 := by field_simp [hK_α_pos.ne']
    have ha_le : a₀ * ‖α_op‖ ^ 2 ≤ K_α := by dsimp only [K_α]; linarith
    calc (2 * δ + δ ^ 2) * a₀ * ‖α_op‖ ^ 2
        = (2 * δ + δ ^ 2) * (a₀ * ‖α_op‖ ^ 2) := by ring
      _ ≤ (2 * δ + δ ^ 2) * K_α := mul_le_mul_of_nonneg_left ha_le (by positivity)
      _ ≤ B ^ 2 := h3
  obtain ⟨U₀, c₁, hU₀_nhds, hU₀_src, hc₁_pos, hcone₀⟩ :=
    exists_nhds_c0Chart_cone_bounds hg τ_or g_R x₀ hδ_pos
  let η : ℝ := min ((2 * δ + δ ^ 2) * c₁ ^ 2 * m_R / a₀) (min (B ^ 2) 1)
  have hη_pos : 0 < η := lt_min (by positivity) (lt_min (by positivity) one_pos)
  have hev_GR : ∀ᶠ y in 𝓝 x₀, ‖G_R y - gRE‖ < m_R :=
    (Metric.tendsto_nhds.mp (show Tendsto G_R (𝓝 x₀) (𝓝 gRE) by
      convert hGR_cont.tendsto; exact hGR0.symm) m_R hm_R_pos).mono fun _ hy ↦ by
        simpa only [dist_eq_norm] using hy
  have hev_G : ∀ᶠ y in 𝓝 x₀, ‖G y - gE‖ < η :=
    (Metric.tendsto_nhds.mp (show Tendsto G (𝓝 x₀) (𝓝 gE) by
      convert hG_cont.tendsto; exact hG0.symm) η hη_pos).mono fun _ hy ↦ by
        simpa only [dist_eq_norm] using hy
  have hU_nhds : U₀ ∩ (chartAt H x₀).source ∩
      ({y | ‖G_R y - gRE‖ < m_R} ∩ {y | ‖G y - gE‖ < η}) ∈ 𝓝 x₀ :=
    inter_mem (inter_mem hU₀_nhds (chart_source_mem_nhds H x₀)) (inter_mem hev_GR hev_G)
  obtain ⟨U, hU_sub, hU_open, hx₀_U⟩ := mem_nhds_iff.mp hU_nhds
  refine ⟨U, δ, C₀, ‖gE‖ + 1, hU_open, hx₀_U, fun _ hy ↦ (hU_sub hy).1.2,
    hδ_pos, hC₀_pos, by positivity, ?_, ?_⟩
  · rintro y hyU v hv
    have hyU₀ : y ∈ U₀ := (hU_sub hyU).1.1
    have hy_src : y ∈ (chartAt H x₀).source := (hU_sub hyU).1.2
    have hyGR : ‖G_R y - gRE‖ < m_R := (hU_sub hyU).2.1
    have hyG : ‖G y - gE‖ < η := (hU_sub hyU).2.2
    have hy_base : y ∈ e.baseSet := TangentBundle.trivializationAt_baseSet (I := I) x₀ ▸ hy_src
    set w : E := mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y v
    have hv_eq : e.symmL ℝ y w = v := by
      have hw : e.continuousLinearMapAt ℝ y v = w :=
        TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hy_src ▸ rfl
      rw [← hw]; exact Trivialization.symmL_continuousLinearMapAt (R := ℝ) e hy_base v
    obtain ⟨hc₁_bd, hcone_bd⟩ := hcone₀ y hyU₀ v hv
    set α : ℝ := (-g x₀ T₀ w) / a₀
    set P : E := w - α • T₀
    have hT₀w_nn : 0 ≤ -g x₀ T₀ w :=
      (mul_nonneg hc₁_pos.le (Real.sqrt_nonneg _)).trans hc₁_bd
    have hmR_bd : m_R * ‖w‖ ^ 2 ≤ g_R.inner y v v := by
      have hGR_err : |G_R y w w - gRE w w| ≤ m_R * ‖w‖ ^ 2 := by
        have h3 : ‖((G_R y - gRE) w) w‖ ≤ ‖G_R y - gRE‖ * ‖w‖ ^ 2 := by
          nlinarith only [((G_R y - gRE) w).le_opNorm w, (G_R y - gRE).le_opNorm w, norm_nonneg w]
        simpa [sub_apply, Real.norm_eq_abs] using
          h3.trans (mul_le_mul_of_nonneg_right hyGR.le (sq_nonneg _))
      have h_eq : G_R y w w = g_R.inner y v v := by rw [← hv_eq, hGR_eval y hy_src w w]
      have hmR_eq : m_R₀ * ‖w‖ ^ 2 = 2 * (m_R * ‖w‖ ^ 2) := by dsimp only [m_R]; ring
      linarith only [hm_R₀ w, abs_le.mp hGR_err, h_eq, hmR_eq]
    have hP_perp : gE T₀ P = 0 := by
      have ha₀' : gE T₀ T₀ = -a₀ := (neg_neg _).symm
      change gE T₀ (w - (-gE T₀ w / a₀) • T₀) = 0
      rw [map_sub, map_smul, smul_eq_mul, ha₀']
      field_simp [ha₀.ne']; ring
    have hsplit : gE w w = -a₀ * α ^ 2 + gE P P := by
      have hcomm : gE T₀ P = gE P T₀ := g.apply_comm x₀ T₀ P
      conv_lhs => rw [show w = α • T₀ + P by simp [P]]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hP_perp, ← hcomm, a₀]; ring
    have hG_err : |G y w w - gE w w| ≤ η * ‖w‖ ^ 2 := by
      have h3 : ‖((G y - gE) w) w‖ ≤ ‖G y - gE‖ * ‖w‖ ^ 2 := by
        nlinarith only [((G y - gE) w).le_opNorm w, (G y - gE).le_opNorm w, norm_nonneg w]
      simpa [sub_apply, Real.norm_eq_abs] using
        h3.trans (mul_le_mul_of_nonneg_right hyG.le (sq_nonneg _))
    have h_eqG : G y w w = g y v v := by rw [← hv_eq, hG_eval y hy_src w w]
    have h_gr_sq : c₁ ^ 2 * g_R.inner y v v ≤ (a₀ * α) ^ 2 := by
      have h1 : c₁ * Real.sqrt (g_R.inner y v v) ≤ a₀ * α := by
        simpa only [α, mul_div_cancel₀ _ ha₀.ne'] using hc₁_bd
      have h2 := pow_le_pow_left₀ (mul_nonneg hc₁_pos.le (Real.sqrt_nonneg _)) h1 2
      have hgr_nn : 0 ≤ g_R.inner y v v := by
        by_cases hv0 : v = 0; · subst hv0; simp
        · exact (g_R.pos y v hv0).le
      rwa [mul_pow, Real.sq_sqrt hgr_nn] at h2
    have hw_sq : c₁ ^ 2 * m_R * ‖w‖ ^ 2 ≤ a₀ ^ 2 * α ^ 2 := by
      calc c₁ ^ 2 * m_R * ‖w‖ ^ 2
          = c₁ ^ 2 * (m_R * ‖w‖ ^ 2) := by ring
        _ ≤ c₁ ^ 2 * g_R.inner y v v := mul_le_mul_of_nonneg_left hmR_bd (sq_nonneg _)
        _ ≤ (a₀ * α) ^ 2 := h_gr_sq
        _ = a₀ ^ 2 * α ^ 2 := by ring
    have hηw : η * ‖w‖ ^ 2 ≤ (2 * δ + δ ^ 2) * a₀ * α ^ 2 := by
      have hη1 : η ≤ (2 * δ + δ ^ 2) * c₁ ^ 2 * m_R / a₀ := min_le_left _ _
      calc η * ‖w‖ ^ 2
          ≤ ((2 * δ + δ ^ 2) * c₁ ^ 2 * m_R / a₀) * ‖w‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hη1 (sq_nonneg _)
        _ = (2 * δ + δ ^ 2) / a₀ * (c₁ ^ 2 * m_R * ‖w‖ ^ 2) := by ring
        _ ≤ (2 * δ + δ ^ 2) / a₀ * (a₀ ^ 2 * α ^ 2) :=
            mul_le_mul_of_nonneg_left hw_sq (by positivity)
        _ = (2 * δ + δ ^ 2) * a₀ * α ^ 2 := by field_simp [ha₀.ne']
    have h_neg : -g y v v ≤ ((1 + δ) * Real.sqrt a₀ * α) ^ 2 - g x₀ P P := by
      have h_id : ((1 + δ) * Real.sqrt a₀ * α) ^ 2 = (1 + δ) ^ 2 * (a₀ * α ^ 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt ha₀.le]; ring
      change -g y v v ≤ ((1 + δ) * Real.sqrt a₀ * α) ^ 2 - gE P P
      rw [h_id, ← h_eqG]
      linarith only [(abs_le.mp hG_err).1, hsplit, hηw]
    exact ⟨hT₀w_nn, hcone_bd, Real.sqrt_le_sqrt (h_neg.trans (le_max_left _ _))⟩
  · rintro y hyU v
    have hy_src : y ∈ (chartAt H x₀).source := (hU_sub hyU).1.2
    have hyGR : ‖G_R y - gRE‖ < m_R := (hU_sub hyU).2.1
    have hyG : ‖G y - gE‖ < η := (hU_sub hyU).2.2
    have hy_base : y ∈ e.baseSet := TangentBundle.trivializationAt_baseSet (I := I) x₀ ▸ hy_src
    set w : E := mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y v
    have hv_eq : e.symmL ℝ y w = v := by
      have hw : e.continuousLinearMapAt ℝ y v = w :=
        TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hy_src ▸ rfl
      rw [← hw]; exact Trivialization.symmL_continuousLinearMapAt (R := ℝ) e hy_base v
    set α : ℝ := (-g x₀ T₀ w) / a₀
    set P : E := w - α • T₀
    have hmR_bd : m_R * ‖w‖ ^ 2 ≤ g_R.inner y v v := by
      have hGR_err : |G_R y w w - gRE w w| ≤ m_R * ‖w‖ ^ 2 := by
        have h3 : ‖((G_R y - gRE) w) w‖ ≤ ‖G_R y - gRE‖ * ‖w‖ ^ 2 := by
          nlinarith only [((G_R y - gRE) w).le_opNorm w, (G_R y - gRE).le_opNorm w, norm_nonneg w]
        simpa [sub_apply, Real.norm_eq_abs] using
          h3.trans (mul_le_mul_of_nonneg_right hyGR.le (sq_nonneg _))
      have h_eq : G_R y w w = g_R.inner y v v := by rw [← hv_eq, hGR_eval y hy_src w w]
      have hmR_eq : m_R₀ * ‖w‖ ^ 2 = 2 * (m_R * ‖w‖ ^ 2) := by dsimp only [m_R]; ring
      linarith only [hm_R₀ w, abs_le.mp hGR_err, h_eq, hmR_eq]
    have hP_perp : gE T₀ P = 0 := by
      have ha₀' : gE T₀ T₀ = -a₀ := (neg_neg _).symm
      change gE T₀ (w - (-gE T₀ w / a₀) • T₀) = 0
      rw [map_sub, map_smul, smul_eq_mul, ha₀']
      field_simp [ha₀.ne']; ring
    have hsplit : gE w w = -a₀ * α ^ 2 + gE P P := by
      have hcomm : gE T₀ P = gE P T₀ := g.apply_comm x₀ T₀ P
      conv_lhs => rw [show w = α • T₀ + P by simp [P]]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hP_perp, ← hcomm, a₀]; ring
    have hG_err : |G y w w - gE w w| ≤ η * ‖w‖ ^ 2 := by
      have h3 : ‖((G y - gE) w) w‖ ≤ ‖G y - gE‖ * ‖w‖ ^ 2 := by
        nlinarith only [((G y - gE) w).le_opNorm w, (G y - gE).le_opNorm w, norm_nonneg w]
      simpa [sub_apply, Real.norm_eq_abs] using
        h3.trans (mul_le_mul_of_nonneg_right hyG.le (sq_nonneg _))
    have h_eqG : G y w w = g y v v := by rw [← hv_eq, hG_eval y hy_src w w]
    refine ⟨?_, ?_, ?_⟩
    · intro hgr_le
      have hsq_le : Real.sqrt m_R * ‖w‖ ≤ Real.sqrt (g_R.inner y v v) := by
        have h1 : (Real.sqrt m_R * ‖w‖) ^ 2 = m_R * ‖w‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hm_R_pos.le]
        rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)), h1]
        exact Real.sqrt_le_sqrt hmR_bd
      have h1 : Real.sqrt m_R * ‖w‖ ≤ Real.sqrt m_R * C₀ := by
        have hC₀_eq : Real.sqrt m_R * C₀ = (C : ℝ) + 1 := by
          dsimp only [C₀]; field_simp [(Real.sqrt_pos.mpr hm_R_pos).ne']
        linarith only [hsq_le, hgr_le, hC₀_eq]
      exact le_of_mul_le_mul_left h1 (Real.sqrt_pos.mpr hm_R_pos)
    · have hα_eq : α = α_op w := by
        dsimp only [α_op, α, gE, T₀, a₀]
        simp only [smul_apply, neg_apply, smul_eq_mul, div_eq_inv_mul, mul_neg]
        rfl
      have hα_sq : α ^ 2 ≤ ‖α_op‖ ^ 2 * ‖w‖ ^ 2 := by
        have h1 : |α_op w| ≤ ‖α_op‖ * ‖w‖ := by
          simpa [Real.norm_eq_abs] using α_op.le_opNorm w
        have h2 : |α_op w| ^ 2 ≤ (‖α_op‖ * ‖w‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [hα_eq, ← sq_abs (α_op w)]
        simpa only [mul_pow] using h2
      have hηB : η ≤ B ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
      have h_quad : ((1 + δ) * Real.sqrt a₀ * α) ^ 2 - gE P P ≤
          max (-g y v v) 0 + ((ε₀ / (C₀ + 1)) * ‖w‖) ^ 2 := by
        have h_id : ((1 + δ) * Real.sqrt a₀ * α) ^ 2 =
            a₀ * α ^ 2 + (2 * δ + δ ^ 2) * (a₀ * α ^ 2) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt ha₀.le]; ring
        have h_add : (2 * δ + δ ^ 2) * (a₀ * α ^ 2) ≤ B ^ 2 * ‖w‖ ^ 2 := by
          calc (2 * δ + δ ^ 2) * (a₀ * α ^ 2)
              ≤ (2 * δ + δ ^ 2) * (a₀ * (‖α_op‖ ^ 2 * ‖w‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hα_sq ha₀.le) (by positivity)
            _ = ((2 * δ + δ ^ 2) * a₀ * ‖α_op‖ ^ 2) * ‖w‖ ^ 2 := by ring
            _ ≤ B ^ 2 * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hδ_mul (sq_nonneg _)
        have h_2B : η + B ^ 2 ≤ (ε₀ / (C₀ + 1)) ^ 2 := by
          have hB_sq : 2 * B ^ 2 ≤ (ε₀ / (C₀ + 1)) ^ 2 := by
            have hBeq : 2 * B ^ 2 = (1 / 2) * (ε₀ / (C₀ + 1)) ^ 2 := by
              dsimp only [B]
              field_simp [(by positivity : C₀ + 1 ≠ 0)]
            rw [hBeq]
            linarith [sq_nonneg (ε₀ / (C₀ + 1))]
          linarith
        have h_comb : (η + B ^ 2) * ‖w‖ ^ 2 ≤ ((ε₀ / (C₀ + 1)) * ‖w‖) ^ 2 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right h_2B (sq_nonneg _)
        have hle_max : -g y v v ≤ max (-g y v v) 0 := le_max_left _ _
        rw [h_id, ← h_eqG] at *
        linarith only [(abs_le.mp hG_err).2, hsplit, h_add, h_comb, hle_max,
          mul_le_mul_of_nonneg_right hηB (sq_nonneg ‖w‖)]
      have h_max : max (((1 + δ) * Real.sqrt a₀ * α) ^ 2 - gE P P) 0 ≤
          max (-g y v v) 0 + ((ε₀ / (C₀ + 1)) * ‖w‖) ^ 2 :=
        max_le h_quad (add_nonneg (le_max_right _ _) (sq_nonneg _))
      have hsqrt_max : Real.sqrt (max (-g y v v) 0) = Real.sqrt (-g y v v) := by
        rcases le_total (-g y v v) 0 with h | h
        · rw [max_eq_right h, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos h]
        · rw [max_eq_left h]
      calc Real.sqrt (max (((1 + δ) * Real.sqrt a₀ * α) ^ 2 - g x₀ P P) 0)
          ≤ Real.sqrt (max (-g y v v) 0 + ((ε₀ / (C₀ + 1)) * ‖w‖) ^ 2) := Real.sqrt_le_sqrt h_max
        _ ≤ Real.sqrt (max (-g y v v) 0) + Real.sqrt (((ε₀ / (C₀ + 1)) * ‖w‖) ^ 2) :=
            Real.sqrt_add_le_add_sqrt _ _
        _ = Real.sqrt (-g y v v) + (ε₀ / (C₀ + 1)) * ‖w‖ := by
            rw [hsqrt_max, Real.sqrt_sq (mul_nonneg (by positivity) (norm_nonneg _))]
    · have hη1 : η ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
      have hG_norm : ‖G y‖ ≤ ‖gE‖ + 1 := by
        have := norm_sub_norm_le (G y) gE; linarith [hyG]
      have h3 : ‖(G y w) w‖ ≤ ‖G y‖ * ‖w‖ ^ 2 := by
        nlinarith only [(G y w).le_opNorm w, (G y).le_opNorm w, norm_nonneg w]
      rw [← h_eqG]
      exact (by simpa [Real.norm_eq_abs] using h3 : |G y w w| ≤ ‖G y‖ * ‖w‖ ^ 2).trans
        (mul_le_mul_of_nonneg_right hG_norm (sq_nonneg _))

/-- For a curve `γ` that is `C`-Lipschitz into `WithMetric g_R` on `[u, v]` and maps `[u, v]`
into a chart neighborhood `U` satisfying `C₀` velocity and `M_g` metric bounds, the coordinate
derivative is bounded by `C₀` a.e. and `√(-g(γ', γ'))` is integrable on `(u, v]`. -/
theorem ae_deriv_norm_le_and_integrableOn_sqrt_neg_metric_of_chart_bound [FiniteDimensional ℝ E]
    [T2Space M] [PreconnectedSpace M] [I.Boundaryless] {g : ContinuousNondegenerateMetric I M}
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {x₀ : M} {U : Set M} {C : ℝ≥0} {C₀ M_g u v : ℝ}
    (hU_src : U ⊆ (chartAt H x₀).source) (hMg : 0 ≤ M_g)
    (hC₀_bd : ∀ y ∈ U, ∀ wv : TangentSpace I y,
      let w : E := mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y wv
      Real.sqrt (g_R.inner y wv wv) ≤ C → ‖w‖ ≤ C₀)
    (hMg_bd : ∀ y ∈ U, ∀ wv : TangentSpace I y,
      let w : E := mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y wv
      |g y wv wv| ≤ M_g * ‖w‖ ^ 2)
    {γ : ℝ → M} (hmaps : MapsTo γ (Icc u v) U)
    (hγ_lip :
      let _ : MetricSpace (WithMetric g_R) :=
        TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      LipschitzOnWith C (WithMetric.toWithMetric g_R ∘ γ) (Icc u v)) :
    (∀ᵐ r ∂(volume.restrict (Ioc u v)), ‖deriv (extChartAt I x₀ ∘ γ) r‖ ≤ C₀) ∧
    IntegrableOn (fun t ↦ Real.sqrt (-g (γ t) (TauCeti.Manifold.curveVelocity I γ t)
      (TauCeti.Manifold.curveVelocity I γ t))) (Ioc u v) volume := by
  let _ : MetricSpace (WithMetric g_R) :=
    TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  have hγ_loc : TauCeti.Manifold.IsLocalLipschitzCurveOn I γ (Icc u v) :=
    TauCeti.Manifold.IsLocalLipschitzCurveOn.of_lipschitzOnWith_withMetric g_R hγ_lip
  let φ : ℝ → E := extChartAt I x₀ ∘ γ
  have hae_diff : ∀ᵐ r ∂(volume.restrict (Ioo u v)), MDifferentiableAt 𝓘(ℝ, ℝ) I γ r :=
    ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hγ_loc.ae_mdifferentiableAt_Icc
  have hae_norm_oo : ∀ᵐ r ∂(volume.restrict (Ioo u v)), ‖deriv φ r‖ ≤ C₀ := by
    filter_upwards [hae_diff, ae_restrict_mem measurableSet_Ioo] with r hmd hr_oo
    have hr_icc : r ∈ Icc u v := Ioo_subset_Icc_self hr_oo
    have hd := TauCeti.Manifold.hasDerivAt_comp_curve
      (mdifferentiableAt_extChartAt (hU_src (hmaps hr_icc)))
      (TauCeti.Manifold.hasMFDerivAt_curveVelocity hmd)
    have hmd_w : MDifferentiableAt 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_R ∘ γ) r :=
      (WithMetric.hasMFDerivAt_toWithMetric (γ r)).mdifferentiableAt.comp r hmd
    have hsp := norm_curveVelocity_withMetric_le_of_lipschitzOnWith g_R hγ_lip hr_oo hmd_w
    rw [norm_curveVelocity_toWithMetric_eq g_R γ r] at hsp
    have hbd := hC₀_bd (γ r) (hmaps hr_icc) (TauCeti.Manifold.curveVelocity I γ r) hsp
    have hdw : deriv φ r = mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (γ r)
        (TauCeti.Manifold.curveVelocity I γ r) := hd.deriv
    exact hdw ▸ hbd
  have hae_norm_oc : ∀ᵐ r ∂(volume.restrict (Ioc u v)), ‖deriv φ r‖ ≤ C₀ := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  refine ⟨hae_norm_oc, ?_⟩
  let e := trivializationAt E (fun z : M ↦ TangentSpace I z) x₀
  let eHom := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x₀
  let G : M → (E →L[ℝ] E →L[ℝ] ℝ) := fun y ↦ (eHom ⟨y, g y⟩).2
  have hG_cont : ContinuousOn (fun t ↦ G (γ t)) (Ioo u v) := fun t ht ↦ by
    have hy_src : γ t ∈ (chartAt H x₀).source := hU_src (hmaps (Ioo_subset_Icc_self ht))
    have hy_base : γ t ∈ eHom.baseSet := by
      simp only [eHom, hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet]
      exact ⟨hy_src, hy_src, mem_univ _⟩
    have hGt : ContinuousAt G (γ t) :=
      (continuousAt_snd.comp (eHom.continuousAt (eHom.mem_source.mpr hy_base))).comp
        g.continuous.continuousAt
    exact hGt.continuousWithinAt.comp
      ((hγ_loc.continuousOn.mono Ioo_subset_Icc_self) t ht) (fun _ _ ↦ mem_univ _)
  obtain ⟨-, -, hG_eval⟩ := continuousAt_chartTriv_bilin (fun y ↦ g y) g.continuous x₀
  let F_triv : ℝ → ℝ := fun t ↦ Real.sqrt (-(G (γ t) (deriv φ t) (deriv φ t)))
  have hF_meas : AEStronglyMeasurable F_triv (volume.restrict (Ioo u v)) := by
    let pairFn : (E →L[ℝ] E →L[ℝ] ℝ) × E → ℝ := fun p ↦ Real.sqrt (-(p.1 p.2 p.2))
    have h1 : Continuous (fun p : (E →L[ℝ] E →L[ℝ] ℝ) × E ↦ p.1 p.2) :=
      isBoundedBilinearMap_apply.continuous
    have h2 : Continuous (fun p : (E →L[ℝ] E →L[ℝ] ℝ) × E ↦ p.1 p.2 p.2) :=
      isBoundedBilinearMap_apply.continuous.comp (h1.prodMk continuous_snd)
    have hpair_cont : Continuous pairFn := Real.continuous_sqrt.comp h2.neg
    exact hpair_cont.comp_aestronglyMeasurable (f := fun t ↦ (G (γ t), deriv φ t))
      ((hG_cont.aestronglyMeasurable measurableSet_Ioo).prodMk
        (stronglyMeasurable_deriv φ).aestronglyMeasurable)
  have hae_eq_triv : ∀ᵐ r ∂(volume.restrict (Ioo u v)),
      F_triv r = Real.sqrt (-g (γ r) (TauCeti.Manifold.curveVelocity I γ r)
        (TauCeti.Manifold.curveVelocity I γ r)) := by
    filter_upwards [hae_diff, ae_restrict_mem measurableSet_Ioo] with r hmd hr_oo
    have hr_icc : r ∈ Icc u v := Ioo_subset_Icc_self hr_oo
    have hy_src : γ r ∈ (chartAt H x₀).source := hU_src (hmaps hr_icc)
    have hy_base : γ r ∈ e.baseSet := TangentBundle.trivializationAt_baseSet (I := I) x₀ ▸ hy_src
    have hd := TauCeti.Manifold.hasDerivAt_comp_curve
      (mdifferentiableAt_extChartAt hy_src) (TauCeti.Manifold.hasMFDerivAt_curveVelocity hmd)
    set w : E := mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (γ r) (TauCeti.Manifold.curveVelocity I γ r)
    have hv_eq : e.symmL ℝ (γ r) w = TauCeti.Manifold.curveVelocity I γ r := by
      have hw : e.continuousLinearMapAt ℝ (γ r) (TauCeti.Manifold.curveVelocity I γ r) = w :=
        TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hy_src ▸ rfl
      rw [← hw]; exact Trivialization.symmL_continuousLinearMapAt (R := ℝ) e hy_base _
    have hderiv_eq : deriv φ r = w := hd.deriv
    dsimp only [F_triv]
    rw [hderiv_eq, hG_eval (γ r) hy_src w w, hv_eq]
  have hae_bd_oo : ∀ᵐ r ∂(volume.restrict (Ioo u v)),
      ‖Real.sqrt (-g (γ r) (TauCeti.Manifold.curveVelocity I γ r)
        (TauCeti.Manifold.curveVelocity I γ r))‖ ≤ Real.sqrt M_g * C₀ := by
    filter_upwards [hae_diff, hae_norm_oo, ae_restrict_mem measurableSet_Ioo] with r hmd hnorm hr_oo
    have hr_icc : r ∈ Icc u v := Ioo_subset_Icc_self hr_oo
    have hy_src : γ r ∈ (chartAt H x₀).source := hU_src (hmaps hr_icc)
    have hd := TauCeti.Manifold.hasDerivAt_comp_curve
      (mdifferentiableAt_extChartAt hy_src) (TauCeti.Manifold.hasMFDerivAt_curveVelocity hmd)
    have h1 := hMg_bd (γ r) (hmaps hr_icc) (TauCeti.Manifold.curveVelocity I γ r)
    have hdw : deriv φ r = mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (γ r)
        (TauCeti.Manifold.curveVelocity I γ r) := hd.deriv
    have h2 : -g (γ r) (TauCeti.Manifold.curveVelocity I γ r)
        (TauCeti.Manifold.curveVelocity I γ r) ≤ M_g * C₀ ^ 2 := by
      have hsq : ‖deriv φ r‖ ^ 2 ≤ C₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have h1' : |g (γ r) (TauCeti.Manifold.curveVelocity I γ r)
          (TauCeti.Manifold.curveVelocity I γ r)| ≤ M_g * ‖deriv φ r‖ ^ 2 := by
        simpa only [← hdw] using h1
      exact (neg_le_abs _).trans (h1'.trans (mul_le_mul_of_nonneg_left hsq hMg))
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hC₀_nn : 0 ≤ C₀ := (norm_nonneg (deriv φ r)).trans hnorm
    exact (Real.sqrt_le_sqrt h2).trans_eq
      (by rw [Real.sqrt_mul hMg, Real.sqrt_sq hC₀_nn])
  rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  exact (integrableOn_const (C := Real.sqrt M_g * C₀) (hs := by simp)).mono'
    (hF_meas.congr hae_eq_triv) hae_bd_oo

end ChartBounds

end Lorentzian

end
