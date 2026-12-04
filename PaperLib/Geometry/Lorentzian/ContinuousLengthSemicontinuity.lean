module

public import PaperLib.Geometry.Lorentzian.ContinuousChartBounds

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Upper Semicontinuity of Lorentzian Arc Length for `C^0` Metrics

This module proves that the intrinsic Lorentzian arc-length functional
`Lorentzian.c0LorentzianLength` is upper semicontinuous along uniformly convergent sequences of
locally Lipschitz future-pointing causal curves admitting a uniform Riemannian Lipschitz constant.

## Main declarations

* `Lorentzian.c0LorentzianLength_upperSemicontinuous_of_tendstoUniformlyOn`:
  if `γ_seq k` are future-pointing causal curves on `[a, b]` uniformly `C`-Lipschitz into
  `WithMetric g_R` and converging uniformly on `[a, b]` to `γ`, then for every `ε > 0`,
  eventually `c0LorentzianLength g (γ_seq k) a b ≤ c0LorentzianLength g γ a b + ε`.
* `Lorentzian.limsup_c0LorentzianLength_le_of_tendstoUniformlyOn`:
  `Filter.limsup (fun k ↦ c0LorentzianLength g (γ_seq k) a b) atTop ≤ c0LorentzianLength g γ a b`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace Lorentzian

open TauCeti (WithMetric)

section UpperSemicontinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local instance instT2SpaceWithMetricContUSC
    {g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} [T2Space M] :
    T2Space (WithMetric g_R) := (WithMetric.homeomorph g_R).symm.t2Space

local instance instPreconnectedSpaceWithMetricContUSC
    {g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    [PreconnectedSpace M] : PreconnectedSpace (WithMetric g_R) :=
  PreconnectedSpace.mk <| by
    rw [← (WithMetric.homeomorph g_R).symm.surjective.range_eq, ← image_univ]
    exact isPreconnected_univ.image _ (WithMetric.homeomorph g_R).symm.continuous.continuousOn

local instance instT3SpaceWithMetricContUSC [FiniteDimensional ℝ E]
    {g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} [T2Space M] :
    T3Space (WithMetric g_R) := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have : LocallyCompactSpace (WithMetric g_R) :=
    (WithMetric.homeomorph g_R).locallyCompactSpace_iff.mpr this
  infer_instance

private lemma sqrt_le_sqrt_add_div {a b c : ℝ} (hc : 0 < c) :
    Real.sqrt a ≤ Real.sqrt b + c + |a - b| / (4 * c) := by
  have h1 : Real.sqrt a ≤ Real.sqrt b + Real.sqrt |a - b| := by
    have hab : a ≤ b + |a - b| := by linarith [le_abs_self (a - b)]
    exact (Real.sqrt_le_sqrt hab).trans (Real.sqrt_add_le_add_sqrt b |a - b|)
  have h2 : Real.sqrt |a - b| ≤ c + |a - b| / (4 * c) := by
    have hsq : 0 ≤ (Real.sqrt |a - b| - 2 * c) ^ 2 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt (abs_nonneg _)] at hsq
    have hc4 : (4 * c) ≠ 0 := by linarith
    have h3 : 4 * c * Real.sqrt |a - b| ≤ 4 * c ^ 2 + |a - b| := by linarith
    calc Real.sqrt |a - b| = (4 * c * Real.sqrt |a - b|) / (4 * c) := by field_simp [hc4]
      _ ≤ (4 * c ^ 2 + |a - b|) / (4 * c) := div_le_div_of_nonneg_right h3 (by positivity)
      _ = c + |a - b| / (4 * c) := by field_simp [hc4]
  linarith

private def radialClamp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (C : ℝ) (v : F) : F :=
  (min 1 (C / ‖v‖)) • v

private lemma continuous_radialClamp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : ℝ} (hC : 0 < C) : Continuous (radialClamp C : F → F) := by
  rw [continuous_iff_continuousAt]; intro v₀
  by_cases hv₀ : v₀ = 0
  · subst hv₀
    have heq : radialClamp C =ᶠ[𝓝 (0 : F)] id := by
      filter_upwards [Metric.ball_mem_nhds (0 : F) hC] with v hv
      by_cases hv0 : v = 0
      · simp [hv0, radialClamp]
      · have hnorm : ‖v‖ < C := by simpa [Metric.mem_ball, dist_zero_right] using hv
        have hgt : 1 ≤ C / ‖v‖ := (one_le_div (norm_pos_iff.mpr hv0)).mpr hnorm.le
        simp [radialClamp, min_eq_left hgt]
    exact continuousAt_id.congr heq.symm
  · exact (continuousAt_const.min (continuousAt_const.div continuous_norm.continuousAt
      (norm_ne_zero_iff.mpr hv₀))).smul continuousAt_id

private lemma norm_radialClamp_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : ℝ} (hC : 0 ≤ C) (v : F) : ‖radialClamp C v‖ ≤ C := by
  by_cases hv0 : v = 0
  · simpa [hv0, radialClamp] using hC
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hmin_nn : 0 ≤ min 1 (C / ‖v‖) := le_min zero_le_one (div_nonneg hC hv_pos.le)
  rw [radialClamp, norm_smul, Real.norm_of_nonneg hmin_nn]
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hv_pos.le).trans_eq
    (div_mul_cancel₀ C hv_pos.ne')

private lemma norm_sub_radialClamp_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : ℝ} (hC : 0 ≤ C) {u : F} (hu : ‖u‖ ≤ C) (v : F) :
    ‖u - radialClamp C v‖ ≤ 2 * ‖u - v‖ := by
  have hret : ‖v - radialClamp C v‖ ≤ ‖u - v‖ := by
    by_cases hv : ‖v‖ ≤ C
    · by_cases hv0 : v = 0
      · simp [hv0, radialClamp]
      · have hge : 1 ≤ C / ‖v‖ := (one_le_div (norm_pos_iff.mpr hv0)).mpr hv
        simp [radialClamp, min_eq_left hge]
    · push Not at hv
      have hv_pos : 0 < ‖v‖ := hC.trans_lt hv
      have hlt : C / ‖v‖ ≤ 1 := (div_le_one hv_pos).mpr hv.le
      have heq : v - radialClamp C v = (1 - C / ‖v‖) • v := by
        simp [radialClamp, min_eq_right hlt, sub_smul]
      rw [heq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hlt), sub_mul, one_mul,
        div_mul_cancel₀ C hv_pos.ne']
      calc ‖v‖ - C ≤ ‖v‖ - ‖u‖ := by linarith
        _ ≤ ‖v - u‖ := norm_sub_norm_le v u
        _ = ‖u - v‖ := norm_sub_rev v u
  calc ‖u - radialClamp C v‖ ≤ ‖u - v‖ + ‖v - radialClamp C v‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * ‖u - v‖ := by linarith

private def c0ChartConeApprox {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g) (x₀ : M) (δ : ℝ) (w : E) : ℝ :=
  let T₀ : E := τ_or x₀
  let a₀ : ℝ := -g x₀ T₀ T₀
  let α : ℝ := (-g x₀ T₀ w) / a₀
  let P : E := w - α • T₀
  Real.sqrt (max (((1 + δ) * Real.sqrt a₀ * α) ^ 2 - g x₀ P P) 0)

private lemma continuous_c0ChartConeApprox {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g) (x₀ : M) (δ : ℝ) :
    Continuous (c0ChartConeApprox τ_or x₀ δ) := by
  let gE : E →L[ℝ] E →L[ℝ] ℝ := g x₀
  let T₀ : E := τ_or x₀
  let a₀ : ℝ := -gE T₀ T₀
  have hα : Continuous (fun w : E ↦ (-gE T₀ w) / a₀) := (gE T₀).continuous.neg.div_const a₀
  have hP : Continuous (fun w : E ↦ w - ((-gE T₀ w) / a₀) • T₀) :=
    continuous_id.sub (hα.smul continuous_const)
  exact (((continuous_const.mul hα).pow 2).sub
    (gE.continuous₂.comp (hP.prodMk hP)) |>.max continuous_const).sqrt

private lemma c0ChartConeApprox_smul {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g) (x₀ : M) (δ : ℝ) {c : ℝ} (hc : 0 ≤ c) (w : E) :
    c0ChartConeApprox τ_or x₀ δ (c • w) = c * c0ChartConeApprox τ_or x₀ δ w := by
  dsimp only [c0ChartConeApprox]
  let gE : E →L[ℝ] E →L[ℝ] ℝ := g x₀
  let T₀ : E := τ_or x₀
  let a₀ : ℝ := -gE T₀ T₀
  let α : ℝ := (-gE T₀ w) / a₀
  let P : E := w - α • T₀
  let Q : ℝ := ((1 + δ) * Real.sqrt a₀ * α) ^ 2 - gE P P
  have hα_smul : (-gE T₀ (c • w)) / a₀ = c * α := by
    change (-(gE T₀ (c • w))) / a₀ = c * ((-gE T₀ w) / a₀)
    rw [map_smul, smul_eq_mul]; ring
  have hP_smul : c • w - ((-gE T₀ (c • w)) / a₀) • T₀ = c • P := by
    rw [hα_smul]; simp only [P, smul_sub, smul_smul]
  have hQ_smul : ((1 + δ) * Real.sqrt a₀ * ((-gE T₀ (c • w)) / a₀)) ^ 2 -
      gE (c • w - ((-gE T₀ (c • w)) / a₀) • T₀)
        (c • w - ((-gE T₀ (c • w)) / a₀) • T₀) = c ^ 2 * Q := by
    rw [hP_smul, hα_smul]
    simp only [map_smul, smul_apply, smul_eq_mul]
    dsimp only [Q]; ring
  have hmax : max (c ^ 2 * Q) 0 = c ^ 2 * max Q 0 := by
    rcases le_total Q 0 with h | h
    · have h1 : c ^ 2 * Q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h
      simp [max_eq_right h, max_eq_right h1]
    · have h1 : 0 ≤ c ^ 2 * Q := mul_nonneg (sq_nonneg _) h
      simp [max_eq_left h, max_eq_left h1]
  change Real.sqrt (max (((1 + δ) * Real.sqrt a₀ * ((-gE T₀ (c • w)) / a₀)) ^ 2 -
    gE (c • w - ((-gE T₀ (c • w)) / a₀) • T₀)
      (c • w - ((-gE T₀ (c • w)) / a₀) • T₀)) 0) = c * Real.sqrt (max Q 0)
  rw [hQ_smul, hmax, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]

private lemma integrableOn_c0ChartConeApprox_comp [FiniteDimensional ℝ E]
    {g : ContinuousNondegenerateMetric I M}
    (hg : g.IsLorentzian) (τ_or : C1TimeOrientation g) (x₀ : M) (δ a b : ℝ)
    {f : ℝ → E} (hf : IntegrableOn f (Ioc a b)) :
    IntegrableOn (fun r ↦ c0ChartConeApprox τ_or x₀ δ (f r)) (Ioc a b) := by
  let gE : E →L[ℝ] E →L[ℝ] ℝ := g x₀
  let T₀ : E := τ_or x₀
  let a₀ : ℝ := -gE T₀ T₀
  have ha₀ : 0 < a₀ := neg_pos.mpr (τ_or.timelike x₀)
  let α_op : E →L[ℝ] ℝ := a₀⁻¹ • (-(gE T₀))
  have hint_u : IntegrableOn (fun r ↦ (1 + δ) * Real.sqrt a₀ * α_op (f r)) (Ioc a b) :=
    (α_op.integrable_comp hf).const_mul _
  refine hint_u.norm.mono'
    ((continuous_c0ChartConeApprox τ_or x₀ δ).comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun r ↦ ?_)
  dsimp only [c0ChartConeApprox]
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
  have hα_eq : (-g x₀ T₀ (f r)) / a₀ = α_op (f r) := by
    change (-gE T₀ (f r)) / a₀ = (a₀⁻¹ * -(gE T₀ (f r)))
    ring
  have hP_nn : 0 ≤ g x₀ (f r - ((-g x₀ T₀ (f r)) / a₀) • T₀)
      (f r - ((-g x₀ T₀ (f r)) / a₀) • T₀) := by
    refine hg.nonneg_of_ortho_timelike (τ_or.timelike x₀) ?_
    change gE T₀ (f r - ((-gE T₀ (f r)) / a₀) • T₀) = 0
    rw [map_sub, map_smul, smul_eq_mul, show (gE T₀) T₀ = -a₀ from (neg_neg _).symm]
    field_simp [ha₀.ne']; ring
  have hmax : max (((1 + δ) * Real.sqrt a₀ * ((-g x₀ T₀ (f r)) / a₀)) ^ 2 -
      g x₀ (f r - ((-g x₀ T₀ (f r)) / a₀) • T₀)
        (f r - ((-g x₀ T₀ (f r)) / a₀) • T₀)) 0 ≤
      ((1 + δ) * Real.sqrt a₀ * α_op (f r)) ^ 2 := by
    rw [← hα_eq]
    exact max_le (sub_le_self _ hP_nn) (sq_nonneg _)
  exact (Real.sqrt_le_sqrt hmax).trans_eq (Real.sqrt_sq_eq_abs _)

private lemma c0Chart_riemann_sum_approx_le [FiniteDimensional ℝ E] [I.Boundaryless]
    {g : ContinuousNondegenerateMetric I M} (hg : g.IsLorentzian) (τ_or : C1TimeOrientation g)
    (x₀ : M) {U : Set M} {δ C₀ ε u v : ℝ}
    (huv : u < v) (hC₀ : 0 < C₀) (hε : 0 < ε) (hU_src : U ⊆ (chartAt H x₀).source)
    {γ : ℝ → M} (hγ_maps : MapsTo γ (Icc u v) U)
    (hγ_loc : TauCeti.Manifold.IsLocalLipschitzCurveOn I γ (Icc u v))
    (hae_norm : ∀ᵐ r ∂(volume.restrict (Ioc u v)), ‖deriv (extChartAt I x₀ ∘ γ) r‖ ≤ C₀)
    (hint_deriv : IntervalIntegrable (deriv (extChartAt I x₀ ∘ γ)) volume u v) :
    ∃ (m : ℕ) (t : ℕ → ℝ),
      0 < m ∧ t 0 = u ∧ t m = v ∧ (∀ j, t j < t (j + 1)) ∧ (∀ j ≤ m, t j ∈ Icc u v) ∧
      ∑ j ∈ Finset.range m, c0ChartConeApprox τ_or x₀ δ
          ((extChartAt I x₀ ∘ γ) (t (j + 1)) - (extChartAt I x₀ ∘ γ) (t j)) ≤
        (∫ r in u..v, c0ChartConeApprox τ_or x₀ δ (deriv (extChartAt I x₀ ∘ γ) r)) + ε / 2 := by
  let φ : ℝ → E := extChartAt I x₀ ∘ γ
  let gE : E →L[ℝ] E →L[ℝ] ℝ := g x₀
  let T₀ : E := τ_or x₀
  let a₀ : ℝ := -gE T₀ T₀
  have ha₀ : 0 < a₀ := neg_pos.mpr (τ_or.timelike x₀)
  let α_op : E →L[ℝ] ℝ := a₀⁻¹ • (-(gE T₀))
  let P_op : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - α_op.smulRight T₀
  let Q_fn : E → ℝ := fun w ↦
    ((1 + δ) * Real.sqrt a₀ * α_op w) ^ 2 - gE (P_op w) (P_op w)
  let s_fn : E → ℝ := c0ChartConeApprox τ_or x₀ δ
  have hs_eq : ∀ w : E, s_fn w = Real.sqrt (max (Q_fn w) 0) := fun w ↦ by
    have hα : (-g x₀ T₀ w) / a₀ = α_op w := by
      change (-gE T₀ w) / a₀ = (a₀⁻¹ * -(gE T₀ w)); ring
    have hP : w - ((-g x₀ T₀ w) / a₀) • T₀ = P_op w := by
      simp only [P_op, sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, hα]
    dsimp only [s_fn, c0ChartConeApprox, Q_fn]
    rw [← hP, ← hα]; rfl
  let C_u : ℝ := (1 + δ) * Real.sqrt a₀ * ‖α_op‖
  let L_Q : ℝ := 2 * C_u ^ 2 * C₀ + 2 * ‖gE‖ * ‖P_op‖ ^ 2 * C₀
  have hL_Q_nn : 0 ≤ L_Q := by positivity
  have hQ_lip : ∀ w₁ w₂ : E, ‖w₁‖ ≤ C₀ → ‖w₂‖ ≤ C₀ →
      |max (Q_fn w₁) 0 - max (Q_fn w₂) 0| ≤ L_Q * ‖w₁ - w₂‖ := fun w₁ w₂ hw₁ hw₂ ↦ by
    have h1 : |((1 + δ) * Real.sqrt a₀ * α_op w₁) ^ 2 -
        ((1 + δ) * Real.sqrt a₀ * α_op w₂) ^ 2| ≤ 2 * C_u ^ 2 * C₀ * ‖w₁ - w₂‖ := by
      let c_u := (1 + δ) * Real.sqrt a₀
      have h_id : (c_u * α_op w₁) ^ 2 - (c_u * α_op w₂) ^ 2 =
          c_u ^ 2 * (α_op w₁ + α_op w₂) * α_op (w₁ - w₂) := by
        rw [map_sub]; ring
      rw [h_id, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg c_u)]
      have hα12 : |α_op w₁ + α_op w₂| ≤ 2 * ‖α_op‖ * C₀ :=
        (abs_add_le _ _).trans <| by
          have ha1' : |α_op w₁| ≤ ‖α_op‖ * ‖w₁‖ := by
            simpa [Real.norm_eq_abs] using α_op.le_opNorm w₁
          have ha2' : |α_op w₂| ≤ ‖α_op‖ * ‖w₂‖ := by
            simpa [Real.norm_eq_abs] using α_op.le_opNorm w₂
          have ha1 : |α_op w₁| ≤ ‖α_op‖ * C₀ :=
            ha1'.trans (mul_le_mul_of_nonneg_left hw₁ (norm_nonneg _))
          have ha2 : |α_op w₂| ≤ ‖α_op‖ * C₀ :=
            ha2'.trans (mul_le_mul_of_nonneg_left hw₂ (norm_nonneg _))
          linarith
      have ha_diff : |α_op (w₁ - w₂)| ≤ ‖α_op‖ * ‖w₁ - w₂‖ := by
        simpa [Real.norm_eq_abs] using α_op.le_opNorm (w₁ - w₂)
      calc c_u ^ 2 * |α_op w₁ + α_op w₂| * |α_op (w₁ - w₂)|
          ≤ c_u ^ 2 * (2 * ‖α_op‖ * C₀) * (‖α_op‖ * ‖w₁ - w₂‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hα12 (sq_nonneg _)) ha_diff (abs_nonneg _)
              (by positivity)
        _ = 2 * C_u ^ 2 * C₀ * ‖w₁ - w₂‖ := by dsimp only [C_u, c_u]; ring
    have h2 : |gE (P_op w₁) (P_op w₁) - gE (P_op w₂) (P_op w₂)| ≤
        2 * ‖gE‖ * ‖P_op‖ ^ 2 * C₀ * ‖w₁ - w₂‖ := by
      have h_id : gE (P_op w₁) (P_op w₁) - gE (P_op w₂) (P_op w₂) =
          gE (P_op w₁) (P_op (w₁ - w₂)) + gE (P_op (w₁ - w₂)) (P_op w₂) := by
        simp only [map_sub, sub_apply]; ring
      rw [h_id]
      have hP1 : ‖P_op w₁‖ ≤ ‖P_op‖ * C₀ :=
        (P_op.le_opNorm w₁).trans (mul_le_mul_of_nonneg_left hw₁ (norm_nonneg _))
      have hP2 : ‖P_op w₂‖ ≤ ‖P_op‖ * C₀ :=
        (P_op.le_opNorm w₂).trans (mul_le_mul_of_nonneg_left hw₂ (norm_nonneg _))
      have hPd : ‖P_op (w₁ - w₂)‖ ≤ ‖P_op‖ * ‖w₁ - w₂‖ := P_op.le_opNorm (w₁ - w₂)
      have hb1 : |gE (P_op w₁) (P_op (w₁ - w₂))| ≤ ‖gE‖ * ‖P_op w₁‖ * ‖P_op (w₁ - w₂)‖ := by
        simpa [Real.norm_eq_abs, mul_assoc] using
          (gE (P_op w₁)).le_opNorm (P_op (w₁ - w₂)) |>.trans
            (mul_le_mul_of_nonneg_right (gE.le_opNorm (P_op w₁)) (norm_nonneg _))
      have hb2 : |gE (P_op (w₁ - w₂)) (P_op w₂)| ≤ ‖gE‖ * ‖P_op (w₁ - w₂)‖ * ‖P_op w₂‖ := by
        simpa [Real.norm_eq_abs, mul_assoc] using
          (gE (P_op (w₁ - w₂))).le_opNorm (P_op w₂) |>.trans
            (mul_le_mul_of_nonneg_right (gE.le_opNorm (P_op (w₁ - w₂))) (norm_nonneg _))
      have hb1' : |gE (P_op w₁) (P_op (w₁ - w₂))| ≤ ‖gE‖ * ‖P_op‖ ^ 2 * C₀ * ‖w₁ - w₂‖ :=
        hb1.trans <| (mul_le_mul (mul_le_mul_of_nonneg_left hP1 (norm_nonneg _)) hPd
          (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hb2' : |gE (P_op (w₁ - w₂)) (P_op w₂)| ≤ ‖gE‖ * ‖P_op‖ ^ 2 * C₀ * ‖w₁ - w₂‖ :=
        hb2.trans <| (mul_le_mul (mul_le_mul_of_nonneg_left hPd (norm_nonneg _)) hP2
          (norm_nonneg _) (by positivity)).trans_eq (by ring)
      exact (abs_add_le _ _).trans (by linarith)
    have hQdiff : |Q_fn w₁ - Q_fn w₂| ≤ L_Q * ‖w₁ - w₂‖ := by
      have h_id : Q_fn w₁ - Q_fn w₂ = (((1 + δ) * Real.sqrt a₀ * α_op w₁) ^ 2 -
          ((1 + δ) * Real.sqrt a₀ * α_op w₂) ^ 2) -
          (gE (P_op w₁) (P_op w₁) - gE (P_op w₂) (P_op w₂)) := by
        dsimp only [Q_fn]; ring
      rw [h_id]
      exact (abs_sub _ _).trans (by dsimp only [L_Q]; linarith)
    have hmax : |max (Q_fn w₁) 0 - max (Q_fn w₂) 0| ≤ |Q_fn w₁ - Q_fn w₂| := by
      rcases le_total (Q_fn w₁) 0 with h1 | h1 <;> rcases le_total (Q_fn w₂) 0 with h2 | h2
      · simp [max_eq_right h1, max_eq_right h2]
      · rw [max_eq_right h1, max_eq_left h2, zero_sub, abs_neg, abs_of_nonneg h2]
        exact (by linarith : Q_fn w₂ ≤ -(Q_fn w₁ - Q_fn w₂)).trans (neg_le_abs _)
      · rw [max_eq_left h1, max_eq_right h2, sub_zero, abs_of_nonneg h1]
        exact (by linarith : Q_fn w₁ ≤ Q_fn w₁ - Q_fn w₂).trans (le_abs_self _)
      · rw [max_eq_left h1, max_eq_left h2]
    exact hmax.trans hQdiff
  let c_sq : ℝ := ε / (8 * (v - u))
  have hc_sq_pos : 0 < c_sq := div_pos hε (by linarith)
  let K : ℝ := L_Q / (4 * c_sq)
  have hK_nn : 0 ≤ K := div_nonneg hL_Q_nn (by positivity)
  have hs_approx : ∀ w₁ w₂ : E, ‖w₁‖ ≤ C₀ → ‖w₂‖ ≤ C₀ →
      s_fn w₁ ≤ s_fn w₂ + c_sq + K * ‖w₁ - w₂‖ := fun w₁ w₂ hw₁ hw₂ ↦ by
    rw [hs_eq w₁, hs_eq w₂]
    have h1 := sqrt_le_sqrt_add_div (a := max (Q_fn w₁) 0) (b := max (Q_fn w₂) 0) hc_sq_pos
    have h2 : |max (Q_fn w₁) 0 - max (Q_fn w₂) 0| / (4 * c_sq) ≤ K * ‖w₁ - w₂‖ :=
      (div_le_div_of_nonneg_right (hQ_lip w₁ w₂ hw₁ hw₂) (by positivity)).trans_eq (by ring)
    exact h1.trans (by linarith)
  have hint_Ioc := (intervalIntegrable_iff_integrableOn_Ioc_of_le huv.le).mp hint_deriv
  let f_ind : ℝ → E := (Ioc u v).indicator (deriv φ)
  have hf_int : Integrable f_ind volume := (integrable_indicator_iff measurableSet_Ioc).mpr hint_Ioc
  let η_int : ℝ := ε / (16 * (K + 1))
  have hη_int_pos : 0 < η_int := by positivity
  obtain ⟨ψ, -, hψ_int_err, hψ_cont, hψ_int⟩ :=
    hf_int.exists_hasCompactSupport_integral_sub_le hη_int_pos
  let ψ_c : ℝ → E := radialClamp C₀ ∘ ψ
  have hψc_cont : Continuous ψ_c := (continuous_radialClamp hC₀).comp hψ_cont
  have hint_err : IntegrableOn (fun r ↦ ‖deriv φ r - ψ_c r‖) (Ioc u v) :=
    (hint_Ioc.sub (hψc_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).norm
  have h_l1_err : ∫ r in Ioc u v, ‖deriv φ r - ψ_c r‖ ≤ 2 * η_int := by
    have hae_sub : ∀ᵐ r ∂(volume.restrict (Ioc u v)),
        ‖deriv φ r - ψ_c r‖ ≤ 2 * ‖f_ind r - ψ r‖ := by
      filter_upwards [hae_norm, ae_restrict_mem measurableSet_Ioc] with r hnorm hr
      rw [show f_ind r = deriv φ r from indicator_of_mem hr (deriv φ)]
      exact norm_sub_radialClamp_le hC₀.le hnorm (ψ r)
    calc ∫ r in Ioc u v, ‖deriv φ r - ψ_c r‖
        ≤ ∫ r in Ioc u v, 2 * ‖f_ind r - ψ r‖ :=
          setIntegral_mono_ae_restrict hint_err ((hf_int.sub hψ_int).norm.integrableOn.const_mul 2)
            hae_sub
      _ = 2 * ∫ r in Ioc u v, ‖f_ind r - ψ r‖ := integral_const_mul _ _
      _ ≤ 2 * ∫ r, ‖f_ind r - ψ r‖ := mul_le_mul_of_nonneg_left
          (setIntegral_le_integral (hf_int.sub hψ_int).norm
            (Eventually.of_forall fun _ ↦ norm_nonneg _))
          zero_le_two
      _ ≤ 2 * η_int := mul_le_mul_of_nonneg_left hψ_int_err zero_le_two
  let η_uc : ℝ := ε / (8 * (K + 1) * (v - u))
  have hη_uc_pos : 0 < η_uc := by positivity
  obtain ⟨δ_uc, hδ_uc_pos, huc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := u) (b := v)).uniformContinuousOn_of_continuous hψc_cont.continuousOn)
    η_uc hη_uc_pos
  obtain ⟨m_nat, hm_nat⟩ := exists_nat_gt ((v - u) / δ_uc)
  let m : ℕ := m_nat + 1
  have hm_pos : (0 : ℝ) < m := by positivity
  let h : ℝ := (v - u) / m
  have hh_pos : 0 < h := div_pos (sub_pos.mpr huv) hm_pos
  have hh_lt : h < δ_uc := (div_lt_iff₀ hm_pos).mpr <| by
    rw [mul_comm]
    exact ((div_lt_iff₀ hδ_uc_pos).mp hm_nat).trans_le (by gcongr; exact_mod_cast Nat.le_succ m_nat)
  let t : ℕ → ℝ := fun j ↦ u + (j : ℝ) * h
  have ht0 : t 0 = u := by simp [t]
  have htm : t m = v := by dsimp only [t, h]; field_simp [hm_pos.ne']; ring
  have ht_step : ∀ j : ℕ, t j < t (j + 1) := fun j ↦ by dsimp only [t]; push_cast; linarith
  have ht_diff : ∀ j : ℕ, t (j + 1) - t j = h := fun j ↦ by dsimp only [t]; push_cast; ring
  have ht_icc : ∀ j : ℕ, j ≤ m → t j ∈ Icc u v := fun j hj ↦ by
    have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
    have htm' : u + (m : ℝ) * h = v := htm
    exact ⟨by dsimp only [t]; nlinarith [Nat.cast_nonneg (α := ℝ) j],
      by dsimp only [t]; nlinarith [hh_pos.le, hj', htm']⟩
  have hj_bound : ∀ j ∈ Finset.range m,
      s_fn (φ (t (j + 1)) - φ (t j)) ≤ (∫ r in t j..t (j + 1), s_fn (deriv φ r)) +
        c_sq * h + K * (2 * (∫ r in Ioc (t j) (t (j + 1)), ‖deriv φ r - ψ_c r‖) + η_uc * h) := by
    intro j hj
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hj_icc : Icc (t j) (t (j + 1)) ⊆ Icc u v :=
      Icc_subset_Icc (ht_icc j hj_lt.le).1 (ht_icc (j + 1) hj_lt).2
    have hj_ioc : Ioc (t j) (t (j + 1)) ⊆ Ioc u v :=
      Ioc_subset_Ioc (ht_icc j hj_lt.le).1 (ht_icc (j + 1) hj_lt).2
    have hint_j := hint_deriv.mono_set (uIcc_of_le (ht_step j).le ▸ uIcc_of_le huv.le ▸ hj_icc)
    have hAC_j := isLocalLipschitzCurveOn_absolutelyContinuousOnInterval_extChartAt
      (ht_step j).le hj_icc hγ_loc (hγ_maps.mono hj_icc hU_src)
    have hΔj : φ (t (j + 1)) - φ (t j) = ∫ r in t j..t (j + 1), deriv φ r :=
      hAC_j.integral_deriv_eq_sub_of_finiteDimensional.symm
    let w_j : E := h⁻¹ • (φ (t (j + 1)) - φ (t j))
    let v_j : E := h⁻¹ • ∫ r in t j..t (j + 1), ψ_c r
    have hwj_norm : ‖w_j‖ ≤ C₀ := by
      have h1 : ‖φ (t (j + 1)) - φ (t j)‖ ≤ C₀ * h := by
        rw [hΔj]
        calc ‖∫ r in t j..t (j + 1), deriv φ r‖
            ≤ ∫ r in t j..t (j + 1), ‖deriv φ r‖ :=
              intervalIntegral.norm_integral_le_integral_norm (ht_step j).le
          _ ≤ ∫ _ in t j..t (j + 1), C₀ := by
              rw [intervalIntegral.integral_of_le (ht_step j).le,
                intervalIntegral.integral_of_le (ht_step j).le]
              exact setIntegral_mono_ae_restrict
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le (ht_step j).le).mp hint_j).norm
                (integrableOn_const (hs := by simp))
                (ae_mono (Measure.restrict_mono hj_ioc le_rfl) hae_norm)
          _ = C₀ * h := by
              rw [intervalIntegral.integral_const, ht_diff, smul_eq_mul]; ring
      rw [show ‖w_j‖ = h⁻¹ * ‖φ (t (j + 1)) - φ (t j)‖ from
        by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh_pos.le)]]
      calc h⁻¹ * ‖φ (t (j + 1)) - φ (t j)‖ ≤ h⁻¹ * (C₀ * h) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hh_pos.le)
        _ = C₀ := by field_simp [hh_pos.ne']
    have hwj_vj : ‖w_j - v_j‖ ≤ h⁻¹ * ∫ r in Ioc (t j) (t (j + 1)), ‖deriv φ r - ψ_c r‖ := by
      have hsub_int : w_j - v_j = h⁻¹ • ∫ r in t j..t (j + 1), (deriv φ r - ψ_c r) := by
        dsimp only [w_j, v_j]
        rw [← smul_sub, hΔj, intervalIntegral.integral_sub hint_j
          (hψc_cont.intervalIntegrable _ _)]
      rw [hsub_int, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh_pos.le),
        ← intervalIntegral.integral_of_le (ht_step j).le]
      exact mul_le_mul_of_nonneg_left
        (intervalIntegral.norm_integral_le_integral_norm (ht_step j).le)
        (inv_nonneg.mpr hh_pos.le)
    have hvj_uc : ∀ r ∈ Ioc (t j) (t (j + 1)), ‖v_j - ψ_c r‖ ≤ η_uc := fun r hr ↦ by
      have hr_icc : r ∈ Icc u v := hj_icc (Ioc_subset_Icc_self hr)
      have h_const : ∫ _ in t j..t (j + 1), ψ_c r = h • ψ_c r := by
        rw [intervalIntegral.integral_const, ht_diff]
      have h_sub : v_j - ψ_c r = h⁻¹ • ∫ s in t j..t (j + 1), (ψ_c s - ψ_c r) := by
        dsimp only [v_j]
        rw [intervalIntegral.integral_sub (hψc_cont.intervalIntegrable _ _)
          intervalIntegrable_const, h_const, smul_sub, smul_smul,
          inv_mul_cancel₀ hh_pos.ne', one_smul]
      rw [h_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh_pos.le)]
      have h_mono : ‖∫ s in t j..t (j + 1), (ψ_c s - ψ_c r)‖ ≤ η_uc * h := by
        calc ‖∫ s in t j..t (j + 1), (ψ_c s - ψ_c r)‖
            ≤ ∫ s in t j..t (j + 1), ‖ψ_c s - ψ_c r‖ :=
              intervalIntegral.norm_integral_le_integral_norm (ht_step j).le
          _ ≤ ∫ _ in t j..t (j + 1), η_uc := by
              refine intervalIntegral.integral_mono_on (ht_step j).le
                ((hψc_cont.sub continuous_const).norm.intervalIntegrable _ _)
                intervalIntegrable_const fun s hs ↦ ?_
              have hdist : dist s r < δ_uc := by
                rw [Real.dist_eq]
                exact (abs_le.mpr
                  ⟨by linarith [hs.1, hr.2, ht_diff j],
                   by linarith [hs.2, hr.1, ht_diff j]⟩).trans_lt hh_lt
              exact by simpa only [dist_eq_norm] using (huc s (hj_icc hs) r hr_icc hdist).le
          _ = η_uc * h := by rw [intervalIntegral.integral_const, ht_diff, smul_eq_mul]; ring
      calc h⁻¹ * ‖∫ s in t j..t (j + 1), (ψ_c s - ψ_c r)‖ ≤ h⁻¹ * (η_uc * h) :=
            mul_le_mul_of_nonneg_left h_mono (inv_nonneg.mpr hh_pos.le)
        _ = η_uc := by field_simp [hh_pos.ne']
    have hae_pt : ∀ᵐ r ∂(volume.restrict (Ioc (t j) (t (j + 1)))),
        s_fn w_j ≤ s_fn (deriv φ r) + c_sq +
          K * (‖w_j - v_j‖ + η_uc + ‖deriv φ r - ψ_c r‖) := by
      filter_upwards [ae_mono (Measure.restrict_mono hj_ioc le_rfl) hae_norm,
        ae_restrict_mem measurableSet_Ioc] with r hnorm hr
      have htri : ‖w_j - deriv φ r‖ ≤ ‖w_j - v_j‖ + η_uc + ‖deriv φ r - ψ_c r‖ := by
        have h1 : ‖w_j - deriv φ r‖ ≤ ‖w_j - v_j‖ + ‖v_j - ψ_c r‖ + ‖ψ_c r - deriv φ r‖ := by
          linarith [norm_sub_le_norm_sub_add_norm_sub w_j (ψ_c r) (deriv φ r),
            norm_sub_le_norm_sub_add_norm_sub w_j v_j (ψ_c r)]
        rw [norm_sub_rev (ψ_c r) (deriv φ r)] at h1
        linarith [hvj_uc r hr]
      exact (hs_approx w_j (deriv φ r) hwj_norm hnorm).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left htri hK_nn))
    have hint_s_j : IntegrableOn (fun r ↦ s_fn (deriv φ r)) (Ioc (t j) (t (j + 1))) :=
      integrableOn_c0ChartConeApprox_comp hg τ_or x₀ δ (t j) (t (j + 1))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (ht_step j).le).mp hint_j)
    have hint_err_j : IntegrableOn (fun r ↦ ‖deriv φ r - ψ_c r‖) (Ioc (t j) (t (j + 1))) :=
      hint_err.mono_set hj_ioc
    have h_int_j : h * s_fn w_j ≤ (∫ r in Ioc (t j) (t (j + 1)), s_fn (deriv φ r)) +
        c_sq * h + K * (h * ‖w_j - v_j‖ + η_uc * h +
          ∫ r in Ioc (t j) (t (j + 1)), ‖deriv φ r - ψ_c r‖) := by
      have h_lhs : h * s_fn w_j = ∫ _ in Ioc (t j) (t (j + 1)), s_fn w_j := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le (ht_step j).le, ht_diff, smul_eq_mul]
      have hc1 : IntegrableOn (fun _ : ℝ ↦ c_sq) (Ioc (t j) (t (j + 1))) :=
        integrableOn_const (hs := by simp)
      have hc2 : IntegrableOn (fun _ : ℝ ↦ ‖w_j - v_j‖ + η_uc) (Ioc (t j) (t (j + 1))) :=
        integrableOn_const (hs := by simp)
      have hint_12 : IntegrableOn (fun r ↦ s_fn (deriv φ r) + c_sq) (Ioc (t j) (t (j + 1))) :=
        hint_s_j.add hc1
      have hint_34 : IntegrableOn
          (fun r ↦ K * (‖w_j - v_j‖ + η_uc + ‖deriv φ r - ψ_c r‖)) (Ioc (t j) (t (j + 1))) :=
        (hc2.add hint_err_j).const_mul K
      have h_rhs : ∫ r in Ioc (t j) (t (j + 1)),
          (s_fn (deriv φ r) + c_sq + K * (‖w_j - v_j‖ + η_uc + ‖deriv φ r - ψ_c r‖)) =
          (∫ r in Ioc (t j) (t (j + 1)), s_fn (deriv φ r)) + c_sq * h +
            K * (h * ‖w_j - v_j‖ + η_uc * h +
              ∫ r in Ioc (t j) (t (j + 1)), ‖deriv φ r - ψ_c r‖) := by
        rw [integral_add (f := fun r ↦ s_fn (deriv φ r) + c_sq)
            (g := fun r ↦ K * (‖w_j - v_j‖ + η_uc + ‖deriv φ r - ψ_c r‖)) hint_12 hint_34,
          integral_add (f := fun r ↦ s_fn (deriv φ r)) (g := fun _ ↦ c_sq) hint_s_j hc1,
          integral_const_mul K (fun r ↦ ‖w_j - v_j‖ + η_uc + ‖deriv φ r - ψ_c r‖),
          integral_add (f := fun _ ↦ ‖w_j - v_j‖ + η_uc)
            (g := fun r ↦ ‖deriv φ r - ψ_c r‖) hc2 hint_err_j,
          setIntegral_const, setIntegral_const,
          Real.volume_real_Ioc_of_le (ht_step j).le, ht_diff, smul_eq_mul, smul_eq_mul]
        ring
      rw [h_lhs, ← h_rhs]
      exact setIntegral_mono_ae_restrict (integrableOn_const (hs := by simp))
        (hint_12.add hint_34) hae_pt
    have h_scale : s_fn (φ (t (j + 1)) - φ (t j)) = h * s_fn w_j := by
      have h_eq : φ (t (j + 1)) - φ (t j) = h • w_j := by
        dsimp only [w_j]; rw [smul_smul, mul_inv_cancel₀ hh_pos.ne', one_smul]
      rw [h_eq]
      exact c0ChartConeApprox_smul τ_or x₀ δ hh_pos.le w_j
    have h_wvj : h * ‖w_j - v_j‖ ≤ ∫ r in Ioc (t j) (t (j + 1)), ‖deriv φ r - ψ_c r‖ := by
      calc h * ‖w_j - v_j‖ ≤ h * (h⁻¹ * ∫ r in Ioc (t j) (t (j + 1)), ‖deriv φ r - ψ_c r‖) :=
            mul_le_mul_of_nonneg_left hwj_vj hh_pos.le
        _ = ∫ r in Ioc (t j) (t (j + 1)), ‖deriv φ r - ψ_c r‖ := by
            field_simp [hh_pos.ne']
    rw [h_scale, intervalIntegral.integral_of_le (ht_step j).le]
    nlinarith only [h_int_j, h_wvj, hK_nn]
  have hint_s_all : IntervalIntegrable (fun r ↦ s_fn (deriv φ r)) volume u v :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le huv.le).mpr
      (integrableOn_c0ChartConeApprox_comp hg τ_or x₀ δ u v hint_Ioc)
  have hint_err_all : IntervalIntegrable (fun r ↦ ‖deriv φ r - ψ_c r‖) volume u v :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le huv.le).mpr hint_err
  have hsum_s : ∑ j ∈ Finset.range m, ∫ r in t j..t (j + 1), s_fn (deriv φ r) =
      ∫ r in u..v, s_fn (deriv φ r) := by
    rw [← ht0, ← htm]
    exact intervalIntegral.sum_integral_adjacent_intervals fun j hj ↦
      hint_s_all.mono_set (uIcc_of_le (ht_step j).le ▸ uIcc_of_le huv.le ▸
        Icc_subset_Icc (ht_icc j (Nat.le_of_lt hj)).1 (ht_icc (j + 1) hj).2)
  have hsum_err : ∑ j ∈ Finset.range m, ∫ r in Ioc (t j) (t (j + 1)), ‖deriv φ r - ψ_c r‖ =
      ∫ r in Ioc u v, ‖deriv φ r - ψ_c r‖ := by
    simp_rw [← intervalIntegral.integral_of_le (ht_step _).le]
    rw [← intervalIntegral.integral_of_le huv.le, ← ht0, ← htm]
    exact intervalIntegral.sum_integral_adjacent_intervals fun j hj ↦
      hint_err_all.mono_set (uIcc_of_le (ht_step j).le ▸ uIcc_of_le huv.le ▸
        Icc_subset_Icc (ht_icc j (Nat.le_of_lt hj)).1 (ht_icc (j + 1) hj).2)
  have h_mh : (m : ℝ) * h = v - u := by dsimp only [h]; field_simp [hm_pos.ne']
  refine ⟨m, t, Nat.succ_pos m_nat, ht0, htm, ht_step, ht_icc, ?_⟩
  calc ∑ j ∈ Finset.range m, s_fn (φ (t (j + 1)) - φ (t j))
      ≤ ∑ j ∈ Finset.range m, ((∫ r in t j..t (j + 1), s_fn (deriv φ r)) + c_sq * h +
          K * (2 * (∫ r in Ioc (t j) (t (j + 1)), ‖deriv φ r - ψ_c r‖) + η_uc * h)) :=
        Finset.sum_le_sum hj_bound
    _ = (∑ j ∈ Finset.range m, ∫ r in t j..t (j + 1), s_fn (deriv φ r)) +
          (m : ℝ) * (c_sq * h) +
          K * (2 * (∑ j ∈ Finset.range m, ∫ r in Ioc (t j) (t (j + 1)), ‖deriv φ r - ψ_c r‖) +
            (m : ℝ) * (η_uc * h)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.mul_sum]
    _ ≤ (∫ r in u..v, s_fn (deriv φ r)) + c_sq * (v - u) +
          K * (2 * (2 * η_int) + η_uc * (v - u)) := by
        rw [hsum_s, hsum_err]
        have h1 : (m : ℝ) * (c_sq * h) = c_sq * (v - u) := by
          calc (m : ℝ) * (c_sq * h) = c_sq * ((m : ℝ) * h) := by ring
            _ = c_sq * (v - u) := by rw [h_mh]
        have h2 : (m : ℝ) * (η_uc * h) = η_uc * (v - u) := by
          calc (m : ℝ) * (η_uc * h) = η_uc * ((m : ℝ) * h) := by ring
            _ = η_uc * (v - u) := by rw [h_mh]
        rw [h1, h2]
        have h_k : K * (2 * ∫ r in Ioc u v, ‖deriv φ r - ψ_c r‖) ≤ K * (2 * (2 * η_int)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_l1_err zero_le_two) hK_nn
        linarith
    _ ≤ (∫ r in u..v, s_fn (deriv φ r)) + ε / 2 := by
        have hc_eq : c_sq * (v - u) = ε / 8 := by
          dsimp only [c_sq]; field_simp [(sub_pos.mpr huv).ne']
        have hK_int : K * (2 * (2 * η_int)) ≤ ε / 4 := by
          dsimp only [η_int]
          calc K * (2 * (2 * (ε / (16 * (K + 1)))))
              = (K / (K + 1)) * (ε / 4) := by field_simp [(by linarith : K + 1 ≠ 0)]; ring
            _ ≤ 1 * (ε / 4) := mul_le_mul_of_nonneg_right
                ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
            _ = ε / 4 := one_mul _
        have hK_uc : K * (η_uc * (v - u)) ≤ ε / 8 := by
          dsimp only [η_uc]
          calc K * (ε / (8 * (K + 1) * (v - u)) * (v - u))
              = (K / (K + 1)) * (ε / 8) := by
                field_simp [(by linarith : K + 1 ≠ 0), (sub_pos.mpr huv).ne']
            _ ≤ 1 * (ε / 8) := mul_le_mul_of_nonneg_right
                ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
            _ = ε / 8 := one_mul _
        linarith

private theorem exists_c0Chart_subinterval_usc [FiniteDimensional ℝ E] [T2Space M]
    [PreconnectedSpace M] [I.Boundaryless] {g : ContinuousNondegenerateMetric I M}
    (hg : g.IsLorentzian) (τ_or : C1TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {x₀ : M} {U : Set M} {C : ℝ≥0} {δ C₀ M_g ε₀ ε u v : ℝ}
    (huv : u < v) (hδ : 0 < δ) (hC₀ : 0 < C₀) (hMg : 0 ≤ M_g) (hε₀ : 0 < ε₀) (hε : 0 < ε)
    (hU_src : U ⊆ (chartAt H x₀).source)
    (hcone : ∀ y ∈ U, ∀ wv : TangentSpace I y, IsC0FutureCausalVector τ_or y wv →
      let w : E := mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y wv
      let T₀ : E := τ_or x₀
      let a₀ : ℝ := -g x₀ T₀ T₀
      let α : ℝ := (-g x₀ T₀ w) / a₀
      let P : E := w - α • T₀
      0 ≤ -g x₀ T₀ w ∧
      Real.sqrt (g x₀ P P) ≤ (1 + δ) * Real.sqrt a₀ * α ∧
      Real.sqrt (-g y wv wv) ≤
        Real.sqrt (max (((1 + δ) * Real.sqrt a₀ * α) ^ 2 - g x₀ P P) 0))
    (hupper : ∀ y ∈ U, ∀ wv : TangentSpace I y,
      let w : E := mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y wv
      let T₀ : E := τ_or x₀
      let a₀ : ℝ := -g x₀ T₀ T₀
      let α : ℝ := (-g x₀ T₀ w) / a₀
      let P : E := w - α • T₀
      (Real.sqrt (g_R.inner y wv wv) ≤ C → ‖w‖ ≤ C₀) ∧
      Real.sqrt (max (((1 + δ) * Real.sqrt a₀ * α) ^ 2 - g x₀ P P) 0) ≤
        Real.sqrt (-g y wv wv) + (ε₀ / (C₀ + 1)) * ‖w‖ ∧
      |g y wv wv| ≤ M_g * ‖w‖ ^ 2)
    {γ : ℝ → M} {γ_seq : ℕ → ℝ → M}
    (hγ_maps : MapsTo γ (Icc u v) U)
    (hγ_lip :
      let _ : MetricSpace (WithMetric g_R) :=
        TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      LipschitzOnWith C (WithMetric.toWithMetric g_R ∘ γ) (Icc u v))
    (hfc : ∀ k, IsC0FutureCausalCurveOn τ_or (γ_seq k) u v)
    (hk_maps : ∀ᶠ k in atTop, MapsTo (γ_seq k) (Icc u v) U)
    (htend : ∀ t ∈ Icc u v, Tendsto (fun k ↦ γ_seq k t) atTop (𝓝 (γ t))) :
    IntegrableOn (fun t ↦ Real.sqrt (-g (γ t) (TauCeti.Manifold.curveVelocity I γ t)
      (TauCeti.Manifold.curveVelocity I γ t))) (Ioc u v) volume ∧
    ∀ᶠ k in atTop,
      c0LorentzianLength g (γ_seq k) u v ≤ c0LorentzianLength g γ u v + ε₀ * (v - u) + ε := by
  let _ : MetricSpace (WithMetric g_R) :=
    TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  have hγ_loc : TauCeti.Manifold.IsLocalLipschitzCurveOn I γ (Icc u v) :=
    TauCeti.Manifold.IsLocalLipschitzCurveOn.of_lipschitzOnWith_withMetric g_R hγ_lip
  obtain ⟨hae_norm, hint_γ_Ioc⟩ :=
    ae_deriv_norm_le_and_integrableOn_sqrt_neg_metric_of_chart_bound g_R hU_src hMg
      (fun y hy wv hle ↦ (hupper y hy wv).1 hle) (fun y hy wv ↦ (hupper y hy wv).2.2)
      hγ_maps hγ_lip
  refine ⟨hint_γ_Ioc, ?_⟩
  let φ : ℝ → E := extChartAt I x₀ ∘ γ
  let gE : E →L[ℝ] E →L[ℝ] ℝ := g x₀
  let T₀ : E := τ_or x₀
  let a₀ : ℝ := -gE T₀ T₀
  let α_op : E →L[ℝ] ℝ := a₀⁻¹ • (-(gE T₀))
  let P_op : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - α_op.smulRight T₀
  let s_fn : E → ℝ := c0ChartConeApprox τ_or x₀ δ
  have hs_cont : Continuous s_fn := continuous_c0ChartConeApprox τ_or x₀ δ
  have hs_map : ∀ w : E,
      Real.sqrt (max (((1 + δ) * Real.sqrt a₀ * α_op w) ^ 2 - gE (P_op w) (P_op w)) 0) =
        s_fn w := fun w ↦ by
    have hα : (-g x₀ T₀ w) / a₀ = α_op w := by
      change (-gE T₀ w) / a₀ = (a₀⁻¹ * -(gE T₀ w)); ring
    have hP : w - ((-g x₀ T₀ w) / a₀) • T₀ = P_op w := by
      simp only [P_op, sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, hα]
    dsimp only [s_fn, c0ChartConeApprox]
    rw [← hP, ← hα]; rfl
  have hAC := isLocalLipschitzCurveOn_absolutelyContinuousOnInterval_extChartAt huv.le Subset.rfl
    hγ_loc (hγ_maps.mono_right hU_src)
  have hint_deriv := hAC.intervalIntegrable_deriv_of_finiteDimensional
  have hint_Ioc := (intervalIntegrable_iff_integrableOn_Ioc_of_le huv.le).mp hint_deriv
  have h_s_upper : ∫ r in u..v, s_fn (deriv φ r) ≤ c0LorentzianLength g γ u v + ε₀ * (v - u) := by
    have hae_diff : ∀ᵐ r ∂(volume.restrict (Ioo u v)), MDifferentiableAt 𝓘(ℝ, ℝ) I γ r :=
      ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hγ_loc.ae_mdifferentiableAt_Icc
    have hae_le : ∀ᵐ r ∂(volume.restrict (Ioc u v)),
        s_fn (deriv φ r) ≤ Real.sqrt (-g (γ r) (TauCeti.Manifold.curveVelocity I γ r)
          (TauCeti.Manifold.curveVelocity I γ r)) + ε₀ := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      filter_upwards [hae_diff,
        ae_mono (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl) hae_norm,
        ae_restrict_mem measurableSet_Ioo] with r hmd hnorm hr_oo
      have hr_icc : r ∈ Icc u v := Ioo_subset_Icc_self hr_oo
      have hd := TauCeti.Manifold.hasDerivAt_comp_curve
        (mdifferentiableAt_extChartAt (hU_src (hγ_maps hr_icc)))
        (TauCeti.Manifold.hasMFDerivAt_curveVelocity hmd)
      have hup := (hupper (γ r) (hγ_maps hr_icc) (TauCeti.Manifold.curveVelocity I γ r)).2.1
      set w : E := mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (γ r)
        (TauCeti.Manifold.curveVelocity I γ r)
      have h_err : (ε₀ / (C₀ + 1)) * ‖w‖ ≤ ε₀ := by
        rw [show w = deriv φ r from hd.deriv.symm]
        calc (ε₀ / (C₀ + 1)) * ‖deriv φ r‖ ≤ (ε₀ / (C₀ + 1)) * C₀ :=
              mul_le_mul_of_nonneg_left hnorm (by positivity)
          _ ≤ (ε₀ / (C₀ + 1)) * (C₀ + 1) := by gcongr; linarith
          _ = ε₀ := by field_simp [(by positivity : C₀ + 1 ≠ 0)]
      have h_eq : s_fn (deriv φ r) =
          Real.sqrt (max (((1 + δ) * Real.sqrt a₀ * ((-g x₀ T₀ w) / a₀)) ^ 2 -
            g x₀ (w - ((-g x₀ T₀ w) / a₀) • T₀) (w - ((-g x₀ T₀ w) / a₀) • T₀)) 0) := by
        dsimp only [s_fn, c0ChartConeApprox]; rw [hd.deriv]; rfl
      exact (h_eq.symm ▸ hup).trans (by linarith only [h_err])
    have hint_s : IntegrableOn (fun r ↦ s_fn (deriv φ r)) (Ioc u v) :=
      integrableOn_c0ChartConeApprox_comp hg τ_or x₀ δ u v hint_Ioc
    rw [intervalIntegral.integral_of_le huv.le, c0LorentzianLength_def,
      intervalIntegral.integral_of_le huv.le]
    calc ∫ r in Ioc u v, s_fn (deriv φ r)
        ≤ ∫ r in Ioc u v,
            (Real.sqrt (-g (γ r) (TauCeti.Manifold.curveVelocity I γ r)
              (TauCeti.Manifold.curveVelocity I γ r)) + ε₀) :=
          setIntegral_mono_ae_restrict hint_s
            (hint_γ_Ioc.add (integrableOn_const (hs := by simp))) hae_le
      _ = (∫ r in Ioc u v, Real.sqrt (-g (γ r) (TauCeti.Manifold.curveVelocity I γ r)
            (TauCeti.Manifold.curveVelocity I γ r))) + ε₀ * (v - u) := by
          rw [integral_add hint_γ_Ioc (integrableOn_const (hs := by simp)), setIntegral_const,
            Real.volume_real_Ioc_of_le huv.le, smul_eq_mul]; ring
  obtain ⟨m, t, _, ht0, htm, ht_step, ht_icc, h_sum_γ⟩ :=
    c0Chart_riemann_sum_approx_le hg τ_or x₀ huv hC₀ hε hU_src hγ_maps hγ_loc hae_norm hint_deriv
  have hsum_tend : Tendsto
      (fun k ↦ ∑ j ∈ Finset.range m,
        s_fn ((extChartAt I x₀ ∘ γ_seq k) (t (j + 1)) - (extChartAt I x₀ ∘ γ_seq k) (t j)))
      atTop (𝓝 (∑ j ∈ Finset.range m, s_fn (φ (t (j + 1)) - φ (t j)))) := by
    have hj_tend : ∀ j ∈ Finset.range m, Tendsto (fun k ↦
        s_fn ((extChartAt I x₀ ∘ γ_seq k) (t (j + 1)) - (extChartAt I x₀ ∘ γ_seq k) (t j)))
        atTop (𝓝 (s_fn (φ (t (j + 1)) - φ (t j)))) := fun j hj ↦ by
      have hj_lt : j < m := Finset.mem_range.mp hj
      have hpt : ∀ r ∈ Icc u v, Tendsto (fun k ↦ (extChartAt I x₀ ∘ γ_seq k) r) atTop (𝓝 (φ r)) :=
        fun r hr ↦ ((continuousOn_extChartAt x₀).continuousAt
          ((isOpen_extChartAt_source (I := I) x₀).mem_nhds
            (by rw [extChartAt_source]; exact hU_src (hγ_maps hr)))).tendsto.comp (htend r hr)
      exact hs_cont.continuousAt.tendsto.comp
        ((hpt (t (j + 1)) (ht_icc (j + 1) hj_lt)).sub (hpt (t j) (ht_icc j hj_lt.le)))
    have hsum_gen : ∀ s : Finset ℕ,
        (∀ j ∈ s, Tendsto (fun k ↦
          s_fn ((extChartAt I x₀ ∘ γ_seq k) (t (j + 1)) - (extChartAt I x₀ ∘ γ_seq k) (t j)))
          atTop (𝓝 (s_fn (φ (t (j + 1)) - φ (t j))))) →
        Tendsto (fun k ↦ ∑ j ∈ s,
          s_fn ((extChartAt I x₀ ∘ γ_seq k) (t (j + 1)) - (extChartAt I x₀ ∘ γ_seq k) (t j)))
          atTop (𝓝 (∑ j ∈ s, s_fn (φ (t (j + 1)) - φ (t j)))) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        simp only [Finset.sum_insert ha]
        exact (hs a (Finset.mem_insert_self a s)).add
          (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
    exact hsum_gen (Finset.range m) hj_tend
  have hev_sum : ∀ᶠ k in atTop,
      ∑ j ∈ Finset.range m,
        s_fn ((extChartAt I x₀ ∘ γ_seq k) (t (j + 1)) - (extChartAt I x₀ ∘ γ_seq k) (t j)) ≤
      (∑ j ∈ Finset.range m, s_fn (φ (t (j + 1)) - φ (t j))) + ε / 2 :=
    hsum_tend.eventually (Iio_mem_nhds (by linarith)) |>.mono fun _ h ↦ h.le
  filter_upwards [hk_maps, hev_sum] with k hk_map hk_sum
  have hk_step : ∀ j ∈ Finset.range m,
      c0LorentzianLength g (γ_seq k) (t j) (t (j + 1)) ≤
        s_fn ((extChartAt I x₀ ∘ γ_seq k) (t (j + 1)) - (extChartAt I x₀ ∘ γ_seq k) (t j)) :=
    fun j hj ↦ by
      have hj_lt : j < m := Finset.mem_range.mp hj
      have hj_icc : Icc (t j) (t (j + 1)) ⊆ Icc u v :=
        Icc_subset_Icc (ht_icc j hj_lt.le).1 (ht_icc (j + 1) hj_lt).2
      have hk_fc_j : IsC0FutureCausalCurveOn τ_or (γ_seq k) (t j) (t (j + 1)) :=
        (hfc k).mono (ht_icc j hj_lt.le).1 (ht_step j) (ht_icc (j + 1) hj_lt).2
      have hk_maps_j : MapsTo (γ_seq k) (Icc (t j) (t (j + 1))) U := hk_map.mono_left hj_icc
      have h_pt_int : c0LorentzianLength g (γ_seq k) (t j) (t (j + 1)) ≤
          ∫ r in t j..t (j + 1), s_fn (deriv (extChartAt I x₀ ∘ γ_seq k) r) := by
        have hint_lhs := intervalIntegrable_sqrt_neg_metric_curveVelocity hk_fc_j
        have hAC_k := isLocalLipschitzCurveOn_absolutelyContinuousOnInterval_extChartAt
          (ht_step j).le Subset.rfl hk_fc_j.isLocalLipschitzCurveOn (hk_maps_j.mono_right hU_src)
        have hint_dk :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (ht_step j).le).mp
            hAC_k.intervalIntegrable_deriv_of_finiteDimensional
        have hint_rhs : IntervalIntegrable
            (fun r ↦ s_fn (deriv (extChartAt I x₀ ∘ γ_seq k) r)) volume (t j) (t (j + 1)) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (ht_step j).le).mpr
            (integrableOn_c0ChartConeApprox_comp hg τ_or x₀ δ (t j) (t (j + 1)) hint_dk)
        rw [c0LorentzianLength_def, intervalIntegral.integral_of_le (ht_step j).le,
          intervalIntegral.integral_of_le (ht_step j).le]
        refine setIntegral_mono_ae_restrict
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (ht_step j).le).mp hint_lhs)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (ht_step j).le).mp hint_rhs) ?_
        have hsub : Ioc (t j) (t (j + 1)) ⊆ Icc (t j) (t (j + 1)) := Ioc_subset_Icc_self
        filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl)
            ((isC0FutureCausalCurveOn_iff τ_or (γ_seq k) (t j) (t (j + 1))).mp hk_fc_j).2.2,
          ae_restrict_mem measurableSet_Ioc] with r ⟨hmd, hfc_r⟩ hr
        have hd := TauCeti.Manifold.hasDerivAt_comp_curve
          (mdifferentiableAt_extChartAt (hU_src (hk_maps_j (hsub hr))))
          (TauCeti.Manifold.hasMFDerivAt_curveVelocity hmd)
        have h_cr := (hcone (γ_seq k r) (hk_maps_j (hsub hr))
          (TauCeti.Manifold.curveVelocity I (γ_seq k) r) hfc_r).2.2
        set w : E := mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (γ_seq k r)
          (TauCeti.Manifold.curveVelocity I (γ_seq k) r)
        have hs_w : s_fn (deriv (extChartAt I x₀ ∘ γ_seq k) r) =
            Real.sqrt (max (((1 + δ) * Real.sqrt a₀ * ((-g x₀ T₀ w) / a₀)) ^ 2 -
              g x₀ (w - ((-g x₀ T₀ w) / a₀) • T₀) (w - ((-g x₀ T₀ w) / a₀) • T₀)) 0) := by
          dsimp only [s_fn, c0ChartConeApprox]; rw [hd.deriv]; rfl
        exact h_cr.trans_eq hs_w.symm
      have h_rev := c0_reverse_minkowski_integral_bound hg τ_or (ht_step j).le hδ hU_src
        (fun y hy wv hv ↦ ⟨(hcone y hy wv hv).1, (hcone y hy wv hv).2.1⟩) hk_fc_j hk_maps_j
      have h_rev' : ∫ r in t j..t (j + 1), s_fn (deriv (extChartAt I x₀ ∘ γ_seq k) r) ≤
          s_fn ((extChartAt I x₀ ∘ γ_seq k) (t (j + 1)) -
            (extChartAt I x₀ ∘ γ_seq k) (t j)) := by
        simp_rw [← hs_map]
        exact h_rev
      exact h_pt_int.trans h_rev'
  have hlen_sum : c0LorentzianLength g (γ_seq k) u v =
      ∑ j ∈ Finset.range m, c0LorentzianLength g (γ_seq k) (t j) (t (j + 1)) := by
    have hint_k := intervalIntegrable_sqrt_neg_metric_curveVelocity (hfc k)
    simp_rw [c0LorentzianLength_def]
    rw [← ht0, ← htm]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun j hj ↦
      hint_k.mono_set (uIcc_of_le (ht_step j).le ▸ uIcc_of_le huv.le ▸
        Icc_subset_Icc (ht_icc j (Nat.le_of_lt hj)).1 (ht_icc (j + 1) hj).2)).symm
  calc c0LorentzianLength g (γ_seq k) u v
      ≤ ∑ j ∈ Finset.range m,
          s_fn ((extChartAt I x₀ ∘ γ_seq k) (t (j + 1)) - (extChartAt I x₀ ∘ γ_seq k) (t j)) :=
        hlen_sum ▸ Finset.sum_le_sum hk_step
    _ ≤ (∑ j ∈ Finset.range m, s_fn (φ (t (j + 1)) - φ (t j))) + ε / 2 := hk_sum
    _ ≤ (∫ r in u..v, s_fn (deriv φ r)) + ε / 2 + ε / 2 := by linarith only [h_sum_γ]
    _ ≤ (c0LorentzianLength g γ u v + ε₀ * (v - u)) + ε / 2 + ε / 2 := by linarith [h_s_upper]
    _ = c0LorentzianLength g γ u v + ε₀ * (v - u) + ε := by ring

/-- **Upper semicontinuity of Lorentzian arc length** (`c0LorentzianLength`) along sequences of
future-pointing causal curves `γ_seq k` that are uniformly `C`-Lipschitz into `WithMetric g_R` and
converge uniformly on `[a, b]` to `γ`. -/
theorem c0LorentzianLength_upperSemicontinuous_of_tendstoUniformlyOn [FiniteDimensional ℝ E]
    [T2Space M] [PreconnectedSpace M] [I.Boundaryless]
    {g : ContinuousNondegenerateMetric I M} (hg : g.IsLorentzian) (τ_or : C1TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {a b : ℝ} {C : ℝ≥0} {γ : ℝ → M} {γ_seq : ℕ → ℝ → M}
    (hfc : ∀ k, IsC0FutureCausalCurveOn τ_or (γ_seq k) a b)
    (hk_lip : ∀ k,
      let _ : MetricSpace (WithMetric g_R) :=
        TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      LipschitzOnWith C (WithMetric.toWithMetric g_R ∘ γ_seq k) (Icc a b))
    (hunif :
      let _ : MetricSpace (WithMetric g_R) :=
        TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ γ_seq k)
        (WithMetric.toWithMetric g_R ∘ γ) atTop (Icc a b))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, c0LorentzianLength g (γ_seq k) a b ≤ c0LorentzianLength g γ a b + ε := by
  let _ : MetricSpace (WithMetric g_R) :=
    TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  have hab : a < b := (hfc 0).lt
  let ε₀ : ℝ := ε / (2 * (b - a))
  have hε₀ : 0 < ε₀ := div_pos hε (mul_pos zero_lt_two (sub_pos.mpr hab))
  have hγ_lip : LipschitzOnWith C (WithMetric.toWithMetric g_R ∘ γ) (Icc a b) :=
    fun t₁ ht₁ t₂ ht₂ ↦ by
      rw [edist_dist, edist_dist, ENNReal.coe_nnreal_eq,
        ← ENNReal.ofReal_mul C.coe_nonneg,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg dist_nonneg)]
      refine le_of_tendsto (Filter.Tendsto.dist (hunif.tendsto_at ht₁) (hunif.tendsto_at ht₂))
        (Eventually.of_forall fun k ↦ ?_)
      have hk := hk_lip k ht₁ ht₂
      rwa [edist_dist, edist_dist, ENNReal.coe_nnreal_eq,
        ← ENNReal.ofReal_mul C.coe_nonneg,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg dist_nonneg)] at hk
  have htend_M : ∀ t ∈ Icc a b, Tendsto (fun k ↦ γ_seq k t) atTop (𝓝 (γ t)) := fun t ht ↦
    ((WithMetric.continuous_ofWithMetric (g := g_R)).tendsto _).comp (hunif.tendsto_at ht)
  have hloc : ∀ t ∈ Icc a b, ∃ (U : Set M) (δ C₀ M_g r : ℝ),
      IsOpen U ∧ γ t ∈ U ∧ U ⊆ (chartAt H (γ t)).source ∧ 0 < δ ∧ 0 < C₀ ∧ 0 ≤ M_g ∧ 0 < r ∧
      Metric.ball (WithMetric.toWithMetric g_R (γ t)) (2 * r) ⊆ WithMetric.ofWithMetric ⁻¹' U ∧
      (∀ y ∈ U, ∀ wv : TangentSpace I y, IsC0FutureCausalVector τ_or y wv →
        let w : E := mfderiv I 𝓘(ℝ, E) (extChartAt I (γ t)) y wv
        let T₀ : E := τ_or (γ t)
        let a₀ : ℝ := -g (γ t) T₀ T₀
        let α : ℝ := (-g (γ t) T₀ w) / a₀
        let P : E := w - α • T₀
        0 ≤ -g (γ t) T₀ w ∧
        Real.sqrt (g (γ t) P P) ≤ (1 + δ) * Real.sqrt a₀ * α ∧
        Real.sqrt (-g y wv wv) ≤
          Real.sqrt (max (((1 + δ) * Real.sqrt a₀ * α) ^ 2 - g (γ t) P P) 0)) ∧
      (∀ y ∈ U, ∀ wv : TangentSpace I y,
        let w : E := mfderiv I 𝓘(ℝ, E) (extChartAt I (γ t)) y wv
        let T₀ : E := τ_or (γ t)
        let a₀ : ℝ := -g (γ t) T₀ T₀
        let α : ℝ := (-g (γ t) T₀ w) / a₀
        let P : E := w - α • T₀
        (Real.sqrt (g_R.inner y wv wv) ≤ C → ‖w‖ ≤ C₀) ∧
        Real.sqrt (max (((1 + δ) * Real.sqrt a₀ * α) ^ 2 - g (γ t) P P) 0) ≤
          Real.sqrt (-g y wv wv) + (ε₀ / (C₀ + 1)) * ‖w‖ ∧
        |g y wv wv| ≤ M_g * ‖w‖ ^ 2) := fun t _ ↦ by
    obtain ⟨U, δ, C₀, M_g, hU_open, ht_U, hU_src, hδ, hC₀, hMg, hcone, hupper⟩ :=
      exists_c0Chart_length_upper_bounds hg τ_or g_R (γ t) C hε₀
    have hpre_open : IsOpen (WithMetric.ofWithMetric ⁻¹' U) :=
      hU_open.preimage (WithMetric.continuous_ofWithMetric (g := g_R))
    obtain ⟨R, hR_pos, hR_ball⟩ :=
      Metric.isOpen_iff.mp hpre_open (WithMetric.toWithMetric g_R (γ t)) (by simpa using ht_U)
    refine ⟨U, δ, C₀, M_g, R / 2, hU_open, ht_U, hU_src, hδ, hC₀, hMg, half_pos hR_pos,
      by simpa only [mul_div_cancel₀ R (two_ne_zero (α := ℝ))] using hR_ball, hcone, hupper⟩
  choose U_t δ_t C₀_t M_g_t r_t hU_open hU_mem hU_src hδ_pos hC₀_pos hMg_nn hr_pos hball
    hcone_t hupper_t using fun t : ↥(Icc a b) ↦ hloc t.1 t.2
  let rad : ↥(Icc a b) → ℝ := fun t ↦ r_t t / (2 * ((C : ℝ) + 1))
  have hrad_pos : ∀ t : ↥(Icc a b), 0 < rad t := fun t ↦ by
    dsimp only [rad]; have := hr_pos t; positivity
  obtain ⟨S, hS_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : ↥(Icc a b) ↦ Metric.ball t.1 (rad t)) (fun _ ↦ Metric.isOpen_ball)
    fun t ht ↦ mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hrad_pos ⟨t, ht⟩)⟩
  have hS_ne : S.Nonempty := by
    obtain ⟨t, htS, _⟩ := mem_iUnion₂.mp (hS_cov (left_mem_Icc.mpr hab.le))
    exact ⟨t, htS⟩
  let s_min : ℝ := S.inf' hS_ne rad
  let r_min : ℝ := S.inf' hS_ne r_t
  have hs_min_pos : 0 < s_min := (Finset.lt_inf'_iff hS_ne).mpr fun t _ ↦ hrad_pos t
  have hr_min_pos : 0 < r_min := (Finset.lt_inf'_iff hS_ne).mpr fun t _ ↦ hr_pos t
  obtain ⟨m_nat, hm_nat⟩ := exists_nat_gt ((b - a) / s_min)
  let m : ℕ := m_nat + 1
  have hm_pos : (0 : ℝ) < m := by positivity
  let h : ℝ := (b - a) / m
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) hm_pos
  have hh_lt : h < s_min := (div_lt_iff₀ hm_pos).mpr <| by
    rw [mul_comm]
    exact ((div_lt_iff₀ hs_min_pos).mp hm_nat).trans_le
      (by gcongr; exact_mod_cast Nat.le_succ m_nat)
  let u : ℕ → ℝ := fun j ↦ a + (j : ℝ) * h
  have hu0 : u 0 = a := by simp [u]
  have hum : u m = b := by dsimp only [u, h]; field_simp [hm_pos.ne']; ring
  have hu_step : ∀ j : ℕ, u j < u (j + 1) := fun j ↦ by dsimp only [u]; push_cast; linarith
  have hu_icc : ∀ j : ℕ, j ≤ m → u j ∈ Icc a b := fun j hj ↦ by
    have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
    have hum' : a + (m : ℝ) * h = b := hum
    exact ⟨by dsimp only [u]; nlinarith [Nat.cast_nonneg (α := ℝ) j],
      by dsimp only [u]; nlinarith [hh_pos.le, hj', hum']⟩
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp hunif r_min hr_min_pos)
  have hsub : ∀ j ∈ Finset.range m,
      IntegrableOn (fun s ↦ Real.sqrt (-g (γ s) (TauCeti.Manifold.curveVelocity I γ s)
        (TauCeti.Manifold.curveVelocity I γ s))) (Ioc (u j) (u (j + 1))) volume ∧
      ∀ᶠ k in atTop,
        c0LorentzianLength g (γ_seq k) (u j) (u (j + 1)) ≤
          c0LorentzianLength g γ (u j) (u (j + 1)) + ε₀ * (u (j + 1) - u j) + ε / (2 * m) := by
    intro j hj
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hj_icc : Icc (u j) (u (j + 1)) ⊆ Icc a b :=
      Icc_subset_Icc (hu_icc j hj_lt.le).1 (hu_icc (j + 1) hj_lt).2
    obtain ⟨t₀, ht₀S, huj_ball⟩ := mem_iUnion₂.mp (hS_cov (hu_icc j hj_lt.le))
    have hγ_dist : ∀ s ∈ Icc (u j) (u (j + 1)),
        dist (WithMetric.toWithMetric g_R (γ s)) (WithMetric.toWithMetric g_R (γ t₀.1)) <
          r_t t₀ := fun s hs ↦ by
      have hs_ab : s ∈ Icc a b := hj_icc hs
      have hst_dist : dist s t₀.1 < r_t t₀ / ((C : ℝ) + 1) := by
        have hdiff_u : u (j + 1) - u j = h := by dsimp only [u]; push_cast; ring
        have hsu : |s - u j| ≤ h := abs_le.mpr
          ⟨by linarith [hs.1], by linarith [hs.2, hdiff_u]⟩
        have hut : |u j - t₀.1| < rad t₀ := by simpa [Metric.mem_ball, Real.dist_eq] using huj_ball
        have hs_min_le : s_min ≤ rad t₀ := Finset.inf'_le rad ht₀S
        rw [Real.dist_eq]
        calc |s - t₀.1| ≤ |s - u j| + |u j - t₀.1| := abs_sub_le s (u j) t₀.1
          _ < h + rad t₀ := by linarith
          _ < s_min + rad t₀ := by linarith [hh_lt]
          _ ≤ 2 * rad t₀ := by linarith [hs_min_le]
          _ = r_t t₀ / ((C : ℝ) + 1) := by
              dsimp only [rad]; field_simp [(by positivity : (C : ℝ) + 1 ≠ 0)]
      have hlip_dist : dist (WithMetric.toWithMetric g_R (γ s))
          (WithMetric.toWithMetric g_R (γ t₀.1)) ≤ (C : ℝ) * dist s t₀.1 := by
        have h1 := hγ_lip hs_ab t₀.2
        rwa [edist_dist, edist_dist, ENNReal.coe_nnreal_eq,
          ← ENNReal.ofReal_mul C.coe_nonneg,
          ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg dist_nonneg)] at h1
      calc dist (WithMetric.toWithMetric g_R (γ s)) (WithMetric.toWithMetric g_R (γ t₀.1))
          ≤ (C : ℝ) * dist s t₀.1 := hlip_dist
        _ ≤ (C : ℝ) * (r_t t₀ / ((C : ℝ) + 1)) := mul_le_mul_of_nonneg_left hst_dist.le C.coe_nonneg
        _ < ((C : ℝ) + 1) * (r_t t₀ / ((C : ℝ) + 1)) := by
            gcongr
            · exact div_pos (hr_pos t₀) (by positivity)
            · linarith
        _ = r_t t₀ := by field_simp [(by positivity : (C : ℝ) + 1 ≠ 0)]
    have hγ_maps : MapsTo γ (Icc (u j) (u (j + 1))) (U_t t₀) := fun s hs ↦
      hball t₀ (Metric.mem_ball.mpr ((hγ_dist s hs).trans (lt_two_mul_self (hr_pos t₀))))
    have hk_maps : ∀ᶠ k in atTop, MapsTo (γ_seq k) (Icc (u j) (u (j + 1))) (U_t t₀) :=
      eventually_atTop.mpr ⟨K₀, fun k hk s hs ↦ by
        have hk_dist : dist (WithMetric.toWithMetric g_R (γ_seq k s))
            (WithMetric.toWithMetric g_R (γ s)) < r_min := by
          rw [dist_comm]; exact hK₀ k hk s (hj_icc hs)
        have hr_le : r_min ≤ r_t t₀ := Finset.inf'_le r_t ht₀S
        have htri : dist (WithMetric.toWithMetric g_R (γ_seq k s))
            (WithMetric.toWithMetric g_R (γ t₀.1)) < 2 * r_t t₀ :=
          (dist_triangle _ (WithMetric.toWithMetric g_R (γ s)) _).trans_lt
            (by linarith [hγ_dist s hs])
        exact hball t₀ (Metric.mem_ball.mpr htri)⟩
    exact exists_c0Chart_subinterval_usc hg τ_or g_R (hu_step j) (hδ_pos t₀) (hC₀_pos t₀)
      (hMg_nn t₀) hε₀ (by positivity : 0 < ε / (2 * m)) (hU_src t₀) (hcone_t t₀) (hupper_t t₀)
      hγ_maps (hγ_lip.mono hj_icc) (fun k ↦ (hfc k).mono (hu_icc j hj_lt.le).1 (hu_step j)
        (hu_icc (j + 1) hj_lt).2) hk_maps fun s hs ↦ htend_M s (hj_icc hs)
  have hint_γ_sum : c0LorentzianLength g γ a b =
      ∑ j ∈ Finset.range m, c0LorentzianLength g γ (u j) (u (j + 1)) := by
    simp_rw [c0LorentzianLength_def]
    rw [← hu0, ← hum]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun j hj ↦
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (hu_step j).le).mpr
        (hsub j (Finset.mem_range.mpr hj)).1).symm
  have hev_all : ∀ᶠ k in atTop, ∀ j ∈ Finset.range m,
      c0LorentzianLength g (γ_seq k) (u j) (u (j + 1)) ≤
        c0LorentzianLength g γ (u j) (u (j + 1)) + ε₀ * (u (j + 1) - u j) + ε / (2 * m) :=
    (Filter.eventually_all_finset (Finset.range m)).mpr fun j hj ↦ (hsub j hj).2
  filter_upwards [hev_all] with k hk
  have hlen_k_sum : c0LorentzianLength g (γ_seq k) a b =
      ∑ j ∈ Finset.range m, c0LorentzianLength g (γ_seq k) (u j) (u (j + 1)) := by
    have hint_k := intervalIntegrable_sqrt_neg_metric_curveVelocity (hfc k)
    simp_rw [c0LorentzianLength_def]
    rw [← hu0, ← hum]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun j hj ↦
      hint_k.mono_set (uIcc_of_le (hu_step j).le ▸ uIcc_of_le hab.le ▸
        Icc_subset_Icc (hu_icc j (Nat.le_of_lt hj)).1 (hu_icc (j + 1) hj).2)).symm
  have hsum_diff : ∑ j ∈ Finset.range m, (u (j + 1) - u j) = b - a := by
    rw [Finset.sum_range_sub u m, hum, hu0]
  calc c0LorentzianLength g (γ_seq k) a b
      = ∑ j ∈ Finset.range m, c0LorentzianLength g (γ_seq k) (u j) (u (j + 1)) := hlen_k_sum
    _ ≤ ∑ j ∈ Finset.range m,
          (c0LorentzianLength g γ (u j) (u (j + 1)) + ε₀ * (u (j + 1) - u j) + ε / (2 * m)) :=
        Finset.sum_le_sum hk
    _ = (∑ j ∈ Finset.range m, c0LorentzianLength g γ (u j) (u (j + 1))) +
          ε₀ * (∑ j ∈ Finset.range m, (u (j + 1) - u j)) + (m : ℝ) * (ε / (2 * m)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.mul_sum]
    _ = c0LorentzianLength g γ a b + ε := by
        rw [← hint_γ_sum, hsum_diff]
        dsimp only [ε₀]
        field_simp [(sub_pos.mpr hab).ne', hm_pos.ne']
        ring

/-- **Limsup form of upper semicontinuity of Lorentzian arc length** along uniformly convergent
sequences of uniformly Riemannian-Lipschitz future-pointing causal curves. -/
theorem limsup_c0LorentzianLength_le_of_tendstoUniformlyOn [FiniteDimensional ℝ E]
    [T2Space M] [PreconnectedSpace M] [I.Boundaryless]
    {g : ContinuousNondegenerateMetric I M} (hg : g.IsLorentzian) (τ_or : C1TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {a b : ℝ} {C : ℝ≥0} {γ : ℝ → M} {γ_seq : ℕ → ℝ → M}
    (hfc : ∀ k, IsC0FutureCausalCurveOn τ_or (γ_seq k) a b)
    (hk_lip : ∀ k,
      let _ : MetricSpace (WithMetric g_R) :=
        TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      LipschitzOnWith C (WithMetric.toWithMetric g_R ∘ γ_seq k) (Icc a b))
    (hunif :
      let _ : MetricSpace (WithMetric g_R) :=
        TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ γ_seq k)
        (WithMetric.toWithMetric g_R ∘ γ) atTop (Icc a b)) :
    Filter.limsup (fun k ↦ c0LorentzianLength g (γ_seq k) a b) atTop ≤
      c0LorentzianLength g γ a b := by
  have h_cob : IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ c0LorentzianLength g (γ_seq k) a b) :=
    isCoboundedUnder_le_of_eventually_le atTop
      (Eventually.of_forall fun k ↦ c0LorentzianLength_nonneg g (γ_seq k) (hfc k).lt.le)
  refine le_of_forall_pos_le_add fun ε hε ↦ Filter.limsup_le_of_le h_cob ?_
  exact c0LorentzianLength_upperSemicontinuous_of_tendstoUniformlyOn hg τ_or g_R hfc hk_lip hunif hε

end UpperSemicontinuity

end Lorentzian

end
