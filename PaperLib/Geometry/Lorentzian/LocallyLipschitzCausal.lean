module

public import PaperLib.Geometry.Lorentzian.ContinuousCausal

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Locally Lipschitz Metrics and the Push-Up Lemma

This module develops locally Lipschitz continuous (`C^0`) Lorentzian metrics and the locally
Lipschitz push-up lemma on smooth manifolds, following P. T. Chruściel and J. D. E. Grant
(*On Lorentzian causality with continuous metrics*, Class. Quantum Grav. 29 (2012), 145001):

* Locally Lipschitz continuous metrics (`IsLocallyLipschitzOn`, `IsLocallyLipschitz`) and `C¹`
  regularity (`isLocallyLipschitzOn_of_contMDiffOn`, `isLocallyLipschitz_ofSmooth`).
* The locally Lipschitz push-up lemma
  (`mem_c0TimelikeFuture_of_causalCurve_in_open_of_isLocallyLipschitzOn`,
  `mem_c0TimelikePast_of_causalCurve_in_open_of_isLocallyLipschitzOn`) via elementary chart
  perturbations.
* Consequences: `I⁺ ∘ J⁺ ⊆ I⁺`, `J⁺ ∘ I⁺ ⊆ I⁺`, `J⁺ ⊆ closure I⁺`, and `I⁺_{a.e.} = I⁺`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold NNReal

namespace Lorentzian

section LocallyLipschitzMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace ContinuousNondegenerateMetric

/-! ### 1. Locally Lipschitz Continuous Metrics -/

/-- A continuous nondegenerate metric `g` is **locally Lipschitz on `U`** if around each
`x₀ ∈ U` there is a relative neighborhood `W ∈ 𝓝[U] x₀` inside `(extChartAt I x₀).source`
on which the chart-trivialized bilinear form of `g` is Lipschitz with respect to
`extChartAt I x₀`. -/
def IsLocallyLipschitzOn (g : ContinuousNondegenerateMetric I M) (U : Set M) : Prop :=
  ∀ x₀ ∈ U, ∃ W ∈ 𝓝[U] x₀, ∃ L : ℝ≥0, W ⊆ (extChartAt I x₀).source ∧
    ∀ x ∈ W, ∀ y ∈ W,
      edist ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x₀ ⟨x, g x⟩).2)
        ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
          (fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x₀ ⟨y, g y⟩).2) ≤
        L * edist (extChartAt I x₀ x) (extChartAt I x₀ y)

/-- A continuous nondegenerate metric `g` is **locally Lipschitz** if it is locally Lipschitz on
`Set.univ`. -/
def IsLocallyLipschitz (g : ContinuousNondegenerateMetric I M) : Prop :=
  g.IsLocallyLipschitzOn Set.univ

theorem isLocallyLipschitzOn_def (g : ContinuousNondegenerateMetric I M) (U : Set M) :
    g.IsLocallyLipschitzOn U ↔
      ∀ x₀ ∈ U, ∃ W ∈ 𝓝[U] x₀, ∃ L : ℝ≥0, W ⊆ (extChartAt I x₀).source ∧
        ∀ x ∈ W, ∀ y ∈ W,
          edist ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
            (fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x₀ ⟨x, g x⟩).2)
            ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
              (fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x₀ ⟨y, g y⟩).2) ≤
            L * edist (extChartAt I x₀ x) (extChartAt I x₀ y) := Iff.rfl

@[simp, grind =]
theorem isLocallyLipschitzOn_iff (g : ContinuousNondegenerateMetric I M) (U : Set M) :
    g.IsLocallyLipschitzOn U ↔
      ∀ x₀ ∈ U, ∃ W ∈ 𝓝[U] x₀, ∃ L : ℝ≥0, W ⊆ (extChartAt I x₀).source ∧
        ∀ x ∈ W, ∀ y ∈ W,
          edist ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
            (fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x₀ ⟨x, g x⟩).2)
            ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
              (fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x₀ ⟨y, g y⟩).2) ≤
            L * edist (extChartAt I x₀ x) (extChartAt I x₀ y) := Iff.rfl

theorem isLocallyLipschitz_def (g : ContinuousNondegenerateMetric I M) :
    g.IsLocallyLipschitz ↔ g.IsLocallyLipschitzOn Set.univ := Iff.rfl

@[simp, grind =]
theorem isLocallyLipschitz_iff (g : ContinuousNondegenerateMetric I M) :
    g.IsLocallyLipschitz ↔ g.IsLocallyLipschitzOn Set.univ := Iff.rfl

theorem IsLocallyLipschitzOn.mono {g : ContinuousNondegenerateMetric I M} {U V : Set M}
    (hg : g.IsLocallyLipschitzOn V) (hUV : U ⊆ V) : g.IsLocallyLipschitzOn U := by
  intro x₀ hx₀
  obtain ⟨W, hW, L, hW_sub, hW_lip⟩ := hg x₀ (hUV hx₀)
  exact ⟨W, nhdsWithin_mono x₀ hUV hW, L, hW_sub, hW_lip⟩

/-- Any continuous nondegenerate metric that is `C¹` on an open set `U` is locally Lipschitz on
`U`. -/
theorem isLocallyLipschitzOn_of_contMDiffOn [I.Boundaryless]
    {g : ContinuousNondegenerateMetric I M} {U : Set M} (hU : IsOpen U)
    (hg : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g x)) U) :
    g.IsLocallyLipschitzOn U := by
  intro x₀ hx₀
  obtain ⟨φ, hφ_md, hφ_eq⟩ :=
    TauCeti.Manifold.exists_contMDiffAt_apply_eq_apply_symm (hg.contMDiffAt (hU.mem_nhds hx₀))
  rw [← (extChartAt I x₀).left_inv (mem_extChartAt_source x₀)] at hφ_md
  have hφ_cd : ContDiffAt ℝ 1 (φ ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x₀) :=
    contMDiffAt_iff_contDiffAt.mp (hφ_md.comp (extChartAt I x₀ x₀)
      ((contMDiffOn_extChartAt_symm (I := I) x₀).contMDiffAt (extChartAt_target_mem_nhds x₀)))
  obtain ⟨L, V, hV, hV_lip⟩ := hφ_cd.exists_lipschitzOnWith
  refine ⟨(extChartAt I x₀).source ∩ (extChartAt I x₀) ⁻¹' V,
    nhdsWithin_le_nhds (inter_mem (extChartAt_source_mem_nhds x₀)
      ((continuousAt_extChartAt (I := I) x₀).preimage_mem_nhds hV)),
    L, inter_subset_left, fun x hx y hy ↦ ?_⟩
  obtain ⟨-, -, hG_eval⟩ := continuousAt_chartTriv_bilin (fun z ↦ g z) g.continuous x₀
  have htriv : ∀ z ∈ (extChartAt I x₀).source ∩ (extChartAt I x₀) ⁻¹' V,
      (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun w : M ↦ TangentSpace I w →L[ℝ] TangentSpace I w →L[ℝ] ℝ) x₀ ⟨z, g z⟩).2 =
        (φ ∘ (extChartAt I x₀).symm) (extChartAt I x₀ z) := fun z hz ↦ by
    have hz_s : z ∈ (chartAt H x₀).source := extChartAt_source I x₀ ▸ hz.1
    have hz_b : z ∈ (trivializationAt E (fun w : M ↦ TangentSpace I w) x₀).baseSet :=
      TangentBundle.trivializationAt_baseSet (I := I) x₀ ▸ hz_s
    ext u v
    rw [Function.comp_apply, (extChartAt I x₀).left_inv hz.1, hφ_eq z hz_b u v,
      hG_eval z hz_s u v, Trivialization.symmL_apply (R := ℝ) _ hz_b,
      Trivialization.symmL_apply (R := ℝ) _ hz_b]
  rw [htriv x hx, htriv y hy]; exact hV_lip hx.2 hy.2

/-- Every smooth nondegenerate metric induces a locally Lipschitz continuous metric. -/
theorem isLocallyLipschitz_ofSmooth [I.Boundaryless]
    (g₀ : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) :
    (ofSmooth g₀).IsLocallyLipschitz :=
  isLocallyLipschitzOn_of_contMDiffOn isOpen_univ
    ((g₀.contMDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contMDiffOn.congr fun x _ ↦ by
      rw [ofSmooth_apply])

end ContinuousNondegenerateMetric

end LocallyLipschitzMetric

section ChartTrivPrivate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem bilin_norm_apply_le (B : E →L[ℝ] E →L[ℝ] ℝ) (u v : E) :
    |B u v| ≤ ‖B‖ * ‖u‖ * ‖v‖ := by
  simpa only [Real.norm_eq_abs] using
    ((B u).le_opNorm v).trans (mul_le_mul_of_nonneg_right (B.le_opNorm u) (norm_nonneg v))

private theorem bilin_sub_norm_apply_le (B₁ B₂ : E →L[ℝ] E →L[ℝ] ℝ) (u v : E) :
    |B₁ u v - B₂ u v| ≤ ‖B₁ - B₂‖ * ‖u‖ * ‖v‖ := by
  simpa only [sub_apply] using bilin_norm_apply_le (B₁ - B₂) u v

private theorem bilin_sub_apply_sq_le {B₁ B₂ : E →L[ℝ] E →L[ℝ] ℝ} {η : ℝ}
    (hη : ‖B₁ - B₂‖ ≤ η) (w : E) : |B₁ w w - B₂ w w| ≤ η * ‖w‖ ^ 2 :=
  (bilin_sub_norm_apply_le B₁ B₂ w w).trans <| by rw [sq, ← mul_assoc]; gcongr

private def chartBilin (B : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x₀ y : M) : E →L[ℝ] E →L[ℝ] ℝ :=
  (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x₀ ⟨y, B y⟩).2

private def chartTimeField {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g) (x₀ y : M) : E :=
  (trivializationAt E (fun z : M ↦ TangentSpace I z) x₀ ⟨y, τ_or.timeField y⟩).2

private theorem chartBilin_continuousAt
    (B : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hB : Continuous (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (B x)))
    (x₀ : M) :
    ContinuousAt (chartBilin B x₀) x₀ ∧ chartBilin B x₀ x₀ = (B x₀ : E →L[ℝ] E →L[ℝ] ℝ) ∧
    ∀ y ∈ (chartAt H x₀).source, ∀ u v : E,
      chartBilin B x₀ y u v =
        B y ((trivializationAt E (fun z : M ↦ TangentSpace I z) x₀).symmL ℝ y u)
          ((trivializationAt E (fun z : M ↦ TangentSpace I z) x₀).symmL ℝ y v) :=
  continuousAt_chartTriv_bilin B hB x₀

private theorem chartTimeField_continuousAt {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g) (x₀ : M) :
    ContinuousAt (chartTimeField τ_or x₀) x₀ ∧
    chartTimeField τ_or x₀ x₀ = (τ_or.timeField x₀ : E) ∧
    ∀ y ∈ (chartAt H x₀).source,
      (trivializationAt E (fun z : M ↦ TangentSpace I z) x₀).symmL ℝ y
        (chartTimeField τ_or x₀ y) = τ_or.timeField y := by
  let e := trivializationAt E (fun z : M ↦ TangentSpace I z) x₀
  have hbase0 : x₀ ∈ e.baseSet :=
    TangentBundle.trivializationAt_baseSet (I := I) x₀ ▸ mem_chart_source H x₀
  refine ⟨(continuousAt_snd.comp (e.continuousAt (e.mem_source.mpr hbase0))).comp
      τ_or.continuous.continuousAt, ?_, fun y hy ↦ ?_⟩
  · change (e (TotalSpace.mk' E x₀ (τ_or.timeField x₀))).2 = (τ_or.timeField x₀ : E)
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hbase0,
      TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self]
  · have hy_b : y ∈ e.baseSet := TangentBundle.trivializationAt_baseSet (I := I) x₀ ▸ hy
    change e.symmL ℝ y (e (TotalSpace.mk' E y (τ_or.timeField y))).2 = τ_or.timeField y
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hy_b (τ_or.timeField y)]
    exact Trivialization.symmL_continuousLinearMapAt (R := ℝ) e hy_b (τ_or.timeField y)

private theorem mfderiv_extChartAt_symm_eq_symmL [I.Boundaryless] (z : M) {y : E}
    (hy : y ∈ (extChartAt I z).target) :
    mfderiv 𝓘(ℝ, E) I (extChartAt I z).symm y =
      (trivializationAt E (fun x : M ↦ TangentSpace I x) z).symmL ℝ
        ((extChartAt I z).symm y) := by
  have htriv := TangentBundle.symmL_trivializationAt (I := I) (x₀ := z)
    (extChartAt_source I z ▸ (extChartAt I z).map_target hy)
  rw [I.range_eq_univ, mfderivWithin_univ] at htriv
  rw [htriv, (extChartAt I z).right_inv hy]

private theorem isLocalLipschitzCurveOn_extChartAt_symm_comp [I.Boundaryless]
    (x₀ : M) {φ : ℝ → E} {s t : ℝ} {C : ℝ≥0}
    (hφ_lip : LipschitzOnWith C φ (Icc s t))
    (hφ_tgt : MapsTo φ (Icc s t) (extChartAt I x₀).target) :
    TauCeti.Manifold.IsLocalLipschitzCurveOn I ((extChartAt I x₀).symm ∘ φ) (Icc s t) := by
  rw [TauCeti.Manifold.isLocalLipschitzCurveOn_iff]
  refine ⟨(continuousOn_extChartAt_symm x₀).comp hφ_lip.continuousOn hφ_tgt, fun t₁ ht₁ ↦ ?_⟩
  let z : M := (extChartAt I x₀).symm (φ t₁)
  have htgt := (isOpen_extChartAt_target x₀).mem_nhds (hφ_tgt ht₁)
  obtain ⟨K, V, hV, hV_lip⟩ := (contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_extChartAt (I := I) (x := z)).comp (φ t₁)
      ((contMDiffOn_extChartAt_symm (n := 1) x₀).contMDiffAt htgt))).exists_lipschitzOnWith
  have hW : V ∩ (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' (extChartAt I z).source ∈
      𝓝 (φ t₁) := inter_mem (inter_mem hV htgt)
    (((continuousOn_extChartAt_symm x₀).continuousAt htgt).preimage_mem_nhds
      (extChartAt_source_mem_nhds z))
  exact ⟨Icc s t ∩ φ ⁻¹' _, K * C, inter_mem self_mem_nhdsWithin
    ((hφ_lip.continuousOn t₁ ht₁).preimage_mem_nhdsWithin hW), fun _ hr ↦ hr.2.2,
    hV_lip.comp (hφ_lip.mono inter_subset_left) fun _ hr ↦ hr.2.1.1⟩

end ChartTrivPrivate

section LocallyLipschitzPushUp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContinuousNondegenerateMetric I M}

private theorem exists_bilin_pos_lower_bound_on_closed_cone (B : E →L[ℝ] E →L[ℝ] ℝ)
    {S : Set E} (hS_closed : IsClosed S) (hS_smul : ∀ (c : ℝ) z, z ∈ S → c • z ∈ S)
    (hS_pos : ∀ z ∈ S, z ≠ 0 → 0 < B z z) :
    ∃ m > 0, ∀ z ∈ S, m * ‖z‖ ^ 2 ≤ B z z := by
  let K : Set E := Metric.sphere (0 : E) 1 ∩ S
  have hunit : ∀ {z : E}, z ≠ 0 → z ∈ S → (‖z‖⁻¹ • z) ∈ K := fun {z} hz0 hzS ↦ ⟨by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)], hS_smul _ z hzS⟩
  by_cases hK : K.Nonempty
  · obtain ⟨z₀, hz₀, hz₀_min⟩ :=
      ((isCompact_sphere (0 : E) 1).inter_right hS_closed).exists_isMinOn hK
        (B.continuous₂.comp (continuous_id.prodMk continuous_id)).continuousOn
    refine ⟨B z₀ z₀, hS_pos z₀ hz₀.2 fun h0 ↦ by simpa [h0] using hz₀.1, fun z hzS ↦ ?_⟩
    by_cases hz0 : z = 0
    · subst hz0; simp
    · have hlin : B (‖z‖⁻¹ • z) (‖z‖⁻¹ • z) = ‖z‖⁻¹ ^ 2 * B z z := by
        simp only [map_smul, smul_apply, smul_eq_mul]; ring
      have h1 := (hz₀_min (hunit hz0 hzS)).trans_eq hlin
      rwa [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hz0))] at h1
  · refine ⟨1, one_pos, fun z hzS ↦ ?_⟩
    by_cases hz0 : z = 0
    · subst hz0; simp
    · exact absurd ⟨‖z‖⁻¹ • z, hunit hz0 hzS⟩ hK

private structure ChartPushupData {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g) (γ : ℝ → M) (a b : ℝ) (t₀ : Icc a b) where
  ρ : ℝ
  C₀ : ℝ≥0
  L_g : ℝ≥0
  r₀ : ℝ
  c₁ : ℝ
  M_G : ℝ
  M_T : ℝ
  a_min : ℝ
  hρ : 0 < ρ
  hlip : LipschitzOnWith C₀ (extChartAt I (γ t₀.1) ∘ γ) (Icc a b ∩ Metric.ball t₀.1 ρ)
  hr₀ : 0 < r₀
  hc₁ : 0 < c₁
  hM_G : 0 < M_G
  hM_T : 0 < M_T
  ha_min : 0 < a_min
  hr₀_tgt : Metric.ball (extChartAt I (γ t₀.1) (γ t₀.1)) r₀ ⊆ (extChartAt I (γ t₀.1)).target
  hchart_ball : ∀ t ∈ Icc a b ∩ Metric.ball t₀.1 ρ,
    γ t ∈ (extChartAt I (γ t₀.1)).source ∧
    extChartAt I (γ t₀.1) (γ t) ∈ Metric.ball (extChartAt I (γ t₀.1) (γ t₀.1)) (r₀ / 2)
  hG_lip : ∀ y₁ ∈ Metric.ball (extChartAt I (γ t₀.1) (γ t₀.1)) r₀,
    ∀ y₂ ∈ Metric.ball (extChartAt I (γ t₀.1) (γ t₀.1)) r₀,
    ‖chartBilin (fun z ↦ g z) (γ t₀.1) ((extChartAt I (γ t₀.1)).symm y₁) -
      chartBilin (fun z ↦ g z) (γ t₀.1) ((extChartAt I (γ t₀.1)).symm y₂)‖ ≤
      (L_g : ℝ) * ‖y₁ - y₂‖
  hG_bounds : ∀ y ∈ Metric.ball (extChartAt I (γ t₀.1) (γ t₀.1)) r₀,
    let x₀ := γ t₀.1
    let z := (extChartAt I x₀).symm y
    let G := chartBilin (fun w ↦ g w) x₀
    let Te := chartTimeField τ_or x₀
    let T₀ : E := τ_or.timeField x₀
    z ∈ (chartAt H x₀).source ∧
    ‖G z‖ ≤ M_G ∧ ‖Te z‖ ≤ M_T ∧ ‖Te z - T₀‖ < c₁ / (8 * M_G) ∧
    G z T₀ T₀ ≤ -a_min ∧ G z T₀ (Te z) ≤ -a_min ∧
    ∀ w : E, G z w w ≤ 0 → G z w (Te z) < 0 → c₁ * ‖w‖ ≤ -G z w (Te z)
  hρ_cap : ρ ≤ c₁ /
    (8 * ((L_g : ℝ) * ‖(show E from τ_or.timeField (γ t₀.1))‖ * max (C₀ : ℝ) 1 + 1))

private theorem exists_local_chart_pushup_data
    (hg : g.IsLorentzian) {τ_or : C1TimeOrientation g} {U : Set M}
    (hU : IsOpen U) (hglip : g.IsLocallyLipschitzOn U) {γ : ℝ → M} {a b : ℝ}
    (hloc : TauCeti.Manifold.IsLocalLipschitzCurveOn I γ (Icc a b))
    (hmaps : MapsTo γ (Icc a b) U) (t₀ : Icc a b) :
    Nonempty (ChartPushupData τ_or γ a b t₀) := by
  let x₀ : M := γ t₀.1; let p₀ : E := extChartAt I x₀ x₀
  let G := chartBilin (fun z ↦ g z) x₀; let Te := chartTimeField τ_or x₀
  let gE : E →L[ℝ] E →L[ℝ] ℝ := g x₀; let T₀ : E := τ_or.timeField x₀
  let a₀ : ℝ := -gE T₀ T₀; have ha₀ : 0 < a₀ := neg_pos.mpr (τ_or.timelike x₀)
  obtain ⟨W, hW_nhds, L_g, -, hW_lip⟩ := hglip x₀ (hmaps t₀.2)
  rw [hU.nhdsWithin_eq (hmaps t₀.2)] at hW_nhds
  obtain ⟨u₀, C₀, hu₀_nhds, -, hlip₀⟩ :=
    ((TauCeti.Manifold.isLocalLipschitzCurveOn_iff I γ (Icc a b)).mp hloc).2 t₀.1 t₀.2
  obtain ⟨hG_cont, hG0, hG_eval⟩ := chartBilin_continuousAt (fun z ↦ g z) g.continuous x₀
  obtain ⟨hTe_cont, hTe0, -⟩ := chartTimeField_continuousAt τ_or x₀
  obtain ⟨m_perp, hm_perp_pos, hm_perp⟩ := exists_bilin_pos_lower_bound_on_closed_cone gE
    (isClosed_eq (gE T₀).continuous continuous_const)
    (fun c z hz ↦ by
      simp only [Set.mem_ofPred_eq, map_smul, smul_eq_mul] at hz ⊢; rw [hz, mul_zero])
    (fun z hz hz0 ↦ hg.pos_of_ortho_timelike (τ_or.timelike x₀) hz hz0)
  let δ₀ : ℝ := min (1 / (2 * (‖T₀‖ + 1))) (Real.sqrt (m_perp / (8 * a₀)))
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hδ₀_T : δ₀ * ‖T₀‖ ≤ 1 / 2 :=
    (mul_le_mul (min_le_left _ _) (by linarith : ‖T₀‖ ≤ ‖T₀‖ + 1)
      (norm_nonneg _) (by positivity)).trans_eq (by field_simp)
  have hδ₀_sq : a₀ * δ₀ ^ 2 ≤ m_perp / 8 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ₀_pos.le (min_le_right _ _) 2)
      ha₀.le).trans_eq (by rw [Real.sq_sqrt (by positivity)]; field_simp)
  let η : ℝ := min (m_perp / 8) (a₀ * δ₀ / 4)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  let c₁ : ℝ := a₀ * δ₀ / 2; let M_G : ℝ := ‖gE‖ + 1
  let M_T : ℝ := ‖T₀‖ + 1; let a_min : ℝ := a₀ / 2
  have hev_x : ∀ᶠ z in 𝓝 x₀, z ∈ W ∧ z ∈ (chartAt H x₀).source ∧
      ‖G z‖ ≤ M_G ∧ ‖Te z‖ ≤ M_T ∧ ‖Te z - T₀‖ < c₁ / (8 * M_G) ∧
      G z T₀ T₀ ≤ -a_min ∧ G z T₀ (Te z) ≤ -a_min ∧
      ‖G z - gE‖ < η ∧ ‖G z (Te z) - gE T₀‖ < η := by
    have hG_t : Tendsto G (𝓝 x₀) (𝓝 gE) := (show G x₀ = gE from hG0) ▸ hG_cont.tendsto
    have hTe_t : Tendsto Te (𝓝 x₀) (𝓝 T₀) := (show Te x₀ = T₀ from hTe0) ▸ hTe_cont.tendsto
    filter_upwards [hW_nhds, chart_source_mem_nhds H x₀,
      hG_t.norm.eventually (Iic_mem_nhds (by change ‖gE‖ < M_G; dsimp only [M_G]; linarith)),
      hTe_t.norm.eventually (Iic_mem_nhds (by change ‖T₀‖ < M_T; dsimp only [M_T]; linarith)),
      Metric.tendsto_nhds.mp hTe_t (c₁ / (8 * M_G)) (by positivity),
      ((hG_cont.clm_apply (continuousAt_const (y := T₀))).clm_apply
        (continuousAt_const (y := T₀))).eventually (Iic_mem_nhds <| by
          change G x₀ T₀ T₀ < -a_min; rw [show G x₀ = gE from hG0]; dsimp only [a_min, a₀]
          linarith),
      ((hG_cont.clm_apply (continuousAt_const (y := T₀))).clm_apply hTe_cont).eventually
        (Iic_mem_nhds <| by
          change G x₀ T₀ (Te x₀) < -a_min
          rw [show G x₀ = gE from hG0, show Te x₀ = T₀ from hTe0]; dsimp only [a_min, a₀]
          linarith),
      Metric.tendsto_nhds.mp hG_t η hη_pos,
      Metric.tendsto_nhds.mp (hG_cont.clm_apply hTe_cont) η hη_pos] with
        z h1 h2 h3 h4 h5 h6 h7 h8 h9
    simp only [dist_eq_norm] at h5 h8; simp only [dist_eq_norm, hG0, hTe0] at h9
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hsymm_tend : Tendsto (extChartAt I x₀).symm (𝓝 p₀) (𝓝 x₀) := by
    simpa only [extChartAt_to_inv] using (continuousAt_extChartAt_symm (I := I) x₀).tendsto
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (extChartAt_target_mem_nhds (I := I) x₀) (hsymm_tend.eventually hev_x))
  have hpre_mem : γ ⁻¹' ((extChartAt I x₀).source ∩
      (extChartAt I x₀) ⁻¹' Metric.ball p₀ (r₀ / 2)) ∈ 𝓝[Icc a b] t₀.1 :=
    (hloc.continuousOn t₀.1 t₀.2).preimage_mem_nhdsWithin
      ((isOpen_extChartAt_preimage' x₀ Metric.isOpen_ball).mem_nhds
        ⟨mem_extChartAt_source x₀, Metric.mem_ball_self (by positivity)⟩)
  obtain ⟨ρ₀, hρ₀, hρ₀_sub⟩ := Metric.mem_nhdsWithin_iff.mp (inter_mem hu₀_nhds hpre_mem)
  let ρ_cap : ℝ := c₁ / (8 * ((L_g : ℝ) * ‖T₀‖ * max (C₀ : ℝ) 1 + 1))
  refine ⟨⟨min ρ₀ ρ_cap, C₀, L_g, r₀, c₁, M_G, M_T, a_min, lt_min hρ₀ (by positivity),
    hlip₀.mono fun t ht ↦ (hρ₀_sub ⟨Metric.ball_subset_ball (min_le_left _ _) ht.2, ht.1⟩).1,
    hr₀, by positivity, by positivity, by positivity, by positivity, fun y hy ↦ (hr₀_sub hy).1,
    fun t ht ↦ (hρ₀_sub ⟨Metric.ball_subset_ball (min_le_left _ _) ht.2, ht.1⟩).2,
    fun y₁ hy₁ y₂ hy₂ ↦ ?_, fun y hy ↦ ?_, min_le_right _ _⟩⟩
  · have hmem₁ := hr₀_sub hy₁; have hmem₂ := hr₀_sub hy₂
    have hed := hW_lip ((extChartAt I x₀).symm y₁) hmem₁.2.1 ((extChartAt I x₀).symm y₂) hmem₂.2.1
    rwa [(extChartAt I x₀).right_inv hmem₁.1, (extChartAt I x₀).right_inv hmem₂.1,
      edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg L_g),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg L_g) (norm_nonneg _))] at hed
  · have hmem := hr₀_sub hy
    refine ⟨hmem.2.2.1, hmem.2.2.2.1, hmem.2.2.2.2.1, hmem.2.2.2.2.2.1,
      hmem.2.2.2.2.2.2.1, hmem.2.2.2.2.2.2.2.1, fun w hw1 hw2 ↦ ?_⟩
    let z := (extChartAt I x₀).symm y
    have hGT_err : |G z (Te z) w - gE T₀ w| ≤ η * ‖w‖ := by
      simpa [Real.norm_eq_abs] using ((G z (Te z) - gE T₀).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right hmem.2.2.2.2.2.2.2.2.2.le (norm_nonneg w))
    have hgww : gE w w ≤ η * ‖w‖ ^ 2 := by
      linarith only [hw1, (abs_le.mp (bilin_sub_apply_sq_le hmem.2.2.2.2.2.2.2.2.1.le w)).1,
        (abs_le.mp (bilin_sub_apply_sq_le hmem.2.2.2.2.2.2.2.2.1.le w)).2]
    have hGz_symm : G z (Te z) w = G z w (Te z) := by
      rw [hG_eval z hmem.2.2.1 (Te z) w, hG_eval z hmem.2.2.1 w (Te z), g.apply_comm]
    have hgTw : -η * ‖w‖ ≤ -gE T₀ w := by linarith only [hGz_symm ▸ hw2, abs_le.mp hGT_err]
    set α : ℝ := (-gE T₀ w) / a₀; set P : E := w - α • T₀
    have hP_perp : gE T₀ P = 0 := by
      simp only [P, map_sub, map_smul, smul_eq_mul, α, a₀]
      field_simp [show gE T₀ T₀ ≠ 0 from (τ_or.timelike x₀).ne]; ring
    have hsplit : gE w w = -a₀ * α ^ 2 + gE P P := by
      have hcomm : gE T₀ P = gE P T₀ := g.apply_comm x₀ T₀ P
      conv_lhs => rw [show w = α • T₀ + P by simp [P]]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hP_perp, ← hcomm, a₀]
      ring
    have hα_bound : δ₀ * ‖w‖ ≤ α := by
      by_cases hw0 : w = 0
      · simp [hw0, α]
      · have hnorm_P : ‖w‖ ≤ ‖P‖ + |α| * ‖T₀‖ := by
          rw [add_comm]
          simpa [P, norm_smul, Real.norm_eq_abs] using norm_le_norm_add_norm_sub' w (α • T₀)
        by_contra! hlt
        have hlow' : -(δ₀ / 4 * ‖w‖) ≤ α := le_of_mul_le_mul_left (by
          have hlow : -η * ‖w‖ ≤ a₀ * α := by
            simpa only [α, mul_div_cancel₀ _ ha₀.ne'] using hgTw
          linarith only [hlow, mul_le_mul_of_nonneg_right
            (min_le_right (m_perp / 8) (a₀ * δ₀ / 4)) (norm_nonneg w)]) ha₀
        have h_abs_α : |α| < δ₀ * ‖w‖ :=
          abs_lt.mpr ⟨by nlinarith only [hlow', hδ₀_pos, norm_pos_iff.mpr hw0], hlt⟩
        have hnorm_P' : (1 / 2 : ℝ) * ‖w‖ ≤ ‖P‖ := by
          nlinarith only [hnorm_P, h_abs_α, hδ₀_T, norm_nonneg w, norm_nonneg T₀]
        have hgPP : m_perp / 4 * ‖w‖ ^ 2 ≤ gE P P := by
          have h2 : (1 / 4 : ℝ) * ‖w‖ ^ 2 ≤ ‖P‖ ^ 2 := by
            nlinarith only [hnorm_P', norm_nonneg w, norm_nonneg P]
          nlinarith only [hm_perp P hP_perp, h2, hm_perp_pos]
        have haα : a₀ * α ^ 2 < m_perp / 8 * ‖w‖ ^ 2 := by
          have h1 : α ^ 2 < δ₀ ^ 2 * ‖w‖ ^ 2 := by
            simpa [sq_abs, mul_pow] using pow_lt_pow_left₀ h_abs_α (abs_nonneg α) two_ne_zero
          nlinarith only [h1, hδ₀_sq, ha₀]
        nlinarith only [hgww, hsplit, hgPP, haα, min_le_left (m_perp / 8) (a₀ * δ₀ / 4),
          sq_pos_of_pos (norm_pos_iff.mpr hw0)]
    have hge_Tw : a₀ * δ₀ * ‖w‖ ≤ -gE T₀ w := by
      simpa only [α, mul_div_cancel₀ _ ha₀.ne', mul_assoc] using
        mul_le_mul_of_nonneg_left hα_bound ha₀.le
    have hη_half : η ≤ a₀ * δ₀ / 2 := (min_le_right _ _).trans (by linarith [mul_pos ha₀ hδ₀_pos])
    have h1 : -G z w (Te z) ≥ -gE T₀ w - η * ‖w‖ := by
      rw [← hGz_symm]; linarith only [abs_le.mp hGT_err]
    dsimp only [c₁]; nlinarith only [h1, hge_Tw, hη_half, norm_nonneg w]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem chart_perturbation_timelike_pointwise
    {G_u G_l : E →L[ℝ] E →L[ℝ] ℝ} {Te_u Te_l T₀ w : E}
    {L_g C M_G M_T c₁ a_min l Δ : ℝ}
    (hl_pos : 0 < l) (hc₁ : 0 < c₁) (hamin : 0 < a_min) (hM_G : 0 < M_G)
    (hw_norm : ‖w‖ ≤ C) (hGu_norm : ‖G_u‖ ≤ M_G) (hGww : G_u w w ≤ 0)
    (hc₁_w : c₁ * ‖w‖ ≤ -G_u w Te_u) (hTeu_T₀ : ‖Te_u - T₀‖ < c₁ / (8 * M_G))
    (hTeyl_norm : ‖Te_l‖ ≤ M_T) (hTeyl_T₀ : ‖Te_l - T₀‖ < c₁ / (8 * M_G))
    (hGl_TT : G_l T₀ T₀ ≤ -a_min) (hGl_TTe : G_l T₀ Te_l ≤ -a_min)
    (hGl_symm : G_l T₀ w = G_l w T₀) (hG_diff : ‖G_l - G_u‖ ≤ L_g * (l * Δ * ‖T₀‖))
    (hstep_small : L_g * Δ * ‖T₀‖ * C < c₁ / 2)
    (hl_B₁ : 2 * l * L_g * Δ * ‖T₀‖ ^ 2 ≤ c₁ / 4)
    (hl_B₂ : l * L_g * Δ * ‖T₀‖ * M_T ≤ c₁ / 4) :
    G_l (w + l • T₀) (w + l • T₀) < -(l ^ 2 * a_min / 2) ∧ G_l (w + l • T₀) Te_l < 0 := by
  have hC : 0 ≤ C := (norm_nonneg w).trans hw_norm
  have hterm1 : G_l w w ≤ l * (c₁ / 2) * ‖w‖ := by
    have hsq : ‖w‖ ^ 2 ≤ C * ‖w‖ := by rw [sq]; gcongr
    have hle : G_l w w ≤ ‖G_l - G_u‖ * (C * ‖w‖) := by
      linarith only [hGww, (abs_le.mp (bilin_sub_norm_apply_le G_l G_u w w)).2,
        mul_le_mul_of_nonneg_left hsq (norm_nonneg (G_l - G_u))]
    have h1 := hle.trans (mul_le_mul_of_nonneg_right hG_diff (mul_nonneg hC (norm_nonneg w)))
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hstep_small.le hl_pos.le) (norm_nonneg w)
    linarith only [h1, hm,
      show L_g * (l * Δ * ‖T₀‖) * (C * ‖w‖) = l * (L_g * Δ * ‖T₀‖ * C) * ‖w‖ by ring]
  have hGwT₀_diff : |G_l w T₀ - G_u w T₀| ≤ L_g * (l * Δ * ‖T₀‖ ^ 2) * ‖w‖ :=
    (bilin_sub_norm_apply_le G_l G_u w T₀).trans <|
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hG_diff (norm_nonneg w))
        (norm_nonneg T₀)).trans_eq (by ring)
  have hGw_Tdiff : |G_u w (T₀ - Te_u)| ≤ (c₁ / 8) * ‖w‖ := by
    have h1 := bilin_norm_apply_le G_u w (T₀ - Te_u); rw [norm_sub_rev] at h1
    exact h1.trans ((show ‖G_u‖ * ‖w‖ * ‖Te_u - T₀‖ ≤ M_G * ‖w‖ * (c₁ / (8 * M_G)) by
      gcongr).trans_eq (by field_simp [hM_G.ne']))
  have hGwT₀ : G_l w T₀ ≤ -(c₁ * 7 / 8) * ‖w‖ + L_g * (l * Δ * ‖T₀‖ ^ 2) * ‖w‖ := by
    have hs1 : G_u w T₀ = G_u w Te_u + G_u w (T₀ - Te_u) := by rw [← map_add, add_sub_cancel]
    linarith only [hs1, hc₁_w, (abs_le.mp hGw_Tdiff).2, (abs_le.mp hGwT₀_diff).2]
  have hterm2 : 2 * l * G_l w T₀ ≤ -l * (3 * c₁ / 2) * ‖w‖ := by
    linarith only [mul_le_mul_of_nonneg_left hGwT₀ (by positivity : 0 ≤ 2 * l),
      mul_le_mul_of_nonneg_right hl_B₁ (mul_nonneg hl_pos.le (norm_nonneg w))]
  have hGl_sq : G_l (w + l • T₀) (w + l • T₀) < -(l ^ 2 * a_min / 2) := by
    have hexp : G_l (w + l • T₀) (w + l • T₀) =
        G_l w w + 2 * l * G_l w T₀ + l ^ 2 * G_l T₀ T₀ := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hGl_symm]; ring
    linarith only [hexp, hterm1, hterm2, neg_nonpos.mpr (by positivity : 0 ≤ l * c₁ * ‖w‖),
      mul_le_mul_of_nonneg_left hGl_TT (sq_nonneg l), mul_pos (sq_pos_of_pos hl_pos) hamin]
  have hGl_vTe : G_l (w + l • T₀) Te_l < 0 := by
    have hdiff : |G_l w Te_l - G_u w Te_l| ≤ L_g * (l * Δ * ‖T₀‖) * M_T * ‖w‖ :=
      (bilin_sub_norm_apply_le G_l G_u w Te_l).trans <|
        (mul_le_mul (mul_le_mul_of_nonneg_right hG_diff (norm_nonneg w)) hTeyl_norm
          (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans hG_diff) (norm_nonneg w))).trans_eq
          (by ring)
    have htri : ‖Te_l - Te_u‖ ≤ c₁ / (8 * M_G) + c₁ / (8 * M_G) := by
      simpa only [sub_sub_sub_cancel_right] using
        (norm_sub_le (Te_l - T₀) (Te_u - T₀)).trans (add_le_add hTeyl_T₀.le hTeu_T₀.le)
    have hTediff : |G_u w (Te_l - Te_u)| ≤ (c₁ / 4) * ‖w‖ :=
      (bilin_norm_apply_le G_u w (Te_l - Te_u)).trans <|
        (mul_le_mul (mul_le_mul_of_nonneg_right hGu_norm (norm_nonneg w)) htri (norm_nonneg _)
          (mul_nonneg hM_G.le (norm_nonneg w))).trans_eq (by field_simp [hM_G.ne']; ring)
    have hs2 : G_u w Te_l = G_u w Te_u + G_u w (Te_l - Te_u) := by rw [← map_add, add_sub_cancel]
    have hGl_wTe : G_l w Te_l ≤ -(c₁ / 2) * ‖w‖ := by
      linarith only [hs2, hc₁_w, (abs_le.mp hTediff).2, (abs_le.mp hdiff).2,
        mul_le_mul_of_nonneg_right hl_B₂ (norm_nonneg w)]
    have hexp : G_l (w + l • T₀) Te_l = G_l w Te_l + l * G_l T₀ Te_l := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    linarith only [hexp, hGl_wTe, show (0 : ℝ) ≤ (c₁ / 2) * ‖w‖ by positivity,
      mul_le_mul_of_nonneg_left hGl_TTe hl_pos.le, mul_pos hl_pos hamin]
  exact ⟨hGl_sq, hGl_vTe⟩

private theorem chart_pushup_step (hg : g.IsLorentzian)
    {τ_or : C1TimeOrientation g} {γ : ℝ → M} {a b s t : ℝ} (hst : s < t)
    (hsa : a ≤ s) (htb : t ≤ b)
    (hae : ∀ᵐ u ∂(volume.restrict (Icc a b)),
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ u ∧
        IsC0FutureCausalVector τ_or (γ u) (TauCeti.Manifold.curveVelocity I γ u))
    (t₀ : Icc a b) (d : ChartPushupData τ_or γ a b t₀)
    (hsub : Icc s t ⊆ Icc a b ∩ Metric.ball t₀.1 d.ρ)
    (hstep_small : (d.L_g : ℝ) * (t - s) * ‖(show E from τ_or.timeField (γ t₀.1))‖ *
      max (d.C₀ : ℝ) 1 < d.c₁ / 2)
    {r : M} (hr : r ∈ c0TimelikeFuture τ_or (γ t)) :
    r ∈ c0TimelikeFuture τ_or (γ s) := by
  let x₀ := γ t₀.1; let p₀ : E := extChartAt I x₀ x₀
  let G := chartBilin (fun z ↦ g z) x₀; let Te := chartTimeField τ_or x₀
  let T₀ : E := τ_or.timeField x₀; let φ : ℝ → E := extChartAt I x₀ ∘ γ
  let C : ℝ := max (d.C₀ : ℝ) 1; have hts_pos : 0 < t - s := sub_pos.mpr hst
  have hr₀ := d.hr₀; have hc₁ := d.hc₁; have hMT := d.hM_T; have hamin := d.ha_min
  obtain ⟨-, -, hG_eval⟩ := chartBilin_continuousAt (fun z ↦ g z) g.continuous x₀
  obtain ⟨-, -, hTe_eval⟩ := chartTimeField_continuousAt τ_or x₀
  have hchart_ball : ∀ u ∈ Icc s t, γ u ∈ (extChartAt I x₀).source ∧
      φ u ∈ Metric.ball p₀ (d.r₀ / 2) := fun u hu ↦ d.hchart_ball u (hsub hu)
  have hsymm_cont : ContinuousAt (extChartAt I x₀).symm (φ t) :=
    (continuousOn_extChartAt_symm x₀).continuousAt ((isOpen_extChartAt_target x₀).mem_nhds
      (d.hr₀_tgt (Metric.ball_subset_ball (by linarith)
        (hchart_ball t (right_mem_Icc.mpr hst.le)).2)))
  have hsymm_t : (extChartAt I x₀).symm (φ t) = γ t :=
    (extChartAt I x₀).left_inv (hchart_ball t (right_mem_Icc.mpr hst.le)).1
  have hpert_tend :
      Tendsto (fun l : ℝ ↦ (extChartAt I x₀).symm (φ t + (l * (t - s)) • T₀))
        (𝓝 0) (𝓝 (γ t)) :=
    (hsymm_t ▸ hsymm_cont.tendsto).comp <| by
      have h1 : Tendsto (fun l : ℝ ↦ l * (t - s)) (𝓝 0) (𝓝 0) :=
        (continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul _)
      simpa only [zero_smul, add_zero] using
        (tendsto_const_nhds (x := φ t)).add (h1.smul (tendsto_const_nhds (x := T₀)))
  obtain ⟨δ_l, hδl_pos, hδl_past⟩ := Metric.mem_nhds_iff.mp (hpert_tend.eventually
    ((isOpen_c0TimelikePast hg τ_or r).mem_nhds
      ((mem_c0TimelikeFuture_iff_mem_c0TimelikePast τ_or (γ t) r).mp hr)))
  let B₁ : ℝ := 2 * (d.L_g : ℝ) * (t - s) * ‖T₀‖ ^ 2 + 1
  let B₂ : ℝ := (d.L_g : ℝ) * (t - s) * ‖T₀‖ * d.M_T + 1
  let B₃ : ℝ := (t - s) * (‖T₀‖ + 1)
  have hB₁ : 0 < B₁ := by positivity
  have hB₂ : 0 < B₂ := by positivity
  have hB₃ : 0 < B₃ := by positivity
  let l : ℝ := min (δ_l / 2) (min (d.r₀ / (4 * B₃)) (min (d.c₁ / (4 * B₁)) (d.c₁ / (4 * B₂))))
  have hl_pos : 0 < l :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hl_ball : l ∈ Metric.ball (0 : ℝ) δ_l := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hl_pos.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hδl_pos)
  have hl_r₀ : l * (t - s) * ‖T₀‖ < d.r₀ / 2 := by
    have h1 : l * ((t - s) * ‖T₀‖) ≤ (d.r₀ / (4 * B₃)) * B₃ :=
      mul_le_mul ((min_le_right _ _).trans (min_le_left _ _))
        (mul_le_mul_of_nonneg_left (by linarith : ‖T₀‖ ≤ ‖T₀‖ + 1) hts_pos.le)
        (mul_nonneg hts_pos.le (norm_nonneg _)) (by positivity)
    linarith [h1.trans_eq (show (d.r₀ / (4 * B₃)) * B₃ = d.r₀ / 4 by field_simp [hB₃.ne'])]
  have hl_B₁ : 2 * l * (d.L_g : ℝ) * (t - s) * ‖T₀‖ ^ 2 ≤ d.c₁ / 4 :=
    (show 2 * l * (d.L_g : ℝ) * (t - s) * ‖T₀‖ ^ 2 ≤ l * B₁ by
      dsimp only [B₁]; nlinarith [hl_pos]).trans ((mul_le_mul_of_nonneg_right
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        hB₁.le).trans_eq (by field_simp [hB₁.ne']))
  have hl_B₂ : l * (d.L_g : ℝ) * (t - s) * ‖T₀‖ * d.M_T ≤ d.c₁ / 4 :=
    (show l * (d.L_g : ℝ) * (t - s) * ‖T₀‖ * d.M_T ≤ l * B₂ by
      dsimp only [B₂]; nlinarith [hl_pos]).trans ((mul_le_mul_of_nonneg_right
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        hB₂.le).trans_eq (by field_simp [hB₂.ne']))
  let φ_l : ℝ → E := fun u ↦ φ u + (l * (u - s)) • T₀
  let γ_l : ℝ → M := (extChartAt I x₀).symm ∘ φ_l
  have hφl_ball : ∀ u ∈ Icc s t, φ_l u ∈ Metric.ball p₀ d.r₀ := fun u hu ↦ by
    have h1 : ‖φ u - p₀‖ < d.r₀ / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using (hchart_ball u hu).2
    have h2 : ‖(l * (u - s)) • T₀‖ < d.r₀ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hl_pos.le (sub_nonneg.mpr hu.1))]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hu.2 s)
        hl_pos.le) (norm_nonneg _)).trans_lt hl_r₀
    rw [Metric.mem_ball, dist_eq_norm, show φ_l u - p₀ = (φ u - p₀) + (l * (u - s)) • T₀ by
      dsimp only [φ_l]; abel]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hpert_lip : LipschitzWith ‖l • T₀‖₊ (fun u : ℝ ↦ (l * (u - s)) • T₀) := fun u₁ u₂ ↦ by
    have heq : (l * (u₁ - s)) • T₀ - (l * (u₂ - s)) • T₀ = (u₁ - u₂) • (l • T₀) := by
      rw [← sub_smul, show l * (u₁ - s) - l * (u₂ - s) = (u₁ - u₂) * l by ring, mul_smul]
    rw [edist_dist, edist_dist, dist_eq_norm, heq, norm_smul, Real.dist_eq, Real.norm_eq_abs,
      ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, mul_comm]
  have hφl_lip : LipschitzOnWith (d.C₀ + ‖l • T₀‖₊) φ_l (Icc s t) := fun u₁ hu₁ u₂ hu₂ ↦
    (edist_add_add_le _ _ _ _).trans <|
      (add_le_add ((d.hlip.mono hsub) hu₁ hu₂) (hpert_lip u₁ u₂)).trans_eq
        (by rw [ENNReal.coe_add, add_mul])
  have hae_tl : ∀ᵐ u ∂(volume.restrict (Icc s t)),
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ_l u ∧
        IsC0FutureCausalVector τ_or (γ_l u) (TauCeti.Manifold.curveVelocity I γ_l u) ∧
        g (γ_l u) (TauCeti.Manifold.curveVelocity I γ_l u)
          (TauCeti.Manifold.curveVelocity I γ_l u) < -(l ^ 2 * d.a_min / 2) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Icc_self.trans
      (Icc_subset_Icc hsa htb)) le_rfl) hae, ae_restrict_mem measurableSet_Ioo] with
        u ⟨hmd, hfc⟩ hu
    have hu_icc : u ∈ Icc s t := Ioo_subset_Icc_self hu
    obtain ⟨hu_src, hu_ball⟩ := hchart_ball u hu_icc
    have hy_eq : (extChartAt I x₀).symm (φ u) = γ u := (extChartAt I x₀).left_inv hu_src
    have hG_u := d.hG_bounds (φ u) (Metric.ball_subset_ball (by linarith) hu_ball)
    dsimp only at hG_u; rw [hy_eq] at hG_u
    obtain ⟨hu_csrc, hGu_norm, -, hTeu_T₀, -, -, hGu_cone⟩ := hG_u
    set v : TangentSpace I (γ u) := TauCeti.Manifold.curveVelocity I γ u
    have hφ_d : HasDerivAt φ (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (γ u) v) u := by
      simpa only [mvfderiv_apply_eq_mfderiv_apply] using
        TauCeti.Manifold.hasDerivAt_comp_curve (mdifferentiableAt_extChartAt hu_csrc)
          (TauCeti.Manifold.hasMFDerivAt_curveVelocity hmd)
    set w : E := deriv φ u; let e := trivializationAt E (fun z : M ↦ TangentSpace I z) x₀
    have hsymm_w : e.symmL ℝ (γ u) w = v := by
      have hbase : γ u ∈ e.baseSet := TangentBundle.trivializationAt_baseSet (I := I) x₀ ▸ hu_csrc
      have h1 : e.continuousLinearMapAt ℝ (γ u) v = w := by
        dsimp only [w]
        rw [hφ_d.deriv, ← TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hu_csrc]
        rfl
      exact h1 ▸ Trivialization.symmL_continuousLinearMapAt (R := ℝ) e hbase v
    have hw_norm : ‖w‖ ≤ C :=
      (norm_deriv_le_of_lipschitzOn (Filter.mem_of_superset (Icc_mem_nhds hu.1 hu.2) hsub)
        d.hlip).trans (le_max_left _ _)
    have hGww : G (γ u) w w ≤ 0 := by
      rw [hG_eval (γ u) hu_csrc w w, hsymm_w]; exact ((isC0FutureCausalVector_iff _ _ _).mp hfc).1
    have hGTw : G (γ u) w (Te (γ u)) < 0 := by
      rw [hG_eval (γ u) hu_csrc w (Te (γ u)), hsymm_w, hTe_eval (γ u) hu_csrc]
      exact ((isC0FutureCausalVector_iff _ _ _).mp hfc).2
    have hφl_d : HasDerivAt φ_l (w + l • T₀) u := (hφ_d.deriv ▸ hφ_d).add <| by
      simpa only [mul_one, smul_eq_mul] using
        (((hasDerivAt_id' u).sub_const s).const_mul l).smul_const T₀
    have hyl_ball : φ_l u ∈ Metric.ball p₀ d.r₀ := hφl_ball u hu_icc
    have hyl_tgt : φ_l u ∈ (extChartAt I x₀).target := d.hr₀_tgt hyl_ball
    have hmd_symm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x₀).symm (φ_l u) :=
      (mdifferentiableWithinAt_extChartAt_symm hyl_tgt).mdifferentiableAt
        (by rw [I.range_eq_univ]; exact univ_mem)
    have hvel_γl : TauCeti.Manifold.curveVelocity I γ_l u = e.symmL ℝ (γ_l u) (w + l • T₀) := by
      rw [MDifferentiableAt.curveVelocity_comp_mfderiv hmd_symm hφl_d,
        mfderiv_extChartAt_symm_eq_symmL x₀ hyl_tgt]; rfl
    have hGl_bounds := d.hG_bounds (φ_l u) hyl_ball; dsimp only at hGl_bounds
    obtain ⟨hyl_csrc, -, hTeyl_norm, hTeyl_T₀, hGl_TT, hGl_TTe, -⟩ := hGl_bounds
    have hφl_diff : ‖φ_l u - φ u‖ ≤ l * (t - s) * ‖T₀‖ := by
      rw [show φ_l u - φ u = (l * (u - s)) • T₀ by dsimp only [φ_l]; abel, norm_smul,
        Real.norm_of_nonneg (mul_nonneg hl_pos.le (sub_nonneg.mpr hu.1.le))]
      gcongr; exact hu.2.le
    have hGdiff_bound : ‖G (γ_l u) - G (γ u)‖ ≤ (d.L_g : ℝ) * (l * (t - s) * ‖T₀‖) := by
      have h1 := d.hG_lip (φ_l u) hyl_ball (φ u) (Metric.ball_subset_ball (by linarith) hu_ball)
      rw [hy_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hφl_diff (NNReal.coe_nonneg d.L_g))
    have hGl_symm : G (γ_l u) T₀ w = G (γ_l u) w T₀ := by
      rw [hG_eval (γ_l u) hyl_csrc T₀ w, hG_eval (γ_l u) hyl_csrc w T₀, g.apply_comm]
    obtain ⟨hGl_sq, hGl_vTe⟩ := chart_perturbation_timelike_pointwise hl_pos hc₁ hamin d.hM_G
      hw_norm hGu_norm hGww (hGu_cone w hGww hGTw) hTeu_T₀ hTeyl_norm hTeyl_T₀ hGl_TT hGl_TTe
      hGl_symm hGdiff_bound hstep_small hl_B₁ hl_B₂
    refine ⟨hmd_symm.comp u hφl_d.differentiableAt.mdifferentiableAt, ?_, ?_⟩
    · rw [isC0FutureCausalVector_iff, hvel_γl,
        ← hG_eval (γ_l u) hyl_csrc (w + l • T₀) (w + l • T₀),
        ← hTe_eval (γ_l u) hyl_csrc, ← hG_eval (γ_l u) hyl_csrc (w + l • T₀) (Te (γ_l u))]
      exact ⟨hGl_sq.le.trans (neg_nonpos.mpr (by positivity)), hGl_vTe⟩
    · rw [hvel_γl, ← hG_eval (γ_l u) hyl_csrc (w + l • T₀) (w + l • T₀)]; exact hGl_sq
  have hγl_tl : IsC0FutureTimelikeCurveOn τ_or γ_l s t := by
    rw [isC0FutureTimelikeCurveOn_iff, isC0FutureCausalCurveOn_iff]
    exact ⟨⟨hst, isLocalLipschitzCurveOn_extChartAt_symm_comp x₀ hφl_lip fun u hu ↦
        d.hr₀_tgt (hφl_ball u hu), hae_tl.mono fun _ h ↦ ⟨h.1, h.2.1⟩⟩,
      l ^ 2 * d.a_min / 2, by positivity, hae_tl.mono fun _ h ↦ h.2.2⟩
  have hγl_s : γ_l s = γ s := by
    simp only [γ_l, Function.comp_apply, φ_l, sub_self, mul_zero, zero_smul, add_zero, φ]
    exact (extChartAt I x₀).left_inv (hchart_ball s (left_mem_Icc.mpr hst.le)).1
  exact mem_c0TimelikeFuture_trans
    ((mem_c0TimelikeFuture_iff _ _ _).mpr ⟨γ_l, s, t, hγl_tl, hγl_s, rfl⟩)
    ((mem_c0TimelikeFuture_iff_mem_c0TimelikePast τ_or (γ_l t) r).mpr (hδl_past hl_ball))

/-! ### 2. Locally Lipschitz Push-Up Lemma and Consequences -/

/-- **Locally Lipschitz future push-up lemma.** If `γ` is a future-pointing causal curve on
`[a, b]` lying in an open set `U` on which `g` is locally Lipschitz, and `r ∈ I⁺(γ b)`, then
`r ∈ I⁺(γ a)`. -/
theorem mem_c0TimelikeFuture_of_causalCurve_in_open_of_isLocallyLipschitzOn
    (hg : g.IsLorentzian) {τ_or : C1TimeOrientation g} {U : Set M}
    (hU : IsOpen U) (hglip : g.IsLocallyLipschitzOn U) {γ : ℝ → M} {a b : ℝ}
    (hγ : IsC0FutureCausalCurveOn τ_or γ a b) (hmaps : MapsTo γ (Icc a b) U) {r : M}
    (hr : r ∈ c0TimelikeFuture τ_or (γ b)) : r ∈ c0TimelikeFuture τ_or (γ a) := by
  have hab : a < b := hγ.lt; have hloc := hγ.isLocalLipschitzCurveOn
  have hae := ((isC0FutureCausalCurveOn_iff τ_or γ a b).mp hγ).2.2
  let d : ∀ t₀ : Icc a b, ChartPushupData τ_or γ a b t₀ := fun t₀ ↦
    Classical.choice (exists_local_chart_pushup_data hg hU hglip hloc hmaps t₀)
  obtain ⟨δ_L, hδL_pos, hlebesgue⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (c := fun t₀ : Icc a b ↦ Metric.ball t₀.1 (d t₀).ρ) (fun _ ↦ Metric.isOpen_ball)
    fun t ht ↦ mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (d ⟨t, ht⟩).hρ⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ_L)
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hΔ_lt : (b - a) / ((N : ℝ) + 1) < δ_L := (div_lt_iff₀ hN1_pos).mpr <| by
    rw [mul_comm]; exact ((div_lt_iff₀ hδL_pos).mp hN).trans_le (by gcongr; linarith)
  let s : ℕ → ℝ := fun k ↦ a + (k : ℝ) * ((b - a) / ((N : ℝ) + 1))
  have hs_step : ∀ k : ℕ, s k < s (k + 1) := fun k ↦ by
    dsimp only [s]; push_cast; linarith [div_pos (sub_pos.mpr hab) hN1_pos]
  have hs_icc : ∀ k : ℕ, k ≤ N + 1 → s k ∈ Icc a b := fun k hk ↦ by
    have hΔ_pos : 0 < (b - a) / ((N : ℝ) + 1) := div_pos (sub_pos.mpr hab) hN1_pos
    have hk_le : (k : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hk
    exact ⟨by dsimp only [s]; nlinarith [Nat.cast_nonneg (α := ℝ) k],
      (add_le_add_right (mul_le_mul_of_nonneg_right hk_le hΔ_pos.le) a).trans_eq
        (by field_simp [hN1_pos.ne']; ring)⟩
  have hstep : ∀ i : ℕ, i < N + 1 →
      r ∈ c0TimelikeFuture τ_or (γ (s (i + 1))) → r ∈ c0TimelikeFuture τ_or (γ (s i)) := by
    intro i hi hr_next
    let m : ℝ := (s i + s (i + 1)) / 2
    obtain ⟨t₀, ht₀_ball⟩ := hlebesgue m
      ⟨(hs_icc i hi.le).1.trans (by dsimp only [m]; linarith [hs_step i]),
       (by dsimp only [m]; linarith [hs_step i] : m ≤ s (i + 1)).trans (hs_icc (i + 1) hi).2⟩
    have hIcc_in_ball : Icc (s i) (s (i + 1)) ⊆ Icc a b ∩ Metric.ball t₀.1 (d t₀).ρ :=
      fun u hu ↦ ⟨⟨(hs_icc i hi.le).1.trans hu.1, hu.2.trans (hs_icc (i + 1) hi).2⟩,
        ht₀_ball (by
          rw [Metric.mem_ball, Real.dist_eq]
          have hsub : s (i + 1) - s i = (b - a) / ((N : ℝ) + 1) := by
            dsimp only [s]; push_cast; ring
          have habs : |u - m| ≤ (s (i + 1) - s i) / 2 := abs_le.mpr
            ⟨by dsimp only [m]; linarith [hu.1], by dsimp only [m]; linarith [hu.2]⟩
          change |u - m| < δ_L; linarith [habs, hsub, hΔ_lt, hδL_pos])⟩
    have hlen : s (i + 1) - s i < 2 * (d t₀).ρ := by
      have h1 := (hIcc_in_ball (left_mem_Icc.mpr (hs_step i).le)).2
      have h2 := (hIcc_in_ball (right_mem_Icc.mpr (hs_step i).le)).2
      rw [Metric.mem_ball, Real.dist_eq] at h1 h2
      linarith [(abs_lt.mp h1).2, (abs_lt.mp h2).2, (abs_lt.mp h1).1, (abs_lt.mp h2).1]
    have hsmall : ((d t₀).L_g : ℝ) * (s (i + 1) - s i) *
        ‖(show E from τ_or.timeField (γ t₀.1))‖ * max ((d t₀).C₀ : ℝ) 1 < (d t₀).c₁ / 2 := by
      let K : ℝ := ((d t₀).L_g : ℝ) * ‖(show E from τ_or.timeField (γ t₀.1))‖ *
        max ((d t₀).C₀ : ℝ) 1
      have hK_nn : 0 ≤ K := mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))
        (zero_le_one.trans (le_max_right _ _))
      have hK1 : 0 < K + 1 := by linarith
      have hmul : (s (i + 1) - s i) * K ≤ 2 * ((d t₀).c₁ / (8 * (K + 1))) * (K + 1) :=
        (mul_le_mul hlen.le (by linarith : K ≤ K + 1) hK_nn (by linarith [(d t₀).hρ])).trans
          (by gcongr; exact (d t₀).hρ_cap)
      have hcancel : 2 * ((d t₀).c₁ / (8 * (K + 1))) * (K + 1) = (d t₀).c₁ / 4 := by
        field_simp [hK1.ne']; ring
      have hlhs : ((d t₀).L_g : ℝ) * (s (i + 1) - s i) *
          ‖(show E from τ_or.timeField (γ t₀.1))‖ * max ((d t₀).C₀ : ℝ) 1 =
          (s (i + 1) - s i) * K := by dsimp only [K]; ring
      linarith [hlhs, hmul.trans_eq hcancel, (d t₀).hc₁]
    exact chart_pushup_step hg (hs_step i) (hs_icc i hi.le).1 (hs_icc (i + 1) hi).2 hae t₀
      (d t₀) hIcc_in_ball hsmall hr_next
  have hind : ∀ d : ℕ, d ≤ N + 1 → r ∈ c0TimelikeFuture τ_or (γ (s (N + 1 - d))) := by
    intro d hd; induction d with
    | zero =>
      have hsN1 : s (N + 1) = b := by dsimp only [s]; push_cast; field_simp [hN1_pos.ne']; ring
      simpa only [Nat.sub_zero, hsN1] using hr
    | succ d ih =>
      exact hstep _ (by omega)
        ((show N + 1 - (d + 1) + 1 = N + 1 - d by omega) ▸ ih (Nat.le_of_succ_le hd))
  have hs0 : s 0 = a := by dsimp only [s]; simp
  simpa only [Nat.sub_self, hs0] using hind (N + 1) le_rfl

/-- **Locally Lipschitz past push-up lemma.** If `γ` is a future-pointing causal curve on `[a, b]`
lying in an open set `U` on which `g` is locally Lipschitz, and `γ a ∈ I⁺(p)`, then
`γ b ∈ I⁺(p)`. -/
theorem mem_c0TimelikePast_of_causalCurve_in_open_of_isLocallyLipschitzOn
    (hg : g.IsLorentzian) {τ_or : C1TimeOrientation g} {U : Set M}
    (hU : IsOpen U) (hglip : g.IsLocallyLipschitzOn U) {γ : ℝ → M} {a b : ℝ}
    (hγ : IsC0FutureCausalCurveOn τ_or γ a b) (hmaps : MapsTo γ (Icc a b) U) {p : M}
    (hp : γ a ∈ c0TimelikeFuture τ_or p) : γ b ∈ c0TimelikeFuture τ_or p := by
  have hp_b := mem_c0TimelikeFuture_of_causalCurve_in_open_of_isLocallyLipschitzOn hg hU hglip
    hγ.reverse (fun _ ht ↦ hmaps ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (by
      simpa only [add_sub_cancel_right] using (mem_c0TimelikePast_iff _ _ _).mp
        ((mem_c0TimelikeFuture_iff_mem_c0TimelikePast _ _ _).mp hp))
  rw [← mem_c0TimelikePast_iff, add_sub_cancel_left] at hp_b
  exact (mem_c0TimelikeFuture_iff_mem_c0TimelikePast τ_or p (γ b)).mpr hp_b

/-- For locally Lipschitz Lorentzian metrics, `q ∈ J⁺(p)` and `r ∈ I⁺(q)` imply `r ∈ I⁺(p)`. -/
theorem c0TimelikeFuture_c0CausalFuture_subset_of_isLocallyLipschitz
    (hg : g.IsLorentzian) (hglip : g.IsLocallyLipschitz) {τ_or : C1TimeOrientation g}
    {p q r : M} (hpq : q ∈ c0CausalFuture τ_or p) (hqr : r ∈ c0TimelikeFuture τ_or q) :
    r ∈ c0TimelikeFuture τ_or p := by
  rcases (mem_c0CausalFuture_iff _ _ _).mp hpq with rfl | ⟨γ, a, b, hγ, rfl, rfl⟩
  · exact hqr
  · exact mem_c0TimelikeFuture_of_causalCurve_in_open_of_isLocallyLipschitzOn hg isOpen_univ hglip
      hγ (mapsTo_univ _ _) hqr

/-- For locally Lipschitz Lorentzian metrics, `q ∈ I⁺(p)` and `r ∈ J⁺(q)` imply `r ∈ I⁺(p)`. -/
theorem c0CausalFuture_c0TimelikeFuture_subset_of_isLocallyLipschitz
    (hg : g.IsLorentzian) (hglip : g.IsLocallyLipschitz) {τ_or : C1TimeOrientation g}
    {p q r : M} (hpq : q ∈ c0TimelikeFuture τ_or p) (hqr : r ∈ c0CausalFuture τ_or q) :
    r ∈ c0TimelikeFuture τ_or p := by
  rcases (mem_c0CausalFuture_iff _ _ _).mp hqr with rfl | ⟨γ, a, b, hγ, rfl, rfl⟩
  · exact hpq
  · exact mem_c0TimelikePast_of_causalCurve_in_open_of_isLocallyLipschitzOn hg isOpen_univ hglip
      hγ (mapsTo_univ _ _) hpq

/-- For locally Lipschitz Lorentzian metrics, `J⁺(p) ⊆ closure (I⁺(p))`. -/
theorem c0CausalFuture_subset_closure_c0TimelikeFuture_of_isLocallyLipschitz
    (hg : g.IsLorentzian) (hglip : g.IsLocallyLipschitz) (τ_or : C1TimeOrientation g) (p : M) :
    c0CausalFuture τ_or p ⊆ closure (c0TimelikeFuture τ_or p) := fun q hq ↦
  mem_closure_iff.mpr fun V hV hqV ↦
    let ⟨r, hrV, hrq⟩ := mem_closure_iff.mp (self_mem_closure_c0TimelikeFuture τ_or q) V hV hqV
    ⟨r, hrV, c0TimelikeFuture_c0CausalFuture_subset_of_isLocallyLipschitz hg hglip hq hrq⟩

/-- For locally Lipschitz Lorentzian metrics, the almost-everywhere timelike future coincides with
the uniformly timelike future (`I⁺_{a.e.} = I⁺`). -/
theorem c0AETimelikeFuture_eq_c0TimelikeFuture_of_isLocallyLipschitz
    (hg : g.IsLorentzian) (hglip : g.IsLocallyLipschitz) (τ_or : C1TimeOrientation g) (p : M) :
    c0AETimelikeFuture τ_or p = c0TimelikeFuture τ_or p := by
  refine Subset.antisymm ?_ (c0TimelikeFuture_subset_c0AETimelikeFuture τ_or p)
  intro q hq
  obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := (mem_c0AETimelikeFuture_iff τ_or p q).mp hq
  obtain ⟨hfc, hae_tl⟩ := (isC0FutureAETimelikeCurveOn_iff τ_or γ a b).mp hγ
  have hae_fc := ((isC0FutureCausalCurveOn_iff τ_or γ a b).mp hfc).2.2
  have hae_oo : ∀ᵐ t ∂(volume.restrict (Icc a b)), t ∈ Ioo a b ∧
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧
      IsC0FutureTimelikeVector τ_or (γ t) (TauCeti.Manifold.curveVelocity I γ t) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hae_fc,
      ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hae_tl] with
        t ht ⟨hmd, hfc_t⟩ htl
    exact ⟨ht, hmd, (isC0FutureTimelikeVector_iff _ _ _).mpr
      ⟨htl, ((isC0FutureCausalVector_iff _ _ _).mp hfc_t).2⟩⟩
  have hne0 : (volume.restrict (Icc a b)) ≠ 0 := fun h0 ↦ by
    have hvol := congrArg (fun μ : Measure ℝ ↦ μ (Icc a b)) h0
    rw [Measure.restrict_apply_self, Real.volume_Icc] at hvol
    simp only [FunLike.coe_zero, Pi.zero_apply, ENNReal.ofReal_eq_zero] at hvol
    linarith [hfc.lt]
  let _ : NeZero (volume.restrict (Icc a b)) := ⟨hne0⟩
  obtain ⟨t₀, ht₀, hmd₀, htl₀⟩ := hae_oo.exists
  obtain ⟨hev_gt, hev_lt⟩ := mem_c0PiecewiseC1TimelikeFuture_of_hasDerivAt_timelike hmd₀ htl₀
  obtain ⟨s₁, hs₁_fut, hs₁_oo⟩ := (hev_lt.and (Ioo_mem_nhdsLT ht₀.1)).exists
  obtain ⟨s₂, hs₂_fut, hs₂_oo⟩ := (hev_gt.and (Ioo_mem_nhdsGT ht₀.2)).exists
  exact c0CausalFuture_c0TimelikeFuture_subset_of_isLocallyLipschitz hg hglip
    (c0TimelikeFuture_c0CausalFuture_subset_of_isLocallyLipschitz hg hglip
      ((mem_c0CausalFuture_iff _ _ _).mpr (Or.inr ⟨γ, a, s₁,
        hfc.mono le_rfl hs₁_oo.1 (hs₁_oo.2.le.trans ht₀.2.le), rfl, rfl⟩))
      (c0PiecewiseC1TimelikeFuture_subset_c0TimelikeFuture τ_or (γ s₁)
        (mem_c0PiecewiseC1TimelikeFuture_trans hs₁_fut hs₂_fut)))
    ((mem_c0CausalFuture_iff _ _ _).mpr (Or.inr ⟨γ, s₂, b,
      hfc.mono (ht₀.1.le.trans hs₂_oo.1.le) hs₂_oo.2 le_rfl, rfl, rfl⟩))

end LocallyLipschitzPushUp

end Lorentzian

end
