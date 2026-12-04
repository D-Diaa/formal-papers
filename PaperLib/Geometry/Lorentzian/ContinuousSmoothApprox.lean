module

public import PaperLib.Geometry.Lorentzian.ContinuousCausal

import PaperLib.Geometry.Lorentzian.LocallyLipschitzCausal
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Smooth Narrower Lorentzian Approximations and Locally Uniform Timelike Futures

This module establishes narrower metrics, smooth inner Lorentzian approximations with compatible
smooth time orientations, and equivalence of the uniformly timelike and locally uniformly
timelike futures (`I⁺ = \check{I}⁺`) for continuous (`C^0`) Lorentzian metrics on smooth manifolds,
following P. T. Chruściel and J. D. E. Grant (*On Lorentzian causality with continuous metrics*,
Class. Quantum Grav. 29 (2012), 145001):

* Narrower metrics (`IsNarrowerMetric`, `.trans`, `.apply_lt_zero`) and aligned smooth time
  orientations (`exists_timeOrientation_of_narrower`).
* Chruściel--Grant Proposition 1.2 (`exists_smooth_inner_lorentzianMetric`).
* Locally uniformly timelike curves and futures (`IsC0LocallyUniformlyTimelikeCurveOn`,
  `c0LocallyUniformlyTimelikeFuture`) and the equivalence `I⁺ = \check{I}⁺`
  (`c0LocallyUniformlyTimelikeFuture_eq_c0TimelikeFuture`).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold NNReal

namespace Lorentzian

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

private theorem continuousOn_bilin_self_velocityWithin
    (B : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hB : Continuous (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (B x)))
    {γ : ℝ → M} {u v : ℝ} (huv : u < v) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc u v)) :
    ContinuousOn (fun t ↦ B (γ t) (TauCeti.Manifold.curveVelocityWithin I γ (Icc u v) t)
      (TauCeti.Manifold.curveVelocityWithin I γ (Icc u v) t)) (Icc u v) := fun t₀ ht₀ ↦ by
  have hlift := hγ.continuousOn_curveVelocityLiftWithin
    fun t ht ↦ uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (uniqueDiffOn_Icc huv t ht)
  let x₀ := γ t₀; let e := trivializationAt E (fun z : M ↦ TangentSpace I z) x₀
  let V : ℝ → E := fun t ↦ (e (TauCeti.Manifold.curveVelocityLiftWithin I γ (Icc u v) t)).2
  obtain ⟨hG_cont, -, hG_eval⟩ := chartBilin_continuousAt B hB x₀
  have hV_cont : ContinuousWithinAt V (Icc u v) t₀ :=
    (continuousAt_snd.comp (e.continuousAt (by
      rw [e.mem_source, TangentBundle.trivializationAt_baseSet (I := I) x₀,
        TauCeti.Manifold.curveVelocityLiftWithin_proj]
      exact mem_chart_source H x₀))).comp_continuousWithinAt (hlift t₀ ht₀)
  have hpair_cont :
      ContinuousWithinAt (fun t ↦ chartBilin B x₀ (γ t) (V t) (V t)) (Icc u v) t₀ :=
    ((hG_cont.comp_continuousWithinAt (hγ.continuousOn t₀ ht₀)).clm_apply hV_cont).clm_apply
      hV_cont
  have hev : (fun t ↦ chartBilin B x₀ (γ t) (V t) (V t)) =ᶠ[𝓝[Icc u v] t₀]
      (fun t ↦ B (γ t) (TauCeti.Manifold.curveVelocityWithin I γ (Icc u v) t)
        (TauCeti.Manifold.curveVelocityWithin I γ (Icc u v) t)) := by
    filter_upwards [(hγ.continuousOn t₀ ht₀).preimage_mem_nhdsWithin
      (chart_source_mem_nhds H x₀)] with t ht
    have ht_b : γ t ∈ e.baseSet := TangentBundle.trivializationAt_baseSet (I := I) x₀ ▸ ht
    have h1 : e.continuousLinearMapAt ℝ (γ t)
        (TauCeti.Manifold.curveVelocityWithin I γ (Icc u v) t) = V t := by
      simpa only [V, TauCeti.Manifold.curveVelocityLiftWithin_apply] using
        Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e ht_b _
    rw [hG_eval (γ t) ht (V t) (V t), ← h1,
      Trivialization.symmL_continuousLinearMapAt (R := ℝ) e ht_b]
  exact hpair_cont.congr_of_eventuallyEq hev.symm (hev.self_of_nhdsWithin ht₀).symm

private theorem exists_bilin_pos_lower_bound_on_closed_cone [FiniteDimensional ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) {S : Set E} (hS_closed : IsClosed S)
    (hS_smul : ∀ (c : ℝ) z, z ∈ S → c • z ∈ S)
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

end ChartTrivPrivate

section SmoothNarrowerMetrics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-! ### 1. Narrower Continuous Metrics and Compatible Smooth Time Orientations -/

/-- A continuous nondegenerate metric `g₁` is **narrower** than `g₂` (`g₁ ≺ g₂`) if every
nonzero `g₁`-causal tangent vector is strictly `g₂`-timelike. -/
def IsNarrowerMetric (g₁ g₂ : ContinuousNondegenerateMetric I M) : Prop :=
  ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → g₁ x v v ≤ 0 → g₂ x v v < 0

theorem isNarrowerMetric_def (g₁ g₂ : ContinuousNondegenerateMetric I M) :
    IsNarrowerMetric g₁ g₂ ↔
      ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → g₁ x v v ≤ 0 → g₂ x v v < 0 := Iff.rfl

@[simp, grind =]
theorem isNarrowerMetric_iff (g₁ g₂ : ContinuousNondegenerateMetric I M) :
    IsNarrowerMetric g₁ g₂ ↔
      ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → g₁ x v v ≤ 0 → g₂ x v v < 0 := Iff.rfl

theorem IsNarrowerMetric.trans {g₁ g₂ g₃ : ContinuousNondegenerateMetric I M}
    (h₁₂ : IsNarrowerMetric g₁ g₂) (h₂₃ : IsNarrowerMetric g₂ g₃) :
    IsNarrowerMetric g₁ g₃ := fun x v hv0 hv ↦
  (isNarrowerMetric_iff g₂ g₃).mp h₂₃ x v hv0 ((isNarrowerMetric_iff g₁ g₂).mp h₁₂ x v hv0 hv).le

theorem IsNarrowerMetric.apply_lt_zero {g₁ g₂ : ContinuousNondegenerateMetric I M}
    (h : IsNarrowerMetric g₁ g₂) {x : M} {v : TangentSpace I x} (hv0 : v ≠ 0)
    (hv : g₁ x v v ≤ 0) : g₂ x v v < 0 := h x v hv0 hv

private theorem isLorentzian_of_isNarrower [FiniteDimensional ℝ E]
    {g₁ : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g₂ : ContinuousNondegenerateMetric I M} (hg₂ : g₂.IsLorentzian)
    (h_nar : IsNarrowerMetric (ContinuousNondegenerateMetric.ofSmooth g₁) g₂)
    (τ₁ : TauCeti.Manifold.TimeOrientation g₁) :
    (ContinuousNondegenerateMetric.ofSmooth g₁).IsLorentzian := by
  rw [ContinuousNondegenerateMetric.isLorentzian_iff]; intro x
  rw [ContinuousNondegenerateMetric.signature_snd, ContinuousNondegenerateMetric.ofSmooth_apply]
  have hge1 : 1 ≤ _root_.sigNeg (g₁ x).toBilinForm.toQuadraticMap := by
    have hA :
        (-(g₁ x).toBilinForm.toQuadraticMap |>.restrict (Submodule.span ℝ {τ₁ x})).PosDef := by
      rintro ⟨v, hv⟩ hv0; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv
      have hc0 : c ≠ 0 := by rintro rfl; exact hv0 (by ext; simpa using hc.symm)
      rw [QuadraticMap.restrict_apply, neg_apply, LinearMap.BilinMap.toQuadraticMap_apply]
      change 0 < -(g₁ x v v); simp only [← hc, map_smul, smul_apply, smul_eq_mul]
      nlinarith [mul_self_pos.mpr hc0, τ₁.timelike x]
    simpa [finrank_span_singleton (τ₁.apply_ne_zero x)] using
      _root_.le_sigNeg_of_negDef (Q := (g₁ x).toBilinForm.toQuadraticMap) hA
  have hle1 : _root_.sigNeg (g₁ x).toBilinForm.toQuadraticMap ≤ 1 := by
    obtain ⟨V, hVrank, hVneg⟩ := QuadraticForm.exists_submodule_finrank_eq_sigNeg_and_negDef
      (g₁ x).toBilinForm.toQuadraticMap
    have hV_neg₂ : (-(g₂ x).toBilinForm.toQuadraticMap |>.restrict V).PosDef := by
      rintro ⟨v, hv⟩ hv0; have hv1 := hVneg ⟨v, hv⟩ hv0
      rw [QuadraticMap.restrict_apply, neg_apply,
        LinearMap.BilinMap.toQuadraticMap_apply] at hv1 ⊢
      change 0 < -(g₁ x v v) at hv1
      have hv2 := h_nar.apply_lt_zero (fun h0 ↦ hv0 (by ext; exact h0)) (by simpa using hv1.le)
      change 0 < -(g₂ x v v); linarith
    have hsig2 : _root_.sigNeg (g₂ x).toBilinForm.toQuadraticMap = 1 :=
      (ContinuousNondegenerateMetric.signature_snd g₂ x).symm.trans
        ((ContinuousNondegenerateMetric.isLorentzian_iff g₂).mp hg₂ x)
    exact hVrank.symm.trans_le
      ((_root_.le_sigNeg_of_negDef (Q := (g₂ x).toBilinForm.toQuadraticMap) hV_neg₂).trans_eq
        hsig2)
  omega

private theorem apply_timeField_lt_zero_of_segment_timelike [FiniteDimensional ℝ E]
    {g : ContinuousNondegenerateMetric I M} (hg : g.IsLorentzian) (τ_or : C1TimeOrientation g)
    {x : M} {v w : TangentSpace I x} (hv : g x v (τ_or x) < 0)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, g x ((1 - t) • v + t • w) ((1 - t) • v + t • w) < 0) :
    g x w (τ_or x) < 0 := by
  by_contra! hge
  let u : ℝ → E := fun t ↦ (1 - t) • (v : E) + t • (w : E)
  let B : E →L[ℝ] E →L[ℝ] ℝ := g x; let f : ℝ → ℝ := fun t ↦ B (u t) (τ_or x)
  have hu_cont : Continuous u :=
    ((continuous_const.sub continuous_id).smul (continuous_const (y := (v : E)))).add
      (continuous_id.smul (continuous_const (y := (w : E))))
  have hf_cont : ContinuousOn f (Icc 0 1) :=
    (B.continuous₂.comp (hu_cont.prodMk continuous_const)).continuousOn
  have h0 : f 0 ≤ 0 := by
    dsimp only [f, u, B]; simp only [sub_zero, one_smul, zero_smul, add_zero]; exact hv.le
  have h1 : 0 ≤ f 1 := by
    dsimp only [f, u, B]; simp only [sub_self, zero_smul, one_smul, zero_add]; exact hge
  obtain ⟨t₀, ht₀, hft₀⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hf_cont ⟨h0, h1⟩
  have hnn : 0 ≤ g x ((1 - t₀) • v + t₀ • w) ((1 - t₀) • v + t₀ • w) :=
    hg.nonneg_of_ortho_timelike (τ_or.timelike x)
      ((g.apply_comm x (u t₀) (τ_or x)).symm.trans hft₀)
  linarith [hseg t₀ ht₀]

/-- If a smooth Lorentzian metric `g₁` is narrower than a continuous Lorentzian metric `g₂`
equipped with a `C¹` time orientation `τ_or`, then `g₁` admits a global smooth time orientation
`τ₁` aligned into the future cone of `τ_or`. -/
theorem exists_timeOrientation_of_narrower [FiniteDimensional ℝ E]
    [SigmaCompactSpace M] [T2Space M]
    {g₁ : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g₂ : ContinuousNondegenerateMetric I M}
    (hg₁ : (ContinuousNondegenerateMetric.ofSmooth g₁).IsLorentzian) (hg₂ : g₂.IsLorentzian)
    (h_nar : IsNarrowerMetric (ContinuousNondegenerateMetric.ofSmooth g₁) g₂)
    (τ_or : C1TimeOrientation g₂) :
    ∃ τ₁ : TauCeti.Manifold.TimeOrientation g₁, ∀ x : M, g₂ x (τ₁ x) (τ_or x) < 0 := by
  let K : ∀ x : M, Set (TangentSpace I x) :=
    fun x ↦ {v : TangentSpace I x | g₁ x v v < 0 ∧ g₂ x v (τ_or x) < 0}
  have hK_pair : ∀ x : M, ∀ v ∈ K x, ∀ w ∈ K x, g₁ x v w < 0 := by
    intro x v hv w hw; by_contra! hge
    have hseg₁ : ∀ t ∈ Icc (0 : ℝ) 1,
        g₁ x ((1 - t) • v + t • (-w)) ((1 - t) • v + t • (-w)) < 0 := fun t ht ↦ by
      have hexp : g₁ x ((1 - t) • v + t • (-w)) ((1 - t) • v + t • (-w)) =
          (1 - t) ^ 2 * g₁ x v v - 2 * t * (1 - t) * g₁ x v w + t ^ 2 * g₁ x w w := by
        simp only [map_add, map_smul, map_neg, add_apply, smul_apply, neg_apply, smul_eq_mul,
          g₁.apply_comm x w v]; ring
      rcases lt_or_eq_of_le ht.1 with ht0 | rfl
      · nlinarith only [hexp, mul_nonneg (by nlinarith only [ht.1, ht.2] : 0 ≤ 2 * t * (1 - t)) hge,
          mul_neg_of_pos_of_neg (sq_pos_of_pos ht0) hw.1,
          mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1 - t)) hv.1.le]
      · simpa only [sub_zero, one_smul, zero_smul, add_zero] using hv.1
    have hneg_w := apply_timeField_lt_zero_of_segment_timelike hg₂ τ_or hv.2 fun t ht ↦
      h_nar.apply_lt_zero (fun h0 ↦ by have hlt := hseg₁ t ht; rw [h0] at hlt; simp at hlt)
        (by simpa using (hseg₁ t ht).le)
    simp only [map_neg, neg_apply] at hneg_w; linarith [hw.2]
  have hK_conv : ∀ x : M, Convex ℝ (K x) := fun x v hv w hw a b ha hb hab ↦ by
    have hvw := hK_pair x v hv w hw; refine ⟨?_, ?_⟩
    · have hexp : g₁ x (a • v + b • w) (a • v + b • w) =
          a ^ 2 * g₁ x v v + 2 * a * b * g₁ x v w + b ^ 2 * g₁ x w w := by
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, g₁.apply_comm x w v]; ring
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · obtain rfl : b = 1 := by linarith
        simpa only [zero_smul, one_smul, zero_add] using hw.1
      · nlinarith only [hexp,
          mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * a * b) hvw.le,
          mul_neg_of_pos_of_neg (sq_pos_of_pos ha_pos) hv.1,
          mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) hw.1.le]
    · simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · obtain rfl : b = 1 := by linarith
        simpa using hw.2
      · nlinarith [mul_neg_of_pos_of_neg ha_pos hv.2, mul_nonpos_of_nonneg_of_nonpos hb hw.2.le]
  have hK_loc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ (s_loc : (x : M) → TangentSpace I x),
      CMDiff[U] (⊤ : ℕ∞) (T% s_loc) ∧ ∀ y ∈ U, s_loc y ∈ K y := fun x₀ ↦ by
    obtain ⟨V, hVrank, hVneg⟩ := QuadraticForm.exists_submodule_finrank_eq_sigNeg_and_negDef
      (g₁ x₀).toBilinForm.toQuadraticMap
    have hsig1 : _root_.sigNeg (g₁ x₀).toBilinForm.toQuadraticMap = 1 := by
      simpa [ContinuousNondegenerateMetric.signature_snd] using
        (ContinuousNondegenerateMetric.isLorentzian_iff _).mp hg₁ x₀
    obtain ⟨v_raw, hv_mem, hv_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := V)
      fun h0 ↦ by rw [h0, finrank_bot] at hVrank; omega
    have hv_neg1 : g₁ x₀ v_raw v_raw < 0 := by
      have h1 := hVneg ⟨v_raw, hv_mem⟩ (by simp [hv_ne0])
      rw [QuadraticMap.restrict_apply, neg_apply, LinearMap.BilinMap.toQuadraticMap_apply] at h1
      change 0 < -(g₁ x₀ v_raw v_raw) at h1; linarith
    have hv_ortho_ne : g₂ x₀ v_raw (τ_or x₀) ≠ 0 := fun h0 ↦ by
      have := hg₂.nonneg_of_ortho_timelike (τ_or.timelike x₀)
        ((g₂.apply_comm x₀ v_raw (τ_or x₀)).symm.trans h0)
      linarith [h_nar.apply_lt_zero hv_ne0 (by simpa using hv_neg1.le)]
    obtain ⟨v₀, hv₀_1, hv₀_2⟩ : ∃ v₀ : TangentSpace I x₀,
        g₁ x₀ v₀ v₀ < 0 ∧ g₂ x₀ v₀ (τ_or x₀) < 0 := by
      rcases lt_or_gt_of_ne hv_ortho_ne with hlt | hgt
      · exact ⟨v_raw, hv_neg1, hlt⟩
      · exact ⟨-v_raw, by simpa using hv_neg1, by simp only [map_neg, neg_apply]; linarith⟩
    let v₀E : E := v₀; let e := trivializationAt E (fun z : M ↦ TangentSpace I z) x₀
    let s_loc : (x : M) → TangentSpace I x := fun x ↦ e.symm x v₀E
    have hs_smooth : CMDiff[e.baseSet] (⊤ : ℕ∞) (T% s_loc) :=
      e.contMDiffOn_section_baseSet_iff.2 <| (contMDiffOn_const (c := v₀E)).congr fun y hy ↦ by
        dsimp only [s_loc]; rw [e.apply_mk_symm hy]
    let G₁ := chartBilin (fun z ↦ g₁ z) x₀; let G₂ := chartBilin (fun z ↦ g₂ z) x₀
    let Te := chartTimeField τ_or x₀
    obtain ⟨hG₁_cont, hG₁0, hG₁_eval⟩ :=
      chartBilin_continuousAt (fun z ↦ g₁ z) g₁.contMDiff.continuous x₀
    obtain ⟨hG₂_cont, hG₂0, hG₂_eval⟩ := chartBilin_continuousAt (fun z ↦ g₂ z) g₂.continuous x₀
    obtain ⟨hTe_cont, hTe0, hTe_eval⟩ := chartTimeField_continuousAt τ_or x₀
    have hev : ∀ᶠ x in 𝓝 x₀, x ∈ (chartAt H x₀).source ∧
        G₁ x v₀E v₀E < 0 ∧ G₂ x v₀E (Te x) < 0 := by
      filter_upwards [chart_source_mem_nhds H x₀,
        ((hG₁_cont.clm_apply (continuousAt_const (y := v₀E))).clm_apply
          (continuousAt_const (y := v₀E))).eventually
          (Iio_mem_nhds <| by
            change G₁ x₀ v₀E v₀E < 0; rw [show G₁ x₀ = g₁ x₀ from hG₁0]; exact hv₀_1),
        ((hG₂_cont.clm_apply (continuousAt_const (y := v₀E))).clm_apply hTe_cont).eventually
          (Iio_mem_nhds <| by
            change G₂ x₀ v₀E (Te x₀) < 0
            rw [show G₂ x₀ = g₂ x₀ from hG₂0, show Te x₀ = (τ_or.timeField x₀ : E) from hTe0]
            exact hv₀_2)] with x h1 h2 h3
      exact ⟨h1, h2, h3⟩
    refine ⟨e.baseSet ∩ {x : M | x ∈ (chartAt H x₀).source ∧
        G₁ x v₀E v₀E < 0 ∧ G₂ x v₀E (Te x) < 0},
      inter_mem (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ x₀)) hev,
      s_loc, hs_smooth.mono inter_subset_left, fun y hy ↦ ?_⟩
    have hSy : e.symmL ℝ y v₀E = s_loc y := Trivialization.symmL_apply (R := ℝ) e hy.1 v₀E
    exact ⟨by rw [← hSy, ← hG₁_eval y hy.2.1 v₀E v₀E]; exact hy.2.2.1,
      by rw [← hSy, ← hTe_eval y hy.2.1, ← hG₂_eval y hy.2.1 v₀E (Te y)]; exact hy.2.2.2⟩
  obtain ⟨τ_sec, hτ_mem⟩ := exists_contMDiffSection_forall_mem_convex_of_local I
    (fun x : M ↦ TangentSpace I x) K hK_conv hK_loc
  exact ⟨⟨τ_sec, fun x ↦ (hτ_mem x).1⟩, fun x ↦ (hτ_mem x).2⟩

/-! ### 2. Smooth Inner Lorentzian Approximations (Chruściel--Grant Proposition 1.2) -/

private theorem bilin_cauchy_schwarz (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB_symm : ∀ u v, B u v = B v u) (hB_nn : ∀ u, 0 ≤ B u u) (u v : E) :
    |B u v| ≤ Real.sqrt (B u u) * Real.sqrt (B v v) := by
  have hsq : B u v ^ 2 ≤ B u u * B v v := by
    by_cases hu0 : B u u = 0
    · have h0 (t : ℝ) : 0 ≤ 2 * t * B u v + B v v := by
        have h := hB_nn (t • u + v)
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hu0, mul_zero,
          zero_add, hB_symm v u] at h; linarith
      have huv0 : B u v = 0 := by
        by_contra hne
        have := h0 (-(B v v + 1) / (2 * B u v))
        rw [show 2 * (-(B v v + 1) / (2 * B u v)) * B u v + B v v = -1 by
          field_simp [hne]; ring] at this; linarith
      rw [huv0, hu0]; norm_num
    · have hu_pos : 0 < B u u := lt_of_le_of_ne (hB_nn u) (Ne.symm hu0)
      set t : ℝ := -B u v / B u u; have h := hB_nn (t • u + v)
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hB_symm v u] at h
      have hc : (t * (t * B u u) + (t * B u v + (t * B u v + B v v))) * B u u =
          B u u * B v v - B u v ^ 2 := by dsimp only [t]; field_simp [hu_pos.ne']; ring
      nlinarith
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_mul (hB_nn u)] using Real.sqrt_le_sqrt hsq

private theorem inner_approx_convex {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (ε : ℝ) (x : M) :
    Convex ℝ {B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ |
      B.toBilinForm.IsSymm ∧ B (τ_or x) (τ_or x) < 0 ∧
      (∀ v : TangentSpace I x, v ≠ 0 → g x v v < B v v) ∧
      (∀ u v : TangentSpace I x, |B u v - g x u v| ≤
        (5 / 6 : ℝ) * ε * Real.sqrt (g_R.inner x u u) * Real.sqrt (g_R.inner x v v))} := by
  intro B₁ hB₁ B₂ hB₂ a b ha hb hab
  refine ⟨⟨fun u v ↦ ?_⟩, ?_, fun v hv0 ↦ ?_, fun u v ↦ ?_⟩
  · simpa only [ContinuousLinearMap.toBilinForm_apply, add_apply, smul_apply, smul_eq_mul] using
      congrArg₂ (fun r₁ r₂ ↦ a * r₁ + b * r₂) (hB₁.1.eq u v) (hB₂.1.eq u v)
  · simp only [add_apply, smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · obtain rfl : b = 1 := by linarith
      simpa using hB₂.2.1
    · nlinarith [mul_neg_of_pos_of_neg ha_pos hB₁.2.1,
        mul_nonpos_of_nonneg_of_nonpos hb hB₂.2.1.le]
  · simp only [add_apply, smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · obtain rfl : b = 1 := by linarith
      simpa using hB₂.2.2.1 v hv0
    · linarith [mul_lt_mul_of_pos_left (hB₁.2.2.1 v hv0) ha_pos,
        mul_le_mul_of_nonneg_left (hB₂.2.2.1 v hv0).le hb,
        show (a + b) * g x v v = g x v v by rw [hab, one_mul]]
  · simp only [add_apply, smul_apply, smul_eq_mul]
    rw [show a * B₁ u v + b * B₂ u v - g x u v =
        a * (B₁ u v - g x u v) + b * (B₂ u v - g x u v) by
      nth_rw 1 [show g x u v = (a + b) * g x u v by rw [hab, one_mul]]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hB₁.2.2.2 u v) ha)
      (mul_le_mul_of_nonneg_left (hB₂.2.2.2 u v) hb)).trans_eq (by rw [← add_mul, hab, one_mul])

private theorem inner_approx_nondeg_and_lorentzian [FiniteDimensional ℝ E]
    {g : ContinuousNondegenerateMetric I M} (hg : g.IsLorentzian) (τ_or : C1TimeOrientation g)
    (s : Cₛ^∞⟮I; E →L[ℝ] E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ⟯)
    (hs_symm : ∀ x, (s x).toBilinForm.IsSymm)
    (hs_tl : ∀ x, s x (τ_or x) (τ_or x) < 0)
    (hs_gt : ∀ x, ∀ v : TangentSpace I x, v ≠ 0 → g x v v < s x v v) :
    (∀ x : M, (s x).toBilinForm.Nondegenerate) ∧
      ∀ (hs_nond : ∀ x : M, (s x).toBilinForm.Nondegenerate),
        let g_check : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M) :=
          { toContMDiffSection := s, symm := hs_symm, nondegenerate := hs_nond }
        (ContinuousNondegenerateMetric.ofSmooth g_check).IsLorentzian ∧
          IsNarrowerMetric (ContinuousNondegenerateMetric.ofSmooth g_check) g := by
  have hs_nond : ∀ x : M, (s x).toBilinForm.Nondegenerate := fun x ↦
    LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun u hu ↦ by
      by_contra hu0
      let T : TangentSpace I x := τ_or x; let c : ℝ := g x T u / g x T T
      let w : TangentSpace I x := u - c • T
      have hw_perp : g x T w = 0 := by
        simp only [w, map_sub, map_smul, smul_eq_mul, c]
        rw [div_mul_cancel₀ _ (τ_or.timelike x).ne, sub_self]
      have hu_eq : u = c • T + w := by simp [w]
      have hval := hu (c • T - w)
      have hswT : s x w T = s x T w := (hs_symm x).eq w T
      have hexp : (s x).toBilinForm u (c • T - w) = c ^ 2 * s x T T - s x w w := by
        change s x u (c • T - w) = _; rw [hu_eq]
        simp only [map_add, map_sub, map_smul, add_apply, smul_apply, smul_eq_mul, hswT]; ring
      rw [hexp] at hval
      by_cases hw0 : w = 0
      · have hc0 : c ≠ 0 := fun h0 ↦ hu0 (by rw [hu_eq, hw0, h0, zero_smul, add_zero])
        rw [hw0, map_zero, sub_zero] at hval
        linarith [mul_neg_of_pos_of_neg (sq_pos_iff.mpr hc0) (hs_tl x)]
      · have := (hg.pos_of_ortho_timelike (τ_or.timelike x) hw_perp hw0).trans (hs_gt x w hw0)
        linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) (hs_tl x).le]
  refine ⟨hs_nond, fun hnond ↦ ?_⟩
  let g_check : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M) :=
    { toContMDiffSection := s, symm := hs_symm, nondegenerate := hnond }
  have hlor : (ContinuousNondegenerateMetric.ofSmooth g_check).IsLorentzian := by
    rw [ContinuousNondegenerateMetric.isLorentzian_iff]; intro x
    rw [ContinuousNondegenerateMetric.signature_snd, ContinuousNondegenerateMetric.ofSmooth_apply]
    let T : TangentSpace I x := τ_or x
    let A : Submodule ℝ (TangentSpace I x) := Submodule.span ℝ {T}
    let W : Submodule ℝ (TangentSpace I x) := LinearMap.ker (g x T).toLinearMap
    have hAW : IsCompl A W := isCompl_iff.mpr ⟨by
      rw [Submodule.disjoint_def]; intro v hv hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_smul, smul_eq_mul, W] at hw
      rcases mul_eq_zero.mp hw with rfl | hT0
      · exact zero_smul _ _
      · exact absurd hT0 (τ_or.timelike x).ne, by
      rw [codisjoint_iff, eq_top_iff]; intro v _
      let c : ℝ := g x T v / g x T T; rw [show v = c • T + (v - c • T) by abel]
      refine Submodule.add_mem_sup
        (Submodule.smul_mem A c (Submodule.mem_span_singleton_self T)) ?_
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, map_smul, smul_eq_mul,
        c, W]
      rw [div_mul_cancel₀ _ (τ_or.timelike x).ne, sub_self]⟩
    have hA_neg : (-(g_check x).toBilinForm.toQuadraticMap |>.restrict A).PosDef := by
      rintro ⟨v, hv⟩ hv0; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv
      have hc0 : c ≠ 0 := by rintro rfl; exact hv0 (by ext; simpa using hc.symm)
      rw [QuadraticMap.restrict_apply, neg_apply, LinearMap.BilinMap.toQuadraticMap_apply]
      change 0 < -(g_check x v v); simp only [← hc, map_smul, smul_apply, smul_eq_mul]
      change 0 < -(c * (c * s x T T)); nlinarith [mul_self_pos.mpr hc0, hs_tl x]
    have hW_nn : ∀ w ∈ W, 0 ≤ (g_check x).toBilinForm.toQuadraticMap w := fun w hw ↦ by
      rw [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply]
      by_cases hw0 : w = 0
      · subst hw0; simp
      · exact ((hg.pos_of_ortho_timelike (τ_or.timelike x) (by simpa [W] using hw) hw0).trans
          (hs_gt x w hw0)).le
    rw [QuadraticForm.sigNeg_eq_finrank_of_isCompl_of_negDef _ hAW hA_neg hW_nn,
      finrank_span_singleton (τ_or.apply_ne_zero x)]
  refine ⟨hlor, (isNarrowerMetric_iff _ _).mpr fun x v hv0 hv ↦ ?_⟩
  rw [ContinuousNondegenerateMetric.ofSmooth_apply] at hv; exact (hs_gt x v hv0).trans_le hv

/-- **Chruściel--Grant Proposition 1.2 (smooth narrower Lorentzian approximations).**
Given a continuous Lorentzian metric `g` with `C¹` time orientation `τ_or`, a smooth Riemannian
metric `g_R`, and `ε > 0`, there exist a smooth Lorentzian metric `g_check` and a smooth time
orientation `τ_check` such that `g_check` is narrower than `g`, `τ_check` is future-aligned with
`τ_or`, `g x v v < g_check x v v` for all nonzero `v`, and `|g_check - g| ≤ (5 / 6) ε` with
respect to `g_R`. -/
theorem exists_smooth_inner_lorentzianMetric [FiniteDimensional ℝ E]
    [SigmaCompactSpace M] [T2Space M]
    {g : ContinuousNondegenerateMetric I M} (hg : g.IsLorentzian) (τ_or : C1TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (g_check : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
      (τ_check : TauCeti.Manifold.TimeOrientation g_check),
      (ContinuousNondegenerateMetric.ofSmooth g_check).IsLorentzian ∧
      IsNarrowerMetric (ContinuousNondegenerateMetric.ofSmooth g_check) g ∧
      (∀ x : M, g x (τ_check x) (τ_or x) < 0) ∧
      (∀ x : M, ∀ v : TangentSpace I x, v ≠ 0 → g x v v < g_check x v v) ∧
      (∀ x : M, ∀ u v : TangentSpace I x,
        |g_check x u v - g x u v| ≤
          (5 / 6 : ℝ) * ε * Real.sqrt (g_R.inner x u u) * Real.sqrt (g_R.inner x v v)) := by
  let _ : ∀ b : M, TopologicalSpace (TangentSpace I b →L[ℝ] ℝ) := fun _ ↦ inferInstance
  let _ : ∀ b : M, ContinuousAdd (TangentSpace I b →L[ℝ] ℝ) := fun _ ↦ inferInstance
  let t : ∀ x : M, Set (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) := fun x ↦ {B |
    B.toBilinForm.IsSymm ∧ B (τ_or x) (τ_or x) < 0 ∧
    (∀ v : TangentSpace I x, v ≠ 0 → g x v v < B v v) ∧
    (∀ u v : TangentSpace I x, |B u v - g x u v| ≤
      (5 / 6 : ℝ) * ε * Real.sqrt (g_R.inner x u u) * Real.sqrt (g_R.inner x v v))}
  have ht_loc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀,
      ∃ (s_loc : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ),
        ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) (⊤ : ℕ∞)
          (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (s_loc x)) U ∧
          ∀ y ∈ U, s_loc y ∈ t y := fun x₀ ↦ by
    let e := trivializationAt E (fun z : M ↦ TangentSpace I z) x₀
    let gE : E →L[ℝ] E →L[ℝ] ℝ := g x₀; let gRE : E →L[ℝ] E →L[ℝ] ℝ := g_R.inner x₀
    let T₀ : E := τ_or.timeField x₀; let a₀ : ℝ := -gE T₀ T₀
    have ha₀ : 0 < a₀ := neg_pos.mpr (τ_or.timelike x₀)
    have hgRE_nn : ∀ w : E, 0 ≤ gRE w w := fun w ↦ by
      by_cases hw : w = 0 <;> [simp [hw]; exact (g_R.pos x₀ w hw).le]
    obtain ⟨m_R, hmR_pos, hmR⟩ := exists_bilin_pos_lower_bound_on_closed_cone gRE isClosed_univ
      (fun _ _ _ ↦ trivial) (fun z _ hz ↦ g_R.pos x₀ z hz)
    let η : ℝ := min (ε / 2) (a₀ / (2 * (gRE T₀ T₀ + 1)))
    have hη_pos : 0 < η := lt_min (by positivity) (div_pos ha₀ (by linarith [hgRE_nn T₀]))
    let φ_η : E →L[ℝ] E →L[ℝ] ℝ := gE + η • gRE
    let s_loc : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := fun x ↦
      (ContinuousLinearMap.precomp ℝ (e.continuousLinearMapAt ℝ x)).comp
        (φ_η.comp (e.continuousLinearMapAt ℝ x))
    have hs_smooth : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) (⊤ : ℕ∞)
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (s_loc x)) e.baseSet :=
      TauCeti.Manifold.contMDiffOn_trivializationAt_pullbackForm (n := ⊤)
        (E := fun x : M ↦ TangentSpace I x) φ_η x₀
    let G := chartBilin (fun z ↦ g z) x₀; let G_R := chartBilin (fun z ↦ g_R.inner z) x₀
    let Te := chartTimeField τ_or x₀
    obtain ⟨hG_cont, hG0, hG_eval⟩ := chartBilin_continuousAt (fun z ↦ g z) g.continuous x₀
    obtain ⟨hGR_cont, hGR0, hGR_eval⟩ :=
      chartBilin_continuousAt (fun z ↦ g_R.inner z) g_R.contMDiff.continuous x₀
    obtain ⟨hTe_cont, hTe0, _⟩ := chartTimeField_continuousAt τ_or x₀
    let δ_G : ℝ := min (η * m_R / 2) (ε * m_R / 12)
    have hδG_pos : 0 < δ_G := lt_min (by positivity) (by positivity)
    have hfT0 : φ_η T₀ T₀ < 0 := by
      have hden : (0 : ℝ) < gRE T₀ T₀ + 1 := by linarith [hgRE_nn T₀]
      have h1 : η * gRE T₀ T₀ ≤ a₀ / 2 := (mul_le_mul (min_le_right _ _)
        (by linarith : gRE T₀ T₀ ≤ gRE T₀ T₀ + 1) (hgRE_nn T₀) (by positivity)).trans_eq
        (by field_simp [hden.ne'])
      simp only [φ_η, add_apply, smul_apply, smul_eq_mul]; dsimp only [a₀] at h1 ha₀; linarith
    have hev : ∀ᶠ z in 𝓝 x₀, z ∈ (chartAt H x₀).source ∧
        ‖G z - gE‖ < δ_G ∧ ‖G_R z - gRE‖ < m_R / 4 ∧ φ_η (Te z) (Te z) < 0 := by
      have hG_t : Tendsto G (𝓝 x₀) (𝓝 gE) := (show G x₀ = gE from hG0) ▸ hG_cont.tendsto
      have hGR_t : Tendsto G_R (𝓝 x₀) (𝓝 gRE) := (show G_R x₀ = gRE from hGR0) ▸ hGR_cont.tendsto
      filter_upwards [chart_source_mem_nhds H x₀, Metric.tendsto_nhds.mp hG_t δ_G hδG_pos,
        Metric.tendsto_nhds.mp hGR_t (m_R / 4) (by positivity),
        (((continuousAt_const (y := φ_η)).clm_apply hTe_cont).clm_apply hTe_cont).eventually
          (Iio_mem_nhds <| by
            change φ_η (Te x₀) (Te x₀) < 0; rw [show Te x₀ = T₀ from hTe0]; exact hfT0)] with
          z h1 h2 h3 h4
      simp only [dist_eq_norm] at h2 h3; exact ⟨h1, h2, h3, h4⟩
    refine ⟨e.baseSet ∩ {z : M | z ∈ (chartAt H x₀).source ∧
        ‖G z - gE‖ < δ_G ∧ ‖G_R z - gRE‖ < m_R / 4 ∧ φ_η (Te z) (Te z) < 0},
      inter_mem (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ x₀)) hev,
      s_loc, hs_smooth.mono inter_subset_left, fun y ⟨hy_base, hy_src, hy_G, hy_GR, hy_T⟩ ↦ ?_⟩
    let L_y : TangentSpace I y →L[ℝ] E := e.continuousLinearMapAt ℝ y
    have hsym : ∀ u : TangentSpace I y, e.symmL ℝ y (L_y u) = u :=
      Trivialization.symmL_continuousLinearMapAt (R := ℝ) e hy_base
    have hs_eval (u v : TangentSpace I y) : s_loc y u v = φ_η (L_y u) (L_y v) := rfl
    have hG_y (u v : TangentSpace I y) : g y u v = G y (L_y u) (L_y v) := by
      rw [hG_eval y hy_src, hsym, hsym]
    have hGR_y (u v : TangentSpace I y) : g_R.inner y u v = G_R y (L_y u) (L_y v) := by
      rw [hGR_eval y hy_src, hsym, hsym]
    have hGR_lb (w : E) : (3 / 4 : ℝ) * gRE w w ≤ G_R y w w := by
      linarith only [(abs_le.mp (bilin_sub_apply_sq_le hy_GR.le w)).1, hmR w trivial]
    refine ⟨⟨fun a b ↦ ?_⟩, ?_, fun v hv0 ↦ ?_, fun u v ↦ ?_⟩
    · simp only [ContinuousLinearMap.toBilinForm_apply, hs_eval, φ_η, add_apply, smul_apply,
        smul_eq_mul]
      rw [show gE (L_y a) (L_y b) = gE (L_y b) (L_y a) from g.apply_comm x₀ _ _,
        show gRE (L_y a) (L_y b) = gRE (L_y b) (L_y a) from g_R.symm x₀ _ _]
    · rw [hs_eval, Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hy_base _]
      exact hy_T
    · have hLv0 : L_y v ≠ 0 := fun h0 ↦ hv0 <| by
        have h1 := hsym v; rw [show L_y v = 0 from h0, map_zero] at h1; exact h1.symm
      have hδG_lt : δ_G < η * m_R := (min_le_left _ _).trans_lt (half_lt_self (by positivity))
      have hgap : gE (L_y v) (L_y v) + η * gRE (L_y v) (L_y v) - G y (L_y v) (L_y v) ≥
          (η * m_R - δ_G) * ‖L_y v‖ ^ 2 := by
        linarith only [(abs_le.mp (bilin_sub_apply_sq_le hy_G.le (L_y v))).2,
          mul_le_mul_of_nonneg_left (hmR (L_y v) trivial) hη_pos.le]
      rw [hG_y, hs_eval]; simp only [φ_η, add_apply, smul_apply, smul_eq_mul]
      linarith only [hgap, mul_pos (sub_pos.mpr hδG_lt) (sq_pos_of_pos (norm_pos_iff.mpr hLv0))]
    · rw [hs_eval, hG_y, hGR_y, hGR_y]; simp only [φ_η, add_apply, smul_apply, smul_eq_mul]
      rw [show gE (L_y u) (L_y v) + η * gRE (L_y u) (L_y v) - G y (L_y u) (L_y v) =
        (gE (L_y u) (L_y v) - G y (L_y u) (L_y v)) + η * gRE (L_y u) (L_y v) by ring]
      let nr : E → ℝ := fun w ↦ Real.sqrt (G_R y w w)
      have hnorm_le (w : E) : ‖w‖ ≤ Real.sqrt (4 / (3 * m_R)) * nr w := by
        have h1 : ‖w‖ ^ 2 ≤ (4 / (3 * m_R)) * G_R y w w := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          linarith [hmR w trivial, hGR_lb w]
        exact (Real.sqrt_sq (norm_nonneg w)).symm.trans_le
          ((Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_mul (by positivity) _))
      have hsqrt_re (w : E) : Real.sqrt (gRE w w) ≤ (2 / Real.sqrt 3) * nr w :=
        (Real.sqrt_le_sqrt (by linarith [hGR_lb w] : gRE w w ≤ (4 / 3 : ℝ) * G_R y w w)).trans_eq
          (by rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num),
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
      have hterm1 : |η * gRE (L_y u) (L_y v)| ≤ (2 / 3 : ℝ) * ε * nr (L_y u) * nr (L_y v) := by
        rw [abs_mul, abs_of_pos hη_pos]
        have hcs := (bilin_cauchy_schwarz gRE (g_R.symm x₀) hgRE_nn (L_y u) (L_y v)).trans
          (mul_le_mul (hsqrt_re _) (hsqrt_re _) (Real.sqrt_nonneg _) (by positivity))
        refine (mul_le_mul (min_le_left _ _) hcs (abs_nonneg _) (by positivity)).trans_eq ?_
        have h23 : (2 / Real.sqrt 3) ^ 2 = (4 / 3 : ℝ) := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        rw [show (ε / 2) *
              (((2 / Real.sqrt 3) * nr (L_y u)) * ((2 / Real.sqrt 3) * nr (L_y v))) =
            (ε / 2) * (2 / Real.sqrt 3) ^ 2 * nr (L_y u) * nr (L_y v) by ring, h23]; ring
      have hterm2 : |gE (L_y u) (L_y v) - G y (L_y u) (L_y v)| ≤
          (1 / 6 : ℝ) * ε * nr (L_y u) * nr (L_y v) := by
        have h3 : |gE (L_y u) (L_y v) - G y (L_y u) (L_y v)| ≤ δ_G * ‖L_y u‖ * ‖L_y v‖ := by
          rw [abs_sub_comm]
          exact (bilin_sub_norm_apply_le (G y) gE (L_y u) (L_y v)).trans (by gcongr)
        have hδG_mR : δ_G * (4 / (3 * m_R)) ≤ (1 / 6 : ℝ) * ε :=
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
            ((show (ε * m_R / 12) * (4 / (3 * m_R)) = ε / 9 by
              field_simp [hmR_pos.ne']; ring).trans_le (by linarith))
        have h4 : δ_G * ‖L_y u‖ * ‖L_y v‖ ≤
            δ_G * (Real.sqrt (4 / (3 * m_R)) ^ 2) * nr (L_y u) * nr (L_y v) :=
          (by gcongr <;> exact hnorm_le _ : δ_G * ‖L_y u‖ * ‖L_y v‖ ≤
            δ_G * (Real.sqrt (4 / (3 * m_R)) * nr (L_y u)) *
              (Real.sqrt (4 / (3 * m_R)) * nr (L_y v))).trans_eq (by ring)
        rw [Real.sq_sqrt (by positivity)] at h4
        exact (h3.trans h4).trans (by gcongr)
      exact (abs_add_le _ _).trans ((add_le_add hterm2 hterm1).trans_eq (by ring))
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local I
    (F_fiber := E →L[ℝ] E →L[ℝ] ℝ)
    (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    t (inner_approx_convex τ_or g_R ε) ht_loc
  obtain ⟨hs_nond, hmain⟩ := inner_approx_nondeg_and_lorentzian hg τ_or s
    (fun x ↦ (hs x).1) (fun x ↦ (hs x).2.1) (fun x ↦ (hs x).2.2.1)
  let g_check : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M) :=
    { toContMDiffSection := s, symm := fun x ↦ (hs x).1, nondegenerate := hs_nond }
  obtain ⟨hg_check_lor, h_nar⟩ := hmain hs_nond
  obtain ⟨τ_check, hτ_or⟩ := exists_timeOrientation_of_narrower hg_check_lor hg h_nar τ_or
  exact ⟨g_check, τ_check, hg_check_lor, h_nar, hτ_or, fun x v hv0 ↦ (hs x).2.2.1 v hv0,
    fun x u v ↦ (hs x).2.2.2 u v⟩

/-! ### 3. Locally Uniformly Timelike Curves and `I⁺ = \check{I}⁺` -/

/-- Every future-pointing causal vector for a narrower smooth Lorentzian metric `g_check`
whose time orientation `τ_check` is future-aligned with `τ_or` is a future-pointing `g`-timelike
vector. -/
theorem isC0FutureTimelikeVector_of_isNarrower_isFutureCausalVector [FiniteDimensional ℝ E]
    {g : ContinuousNondegenerateMetric I M} (hg : g.IsLorentzian)
    {g_check : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ_check : TauCeti.Manifold.TimeOrientation g_check} {τ_or : C1TimeOrientation g}
    (h_nar : IsNarrowerMetric (ContinuousNondegenerateMetric.ofSmooth g_check) g)
    (h_or : ∀ x : M, g x (τ_check x) (τ_or x) < 0)
    {x : M} {v : TangentSpace I x} (hv : TauCeti.Manifold.IsFutureCausalVector τ_check x v) :
    IsC0FutureTimelikeVector τ_or x v := by
  have hg_check_lor := isLorentzian_of_isNarrower hg h_nar τ_check
  have hgv_neg : g x v v < 0 := h_nar.apply_lt_zero hv.ne_zero
    (by simpa using ((TauCeti.Manifold.isFutureCausalVector_iff τ_check x v).mp hv).1)
  rw [isC0FutureTimelikeVector_iff]; refine ⟨hgv_neg, ?_⟩
  let τ' := C1TimeOrientation.ofSmooth τ_check
  have hv_c0 : IsC0FutureCausalVector τ' x v :=
    (isC0FutureCausalVector_ofSmooth_iff τ_check x v).mpr hv
  have hτ_c0 : IsC0FutureCausalVector τ' x (τ_check x) := by
    simpa [τ'] using (τ'.isC0FutureTimelikeVector_self x).isC0FutureCausalVector
  refine apply_timeField_lt_zero_of_segment_timelike hg τ_or (h_or x) fun t ht ↦ ?_
  have hu_fc : IsC0FutureCausalVector τ' x ((1 - t) • (τ_check x) + t • v) := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa only [sub_zero, one_smul, zero_smul, add_zero] using hτ_c0
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · simpa only [sub_self, zero_smul, one_smul, zero_add] using hv_c0
      · exact hg_check_lor.isC0FutureCausalVector_add
          (hτ_c0.smul (sub_pos.mpr ht1)) (hv_c0.smul ht0)
  exact h_nar.apply_lt_zero hu_fc.ne_zero
    (by simpa using ((isC0FutureCausalVector_iff τ' x _).mp hu_fc).1)

/-- A curve `γ : ℝ → M` is **locally uniformly future-pointing timelike** on `[a, b]` for `g` and
`τ_or` if there exists a smooth Lorentzian metric `g_check` narrower than `g` with compatible
smooth time orientation `τ_check` such that `γ` is locally Lipschitz and almost-everywhere
`τ_check`-future-timelike on `[a, b]`. -/
def IsC0LocallyUniformlyTimelikeCurveOn {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g) (γ : ℝ → M) (a b : ℝ) : Prop :=
  ∃ (g_check : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (τ_check : TauCeti.Manifold.TimeOrientation g_check),
    (ContinuousNondegenerateMetric.ofSmooth g_check).IsLorentzian ∧
    IsNarrowerMetric (ContinuousNondegenerateMetric.ofSmooth g_check) g ∧
    (∀ x, g x (τ_check x) (τ_or x) < 0) ∧
    a < b ∧ TauCeti.Manifold.IsLocalLipschitzCurveOn I γ (Icc a b) ∧
    ∀ᵐ t ∂(volume.restrict (Icc a b)), MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧
      TauCeti.Manifold.IsFutureTimelikeVector τ_check (γ t) (TauCeti.Manifold.curveVelocity I γ t)

theorem isC0LocallyUniformlyTimelikeCurveOn_def {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g) (γ : ℝ → M) (a b : ℝ) :
    IsC0LocallyUniformlyTimelikeCurveOn τ_or γ a b ↔
      ∃ (g_check : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
        (τ_check : TauCeti.Manifold.TimeOrientation g_check),
        (ContinuousNondegenerateMetric.ofSmooth g_check).IsLorentzian ∧
        IsNarrowerMetric (ContinuousNondegenerateMetric.ofSmooth g_check) g ∧
        (∀ x, g x (τ_check x) (τ_or x) < 0) ∧
        a < b ∧ TauCeti.Manifold.IsLocalLipschitzCurveOn I γ (Icc a b) ∧
        ∀ᵐ t ∂(volume.restrict (Icc a b)), MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧
          TauCeti.Manifold.IsFutureTimelikeVector τ_check (γ t)
            (TauCeti.Manifold.curveVelocity I γ t) := Iff.rfl

@[simp, grind =]
theorem isC0LocallyUniformlyTimelikeCurveOn_iff {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g) (γ : ℝ → M) (a b : ℝ) :
    IsC0LocallyUniformlyTimelikeCurveOn τ_or γ a b ↔
      ∃ (g_check : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
        (τ_check : TauCeti.Manifold.TimeOrientation g_check),
        (ContinuousNondegenerateMetric.ofSmooth g_check).IsLorentzian ∧
        IsNarrowerMetric (ContinuousNondegenerateMetric.ofSmooth g_check) g ∧
        (∀ x, g x (τ_check x) (τ_or x) < 0) ∧
        a < b ∧ TauCeti.Manifold.IsLocalLipschitzCurveOn I γ (Icc a b) ∧
        ∀ᵐ t ∂(volume.restrict (Icc a b)), MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧
          TauCeti.Manifold.IsFutureTimelikeVector τ_check (γ t)
            (TauCeti.Manifold.curveVelocity I γ t) := Iff.rfl

/-- The **locally uniformly timelike future** `\check{I}^+(p)` of `p` for `g` and `τ_or`. -/
def c0LocallyUniformlyTimelikeFuture {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g) (p : M) : Set M :=
  {q : M | ∃ (γ : ℝ → M) (a b : ℝ),
    IsC0LocallyUniformlyTimelikeCurveOn τ_or γ a b ∧ γ a = p ∧ γ b = q}

theorem c0LocallyUniformlyTimelikeFuture_def {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g) (p : M) :
    c0LocallyUniformlyTimelikeFuture τ_or p =
      {q : M | ∃ (γ : ℝ → M) (a b : ℝ),
        IsC0LocallyUniformlyTimelikeCurveOn τ_or γ a b ∧ γ a = p ∧ γ b = q} := by rfl

@[simp, grind =]
theorem mem_c0LocallyUniformlyTimelikeFuture_iff {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g) (p q : M) :
    q ∈ c0LocallyUniformlyTimelikeFuture τ_or p ↔
      ∃ (γ : ℝ → M) (a b : ℝ),
        IsC0LocallyUniformlyTimelikeCurveOn τ_or γ a b ∧ γ a = p ∧ γ b = q := Iff.rfl

private theorem ae_Icc_of_piecewise_Ioo {k : ℕ} {p : Fin (k + 2) → ℝ}
    (hp : ∀ i : Fin (k + 1), p i.castSucc < p i.succ) {P : ℝ → Prop}
    (hP : ∀ i : Fin (k + 1), ∀ t ∈ Ioo (p i.castSucc) (p i.succ), P t) :
    ∀ᵐ t ∂(volume.restrict (Icc (p 0) (p (Fin.last (k + 1))))), P t := by
  induction k with
  | zero =>
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact (ae_restrict_mem measurableSet_Ioo).mono (hP 0)
  | succ k ih =>
    have hlt_mid : p 0 ≤ p (Fin.last (k + 1)).castSucc :=
      (Fin.strictMono_iff_lt_succ.mpr hp).monotone (Fin.zero_le _)
    have hlt_last : p (Fin.last (k + 1)).castSucc < p (Fin.last (k + 2)) := by
      simpa only [Fin.succ_last] using hp (Fin.last (k + 1))
    rw [← Icc_union_Icc_eq_Icc hlt_mid hlt_last.le, ae_restrict_union_iff]
    refine ⟨ih (p := fun i ↦ p i.castSucc)
      (fun i ↦ by simpa only [Fin.succ_castSucc] using hp i.castSucc)
      (fun i t ht ↦ hP i.castSucc t (by simpa only [Fin.succ_castSucc] using ht)), ?_⟩
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
      hP (Fin.last (k + 1)) t (by simpa only [Fin.succ_last] using ht)

/-- **Equivalence of timelike futures (`I⁺ = \check{I}⁺`, Chruściel--Grant).** On a
finite-dimensional σ-compact Hausdorff boundaryless manifold equipped with a continuous Lorentzian
metric and a `C¹` time orientation, the locally uniformly timelike future coincides with the
uniformly timelike future. -/
theorem c0LocallyUniformlyTimelikeFuture_eq_c0TimelikeFuture
    [FiniteDimensional ℝ E] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
    {g : ContinuousNondegenerateMetric I M} (hg : g.IsLorentzian)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (τ_or : C1TimeOrientation g) (p : M) :
    c0LocallyUniformlyTimelikeFuture τ_or p = c0TimelikeFuture τ_or p := by
  refine Subset.antisymm ?_ ?_
  · intro q hq
    obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := (mem_c0LocallyUniformlyTimelikeFuture_iff τ_or p q).mp hq
    obtain ⟨g_check, τ_check, hg_check, h_nar, h_or, hab, hlip, hae⟩ :=
      (isC0LocallyUniformlyTimelikeCurveOn_iff τ_or γ a b).mp hγ
    let g' := ContinuousNondegenerateMetric.ofSmooth g_check
    let τ' : C1TimeOrientation g' := C1TimeOrientation.ofSmooth τ_check
    have hae_ae : IsC0FutureAETimelikeCurveOn τ' γ a b :=
      (isC0FutureAETimelikeCurveOn_iff τ' γ a b).mpr
        ⟨(isC0FutureCausalCurveOn_iff τ' γ a b).mpr ⟨hab, hlip, hae.mono fun t ⟨hmd, hft⟩ ↦
          ⟨hmd, (isC0FutureCausalVector_ofSmooth_iff τ_check (γ t) _).mpr
            hft.isFutureCausalVector⟩⟩, hae.mono fun t ⟨_, hft⟩ ↦ by
          simpa [g', ContinuousNondegenerateMetric.ofSmooth_apply] using
            ((TauCeti.Manifold.isFutureTimelikeVector_iff τ_check (γ t) _).mp hft).1⟩
    have hq_pc1 : γ b ∈ c0PiecewiseC1TimelikeFuture τ' (γ a) := by
      rw [← c0TimelikeFuture_eq_c0PiecewiseC1TimelikeFuture hg_check τ' (γ a),
        ← c0AETimelikeFuture_eq_c0TimelikeFuture_of_isLocallyLipschitz hg_check
          (ContinuousNondegenerateMetric.isLocallyLipschitz_ofSmooth g_check) τ' (γ a)]
      exact (mem_c0AETimelikeFuture_iff τ' (γ a) (γ b)).mpr ⟨γ, a, b, hae_ae, rfl, rfl⟩
    obtain ⟨δ, c, d, hδ, hc, hd⟩ :=
      (mem_c0PiecewiseC1TimelikeFuture_iff τ' (γ a) (γ b)).mp hq_pc1
    obtain ⟨k, pt, hpc, hpd, hpt, hsm, hvel⟩ :=
      (isC0PiecewiseC1TimelikeCurveOn_iff τ' δ c d).mp hδ
    exact c0PiecewiseC1TimelikeFuture_subset_c0TimelikeFuture τ_or (γ a)
      ((mem_c0PiecewiseC1TimelikeFuture_iff τ_or (γ a) (γ b)).mpr ⟨δ, c, d,
        (isC0PiecewiseC1TimelikeCurveOn_iff τ_or δ c d).mpr ⟨k, pt, hpc, hpd, hpt, hsm,
          fun i t ht ↦ isC0FutureTimelikeVector_of_isNarrower_isFutureCausalVector hg h_nar h_or
            ((isC0FutureTimelikeVector_ofSmooth_iff τ_check (δ t) _).mp
              (hvel i t ht)).isFutureCausalVector⟩, hc, hd⟩)
  · intro q hq
    obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := (mem_c0PiecewiseC1TimelikeFuture_iff τ_or p q).mp <| by
      rwa [← c0TimelikeFuture_eq_c0PiecewiseC1TimelikeFuture hg τ_or p]
    obtain ⟨k, pt, hpa, hpb, hpt, hsm, hvel⟩ :=
      (isC0PiecewiseC1TimelikeCurveOn_iff τ_or γ a b).mp hγ
    have hi_bounds : ∀ i : Fin (k + 1), ∃ m_i > 0, ∃ M_i : ℝ,
        ∀ t ∈ Icc (pt i.castSucc) (pt i.succ),
          let v := TauCeti.Manifold.curveVelocityWithin I γ (Icc (pt i.castSucc) (pt i.succ)) t
          g (γ t) v v ≤ -m_i ∧ g_R.inner (γ t) v v ≤ M_i := fun i ↦ by
      have hne : (Icc (pt i.castSucc) (pt i.succ)).Nonempty :=
        ⟨pt i.castSucc, left_mem_Icc.mpr (hpt i).le⟩
      obtain ⟨t₁, ht₁, ht₁_max⟩ := isCompact_Icc.exists_isMaxOn hne
        (continuousOn_bilin_self_velocityWithin (fun z ↦ g z) g.continuous (hpt i) (hsm i))
      obtain ⟨t₂, _, ht₂_max⟩ := isCompact_Icc.exists_isMaxOn hne
        (continuousOn_bilin_self_velocityWithin g_R.inner g_R.contMDiff.continuous
          (hpt i) (hsm i))
      exact ⟨_, neg_pos.mpr ((isC0FutureTimelikeVector_iff τ_or _ _).mp (hvel i t₁ ht₁)).1, _,
        fun t ht ↦ ⟨(ht₁_max ht).trans_eq (neg_neg _).symm, ht₂_max ht⟩⟩
    choose m_i hm_pos M_i hi_le using hi_bounds
    let m : ℝ := (Finset.univ.image m_i).min' (Finset.univ_nonempty.image _)
    have hm_gt0 : 0 < m := by
      obtain ⟨i₀, -, hi₀⟩ := Finset.mem_image.mp
        (Finset.min'_mem (Finset.univ.image m_i) (Finset.univ_nonempty.image _))
      exact (hm_pos i₀).trans_eq hi₀
    let M : ℝ := max ((Finset.univ.image M_i).max' (Finset.univ_nonempty.image _)) 0 + 1
    obtain ⟨g_check, τ_check, hg_check_lor, h_nar, h_or, -, h_eps⟩ :=
      exists_smooth_inner_lorentzianMetric hg τ_or g_R (div_pos hm_gt0 (by positivity : 0 < M))
    have hae_pieces : ∀ i : Fin (k + 1), ∀ t ∈ Ioo (pt i.castSucc) (pt i.succ),
        MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧ TauCeti.Manifold.IsFutureTimelikeVector τ_check (γ t)
          (TauCeti.Manifold.curveVelocity I γ t) := fun i t ht ↦ by
      have ht_icc := Ioo_subset_Icc_self ht
      have hnhds := Icc_mem_nhds ht.1 ht.2
      have hvel_eq : TauCeti.Manifold.curveVelocity I γ t =
          TauCeti.Manifold.curveVelocityWithin I γ (Icc (pt i.castSucc) (pt i.succ)) t :=
        (TauCeti.Manifold.curveVelocityWithin_of_mem_nhds hnhds).symm
      set w : TangentSpace I (γ t) := TauCeti.Manifold.curveVelocity I γ t
      have hm_le : m ≤ m_i i :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem m_i (Finset.mem_univ i))
      have hMi_le : M_i i ≤ M :=
        (Finset.le_max' _ _ (Finset.mem_image_of_mem M_i (Finset.mem_univ i))).trans
          ((le_max_left _ _).trans (by linarith))
      obtain ⟨hgw, hgRw⟩ := hi_le i t ht_icc; rw [← hvel_eq] at hgw hgRw
      have hgRw_nn : 0 ≤ g_R.inner (γ t) w w := by
        by_cases hw0 : w = 0 <;> [simp [hw0]; exact (g_R.pos (γ t) w hw0).le]
      have hdiff := h_eps (γ t) w w; rw [mul_assoc, Real.mul_self_sqrt hgRw_nn] at hdiff
      have hg_check_ww : g_check (γ t) w w < 0 := by
        have hM_pos : 0 < M := by positivity
        have h2 : (5 / 6 : ℝ) * (m / M) * g_R.inner (γ t) w w ≤ (5 / 6 : ℝ) * m :=
          ((mul_le_mul_of_nonneg_left (hgRw.trans hMi_le) (by positivity)).trans_eq
            (by field_simp [hM_pos.ne']))
        linarith only [(abs_le.mp hdiff).2, h2, hgw, hm_le, hm_gt0]
      have hcaus : TauCeti.Manifold.IsCausalVector g_check (γ t) w :=
        (TauCeti.Manifold.isCausalVector_iff g_check (γ t) w).mpr
          ⟨hg_check_ww.le, fun h0 ↦ by simp [h0] at hg_check_ww⟩
      have hlor_smooth : TauCeti.Manifold.IsLorentzianMetric (Module.finrank ℝ E - 1) g_check :=
        (ContinuousNondegenerateMetric.isLorentzian_ofSmooth_iff g_check
          (by have h1 := (hg_check_lor.signature_eq (γ t)).2; omega)).mpr hg_check_lor
      have hfc_w : TauCeti.Manifold.IsFutureCausalVector τ_check (γ t) w := by
        rcases hlor_smooth.isFutureCausalVector_or_neg τ_check hcaus with
            ⟨hw_fut, _⟩ | ⟨hneg, _⟩
        · exact hw_fut
        · exfalso
          have h1 := ((isC0FutureTimelikeVector_iff τ_or (γ t) (-w)).mp
            (isC0FutureTimelikeVector_of_isNarrower_isFutureCausalVector
              hg h_nar h_or hneg)).2
          have h2 := ((isC0FutureTimelikeVector_iff τ_or (γ t) w).mp
            (hvel_eq ▸ hvel i t ht_icc)).2
          simp only [map_neg, neg_apply] at h1; linarith only [h1, h2]
      exact ⟨((hsm i).mdifferentiableOn one_ne_zero t ht_icc).mdifferentiableAt hnhds,
        (TauCeti.Manifold.isFutureTimelikeVector_iff τ_check (γ t) w).mpr
          ⟨hg_check_ww, ((TauCeti.Manifold.isFutureCausalVector_iff _ _ _).mp hfc_w).2⟩⟩
    exact (mem_c0LocallyUniformlyTimelikeFuture_iff τ_or (γ a) (γ b)).mpr
      ⟨γ, a, b, (isC0LocallyUniformlyTimelikeCurveOn_iff τ_or γ a b).mpr
        ⟨g_check, τ_check, hg_check_lor, h_nar, h_or, hγ.lt,
          hγ.isC0FutureTimelikeCurveOn.isLocalLipschitzCurveOn,
          by simpa only [hpa, hpb] using ae_Icc_of_piecewise_Ioo hpt hae_pieces⟩, rfl, rfl⟩

end SmoothNarrowerMetrics

end Lorentzian

end
