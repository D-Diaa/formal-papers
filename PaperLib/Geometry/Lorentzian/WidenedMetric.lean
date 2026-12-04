/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.LipschitzCausal
public import PaperLib.Geometry.Lorentzian.TemporalSplitting

import PaperLib.Geometry.Lorentzian.WickMetric
import TauCeti.Geometry.Manifold.VectorBundle.Hom

/-!
# Smooth Widened Lorentzian Metrics and Cone Monotonicity

Pointwise cone widening
`g̃_λ(y)(v, w) = g_y(v, w) - λ(y) (-g_y(τ y, τ y))⁻¹ g_y(τ y, v) g_y(τ y, w)`
of a smooth Lorentzian metric `g` along its time-orientation vector field `τ`: preservation of
signature `(n, 1)`, strict causal-to-timelike cone domination (`g ≺ g̃_λ`), monotonicity of locally
Lipschitz future-causal curves in `λ`, and recovery of `g`-causal curves from `g_{1/(m+1)}`-causal
curves as `m → ∞`.

## Main declarations

* `Lorentzian.widenedMetric`, `Lorentzian.widenedMetric_apply`,
  `Lorentzian.widenedTimeOrientation`, `Lorentzian.widenedTimeOrientation_apply`,
  `Lorentzian.constWidenedMetric`, `Lorentzian.constWidenedTimeOrientation`
* `Lorentzian.isLorentzianMetric_widenedMetric`,
  `Lorentzian.isFutureTimelikeVector_widenedTimeOrientation_of_isFutureCausalVector`,
  `Lorentzian.isLipFutureCausalCurveOn_widened_mono`,
  `Lorentzian.isLipFutureCausalCurveOn_widened_of_base`,
  `Lorentzian.isLipFutureCausalCurveOn_of_forall_constWidened`,
  `Lorentzian.widenedMetric_minkowski2_witness`
-/

public section

noncomputable section

open Bundle FiberBundle Filter Function Manifold MeasureTheory Metric Set
  TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace Lorentzian

section WidenedMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

omit [FiniteDimensional ℝ E] in
private theorem contMDiff_smulRight_timeCovector
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) (τ : TimeOrientation g) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : X ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : X ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
        ((g x (τ x)).smulRight (g x (τ x)))) := by
  have hω := g.contMDiff.clm_bundle_apply τ.contMDiff
  intro x₀
  have hd₀ := hω x₀
  rw [contMDiffAt_section_iff] at hd₀ ⊢
  let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  have hp := ((ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ)).contDiff.comp_contMDiffAt
    hd₀).clm_apply hd₀
  refine hp.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace I : X → Type _) x₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E (TangentSpace I : X → Type _) x₀)] with y hy
  have hyH : y ∈ (trivializationAt (E →L[ℝ] ℝ)
      (fun x ↦ TangentSpace I x →L[ℝ] ℝ) x₀).baseSet := by
    rw [hom_trivializationAt_baseSet]
    exact ⟨hy, by simp⟩
  ext u w
  simp only [Function.comp_apply, ContinuousLinearMap.smulRightL_apply_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, hom_trivializationAt_apply,
    ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply, map_smul, smul_apply]
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ
    (trivializationAt (E →L[ℝ] ℝ) (fun x ↦ TangentSpace I x →L[ℝ] ℝ) x₀) hyH (g y (τ y)),
    hom_trivializationAt_apply]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  simp_rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ
    (trivializationAt ℝ (fun _ : X ↦ ℝ) x₀) (by simp)]
  rfl

omit [FiniteDimensional ℝ E] in
/-- Smooth widened symmetric nondegenerate metric
`g̃_y(v, w) = g_y(v, w) - λ(y) (-g_y(τ y, τ y))⁻¹ g_y(τ y, v) g_y(τ y, w)`. -/
def widenedMetric (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (τ : TimeOrientation g) (lam : X → ℝ) (hlam_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ lam)
    (hlam_pos : ∀ x, 0 < lam x) :
    ContMDiffNondegenerateMetric (I := I) (M := X) where
  toContMDiffSection :=
    ⟨fun x ↦ g x + (-(lam x * (-g x (τ x) (τ x))⁻¹)) • (g x (τ x)).smulRight (g x (τ x)), by
      have hTT : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ g x (τ x) (τ x)) := fun x ↦
        (contMDiffAt_totalSpace_iff.mp
          ((g.contMDiff.clm_bundle_apply₂ τ.contMDiff τ.contMDiff) x)).2
      have hinv : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ (-g x (τ x) (τ x))⁻¹) :=
        hTT.neg.inv₀ fun x ↦ (neg_pos.mpr (τ.timelike x)).ne'
      have hcoef : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ -(lam x * (-g x (τ x) (τ x))⁻¹)) :=
        (hlam_sm.mul hinv).neg
      exact g.contMDiff.add_section (hcoef.smul_section (contMDiff_smulRight_timeCovector g τ))⟩
  symm x := ⟨fun v w ↦ by
    change (g x + (-(lam x * (-g x (τ x) (τ x))⁻¹)) • (g x (τ x)).smulRight (g x (τ x))) v w =
      (g x + (-(lam x * (-g x (τ x) (τ x))⁻¹)) • (g x (τ x)).smulRight (g x (τ x))) w v
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
      g.apply_comm x v w]
    ring⟩
  nondegenerate x := by
    let b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
      g x + (-(lam x * (-g x (τ x) (τ x))⁻¹)) • (g x (τ x)).smulRight (g x (τ x))
    have hsep : ∀ v : TangentSpace I x, (∀ w : TangentSpace I x, b v w = 0) → v = 0 := by
      intro v hv
      have hT_neg : g x (τ x) (τ x) < 0 := τ.timelike x
      have hT_ne : g x (τ x) (τ x) ≠ 0 := hT_neg.ne
      have hvT : g x (τ x) v = 0 := by
        have h0 := hv (τ x)
        simp only [b, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
          g.apply_comm x v (τ x)] at h0
        have hsimp : g x (τ x) v +
            -(lam x * (-g x (τ x) (τ x))⁻¹) * (g x (τ x) v * g x (τ x) (τ x)) =
            (1 + lam x) * g x (τ x) v := by
          field_simp [hT_ne]
        rw [hsimp] at h0
        exact (mul_eq_zero.mp h0).resolve_left (by linarith [hlam_pos x])
      refine (g.nondegenerate x).1 v fun w ↦ ?_
      have hw := hv w
      simp only [b, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
        hvT, zero_mul, mul_zero, add_zero] at hw
      exact hw
    refine ⟨hsep, fun v hv ↦ hsep v fun w ↦ ?_⟩
    have hw := hv w
    change b w v = 0 at hw
    change b v w = 0
    simp only [b, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
      g.apply_comm x v w] at hw ⊢
    linarith

omit [FiniteDimensional ℝ E] in
@[simp]
theorem widenedMetric_apply (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (τ : TimeOrientation g) (lam : X → ℝ) (hlam_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ lam)
    (hlam_pos : ∀ x, 0 < lam x) (x : X) (v w : TangentSpace I x) :
    widenedMetric g τ lam hlam_sm hlam_pos x v w =
      g x v w - lam x * (-g x (τ x) (τ x))⁻¹ * g x (τ x) v * g x (τ x) w := by
  change (g x + (-(lam x * (-g x (τ x) (τ x))⁻¹)) • (g x (τ x)).smulRight (g x (τ x))) v w = _
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] in
private theorem widenedMetric_apply_timeField (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (τ : TimeOrientation g) (lam : X → ℝ) (hlam_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ lam)
    (hlam_pos : ∀ x, 0 < lam x) (x : X) (w : TangentSpace I x) :
    widenedMetric g τ lam hlam_sm hlam_pos x (τ x) w = (1 + lam x) * g x (τ x) w := by
  have hT_ne : g x (τ x) (τ x) ≠ 0 := (τ.timelike x).ne
  rw [widenedMetric_apply]
  field_simp [hT_ne]
  ring

omit [FiniteDimensional ℝ E] in
/-- Canonical time orientation `τ̃(x) = τ(x)` for `widenedMetric`. -/
def widenedTimeOrientation (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (τ : TimeOrientation g) (lam : X → ℝ) (hlam_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ lam)
    (hlam_pos : ∀ x, 0 < lam x) :
    TimeOrientation (widenedMetric g τ lam hlam_sm hlam_pos) where
  timeField := τ.timeField
  timelike x := by
    change widenedMetric g τ lam hlam_sm hlam_pos x (τ x) (τ x) < 0
    rw [widenedMetric_apply_timeField]
    exact mul_neg_of_pos_of_neg (by linarith [hlam_pos x]) (τ.timelike x)

omit [FiniteDimensional ℝ E] in
@[simp]
theorem widenedTimeOrientation_apply (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (τ : TimeOrientation g) (lam : X → ℝ) (hlam_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ lam)
    (hlam_pos : ∀ x, 0 < lam x) (x : X) :
    widenedTimeOrientation g τ lam hlam_sm hlam_pos x = τ x := by
  unfold widenedTimeOrientation
  rfl

omit [FiniteDimensional ℝ E] in
/-- Widening along `τ` preserves Lorentzian signature `(n, 1)`. -/
theorem isLorentzianMetric_widenedMetric {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    (τ : TimeOrientation g) (lam : X → ℝ) (hlam_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ lam)
    (hlam_pos : ∀ x, 0 < lam x) :
    IsLorentzianMetric n (widenedMetric g τ lam hlam_sm hlam_pos) := by
  rw [isLorentzianMetric_iff] at hg ⊢
  intro x
  set T := τ x
  have hT : g x T T < 0 := τ.timelike x
  set a : ℝ := -g x T T
  have ha_pos : 0 < a := neg_pos.mpr hT
  have ha_ne : a ≠ 0 := ha_pos.ne'
  set s : ℝ := Real.sqrt (1 + lam x)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith [hlam_pos x])
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = 1 + lam x := Real.sq_sqrt (by linarith [hlam_pos x])
  let Φ : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x :=
    { toFun := fun v ↦ v + ((s - 1) * (-g x T v) / a) • T
      map_add' := fun v w ↦ by
        simp only [map_add]
        have h1 : (s - 1) * -(g x T v + g x T w) / a =
            (s - 1) * (-g x T v) / a + (s - 1) * (-g x T w) / a := by ring
        rw [h1, add_smul]; abel
      map_smul' := fun r v ↦ by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
        congr 2; ring
      invFun := fun w ↦ w + ((s⁻¹ - 1) * (-g x T w) / a) • T
      left_inv := fun v ↦ by
        simp only [map_add, map_smul, smul_eq_mul]
        have hTT : g x T T = -a := by simp [a]
        rw [hTT, add_assoc]
        have hc : ((s - 1) * -g x T v / a) • T +
            ((s⁻¹ - 1) * -(g x T v + (s - 1) * -g x T v / a * -a) / a) • T = 0 := by
          rw [← add_smul]
          suffices (s - 1) * -g x T v / a +
              (s⁻¹ - 1) * -(g x T v + (s - 1) * -g x T v / a * -a) / a = 0 by
            rw [this, zero_smul]
          field_simp [ha_ne, hs_ne]; ring
        rw [hc, add_zero]
      right_inv := fun w ↦ by
        simp only [map_add, map_smul, smul_eq_mul]
        have hTT : g x T T = -a := by simp [a]
        rw [hTT, add_assoc]
        have hc : ((s⁻¹ - 1) * -g x T w / a) • T +
            ((s - 1) * -(g x T w + (s⁻¹ - 1) * -g x T w / a * -a) / a) • T = 0 := by
          rw [← add_smul]
          suffices (s⁻¹ - 1) * -g x T w / a +
              (s - 1) * -(g x T w + (s⁻¹ - 1) * -g x T w / a * -a) / a = 0 by
            rw [this, zero_smul]
          field_simp [ha_ne, hs_ne]; ring
        rw [hc, add_zero] }
  have hequiv : QuadraticMap.Equivalent
      (widenedMetric g τ lam hlam_sm hlam_pos x).toBilinForm.toQuadraticMap
      (g x).toBilinForm.toQuadraticMap := by
    refine ⟨{ toLinearEquiv := Φ, map_app' := fun v ↦ ?_ }⟩
    change g x (Φ v) (Φ v) = widenedMetric g τ lam hlam_sm hlam_pos x v v
    dsimp only [Φ, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [widenedMetric_apply]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, g.apply_comm x v T]
    have hTT : g x T T = -a := by simp [a]
    rw [hTT]
    field_simp [ha_ne]
    nlinarith [hs_sq]
  rw [← hg x]
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst, ContMDiffNondegenerateMetric.signature_fst]
    exact hequiv.sigPos_eq
  · rw [ContMDiffNondegenerateMetric.signature_snd, ContMDiffNondegenerateMetric.signature_snd]
    exact hequiv.sigNeg_eq

omit [FiniteDimensional ℝ E] in
/-- **Strict cone domination**: every future-pointing `g`-causal vector is future-pointing
`g̃_λ`-timelike. -/
theorem isFutureTimelikeVector_widenedTimeOrientation_of_isFutureCausalVector
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    (lam : X → ℝ) (hlam_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ lam) (hlam_pos : ∀ x, 0 < lam x)
    {x : X} {v : TangentSpace I x} (hv : IsFutureCausalVector τ x v) :
    IsFutureTimelikeVector (widenedTimeOrientation g τ lam hlam_sm hlam_pos) x v := by
  obtain ⟨hv_sq, hv_t⟩ := (isFutureCausalVector_iff τ x v).mp hv
  rw [isFutureTimelikeVector_iff, widenedTimeOrientation_apply,
    widenedMetric_apply_timeField, widenedMetric_apply]
  have ha_inv_pos : 0 < (-g x (τ x) (τ x))⁻¹ := inv_pos.mpr (neg_pos.mpr (τ.timelike x))
  have hsq_pos : 0 < g x (τ x) v * g x (τ x) v := mul_pos_of_neg_of_neg hv_t hv_t
  have hsub_pos : 0 < lam x * (-g x (τ x) (τ x))⁻¹ * g x (τ x) v * g x (τ x) v := by
    calc 0 < (lam x * (-g x (τ x) (τ x))⁻¹) * (g x (τ x) v * g x (τ x) v) :=
          mul_pos (mul_pos (hlam_pos x) ha_inv_pos) hsq_pos
      _ = lam x * (-g x (τ x) (τ x))⁻¹ * g x (τ x) v * g x (τ x) v := by ring
  exact ⟨by linarith, mul_neg_of_pos_of_neg (by linarith [hlam_pos x]) hv_t⟩

omit [FiniteDimensional ℝ E] in
/-- Monotonicity of locally Lipschitz future-causal curves with respect to the widening factor on
`(a, b)`. -/
theorem isLipFutureCausalCurveOn_widened_mono
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    {lam₁ lam₂ : X → ℝ} (hlam₁_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ lam₁) (hlam₁_pos : ∀ x, 0 < lam₁ x)
    (hlam₂_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ lam₂) (hlam₂_pos : ∀ x, 0 < lam₂ x)
    {γ : ℝ → X} {a b : ℝ}
    (hγ : IsLipFutureCausalCurveOn (widenedTimeOrientation g τ lam₁ hlam₁_sm hlam₁_pos) γ a b)
    (hle : ∀ t ∈ Ioo a b, lam₁ (γ t) ≤ lam₂ (γ t)) :
    IsLipFutureCausalCurveOn (widenedTimeOrientation g τ lam₂ hlam₂_sm hlam₂_pos) γ a b := by
  obtain ⟨hab, hloc, hae⟩ := (isLipFutureCausalCurveOn_iff _ _ _ _).mp hγ
  rw [isLipFutureCausalCurveOn_iff]
  refine ⟨hab, hloc, ?_⟩
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm] at hae ⊢
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ⟨hmd, hfc⟩ ht
  refine ⟨hmd, ?_⟩
  obtain ⟨hsq₁, ht₁⟩ := (isFutureCausalVector_iff _ _ _).mp hfc
  rw [widenedTimeOrientation_apply, widenedMetric_apply_timeField] at ht₁
  rw [widenedMetric_apply] at hsq₁
  have htv_neg : g (γ t) (τ (γ t)) (curveVelocity I γ t) < 0 :=
    neg_of_mul_neg_right ht₁ (by linarith [hlam₁_pos (γ t)])
  rw [isFutureCausalVector_iff, widenedTimeOrientation_apply, widenedMetric_apply_timeField,
    widenedMetric_apply]
  have hnn : 0 ≤ (-g (γ t) (τ (γ t)) (τ (γ t)))⁻¹ *
      (g (γ t) (τ (γ t)) (curveVelocity I γ t) * g (γ t) (τ (γ t)) (curveVelocity I γ t)) :=
    mul_nonneg (inv_nonneg.mpr (neg_pos.mpr (τ.timelike (γ t))).le) (mul_self_nonneg _)
  have hle_term : lam₁ (γ t) * (-g (γ t) (τ (γ t)) (τ (γ t)))⁻¹ *
        g (γ t) (τ (γ t)) (curveVelocity I γ t) * g (γ t) (τ (γ t)) (curveVelocity I γ t) ≤
      lam₂ (γ t) * (-g (γ t) (τ (γ t)) (τ (γ t)))⁻¹ *
        g (γ t) (τ (γ t)) (curveVelocity I γ t) * g (γ t) (τ (γ t)) (curveVelocity I γ t) := by
    have hmul := mul_le_mul_of_nonneg_right (hle t ht) hnn
    linarith
  exact ⟨by linarith, mul_neg_of_pos_of_neg (by linarith [hlam₂_pos (γ t)]) htv_neg⟩

omit [FiniteDimensional ℝ E] in
/-- Any locally Lipschitz future-causal curve for `(g, τ)` is future-causal for `(g̃_λ, τ̃_λ)`. -/
theorem isLipFutureCausalCurveOn_widened_of_base
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    (lam : X → ℝ) (hlam_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ lam) (hlam_pos : ∀ x, 0 < lam x)
    {γ : ℝ → X} {a b : ℝ} (hγ : IsLipFutureCausalCurveOn τ γ a b) :
    IsLipFutureCausalCurveOn (widenedTimeOrientation g τ lam hlam_sm hlam_pos) γ a b := by
  obtain ⟨hab, hloc, hae⟩ := (isLipFutureCausalCurveOn_iff _ _ _ _).mp hγ
  rw [isLipFutureCausalCurveOn_iff]
  exact ⟨hab, hloc, hae.mono fun t ⟨hmd, hfc⟩ ↦
    ⟨hmd, (isFutureTimelikeVector_widenedTimeOrientation_of_isFutureCausalVector
      lam hlam_sm hlam_pos hfc).isFutureCausalVector⟩⟩

omit [FiniteDimensional ℝ E] in
/-- Constant-widening metric `g_ε = g - ε (-g(τ, τ))⁻¹ (g τ)^2`. -/
abbrev constWidenedMetric (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (τ : TimeOrientation g) (ε : ℝ) (hε : 0 < ε) :
    ContMDiffNondegenerateMetric (I := I) (M := X) :=
  widenedMetric g τ (fun _ ↦ ε) contMDiff_const (fun _ ↦ hε)

omit [FiniteDimensional ℝ E] in
/-- Canonical time orientation `τ` for the constant-widening metric `constWidenedMetric`. -/
abbrev constWidenedTimeOrientation (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (τ : TimeOrientation g) (ε : ℝ) (hε : 0 < ε) :
    TimeOrientation (constWidenedMetric g τ ε hε) :=
  widenedTimeOrientation g τ (fun _ ↦ ε) contMDiff_const (fun _ ↦ hε)

omit [FiniteDimensional ℝ E] in
/-- A fixed locally Lipschitz curve on `[a, b]` that is future-causal for `g_{1 / (m + 1)}` for
every `m : ℕ` is future-causal for `g`. -/
theorem isLipFutureCausalCurveOn_of_forall_constWidened
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    {γ : ℝ → X} {a b : ℝ} (hab : a < b) (hloc : IsLocalLipschitzCurveOn I γ (Icc a b))
    (hall : ∀ m : ℕ, IsLipFutureCausalCurveOn
      (constWidenedTimeOrientation g τ (1 / ((m : ℝ) + 1)) (by positivity)) γ a b) :
    IsLipFutureCausalCurveOn τ γ a b := by
  rw [isLipFutureCausalCurveOn_iff]
  refine ⟨hab, hloc, ?_⟩
  have hae_all : ∀ᵐ t ∂(volume.restrict (Icc a b)), ∀ m : ℕ,
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧
      IsFutureCausalVector
        (constWidenedTimeOrientation g τ (1 / ((m : ℝ) + 1)) (by positivity))
        (γ t) (curveVelocity I γ t) :=
    ae_all_iff.mpr fun m ↦ ((isLipFutureCausalCurveOn_iff _ _ _ _).mp (hall m)).2.2
  refine hae_all.mono fun t ht ↦ ⟨(ht 0).1, ?_⟩
  rw [isFutureCausalVector_iff]
  have ht0 := (isFutureCausalVector_iff _ _ _).mp (ht 0).2
  dsimp only [constWidenedTimeOrientation, constWidenedMetric] at ht0
  rw [widenedTimeOrientation_apply, widenedMetric_apply_timeField] at ht0
  have htv_neg : g (γ t) (τ (γ t)) (curveVelocity I γ t) < 0 :=
    neg_of_mul_neg_right ht0.2 (by norm_num)
  refine ⟨?_, htv_neg⟩
  set C_t : ℝ := (-g (γ t) (τ (γ t)) (τ (γ t)))⁻¹ *
    g (γ t) (τ (γ t)) (curveVelocity I γ t) * g (γ t) (τ (γ t)) (curveVelocity I γ t)
  have hle_m : ∀ m : ℕ, g (γ t) (curveVelocity I γ t) (curveVelocity I γ t) ≤
      (1 / ((m : ℝ) + 1)) * C_t := fun m ↦ by
    have hm := ((isFutureCausalVector_iff _ _ _).mp (ht m).2).1
    dsimp only [constWidenedTimeOrientation, constWidenedMetric] at hm
    rw [widenedMetric_apply] at hm
    dsimp only [C_t]
    linarith
  have htend : Tendsto (fun m : ℕ ↦ (1 / ((m : ℝ) + 1)) * C_t) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const C_t
  exact ge_of_tendsto htend (Eventually.of_forall hle_m)

end WidenedMetric


/-- **Non-vacuity witness**: constant unit widening of `2`-dimensional Minkowski space has signature
`(1, 1)` and sends every future `g`-causal vector into the open future timelike cone. -/
theorem widenedMetric_minkowski2_witness :
    IsLorentzianMetric 1 (constWidenedMetric minkowskiMetric2 minkowskiTimeOrientation2 1 one_pos) ∧
      ∀ (x : ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x),
        IsFutureCausalVector minkowskiTimeOrientation2 x v →
        IsFutureTimelikeVector
          (constWidenedTimeOrientation minkowskiMetric2 minkowskiTimeOrientation2 1 one_pos) x v :=
  ⟨isLorentzianMetric_widenedMetric isLorentzianMetric_minkowskiMetric2
      minkowskiTimeOrientation2 _ contMDiff_const _,
    fun _ _ hv ↦ isFutureTimelikeVector_widenedTimeOrientation_of_isFutureCausalVector
      _ contMDiff_const _ hv⟩

end Lorentzian

end
