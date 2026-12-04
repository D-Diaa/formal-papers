/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.TimeDependentPropagator.FormBounded
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Bounded Form Riesz Operator and Weak Schrödinger Equations

This module proves part (3) of `thm:uo-form-tdprop` (weak form):
1. Bilinearity and bounded Riesz representation `LinearPMap.formRieszOp` of `q_t` on `Q`.
2. Continuity of `τ ↦ q_τ(v, U(τ, s) w)` on `[-T, T]` and its global extension
   `LinearPMap.formIntegrand`.
3. The weak Schrödinger integral and differential equations
   (`LinearPMap.inner_formTimeDepPropagator_sub_self_eq_integral`,
   `LinearPMap.inner_formTimeDepPropagator_sub_eq_integral`,
   `LinearPMap.hasDerivAt_inner_formTimeDepPropagator`).

## Main declarations

* `LinearPMap.formQuadForm_add_right`, `LinearPMap.formQuadForm_sub_right`,
  `LinearPMap.formQuadForm_smul_right`, `LinearPMap.formRieszOp`, `LinearPMap.inner_formRieszOp`,
  `LinearPMap.inner_formRieszOp_rpow_half`, `LinearPMap.norm_formRieszOp_le`,
  `LinearPMap.norm_formRieszOp_sub_le`, `LinearPMap.continuousOn_formQuadForm_apply`,
  `LinearPMap.formIntegrand`, `LinearPMap.continuous_formIntegrand`,
  `LinearPMap.inner_formTimeDepPropagator_sub_self_eq_integral`,
  `LinearPMap.inner_formTimeDepPropagator_sub_eq_integral`,
  `LinearPMap.hasDerivAt_inner_formTimeDepPropagator`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal NNReal Interval

namespace LinearPMap

section SchrodingerEquation

open intervalIntegral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T₀ : H →ₗ.[ℂ] H} {hT₀ : IsSelfAdjoint T₀} {hT₀_nn : T₀.IsNonnegative}
  {H_fam : ℝ → H →ₗ.[ℂ] H} {T μ c₁ c₂ L : ℝ}

theorem formQuadForm_add_right (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {t : ℝ} (ht : t ∈ Icc (-T) T) (u v₁ v₂ : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    formQuadForm hT₀ hT₀_nn H_fam μ t (hfam.hsa t ht) (hfam.hnn t ht) (hfam.hdom t ht)
        u (v₁ + v₂) =
      formQuadForm hT₀ hT₀_nn H_fam μ t (hfam.hsa t ht) (hfam.hnn t ht) (hfam.hdom t ht) u v₁ +
        formQuadForm hT₀ hT₀_nn H_fam μ t (hfam.hsa t ht) (hfam.hnn t ht) (hfam.hdom t ht)
          u v₂ := by
  set St := shiftedSqrt H_fam μ t (hfam.hsa t ht) (hfam.hnn t ht)
  have hsub : (⟨((v₁ + v₂ : _) : H), (hfam.hdom t ht).symm ▸ (v₁ + v₂).2⟩ : St.domain) =
      ⟨(v₁ : H), (hfam.hdom t ht).symm ▸ v₁.2⟩ + ⟨(v₂ : H), (hfam.hdom t ht).symm ▸ v₂.2⟩ := by
    ext; rfl
  simp only [formQuadForm_apply]
  rw [hsub, St.map_add, inner_add_right, Submodule.coe_add, inner_add_right]; ring

theorem formQuadForm_sub_right (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {t : ℝ} (ht : t ∈ Icc (-T) T) (u v₁ v₂ : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    formQuadForm hT₀ hT₀_nn H_fam μ t (hfam.hsa t ht) (hfam.hnn t ht) (hfam.hdom t ht)
        u (v₁ - v₂) =
      formQuadForm hT₀ hT₀_nn H_fam μ t (hfam.hsa t ht) (hfam.hnn t ht) (hfam.hdom t ht) u v₁ -
        formQuadForm hT₀ hT₀_nn H_fam μ t (hfam.hsa t ht) (hfam.hnn t ht) (hfam.hdom t ht)
          u v₂ := by
  set St := shiftedSqrt H_fam μ t (hfam.hsa t ht) (hfam.hnn t ht)
  have hsub : (⟨((v₁ - v₂ : _) : H), (hfam.hdom t ht).symm ▸ (v₁ - v₂).2⟩ : St.domain) =
      ⟨(v₁ : H), (hfam.hdom t ht).symm ▸ v₁.2⟩ - ⟨(v₂ : H), (hfam.hdom t ht).symm ▸ v₂.2⟩ := by
    ext; rfl
  simp only [formQuadForm_apply]
  rw [hsub, St.map_sub, inner_sub_right, Submodule.coe_sub, inner_sub_right]; ring

theorem formQuadForm_smul_right (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {t : ℝ} (ht : t ∈ Icc (-T) T) (c : ℂ) (u v : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    formQuadForm hT₀ hT₀_nn H_fam μ t (hfam.hsa t ht) (hfam.hnn t ht) (hfam.hdom t ht)
        u (c • v) =
      c * formQuadForm hT₀ hT₀_nn H_fam μ t (hfam.hsa t ht) (hfam.hnn t ht) (hfam.hdom t ht)
        u v := by
  set St := shiftedSqrt H_fam μ t (hfam.hsa t ht) (hfam.hnn t ht)
  have hsub : (⟨((c • v : _) : H), (hfam.hdom t ht).symm ▸ (c • v).2⟩ : St.domain) =
      c • ⟨(v : H), (hfam.hdom t ht).symm ▸ v.2⟩ := by ext; rfl
  simp only [formQuadForm_apply]
  rw [hsub, St.map_smul, inner_smul_right, SetLike.val_smul, inner_smul_right]; ring

/-- **Bounded Riesz operator** `B_H(t) : Q → H` satisfying `⟪z, B_H(t) w⟫_ℂ = q_t(R_A z, w)`. -/
def formRieszOp (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {t : ℝ} (ht : t ∈ Icc (-T) T) (w : (refFormHalf T₀ hT₀ hT₀_nn).domain) : H :=
  (InnerProductSpace.toDual ℂ H).symm
    (LinearMap.mkContinuous
      { toFun := fun z : H ↦ formQuadForm hT₀ hT₀_nn H_fam μ t (hfam.hsa t ht)
          (hfam.hnn t ht) (hfam.hdom t ht) w ⟨refInvSqrt T₀ hT₀ z,
            refInvSqrt_mem_rpow_half_domain hT₀ hT₀_nn z⟩
        map_add' := fun z₁ z₂ ↦ by
          have hsub : (⟨refInvSqrt T₀ hT₀ (z₁ + z₂),
              refInvSqrt_mem_rpow_half_domain hT₀ hT₀_nn (z₁ + z₂)⟩ :
              (refFormHalf T₀ hT₀ hT₀_nn).domain) =
              ⟨refInvSqrt T₀ hT₀ z₁, refInvSqrt_mem_rpow_half_domain hT₀ hT₀_nn z₁⟩ +
              ⟨refInvSqrt T₀ hT₀ z₂, refInvSqrt_mem_rpow_half_domain hT₀ hT₀_nn z₂⟩ := by
            ext; exact (refInvSqrt T₀ hT₀).map_add z₁ z₂
          rw [hsub, formQuadForm_add_right hfam ht]
        map_smul' := fun c z ↦ by
          have hsub : (⟨refInvSqrt T₀ hT₀ (c • z),
              refInvSqrt_mem_rpow_half_domain hT₀ hT₀_nn (c • z)⟩ :
              (refFormHalf T₀ hT₀ hT₀_nn).domain) =
              c • ⟨refInvSqrt T₀ hT₀ z, refInvSqrt_mem_rpow_half_domain hT₀ hT₀_nn z⟩ := by
            ext; exact (refInvSqrt T₀ hT₀).map_smul c z
          rw [hsub, formQuadForm_smul_right hfam ht]; rfl }
      ((c₂ + μ) * ‖refFormHalf T₀ hT₀ hT₀_nn w‖)
      fun z ↦ by
        have hb := norm_formQuadForm_le hfam ht w
          ⟨refInvSqrt T₀ hT₀ z, refInvSqrt_mem_rpow_half_domain hT₀ hT₀_nn z⟩
        rw [rpow_half_refInvSqrt_apply hT₀ hT₀_nn z] at hb
        exact hb.trans_eq (by ring))

theorem inner_formRieszOp (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {t : ℝ} (ht : t ∈ Icc (-T) T) (z : H) (w : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    ⟪z, formRieszOp hfam ht w⟫_ℂ =
      formQuadForm hT₀ hT₀_nn H_fam μ t (hfam.hsa t ht) (hfam.hnn t ht) (hfam.hdom t ht)
        ⟨refInvSqrt T₀ hT₀ z, refInvSqrt_mem_rpow_half_domain hT₀ hT₀_nn z⟩ w := by
  have h1 : ⟪formRieszOp hfam ht w, z⟫_ℂ =
      formQuadForm hT₀ hT₀_nn H_fam μ t (hfam.hsa t ht) (hfam.hnn t ht) (hfam.hdom t ht)
        w ⟨refInvSqrt T₀ hT₀ z, refInvSqrt_mem_rpow_half_domain hT₀ hT₀_nn z⟩ := by
    dsimp only [formRieszOp]
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℂ),
      LinearIsometryEquiv.apply_symm_apply]; rfl
  rw [← inner_conj_symm, h1, ← RCLike.star_def, formQuadForm_symm hfam ht]

theorem inner_formRieszOp_rpow_half
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {t : ℝ} (ht : t ∈ Icc (-T) T) (v w : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    ⟪refFormHalf T₀ hT₀ hT₀_nn v, formRieszOp hfam ht w⟫_ℂ =
      formQuadForm hT₀ hT₀_nn H_fam μ t (hfam.hsa t ht) (hfam.hnn t ht) (hfam.hdom t ht) v w := by
  rw [inner_formRieszOp]
  congr 1; ext; exact refInvSqrt_rpow_half_apply hT₀ hT₀_nn v

theorem norm_formRieszOp_le (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {t : ℝ} (ht : t ∈ Icc (-T) T) (w : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    ‖formRieszOp hfam ht w‖ ≤ (c₂ + μ) * ‖refFormHalf T₀ hT₀ hT₀_nn w‖ := by
  have hc₂ := hfam.c₂_pos; have hμ := hfam.μ_nonneg
  by_cases h0 : formRieszOp hfam ht w = 0
  · rw [h0, norm_zero]; positivity
  · have hpos : 0 < ‖formRieszOp hfam ht w‖ := norm_pos_iff.2 h0
    have h1 := inner_formRieszOp hfam ht (formRieszOp hfam ht w) w
    have hbd := norm_formQuadForm_le hfam ht
      ⟨refInvSqrt T₀ hT₀ (formRieszOp hfam ht w), refInvSqrt_mem_rpow_half_domain hT₀ hT₀_nn _⟩ w
    rw [rpow_half_refInvSqrt_apply hT₀ hT₀_nn _] at hbd
    rw [← h1, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at hbd
    exact le_of_mul_le_mul_right (by simpa [sq] using hbd.trans_eq (by ring)) hpos

theorem norm_formRieszOp_sub_le (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (-T) T) (ht₂ : t₂ ∈ Icc (-T) T)
    (w : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    ‖formRieszOp hfam ht₁ w - formRieszOp hfam ht₂ w‖ ≤
      L * |t₁ - t₂| * ‖refFormHalf T₀ hT₀ hT₀_nn w‖ := by
  have hL := hfam.L_nonneg
  set d := formRieszOp hfam ht₁ w - formRieszOp hfam ht₂ w
  by_cases hd0 : d = 0
  · rw [hd0, norm_zero]; positivity
  · have hpos : 0 < ‖d‖ := norm_pos_iff.2 hd0
    have hinner : ⟪d, d⟫_ℂ =
        formQuadForm hT₀ hT₀_nn H_fam μ t₁ (hfam.hsa t₁ ht₁) (hfam.hnn t₁ ht₁)
          (hfam.hdom t₁ ht₁) ⟨refInvSqrt T₀ hT₀ d, refInvSqrt_mem_rpow_half_domain hT₀ hT₀_nn d⟩
          w -
        formQuadForm hT₀ hT₀_nn H_fam μ t₂ (hfam.hsa t₂ ht₂) (hfam.hnn t₂ ht₂)
          (hfam.hdom t₂ ht₂) ⟨refInvSqrt T₀ hT₀ d, refInvSqrt_mem_rpow_half_domain hT₀ hT₀_nn d⟩
          w := by
      dsimp only [d]; rw [inner_sub_right, inner_formRieszOp, inner_formRieszOp]
    have hbd := hfam.hlip t₁ ht₁ t₂ ht₂
      ⟨refInvSqrt T₀ hT₀ d, refInvSqrt_mem_rpow_half_domain hT₀ hT₀_nn d⟩ w
    rw [rpow_half_refInvSqrt_apply hT₀ hT₀_nn d, ← hinner, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)] at hbd
    exact le_of_mul_le_mul_right (by simpa [sq] using hbd.trans_eq (by ring)) hpos

theorem continuousOn_formQuadForm_apply
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {s : ℝ} (hs : s ∈ Icc (-T) T) (v w : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    ContinuousOn (fun τ : ℝ ↦ if hτ : τ ∈ Icc (-T) T then
      formQuadForm hT₀ hT₀_nn H_fam μ τ (hfam.hsa τ hτ) (hfam.hnn τ hτ) (hfam.hdom τ hτ)
        v ⟨formTimeDepPropagator hfam τ s (w : H),
          (formTimeDepPropagator_mem_domain hfam hτ hs w).1⟩ else 0) (Icc (-T) T) := by
  have hc₁ := hfam.c₁_pos; have hc₂ := hfam.c₂_pos; have hL := hfam.L_nonneg
  have hS : IsSelfAdjoint (refFormHalf T₀ hT₀ hT₀_nn) := by
    rw [refFormHalf_def]
    exact isSelfAdjoint_rpow (isSelfAdjoint_addBounded hT₀ (_root_.IsSelfAdjoint.one _))
      (isNonnegative_addBounded hT₀_nn zero_le_one) (1 / 2)
  rw [Metric.continuousOn_iff]
  intro τ₀ hτ₀ ε hε
  set M := Real.sqrt (c₂ / c₁) * Real.exp ((L / (2 * c₁)) * (2 * T))
  set g0 := formRieszOp hfam hτ₀ v
  have hM0 : 0 < M := by positivity
  obtain ⟨g_val, hg_dom, hg_dist⟩ := Metric.mem_closure_iff.1 (hS.dense_domain g0)
    (ε / (6 * M * (‖refFormHalf T₀ hT₀ hT₀_nn w‖ + 1))) (by positivity)
  have hcont_U : ContinuousAt (fun τ : ℝ ↦ formTimeDepPropagator hfam τ s (w : H)) τ₀ :=
    ((continuous_formTimeDepPropagator_apply hfam (w : H)).comp
      (continuous_id.prodMk continuous_const : Continuous fun τ : ℝ ↦ (τ, s))).continuousAt
      (x := τ₀)
  obtain ⟨δ₁, hδ₁, hU_close⟩ := Metric.continuousAt_iff.1 hcont_U
    (ε / (3 * (‖refFormHalf T₀ hT₀ hT₀_nn ⟨g_val, hg_dom⟩‖ + 1))) (by positivity)
  set δ₂ := ε / (3 * (L + 1) * (‖refFormHalf T₀ hT₀ hT₀_nn v‖ + 1) *
    (M * ‖refFormHalf T₀ hT₀ hT₀_nn w‖ + 1))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ (by positivity), fun τ hτ hτ_dist ↦ ?_⟩
  rw [dite_eq_left hτ, dite_eq_left hτ₀, dist_eq_norm]
  obtain ⟨hmτ, hbτ⟩ := formTimeDepPropagator_mem_domain hfam hτ hs w
  obtain ⟨hm0, hb0⟩ := formTimeDepPropagator_mem_domain hfam hτ₀ hs w
  set uτ : (refFormHalf T₀ hT₀ hT₀_nn).domain := ⟨formTimeDepPropagator hfam τ s (w : H), hmτ⟩
  set u0 : (refFormHalf T₀ hT₀ hT₀_nn).domain := ⟨formTimeDepPropagator hfam τ₀ s (w : H), hm0⟩
  have hts : |τ - s| ≤ 2 * T := abs_le.2 ⟨by linarith [hτ.1, hs.2], by linarith [hτ.2, hs.1]⟩
  have hts0 : |τ₀ - s| ≤ 2 * T :=
    abs_le.2 ⟨by linarith [hτ₀.1, hs.2], by linarith [hτ₀.2, hs.1]⟩
  have hbτ' : ‖refFormHalf T₀ hT₀ hT₀_nn uτ‖ ≤ M * ‖refFormHalf T₀ hT₀ hT₀_nn w‖ :=
    hbτ.trans (by dsimp only [M]; gcongr)
  have hb0' : ‖refFormHalf T₀ hT₀ hT₀_nn u0‖ ≤ M * ‖refFormHalf T₀ hT₀ hT₀_nn w‖ :=
    hb0.trans (by dsimp only [M]; gcongr)
  have h1 : ‖formQuadForm hT₀ hT₀_nn H_fam μ τ (hfam.hsa τ hτ) (hfam.hnn τ hτ) (hfam.hdom τ hτ)
        v uτ - formQuadForm hT₀ hT₀_nn H_fam μ τ₀ (hfam.hsa τ₀ hτ₀) (hfam.hnn τ₀ hτ₀)
        (hfam.hdom τ₀ hτ₀) v uτ‖ < ε / 3 := by
    have hl := hfam.hlip τ hτ τ₀ hτ₀ v uτ
    have hτ2 : |τ - τ₀| < δ₂ := hτ_dist.trans_le (min_le_right _ _)
    calc ‖_‖ ≤ L * |τ - τ₀| * ‖refFormHalf T₀ hT₀ hT₀_nn v‖ *
          ‖refFormHalf T₀ hT₀ hT₀_nn uτ‖ := hl
      _ ≤ (L + 1) * |τ - τ₀| * (‖refFormHalf T₀ hT₀ hT₀_nn v‖ + 1) *
            (M * ‖refFormHalf T₀ hT₀ hT₀_nn w‖ + 1) := by gcongr <;> linarith
      _ < (L + 1) * δ₂ * (‖refFormHalf T₀ hT₀ hT₀_nn v‖ + 1) *
            (M * ‖refFormHalf T₀ hT₀ hT₀_nn w‖ + 1) := by gcongr
      _ = ε / 3 := by dsimp only [δ₂]; field_simp
  have h2 : ‖formQuadForm hT₀ hT₀_nn H_fam μ τ₀ (hfam.hsa τ₀ hτ₀) (hfam.hnn τ₀ hτ₀)
        (hfam.hdom τ₀ hτ₀) v (uτ - u0)‖ < 2 * ε / 3 := by
    have hrepr : formQuadForm hT₀ hT₀_nn H_fam μ τ₀ (hfam.hsa τ₀ hτ₀) (hfam.hnn τ₀ hτ₀)
        (hfam.hdom τ₀ hτ₀) v (uτ - u0) =
        ⟪g0, refFormHalf T₀ hT₀ hT₀_nn (uτ - u0)⟫_ℂ := by
      rw [← formQuadForm_symm hfam hτ₀ (uτ - u0) v,
        ← inner_formRieszOp_rpow_half hfam hτ₀ (uτ - u0) v, RCLike.star_def, inner_conj_symm]
    have hsplit_inner : ⟪g0, refFormHalf T₀ hT₀ hT₀_nn (uτ - u0)⟫_ℂ =
        ⟪g0 - g_val, refFormHalf T₀ hT₀ hT₀_nn (uτ - u0)⟫_ℂ +
        ⟪g_val, refFormHalf T₀ hT₀ hT₀_nn (uτ - u0)⟫_ℂ := by
      rw [← inner_add_left, sub_add_cancel]
    rw [hrepr, hsplit_inner]
    have hA_diff :
        ‖refFormHalf T₀ hT₀ hT₀_nn (uτ - u0)‖ ≤ 2 * M * ‖refFormHalf T₀ hT₀ hT₀_nn w‖ := by
      rw [(refFormHalf T₀ hT₀ hT₀_nn).map_sub uτ u0]
      exact (norm_sub_le _ _).trans (by linarith [hbτ', hb0'])
    have h2a : ‖⟪g0 - g_val, refFormHalf T₀ hT₀ hT₀_nn (uτ - u0)⟫_ℂ‖ < ε / 3 := by
      rw [dist_eq_norm] at hg_dist
      calc ‖⟪g0 - g_val, refFormHalf T₀ hT₀ hT₀_nn (uτ - u0)⟫_ℂ‖
          ≤ ‖g0 - g_val‖ * ‖refFormHalf T₀ hT₀ hT₀_nn (uτ - u0)‖ := norm_inner_le_norm _ _
        _ ≤ ‖g0 - g_val‖ * (2 * M * (‖refFormHalf T₀ hT₀ hT₀_nn w‖ + 1)) :=
            mul_le_mul_of_nonneg_left (hA_diff.trans (by gcongr; linarith)) (norm_nonneg _)
        _ < (ε / (6 * M * (‖refFormHalf T₀ hT₀ hT₀_nn w‖ + 1))) *
              (2 * M * (‖refFormHalf T₀ hT₀ hT₀_nn w‖ + 1)) :=
            mul_lt_mul_of_pos_right hg_dist (by positivity)
        _ = ε / 3 := by field_simp; ring
    have h2b : ‖⟪g_val, refFormHalf T₀ hT₀ hT₀_nn (uτ - u0)⟫_ℂ‖ < ε / 3 := by
      have hfa := (hS.isFormalAdjoint ⟨g_val, hg_dom⟩ (uτ - u0)).symm
      change ⟪g_val, refFormHalf T₀ hT₀ hT₀_nn (uτ - u0)⟫_ℂ =
        ⟪refFormHalf T₀ hT₀ hT₀_nn ⟨g_val, hg_dom⟩, ((uτ - u0 : _) : H)⟫_ℂ at hfa
      rw [hfa]
      have hU1 := hU_close (hτ_dist.trans_le (min_le_left _ _))
      rw [dist_eq_norm] at hU1
      calc ‖⟪refFormHalf T₀ hT₀ hT₀_nn ⟨g_val, hg_dom⟩, ((uτ - u0 : _) : H)⟫_ℂ‖
          ≤ ‖refFormHalf T₀ hT₀ hT₀_nn ⟨g_val, hg_dom⟩‖ * ‖((uτ - u0 : _) : H)‖ :=
            norm_inner_le_norm _ _
        _ ≤ (‖refFormHalf T₀ hT₀ hT₀_nn ⟨g_val, hg_dom⟩‖ + 1) * ‖((uτ - u0 : _) : H)‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (‖refFormHalf T₀ hT₀ hT₀_nn ⟨g_val, hg_dom⟩‖ + 1) *
              (ε / (3 * (‖refFormHalf T₀ hT₀ hT₀_nn ⟨g_val, hg_dom⟩‖ + 1))) :=
            mul_lt_mul_of_pos_left hU1 (by positivity)
        _ = ε / 3 := by field_simp
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hsplit : formQuadForm hT₀ hT₀_nn H_fam μ τ (hfam.hsa τ hτ) (hfam.hnn τ hτ)
        (hfam.hdom τ hτ) v uτ -
      formQuadForm hT₀ hT₀_nn H_fam μ τ₀ (hfam.hsa τ₀ hτ₀) (hfam.hnn τ₀ hτ₀)
        (hfam.hdom τ₀ hτ₀) v u0 =
      (formQuadForm hT₀ hT₀_nn H_fam μ τ (hfam.hsa τ hτ) (hfam.hnn τ hτ) (hfam.hdom τ hτ)
          v uτ - formQuadForm hT₀ hT₀_nn H_fam μ τ₀ (hfam.hsa τ₀ hτ₀) (hfam.hnn τ₀ hτ₀)
          (hfam.hdom τ₀ hτ₀) v uτ) +
        formQuadForm hT₀ hT₀_nn H_fam μ τ₀ (hfam.hsa τ₀ hτ₀) (hfam.hnn τ₀ hτ₀)
          (hfam.hdom τ₀ hτ₀) v (uτ - u0) := by
    rw [formQuadForm_sub_right hfam hτ₀]; ring
  rw [hsplit]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Continuous global extension of `τ ↦ q_τ(v, U(τ, s) w)` via `clampTime T`. -/
def formIntegrand (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {s : ℝ} (hs : s ∈ Icc (-T) T) (v w : (refFormHalf T₀ hT₀ hT₀_nn).domain) (τ : ℝ) : ℂ :=
  let hτ := clampTime_mem_Icc hfam.T_pos.le τ
  formQuadForm hT₀ hT₀_nn H_fam μ (clampTime T τ) (hfam.hsa _ hτ) (hfam.hnn _ hτ)
    (hfam.hdom _ hτ) v ⟨formTimeDepPropagator hfam (clampTime T τ) s (w : H),
      (formTimeDepPropagator_mem_domain hfam hτ hs w).1⟩

@[simp] theorem formIntegrand_apply (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {s : ℝ} (hs : s ∈ Icc (-T) T) (v w : (refFormHalf T₀ hT₀ hT₀_nn).domain) (τ : ℝ) :
    formIntegrand hfam hs v w τ =
      formQuadForm hT₀ hT₀_nn H_fam μ (clampTime T τ)
        (hfam.hsa _ (clampTime_mem_Icc hfam.T_pos.le τ))
        (hfam.hnn _ (clampTime_mem_Icc hfam.T_pos.le τ))
        (hfam.hdom _ (clampTime_mem_Icc hfam.T_pos.le τ)) v
        ⟨formTimeDepPropagator hfam (clampTime T τ) s (w : H),
          (formTimeDepPropagator_mem_domain hfam (clampTime_mem_Icc hfam.T_pos.le τ) hs w).1⟩ :=
  rfl

theorem continuous_formIntegrand
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {s : ℝ} (hs : s ∈ Icc (-T) T) (v w : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    Continuous (formIntegrand hfam hs v w) := by
  have hc := continuousOn_formQuadForm_apply hfam hs v w
  have hcomp : Continuous (fun τ : ℝ ↦ (if hτ : clampTime T τ ∈ Icc (-T) T then
      formQuadForm hT₀ hT₀_nn H_fam μ (clampTime T τ) (hfam.hsa _ hτ) (hfam.hnn _ hτ)
        (hfam.hdom _ hτ) v ⟨formTimeDepPropagator hfam (clampTime T τ) s (w : H),
          (formTimeDepPropagator_mem_domain hfam hτ hs w).1⟩ else 0)) :=
    hc.comp_continuous (continuous_clampTime T) (fun τ ↦ clampTime_mem_Icc hfam.T_pos.le τ)
  exact hcomp.congr fun τ ↦ dite_eq_left (clampTime_mem_Icc hfam.T_pos.le τ)

private lemma exists_grid_approx_formRieszOp
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    (v : (refFormHalf T₀ hT₀ hT₀_nn).domain) {η₁ δg : ℝ} (hη₁ : 0 < η₁) (hδg : 0 < δg) :
    ∃ (K₀ : ℕ) (a : Fin (K₀ + 1) → ℝ) (ha : ∀ m, a m ∈ Icc (-T) T)
      (g : Fin (K₀ + 1) → (refFormHalf T₀ hT₀ hT₀_nn).domain),
      ∀ τ ∈ Icc (-T) T, ∃ m : Fin (K₀ + 1), |τ - a m| ≤ δg ∧
        ‖formRieszOp hfam (ha m) v - (g m : H)‖ < η₁ := by
  have hT := hfam.T_pos
  have hS : IsSelfAdjoint (refFormHalf T₀ hT₀ hT₀_nn) := by
    rw [refFormHalf_def]
    exact isSelfAdjoint_rpow (isSelfAdjoint_addBounded hT₀ (_root_.IsSelfAdjoint.one _))
      (isNonnegative_addBounded hT₀_nn zero_le_one) (1 / 2)
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * T / δg)
  have hK₀_pos : 1 ≤ K₀ := by
    by_contra! h0
    have hK0 : K₀ = 0 := by omega
    rw [hK0, Nat.cast_zero] at hK₀
    linarith [div_pos (by linarith : 0 < 2 * T) hδg]
  have hK₀_real : (0 : ℝ) < K₀ := Nat.cast_pos.2 hK₀_pos
  let a : Fin (K₀ + 1) → ℝ := fun m ↦ -T + ((m : ℝ) / (K₀ : ℝ)) * (2 * T)
  have ha : ∀ m : Fin (K₀ + 1), a m ∈ Icc (-T) T := fun m ↦ by
    have hm_le : ((m : ℕ) : ℝ) ≤ K₀ := by exact_mod_cast Nat.lt_succ_iff.1 m.isLt
    have hm_div : ((m : ℝ) / (K₀ : ℝ)) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hK₀_real).2 hm_le⟩
    refine ⟨?_, ?_⟩
    · dsimp only [a]; nlinarith [hm_div.1]
    · dsimp only [a]; nlinarith [hm_div.2]
  have hg_ex : ∀ m : Fin (K₀ + 1), ∃ gm : (refFormHalf T₀ hT₀ hT₀_nn).domain,
      ‖formRieszOp hfam (ha m) v - (gm : H)‖ < η₁ := fun m ↦ by
    obtain ⟨gm_val, hgm_dom, hgm_dist⟩ := Metric.mem_closure_iff.1
      (hS.dense_domain (formRieszOp hfam (ha m) v)) η₁ hη₁
    rw [dist_eq_norm] at hgm_dist
    exact ⟨⟨gm_val, hgm_dom⟩, hgm_dist⟩
  choose g hg using hg_ex
  refine ⟨K₀, a, ha, g, fun τ hτ ↦ ?_⟩
  set x : ℝ := ((τ + T) / (2 * T)) * (K₀ : ℝ)
  have hx0 : 0 ≤ x := by
    have h1 : 0 ≤ τ + T := by linarith [hτ.1]
    positivity
  have hxK : x ≤ (K₀ : ℝ) := by
    have h1 : (τ + T) / (2 * T) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [hτ.2])
    calc x = ((τ + T) / (2 * T)) * (K₀ : ℝ) := rfl
      _ ≤ 1 * (K₀ : ℝ) := mul_le_mul_of_nonneg_right h1 hK₀_real.le
      _ = (K₀ : ℝ) := one_mul _
  set m_nat : ℕ := Nat.floor x
  have hm_le : m_nat ≤ K₀ := by
    rw [← Nat.cast_le (α := ℝ)]
    exact (Nat.floor_le hx0).trans hxK
  let m : Fin (K₀ + 1) := ⟨m_nat, Nat.lt_succ_of_le hm_le⟩
  refine ⟨m, ?_, hg m⟩
  have hfl : (m_nat : ℝ) ≤ x := Nat.floor_le hx0
  have hlt : x < (m_nat : ℝ) + 1 := Nat.lt_floor_add_one x
  have hτ_eq : τ = -T + (x / (K₀ : ℝ)) * (2 * T) := by
    dsimp only [x]; field_simp [hK₀_real.ne']; ring
  have hdiff_eq : τ - a m = ((x - (m_nat : ℝ)) / (K₀ : ℝ)) * (2 * T) := by
    rw [hτ_eq]; dsimp only [a, m]; ring
  rw [hdiff_eq, abs_mul, abs_div, abs_of_nonneg (sub_nonneg.2 hfl),
    abs_of_pos hK₀_real, abs_of_pos (by positivity : 0 < 2 * T)]
  have hxm1 : x - (m_nat : ℝ) ≤ 1 := by linarith
  have hK_lt : 2 * T / (K₀ : ℝ) < δg := (div_lt_iff₀ hK₀_real).2 <| by
    have := (div_lt_iff₀ hδg).1 hK₀
    linarith
  calc ((x - (m_nat : ℝ)) / (K₀ : ℝ)) * (2 * T)
      ≤ (1 / (K₀ : ℝ)) * (2 * T) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hxm1 hK₀_real.le) (by positivity)
    _ = 2 * T / (K₀ : ℝ) := by ring
    _ ≤ δg := hK_lt.le

private lemma norm_refInvSqrt_stoneStep_sub_formTimeDepPropagator_le
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {t s τ τ' θ : ℝ} (_ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T)
    (hτ : τ ∈ Icc (-T) T) {N j : ℕ} (hN : N ≠ 0) (hτ_def : τ = s + ((j : ℝ) / (N : ℝ)) * (t - s))
    (hθ : |θ| ≤ |t - s| / (N : ℝ)) (hτ' : |τ' - τ| ≤ |t - s| / (N : ℝ))
    (w : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    ‖refInvSqrt T₀ hT₀ (stoneStep H_fam τ θ (piecewiseStone H_fam τ s j (w : H)) -
        formTimeDepPropagator hfam τ' s (w : H))‖ ≤
      ((c₂ + μ) * Real.sqrt (c₂ / c₁) *
          (Real.sqrt (c₂ / c₁) * Real.exp ((L / (2 * c₁)) * (2 * T))) +
        (c₂ / c₁) ^ 2 * Real.exp ((L / c₁) * (2 * T)) * L * (2 * T) +
        (c₂ / c₁) ^ 2 * Real.exp ((L / c₁) * (2 * T)) * (L * (2 * T) + c₂ + μ)) *
        (|t - s| / (N : ℝ)) * ‖refFormHalf T₀ hT₀ hT₀_nn w‖ := by
  have hc₁ := hfam.c₁_pos; have hc₂ := hfam.c₂_pos; have hL := hfam.L_nonneg
  have hμ := hfam.μ_nonneg; have hT := hfam.T_pos
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  set M := Real.sqrt (c₂ / c₁) * Real.exp ((L / (2 * c₁)) * (2 * T))
  set Ujw : (refFormHalf T₀ hT₀ hT₀_nn).domain :=
    ⟨piecewiseStone H_fam τ s j (w : H), (piecewiseStone_mem_form hfam hτ hs j w).1⟩
  have hUjw_bd : ‖refFormHalf T₀ hT₀ hT₀_nn Ujw‖ ≤ M * ‖refFormHalf T₀ hT₀ hT₀_nn w‖ := by
    have hts : |τ - s| ≤ 2 * T := abs_le.2 ⟨by linarith [hτ.1, hs.2], by linarith [hτ.2, hs.1]⟩
    exact (piecewiseStone_mem_form hfam hτ hs j w).2.trans (by dsimp only [M]; gcongr)
  have h1 : ‖refInvSqrt T₀ hT₀ ((stoneStep H_fam τ θ - 1) (Ujw : H))‖ ≤
      ((c₂ + μ) * Real.sqrt (c₂ / c₁) * M) * (|t - s| / (N : ℝ)) *
        ‖refFormHalf T₀ hT₀ hT₀_nn w‖ := by
    refine norm_refInvSqrt_le_of_inner hT₀ (by positivity) fun z ↦ ?_
    set vz : (refFormHalf T₀ hT₀ hT₀_nn).domain :=
      ⟨refInvSqrt T₀ hT₀ z, refInvSqrt_mem_rpow_half_domain hT₀ hT₀_nn z⟩
    have hst := (stoneStep_sub_one_inner hfam hτ θ vz Ujw).1
    rw [hst, Complex.norm_mul, norm_neg, Complex.norm_I, one_mul]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := θ)
      (C := (c₂ + μ) * ‖refFormHalf T₀ hT₀ hT₀_nn vz‖ *
        (Real.sqrt (c₂ / c₁) * ‖refFormHalf T₀ hT₀ hT₀_nn Ujw‖))
      fun σ _ ↦ by
        have hq := norm_formQuadForm_le hfam hτ vz ⟨stoneStep H_fam τ σ (Ujw : H),
          (stoneStep_mem_form hfam hτ σ Ujw.2).1⟩
        have hrp := stoneStep_rpow_bound hfam hτ σ Ujw
        exact hq.trans (mul_le_mul_of_nonneg_left hrp (by positivity))
    rw [sub_zero, rpow_half_refInvSqrt_apply hT₀ hT₀_nn z] at hbd
    refine hbd.trans ?_
    calc (c₂ + μ) * ‖z‖ * (Real.sqrt (c₂ / c₁) * ‖refFormHalf T₀ hT₀ hT₀_nn Ujw‖) * |θ|
        ≤ (c₂ + μ) * ‖z‖ * (Real.sqrt (c₂ / c₁) * (M * ‖refFormHalf T₀ hT₀ hT₀_nn w‖)) *
            (|t - s| / (N : ℝ)) := by gcongr
      _ = ((c₂ + μ) * Real.sqrt (c₂ / c₁) * M) * (|t - s| / (N : ℝ)) *
            ‖refFormHalf T₀ hT₀ hT₀_nn w‖ * ‖z‖ := by ring
  have h2 : ‖refInvSqrt T₀ hT₀ (piecewiseStone H_fam τ s j (w : H) -
      formTimeDepPropagator hfam τ s (w : H))‖ ≤
      ((c₂ / c₁) ^ 2 * Real.exp ((L / c₁) * (2 * T)) * L * (2 * T)) *
        (|t - s| / (N : ℝ)) * ‖refFormHalf T₀ hT₀ hT₀_nn w‖ := by
    by_cases hj0 : j = 0
    · have hτs : τ = s := by rw [hτ_def, hj0]; simp
      rw [hτs, hj0, piecewiseStone_zero, formTimeDepPropagator_self, sub_self,
        ContinuousLinearMap.map_zero, norm_zero]
      exact mul_nonneg (by positivity) (norm_nonneg _)
    · have hinv0 : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hlim_RA : Tendsto (fun m : ℕ ↦ ‖refInvSqrt T₀ hT₀
          ((piecewiseStone H_fam τ s j - piecewiseStone H_fam τ s m) (w : H))‖) atTop
          (𝓝 ‖refInvSqrt T₀ hT₀ (piecewiseStone H_fam τ s j (w : H) -
            formTimeDepPropagator hfam τ s (w : H))‖) :=
        (((refInvSqrt T₀ hT₀).continuous.tendsto _).comp
          (tendsto_const_nhds.sub
            (tendsto_piecewiseStone_formTimeDepPropagator hfam hτ hs (w : H)))).norm
      set K_p := (c₂ / c₁) ^ 2 * Real.exp ((L / c₁) * (2 * T)) * L * (2 * T)
      have hlim_rhs : Tendsto (fun m : ℕ ↦
          K_p * ((j : ℝ)⁻¹ + (m : ℝ)⁻¹) * |τ - s| * ‖refFormHalf T₀ hT₀ hT₀_nn w‖) atTop
          (𝓝 (K_p * ((j : ℝ)⁻¹ + 0) * |τ - s| * ‖refFormHalf T₀ hT₀ hT₀_nn w‖)) :=
        ((((tendsto_const_nhds (x := (j : ℝ)⁻¹)).add hinv0).const_mul K_p).mul_const
          |τ - s|).mul_const ‖refFormHalf T₀ hT₀ hT₀_nn w‖
      have hle := le_of_tendsto_of_tendsto hlim_RA hlim_rhs (by
        filter_upwards [eventually_ge_atTop 1] with m hm
        exact norm_refInvSqrt_piecewiseStone_sub_le hfam hτ hs hj0
          (Nat.pos_iff_ne_zero.1 hm) w)
      have hj_pos : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hj0
      have hτs_abs : (j : ℝ)⁻¹ * |τ - s| = |t - s| / (N : ℝ) := by
        rw [hτ_def, add_sub_cancel_left, abs_mul, abs_div,
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hNpos]
        field_simp [hj_pos]
      rw [add_zero] at hle
      exact hle.trans_eq (by rw [← hτs_abs]; ring)
  have h3 : ‖refInvSqrt T₀ hT₀ (formTimeDepPropagator hfam τ s (w : H) -
      formTimeDepPropagator hfam τ' s (w : H))‖ ≤
      ((c₂ / c₁) ^ 2 * Real.exp ((L / c₁) * (2 * T)) * (L * (2 * T) + c₂ + μ)) *
        (|t - s| / (N : ℝ)) * ‖refFormHalf T₀ hT₀ hT₀_nn w‖ := by
    have hb := norm_refInvSqrt_formTimeDepPropagator_time_sub_le hfam τ' τ s s w
    rw [sub_self, abs_zero, add_zero, abs_sub_comm τ τ'] at hb
    refine hb.trans ?_
    gcongr
  have hsplit : stoneStep H_fam τ θ (piecewiseStone H_fam τ s j (w : H)) -
      formTimeDepPropagator hfam τ' s (w : H) =
      (stoneStep H_fam τ θ - 1) (Ujw : H) +
        (piecewiseStone H_fam τ s j (w : H) - formTimeDepPropagator hfam τ s (w : H)) +
        (formTimeDepPropagator hfam τ s (w : H) - formTimeDepPropagator hfam τ' s (w : H)) := by
    simp only [_root_.sub_apply, one_apply_eq_self, Ujw]; abel
  rw [hsplit, (refInvSqrt T₀ hT₀).map_add, (refInvSqrt T₀ hT₀).map_add]
  have htri : ‖refInvSqrt T₀ hT₀ ((stoneStep H_fam τ θ - 1) (Ujw : H)) +
        refInvSqrt T₀ hT₀ (piecewiseStone H_fam τ s j (w : H) -
          formTimeDepPropagator hfam τ s (w : H)) +
        refInvSqrt T₀ hT₀ (formTimeDepPropagator hfam τ s (w : H) -
          formTimeDepPropagator hfam τ' s (w : H))‖ ≤
      ‖refInvSqrt T₀ hT₀ ((stoneStep H_fam τ θ - 1) (Ujw : H))‖ +
        ‖refInvSqrt T₀ hT₀ (piecewiseStone H_fam τ s j (w : H) -
          formTimeDepPropagator hfam τ s (w : H))‖ +
        ‖refInvSqrt T₀ hT₀ (formTimeDepPropagator hfam τ s (w : H) -
          formTimeDepPropagator hfam τ' s (w : H))‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  exact htri.trans ((add_le_add (add_le_add h1 h2) h3).trans_eq (by ring))

/-- Weak Schrödinger integral equation from `s` to `t` (`thm:uo-form-tdprop(3)`). -/
theorem inner_formTimeDepPropagator_sub_self_eq_integral
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T)
    (v w : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    ⟪(v : H), formTimeDepPropagator hfam t s (w : H) - (w : H)⟫_ℂ =
      -Complex.I * ∫ τ in s..t, formIntegrand hfam hs v w τ := by
  by_cases hts : t = s
  · subst hts; simp
  have hc₁ := hfam.c₁_pos; have hc₂ := hfam.c₂_pos; have hL := hfam.L_nonneg
  have hμ := hfam.μ_nonneg; have hT := hfam.T_pos
  have hS : IsSelfAdjoint (refFormHalf T₀ hT₀ hT₀_nn) := by
    rw [refFormHalf_def]
    exact isSelfAdjoint_rpow (isSelfAdjoint_addBounded hT₀ (_root_.IsSelfAdjoint.one _))
      (isNonnegative_addBounded hT₀_nn zero_le_one) (1 / 2)
  have hLHS_lim : Tendsto (fun N : ℕ ↦ ⟪(v : H), (piecewiseStone H_fam t s N - 1) (w : H)⟫_ℂ)
      atTop (𝓝 ⟪(v : H), formTimeDepPropagator hfam t s (w : H) - (w : H)⟫_ℂ) :=
    tendsto_const_nhds.inner ((tendsto_piecewiseStone_formTimeDepPropagator hfam ht hs (w : H)).sub
      tendsto_const_nhds)
  suffices hRHS_lim : Tendsto (fun N : ℕ ↦ ⟪(v : H), (piecewiseStone H_fam t s N - 1) (w : H)⟫_ℂ)
      atTop (𝓝 (-Complex.I * ∫ τ in s..t, formIntegrand hfam hs v w τ)) by
    exact tendsto_nhds_unique hLHS_lim hRHS_lim
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M := Real.sqrt (c₂ / c₁) * Real.exp ((L / (2 * c₁)) * (2 * T))
  set M₂ := (Real.sqrt (c₂ / c₁) + 1) * M
  set C_RA := ((c₂ + μ) * Real.sqrt (c₂ / c₁) * M +
    (c₂ / c₁) ^ 2 * Real.exp ((L / c₁) * (2 * T)) * L * (2 * T) +
    (c₂ / c₁) ^ 2 * Real.exp ((L / c₁) * (2 * T)) * (L * (2 * T) + c₂ + μ)) * |t - s|
  set η₀ := ε / (6 * (|t - s| + 1))
  have hη₀ : 0 < η₀ := by positivity
  have hM₂ : 0 ≤ M₂ := by positivity
  have hC_RA : 0 ≤ C_RA := by positivity
  set δg := η₀ / ((L + 1) * (‖refFormHalf T₀ hT₀ hT₀_nn v‖ + 1) *
    (M₂ * ‖refFormHalf T₀ hT₀ hT₀_nn w‖ + 1))
  set η₁ := η₀ / (M₂ * ‖refFormHalf T₀ hT₀ hT₀_nn w‖ + 1)
  obtain ⟨K₀, a, ha, g, hgrid⟩ := exists_grid_approx_formRieszOp hfam v (η₁ := η₁) (δg := δg)
    (by positivity) (by positivity)
  set G_max : ℝ := ∑ m : Fin (K₀ + 1), ‖refFormHalf T₀ hT₀ hT₀_nn (g m)‖
  have hG_max : 0 ≤ G_max := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set C₁ : ℝ := L * |t - s| * ‖refFormHalf T₀ hT₀ hT₀_nn v‖ *
    (Real.sqrt (c₂ / c₁) * M * ‖refFormHalf T₀ hT₀ hT₀_nn w‖)
  set C₂ : ℝ := G_max * Real.sqrt (C_RA * M₂ * ‖refFormHalf T₀ hT₀ hT₀_nn w‖ ^ 2)
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  have hN_small : Tendsto (fun N : ℕ ↦ C₁ * (N : ℝ)⁻¹ + C₂ * Real.sqrt (N : ℝ)⁻¹) atTop (𝓝 0) := by
    have hinv0 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hrt0 : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)⁻¹) atTop (𝓝 0) := by
      have h := hinv0.sqrt; rwa [Real.sqrt_zero] at h
    have hsum := ((tendsto_const_nhds (x := C₁)).mul hinv0).add
      ((tendsto_const_nhds (x := C₂)).mul hrt0)
    simpa only [mul_zero, add_zero] using hsum
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hN_small η₀ hη₀
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN_ne : N ≠ 0 := Nat.pos_iff_ne_zero.1 hN1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN1
  have hN_err : C₁ * (N : ℝ)⁻¹ + C₂ * Real.sqrt (N : ℝ)⁻¹ < η₀ := by
    have h := hN₀ N (le_trans (le_max_left _ _) hN)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  have h_stone := inner_piecewiseStone_sub_one_eq_sum hfam ht hs hN_ne v w
  have hint_split : ∫ τ in s..t, formIntegrand hfam hs v w τ =
      ∑ j : Fin N, ∫ θ in (0 : ℝ)..((t - s) / (N : ℝ)),
        formIntegrand hfam hs v w (s + (((j : ℕ) : ℝ) / (N : ℝ)) * (t - s) + θ) := by
    let p : ℕ → ℝ := fun k ↦ s + ((k : ℝ) / (N : ℝ)) * (t - s)
    have hp0 : p 0 = s := by simp [p]
    have hpN : p N = t := by dsimp only [p]; rw [div_self hN_pos.ne', one_mul]; ring
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := formIntegrand hfam hs v w) (a := p)
      (fun k _ ↦ (continuous_formIntegrand hfam hs v w).intervalIntegrable (p k) (p (k + 1)))
      (n := N)
    rw [hp0, hpN, ← Fin.sum_univ_eq_sum_range] at hsum
    rw [← hsum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hp_succ : p ((j : ℕ) + 1) = p j + (t - s) / (N : ℝ) := by
      dsimp only [p]; push_cast; ring
    have heq := intervalIntegral.integral_comp_add_left (formIntegrand hfam hs v w) (p j)
      (a := 0) (b := (t - s) / (N : ℝ))
    rw [add_zero] at heq
    rw [hp_succ, ← heq]
  rw [dist_eq_norm, h_stone, hint_split, ← mul_sub, norm_mul, norm_neg, Complex.norm_I, one_mul,
    ← Finset.sum_sub_distrib]
  have hterm_bd (j : Fin N) :
      ‖(∫ θ in (0 : ℝ)..((t - s) / (N : ℝ)),
          formQuadForm hT₀ hT₀_nn H_fam μ (s + (((j : ℕ) : ℝ) / (N : ℝ)) * (t - s))
            (hfam.hsa _ (affine_mem_Icc ht hs (by positivity)
              (div_le_one_of_le₀ (by exact_mod_cast j.isLt.le) hN_pos.le)))
            (hfam.hnn _ (affine_mem_Icc ht hs (by positivity)
              (div_le_one_of_le₀ (by exact_mod_cast j.isLt.le) hN_pos.le)))
            (hfam.hdom _ (affine_mem_Icc ht hs (by positivity)
              (div_le_one_of_le₀ (by exact_mod_cast j.isLt.le) hN_pos.le)))
            v ⟨stoneStep H_fam (s + (((j : ℕ) : ℝ) / (N : ℝ)) * (t - s)) θ
                (piecewiseStone H_fam (s + (((j : ℕ) : ℝ) / (N : ℝ)) * (t - s)) s j (w : H)),
              (stoneStep_mem_form hfam (affine_mem_Icc ht hs (by positivity)
                (div_le_one_of_le₀ (by exact_mod_cast j.isLt.le) hN_pos.le)) θ
                (piecewiseStone_mem_form hfam (affine_mem_Icc ht hs (by positivity)
                  (div_le_one_of_le₀ (by exact_mod_cast j.isLt.le) hN_pos.le)) hs j w).1).1⟩) -
        (∫ θ in (0 : ℝ)..((t - s) / (N : ℝ)),
          formIntegrand hfam hs v w (s + (((j : ℕ) : ℝ) / (N : ℝ)) * (t - s) + θ))‖ ≤
        (|t - s| / (N : ℝ)) * (3 * η₀) := by
    set τ := s + (((j : ℕ) : ℝ) / (N : ℝ)) * (t - s)
    have hτ : τ ∈ Icc (-T) T := affine_mem_Icc ht hs (by positivity)
      (div_le_one_of_le₀ (by exact_mod_cast j.isLt.le) hN_pos.le)
    set Ujw : (refFormHalf T₀ hT₀ hT₀_nn).domain :=
      ⟨piecewiseStone H_fam τ s j (w : H), (piecewiseStone_mem_form hfam hτ hs j w).1⟩
    have hcont1 : Continuous (fun θ : ℝ ↦ formQuadForm hT₀ hT₀_nn H_fam μ τ (hfam.hsa τ hτ)
        (hfam.hnn τ hτ) (hfam.hdom τ hτ) v
        ⟨stoneStep H_fam τ θ (Ujw : H), (stoneStep_mem_form hfam hτ θ Ujw.2).1⟩) :=
      (stoneStep_sub_one_inner hfam hτ 0 v Ujw).2
    have hcont2 : Continuous (fun θ : ℝ ↦ formIntegrand hfam hs v w (τ + θ)) :=
      (continuous_formIntegrand hfam hs v w).comp (continuous_const.add continuous_id)
    rw [← intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _)
      (hcont2.intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
      (b := (t - s) / (N : ℝ)) fun θ hθ ↦ ?_).trans_eq (by
      rw [sub_zero, abs_div, abs_of_pos hN_pos, mul_comm])
    have hθ_le : |θ| ≤ |t - s| / (N : ℝ) := by
      have hθu := Set.uIoc_subset_uIcc hθ
      rcases le_total 0 ((t - s) / (N : ℝ)) with h0 | h0
      · rw [Set.uIcc_of_le h0] at hθu
        have hts0 : 0 ≤ t - s := by
          nlinarith [div_mul_cancel₀ (t - s) hN_pos.ne', mul_nonneg h0 hN_pos.le]
        rw [abs_of_nonneg hθu.1, abs_of_nonneg hts0]
        exact hθu.2
      · rw [Set.uIcc_of_ge h0] at hθu
        have hts0 : t - s ≤ 0 := by
          by_contra! hpos; exact absurd h0 (not_le.2 (div_pos hpos hN_pos))
        rw [abs_of_nonpos hθu.2, abs_of_nonpos hts0]
        calc -θ ≤ -((t - s) / (N : ℝ)) := neg_le_neg hθu.1
          _ = -(t - s) / (N : ℝ) := by ring
    set τ' := clampTime T (τ + θ)
    have hτ' : τ' ∈ Icc (-T) T := clampTime_mem_Icc hT.le _
    have hτ'_diff : |τ' - τ| ≤ |t - s| / (N : ℝ) := by
      have h1 := abs_clampTime_sub_le T (τ + θ) τ
      rw [clampTime_eq_self hτ, add_sub_cancel_left] at h1
      exact h1.trans hθ_le
    set u₁ : (refFormHalf T₀ hT₀ hT₀_nn).domain :=
      ⟨stoneStep H_fam τ θ (Ujw : H), (stoneStep_mem_form hfam hτ θ Ujw.2).1⟩
    set u₂ : (refFormHalf T₀ hT₀ hT₀_nn).domain :=
      ⟨formTimeDepPropagator hfam τ' s (w : H), (formTimeDepPropagator_mem_domain hfam hτ' hs w).1⟩
    have hUjw_bd : ‖refFormHalf T₀ hT₀ hT₀_nn Ujw‖ ≤ M * ‖refFormHalf T₀ hT₀ hT₀_nn w‖ := by
      have hts_τ : |τ - s| ≤ 2 * T := abs_le.2 ⟨by linarith [hτ.1, hs.2], by linarith [hτ.2, hs.1]⟩
      exact (piecewiseStone_mem_form hfam hτ hs j w).2.trans (by dsimp only [M]; gcongr)
    have hu₁_bd : ‖refFormHalf T₀ hT₀ hT₀_nn u₁‖ ≤
        Real.sqrt (c₂ / c₁) * M * ‖refFormHalf T₀ hT₀ hT₀_nn w‖ :=
      (stoneStep_rpow_bound hfam hτ θ Ujw).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hUjw_bd (by positivity))
    have hu₂_bd : ‖refFormHalf T₀ hT₀ hT₀_nn u₂‖ ≤ M * ‖refFormHalf T₀ hT₀ hT₀_nn w‖ := by
      have hts_τ' : |τ' - s| ≤ 2 * T :=
        abs_le.2 ⟨by linarith [hτ'.1, hs.2], by linarith [hτ'.2, hs.1]⟩
      exact (formTimeDepPropagator_mem_domain hfam hτ' hs w).2.trans (by dsimp only [M]; gcongr)
    have hu₁₂_bd : ‖refFormHalf T₀ hT₀ hT₀_nn (u₁ - u₂)‖ ≤
        M₂ * ‖refFormHalf T₀ hT₀ hT₀_nn w‖ := by
      rw [(refFormHalf T₀ hT₀ hT₀_nn).map_sub u₁ u₂]
      refine (norm_sub_le _ _).trans ?_
      exact (add_le_add hu₁_bd hu₂_bd).trans_eq (by dsimp only [M₂]; ring)
    have hpart1 : ‖formQuadForm hT₀ hT₀_nn H_fam μ τ (hfam.hsa τ hτ) (hfam.hnn τ hτ)
          (hfam.hdom τ hτ) v u₁ -
        formQuadForm hT₀ hT₀_nn H_fam μ τ' (hfam.hsa τ' hτ') (hfam.hnn τ' hτ')
          (hfam.hdom τ' hτ') v u₁‖ ≤ C₁ * (N : ℝ)⁻¹ := by
      have hl := hfam.hlip τ hτ τ' hτ' v u₁
      rw [abs_sub_comm τ τ'] at hl
      refine hl.trans ?_
      calc L * |τ' - τ| * ‖refFormHalf T₀ hT₀ hT₀_nn v‖ * ‖refFormHalf T₀ hT₀ hT₀_nn u₁‖
          ≤ L * (|t - s| / (N : ℝ)) * ‖refFormHalf T₀ hT₀ hT₀_nn v‖ *
              (Real.sqrt (c₂ / c₁) * M * ‖refFormHalf T₀ hT₀ hT₀_nn w‖) := by gcongr
        _ = C₁ * (N : ℝ)⁻¹ := by dsimp only [C₁]; rw [div_eq_mul_inv]; ring
    obtain ⟨m, hm_close, hm_g⟩ := hgrid τ' hτ'
    have hpart2 : ‖formQuadForm hT₀ hT₀_nn H_fam μ τ' (hfam.hsa τ' hτ') (hfam.hnn τ' hτ')
          (hfam.hdom τ' hτ') v (u₁ - u₂)‖ ≤ 2 * η₀ + C₂ * Real.sqrt (N : ℝ)⁻¹ := by
      have hrepr : formQuadForm hT₀ hT₀_nn H_fam μ τ' (hfam.hsa τ' hτ') (hfam.hnn τ' hτ')
          (hfam.hdom τ' hτ') v (u₁ - u₂) =
          ⟪formRieszOp hfam hτ' v, refFormHalf T₀ hT₀ hT₀_nn (u₁ - u₂)⟫_ℂ := by
        rw [← formQuadForm_symm hfam hτ' (u₁ - u₂) v,
          ← inner_formRieszOp_rpow_half hfam hτ' (u₁ - u₂) v, RCLike.star_def, inner_conj_symm]
      have hsplit_g : formRieszOp hfam hτ' v =
          (formRieszOp hfam hτ' v - formRieszOp hfam (ha m) v) +
            (formRieszOp hfam (ha m) v - (g m : H)) + (g m : H) := by abel
      rw [hrepr, hsplit_g, inner_add_left, inner_add_left]
      have ha1 : ‖⟪formRieszOp hfam hτ' v - formRieszOp hfam (ha m) v,
            refFormHalf T₀ hT₀ hT₀_nn (u₁ - u₂)⟫_ℂ‖ ≤ η₀ := by
        have hlip_B := norm_formRieszOp_sub_le hfam hτ' (ha m) v
        calc ‖⟪formRieszOp hfam hτ' v - formRieszOp hfam (ha m) v,
              refFormHalf T₀ hT₀ hT₀_nn (u₁ - u₂)⟫_ℂ‖
            ≤ ‖formRieszOp hfam hτ' v - formRieszOp hfam (ha m) v‖ *
                ‖refFormHalf T₀ hT₀ hT₀_nn (u₁ - u₂)‖ := norm_inner_le_norm _ _
          _ ≤ (L * |τ' - a m| * ‖refFormHalf T₀ hT₀ hT₀_nn v‖) *
                (M₂ * ‖refFormHalf T₀ hT₀ hT₀_nn w‖) :=
              mul_le_mul hlip_B hu₁₂_bd (norm_nonneg _) (by positivity)
          _ ≤ ((L + 1) * δg * (‖refFormHalf T₀ hT₀ hT₀_nn v‖ + 1)) *
                (M₂ * ‖refFormHalf T₀ hT₀ hT₀_nn w‖ + 1) := by gcongr <;> linarith
          _ = η₀ := by dsimp only [δg]; field_simp
      have ha2 : ‖⟪formRieszOp hfam (ha m) v - (g m : H),
            refFormHalf T₀ hT₀ hT₀_nn (u₁ - u₂)⟫_ℂ‖ ≤ η₀ := by
        calc ‖⟪formRieszOp hfam (ha m) v - (g m : H),
              refFormHalf T₀ hT₀ hT₀_nn (u₁ - u₂)⟫_ℂ‖
            ≤ ‖formRieszOp hfam (ha m) v - (g m : H)‖ *
                ‖refFormHalf T₀ hT₀ hT₀_nn (u₁ - u₂)‖ := norm_inner_le_norm _ _
          _ ≤ η₁ * (M₂ * ‖refFormHalf T₀ hT₀ hT₀_nn w‖ + 1) :=
              mul_le_mul hm_g.le (hu₁₂_bd.trans (by linarith)) (norm_nonneg _) (by positivity)
          _ = η₀ := by dsimp only [η₁]; field_simp
      have ha3 : ‖⟪(g m : H), refFormHalf T₀ hT₀ hT₀_nn (u₁ - u₂)⟫_ℂ‖ ≤
          C₂ * Real.sqrt (N : ℝ)⁻¹ := by
        have hfa := (hS.isFormalAdjoint (g m) (u₁ - u₂)).symm
        change ⟪(g m : H), refFormHalf T₀ hT₀ hT₀_nn (u₁ - u₂)⟫_ℂ =
          ⟪refFormHalf T₀ hT₀ hT₀_nn (g m), ((u₁ - u₂ : _) : H)⟫_ℂ at hfa
        rw [hfa]
        have hinterp := norm_sq_le_norm_refInvSqrt_mul_rpow_half hT₀ hT₀_nn (u₁ - u₂)
        have hRA := norm_refInvSqrt_stoneStep_sub_formTimeDepPropagator_le hfam ht hs hτ
          hN_ne rfl hθ_le hτ'_diff w
        have hgm_le : ‖refFormHalf T₀ hT₀ hT₀_nn (g m)‖ ≤ G_max :=
          Finset.single_le_sum (fun m' _ ↦ norm_nonneg (refFormHalf T₀ hT₀ hT₀_nn (g m')))
            (Finset.mem_univ m)
        have hsq_u : ‖((u₁ - u₂ : _) : H)‖ ^ 2 ≤
            (C_RA * M₂ * ‖refFormHalf T₀ hT₀ hT₀_nn w‖ ^ 2) * (N : ℝ)⁻¹ := by
          refine hinterp.trans ((mul_le_mul hRA hu₁₂_bd (norm_nonneg _)
            (by positivity)).trans_eq ?_)
          dsimp only [C_RA, M]; rw [div_eq_mul_inv]; ring
        have hnorm_u : ‖((u₁ - u₂ : _) : H)‖ ≤
            Real.sqrt (C_RA * M₂ * ‖refFormHalf T₀ hT₀ hT₀_nn w‖ ^ 2) * Real.sqrt (N : ℝ)⁻¹ := by
          rw [← Real.sqrt_mul (by positivity)]
          exact Real.le_sqrt_of_sq_le hsq_u
        calc ‖⟪refFormHalf T₀ hT₀ hT₀_nn (g m), ((u₁ - u₂ : _) : H)⟫_ℂ‖
            ≤ ‖refFormHalf T₀ hT₀ hT₀_nn (g m)‖ * ‖((u₁ - u₂ : _) : H)‖ :=
              norm_inner_le_norm _ _
          _ ≤ G_max * (Real.sqrt (C_RA * M₂ * ‖refFormHalf T₀ hT₀ hT₀_nn w‖ ^ 2) *
                Real.sqrt (N : ℝ)⁻¹) := mul_le_mul hgm_le hnorm_u (norm_nonneg _) hG_max
          _ = C₂ * Real.sqrt (N : ℝ)⁻¹ := by dsimp only [C₂]; ring
      exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
        (by linarith)
    change ‖formQuadForm hT₀ hT₀_nn H_fam μ τ (hfam.hsa τ hτ) (hfam.hnn τ hτ)
          (hfam.hdom τ hτ) v u₁ -
        formQuadForm hT₀ hT₀_nn H_fam μ τ' (hfam.hsa τ' hτ') (hfam.hnn τ' hτ')
          (hfam.hdom τ' hτ') v u₂‖ ≤ 3 * η₀
    rw [show formQuadForm hT₀ hT₀_nn H_fam μ τ (hfam.hsa τ hτ) (hfam.hnn τ hτ)
          (hfam.hdom τ hτ) v u₁ -
        formQuadForm hT₀ hT₀_nn H_fam μ τ' (hfam.hsa τ' hτ') (hfam.hnn τ' hτ')
          (hfam.hdom τ' hτ') v u₂ =
        (formQuadForm hT₀ hT₀_nn H_fam μ τ (hfam.hsa τ hτ) (hfam.hnn τ hτ)
            (hfam.hdom τ hτ) v u₁ -
          formQuadForm hT₀ hT₀_nn H_fam μ τ' (hfam.hsa τ' hτ') (hfam.hnn τ' hτ')
            (hfam.hdom τ' hτ') v u₁) +
        formQuadForm hT₀ hT₀_nn H_fam μ τ' (hfam.hsa τ' hτ') (hfam.hnn τ' hτ')
          (hfam.hdom τ' hτ') v (u₁ - u₂) by rw [formQuadForm_sub_right hfam hτ']; ring]
    exact (norm_add_le _ _).trans (by linarith)
  calc ‖∑ j : Fin N, _‖
      ≤ ∑ j : Fin N, ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin N, (|t - s| / (N : ℝ)) * (3 * η₀) := Finset.sum_le_sum fun j _ ↦ hterm_bd j
    _ = (N : ℝ) * ((|t - s| / (N : ℝ)) * (3 * η₀)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = |t - s| * (3 * η₀) := by field_simp [hN_pos.ne']
    _ < (|t - s| + 1) * (3 * η₀) := by
        have : 0 < 3 * η₀ := by positivity
        linarith
    _ = ε / 2 := by dsimp only [η₀]; field_simp; ring
    _ < ε := half_lt_self hε

/-- Weak Schrödinger integral equation between arbitrary `t₀, t ∈ [-T, T]`. -/
theorem inner_formTimeDepPropagator_sub_eq_integral
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {t t₀ s : ℝ} (ht : t ∈ Icc (-T) T) (ht₀ : t₀ ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T)
    (v w : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    ⟪(v : H), formTimeDepPropagator hfam t s (w : H) -
        formTimeDepPropagator hfam t₀ s (w : H)⟫_ℂ =
      -Complex.I * ∫ τ in t₀..t, formIntegrand hfam hs v w τ := by
  have h1 := inner_formTimeDepPropagator_sub_self_eq_integral hfam ht hs v w
  have h2 := inner_formTimeDepPropagator_sub_self_eq_integral hfam ht₀ hs v w
  have hint := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((continuous_formIntegrand hfam hs v w).intervalIntegrable s t₀)
    ((continuous_formIntegrand hfam hs v w).intervalIntegrable t₀ t)
  rw [show formTimeDepPropagator hfam t s (w : H) - formTimeDepPropagator hfam t₀ s (w : H) =
      (formTimeDepPropagator hfam t s (w : H) - (w : H)) -
        (formTimeDepPropagator hfam t₀ s (w : H) - (w : H)) by abel,
    inner_sub_right, h1, h2, ← hint, mul_add]
  ring

/-- **Weak Schrödinger differential equation** (`thm:uo-form-tdprop(3)`):
`d/dt ⟪v, U(t, s) u⟫ = -i q_t(v, U(t, s) u)` for `t ∈ (-T, T)`. -/
theorem hasDerivAt_inner_formTimeDepPropagator
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {s t : ℝ} (hs : s ∈ Icc (-T) T) (ht : t ∈ Ioo (-T) T)
    (u v : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    HasDerivAt (fun τ : ℝ ↦ ⟪(v : H), formTimeDepPropagator hfam τ s (u : H)⟫_ℂ)
      (-Complex.I * formQuadForm hT₀ hT₀_nn H_fam μ t (hfam.hsa t (Ioo_subset_Icc_self ht))
        (hfam.hnn t (Ioo_subset_Icc_self ht)) (hfam.hdom t (Ioo_subset_Icc_self ht))
        v ⟨formTimeDepPropagator hfam t s (u : H),
          (formTimeDepPropagator_mem_domain hfam (Ioo_subset_Icc_self ht) hs u).1⟩) t := by
  have hc := continuous_formIntegrand hfam hs v u
  have hd := (intervalIntegral.integral_hasStrictDerivAt_right (hc.intervalIntegrable s t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).hasDerivAt
  have hval : formIntegrand hfam hs v u t =
      formQuadForm hT₀ hT₀_nn H_fam μ t (hfam.hsa t (Ioo_subset_Icc_self ht))
        (hfam.hnn t (Ioo_subset_Icc_self ht)) (hfam.hdom t (Ioo_subset_Icc_self ht))
        v ⟨formTimeDepPropagator hfam t s (u : H),
          (formTimeDepPropagator_mem_domain hfam (Ioo_subset_Icc_self ht) hs u).1⟩ := by
    dsimp only [formIntegrand]
    simp only [clampTime_eq_self (Ioo_subset_Icc_self ht)]
  have hd2 := ((hasDerivAt_const t ⟪(v : H), (u : H)⟫_ℂ).add
    (hd.const_mul (-Complex.I))).congr_deriv (by rw [zero_add, hval])
  refine hd2.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with τ hτ
  have heq := inner_formTimeDepPropagator_sub_self_eq_integral hfam hτ hs v u
  rwa [inner_sub_right, sub_eq_iff_eq_add'] at heq

end SchrodingerEquation

end LinearPMap

end
