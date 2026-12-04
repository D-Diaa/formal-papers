/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.TimeDependentPropagator.SchrodingerEq

/-!
# Shifted-Energy Propagation, `R_A`-Valued ODE, and Form-Domain Uniqueness

This module completes parts (2)–(4) of `thm:uo-form-tdprop`:
1. Shifted-energy propagation without `(c₂ / c₁)` prefactor loss
   (`LinearPMap.shiftedEnergy_formTimeDepPropagator_le`).
2. Strong `Q`-norm continuity of `τ ↦ A^{1/2} U(τ, s) u` and `H`-continuity of
   `τ ↦ B_H(τ) U(τ, s) u` (`LinearPMap.continuousOn_rpow_half_formTimeDepPropagator`,
   `LinearPMap.continuousOn_formRieszOp_formTimeDepPropagator`).
3. Strong `C¹` differentiability of `t ↦ R_A U(t, s) u` on `(-T, T)`
   (`LinearPMap.hasDerivAt_refInvSqrt_formTimeDepPropagator`).
4. Unified weak-`Q` product rule (`LinearPMap.hasDerivAt_inner_of_weak_form`), uniqueness of
   form-domain solutions (`LinearPMap.eq_formTimeDepPropagator_apply`), quantitative Duhamel
   form-difference stability and strong convergence
   (`LinearPMap.norm_refInvSqrt_formTimeDepPropagator_sub_le`,
   `LinearPMap.norm_formTimeDepPropagator_sub_le`,
   `LinearPMap.tendsto_formTimeDepPropagator_of_formQuadForm`), and `[Nontrivial]` non-vacuity
   witnesses.

## Main declarations

* `LinearPMap.formRieszOp_sub`, `LinearPMap.shiftedEnergy_formTimeDepPropagator_le`,
  `LinearPMap.continuousOn_rpow_half_formTimeDepPropagator`,
  `LinearPMap.continuousOn_formRieszOp_formTimeDepPropagator`,
  `LinearPMap.hasDerivAt_refInvSqrt_formTimeDepPropagator`,
  `LinearPMap.hasDerivAt_inner_of_weak_form`,
  `LinearPMap.eq_formTimeDepPropagator_apply`,
  `LinearPMap.norm_refInvSqrt_formTimeDepPropagator_sub_le`,
  `LinearPMap.norm_formTimeDepPropagator_sub_le`,
  `LinearPMap.tendsto_formTimeDepPropagator_of_formQuadForm`,
  `LinearPMap.exists_isFormLipschitzFamily_of_nontrivial`,
  `LinearPMap.exists_not_isFormLipschitzFamily_of_nontrivial`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal NNReal Interval

namespace LinearPMap

section FormUniqueness

open intervalIntegral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T₀ : H →ₗ.[ℂ] H} {hT₀ : IsSelfAdjoint T₀} {hT₀_nn : T₀.IsNonnegative}
  {H_fam : ℝ → H →ₗ.[ℂ] H} {T μ c₁ c₂ L : ℝ}

theorem formRieszOp_sub (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {t : ℝ} (ht : t ∈ Icc (-T) T) (w₁ w₂ : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    formRieszOp hfam ht w₁ - formRieszOp hfam ht w₂ = formRieszOp hfam ht (w₁ - w₂) := by
  refine ext_inner_left ℂ fun z ↦ ?_
  rw [inner_sub_right, inner_formRieszOp, inner_formRieszOp, inner_formRieszOp,
    formQuadForm_sub_right hfam ht]

/-- **Shifted-energy propagation** without `(c₂ / c₁)` prefactor loss. -/
theorem shiftedEnergy_formTimeDepPropagator_le
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T)
    (u : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    ‖shiftedSqrt H_fam μ t (hfam.hsa t ht) (hfam.hnn t ht)
        ⟨formTimeDepPropagator hfam t s (u : H),
          (hfam.hdom t ht).symm ▸ (formTimeDepPropagator_mem_domain hfam ht hs u).1⟩‖ ^ 2 ≤
      Real.exp ((L / c₁) * |t - s|) *
        ‖shiftedSqrt H_fam μ s (hfam.hsa s hs) (hfam.hnn s hs)
          ⟨(u : H), (hfam.hdom s hs).symm ▸ u.2⟩‖ ^ 2 := by
  have hc₁ := hfam.c₁_pos; have hc₂ := hfam.c₂_pos; have hL := hfam.L_nonneg
  set St := shiftedSqrt H_fam μ t (hfam.hsa t ht) (hfam.hnn t ht)
  set Ss := shiftedSqrt H_fam μ s (hfam.hsa s hs) (hfam.hnn s hs)
  have hSt_sa : IsSelfAdjoint St := isSelfAdjoint_rpow _ _ _
  set Es : ℝ := Real.exp ((L / c₁) * |t - s|) *
    ‖Ss ⟨(u : H), (hfam.hdom s hs).symm ▸ u.2⟩‖ ^ 2
  have hmem := selfAdjoint_mem_domain_of_inner_le hSt_sa (Real.sqrt_nonneg Es) fun z ↦ by
    have hlim : Tendsto (fun N : ℕ ↦ ‖⟪St z, piecewiseStone H_fam t s (N + 1) (u : H)⟫_ℂ‖)
        atTop (𝓝 ‖⟪St z, formTimeDepPropagator hfam t s (u : H)⟫_ℂ‖) :=
      ((tendsto_const_nhds.inner ((tendsto_piecewiseStone_formTimeDepPropagator hfam ht hs
        (u : H)).comp (tendsto_add_atTop_nat 1))).norm)
    set M := Real.sqrt (c₂ / c₁) * Real.exp ((L / (2 * c₁)) * (2 * T))
    set C_err := L * |t - s| * (M * ‖refFormHalf T₀ hT₀ hT₀_nn u‖) ^ 2
    have hinv0 : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
    have hlim_rhs : Tendsto (fun N : ℕ ↦
        Real.sqrt (Es + C_err * ((N + 1 : ℕ) : ℝ)⁻¹) * ‖(z : H)‖) atTop
        (𝓝 (Real.sqrt Es * ‖(z : H)‖)) := by
      have h0 : Tendsto (fun N : ℕ ↦ Es + C_err * ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 Es) := by
        simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := C_err)).mul hinv0)
      exact (h0.sqrt).mul_const ‖(z : H)‖
    refine le_of_tendsto_of_tendsto hlim hlim_rhs (Eventually.of_forall fun N ↦ ?_)
    have hN1 : (0 : ℝ) < (N + 1 : ℕ) := Nat.cast_pos.2 (Nat.succ_pos N)
    let f : ℕ → ℝ := fun j ↦ s + ((j : ℝ) / ((N + 1 : ℕ) : ℝ)) * (t - s)
    have hf_mem : ∀ j < N + 1, f j ∈ Icc (-T) T := fun j hj ↦ affine_mem_Icc ht hs
      (by positivity) (div_le_one_of_le₀ (by exact_mod_cast hj.le) hN1.le)
    obtain ⟨hm_st, hE_st⟩ := stoneStepChain_shifted_energy_le hfam hf_mem u
    have hpw_eq : piecewiseStone H_fam t s (N + 1) (u : H) =
        stoneStepChain H_fam f ((t - s) / ((N + 1 : ℕ) : ℝ)) (N + 1) (u : H) := by
      rw [piecewiseStone_of_ne_zero _ _ _ (Nat.succ_ne_zero N)]
    set wN : (refFormHalf T₀ hT₀ hT₀_nn).domain :=
      ⟨piecewiseStone H_fam t s (N + 1) (u : H), hpw_eq.symm ▸ hm_st⟩
    have hfN : f N ∈ Icc (-T) T := hf_mem N (Nat.lt_succ_self N)
    have hwN_st : (⟨(wN : H), (hfam.hdom _ hfN).symm ▸ wN.2⟩ :
        (shiftedSqrt H_fam μ (f N) (hfam.hsa _ hfN) (hfam.hnn _ hfN)).domain) =
        ⟨stoneStepChain H_fam f ((t - s) / ((N + 1 : ℕ) : ℝ)) (N + 1) (u : H),
          (hfam.hdom _ hfN).symm ▸ hm_st⟩ := Subtype.ext hpw_eq
    have hf_sum : ∑ j ∈ Finset.range N, |f (j + 1) - f j| ≤ |t - s| := by
      have hterm (j : ℕ) : |f (j + 1) - f j| = |t - s| / ((N + 1 : ℕ) : ℝ) := by
        dsimp only [f]
        rw [show s + (((j + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) * (t - s) -
            (s + ((j : ℝ) / ((N + 1 : ℕ) : ℝ)) * (t - s)) =
            (t - s) / ((N + 1 : ℕ) : ℝ) by push_cast; ring, abs_div, abs_of_pos hN1]
      simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_div_assoc,
        mul_comm (N : ℝ) |t - s|, mul_div_assoc]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (div_le_one_of_le₀ (by exact_mod_cast Nat.le_succ N) hN1.le)
    have h_fN_diff : |t - f N| = |t - s| * ((N + 1 : ℕ) : ℝ)⁻¹ := by
      dsimp only [f]
      rw [show t - (s + (N : ℝ) / ((N + 1 : ℕ) : ℝ) * (t - s)) =
          (t - s) * ((N + 1 : ℕ) : ℝ)⁻¹ by field_simp [hN1.ne']; push_cast; ring,
        abs_mul, abs_inv, abs_of_pos hN1]
    have h_diff_E : ‖St ⟨(wN : H), (hfam.hdom t ht).symm ▸ wN.2⟩‖ ^ 2 -
        ‖shiftedSqrt H_fam μ (f N) (hfam.hsa _ hfN) (hfam.hnn _ hfN)
          ⟨(wN : H), (hfam.hdom _ hfN).symm ▸ wN.2⟩‖ ^ 2 ≤ C_err * ((N + 1 : ℕ) : ℝ)⁻¹ := by
      have hre : ‖St ⟨(wN : H), (hfam.hdom t ht).symm ▸ wN.2⟩‖ ^ 2 -
          ‖shiftedSqrt H_fam μ (f N) (hfam.hsa _ hfN) (hfam.hnn _ hfN)
            ⟨(wN : H), (hfam.hdom _ hfN).symm ▸ wN.2⟩‖ ^ 2 =
          (formQuadForm hT₀ hT₀_nn H_fam μ t (hfam.hsa t ht) (hfam.hnn t ht) (hfam.hdom t ht)
              wN wN -
            formQuadForm hT₀ hT₀_nn H_fam μ (f N) (hfam.hsa _ hfN) (hfam.hnn _ hfN)
              (hfam.hdom _ hfN) wN wN).re := by
        simp only [formQuadForm_apply, sub_sub_sub_cancel_right, Complex.sub_re,
          norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, St]
      have hts : |t - s| ≤ 2 * T := abs_le.2 ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
      have hwN_bd : ‖refFormHalf T₀ hT₀ hT₀_nn wN‖ ≤ M * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ :=
        (piecewiseStone_mem_form hfam ht hs (N + 1) u).2.trans (by dsimp only [M]; gcongr)
      rw [hre]
      calc _ ≤ ‖formQuadForm hT₀ hT₀_nn H_fam μ t (hfam.hsa t ht) (hfam.hnn t ht)
                (hfam.hdom t ht) wN wN -
              formQuadForm hT₀ hT₀_nn H_fam μ (f N) (hfam.hsa _ hfN) (hfam.hnn _ hfN)
                (hfam.hdom _ hfN) wN wN‖ := Complex.re_le_norm _
        _ ≤ L * |t - f N| * ‖refFormHalf T₀ hT₀ hT₀_nn wN‖ * ‖refFormHalf T₀ hT₀ hT₀_nn wN‖ :=
            hfam.hlip t ht (f N) hfN wN wN
        _ ≤ L * (|t - s| * ((N + 1 : ℕ) : ℝ)⁻¹) *
              (M * ‖refFormHalf T₀ hT₀ hT₀_nn u‖) * (M * ‖refFormHalf T₀ hT₀ hT₀_nn u‖) := by
            rw [h_fN_diff]; gcongr
        _ = C_err * ((N + 1 : ℕ) : ℝ)⁻¹ := by dsimp only [C_err]; ring
    have hE_fN : ‖shiftedSqrt H_fam μ (f N) (hfam.hsa _ hfN) (hfam.hnn _ hfN)
        ⟨(wN : H), (hfam.hdom _ hfN).symm ▸ wN.2⟩‖ ^ 2 ≤ Es := by
      rw [hwN_st]; refine hE_st.trans ?_
      have h_eq : ∀ (r : ℝ) (hr : r ∈ Icc (-T) T), r = s →
          shiftedSqrt H_fam μ r (hfam.hsa r hr) (hfam.hnn r hr)
            ⟨(u : H), (hfam.hdom r hr).symm ▸ u.2⟩ =
            Ss ⟨(u : H), (hfam.hdom s hs).symm ▸ u.2⟩ := by
        rintro r hr rfl; rfl
      rw [h_eq (f 0) (hf_mem 0 (Nat.zero_lt_succ N)) (by simp [f])]; dsimp only [Es]; gcongr
    have hSt_norm : ‖St ⟨(wN : H), (hfam.hdom t ht).symm ▸ wN.2⟩‖ ≤
        Real.sqrt (Es + C_err * ((N + 1 : ℕ) : ℝ)⁻¹) := Real.le_sqrt_of_sq_le (by linarith)
    have hfa := hSt_sa.isFormalAdjoint z ⟨(wN : H), (hfam.hdom t ht).symm ▸ wN.2⟩
    change ⟪St z, (wN : H)⟫_ℂ = ⟪(z : H), St ⟨(wN : H), (hfam.hdom t ht).symm ▸ wN.2⟩⟫_ℂ at hfa
    change ‖⟪St z, (wN : H)⟫_ℂ‖ ≤ _
    rw [hfa]
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left hSt_norm (norm_nonneg _)).trans_eq (mul_comm _ _))
  obtain ⟨hm_St, hSt_le⟩ := hmem
  have hsq := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 hSt_le
  rwa [Real.sq_sqrt (by positivity)] at hsq

/-- **Strong `Q`-norm continuity** of `τ ↦ A^{1/2} U(τ, s) u` on `[-T, T]`. -/
theorem continuousOn_rpow_half_formTimeDepPropagator
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {s : ℝ} (hs : s ∈ Icc (-T) T) (u : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    ContinuousOn (fun τ : ℝ ↦ if hτ : τ ∈ Icc (-T) T then
      refFormHalf T₀ hT₀ hT₀_nn ⟨formTimeDepPropagator hfam τ s (u : H),
        (formTimeDepPropagator_mem_domain hfam hτ hs u).1⟩ else 0) (Icc (-T) T) := by
  have hc₁ := hfam.c₁_pos; have hc₂ := hfam.c₂_pos; have hL := hfam.L_nonneg
  have hμ := hfam.μ_nonneg
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨hm_t, hb_t⟩ := formTimeDepPropagator_mem_domain hfam ht hs u
  set ut : (refFormHalf T₀ hT₀ hT₀_nn).domain := ⟨formTimeDepPropagator hfam t s (u : H), hm_t⟩
  let Sr (r : ℝ) (hr : r ∈ Icc (-T) T) := shiftedSqrt H_fam μ r (hfam.hsa r hr) (hfam.hnn r hr)
  let q (r : ℝ) (hr : r ∈ Icc (-T) T) :=
    formQuadForm hT₀ hT₀_nn H_fam μ r (hfam.hsa r hr) (hfam.hnn r hr) (hfam.hdom r hr)
  set St := Sr t ht
  set utS : St.domain := ⟨(ut : H), (hfam.hdom t ht).symm ▸ ut.2⟩
  set Et : ℝ := ‖St utS‖ ^ 2
  set M := Real.sqrt (c₂ / c₁) * Real.exp ((L / (2 * c₁)) * (2 * T))
  set C_lip : ℝ := L * (M * ‖refFormHalf T₀ hT₀ hT₀_nn u‖) ^ 2
  have hq_cont := Metric.continuousOn_iff.1 (continuousOn_formQuadForm_apply hfam hs ut u) t ht
  have hU_cont : ContinuousAt (fun τ : ℝ ↦ formTimeDepPropagator hfam τ s (u : H)) t :=
    ((continuous_formTimeDepPropagator_apply hfam (u : H)).comp
      (continuous_id.prodMk continuous_const : Continuous fun τ : ℝ ↦ (τ, s))).continuousAt
  have h_err_cont : ContinuousAt (fun τ : ℝ ↦
      (Real.exp ((L / c₁) * |τ - t|) - 1) * Et + 3 * C_lip * |t - τ|) t :=
    (((Real.continuous_exp.comp ((continuous_id.sub continuous_const).abs.const_mul
      (L / c₁))).continuousAt.sub continuousAt_const).mul continuousAt_const).add
      (continuousAt_const.mul (continuous_const.sub continuous_id).abs.continuousAt)
  obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := Metric.continuousAt_iff.1 h_err_cont (c₁ * ε ^ 2 / 3) (by positivity)
  obtain ⟨δ₂, hδ₂, hδ₂_bd⟩ := hq_cont (c₁ * ε ^ 2 / 6) (by positivity)
  obtain ⟨δ₃, hδ₃, hδ₃_bd⟩ := Metric.continuousAt_iff.1 hU_cont
    (c₁ * ε ^ 2 / (6 * (μ * ‖(u : H)‖ + 1))) (by positivity)
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun τ hτ hdist ↦ ?_⟩
  rw [dite_eq_left hτ, dite_eq_left ht, dist_eq_norm]
  obtain ⟨hm_τ, hb_τ⟩ := formTimeDepPropagator_mem_domain hfam hτ hs u
  set uτ : (refFormHalf T₀ hT₀ hT₀_nn).domain := ⟨formTimeDepPropagator hfam τ s (u : H), hm_τ⟩
  set uτSt : St.domain := ⟨(uτ : H), (hfam.hdom t ht).symm ▸ uτ.2⟩
  have hts_t : |t - s| ≤ 2 * T := abs_le.2 ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
  have hts_τ : |τ - s| ≤ 2 * T := abs_le.2 ⟨by linarith [hτ.1, hs.2], by linarith [hτ.2, hs.1]⟩
  have hut_bd : ‖refFormHalf T₀ hT₀ hT₀_nn ut‖ ≤ M * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ :=
    hb_t.trans (by dsimp only [M]; gcongr)
  have huτ_bd : ‖refFormHalf T₀ hT₀ hT₀_nn uτ‖ ≤ M * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ :=
    hb_τ.trans (by dsimp only [M]; gcongr)
  have hcoer := (hfam.hequiv t ht (uτ - ut)).1
  have hcoer_eq : ‖St ⟨((uτ - ut : _) : H), (hfam.hdom t ht).symm ▸ (uτ - ut).2⟩‖ ^ 2 =
      ‖St uτSt‖ ^ 2 + Et - 2 * (⟪St utS, St uτSt⟫_ℂ).re := by
    have hsub : St ⟨((uτ - ut : _) : H), (hfam.hdom t ht).symm ▸ (uτ - ut).2⟩ =
        St uτSt - St utS := by
      have hdom_eq : (⟨((uτ - ut : _) : H), (hfam.hdom t ht).symm ▸ (uτ - ut).2⟩ :
          St.domain) = uτSt - utS := by ext; rfl
      rw [hdom_eq, St.map_sub]
    rw [hsub, norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), inner_sub_left,
      inner_sub_right, inner_sub_right]
    simp only [RCLike.re_to_complex, Complex.sub_re]
    have hsym : (⟪St uτSt, St utS⟫_ℂ).re = (⟪St utS, St uτSt⟫_ℂ).re := by
      rw [← inner_conj_symm, Complex.conj_re]
    have hEt_re : Et = (⟪St utS, St utS⟫_ℂ).re := by
      simp only [Et, norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex]
    linarith [hsym, hEt_re]
  have hUτ_eq : (uτ : H) = formTimeDepPropagator hfam τ t (ut : H) := by
    dsimp only [uτ, ut]; rw [← formTimeDepPropagator_comp hfam hτ ht hs]; rfl
  have hSτ_le := shiftedEnergy_formTimeDepPropagator_le hfam hτ ht ut
  have hSτ_eq : (⟨formTimeDepPropagator hfam τ t (ut : H),
      (hfam.hdom τ hτ).symm ▸ (formTimeDepPropagator_mem_domain hfam hτ ht ut).1⟩ :
      (Sr τ hτ).domain) = ⟨(uτ : H), (hfam.hdom τ hτ).symm ▸ uτ.2⟩ := Subtype.ext hUτ_eq.symm
  rw [hSτ_eq] at hSτ_le
  have h_lip_E : ‖St uτSt‖ ^ 2 -
      ‖Sr τ hτ ⟨(uτ : H), (hfam.hdom τ hτ).symm ▸ uτ.2⟩‖ ^ 2 ≤ C_lip * |t - τ| := by
    have hre : ‖St uτSt‖ ^ 2 - ‖Sr τ hτ ⟨(uτ : H), (hfam.hdom τ hτ).symm ▸ uτ.2⟩‖ ^ 2 =
        (q t ht uτ uτ - q τ hτ uτ uτ).re := by
      simp only [q, formQuadForm_apply, sub_sub_sub_cancel_right, Complex.sub_re,
        norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, St, Sr, uτSt]
    rw [hre]
    calc (q t ht uτ uτ - q τ hτ uτ uτ).re
        ≤ ‖q t ht uτ uτ - q τ hτ uτ uτ‖ := Complex.re_le_norm _
      _ ≤ L * |t - τ| * ‖refFormHalf T₀ hT₀ hT₀_nn uτ‖ * ‖refFormHalf T₀ hT₀ hT₀_nn uτ‖ :=
          hfam.hlip t ht τ hτ uτ uτ
      _ ≤ L * |t - τ| * (M * ‖refFormHalf T₀ hT₀ hT₀_nn u‖) *
            (M * ‖refFormHalf T₀ hT₀ hT₀_nn u‖) := by gcongr
      _ = C_lip * |t - τ| := by dsimp only [C_lip]; ring
  have h_q_lip : ‖q t ht ut uτ - q τ hτ ut uτ‖ ≤ C_lip * |t - τ| := by
    calc ‖q t ht ut uτ - q τ hτ ut uτ‖
        ≤ L * |t - τ| * ‖refFormHalf T₀ hT₀ hT₀_nn ut‖ * ‖refFormHalf T₀ hT₀ hT₀_nn uτ‖ :=
          hfam.hlip t ht τ hτ ut uτ
      _ ≤ L * |t - τ| * (M * ‖refFormHalf T₀ hT₀ hT₀_nn u‖) *
            (M * ‖refFormHalf T₀ hT₀ hT₀_nn u‖) := by gcongr
      _ = C_lip * |t - τ| := by dsimp only [C_lip]; ring
  have h_q_cont : ‖q τ hτ ut uτ - q t ht ut ut‖ < c₁ * ε ^ 2 / 6 := by
    have hq := hδ₂_bd τ hτ (hdist.trans_le (min_le_right _ _ |>.trans (min_le_left _ _)))
    simpa only [dite_eq_left hτ, dite_eq_left ht, dist_eq_norm, uτ] using hq
  have h_mu_diff : |μ * (⟪(ut : H), (uτ : H) - (ut : H)⟫_ℂ).re| < c₁ * ε ^ 2 / 6 := by
    have hU := hδ₃_bd (hdist.trans_le (min_le_right _ _ |>.trans (min_le_right _ _)))
    rw [dist_eq_norm] at hU
    have hut_norm : ‖(ut : H)‖ = ‖(u : H)‖ := norm_formTimeDepPropagator_apply hfam t s (u : H)
    calc |μ * (⟪(ut : H), (uτ : H) - (ut : H)⟫_ℂ).re|
        = μ * |(⟪(ut : H), (uτ : H) - (ut : H)⟫_ℂ).re| := by rw [abs_mul, abs_of_nonneg hμ]
      _ ≤ μ * ‖⟪(ut : H), (uτ : H) - (ut : H)⟫_ℂ‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hμ
      _ ≤ μ * (‖(ut : H)‖ * ‖(uτ : H) - (ut : H)‖) :=
          mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hμ
      _ = (μ * ‖(u : H)‖) * ‖(uτ : H) - (ut : H)‖ := by rw [hut_norm]; ring
      _ ≤ (μ * ‖(u : H)‖ + 1) * ‖(uτ : H) - (ut : H)‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (μ * ‖(u : H)‖ + 1) * (c₁ * ε ^ 2 / (6 * (μ * ‖(u : H)‖ + 1))) :=
          mul_lt_mul_of_pos_left hU (by positivity)
      _ = c₁ * ε ^ 2 / 6 := by field_simp
  have h_inner_eq : (⟪St utS, St uτSt⟫_ℂ).re - Et =
      (q t ht ut uτ - q t ht ut ut).re + μ * (⟪(ut : H), (uτ : H) - (ut : H)⟫_ℂ).re := by
    have hEt : Et = (q t ht ut ut).re + μ * (⟪(ut : H), (ut : H)⟫_ℂ).re := by
      simp only [q, formQuadForm_apply, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, norm_sq_eq_re_inner (𝕜 := ℂ),
        RCLike.re_to_complex, Et, St, Sr, utS]; ring
    have hq_re : (q t ht ut uτ).re =
        (⟪St utS, St uτSt⟫_ℂ).re - μ * (⟪(ut : H), (uτ : H)⟫_ℂ).re := by
      simp only [q, formQuadForm_apply, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, St, Sr, utS, uτSt]
    rw [hEt, Complex.sub_re, hq_re, inner_sub_right, Complex.sub_re]; ring
  have h_re_q : |(q t ht ut uτ - q t ht ut ut).re| ≤
      C_lip * |t - τ| + ‖q τ hτ ut uτ - q t ht ut ut‖ :=
    (Complex.abs_re_le_norm _).trans
      ((norm_sub_le_norm_sub_add_norm_sub _ (q τ hτ ut uτ) _).trans (add_le_add h_q_lip le_rfl))
  have h_err1 : (Real.exp ((L / c₁) * |τ - t|) - 1) * Et + 3 * C_lip * |t - τ| <
      c₁ * ε ^ 2 / 3 := by
    have h1 := hδ₁_bd (hdist.trans_le (min_le_left _ _))
    simp only [Real.dist_eq, sub_self, abs_zero, mul_zero, Real.exp_zero, zero_mul,
      add_zero, sub_zero] at h1
    exact (le_abs_self _).trans_lt h1
  have h_c1_sq : c₁ * ‖refFormHalf T₀ hT₀ hT₀_nn uτ - refFormHalf T₀ hT₀ hT₀_nn ut‖ ^ 2 <
      c₁ * ε ^ 2 := by
    rw [← (refFormHalf T₀ hT₀ hT₀_nn).map_sub uτ ut]
    have h_inner_neg : -(⟪St utS, St uτSt⟫_ℂ).re + Et ≤ |(⟪St utS, St uτSt⟫_ℂ).re - Et| := by
      rw [show -(⟪St utS, St uτSt⟫_ℂ).re + Et = -((⟪St utS, St uτSt⟫_ℂ).re - Et) by ring,
        ← abs_neg]
      exact le_abs_self _
    have h_abs_in : |(⟪St utS, St uτSt⟫_ℂ).re - Et| ≤
        C_lip * |t - τ| + c₁ * ε ^ 2 / 6 + c₁ * ε ^ 2 / 6 := by
      rw [h_inner_eq]
      exact (abs_add_le _ _).trans (add_le_add (h_re_q.trans (add_le_add le_rfl h_q_cont.le))
        h_mu_diff.le)
    calc c₁ * ‖refFormHalf T₀ hT₀ hT₀_nn (uτ - ut)‖ ^ 2
        ≤ ‖St ⟨((uτ - ut : _) : H), (hfam.hdom t ht).symm ▸ (uτ - ut).2⟩‖ ^ 2 := hcoer
      _ = (‖St uτSt‖ ^ 2 - Et) + 2 * (-(⟪St utS, St uτSt⟫_ℂ).re + Et) := by
          rw [hcoer_eq]; ring
      _ ≤ ((Real.exp ((L / c₁) * |τ - t|) - 1) * Et + C_lip * |t - τ|) +
            2 * (C_lip * |t - τ| + c₁ * ε ^ 2 / 6 + c₁ * ε ^ 2 / 6) :=
          add_le_add (by linarith [hSτ_le, h_lip_E])
            (mul_le_mul_of_nonneg_left (h_inner_neg.trans h_abs_in) (by norm_num))
      _ < c₁ * ε ^ 2 := by linarith
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).1 (lt_of_mul_lt_mul_left h_c1_sq hc₁.le)

/-- **Continuity of `τ ↦ B_H(τ) U(τ, s) u`** on `[-T, T]` in `H`. -/
theorem continuousOn_formRieszOp_formTimeDepPropagator
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {s : ℝ} (hs : s ∈ Icc (-T) T) (u : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    ContinuousOn (fun τ : ℝ ↦ if hτ : τ ∈ Icc (-T) T then
      formRieszOp hfam hτ ⟨formTimeDepPropagator hfam τ s (u : H),
        (formTimeDepPropagator_mem_domain hfam hτ hs u).1⟩ else 0) (Icc (-T) T) := by
  have hc₁ := hfam.c₁_pos; have hc₂ := hfam.c₂_pos; have hL := hfam.L_nonneg
  have hμ := hfam.μ_nonneg
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨hm_t, _⟩ := formTimeDepPropagator_mem_domain hfam ht hs u
  set ut : (refFormHalf T₀ hT₀ hT₀_nn).domain := ⟨formTimeDepPropagator hfam t s (u : H), hm_t⟩
  set M := Real.sqrt (c₂ / c₁) * Real.exp ((L / (2 * c₁)) * (2 * T))
  have hQ_cont := Metric.continuousOn_iff.1
    (continuousOn_rpow_half_formTimeDepPropagator hfam hs u) t ht
  obtain ⟨δ₁, hδ₁, hQ_bd⟩ := hQ_cont (ε / (2 * (c₂ + μ))) (by positivity)
  set δ₂ := ε / (2 * (L + 1) * (M * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ + 1))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ (by positivity), fun τ hτ hdist ↦ ?_⟩
  rw [dite_eq_left hτ, dite_eq_left ht, dist_eq_norm]
  obtain ⟨hm_τ, hb_τ⟩ := formTimeDepPropagator_mem_domain hfam hτ hs u
  set uτ : (refFormHalf T₀ hT₀ hT₀_nn).domain := ⟨formTimeDepPropagator hfam τ s (u : H), hm_τ⟩
  have hts_τ : |τ - s| ≤ 2 * T := abs_le.2 ⟨by linarith [hτ.1, hs.2], by linarith [hτ.2, hs.1]⟩
  have huτ_bd : ‖refFormHalf T₀ hT₀ hT₀_nn uτ‖ ≤ M * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ :=
    hb_τ.trans (by dsimp only [M]; gcongr)
  have h1 : ‖formRieszOp hfam hτ uτ - formRieszOp hfam ht uτ‖ < ε / 2 := by
    have hτ2 : |τ - t| < δ₂ := hdist.trans_le (min_le_right _ _)
    calc ‖formRieszOp hfam hτ uτ - formRieszOp hfam ht uτ‖
        ≤ L * |τ - t| * ‖refFormHalf T₀ hT₀ hT₀_nn uτ‖ := norm_formRieszOp_sub_le hfam hτ ht uτ
      _ ≤ (L + 1) * |τ - t| * (M * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ + 1) := by
          gcongr <;> linarith
      _ < (L + 1) * δ₂ * (M * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ + 1) := by gcongr
      _ = ε / 2 := by
          have hMpos : 0 < M * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ + 1 := by positivity
          dsimp only [δ₂]; field_simp
  have h2 : ‖formRieszOp hfam ht uτ - formRieszOp hfam ht ut‖ < ε / 2 := by
    have hQ := hQ_bd τ hτ (hdist.trans_le (min_le_left _ _))
    simp only [dite_eq_left ht, dist_eq_norm] at hQ
    rw [dite_eq_left hτ, ← (refFormHalf T₀ hT₀ hT₀_nn).map_sub uτ ut] at hQ
    rw [formRieszOp_sub hfam ht uτ ut]
    calc ‖formRieszOp hfam ht (uτ - ut)‖
        ≤ (c₂ + μ) * ‖refFormHalf T₀ hT₀ hT₀_nn (uτ - ut)‖ := norm_formRieszOp_le hfam ht (uτ - ut)
      _ < (c₂ + μ) * (ε / (2 * (c₂ + μ))) := mul_lt_mul_of_pos_left hQ (by positivity)
      _ = ε / 2 := by field_simp
  exact (norm_sub_le_norm_sub_add_norm_sub _ (formRieszOp hfam ht uτ) _).trans_lt (by linarith)

/-- **Strong `C¹` `R_A`-valued Schrödinger differential equation** (`thm:uo-form-tdprop(3)`):
`d/dt (R_A U(t, s) u) = -i B_H(t) U(t, s) u` in `H` for `t ∈ (-T, T)`. -/
theorem hasDerivAt_refInvSqrt_formTimeDepPropagator
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {s t : ℝ} (hs : s ∈ Icc (-T) T) (ht : t ∈ Ioo (-T) T)
    (u : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    HasDerivAt (fun τ : ℝ ↦ refInvSqrt T₀ hT₀ (formTimeDepPropagator hfam τ s (u : H)))
      (-Complex.I • formRieszOp hfam (Ioo_subset_Icc_self ht)
        ⟨formTimeDepPropagator hfam t s (u : H),
          (formTimeDepPropagator_mem_domain hfam (Ioo_subset_Icc_self ht) hs u).1⟩) t := by
  let F : ℝ → H := fun τ ↦ -Complex.I •
    (let hτ := clampTime_mem_Icc hfam.T_pos.le τ
    formRieszOp hfam hτ ⟨formTimeDepPropagator hfam (clampTime T τ) s (u : H),
      (formTimeDepPropagator_mem_domain hfam hτ hs u).1⟩)
  have hF_cont : Continuous F := by
    have hc := continuousOn_formRieszOp_formTimeDepPropagator hfam hs u
    have hcomp : Continuous (fun τ : ℝ ↦ if hτ : clampTime T τ ∈ Icc (-T) T then
        formRieszOp hfam hτ ⟨formTimeDepPropagator hfam (clampTime T τ) s (u : H),
          (formTimeDepPropagator_mem_domain hfam hτ hs u).1⟩ else 0) :=
      hc.comp_continuous (continuous_clampTime T) (fun τ ↦ clampTime_mem_Icc hfam.T_pos.le τ)
    exact continuous_const.smul (hcomp.congr fun τ ↦
      dite_eq_left (clampTime_mem_Icc hfam.T_pos.le τ))
  have ht_icc : t ∈ Icc (-T) T := Ioo_subset_Icc_self ht
  have hint_eq (τ : ℝ) (hτ : τ ∈ Icc (-T) T) :
      refInvSqrt T₀ hT₀ (formTimeDepPropagator hfam τ s (u : H)) =
        refInvSqrt T₀ hT₀ (formTimeDepPropagator hfam t s (u : H)) + ∫ r in t..τ, F r := by
    rw [← sub_eq_iff_eq_add', ← (refInvSqrt T₀ hT₀).map_sub]
    refine ext_inner_left ℂ fun y ↦ ?_
    have hsym := (isSelfAdjoint_refInvSqrt hT₀).isSymmetric y
      (formTimeDepPropagator hfam τ s (u : H) - formTimeDepPropagator hfam t s (u : H))
    change ⟪refInvSqrt T₀ hT₀ y, _⟫_ℂ = ⟪y, refInvSqrt T₀ hT₀ _⟫_ℂ at hsym
    rw [← hsym, inner_formTimeDepPropagator_sub_eq_integral hfam hτ ht_icc hs
      ⟨refInvSqrt T₀ hT₀ y, refInvSqrt_mem_rpow_half_domain hT₀ hT₀_nn y⟩ u]
    have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℂ y)
      (hF_cont.intervalIntegrable t τ : IntervalIntegrable F MeasureTheory.volume t τ)
    rw [show ⟪y, ∫ r in t..τ, F r⟫_ℂ = (innerSL ℂ y) (∫ r in t..τ, F r) from rfl,
      ← hcomm, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    dsimp only [F]
    rw [innerSL_apply_apply, inner_smul_right, inner_formRieszOp, formIntegrand_apply]
  have hd := (intervalIntegral.integral_hasStrictDerivAt_right (hF_cont.intervalIntegrable t t)
    (hF_cont.stronglyMeasurableAtFilter _ _) hF_cont.continuousAt).hasDerivAt
  have hval : F t = -Complex.I • formRieszOp hfam ht_icc
      ⟨formTimeDepPropagator hfam t s (u : H),
        (formTimeDepPropagator_mem_domain hfam ht_icc hs u).1⟩ := by
    dsimp only [F]; simp only [clampTime_eq_self ht_icc]
  have hd2 := ((hasDerivAt_const t (refInvSqrt T₀ hT₀
      (formTimeDepPropagator hfam t s (u : H)))).add hd).congr_deriv (by rw [zero_add, hval])
  exact hd2.congr_of_eventuallyEq (Filter.Eventually.mono (Icc_mem_nhds ht.1 ht.2) hint_eq)

/-- **Unified weak-`Q` product rule**: for any `H`-continuous curve `w` on `[-T, T]` bounded in
`Q` and satisfying the weak Schrödinger equation for `H_fam₂`, `τ ↦ ⟪U₁(τ, s₁) u₀, w τ⟫_ℂ` is
differentiable on `(-T, T)` with derivative `i (q₁,t(u(t), w(t)) - q₂,t(u(t), w(t)))`. -/
theorem hasDerivAt_inner_of_weak_form
    {H₁ H₂ : ℝ → H →ₗ.[ℂ] H} {μ₁ μ₂ c₁₁ c₁₂ c₂₁ c₂₂ L₁ L₂ : ℝ}
    (hf₁ : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H₁ T μ₁ c₁₁ c₁₂ L₁)
    (hf₂ : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H₂ T μ₂ c₂₁ c₂₂ L₂)
    {s₁ : ℝ} (hs₁ : s₁ ∈ Icc (-T) T) (u₀ : (refFormHalf T₀ hT₀ hT₀_nn).domain)
    {w : ℝ → H} (hw_cont : ContinuousOn w (Icc (-T) T)) {Cw : ℝ} (hCw : 0 ≤ Cw)
    (hw_dom : ∀ τ ∈ Icc (-T) T, ∃ hmem : w τ ∈ (refFormHalf T₀ hT₀ hT₀_nn).domain,
      ‖refFormHalf T₀ hT₀ hT₀_nn ⟨w τ, hmem⟩‖ ≤ Cw)
    (hw_ode : ∀ (v : (refFormHalf T₀ hT₀ hT₀_nn).domain) {t : ℝ} (ht : t ∈ Ioo (-T) T),
      HasDerivAt (fun τ : ℝ ↦ ⟪(v : H), w τ⟫_ℂ)
        (-Complex.I * formQuadForm hT₀ hT₀_nn H₂ μ₂ t
          (hf₂.hsa t (Ioo_subset_Icc_self ht)) (hf₂.hnn t (Ioo_subset_Icc_self ht))
          (hf₂.hdom t (Ioo_subset_Icc_self ht)) v
          ⟨w t, (hw_dom t (Ioo_subset_Icc_self ht)).1⟩) t)
    {t : ℝ} (ht : t ∈ Ioo (-T) T) :
    HasDerivAt (fun τ : ℝ ↦ ⟪formTimeDepPropagator hf₁ τ s₁ (u₀ : H), w τ⟫_ℂ)
      (Complex.I * formQuadForm hT₀ hT₀_nn H₁ μ₁ t
          (hf₁.hsa t (Ioo_subset_Icc_self ht)) (hf₁.hnn t (Ioo_subset_Icc_self ht))
          (hf₁.hdom t (Ioo_subset_Icc_self ht))
          ⟨formTimeDepPropagator hf₁ t s₁ (u₀ : H),
            (formTimeDepPropagator_mem_domain hf₁ (Ioo_subset_Icc_self ht) hs₁ u₀).1⟩
          ⟨w t, (hw_dom t (Ioo_subset_Icc_self ht)).1⟩ -
        Complex.I * formQuadForm hT₀ hT₀_nn H₂ μ₂ t
          (hf₂.hsa t (Ioo_subset_Icc_self ht)) (hf₂.hnn t (Ioo_subset_Icc_self ht))
          (hf₂.hdom t (Ioo_subset_Icc_self ht))
          ⟨formTimeDepPropagator hf₁ t s₁ (u₀ : H),
            (formTimeDepPropagator_mem_domain hf₁ (Ioo_subset_Icc_self ht) hs₁ u₀).1⟩
          ⟨w t, (hw_dom t (Ioo_subset_Icc_self ht)).1⟩) t := by
  have ht_icc := Ioo_subset_Icc_self ht
  set ut : (refFormHalf T₀ hT₀ hT₀_nn).domain :=
    ⟨formTimeDepPropagator hf₁ t s₁ (u₀ : H),
      (formTimeDepPropagator_mem_domain hf₁ ht_icc hs₁ u₀).1⟩
  set wt : (refFormHalf T₀ hT₀ hT₀_nn).domain := ⟨w t, (hw_dom t ht_icc).1⟩
  have hS : IsSelfAdjoint (refFormHalf T₀ hT₀ hT₀_nn) := by
    rw [refFormHalf_def]
    exact isSelfAdjoint_rpow (isSelfAdjoint_addBounded hT₀ (_root_.IsSelfAdjoint.one _))
      (isNonnegative_addBounded hT₀_nn zero_le_one) (1 / 2)
  rw [hasDerivAt_iff_tendsto_slope]
  have h_second := (hasDerivAt_iff_tendsto_slope.1 (hw_ode ut ht))
  set d₀ : H := -Complex.I • formRieszOp hf₁ ht_icc ut
  have hd_lim := hasDerivAt_iff_tendsto_slope.1
    (hasDerivAt_refInvSqrt_formTimeDepPropagator hf₁ hs₁ ht u₀)
  have hd₀_inner : ⟪d₀, refFormHalf T₀ hT₀ hT₀_nn wt⟫_ℂ =
      Complex.I * formQuadForm hT₀ hT₀_nn H₁ μ₁ t (hf₁.hsa t ht_icc) (hf₁.hnn t ht_icc)
        (hf₁.hdom t ht_icc) ut wt := by
    dsimp only [d₀]
    rw [inner_smul_left, show (starRingEnd ℂ) (-Complex.I) = Complex.I by simp,
      ← inner_conj_symm, inner_formRieszOp_rpow_half hf₁ ht_icc wt ut,
      ← RCLike.star_def, formQuadForm_symm hf₁ ht_icc]
  have h_first : Tendsto (fun τ : ℝ ↦
      ⟪((τ - t)⁻¹ : ℝ) • (formTimeDepPropagator hf₁ τ s₁ (u₀ : H) -
        formTimeDepPropagator hf₁ t s₁ (u₀ : H)), w τ⟫_ℂ)
      (𝓝[≠] t) (𝓝 (Complex.I * formQuadForm hT₀ hT₀_nn H₁ μ₁ t (hf₁.hsa t ht_icc)
        (hf₁.hnn t ht_icc) (hf₁.hdom t ht_icc) ut wt)) := by
    rw [← hd₀_inner, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨q_val, hq_dom, hq_dist⟩ := Metric.mem_closure_iff.1 (hS.dense_domain d₀)
      (ε / (6 * (Cw + 1))) (by positivity)
    set q : (refFormHalf T₀ hT₀ hT₀_nn).domain := ⟨q_val, hq_dom⟩
    have hw_at : ContinuousAt w t := hw_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
    obtain ⟨δ₀, hδ₀, hδ₀_icc⟩ := Metric.mem_nhds_iff.1 (Icc_mem_nhds ht.1 ht.2)
    obtain ⟨δ₁, hδ₁, hd_bd⟩ := Metric.tendsto_nhdsWithin_nhds.1 hd_lim
      (ε / (3 * (Cw + 1))) (by positivity)
    obtain ⟨δ₂, hδ₂, hw_bd⟩ := Metric.continuousAt_iff.1 hw_at
      (ε / (3 * (‖refFormHalf T₀ hT₀ hT₀_nn q‖ + 1))) (by positivity)
    refine ⟨min δ₀ (min δ₁ δ₂), lt_min hδ₀ (lt_min hδ₁ hδ₂), fun τ hτ_ne hτ_dist ↦ ?_⟩
    have hτ_icc : τ ∈ Icc (-T) T := hδ₀_icc (Metric.mem_ball.2
      (hτ_dist.trans_le (min_le_left _ _)))
    obtain ⟨hm_wτ, hb_wτ⟩ := hw_dom τ hτ_icc
    set wτ : (refFormHalf T₀ hT₀ hT₀_nn).domain := ⟨w τ, hm_wτ⟩
    set dτ : H := ((τ - t)⁻¹ : ℝ) • (refInvSqrt T₀ hT₀ (formTimeDepPropagator hf₁ τ s₁ (u₀ : H)) -
      refInvSqrt T₀ hT₀ (formTimeDepPropagator hf₁ t s₁ (u₀ : H)))
    have h_inner_eq : ⟪((τ - t)⁻¹ : ℝ) • (formTimeDepPropagator hf₁ τ s₁ (u₀ : H) -
          formTimeDepPropagator hf₁ t s₁ (u₀ : H)), w τ⟫_ℂ =
        ⟪dτ, refFormHalf T₀ hT₀ hT₀_nn wτ⟫_ℂ := by
      set xτ : H := ((τ - t)⁻¹ : ℝ) • (formTimeDepPropagator hf₁ τ s₁ (u₀ : H) -
        formTimeDepPropagator hf₁ t s₁ (u₀ : H))
      have h_ra := rpow_half_refInvSqrt_apply hT₀ hT₀_nn xτ
      have h_fa := hS.isFormalAdjoint
        ⟨refInvSqrt T₀ hT₀ xτ, refInvSqrt_mem_rpow_half_domain hT₀ hT₀_nn xτ⟩ wτ
      change ⟪refFormHalf T₀ hT₀ hT₀_nn
          ⟨refInvSqrt T₀ hT₀ xτ, refInvSqrt_mem_rpow_half_domain hT₀ hT₀_nn xτ⟩, w τ⟫_ℂ =
        ⟪refInvSqrt T₀ hT₀ xτ, refFormHalf T₀ hT₀ hT₀_nn wτ⟫_ℂ at h_fa
      rw [← h_ra, h_fa]; congr 1; dsimp only [dτ, xτ]
      rw [← Complex.coe_smul, (refInvSqrt T₀ hT₀).map_smul, (refInvSqrt T₀ hT₀).map_sub,
        Complex.coe_smul]
    rw [h_inner_eq, dist_eq_norm]
    have hsplit : ⟪dτ, refFormHalf T₀ hT₀ hT₀_nn wτ⟫_ℂ - ⟪d₀, refFormHalf T₀ hT₀ hT₀_nn wt⟫_ℂ =
        ⟪dτ - d₀, refFormHalf T₀ hT₀ hT₀_nn wτ⟫_ℂ +
          ⟪d₀ - (q : H), refFormHalf T₀ hT₀ hT₀_nn wτ - refFormHalf T₀ hT₀ hT₀_nn wt⟫_ℂ +
          ⟪(q : H), refFormHalf T₀ hT₀ hT₀_nn wτ - refFormHalf T₀ hT₀ hT₀_nn wt⟫_ℂ := by
      rw [inner_sub_left, inner_sub_left, inner_sub_right]; ring
    have h1 : ‖⟪dτ - d₀, refFormHalf T₀ hT₀ hT₀_nn wτ⟫_ℂ‖ < ε / 3 := by
      have hd1 := hd_bd hτ_ne (hτ_dist.trans_le (min_le_right _ _ |>.trans (min_le_left _ _)))
      rw [slope_def_module, dist_eq_norm] at hd1
      calc ‖⟪dτ - d₀, refFormHalf T₀ hT₀ hT₀_nn wτ⟫_ℂ‖
          ≤ ‖dτ - d₀‖ * ‖refFormHalf T₀ hT₀ hT₀_nn wτ‖ := norm_inner_le_norm _ _
        _ ≤ ‖dτ - d₀‖ * (Cw + 1) := mul_le_mul_of_nonneg_left (hb_wτ.trans (by linarith))
            (norm_nonneg _)
        _ < (ε / (3 * (Cw + 1))) * (Cw + 1) := mul_lt_mul_of_pos_right hd1 (by positivity)
        _ = ε / 3 := by field_simp
    have h2 : ‖⟪d₀ - (q : H),
          refFormHalf T₀ hT₀ hT₀_nn wτ - refFormHalf T₀ hT₀ hT₀_nn wt⟫_ℂ‖ < ε / 3 := by
      rw [dist_eq_norm] at hq_dist
      have hw_diff : ‖refFormHalf T₀ hT₀ hT₀_nn wτ - refFormHalf T₀ hT₀ hT₀_nn wt‖ ≤ 2 * Cw :=
        (norm_sub_le _ _).trans (by linarith [hb_wτ, (hw_dom t ht_icc).2])
      calc ‖⟪d₀ - (q : H), refFormHalf T₀ hT₀ hT₀_nn wτ - refFormHalf T₀ hT₀ hT₀_nn wt⟫_ℂ‖
          ≤ ‖d₀ - (q : H)‖ * ‖refFormHalf T₀ hT₀ hT₀_nn wτ - refFormHalf T₀ hT₀ hT₀_nn wt‖ :=
            norm_inner_le_norm _ _
        _ ≤ ‖d₀ - (q : H)‖ * (2 * (Cw + 1)) :=
            mul_le_mul_of_nonneg_left (hw_diff.trans (by linarith)) (norm_nonneg _)
        _ < (ε / (6 * (Cw + 1))) * (2 * (Cw + 1)) := mul_lt_mul_of_pos_right hq_dist (by positivity)
        _ = ε / 3 := by field_simp; ring
    have h3 : ‖⟪(q : H), refFormHalf T₀ hT₀ hT₀_nn wτ - refFormHalf T₀ hT₀ hT₀_nn wt⟫_ℂ‖ <
        ε / 3 := by
      have h_fa := (hS.isFormalAdjoint q (wτ - wt)).symm
      change ⟪(q : H), refFormHalf T₀ hT₀ hT₀_nn (wτ - wt)⟫_ℂ =
        ⟪refFormHalf T₀ hT₀ hT₀_nn q, ((wτ - wt : _) : H)⟫_ℂ at h_fa
      rw [← (refFormHalf T₀ hT₀ hT₀_nn).map_sub wτ wt, h_fa]
      have hw1 := hw_bd (hτ_dist.trans_le (min_le_right _ _ |>.trans (min_le_right _ _)))
      rw [dist_eq_norm] at hw1
      calc ‖⟪refFormHalf T₀ hT₀ hT₀_nn q, ((wτ - wt : _) : H)⟫_ℂ‖
          ≤ ‖refFormHalf T₀ hT₀ hT₀_nn q‖ * ‖w τ - w t‖ := norm_inner_le_norm _ _
        _ ≤ (‖refFormHalf T₀ hT₀ hT₀_nn q‖ + 1) * ‖w τ - w t‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (‖refFormHalf T₀ hT₀ hT₀_nn q‖ + 1) * (ε / (3 * (‖refFormHalf T₀ hT₀ hT₀_nn q‖ + 1))) :=
            mul_lt_mul_of_pos_left hw1 (by positivity)
        _ = ε / 3 := by field_simp
    rw [hsplit]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_lt (by linarith)
  have hsum := h_first.add h_second
  rw [neg_mul, ← sub_eq_add_neg] at hsum
  refine hsum.congr fun τ ↦ ?_
  rw [slope_def_module, slope_def_module, Complex.real_smul, Complex.real_smul,
    ← Complex.coe_smul ((τ - t)⁻¹), inner_smul_left, Complex.conj_ofReal, inner_sub_left]
  dsimp only [ut]; ring

/-- **Uniqueness of weak form-domain solutions** (`thm:uo-form-tdprop(4)`): any `H`-continuous
curve `ψ` on `[-T, T]` bounded in `Q` and solving `d/dt ⟪v, ψ(t)⟫ = -i q_t(v, ψ(t))` on
`(-T, T)` satisfies `ψ(t) = U(t, s) ψ(s)` for all `t, s ∈ [-T, T]`. -/
theorem eq_formTimeDepPropagator_apply
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {ψ : ℝ → H} (hψ_cont : ContinuousOn ψ (Icc (-T) T)) {Cψ : ℝ} (hCψ : 0 ≤ Cψ)
    (hψ_dom : ∀ τ ∈ Icc (-T) T, ∃ hmem : ψ τ ∈ (refFormHalf T₀ hT₀ hT₀_nn).domain,
      ‖refFormHalf T₀ hT₀ hT₀_nn ⟨ψ τ, hmem⟩‖ ≤ Cψ)
    (hψ_ode : ∀ (v : (refFormHalf T₀ hT₀ hT₀_nn).domain) {t : ℝ} (ht : t ∈ Ioo (-T) T),
      HasDerivAt (fun τ : ℝ ↦ ⟪(v : H), ψ τ⟫_ℂ)
        (-Complex.I * formQuadForm hT₀ hT₀_nn H_fam μ t
          (hfam.hsa t (Ioo_subset_Icc_self ht)) (hfam.hnn t (Ioo_subset_Icc_self ht))
          (hfam.hdom t (Ioo_subset_Icc_self ht)) v
          ⟨ψ t, (hψ_dom t (Ioo_subset_Icc_self ht)).1⟩) t)
    {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T) :
    ψ t = formTimeDepPropagator hfam t s (ψ s) := by
  have hS : IsSelfAdjoint (refFormHalf T₀ hT₀ hT₀_nn) := by
    rw [refFormHalf_def]
    exact isSelfAdjoint_rpow (isSelfAdjoint_addBounded hT₀ (_root_.IsSelfAdjoint.one _))
      (isNonnegative_addBounded hT₀_nn zero_le_one) (1 / 2)
  set w_diff : H := ψ t - formTimeDepPropagator hfam t s (ψ s)
  have hRA0 : refInvSqrt T₀ hT₀ w_diff = 0 := by
    refine ext_inner_left ℂ fun z ↦ ?_
    rw [inner_zero_right]
    set vz : (refFormHalf T₀ hT₀ hT₀_nn).domain :=
      ⟨refInvSqrt T₀ hT₀ z, refInvSqrt_mem_rpow_half_domain hT₀ hT₀_nn z⟩
    let φ : ℝ → ℂ := fun τ ↦ ⟪formTimeDepPropagator hfam τ t (vz : H), ψ τ⟫_ℂ
    have hφ_cont : ContinuousOn φ (Icc (-T) T) :=
      ((continuous_formTimeDepPropagator_apply hfam (vz : H)).comp
        (continuous_id.prodMk continuous_const : Continuous fun τ : ℝ ↦ (τ, t))).continuousOn.inner
        hψ_cont
    have hφ_deriv : ∀ r ∈ Ioo (-T) T, HasDerivAt φ 0 r := fun r hr ↦ by
      have hd := hasDerivAt_inner_of_weak_form hfam hfam ht vz hψ_cont hCψ hψ_dom hψ_ode hr
      rwa [sub_self] at hd
    have hφ_const : φ t = φ s := by
      have h_int_zero (a b : ℝ) (hab : a < b) (ha : a ∈ Icc (-T) T) (hb : b ∈ Icc (-T) T) :
          φ b = φ a := by
        have hcont_ab : ContinuousOn φ (Icc a b) := hφ_cont.mono (Icc_subset_Icc ha.1 hb.2)
        have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab
          (fun r hr ↦ hφ_deriv r ⟨ha.1.trans_lt hr.1, hr.2.trans_le hb.2⟩)
          (intervalIntegrable_const (c := (0 : ℂ)))
          ((hcont_ab.continuousWithinAt (left_mem_Icc.2 hab.le)).tendsto.mono_left
            (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hab)))
          ((hcont_ab.continuousWithinAt (right_mem_Icc.2 hab.le)).tendsto.mono_left
            (nhdsWithin_le_of_mem (Icc_mem_nhdsLT hab)))
        rw [intervalIntegral.integral_zero] at hint; exact sub_eq_zero.1 hint.symm
      rcases lt_trichotomy s t with hst | rfl | hts
      · exact h_int_zero s t hst hs ht
      · rfl
      · exact (h_int_zero t s hts ht hs).symm
    have hφt : φ t = ⟪(vz : H), ψ t⟫_ℂ := by
      dsimp only [φ]; rw [formTimeDepPropagator_self]; rfl
    have hφs : φ s = ⟪(vz : H), formTimeDepPropagator hfam t s (ψ s)⟫_ℂ := by
      dsimp only [φ]
      rw [← ContinuousLinearMap.adjoint_inner_right, formTimeDepPropagator_adjoint hfam hs ht]
    have hsym := (isSelfAdjoint_refInvSqrt hT₀).isSymmetric z w_diff
    change ⟪refInvSqrt T₀ hT₀ z, w_diff⟫_ℂ = ⟪z, refInvSqrt T₀ hT₀ w_diff⟫_ℂ at hsym
    rw [← hsym]
    change ⟪(vz : H), ψ t - formTimeDepPropagator hfam t s (ψ s)⟫_ℂ = 0
    rw [inner_sub_right, ← hφt, ← hφs, hφ_const, sub_self]
  have hw0 : w_diff = 0 := by
    have h_eq := rpow_half_refInvSqrt_apply hT₀ hT₀_nn w_diff
    have hz : (⟨refInvSqrt T₀ hT₀ w_diff, refInvSqrt_mem_rpow_half_domain hT₀ hT₀_nn w_diff⟩ :
        (refFormHalf T₀ hT₀ hT₀_nn).domain) = 0 := Subtype.ext hRA0
    rw [hz, LinearPMap.map_zero] at h_eq; exact h_eq.symm
  exact sub_eq_zero.1 hw0

private lemma norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {f' : ℝ → E} {T C : ℝ}
    (hT : 0 < T) (hcont : ContinuousOn f (Icc (-T) T))
    (hderiv : ∀ r ∈ Ioo (-T) T, HasDerivAt f (f' r) r)
    (hbd : ∀ r ∈ Ioo (-T) T, ‖f' r‖ ≤ C) {x y : ℝ} (hx : x ∈ Icc (-T) T) (hy : y ∈ Icc (-T) T) :
    ‖f x - f y‖ ≤ C * |x - y| := by
  let a (n : ℕ) : ℝ := 1 - ((n : ℝ) + 2)⁻¹
  have ha_mem (n : ℕ) : a n ∈ Ioo (0 : ℝ) 1 := by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨sub_pos.2 (inv_lt_one_of_one_lt₀ (by linarith)),
      sub_lt_self 1 (inv_pos.2 (by linarith))⟩
  have hscale_mem (z : ℝ) (hz : z ∈ Icc (-T) T) (n : ℕ) : a n * z ∈ Ioo (-T) T := by
    obtain ⟨ha0, ha1⟩ := ha_mem n
    exact ⟨by nlinarith [hz.1, hT], by nlinarith [hz.2, hT]⟩
  have ha_lim : Tendsto a atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
  have hx_lim : Tendsto (fun n ↦ a n * x) atTop (𝓝 x) := by simpa using ha_lim.mul_const x
  have hy_lim : Tendsto (fun n ↦ a n * y) atTop (𝓝 y) := by simpa using ha_lim.mul_const y
  have hx_t : Tendsto (fun n ↦ f (a n * x)) atTop (𝓝 (f x)) :=
    (hcont.continuousWithinAt hx).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hx_lim, Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hscale_mem x hx n)⟩)
  have hy_t : Tendsto (fun n ↦ f (a n * y)) atTop (𝓝 (f y)) :=
    (hcont.continuousWithinAt hy).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hy_lim, Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hscale_mem y hy n)⟩)
  refine le_of_tendsto_of_tendsto (hx_t.sub hy_t).norm ((hx_lim.sub hy_lim).abs.const_mul C)
    (Eventually.of_forall fun n ↦ ?_)
  simpa only [Real.norm_eq_abs] using
    (convex_Ioo (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr ↦ (hderiv r hr).hasDerivWithinAt) (fun r hr ↦ hbd r hr)
      (hscale_mem y hy n) (hscale_mem x hx n)

/-- **Quantitative Duhamel stability in `R_A`-norm** (`thm:uo-form-stability(1)`): if `H₁` and
`H₂` are form-Lipschitz self-adjoint families on `[-T, T]` sharing `(μ, c₁, c₂, L)` with
`‖q₁,t(u, v) - q₂,t(u, v)‖ ≤ δ ‖A^{1/2} u‖ ‖A^{1/2} v‖`, then
`‖R_A (U₁(t, s) u - U₂(t, s) u)‖ ≤ M_T ^ 2 * δ * |t - s| * ‖A^{1/2} u‖` where
`M_T = √(c₂ / c₁) * exp ((L / c₁) * T)`. -/
theorem norm_refInvSqrt_formTimeDepPropagator_sub_le
    {H₁ H₂ : ℝ → H →ₗ.[ℂ] H}
    (hf₁ : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H₁ T μ c₁ c₂ L)
    (hf₂ : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H₂ T μ c₁ c₂ L)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hdiff : ∀ t (ht : t ∈ Icc (-T) T) (u v : (refFormHalf T₀ hT₀ hT₀_nn).domain),
      ‖formQuadForm hT₀ hT₀_nn H₁ μ t (hf₁.hsa t ht) (hf₁.hnn t ht) (hf₁.hdom t ht) u v -
          formQuadForm hT₀ hT₀_nn H₂ μ t (hf₂.hsa t ht) (hf₂.hnn t ht) (hf₂.hdom t ht) u v‖ ≤
        δ * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ * ‖refFormHalf T₀ hT₀ hT₀_nn v‖)
    {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T)
    (u : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    ‖refInvSqrt T₀ hT₀ ((formTimeDepPropagator hf₁ t s - formTimeDepPropagator hf₂ t s)
        (u : H))‖ ≤
      (Real.sqrt (c₂ / c₁) * Real.exp ((L / c₁) * T)) ^ 2 * δ * |t - s| *
        ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := by
  have hc₁ := hf₁.c₁_pos; have hc₂ := hf₁.c₂_pos; have hL := hf₁.L_nonneg; have hT := hf₁.T_pos
  set MT : ℝ := Real.sqrt (c₂ / c₁) * Real.exp ((L / c₁) * T)
  refine norm_refInvSqrt_le_of_inner hT₀ (by positivity) fun z ↦ ?_
  set vz : (refFormHalf T₀ hT₀ hT₀_nn).domain :=
    ⟨refInvSqrt T₀ hT₀ z, refInvSqrt_mem_rpow_half_domain hT₀ hT₀_nn z⟩
  let φ : ℝ → ℂ :=
    fun τ ↦ ⟪formTimeDepPropagator hf₁ τ t (vz : H), formTimeDepPropagator hf₂ τ s (u : H)⟫_ℂ
  have hU2_cont : ContinuousOn (fun τ ↦ formTimeDepPropagator hf₂ τ s (u : H)) (Icc (-T) T) :=
    ((continuous_formTimeDepPropagator_apply hf₂ (u : H)).comp
      (continuous_id.prodMk continuous_const : Continuous fun τ : ℝ ↦ (τ, s))).continuousOn
  have hφ_cont : ContinuousOn φ (Icc (-T) T) :=
    (((continuous_formTimeDepPropagator_apply hf₁ (vz : H)).comp
      (continuous_id.prodMk continuous_const : Continuous fun τ : ℝ ↦ (τ, t))).continuousOn).inner
      hU2_cont
  set Cw : ℝ := MT * ‖refFormHalf T₀ hT₀ hT₀_nn u‖
  have hw_dom : ∀ τ ∈ Icc (-T) T, ∃ hmem : formTimeDepPropagator hf₂ τ s (u : H) ∈
      (refFormHalf T₀ hT₀ hT₀_nn).domain, ‖refFormHalf T₀ hT₀ hT₀_nn ⟨_, hmem⟩‖ ≤ Cw := by
    intro τ hτ
    obtain ⟨hm, hb⟩ := formTimeDepPropagator_mem_domain hf₂ hτ hs u
    have hts : |τ - s| ≤ 2 * T := abs_le.2 ⟨by linarith [hτ.1, hs.2], by linarith [hτ.2, hs.1]⟩
    have hmul : (L / (2 * c₁)) * |τ - s| ≤ (L / c₁) * T := by
      calc (L / (2 * c₁)) * |τ - s| ≤ (L / (2 * c₁)) * (2 * T) := by gcongr
        _ = (L / c₁) * T := by field_simp
    exact ⟨hm, hb.trans (by dsimp only [Cw, MT]; gcongr)⟩
  let q₁ (r : ℝ) (hr : r ∈ Icc (-T) T) :=
    formQuadForm hT₀ hT₀_nn H₁ μ r (hf₁.hsa r hr) (hf₁.hnn r hr) (hf₁.hdom r hr)
  let q₂ (r : ℝ) (hr : r ∈ Icc (-T) T) :=
    formQuadForm hT₀ hT₀_nn H₂ μ r (hf₂.hsa r hr) (hf₂.hnn r hr) (hf₂.hdom r hr)
  have hw_ode : ∀ (v : (refFormHalf T₀ hT₀ hT₀_nn).domain) {r : ℝ} (hr : r ∈ Ioo (-T) T),
      HasDerivAt (fun τ : ℝ ↦ ⟪(v : H), formTimeDepPropagator hf₂ τ s (u : H)⟫_ℂ)
        (-Complex.I * q₂ r (Ioo_subset_Icc_self hr) v
          ⟨formTimeDepPropagator hf₂ r s (u : H), (hw_dom r (Ioo_subset_Icc_self hr)).1⟩) r :=
    fun v r hr ↦ hasDerivAt_inner_formTimeDepPropagator hf₂ hs hr u v
  let φ' : ℝ → ℂ := fun r ↦ if hr : r ∈ Ioo (-T) T then
      Complex.I * q₁ r (Ioo_subset_Icc_self hr)
          ⟨formTimeDepPropagator hf₁ r t (vz : H),
            (formTimeDepPropagator_mem_domain hf₁ (Ioo_subset_Icc_self hr) ht vz).1⟩
          ⟨formTimeDepPropagator hf₂ r s (u : H), (hw_dom r (Ioo_subset_Icc_self hr)).1⟩ -
        Complex.I * q₂ r (Ioo_subset_Icc_self hr)
          ⟨formTimeDepPropagator hf₁ r t (vz : H),
            (formTimeDepPropagator_mem_domain hf₁ (Ioo_subset_Icc_self hr) ht vz).1⟩
          ⟨formTimeDepPropagator hf₂ r s (u : H), (hw_dom r (Ioo_subset_Icc_self hr)).1⟩
    else 0
  have hderiv : ∀ r ∈ Ioo (-T) T, HasDerivAt φ (φ' r) r := fun r hr ↦ by
    simpa only [φ', q₁, q₂, dite_eq_left hr] using
      hasDerivAt_inner_of_weak_form hf₁ hf₂ ht vz hU2_cont (by positivity) hw_dom hw_ode hr
  have hderiv_bd (r : ℝ) (hr : r ∈ Ioo (-T) T) :
      ‖φ' r‖ ≤ MT ^ 2 * δ * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ * ‖z‖ := by
    simp only [φ', dite_eq_left hr]; have hr_icc := Ioo_subset_Icc_self hr
    have hrt : |r - t| ≤ 2 * T :=
      abs_le.2 ⟨by linarith [hr_icc.1, ht.2], by linarith [hr_icc.2, ht.1]⟩
    have hv_bd : ‖refFormHalf T₀ hT₀ hT₀_nn ⟨formTimeDepPropagator hf₁ r t (vz : H),
        (formTimeDepPropagator_mem_domain hf₁ hr_icc ht vz).1⟩‖ ≤ MT * ‖z‖ := by
      have hb := (formTimeDepPropagator_mem_domain hf₁ hr_icc ht vz).2
      rw [show refFormHalf T₀ hT₀ hT₀_nn vz = z from rpow_half_refInvSqrt_apply hT₀ hT₀_nn z] at hb
      have hmul : (L / (2 * c₁)) * |r - t| ≤ (L / c₁) * T := by
        calc (L / (2 * c₁)) * |r - t| ≤ (L / (2 * c₁)) * (2 * T) := by gcongr
          _ = (L / c₁) * T := by field_simp
      exact hb.trans (by dsimp only [MT]; gcongr)
    have hu_bd := (hw_dom r hr_icc).2; rw [← mul_sub, norm_mul, Complex.norm_I, one_mul]
    calc ‖_‖ ≤ δ * ‖refFormHalf T₀ hT₀ hT₀_nn ⟨formTimeDepPropagator hf₁ r t (vz : H), _⟩‖ *
          ‖refFormHalf T₀ hT₀ hT₀_nn ⟨formTimeDepPropagator hf₂ r s (u : H), _⟩‖ :=
          hdiff r hr_icc _ _
      _ ≤ δ * (MT * ‖z‖) * (MT * ‖refFormHalf T₀ hT₀ hT₀_nn u‖) := by gcongr
      _ = MT ^ 2 * δ * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ * ‖z‖ := by ring
  have hmv := norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo hT hφ_cont hderiv hderiv_bd ht hs
  have hφt : φ t = ⟪refInvSqrt T₀ hT₀ z, formTimeDepPropagator hf₂ t s (u : H)⟫_ℂ := by
    dsimp only [φ]; rw [formTimeDepPropagator_self]; rfl
  have hφs : φ s = ⟪refInvSqrt T₀ hT₀ z, formTimeDepPropagator hf₁ t s (u : H)⟫_ℂ := by
    dsimp only [φ]
    rw [← ContinuousLinearMap.adjoint_inner_right, formTimeDepPropagator_adjoint hf₁ hs ht,
      formTimeDepPropagator_self, one_apply_eq_self]
  rw [show ⟪refInvSqrt T₀ hT₀ z, (formTimeDepPropagator hf₁ t s - formTimeDepPropagator hf₂ t s)
      (u : H)⟫_ℂ = φ s - φ t by rw [_root_.sub_apply, inner_sub_right, hφs, hφt], norm_sub_rev]
  exact hmv.trans_eq (by ring)

/-- **Quantitative Duhamel stability in `H`-norm** (`thm:uo-form-stability(1)`): under the
hypotheses of `norm_refInvSqrt_formTimeDepPropagator_sub_le`,
`‖(U₁(t, s) - U₂(t, s)) u‖ ≤ √(2 * M_T ^ 3 * δ * |t - s|) * ‖A^{1/2} u‖`. -/
theorem norm_formTimeDepPropagator_sub_le
    {H₁ H₂ : ℝ → H →ₗ.[ℂ] H}
    (hf₁ : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H₁ T μ c₁ c₂ L)
    (hf₂ : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H₂ T μ c₁ c₂ L)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hdiff : ∀ t (ht : t ∈ Icc (-T) T) (u v : (refFormHalf T₀ hT₀ hT₀_nn).domain),
      ‖formQuadForm hT₀ hT₀_nn H₁ μ t (hf₁.hsa t ht) (hf₁.hnn t ht) (hf₁.hdom t ht) u v -
          formQuadForm hT₀ hT₀_nn H₂ μ t (hf₂.hsa t ht) (hf₂.hnn t ht) (hf₂.hdom t ht) u v‖ ≤
        δ * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ * ‖refFormHalf T₀ hT₀ hT₀_nn v‖)
    {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T)
    (u : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    ‖(formTimeDepPropagator hf₁ t s - formTimeDepPropagator hf₂ t s) (u : H)‖ ≤
      Real.sqrt (2 * (Real.sqrt (c₂ / c₁) * Real.exp ((L / c₁) * T)) ^ 3 * δ * |t - s|) *
        ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := by
  have hc₁ := hf₁.c₁_pos; have hc₂ := hf₁.c₂_pos; have hL := hf₁.L_nonneg
  set MT : ℝ := Real.sqrt (c₂ / c₁) * Real.exp ((L / c₁) * T)
  obtain ⟨hm1, hb1⟩ := formTimeDepPropagator_mem_domain hf₁ ht hs u
  obtain ⟨hm2, hb2⟩ := formTimeDepPropagator_mem_domain hf₂ ht hs u
  let w : (refFormHalf T₀ hT₀ hT₀_nn).domain :=
    ⟨(formTimeDepPropagator hf₁ t s - formTimeDepPropagator hf₂ t s) (u : H),
      (refFormHalf T₀ hT₀ hT₀_nn).domain.sub_mem hm1 hm2⟩
  have hts : |t - s| ≤ 2 * T := abs_le.2 ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
  have hmul : (L / (2 * c₁)) * |t - s| ≤ (L / c₁) * T := by
    calc (L / (2 * c₁)) * |t - s| ≤ (L / (2 * c₁)) * (2 * T) := by gcongr
      _ = (L / c₁) * T := by field_simp
  have hA1 : ‖refFormHalf T₀ hT₀ hT₀_nn ⟨formTimeDepPropagator hf₁ t s (u : H), hm1⟩‖ ≤
      MT * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := hb1.trans (by dsimp only [MT]; gcongr)
  have hA2 : ‖refFormHalf T₀ hT₀ hT₀_nn ⟨formTimeDepPropagator hf₂ t s (u : H), hm2⟩‖ ≤
      MT * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := hb2.trans (by dsimp only [MT]; gcongr)
  have hAw : ‖refFormHalf T₀ hT₀ hT₀_nn w‖ ≤ 2 * MT * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := by
    have hsub : w = ⟨formTimeDepPropagator hf₁ t s (u : H), hm1⟩ -
        ⟨formTimeDepPropagator hf₂ t s (u : H), hm2⟩ := rfl
    rw [hsub, (refFormHalf T₀ hT₀ hT₀_nn).map_sub]; exact (norm_sub_le _ _).trans (by linarith)
  have hsq : ‖(w : H)‖ ^ 2 ≤ (Real.sqrt (2 * MT ^ 3 * δ * |t - s|) *
      ‖refFormHalf T₀ hT₀ hT₀_nn u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact (norm_sq_le_norm_refInvSqrt_mul_rpow_half hT₀ hT₀_nn w).trans
      ((mul_le_mul (norm_refInvSqrt_formTimeDepPropagator_sub_le hf₁ hf₂ hδ hdiff ht hs u)
        hAw (norm_nonneg _) (by positivity)).trans_eq (by ring))
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-- **Strong uniform-in-time convergence under form limits** (`thm:uo-form-stability(2)`):
if a sequence `H_n` of form-Lipschitz self-adjoint families sharing `(μ, c₁, c₂, L)` converges to
`H_fam` in form norm with rate `δ_n → 0`, then `sup_{t, s ∈ [-T, T]} ‖U_n(t, s) x - U(t, s) x‖ → 0`
for every `x : H`. -/
theorem tendsto_formTimeDepPropagator_of_formQuadForm
    {H_seq : ℕ → ℝ → H →ₗ.[ℂ] H}
    (hf_seq : ∀ n, IsFormLipschitzFamily T₀ hT₀ hT₀_nn (H_seq n) T μ c₁ c₂ L)
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {δ : ℕ → ℝ} (hδ_nn : ∀ n, 0 ≤ δ n) (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hdiff : ∀ n t (ht : t ∈ Icc (-T) T) (u v : (refFormHalf T₀ hT₀ hT₀_nn).domain),
      ‖formQuadForm hT₀ hT₀_nn (H_seq n) μ t ((hf_seq n).hsa t ht) ((hf_seq n).hnn t ht)
            ((hf_seq n).hdom t ht) u v -
          formQuadForm hT₀ hT₀_nn H_fam μ t (hfam.hsa t ht) (hfam.hnn t ht) (hfam.hdom t ht)
            u v‖ ≤
        δ n * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ * ‖refFormHalf T₀ hT₀ hT₀_nn v‖)
    (x : H) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T,
      ‖formTimeDepPropagator (hf_seq n) t s x - formTimeDepPropagator hfam t s x‖ < ε := by
  intro ε hε
  have hc₁ := hfam.c₁_pos; have hc₂ := hfam.c₂_pos; have hL := hfam.L_nonneg; have hT := hfam.T_pos
  have hS : IsSelfAdjoint (refFormHalf T₀ hT₀ hT₀_nn) := by
    rw [refFormHalf_def]
    exact isSelfAdjoint_rpow (isSelfAdjoint_addBounded hT₀ (_root_.IsSelfAdjoint.one _))
      (isNonnegative_addBounded hT₀_nn zero_le_one) (1 / 2)
  obtain ⟨u_val, hu_dom, hu_dist⟩ := Metric.mem_closure_iff.1 (hS.dense_domain x)
    (ε / 3) (by positivity)
  rw [dist_eq_norm] at hu_dist
  set u : (refFormHalf T₀ hT₀ hT₀_nn).domain := ⟨u_val, hu_dom⟩
  set MT : ℝ := Real.sqrt (c₂ / c₁) * Real.exp ((L / c₁) * T)
  set C_u : ℝ := 4 * MT ^ 3 * T * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ ^ 2
  have hlim : Tendsto (fun n ↦ Real.sqrt (C_u * δ n)) atTop (𝓝 0) := by
    simpa using (by simpa using hδ_lim.const_mul C_u : Tendsto (fun n ↦ C_u * δ n) atTop (𝓝 0)).sqrt
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (ε / 3) (by positivity)
  refine ⟨N, fun n hn t ht s hs ↦ ?_⟩
  have h_u : ‖formTimeDepPropagator (hf_seq n) t s (u : H) -
      formTimeDepPropagator hfam t s (u : H)‖ < ε / 3 := by
    have hdn : 0 ≤ δ n := hδ_nn n
    have h1 := norm_formTimeDepPropagator_sub_le (hf_seq n) hfam hdn (hdiff n) ht hs u
    have hts : |t - s| ≤ 2 * T := abs_le.2 ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
    have h2 : Real.sqrt (2 * MT ^ 3 * δ n * |t - s|) * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ ≤
        Real.sqrt (C_u * δ n) := by
      rw [← Real.sqrt_sq (norm_nonneg (refFormHalf T₀ hT₀ hT₀_nn u)),
        ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      calc (2 * MT ^ 3 * δ n * |t - s|) * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ ^ 2
          ≤ (2 * MT ^ 3 * δ n * (2 * T)) * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ ^ 2 := by gcongr
        _ = C_u * δ n := by dsimp only [C_u]; ring
    have h3 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at h3
    exact (h1.trans h2).trans_lt h3
  have hsplit : formTimeDepPropagator (hf_seq n) t s x - formTimeDepPropagator hfam t s x =
      formTimeDepPropagator (hf_seq n) t s (x - (u : H)) +
        (formTimeDepPropagator (hf_seq n) t s (u : H) - formTimeDepPropagator hfam t s (u : H)) +
        formTimeDepPropagator hfam t s ((u : H) - x) := by
    rw [(formTimeDepPropagator (hf_seq n) t s).map_sub, (formTimeDepPropagator hfam t s).map_sub]
    abel
  rw [hsplit]
  have hn1 : ‖formTimeDepPropagator (hf_seq n) t s (x - (u : H))‖ < ε / 3 := by
    rw [norm_formTimeDepPropagator_apply]; exact hu_dist
  have hn2 : ‖formTimeDepPropagator hfam t s ((u : H) - x)‖ < ε / 3 := by
    rw [norm_formTimeDepPropagator_apply, norm_sub_rev]; exact hu_dist
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_lt (by linarith)

/-- **Non-vacuity positive witness**: on any nontrivial complex Hilbert space `H`, there exists
a time-dependent form-Lipschitz self-adjoint family with strictly positive `L > 0` and a nonzero
vector on which the time-0 operator acts nontrivially. -/
theorem exists_isFormLipschitzFamily_of_nontrivial [Nontrivial H] :
    ∃ (T₀ : H →ₗ.[ℂ] H) (hT₀ : IsSelfAdjoint T₀) (hT₀_nn : T₀.IsNonnegative)
      (H_fam : ℝ → H →ₗ.[ℂ] H) (x : H),
      x ≠ 0 ∧ IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam 1 0 (3 / 2) (5 / 2) (1 / 2) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let T₀ : H →ₗ.[ℂ] H := (0 : H →L[ℂ] H).toLinearMap.toPMap ⊤
  have hT₀ : IsSelfAdjoint T₀ := isSelfAdjoint_toPMap_top (_root_.IsSelfAdjoint.zero (H →L[ℂ] H))
  have hT₀_nn : T₀.IsNonnegative := fun x ↦ by have hx : T₀ x = 0 := rfl; simp [hx]
  let c_fun : ℝ → ℝ := fun t ↦ 2 + t / 2
  let H_fam : ℝ → H →ₗ.[ℂ] H :=
    fun t ↦ (((c_fun t : ℝ) : ℂ) • (1 : H →L[ℂ] H)).toLinearMap.toPMap ⊤
  have h_rpow_top {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B) (hB_nn : B.IsNonnegative)
      (hB_dom : B.domain = ⊤) : (B.rpow hB hB_nn (1 / 2)).domain = ⊤ :=
    eq_top_iff.2 fun x _ ↦ rpow_domain_le_of_le hB hB_nn (p := 1) (q := 1 / 2) (by norm_num)
      (by norm_num) (by rw [rpow_one hB hB_nn, hB_dom]; trivial)
  have h_sq_top {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B) (hB_nn : B.IsNonnegative)
      (hB_dom : B.domain = ⊤) {c : ℝ}
      (hBc : ∀ x : B.domain, B x = (c : ℂ) • (x : H)) (u : (B.rpow hB hB_nn (1 / 2)).domain) :
      ‖B.rpow hB hB_nn (1 / 2) u‖ ^ 2 = c * ‖(u : H)‖ ^ 2 := by
    have hu1 : (u : H) ∈ (B.rpow hB hB_nn 1).domain := by rw [rpow_one hB hB_nn, hB_dom]; trivial
    have hval : B.rpow hB hB_nn 1 ⟨(u : H), hu1⟩ = B ⟨(u : H), hB_dom.symm ▸ trivial⟩ :=
      (LinearPMap.ext_iff.1 (rpow_one hB hB_nn)).2 (hf := hu1) (hg := hB_dom.symm ▸ trivial)
    have h1 := norm_sq_rpow_half_eq_re_inner hB hB_nn (p := 1) zero_lt_one ⟨(u : H), hu1⟩
    have hu_eq : (⟨(u : H), rpow_domain_le_of_le hB hB_nn (by norm_num) (by norm_num) hu1⟩ :
        (B.rpow hB hB_nn (1 / 2)).domain) = u := Subtype.ext rfl
    rw [hu_eq] at h1
    rw [h1, hval, hBc _, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex]
  have h_inner_top {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B) (hB_nn : B.IsNonnegative)
      (hB_dom : B.domain = ⊤) {c : ℝ} (hBc : ∀ x : B.domain, B x = (c : ℂ) • (x : H))
      (u v : (B.rpow hB hB_nn (1 / 2)).domain) :
      ⟪B.rpow hB hB_nn (1 / 2) u, B.rpow hB hB_nn (1 / 2) v⟫_ℂ =
        (c : ℂ) * ⟪(u : H), (v : H)⟫_ℂ := by
    let S := B.rpow hB hB_nn (1 / 2)
    have h4 (w : S.domain) : (‖S w‖ : ℂ) ^ 2 = (c : ℂ) * (‖(w : H)‖ : ℂ) ^ 2 := by
      simpa only [Complex.ofReal_pow, Complex.ofReal_mul] using
        congrArg ((↑) : ℝ → ℂ) (h_sq_top hB hB_nn hB_dom hBc w)
    rw [inner_eq_sum_norm_sq_div_four (S u) (S v), inner_eq_sum_norm_sq_div_four (u : H) (v : H)]
    simp only [Complex.coe_algebraMap, RCLike.I_to_complex, ← S.map_add, ← S.map_sub,
      ← S.map_smul]
    rw [h4 (u + v), h4 (u - v), h4 (u - Complex.I • v), h4 (u + Complex.I • v)]
    simp only [Submodule.coe_add, Submodule.coe_sub, SetLike.val_smul]; ring
  have hA_dom : (refFormHalf T₀ hT₀ hT₀_nn).domain = ⊤ := by
    rw [refFormHalf_def]; exact h_rpow_top _ _ (by rw [addBounded_domain]; rfl)
  have hA_val (u : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
      ‖refFormHalf T₀ hT₀ hT₀_nn u‖ ^ 2 = ‖(u : H)‖ ^ 2 := by
    simpa [refFormHalf_def] using
      h_sq_top (isSelfAdjoint_addBounded hT₀ (_root_.IsSelfAdjoint.one _))
        (isNonnegative_addBounded hT₀_nn zero_le_one) (by rw [addBounded_domain]; rfl) (c := 1)
        (fun x ↦ by
          rw [addBounded_apply]; change (0 : H) + (1 : H →L[ℂ] H) (x : H) = (1 : ℂ) • (x : H); simp)
        u
  have hc_bd : ∀ t ∈ Icc (-1 : ℝ) 1, 3 / 2 ≤ c_fun t ∧ c_fun t ≤ 5 / 2 := fun t ht ↦
    ⟨by dsimp only [c_fun]; linarith [ht.1], by dsimp only [c_fun]; linarith [ht.2]⟩
  have hsa : ∀ t ∈ Icc (-1 : ℝ) 1, IsSelfAdjoint (H_fam t) := fun t _ ↦
    isSelfAdjoint_toPMap_top (isSelfAdjoint_real_smul_one (c_fun t))
  have hnn : ∀ t ∈ Icc (-1 : ℝ) 1, ((H_fam t).addBounded ((0 : ℂ) • 1)).IsNonnegative :=
    fun t ht x ↦ by
      have h_val : ((H_fam t).addBounded ((0 : ℂ) • 1)) x = (c_fun t : ℂ) • (x : H) := by
        rw [addBounded_apply]; simp [H_fam]
      rw [zero_mul, h_val, inner_smul_right, RCLike.re_to_complex, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← RCLike.re_to_complex,
        inner_self_eq_norm_sq]
      exact mul_nonneg (by linarith [(hc_bd t ht).1]) (sq_nonneg _)
  have hdom : ∀ t (ht : t ∈ Icc (-1 : ℝ) 1),
      (shiftedSqrt H_fam 0 t (hsa t ht) (hnn t ht)).domain =
        (refFormHalf T₀ hT₀ hT₀_nn).domain := fun t ht ↦ by
    rw [shiftedSqrt_def, h_rpow_top _ _ (by rw [addBounded_domain]; rfl), hA_dom]
  refine ⟨T₀, hT₀, hT₀_nn, H_fam, x₀, hx₀,
    ⟨one_pos, le_rfl, by norm_num, by norm_num, by norm_num,
      hsa, hnn, hdom, fun t ht u ↦ ?_, fun t₁ ht₁ t₂ ht₂ u v ↦ ?_⟩⟩
  · have hSq := h_sq_top (isSelfAdjoint_addBounded (hsa t ht) (isSelfAdjoint_real_smul_one 0))
      (hnn t ht) (by rw [addBounded_domain]; rfl) (c := c_fun t)
      (fun x ↦ by rw [addBounded_apply]; simp [H_fam]) ⟨(u : H), (hdom t ht).symm ▸ u.2⟩
    change ‖shiftedSqrt H_fam 0 t (hsa t ht) (hnn t ht)
      ⟨(u : H), (hdom t ht).symm ▸ u.2⟩‖ ^ 2 = c_fun t * ‖(u : H)‖ ^ 2 at hSq
    rw [hSq, hA_val u]
    exact ⟨mul_le_mul_of_nonneg_right (hc_bd t ht).1 (sq_nonneg _),
      mul_le_mul_of_nonneg_right (hc_bd t ht).2 (sq_nonneg _)⟩
  · have hq (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
        formQuadForm hT₀ hT₀_nn H_fam 0 t (hsa t ht) (hnn t ht) (hdom t ht) u v =
          (c_fun t : ℂ) * ⟪(u : H), (v : H)⟫_ℂ := by
      rw [formQuadForm_apply, Complex.ofReal_zero, zero_mul, sub_zero]
      exact h_inner_top (isSelfAdjoint_addBounded (hsa t ht) (isSelfAdjoint_real_smul_one 0))
        (hnn t ht) (by rw [addBounded_domain]; rfl) (c := c_fun t)
        (fun x ↦ by rw [addBounded_apply]; simp [H_fam])
        ⟨(u : H), (hdom t ht).symm ▸ u.2⟩ ⟨(v : H), (hdom t ht).symm ▸ v.2⟩
    rw [hq t₁ ht₁, hq t₂ ht₂, ← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, show c_fun t₁ - c_fun t₂ = (1 / 2 : ℝ) * (t₁ - t₂) by
        dsimp only [c_fun]; ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hn (w : (refFormHalf T₀ hT₀ hT₀_nn).domain) : ‖(w : H)‖ = ‖refFormHalf T₀ hT₀ hT₀_nn w‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (hA_val w).symm
    rw [← hn u, ← hn v]
    exact (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)).trans_eq (by ring)

/-- **Non-vacuity negative witness**: on any nontrivial complex Hilbert space `H`,
`IsFormLipschitzFamily` fails when `H_fam t + μ • 1` is not nonnegative (e.g. `H_fam _ = -1`,
`μ = 0`). -/
theorem exists_not_isFormLipschitzFamily_of_nontrivial [Nontrivial H] :
    ∃ (T₀ : H →ₗ.[ℂ] H) (hT₀ : IsSelfAdjoint T₀) (hT₀_nn : T₀.IsNonnegative)
      (H_fam : ℝ → H →ₗ.[ℂ] H),
      ¬ IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam 1 0 1 1 0 := by
  let T₀ : H →ₗ.[ℂ] H := (0 : H →L[ℂ] H).toLinearMap.toPMap ⊤
  have hT₀ : IsSelfAdjoint T₀ := isSelfAdjoint_toPMap_top (_root_.IsSelfAdjoint.zero (H →L[ℂ] H))
  have hT₀_nn : T₀.IsNonnegative := fun x ↦ by have hx : T₀ x = 0 := rfl; simp [hx]
  let H_fam : ℝ → H →ₗ.[ℂ] H := fun _ ↦ (-(1 : H →L[ℂ] H)).toLinearMap.toPMap ⊤
  refine ⟨T₀, hT₀, hT₀_nn, H_fam, fun hfam ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have h0 := hfam.hnn 0 (by norm_num) ⟨x, by rw [addBounded_domain]; trivial⟩
  have h_val : ((H_fam 0).addBounded (((0 : ℝ) : ℂ) • 1))
      ⟨x, by rw [addBounded_domain]; trivial⟩ = -x := by
    rw [addBounded_apply]; simp [H_fam]
  rw [zero_mul, h_val, inner_neg_right, RCLike.re_to_complex, Complex.neg_re,
    ← RCLike.re_to_complex, inner_self_eq_norm_sq] at h0
  linarith [sq_pos_of_ne_zero (norm_ne_zero_iff.2 hx)]

end FormUniqueness

end LinearPMap

end
