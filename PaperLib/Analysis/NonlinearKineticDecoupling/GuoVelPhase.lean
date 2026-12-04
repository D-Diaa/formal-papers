/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoVelGamma

/-!
# Phase-Space `velTruncWeight` `ν⁻¹ L²` Estimates for `Γ_{θ_R}`
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal ContDiff RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section VelPhaseGamma

private lemma list_forall_sq_sum_vel {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Params : Type*} (H : ι → Params → Prop)
    (f : Params → ι → α → ℝ) (R : Params → ℝ)
    (_hR_nn : ∀ p, 0 ≤ R p) (L : List ι)
    (hL : ∀ t ∈ L, ∃ Kt : ℝ, 0 ≤ Kt ∧ ∀ p : Params, H t p →
      AEStronglyMeasurable (f p t) μ ∧
      Integrable (fun x ↦ (f p t x) ^ 2) μ ∧ (∫ x, (f p t x) ^ 2 ∂μ) ≤ Kt * R p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p : Params, (∀ t ∈ L, H t p) →
      AEStronglyMeasurable (fun x ↦ (L.map fun t ↦ f p t x).sum) μ ∧
      Integrable (fun x ↦ (L.map fun t ↦ f p t x).sum ^ 2) μ ∧
      (∫ x, (L.map fun t ↦ f p t x).sum ^ 2 ∂μ) ≤ K * R p := by
  induction L with
  | nil =>
    refine ⟨0, le_rfl, fun p _ ↦ ⟨?_, ?_, ?_⟩⟩
    · simp only [List.map_nil, List.sum_nil]; exact aestronglyMeasurable_const
    · simp only [List.map_nil, List.sum_nil, zero_pow (by norm_num : 2 ≠ 0)]
      exact integrable_zero α ℝ μ
    · simp only [List.map_nil, List.sum_nil, zero_pow (by norm_num : 2 ≠ 0), integral_zero,
        zero_mul, le_refl]
  | cons t L ih =>
    obtain ⟨Kt, hKt_nn, hKt⟩ := hL t (by simp)
    obtain ⟨KL, hKL_nn, hKL⟩ := ih (fun t' ht' ↦ hL t' (by simp [ht']))
    refine ⟨2 * (Kt + KL), mul_nonneg (by norm_num) (add_nonneg hKt_nn hKL_nn), fun p hp ↦ ?_⟩
    obtain ⟨hAt, hIt, hBt⟩ := hKt p (hp t (by simp))
    obtain ⟨hAL, hIL, hBL⟩ := hKL p (fun t' ht' ↦ hp t' (by simp [ht']))
    have hAem : AEStronglyMeasurable
        (fun x ↦ ((t :: L).map fun t' ↦ f p t' x).sum) μ :=
      (hAt.add hAL).congr (.of_forall fun x ↦ by
        simp only [List.map_cons, List.sum_cons]; rfl)
    have hMaj : Integrable (fun x ↦
        2 * ((f p t x) ^ 2 + (L.map fun t' ↦ f p t' x).sum ^ 2)) μ :=
      (hIt.add hIL).const_mul 2
    have hle : ∀ x, ((t :: L).map fun t' ↦ f p t' x).sum ^ 2 ≤
        2 * ((f p t x) ^ 2 + (L.map fun t' ↦ f p t' x).sum ^ 2) := fun x ↦ by
      simp only [List.map_cons, List.sum_cons]
      nlinarith [sq_nonneg (f p t x - (L.map fun t' ↦ f p t' x).sum)]
    have hInt : Integrable (fun x ↦ ((t :: L).map fun t' ↦ f p t' x).sum ^ 2) μ :=
      hMaj.mono' (hAem.pow 2) (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle x)
    refine ⟨hAem, hInt, ?_⟩
    calc (∫ x, ((t :: L).map fun t' ↦ f p t' x).sum ^ 2 ∂μ)
        ≤ ∫ x, 2 * ((f p t x) ^ 2 + (L.map fun t' ↦ f p t' x).sum ^ 2) ∂μ :=
          integral_mono hInt hMaj hle
      _ = 2 * ((∫ x, (f p t x) ^ 2 ∂μ) +
            (∫ x, (L.map fun t' ↦ f p t' x).sum ^ 2 ∂μ)) := by
          rw [integral_const_mul, integral_add hIt hIL]
      _ ≤ 2 * (Kt * R p + KL * R p) := by gcongr
      _ = 2 * (Kt + KL) * R p := by ring

private lemma single_deriv_phaseShift_velTrunc_diff_l2 {d M : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (C_gain : ℝ) (hCg : 0 ≤ C_gain)
    (hvelG : ∀ {R K : ℝ}, 0 < R → 1 ≤ K →
      ∀ {f₁ : EuclideanSpace ℝ (Fin d) → ℝ} {C₁ : ℝ},
        0 ≤ C₁ → Measurable f₁ → (∀ w, |f₁ w| ≤ C₁ * qM d w) →
      ∀ {A B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
        {MA MB : ℝ}, 0 ≤ MA → 0 ≤ MB → ∀ (x : UnitAddTorus (Fin d)),
        Measurable (A x) → Measurable (B x) →
        (∀ w, |A x w| ≤ MA) → (∀ w, |B x w| ≤ MB) →
        Integrable (fun v ↦ (velTruncWeight K v * A x v) ^ 2) volume →
        Integrable (fun v ↦ (velTruncWeight K v * B x v) ^ 2) volume →
        Integrable (fun v ↦ (velTruncWeight K v *
          guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
            (gainShiftA d) (gainShiftB d) f₁ A B x v) ^ 2) volume ∧
        (∫ v, (velTruncWeight K v *
          guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
            (gainShiftA d) (gainShiftB d) f₁ A B x v) ^ 2) ≤
          C_gain * R ^ (2 * γ) * C₁ ^ 2 *
            ((∫ v, (velTruncWeight K v * A x v) ^ 2) * (∫ v, (B x v) ^ 2) +
              (∫ v, (A x v) ^ 2) * (∫ v, (velTruncWeight K v * B x v) ^ 2)))
    (C_loss : ℝ) (hCl : 0 ≤ C_loss)
    (hvelL : ∀ {R K : ℝ}, 0 < R → 1 ≤ K →
      ∀ {f₁ : EuclideanSpace ℝ (Fin d) → ℝ} {C₁ : ℝ},
        0 ≤ C₁ → Measurable f₁ → (∀ w, |f₁ w| ≤ C₁ * qM d w) →
      ∀ {A B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        ∀ (x : UnitAddTorus (Fin d)),
        Measurable (A x) → Measurable (B x) →
        Integrable (fun v ↦ (velTruncWeight K v * A x v) ^ 2) volume →
        Integrable (fun v ↦ (velTruncWeight K v * B x v) ^ 2) volume →
        Integrable (fun v ↦ (velTruncWeight K v *
          guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
            (lossShiftA d) (lossShiftB d) f₁ A B x v) ^ 2) volume ∧
        (∫ v, (velTruncWeight K v *
          guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
            (lossShiftA d) (lossShiftB d) f₁ A B x v) ^ 2) ≤
          C_loss * R ^ (2 * γ) * C₁ ^ 2 *
            (∫ v, (velTruncWeight K v * A x v) ^ 2) * (∫ v, (B x v) ^ 2))
    (δ : Fin d → ℕ) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hf1_bd : ∀ w,
      |velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w)) w| ≤ C₁ * qM d w)
    {R K : ℝ} (hR : 0 < R) (hK : 1 ≤ K)
    {g h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_sm : IsPhaseSmooth d ∞ g) (hg_fin : ∀ k : ℕ, phaseSobolevENorm k g < ⊤)
    (hh_sm : IsPhaseSmooth d ∞ h) (hh_fin : ∀ k : ℕ, phaseSobolevENorm k h < ⊤)
    {α₁ β₁ α₂ β₂ : Fin d → ℕ}
    (hs1 : ∑ i, α₁ i + ∑ i, β₁ i ≤ M) (hs2 : ∑ i, α₂ i + ∑ i, β₂ i ≤ M)
    (hsobolev : d / 2 + 1 + ∑ i, α₁ i + ∑ i, β₁ i ≤ M ∨
      d / 2 + 1 + ∑ i, α₂ i + ∑ i, β₂ i ≤ M) :
    let f₁ := velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w))
    let op : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x v ↦
      velTruncWeight K v *
        (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
          (gainShiftA d) (gainShiftB d) f₁
          (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) x v -
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
          (lossShiftA d) (lossShiftB d) f₁
          (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) x v)
    AEStronglyMeasurable (Function.uncurry op) (volume.prod volume) ∧
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (op q.1 q.2) ^ 2) (volume.prod volume) ∧
    (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (op q.1 q.2) ^ 2) ≤
      2 * max (torusSobolevConst d) 1 * (C_gain + C_loss) * C₁ ^ 2 * R ^ (2 * γ) *
        (velTruncPhaseNormSq d M K g * phaseNormSq d M h +
          phaseNormSq d M g * velTruncPhaseNormSq d M K h) := by
  have hf1_qm := (hasQMDecay_sqrt_standardMaxwellian d).velOnlyMultiDeriv δ
  have hf1_m : Measurable (velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w))) :=
    hf1_qm.1.continuous.measurable
  have hg_l2 : ∀ p ∈ phaseMultiIndices d M,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv p.1 p.2 g q.1 q.2) ^ 2) (volume.prod volume) := fun p hp ↦
    integrable_sq_phasePartialDeriv_of_enorm hg_sm.of_infty (hg_fin M)
      (mem_phaseMultiIndices.mp hp)
  have hh_l2 : ∀ p ∈ phaseMultiIndices d M,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2) (volume.prod volume) := fun p hp ↦
    integrable_sq_phasePartialDeriv_of_enorm hh_sm.of_infty (hh_fin M)
      (mem_phaseMultiIndices.mp hp)
  have hgw_l2 : ∀ p ∈ phaseMultiIndices d M,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 g q.1 q.2) ^ 2)
        (volume.prod volume) := fun p hp ↦
    integrable_velTruncWeight_mul_sq_phasePartialDeriv_of_enorm hK hg_sm hg_fin
      (mem_phaseMultiIndices.mp hp)
  have hhw_l2 : ∀ p ∈ phaseMultiIndices d M,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2)
        (volume.prod volume) := fun p hp ↦
    integrable_velTruncWeight_mul_sq_phasePartialDeriv_of_enorm hK hh_sm hh_fin
      (mem_phaseMultiIndices.mp hp)
  have hA_bdd : HasPhaseBoundedDerivs d 0 (phasePartialDeriv α₁ β₁ g) :=
    (hasPhaseBoundedDerivs_of_infty hg_sm hg_fin _).phasePartialDeriv_bdd α₁ β₁
  have hB_bdd : HasPhaseBoundedDerivs d 0 (phasePartialDeriv α₂ β₂ h) :=
    (hasPhaseBoundedDerivs_of_infty hh_sm hh_fin _).phasePartialDeriv_bdd α₂ β₂
  obtain ⟨MA, hMA_nn, hMA_bd⟩ := hA_bdd.2 0 0 (by simp)
  obtain ⟨MB, hMB_nn, hMB_bd⟩ := hB_bdd.2 0 0 (by simp)
  simp only [phasePartialDeriv_zero_zero] at hMA_bd hMB_bd
  have hth_bd : ∀ w, |thetaR (d := d) γ R w| ≤ (1 : ℝ) := fun w ↦ by
    rw [abs_of_nonneg (thetaR_nonneg γ R w)]; exact thetaR_le_one hγ₀ R w
  have hsm1 := isPhaseSmooth_guoGammaPhaseShiftOp hd hγ₀ hγ₁ (measurable_symCutoffProfile b)
    (symCutoffProfile_integrableOn hb) (measurable_thetaR γ R) hth_bd
    (continuous_gainShiftA d) (continuous_gainShiftB d) 0 hf1_qm hA_bdd hB_bdd
  have hsm2 := isPhaseSmooth_guoGammaPhaseShiftOp hd hγ₀ hγ₁ (measurable_symCutoffProfile b)
    (symCutoffProfile_integrableOn hb) (measurable_thetaR γ R) hth_bd
    (continuous_lossShiftA d) (continuous_lossShiftB d) 0 hf1_qm hA_bdd hB_bdd
  have hw_m : Measurable (velTruncWeight (d := d) K) :=
    measurable_velTruncWeight (d := d) K
  let opG : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x v ↦
    velTruncWeight K v * guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
      (gainShiftA d) (gainShiftB d)
      (velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w)))
      (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) x v
  let opL : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x v ↦
    velTruncWeight K v * guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
      (lossShiftA d) (lossShiftB d)
      (velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w)))
      (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) x v
  have hmG : Measurable (Function.uncurry opG) :=
    (hw_m.comp measurable_snd).mul hsm1.continuous.measurable
  have hmL : Measurable (Function.uncurry opL) :=
    (hw_m.comp measurable_snd).mul hsm2.continuous.measurable
  have hAm : ∀ x, Measurable (phasePartialDeriv α₁ β₁ g x) := fun x ↦
    (hA_bdd.1.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have hBm : ∀ x, Measurable (phasePartialDeriv α₂ β₂ h x) := fun x ↦
    (hB_bdd.1.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have hA_l2 := hg_l2 (α₁, β₁) (mem_phaseMultiIndices.mpr hs1)
  have hB_l2 := hh_l2 (α₂, β₂) (mem_phaseMultiIndices.mpr hs2)
  have hwA_l2 := hgw_l2 (α₁, β₁) (mem_phaseMultiIndices.mpr hs1)
  have hwB_l2 := hhw_l2 (α₂, β₂) (mem_phaseMultiIndices.mpr hs2)
  set CS : ℝ := max (torusSobolevConst d) 1
  have hCS_nn : 0 ≤ CS := le_trans zero_le_one (le_max_right _ _)
  have hCS_tor : torusSobolevConst d ≤ CS := le_max_left _ _
  have hR2g : 0 ≤ R ^ (2 * γ) := Real.rpow_nonneg hR.le _
  let wA : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x v ↦
    velTruncWeight K v * phasePartialDeriv α₁ β₁ g x v
  let wB : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x v ↦
    velTruncWeight K v * phasePartialDeriv α₂ β₂ h x v
  have hG_bd :
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (opG q.1 q.2) ^ 2) (volume.prod volume) ∧
      (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (opG q.1 q.2) ^ 2) ≤
        CS * C_gain * C₁ ^ 2 * R ^ (2 * γ) *
          (velTruncPhaseNormSq d M K g * phaseNormSq d M h +
            phaseNormSq d M g * velTruncPhaseNormSq d M K h) := by
    rcases hsobolev with hsob1 | hsob2
    · have hAw_x : ∀ x, Integrable (fun v ↦ (wA x v) ^ 2) volume ∧
          (∫ v, (wA x v) ^ 2) ≤ CS * velTruncPhaseNormSq d M K g := fun x ↦ by
        obtain ⟨hx1, hx2⟩ := integral_velTruncWeight_mul_sq_phasePartialDeriv_le_of_add hd
          K hg_sm.of_infty hgw_l2 hsob1 x
        exact ⟨hx1, hx2.trans
          (mul_le_mul_of_nonneg_right hCS_tor (velTruncPhaseNormSq_nonneg d M K g))⟩
      have hA_x : ∀ x, Integrable (fun v ↦ (phasePartialDeriv α₁ β₁ g x v) ^ 2) volume ∧
          (∫ v, (phasePartialDeriv α₁ β₁ g x v) ^ 2) ≤
            CS * phaseNormSq d M g := fun x ↦ by
        obtain ⟨hx1, hx2⟩ := integral_vel_sq_phasePartialDeriv_le_of_add hd
          hg_sm.of_infty hg_l2 hsob1 x
        exact ⟨hx1, hx2.trans (mul_le_mul_of_nonneg_right hCS_tor (phaseNormSq_nonneg d M g))⟩
      let M₁ : ℝ := C_gain * R ^ (2 * γ) * C₁ ^ 2 * (CS * velTruncPhaseNormSq d M K g)
      let M₂ : ℝ := C_gain * R ^ (2 * γ) * C₁ ^ 2 * (CS * phaseNormSq d M g)
      have hM₁_nn : 0 ≤ M₁ :=
        mul_nonneg (mul_nonneg (mul_nonneg hCg hR2g) (sq_nonneg C₁))
          (mul_nonneg hCS_nn (velTruncPhaseNormSq_nonneg d M K g))
      have hM₂_nn : 0 ≤ M₂ :=
        mul_nonneg (mul_nonneg (mul_nonneg hCg hR2g) (sq_nonneg C₁))
          (mul_nonneg hCS_nn (phaseNormSq_nonneg d M g))
      have hvel : ∀ᵐ x ∂volume, Integrable (fun v ↦ (opG x v) ^ 2) volume ∧
          (∫ v, (opG x v) ^ 2) ≤ M₁ * (∫ v, (phasePartialDeriv α₂ β₂ h x v) ^ 2) +
            M₂ * (∫ v, (wB x v) ^ 2) := by
        filter_upwards [hB_l2.prod_right_ae, hwB_l2.prod_right_ae] with x hBx hwBx
        obtain ⟨hvI, hvB⟩ := hvelG hR hK hC₁ hf1_m hf1_bd hMA_nn hMB_nn x
          (hAm x) (hBm x) (hMA_bd x) (hMB_bd x) (hAw_x x).1 hwBx
        refine ⟨hvI, hvB.trans ?_⟩
        have h1 : (∫ v, (wA x v) ^ 2) * (∫ v, (phasePartialDeriv α₂ β₂ h x v) ^ 2) ≤
            (CS * velTruncPhaseNormSq d M K g) *
              (∫ v, (phasePartialDeriv α₂ β₂ h x v) ^ 2) :=
          mul_le_mul_of_nonneg_right (hAw_x x).2 (integral_nonneg fun _ ↦ sq_nonneg _)
        have h2 : (∫ v, (phasePartialDeriv α₁ β₁ g x v) ^ 2) * (∫ v, (wB x v) ^ 2) ≤
            (CS * phaseNormSq d M g) * (∫ v, (wB x v) ^ 2) :=
          mul_le_mul_of_nonneg_right (hA_x x).2 (integral_nonneg fun _ ↦ sq_nonneg _)
        have hadd := add_le_add h1 h2
        have hm := mul_le_mul_of_nonneg_left hadd
          (mul_nonneg (mul_nonneg hCg hR2g) (sq_nonneg C₁))
        exact hm.trans_eq (by dsimp only [M₁, M₂]; ring)
      obtain ⟨hI, hB⟩ := phase_l2_lift_add_vel hmG hB_l2 hwB_l2 hvel
      refine ⟨hI, hB.trans ?_⟩
      have hB1 := integral_sq_le_phaseNormSq (h := h) hs2
      have hwB1 := integral_velTruncWeight_mul_sq_le_phase K (h := h) hs2
      have hres := add_le_add
        (mul_le_mul_of_nonneg_left hB1 hM₁_nn) (mul_le_mul_of_nonneg_left hwB1 hM₂_nn)
      exact hres.trans_eq (by dsimp only [M₁, M₂]; ring)
    · have hBw_x : ∀ x, Integrable (fun v ↦ (wB x v) ^ 2) volume ∧
          (∫ v, (wB x v) ^ 2) ≤ CS * velTruncPhaseNormSq d M K h := fun x ↦ by
        obtain ⟨hx1, hx2⟩ := integral_velTruncWeight_mul_sq_phasePartialDeriv_le_of_add hd
          K hh_sm.of_infty hhw_l2 hsob2 x
        exact ⟨hx1, hx2.trans
          (mul_le_mul_of_nonneg_right hCS_tor (velTruncPhaseNormSq_nonneg d M K h))⟩
      have hB_x : ∀ x, Integrable (fun v ↦ (phasePartialDeriv α₂ β₂ h x v) ^ 2) volume ∧
          (∫ v, (phasePartialDeriv α₂ β₂ h x v) ^ 2) ≤
            CS * phaseNormSq d M h := fun x ↦ by
        obtain ⟨hx1, hx2⟩ := integral_vel_sq_phasePartialDeriv_le_of_add hd
          hh_sm.of_infty hh_l2 hsob2 x
        exact ⟨hx1, hx2.trans (mul_le_mul_of_nonneg_right hCS_tor (phaseNormSq_nonneg d M h))⟩
      let M₁ : ℝ := C_gain * R ^ (2 * γ) * C₁ ^ 2 * (CS * phaseNormSq d M h)
      let M₂ : ℝ := C_gain * R ^ (2 * γ) * C₁ ^ 2 * (CS * velTruncPhaseNormSq d M K h)
      have hM₁_nn : 0 ≤ M₁ :=
        mul_nonneg (mul_nonneg (mul_nonneg hCg hR2g) (sq_nonneg C₁))
          (mul_nonneg hCS_nn (phaseNormSq_nonneg d M h))
      have hM₂_nn : 0 ≤ M₂ :=
        mul_nonneg (mul_nonneg (mul_nonneg hCg hR2g) (sq_nonneg C₁))
          (mul_nonneg hCS_nn (velTruncPhaseNormSq_nonneg d M K h))
      have hvel : ∀ᵐ x ∂volume, Integrable (fun v ↦ (opG x v) ^ 2) volume ∧
          (∫ v, (opG x v) ^ 2) ≤ M₁ * (∫ v, (wA x v) ^ 2) +
            M₂ * (∫ v, (phasePartialDeriv α₁ β₁ g x v) ^ 2) := by
        filter_upwards [hA_l2.prod_right_ae, hwA_l2.prod_right_ae] with x hAx hwAx
        obtain ⟨hvI, hvB⟩ := hvelG hR hK hC₁ hf1_m hf1_bd hMA_nn hMB_nn x
          (hAm x) (hBm x) (hMA_bd x) (hMB_bd x) hwAx (hBw_x x).1
        refine ⟨hvI, hvB.trans ?_⟩
        have h1 : (∫ v, (wA x v) ^ 2) * (∫ v, (phasePartialDeriv α₂ β₂ h x v) ^ 2) ≤
            (∫ v, (wA x v) ^ 2) * (CS * phaseNormSq d M h) :=
          mul_le_mul_of_nonneg_left (hB_x x).2 (integral_nonneg fun _ ↦ sq_nonneg _)
        have h2 : (∫ v, (phasePartialDeriv α₁ β₁ g x v) ^ 2) * (∫ v, (wB x v) ^ 2) ≤
            (∫ v, (phasePartialDeriv α₁ β₁ g x v) ^ 2) *
              (CS * velTruncPhaseNormSq d M K h) :=
          mul_le_mul_of_nonneg_left (hBw_x x).2 (integral_nonneg fun _ ↦ sq_nonneg _)
        have hadd := add_le_add h1 h2
        have hm := mul_le_mul_of_nonneg_left hadd
          (mul_nonneg (mul_nonneg hCg hR2g) (sq_nonneg C₁))
        exact hm.trans_eq (by dsimp only [M₁, M₂]; ring)
      obtain ⟨hI, hB⟩ := phase_l2_lift_add_vel hmG hwA_l2 hA_l2 hvel
      refine ⟨hI, hB.trans ?_⟩
      have hwA1 := integral_velTruncWeight_mul_sq_le_phase K (h := g) hs1
      have hA1 := integral_sq_le_phaseNormSq (h := g) hs1
      have hres := add_le_add
        (mul_le_mul_of_nonneg_left hwA1 hM₁_nn) (mul_le_mul_of_nonneg_left hA1 hM₂_nn)
      exact hres.trans_eq (by dsimp only [M₁, M₂]; ring)
  have hL_bd :
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (opL q.1 q.2) ^ 2) (volume.prod volume) ∧
      (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (opL q.1 q.2) ^ 2) ≤
        CS * C_loss * C₁ ^ 2 * R ^ (2 * γ) *
          (velTruncPhaseNormSq d M K g * phaseNormSq d M h +
            phaseNormSq d M g * velTruncPhaseNormSq d M K h) := by
    have hadd_nn : 0 ≤ phaseNormSq d M g * velTruncPhaseNormSq d M K h :=
      mul_nonneg (phaseNormSq_nonneg d M g) (velTruncPhaseNormSq_nonneg d M K h)
    rcases hsobolev with hsob1 | hsob2
    · have hAw_x : ∀ x, Integrable (fun v ↦ (wA x v) ^ 2) volume ∧
          (∫ v, (wA x v) ^ 2) ≤ CS * velTruncPhaseNormSq d M K g := fun x ↦ by
        obtain ⟨hx1, hx2⟩ := integral_velTruncWeight_mul_sq_phasePartialDeriv_le_of_add hd
          K hg_sm.of_infty hgw_l2 hsob1 x
        exact ⟨hx1, hx2.trans
          (mul_le_mul_of_nonneg_right hCS_tor (velTruncPhaseNormSq_nonneg d M K g))⟩
      let M₁ : ℝ := C_loss * R ^ (2 * γ) * C₁ ^ 2 * (CS * velTruncPhaseNormSq d M K g)
      have hM₁_nn : 0 ≤ M₁ :=
        mul_nonneg (mul_nonneg (mul_nonneg hCl hR2g) (sq_nonneg C₁))
          (mul_nonneg hCS_nn (velTruncPhaseNormSq_nonneg d M K g))
      have hvel : ∀ᵐ x ∂volume, Integrable (fun v ↦ (opL x v) ^ 2) volume ∧
          (∫ v, (opL x v) ^ 2) ≤
            M₁ * (∫ v, (phasePartialDeriv α₂ β₂ h x v) ^ 2) +
              0 * (∫ v, (wB x v) ^ 2) := by
        filter_upwards [hwB_l2.prod_right_ae] with x hwBx
        obtain ⟨hvI, hvB⟩ := hvelL hR hK hC₁ hf1_m hf1_bd x (hAm x) (hBm x) (hAw_x x).1 hwBx
        refine ⟨hvI, hvB.trans ?_⟩
        rw [zero_mul, add_zero]
        have h1 : C_loss * R ^ (2 * γ) * C₁ ^ 2 * (∫ v, (wA x v) ^ 2) *
              (∫ v, (phasePartialDeriv α₂ β₂ h x v) ^ 2) ≤
            C_loss * R ^ (2 * γ) * C₁ ^ 2 * (CS * velTruncPhaseNormSq d M K g) *
              (∫ v, (phasePartialDeriv α₂ β₂ h x v) ^ 2) := by
          gcongr; exact (hAw_x x).2
        exact h1.trans_eq (by dsimp only [M₁])
      obtain ⟨hI, hB⟩ := phase_l2_lift_add_vel hmL hB_l2 hwB_l2 hvel
      refine ⟨hI, hB.trans ?_⟩
      rw [zero_mul, add_zero]
      have hB1 := integral_sq_le_phaseNormSq (h := h) hs2
      have hpref_nn : 0 ≤ CS * C_loss * C₁ ^ 2 * R ^ (2 * γ) :=
        mul_nonneg (mul_nonneg (mul_nonneg hCS_nn hCl) (sq_nonneg C₁)) hR2g
      calc M₁ * (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              (phasePartialDeriv α₂ β₂ h q.1 q.2) ^ 2)
          ≤ M₁ * phaseNormSq d M h := mul_le_mul_of_nonneg_left hB1 hM₁_nn
        _ ≤ CS * C_loss * C₁ ^ 2 * R ^ (2 * γ) *
              (velTruncPhaseNormSq d M K g * phaseNormSq d M h +
                phaseNormSq d M g * velTruncPhaseNormSq d M K h) := by
            have hle : velTruncPhaseNormSq d M K g * phaseNormSq d M h ≤
                velTruncPhaseNormSq d M K g * phaseNormSq d M h +
                  phaseNormSq d M g * velTruncPhaseNormSq d M K h := le_add_of_nonneg_right hadd_nn
            calc M₁ * phaseNormSq d M h
                = CS * C_loss * C₁ ^ 2 * R ^ (2 * γ) *
                    (velTruncPhaseNormSq d M K g * phaseNormSq d M h) := by
                  dsimp only [M₁]; ring
              _ ≤ CS * C_loss * C₁ ^ 2 * R ^ (2 * γ) *
                    (velTruncPhaseNormSq d M K g * phaseNormSq d M h +
                      phaseNormSq d M g * velTruncPhaseNormSq d M K h) :=
                  mul_le_mul_of_nonneg_left hle hpref_nn
    · have hB_x : ∀ x,
          Integrable (fun v ↦ (phasePartialDeriv α₂ β₂ h x v) ^ 2) volume ∧
          (∫ v, (phasePartialDeriv α₂ β₂ h x v) ^ 2) ≤
            CS * phaseNormSq d M h := fun x ↦ by
        obtain ⟨hx1, hx2⟩ := integral_vel_sq_phasePartialDeriv_le_of_add hd
          hh_sm.of_infty hh_l2 hsob2 x
        exact ⟨hx1, hx2.trans (mul_le_mul_of_nonneg_right hCS_tor (phaseNormSq_nonneg d M h))⟩
      have hBw_x : ∀ x, Integrable (fun v ↦ (wB x v) ^ 2) volume := fun x ↦
        (integral_velTruncWeight_mul_sq_phasePartialDeriv_le_of_add hd
          K hh_sm.of_infty hhw_l2 hsob2 x).1
      let M₁ : ℝ := C_loss * R ^ (2 * γ) * C₁ ^ 2 * (CS * phaseNormSq d M h)
      have hM₁_nn : 0 ≤ M₁ :=
        mul_nonneg (mul_nonneg (mul_nonneg hCl hR2g) (sq_nonneg C₁))
          (mul_nonneg hCS_nn (phaseNormSq_nonneg d M h))
      have hvel : ∀ᵐ x ∂volume, Integrable (fun v ↦ (opL x v) ^ 2) volume ∧
          (∫ v, (opL x v) ^ 2) ≤ M₁ * (∫ v, (wA x v) ^ 2) + 0 * (∫ v, (wB x v) ^ 2) := by
        filter_upwards [hwA_l2.prod_right_ae] with x hwAx
        obtain ⟨hvI, hvB⟩ := hvelL hR hK hC₁ hf1_m hf1_bd x (hAm x) (hBm x) hwAx (hBw_x x)
        refine ⟨hvI, hvB.trans ?_⟩
        rw [zero_mul, add_zero]
        have h1 : C_loss * R ^ (2 * γ) * C₁ ^ 2 * (∫ v, (wA x v) ^ 2) *
              (∫ v, (phasePartialDeriv α₂ β₂ h x v) ^ 2) ≤
            C_loss * R ^ (2 * γ) * C₁ ^ 2 * (∫ v, (wA x v) ^ 2) *
              (CS * phaseNormSq d M h) := by
          gcongr; exact (hB_x x).2
        exact h1.trans_eq (by dsimp only [M₁]; ring)
      obtain ⟨hI, hB⟩ := phase_l2_lift_add_vel hmL hwA_l2 hwB_l2 hvel
      refine ⟨hI, hB.trans ?_⟩
      rw [zero_mul, add_zero]
      have hwA1 := integral_velTruncWeight_mul_sq_le_phase K (h := g) hs1
      have hpref_nn : 0 ≤ CS * C_loss * C₁ ^ 2 * R ^ (2 * γ) :=
        mul_nonneg (mul_nonneg (mul_nonneg hCS_nn hCl) (sq_nonneg C₁)) hR2g
      calc M₁ * (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (wA q.1 q.2) ^ 2)
          ≤ M₁ * velTruncPhaseNormSq d M K g := mul_le_mul_of_nonneg_left hwA1 hM₁_nn
        _ ≤ CS * C_loss * C₁ ^ 2 * R ^ (2 * γ) *
              (velTruncPhaseNormSq d M K g * phaseNormSq d M h +
                phaseNormSq d M g * velTruncPhaseNormSq d M K h) := by
            have hle : velTruncPhaseNormSq d M K g * phaseNormSq d M h ≤
                velTruncPhaseNormSq d M K g * phaseNormSq d M h +
                  phaseNormSq d M g * velTruncPhaseNormSq d M K h := le_add_of_nonneg_right hadd_nn
            calc M₁ * velTruncPhaseNormSq d M K g
                = CS * C_loss * C₁ ^ 2 * R ^ (2 * γ) *
                    (velTruncPhaseNormSq d M K g * phaseNormSq d M h) := by
                  dsimp only [M₁]; ring
              _ ≤ CS * C_loss * C₁ ^ 2 * R ^ (2 * γ) *
                    (velTruncPhaseNormSq d M K g * phaseNormSq d M h +
                      phaseNormSq d M g * velTruncPhaseNormSq d M K h) :=
                  mul_le_mul_of_nonneg_left hle hpref_nn
  have hm_diff : AEStronglyMeasurable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        opG q.1 q.2 - opL q.1 q.2) (volume.prod volume) :=
    (hmG.sub hmL).aestronglyMeasurable
  have heq_sub : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      velTruncWeight K q.2 *
        (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
          (gainShiftA d) (gainShiftB d)
          (velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) q.1 q.2 -
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
          (lossShiftA d) (lossShiftB d)
          (velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) q.1 q.2)) =
      fun q ↦ opG q.1 q.2 - opL q.1 q.2 := by
    ext q; dsimp only [opG, opL]; ring
  refine ⟨hm_diff.congr (.of_forall fun q ↦ (congrFun heq_sub q).symm), ?_, ?_⟩
  · have hMaj := (hG_bd.1.add hL_bd.1).const_mul 2
    have hle : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (velTruncWeight K q.2 *
          (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
            (gainShiftA d) (gainShiftB d)
            (velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) q.1 q.2 -
          guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
            (lossShiftA d) (lossShiftB d)
            (velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) q.1 q.2)) ^ 2 ≤
          2 * ((opG q.1 q.2) ^ 2 + (opL q.1 q.2) ^ 2) := fun q ↦ by
      rw [congrFun heq_sub q]
      nlinarith [sq_nonneg (opG q.1 q.2 + opL q.1 q.2)]
    refine hMaj.mono' ((hmG.sub hmL).pow_const 2 |>.aestronglyMeasurable.congr
      (.of_forall fun q ↦ by
        dsimp only [Function.uncurry, Pi.sub_apply]
        rw [congrFun heq_sub q])) (.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hle q
  · have hInt_sub : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (opG q.1 q.2 - opL q.1 q.2) ^ 2) (volume.prod volume) := by
      have hMaj := (hG_bd.1.add hL_bd.1).const_mul 2
      refine hMaj.mono' ((hmG.sub hmL).pow_const 2).aestronglyMeasurable (.of_forall fun q ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (opG q.1 q.2 + opL q.1 q.2)]
    have hMaj := (hG_bd.1.add hL_bd.1).const_mul 2
    have hcongr : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (velTruncWeight K q.2 *
          (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
            (gainShiftA d) (gainShiftB d)
            (velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) q.1 q.2 -
          guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
            (lossShiftA d) (lossShiftB d)
            (velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) q.1 q.2)) ^ 2) =
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (opG q.1 q.2 - opL q.1 q.2) ^ 2 :=
      integral_congr_ae (.of_forall fun q ↦ by dsimp only; rw [congrFun heq_sub q])
    have hmono := integral_mono hInt_sub hMaj fun q ↦ by
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (opG q.1 q.2 + opL q.1 q.2)]
    rw [integral_const_mul] at hmono
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add hG_bd.1 hL_bd.1, ← Measure.volume_eq_prod] at hmono
    have hsum := mul_le_mul_of_nonneg_left (add_le_add hG_bd.2 hL_bd.2) zero_le_two
    exact hcongr.trans_le ((hmono.trans hsum).trans_eq (by ring))

private structure PhaseThetaRVelParams (d : ℕ) where
  R : ℝ
  hR : 0 < R
  K : ℝ
  hK : 1 ≤ K
  g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ
  hg_sm : IsPhaseSmooth d ∞ g
  hg_fin : ∀ k : ℕ, phaseSobolevENorm k g < ⊤
  h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ
  hh_sm : IsPhaseSmooth d ∞ h
  hh_fin : ∀ k : ℕ, phaseSobolevENorm k h < ⊤

lemma exists_velTruncWeight_guoGamma_thetaR_phase_nuInv_le {d M : ℕ} (hd : 2 ≤ d)
    (hM : d + 2 ≤ M) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (α β : Fin d → ℕ) (hαβ : ∑ i, α i + ∑ i, β i ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {R : ℝ}, 0 < R →
      ∀ {K : ℝ}, 1 ≤ K →
      ∀ {g h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsPhaseSmooth d ∞ g → (∀ k : ℕ, phaseSobolevENorm k g < ⊤) →
        IsPhaseSmooth d ∞ h → (∀ k : ℕ, phaseSobolevENorm k h < ⊤) →
        Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (guoCollisionFreq d γ b q.2)⁻¹ *
            (velTruncWeight K q.2 * phasePartialDeriv α β (fun y w ↦
              guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) q.1 q.2) ^ 2)
          (volume.prod volume) ∧
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b q.2)⁻¹ *
            (velTruncWeight K q.2 * phasePartialDeriv α β (fun y w ↦
              guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) q.1 q.2) ^ 2) ≤
          C * R ^ (2 * γ) *
            (velTruncPhaseNormSq d M K g * phaseNormSq d M h +
              phaseNormSq d M g * velTruncPhaseNormSq d M K h) := by
  obtain ⟨Cg, hCg_nn, hvelG⟩ :=
    velTruncWeight_guoGammaPhaseShiftOp_gain_l2_le hd hγ₀ hγ₁ hb
  obtain ⟨Cl, hCl_nn, hvelL⟩ := velTruncWeight_guoGammaPhaseShiftOp_loss_l2_le hd hγ₀ hb
  obtain ⟨Cν, hCν_pos, hCν⟩ := phase_nuInv_sq_le_of_l2 hd hγ₀ hγ₁ hb
  obtain ⟨C0, hC0_nn, hC0_bd⟩ := (hasQMDecay_sqrt_standardMaxwellian d).2 0
  have htop_symm : ∀ (α₁ β₁ α₂ β₂ : Fin d → ℕ),
      ∑ i, α₁ i + ∑ i, β₁ i ≤ M → ∑ i, α₂ i + ∑ i, β₂ i ≤ M →
      (d / 2 + 1 + ∑ i, α₁ i + ∑ i, β₁ i ≤ M ∨
        d / 2 + 1 + ∑ i, α₂ i + ∑ i, β₂ i ≤ M) →
      ∃ Kt : ℝ, 0 ≤ Kt ∧
        ∀ {R K : ℝ}, 0 < R → 1 ≤ K →
        ∀ {g h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          IsPhaseSmooth d ∞ g → (∀ k : ℕ, phaseSobolevENorm k g < ⊤) →
          IsPhaseSmooth d ∞ h → (∀ k : ℕ, phaseSobolevENorm k h < ⊤) →
          AEStronglyMeasurable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            velTruncWeight K q.2 * guoGammaWith d γ b (thetaR γ R)
              (phasePartialDeriv α₁ β₁ g q.1) (phasePartialDeriv α₂ β₂ h q.1) q.2)
            (volume.prod volume) ∧
          Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (velTruncWeight K q.2 * guoGammaWith d γ b (thetaR γ R)
              (phasePartialDeriv α₁ β₁ g q.1) (phasePartialDeriv α₂ β₂ h q.1) q.2) ^ 2)
            (volume.prod volume) ∧
          (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (velTruncWeight K q.2 * guoGammaWith d γ b (thetaR γ R)
              (phasePartialDeriv α₁ β₁ g q.1)
                (phasePartialDeriv α₂ β₂ h q.1) q.2) ^ 2) ≤
            Kt * R ^ (2 * γ) *
              (velTruncPhaseNormSq d M K g * phaseNormSq d M h +
                phaseNormSq d M g * velTruncPhaseNormSq d M K h) := by
    intro α₁ β₁ α₂ β₂ hs1 hs2 hsob
    let Kbase : ℝ := 2 * max (torusSobolevConst d) 1 * (Cg + Cl) * C0 ^ 2
    refine ⟨Kbase, by positivity, fun {R K} hR hK {g h} hg_sm hg_fin hh_sm hh_fin ↦ ?_⟩
    have hA_bdd : HasPhaseBoundedDerivs d 0 (phasePartialDeriv α₁ β₁ g) :=
      (hasPhaseBoundedDerivs_of_infty hg_sm hg_fin _).phasePartialDeriv_bdd α₁ β₁
    have hB_bdd : HasPhaseBoundedDerivs d 0 (phasePartialDeriv α₂ β₂ h) :=
      (hasPhaseBoundedDerivs_of_infty hh_sm hh_fin _).phasePartialDeriv_bdd α₂ β₂
    have hth_bd : ∀ w, |thetaR (d := d) γ R w| ≤ (1 : ℝ) := fun w ↦ by
      rw [abs_of_nonneg (thetaR_nonneg γ R w)]; exact thetaR_le_one hγ₀ R w
    have hD1 := single_deriv_phaseShift_velTrunc_diff_l2 (M := M) hd hγ₀ hγ₁ hb
      Cg hCg_nn (fun {R K} hR hK ↦ hvelG hR hK) Cl hCl_nn
      (fun {R K} hR hK ↦ hvelL hR hK) 0 hC0_nn hC0_bd hR hK
      hg_sm hg_fin hh_sm hh_fin hs1 hs2 hsob
    have hsob_sw : d / 2 + 1 + ∑ i, α₂ i + ∑ i, β₂ i ≤ M ∨
        d / 2 + 1 + ∑ i, α₁ i + ∑ i, β₁ i ≤ M := hsob.symm
    have hD2 := single_deriv_phaseShift_velTrunc_diff_l2 (M := M) hd hγ₀ hγ₁ hb
      Cg hCg_nn (fun {R K} hR hK ↦ hvelG hR hK) Cl hCl_nn
      (fun {R K} hR hK ↦ hvelL hR hK) 0 hC0_nn hC0_bd hR hK
      hh_sm hh_fin hg_sm hg_fin hs2 hs1 hsob_sw
    have heq_pt : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        velTruncWeight K q.2 * guoGammaWith d γ b (thetaR γ R)
          (phasePartialDeriv α₁ β₁ g q.1) (phasePartialDeriv α₂ β₂ h q.1) q.2 =
        (1 / 2 : ℝ) *
          (velTruncWeight K q.2 *
            (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
              (gainShiftA d) (gainShiftB d)
              (velOnlyMultiDeriv (0 : Fin d → ℕ)
                (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) q.1 q.2 -
            guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
              (lossShiftA d) (lossShiftB d)
              (velOnlyMultiDeriv (0 : Fin d → ℕ)
                (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) q.1 q.2) +
          velTruncWeight K q.2 *
            (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
              (gainShiftA d) (gainShiftB d)
              (velOnlyMultiDeriv (0 : Fin d → ℕ)
                (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (phasePartialDeriv α₂ β₂ h) (phasePartialDeriv α₁ β₁ g) q.1 q.2 -
            guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
              (lossShiftA d) (lossShiftB d)
              (velOnlyMultiDeriv (0 : Fin d → ℕ)
                (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (phasePartialDeriv α₂ β₂ h) (phasePartialDeriv α₁ β₁ g) q.1 q.2)) := by
      intro q
      rw [guoGammaWith_def,
        guoGammaRawWith_eq_phaseShift hd hγ₀ hγ₁ hb (measurable_thetaR γ R) hth_bd
          hA_bdd hB_bdd q.1 q.2,
        guoGammaRawWith_eq_phaseShift hd hγ₀ hγ₁ hb (measurable_thetaR γ R) hth_bd
          hB_bdd hA_bdd q.1 q.2,
        velOnlyMultiDeriv_zero]
      ring
    have hm_rhs := ((hD1.1.add hD2.1).const_mul (1 / 2 : ℝ)).congr
      (.of_forall fun q ↦ (heq_pt q).symm)
    have hMaj := (hD1.2.1.add hD2.2.1).const_mul (1 / 2 : ℝ)
    have hle : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (velTruncWeight K q.2 * guoGammaWith d γ b (thetaR γ R)
          (phasePartialDeriv α₁ β₁ g q.1) (phasePartialDeriv α₂ β₂ h q.1) q.2) ^ 2 ≤
        (1 / 2 : ℝ) *
          ((velTruncWeight K q.2 *
            (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
              (gainShiftA d) (gainShiftB d)
              (velOnlyMultiDeriv (0 : Fin d → ℕ)
                (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) q.1 q.2 -
            guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
              (lossShiftA d) (lossShiftB d)
              (velOnlyMultiDeriv (0 : Fin d → ℕ)
                (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) q.1 q.2)) ^ 2 +
          (velTruncWeight K q.2 *
            (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
              (gainShiftA d) (gainShiftB d)
              (velOnlyMultiDeriv (0 : Fin d → ℕ)
                (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (phasePartialDeriv α₂ β₂ h) (phasePartialDeriv α₁ β₁ g) q.1 q.2 -
            guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
              (lossShiftA d) (lossShiftB d)
              (velOnlyMultiDeriv (0 : Fin d → ℕ)
                (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (phasePartialDeriv α₂ β₂ h)
                (phasePartialDeriv α₁ β₁ g) q.1 q.2)) ^ 2) := fun q ↦ by
      rw [heq_pt q]
      nlinarith [sq_nonneg (velTruncWeight K q.2 *
        (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
          (gainShiftA d) (gainShiftB d)
          (velOnlyMultiDeriv (0 : Fin d → ℕ) (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) q.1 q.2 -
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
          (lossShiftA d) (lossShiftB d)
          (velOnlyMultiDeriv (0 : Fin d → ℕ) (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) q.1 q.2) -
        velTruncWeight K q.2 *
        (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
          (gainShiftA d) (gainShiftB d)
          (velOnlyMultiDeriv (0 : Fin d → ℕ) (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv α₂ β₂ h) (phasePartialDeriv α₁ β₁ g) q.1 q.2 -
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
          (lossShiftA d) (lossShiftB d)
          (velOnlyMultiDeriv (0 : Fin d → ℕ) (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv α₂ β₂ h) (phasePartialDeriv α₁ β₁ g) q.1 q.2))]
    have hInt : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (velTruncWeight K q.2 * guoGammaWith d γ b (thetaR γ R)
          (phasePartialDeriv α₁ β₁ g q.1) (phasePartialDeriv α₂ β₂ h q.1) q.2) ^ 2)
        (volume.prod volume) :=
      hMaj.mono' (hm_rhs.pow 2) (.of_forall fun q ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle q)
    refine ⟨hm_rhs, hInt, ?_⟩
    have hD1b := hD1.2.2
    have hD2b := hD2.2.2
    dsimp only at hD1b hD2b
    have hsum_le : (1 / 2 : ℝ) *
        ((∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), _) +
          (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), _)) ≤
        Kbase * R ^ (2 * γ) *
          (velTruncPhaseNormSq d M K g * phaseNormSq d M h +
            phaseNormSq d M g * velTruncPhaseNormSq d M K h) :=
      (mul_le_mul_of_nonneg_left (add_le_add hD1b hD2b)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by dsimp only [Kbase]; ring)
    have hmono := integral_mono hInt hMaj hle
    rw [integral_const_mul] at hmono
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add hD1.2.1 hD2.2.1, ← Measure.volume_eq_prod] at hmono
    exact hmono.trans hsum_le
  by_cases hm0 : ∑ i, α i + ∑ i, β i = 0
  · have hα0 : α = 0 := by
      ext i; exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ i, α i = 0)) i (Finset.mem_univ i)
    have hβ0 : β = 0 := by
      ext i; exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ i, β i = 0)) i (Finset.mem_univ i)
    subst hα0; subst hβ0
    obtain ⟨K0, hK0_nn, htop0⟩ :=
      htop_symm 0 0 0 0 (by simp) (by simp) (Or.inl (by simp; omega))
    refine ⟨Cν * K0, mul_nonneg hCν_pos.le hK0_nn,
      fun {R} hR {K} hK {g h} hgs hgf hhs hhf ↦ ?_⟩
    obtain ⟨_, hI0, hB0⟩ := htop0 hR hK hgs hgf hhs hhf
    have heq : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (velTruncWeight K q.2 * phasePartialDeriv 0 0 (fun y w ↦
          guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) q.1 q.2) ^ 2) =
        fun q ↦ (velTruncWeight K q.2 * guoGammaWith d γ b (thetaR γ R)
          (phasePartialDeriv 0 0 g q.1) (phasePartialDeriv 0 0 h q.1) q.2) ^ 2 := by
      ext q; simp only [phasePartialDeriv_zero_zero]
    have hI0' : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (velTruncWeight K q.2 * phasePartialDeriv 0 0 (fun y w ↦
          guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) q.1 q.2) ^ 2)
        (volume.prod volume) := by
      rw [heq]; exact hI0
    obtain ⟨hInt, hBd⟩ := hCν (F := fun x v ↦
      velTruncWeight K v * phasePartialDeriv 0 0 (fun y w ↦
        guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) x v) hI0'
    rw [heq] at hBd
    refine ⟨hInt, hBd.trans ?_⟩
    exact (mul_le_mul_of_nonneg_left hB0 hCν_pos.le).trans_eq (by ring)
  · have hm_pos : 1 ≤ ∑ i, α i + ∑ i, β i := Nat.pos_of_ne_zero hm0
    obtain ⟨L, hL_prop, hL_eq⟩ := exists_phasePartialDeriv_guoGammaWith α β hm_pos
    let P := PhaseThetaRVelParams d
    let Rp : P → ℝ := fun p ↦ p.R ^ (2 * γ) *
      (velTruncPhaseNormSq d M p.K p.g * phaseNormSq d M p.h +
        phaseNormSq d M p.g * velTruncPhaseNormSq d M p.K p.h)
    have hRp_nn : ∀ p : P, 0 ≤ Rp p := fun p ↦
      mul_nonneg (Real.rpow_nonneg p.hR.le _)
        (add_nonneg (mul_nonneg (velTruncPhaseNormSq_nonneg d M p.K p.g)
          (phaseNormSq_nonneg d M p.h))
          (mul_nonneg (phaseNormSq_nonneg d M p.g)
            (velTruncPhaseNormSq_nonneg d M p.K p.h)))
    let fL : P → ((Fin d → ℕ) ×
        ((Fin d → ℕ) × (Fin d → ℕ)) × ((Fin d → ℕ) × (Fin d → ℕ))) →
        (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun p t q ↦ velTruncWeight p.K q.2 *
        (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ p.R)
          (gainShiftA d) (gainShiftB d)
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv t.2.1.1 t.2.1.2 p.g)
          (phasePartialDeriv t.2.2.1 t.2.2.2 p.h) q.1 q.2 -
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ p.R)
          (lossShiftA d) (lossShiftB d)
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv t.2.1.1 t.2.1.2 p.g)
          (phasePartialDeriv t.2.2.1 t.2.2.2 p.h) q.1 q.2)
    let fR : P → ((Fin d → ℕ) ×
        ((Fin d → ℕ) × (Fin d → ℕ)) × ((Fin d → ℕ) × (Fin d → ℕ))) →
        (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun p t q ↦ velTruncWeight p.K q.2 *
        (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ p.R)
          (gainShiftA d) (gainShiftB d)
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv t.2.1.1 t.2.1.2 p.h)
          (phasePartialDeriv t.2.2.1 t.2.2.2 p.g) q.1 q.2 -
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ p.R)
          (lossShiftA d) (lossShiftB d)
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv t.2.1.1 t.2.1.2 p.h)
          (phasePartialDeriv t.2.2.1 t.2.2.2 p.g) q.1 q.2)
    let H : ((Fin d → ℕ) ×
        ((Fin d → ℕ) × (Fin d → ℕ)) ×
        ((Fin d → ℕ) × (Fin d → ℕ))) → P → Prop :=
      fun _ _ ↦ True
    have hL_bd : ∀ t ∈ L, ∃ Kt : ℝ, 0 ≤ Kt ∧ ∀ p : P, H t p →
        AEStronglyMeasurable (fL p t) (volume.prod volume) ∧
        Integrable (fun q ↦ (fL p t q) ^ 2) (volume.prod volume) ∧
        (∫ q, (fL p t q) ^ 2) ≤ Kt * Rp p := by
      intro t ht
      obtain ⟨ht_a, ht_b, ht1, ht2⟩ := hL_prop t ht
      have hsum_a : ∑ i, t.2.1.1 i + ∑ i, t.2.2.1 i = ∑ i, α i := by
        rw [← Finset.sum_add_distrib]
        exact congrArg (Finset.sum Finset.univ) ht_a
      have hsum_b : ∑ i, t.1 i + ∑ i, t.2.1.2 i + ∑ i, t.2.2.2 i = ∑ i, β i := by
        simp only [← Finset.sum_add_distrib]
        exact congrArg (Finset.sum Finset.univ) ht_b
      obtain ⟨Ct, hCt_nn, hCt⟩ := (hasQMDecay_sqrt_standardMaxwellian d).2 t.1
      refine ⟨2 * max (torusSobolevConst d) 1 * (Cg + Cl) * Ct ^ 2, by positivity,
        fun p _ ↦ ?_⟩
      have hsob : d / 2 + 1 + ∑ i, t.2.1.1 i + ∑ i, t.2.1.2 i ≤ M ∨
          d / 2 + 1 + ∑ i, t.2.2.1 i + ∑ i, t.2.2.2 i ≤ M := by
        rcases le_or_gt (∑ i, t.2.1.1 i + ∑ i, t.2.1.2 i)
            (∑ i, t.2.2.1 i + ∑ i, t.2.2.2 i) with hle | hgt
        · left; omega
        · right; omega
      have hD := single_deriv_phaseShift_velTrunc_diff_l2 (M := M) hd hγ₀ hγ₁ hb
        Cg hCg_nn (fun {R K} hR hK ↦ hvelG hR hK) Cl hCl_nn
        (fun {R K} hR hK ↦ hvelL hR hK) t.1 hCt_nn hCt p.hR p.hK
        p.hg_sm p.hg_fin p.hh_sm p.hh_fin (α₁ := t.2.1.1) (β₁ := t.2.1.2)
        (α₂ := t.2.2.1) (β₂ := t.2.2.2) (by omega) (by omega) hsob
      refine ⟨hD.1, hD.2.1, hD.2.2.trans_eq ?_⟩
      dsimp only [Rp]; ring
    have hR_bd : ∀ t ∈ L, ∃ Kt : ℝ, 0 ≤ Kt ∧ ∀ p : P, H t p →
        AEStronglyMeasurable (fR p t) (volume.prod volume) ∧
        Integrable (fun q ↦ (fR p t q) ^ 2) (volume.prod volume) ∧
        (∫ q, (fR p t q) ^ 2) ≤ Kt * Rp p := by
      intro t ht
      obtain ⟨ht_a, ht_b, ht1, ht2⟩ := hL_prop t ht
      have hsum_a : ∑ i, t.2.1.1 i + ∑ i, t.2.2.1 i = ∑ i, α i := by
        rw [← Finset.sum_add_distrib]
        exact congrArg (Finset.sum Finset.univ) ht_a
      have hsum_b : ∑ i, t.1 i + ∑ i, t.2.1.2 i + ∑ i, t.2.2.2 i = ∑ i, β i := by
        simp only [← Finset.sum_add_distrib]
        exact congrArg (Finset.sum Finset.univ) ht_b
      obtain ⟨Ct, hCt_nn, hCt⟩ := (hasQMDecay_sqrt_standardMaxwellian d).2 t.1
      refine ⟨2 * max (torusSobolevConst d) 1 * (Cg + Cl) * Ct ^ 2, by positivity,
        fun p _ ↦ ?_⟩
      have hsob : d / 2 + 1 + ∑ i, t.2.1.1 i + ∑ i, t.2.1.2 i ≤ M ∨
          d / 2 + 1 + ∑ i, t.2.2.1 i + ∑ i, t.2.2.2 i ≤ M := by
        rcases le_or_gt (∑ i, t.2.1.1 i + ∑ i, t.2.1.2 i)
            (∑ i, t.2.2.1 i + ∑ i, t.2.2.2 i) with hle | hgt
        · left; omega
        · right; omega
      have hD := single_deriv_phaseShift_velTrunc_diff_l2 (M := M) hd hγ₀ hγ₁ hb
        Cg hCg_nn (fun {R K} hR hK ↦ hvelG hR hK) Cl hCl_nn
        (fun {R K} hR hK ↦ hvelL hR hK) t.1 hCt_nn hCt p.hR p.hK
        p.hh_sm p.hh_fin p.hg_sm p.hg_fin (α₁ := t.2.1.1) (β₁ := t.2.1.2)
        (α₂ := t.2.2.1) (β₂ := t.2.2.2) (by omega) (by omega) hsob
      refine ⟨hD.1, hD.2.1, hD.2.2.trans_eq ?_⟩
      dsimp only [Rp]; ring
    obtain ⟨KL, hKL_nn, hKL⟩ := list_forall_sq_sum_vel H fL Rp hRp_nn L hL_bd
    obtain ⟨KR, hKR_nn, hKR⟩ := list_forall_sq_sum_vel H fR Rp hRp_nn L hR_bd
    obtain ⟨Ka, hKa_nn, htop_a⟩ := htop_symm α β 0 0 hαβ (by simp) (Or.inr (by simp; omega))
    obtain ⟨Kb, hKb_nn, htop_b⟩ := htop_symm 0 0 α β (by simp) hαβ (Or.inl (by simp; omega))
    let Ktot : ℝ := 4 * (Ka + Kb + (1 / 2 : ℝ) * (KL + KR))
    refine ⟨Cν * Ktot, by positivity, fun {R} hR {K} hK {g h} hgs hgf hhs hhf ↦ ?_⟩
    let p : P := ⟨R, hR, K, hK, g, hgs, hgf, h, hhs, hhf⟩
    obtain ⟨hm_a, hI_a, hB_a⟩ := htop_a hR hK hgs hgf hhs hhf
    obtain ⟨hm_b, hI_b, hB_b⟩ := htop_b hR hK hgs hgf hhs hhf
    obtain ⟨hm_L, hI_L, hB_L⟩ := hKL p (fun _ _ ↦ trivial)
    obtain ⟨hm_R, hI_R, hB_R⟩ := hKR p (fun _ _ ↦ trivial)
    have hth_bd : ∀ w, |thetaR (d := d) γ R w| ≤ (1 : ℝ) := fun w ↦ by
      rw [abs_of_nonneg (thetaR_nonneg γ R w)]; exact thetaR_le_one hγ₀ R w
    have hgb := hasPhaseBoundedDerivs_of_infty hgs hgf (2 * (∑ i, α i + ∑ i, β i + 1))
    have hhb := hasPhaseBoundedDerivs_of_infty hhs hhf (2 * (∑ i, α i + ∑ i, β i + 1))
    let ta : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
      velTruncWeight K q.2 * guoGammaWith d γ b (thetaR γ R)
        (phasePartialDeriv α β g q.1) (phasePartialDeriv 0 0 h q.1) q.2
    let tb : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
      velTruncWeight K q.2 * guoGammaWith d γ b (thetaR γ R)
        (phasePartialDeriv 0 0 g q.1) (phasePartialDeriv α β h q.1) q.2
    let tL : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
      (L.map fun t ↦ fL p t q).sum
    let tR : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
      (L.map fun t ↦ fR p t q).sum
    have hsplit_eq : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        velTruncWeight K q.2 * phasePartialDeriv α β (fun y w ↦
          guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) q.1 q.2 =
        ta q + tb q + (1 / 2 : ℝ) * (tL q + tR q) := by
      intro q
      dsimp only [ta, tb, tL, tR]
      rw [hL_eq hd hγ₀ hγ₁ hb (measurable_thetaR γ R) hth_bd hgb hhb q.1 q.2]
      simp only [phasePartialDeriv_zero_zero, fL, fR, List.sum_map_mul_left]
      ring
    have hm_tot : AEStronglyMeasurable
        (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          velTruncWeight K q.2 * phasePartialDeriv α β (fun y w ↦
            guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) q.1 q.2)
        (volume.prod volume) :=
      ((hm_a.add hm_b).add ((hm_L.add hm_R).const_mul (1 / 2 : ℝ))).congr
        (.of_forall fun q ↦ (hsplit_eq q).symm)
    have hMaj : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        4 * ((ta q) ^ 2 + (tb q) ^ 2 + (1 / 2 : ℝ) * ((tL q) ^ 2 + (tR q) ^ 2)))
        (volume.prod volume) :=
      ((hI_a.add hI_b).add ((hI_L.add hI_R).const_mul (1 / 2 : ℝ))).const_mul 4
    have hle : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (velTruncWeight K q.2 * phasePartialDeriv α β (fun y w ↦
          guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) q.1 q.2) ^ 2 ≤
        4 * ((ta q) ^ 2 + (tb q) ^ 2 + (1 / 2 : ℝ) * ((tL q) ^ 2 + (tR q) ^ 2)) :=
      fun q ↦ by
        rw [hsplit_eq q]
        have h1 : (ta q + tb q + (1 / 2 : ℝ) * (tL q + tR q)) ^ 2 ≤
            2 * (ta q + tb q) ^ 2 + 2 * ((1 / 2 : ℝ) * (tL q + tR q)) ^ 2 := by
          nlinarith [sq_nonneg ((ta q + tb q) - (1 / 2 : ℝ) * (tL q + tR q))]
        have h2 : (ta q + tb q) ^ 2 ≤ 2 * ((ta q) ^ 2 + (tb q) ^ 2) := by
          nlinarith [sq_nonneg (ta q - tb q)]
        have h3 : (tL q + tR q) ^ 2 ≤ 2 * ((tL q) ^ 2 + (tR q) ^ 2) := by
          nlinarith [sq_nonneg (tL q - tR q)]
        nlinarith
    have hL2_int : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (velTruncWeight K q.2 * phasePartialDeriv α β (fun y w ↦
          guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) q.1 q.2) ^ 2)
        (volume.prod volume) :=
      hMaj.mono' (hm_tot.pow 2) (.of_forall fun q ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle q)
    have hL2_mono := integral_mono hL2_int hMaj hle
    have hI_a' : Integrable (fun q ↦ (ta q) ^ 2) := hI_a
    have hI_b' : Integrable (fun q ↦ (tb q) ^ 2) := hI_b
    have hI_L' : Integrable (fun q ↦ (tL q) ^ 2) := hI_L
    have hI_R' : Integrable (fun q ↦ (tR q) ^ 2) := hI_R
    have hMaj_eq : (∫ q, 4 * ((ta q) ^ 2 + (tb q) ^ 2 +
        (1 / 2 : ℝ) * ((tL q) ^ 2 + (tR q) ^ 2))) =
        4 * (((∫ q, (ta q) ^ 2) + (∫ q, (tb q) ^ 2)) +
          (1 / 2 : ℝ) * ((∫ q, (tL q) ^ 2) + (∫ q, (tR q) ^ 2))) := by
      rw [integral_const_mul]
      congr 1
      have h1 := integral_add (hI_a'.add hI_b') ((hI_L'.add hI_R').const_mul (1 / 2 : ℝ))
      dsimp only [Pi.add_apply] at h1
      have h2 := integral_add hI_a' hI_b'
      have h3 : (∫ q, (1 / 2 : ℝ) * ((tL q) ^ 2 + (tR q) ^ 2)) =
          (1 / 2 : ℝ) * ((∫ q, (tL q) ^ 2) + (∫ q, (tR q) ^ 2)) := by
        rw [integral_const_mul, integral_add hI_L' hI_R']
      exact h1.trans (by rw [h2, h3])
    have hB_a' : (∫ q, (ta q) ^ 2) ≤ Ka * Rp p :=
      hB_a.trans_eq (by dsimp only [Rp, p]; ring)
    have hB_b' : (∫ q, (tb q) ^ 2) ≤ Kb * Rp p :=
      hB_b.trans_eq (by dsimp only [Rp, p]; ring)
    have hB_L' : (∫ q, (tL q) ^ 2) ≤ KL * Rp p := hB_L
    have hB_R' : (∫ q, (tR q) ^ 2) ≤ KR * Rp p := hB_R
    have hL2_bd : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (velTruncWeight K q.2 * phasePartialDeriv α β (fun y w ↦
          guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) q.1 q.2) ^ 2) ≤
        Ktot * Rp p := by
      have h1 : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (velTruncWeight K q.2 * phasePartialDeriv α β (fun y w ↦
            guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) q.1 q.2) ^ 2) ≤
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            4 * ((ta q) ^ 2 + (tb q) ^ 2 + (1 / 2 : ℝ) * ((tL q) ^ 2 + (tR q) ^ 2)) :=
        hL2_mono
      have h2 : 4 * (((∫ q, (ta q) ^ 2) + (∫ q, (tb q) ^ 2)) +
          (1 / 2 : ℝ) * ((∫ q, (tL q) ^ 2) + (∫ q, (tR q) ^ 2))) ≤ Ktot * Rp p := by
        dsimp only [Ktot]
        linarith [hB_a', hB_b', hB_L', hB_R']
      exact h1.trans (hMaj_eq.trans_le h2)
    obtain ⟨hInt, hBd⟩ := hCν (F := fun x v ↦
      velTruncWeight K v * phasePartialDeriv α β (fun y w ↦
        guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) x v) hL2_int
    refine ⟨hInt, hBd.trans ?_⟩
    have hCmul := mul_le_mul_of_nonneg_left hL2_bd hCν_pos.le
    refine hCmul.trans_eq ?_
    dsimp only [Rp, p]; ring
end VelPhaseGamma

end MeasureTheory
