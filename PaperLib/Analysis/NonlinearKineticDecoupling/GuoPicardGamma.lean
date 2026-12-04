/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoPicardOp

/-!
# Nonlinear $\Gamma^{\theta_R}$ Bounds in Weighted Phase-Space Norms

Establishes $H^N$ ($N \ge d + 2$) and tame $H^m$ ($m \ge N+1$) weighted $\nu^{-1} L^2$ bounds
for $\Gamma^{\theta_R}$.
-/

@[expose] public section

open MeasureTheory Filter Real Set
open scoped ENNReal ContDiff RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section PicardGammaHNBounds

variable {d : ℕ}

private lemma guoCollisionFreq_pos_gamma (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (v : EuclideanSpace ℝ (Fin d)) :
    0 < guoCollisionFreq d γ b v := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have h1 : (1 : ℝ) ≤ (1 + ‖v‖) ^ γ :=
    Real.one_le_rpow (by linarith [norm_nonneg v]) hγ₀
  exact lt_of_lt_of_le (by nlinarith) (hbd v).1

private structure PhaseThetaRHNParams (d : ℕ) where
  R : ℝ
  hR : 0 < R
  g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ
  hg_sm : IsPhaseSmooth d ∞ g
  hg_fin : ∀ k : ℕ, phaseSobolevENorm k g < ⊤
  h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ
  hh_sm : IsPhaseSmooth d ∞ h
  hh_fin : ∀ k : ℕ, phaseSobolevENorm k h < ⊤

private lemma phasePartialDeriv_guoGamma_thetaR_HN_single {N : ℕ} (hd : 2 ≤ d)
    (hN : d + 2 ≤ N) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (α β : Fin d → ℕ) (hαβ : ∑ i, α i + ∑ i, β i ≤ N) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {R : ℝ}, 0 < R →
        ∀ {g h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          IsPhaseSmooth d ∞ g → (∀ k : ℕ, phaseSobolevENorm k g < ⊤) →
          IsPhaseSmooth d ∞ h → (∀ k : ℕ, phaseSobolevENorm k h < ⊤) →
          Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (phasePartialDeriv α β (fun y w ↦
              guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) q.1 q.2) ^ 2)
            (volume.prod volume) ∧
          (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (phasePartialDeriv α β (fun y w ↦
              guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) q.1 q.2) ^ 2) ≤
            K * R ^ (2 * γ) * phaseNormSq d N g * phaseNormSq d N h := by
  obtain ⟨Kg, hKg_nn, hvelG⟩ := exists_vel_guoGamma_thetaR_l2_const hd hγ₀ hb
  obtain ⟨K1, hK1_nn, hvel1⟩ := exists_vel_gain_thetaR_l2_const hd hγ₀ hb
  obtain ⟨K2, hK2_nn, hvel2⟩ := exists_vel_loss_thetaR_l2_const hd hγ₀ hb
  have hd_half : 2 * (d / 2 + 1) ≤ N := by omega
  by_cases hm0 : ∑ i, α i + ∑ i, β i = 0
  · have hα0 : α = 0 := by
      ext i; exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ i, α i = 0)) i (Finset.mem_univ i)
    have hβ0 : β = 0 := by
      ext i; exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ i, β i = 0)) i (Finset.mem_univ i)
    subst hα0; subst hβ0
    refine ⟨max (torusSobolevConst d) 1 * Kg,
      mul_nonneg (le_trans zero_le_one (le_max_right _ _)) hKg_nn,
      fun {R} hR {g h} hg_sm hg_fin hh_sm hh_fin ↦ ?_⟩
    have heq : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv 0 0 (fun y w ↦
          guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) q.1 q.2) ^ 2) =
        fun q ↦ (guoGammaWith d γ b (thetaR γ R)
          (phasePartialDeriv 0 0 g q.1) (phasePartialDeriv 0 0 h q.1) q.2) ^ 2 := by
      ext q; simp only [phasePartialDeriv_zero_zero]
    rw [heq]
    exact single_deriv_guoGamma_thetaR_l2_tame (m₁ := N) (m₂ := N)
      hd hγ₀ hγ₁ hb Kg hKg_nn
      (fun {_} hR' {_ _} hAm hBm hAl2 hBl2 ↦ hvelG hR' hAm hBm hAl2 hBl2)
      hR hg_sm hg_fin hh_sm hh_fin (α₁ := 0) (β₁ := 0) (α₂ := 0) (β₂ := 0)
      (by simp) (by simp) (Or.inr (by simp; omega))
  · have hm_pos : 1 ≤ ∑ i, α i + ∑ i, β i := Nat.pos_of_ne_zero hm0
    obtain ⟨L, hL_prop, hL_eq⟩ := exists_phasePartialDeriv_guoGammaWith α β hm_pos
    let P := PhaseThetaRHNParams d
    let Rp : P → ℝ := fun p ↦ p.R ^ (2 * γ) * phaseNormSq d N p.g * phaseNormSq d N p.h
    have hRp_nn : ∀ p : P, 0 ≤ Rp p := fun p ↦ mul_nonneg
      (mul_nonneg (Real.rpow_nonneg p.hR.le _) (phaseNormSq_nonneg d N p.g))
      (phaseNormSq_nonneg d N p.h)
    let fL : P → ((Fin d → ℕ) ×
        ((Fin d → ℕ) × (Fin d → ℕ)) × ((Fin d → ℕ) × (Fin d → ℕ))) →
        (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun p t q ↦
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ p.R) (gainShiftA d) (gainShiftB d)
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv t.2.1.1 t.2.1.2 p.g)
          (phasePartialDeriv t.2.2.1 t.2.2.2 p.h) q.1 q.2 -
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ p.R) (lossShiftA d) (lossShiftB d)
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv t.2.1.1 t.2.1.2 p.g)
          (phasePartialDeriv t.2.2.1 t.2.2.2 p.h) q.1 q.2
    let fR : P → ((Fin d → ℕ) ×
        ((Fin d → ℕ) × (Fin d → ℕ)) × ((Fin d → ℕ) × (Fin d → ℕ))) →
        (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun p t q ↦ fL ⟨p.R, p.hR, p.h, p.hh_sm, p.hh_fin, p.g, p.hg_sm, p.hg_fin⟩ t q
    have hL_term : ∀ t ∈ L, ∃ Kt : ℝ, 0 ≤ Kt ∧ ∀ p : P, True →
        AEStronglyMeasurable (fL p t) (volume.prod volume) ∧
        Integrable (fun q ↦ (fL p t q) ^ 2) (volume.prod volume) ∧
        (∫ q, (fL p t q) ^ 2) ≤ Kt * Rp p := by
      intro t ht
      rcases hL_prop t ht with ⟨ht1, ht2, _, _⟩
      have hsum12 : (∑ i, t.2.1.1 i + ∑ i, t.2.1.2 i) +
          (∑ i, t.2.2.1 i + ∑ i, t.2.2.2 i) ≤ N := by
        have ha : ∑ i, t.2.1.1 i + ∑ i, t.2.2.1 i = ∑ i, α i := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ congrFun ht1 i
        have hb' : ∑ i, t.2.1.2 i + ∑ i, t.2.2.2 i ≤ ∑ i, β i := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun i _ ↦ by
            have := congrFun ht2 i; dsimp at this ⊢; omega
        omega
      have hs1 : ∑ i, t.2.1.1 i + ∑ i, t.2.1.2 i ≤ N := by omega
      have hs2 : ∑ i, t.2.2.1 i + ∑ i, t.2.2.2 i ≤ N := by omega
      have hsob : d / 2 + 1 + ∑ i, t.2.1.1 i + ∑ i, t.2.1.2 i ≤ N ∨
          d / 2 + 1 + ∑ i, t.2.2.1 i + ∑ i, t.2.2.2 i ≤ N := by omega
      have hf1_qm := (hasQMDecay_sqrt_standardMaxwellian d).velOnlyMultiDeriv t.1
      obtain ⟨C₁, _, hC₁⟩ := hf1_qm.2 0
      have hf1_bd : ∀ w,
          |velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)) w| ≤
            C₁ * qM d w :=
        fun w ↦ by simpa [velOnlyMultiDeriv_zero] using hC₁ w
      refine ⟨2 * max (torusSobolevConst d) 1 * (K1 + K2) * (max C₁ 0) ^ 2,
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (le_trans zero_le_one (le_max_right _ _))) (add_nonneg hK1_nn hK2_nn)) (sq_nonneg _),
        fun p _ ↦ ?_⟩
      obtain ⟨hAem, hI, hB⟩ := single_deriv_phaseShift_diff_thetaR_l2_tame (m₁ := N)
        (m₂ := N) hd hγ₀ hγ₁ hb
        K1 hK1_nn (fun {_} hR' {_} h1 {_} h2 {_ _} x hAm hBm hAl2 hBl2 ↦
          hvel1 hR' h1 h2 x hAm hBm hAl2 hBl2)
        K2 hK2_nn (fun {_} hR' {_} h1 {_} h2 {_ _} x hAm hBm hAl2 hBl2 ↦
          hvel2 hR' h1 h2 x hAm hBm hAl2 hBl2)
        t.1 hf1_bd p.hR p.hg_sm p.hg_fin p.hh_sm p.hh_fin hs1 hs2 hsob
      exact ⟨hAem, hI, hB.trans_eq (by dsimp only [Rp]; ring)⟩
    have hR_term : ∀ t ∈ L, ∃ Kt : ℝ, 0 ≤ Kt ∧ ∀ p : P, True →
        AEStronglyMeasurable (fR p t) (volume.prod volume) ∧
        Integrable (fun q ↦ (fR p t q) ^ 2) (volume.prod volume) ∧
        (∫ q, (fR p t q) ^ 2) ≤ Kt * Rp p := by
      intro t ht
      obtain ⟨Kt, hKt_nn, hKt⟩ := hL_term t ht
      refine ⟨Kt, hKt_nn, fun p _ ↦ ?_⟩
      let p' : P := ⟨p.R, p.hR, p.h, p.hh_sm, p.hh_fin, p.g, p.hg_sm, p.hg_fin⟩
      obtain ⟨hAem, hI, hB⟩ := hKt p' trivial
      refine ⟨hAem, hI, hB.trans_eq ?_⟩
      dsimp only [Rp, p']; ring
    obtain ⟨KL, hKL_nn, hKL⟩ := list_forall_sq_sum_tame
      (fun _ _ ↦ True) fL Rp hRp_nn L hL_term
    obtain ⟨KR, hKR_nn, hKR⟩ := list_forall_sq_sum_tame
      (fun _ _ ↦ True) fR Rp hRp_nn L hR_term
    let K : ℝ := 8 * (max (torusSobolevConst d) 1 * Kg) + (KL + KR)
    have hK_nn : 0 ≤ K := add_nonneg
      (mul_nonneg (by norm_num) (mul_nonneg (le_trans zero_le_one (le_max_right _ _)) hKg_nn))
      (add_nonneg hKL_nn hKR_nn)
    refine ⟨K, hK_nn, fun {R} hR {g h} hg_sm hg_fin hh_sm hh_fin ↦ ?_⟩
    let p : P := ⟨R, hR, g, hg_sm, hg_fin, h, hh_sm, hh_fin⟩
    have hg_bdd := hasPhaseBoundedDerivs_of_infty hg_sm hg_fin (2 * (∑ i, α i + ∑ i, β i + 1))
    have hh_bdd := hasPhaseBoundedDerivs_of_infty hh_sm hh_fin (2 * (∑ i, α i + ∑ i, β i + 1))
    obtain ⟨hI1, hB1⟩ := single_deriv_guoGamma_thetaR_l2_tame (m₁ := N) (m₂ := N)
      hd hγ₀ hγ₁ hb Kg hKg_nn
      (fun {_} hR' {_ _} hAm hBm hAl2 hBl2 ↦ hvelG hR' hAm hBm hAl2 hBl2)
      hR hg_sm hg_fin hh_sm hh_fin (α₁ := α) (β₁ := β) (α₂ := 0) (β₂ := 0)
      hαβ (by simp) (Or.inr (by simp; omega))
    obtain ⟨hI2, hB2⟩ := single_deriv_guoGamma_thetaR_l2_tame (m₁ := N) (m₂ := N)
      hd hγ₀ hγ₁ hb Kg hKg_nn
      (fun {_} hR' {_ _} hAm hBm hAl2 hBl2 ↦ hvelG hR' hAm hBm hAl2 hBl2)
      hR hg_sm hg_fin hh_sm hh_fin (α₁ := 0) (β₁ := 0) (α₂ := α) (β₂ := β)
      (by simp) hαβ (Or.inl (by simp; omega))
    simp only [phasePartialDeriv_zero_zero] at hI1 hB1 hI2 hB2
    obtain ⟨_, hIL, hBL⟩ := hKL p fun _ _ ↦ trivial
    obtain ⟨_, hIR, hBR⟩ := hKR p fun _ _ ↦ trivial
    have hth_bd : ∀ w, |thetaR (d := d) γ R w| ≤ (1 : ℝ) := fun w ↦ by
      rw [abs_of_nonneg (thetaR_nonneg γ R w)]; exact thetaR_le_one hγ₀ R w
    have hsm_deriv : IsPhaseSmooth d 0 (phasePartialDeriv α β
        (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (g y) (h y) w)) := by
      have hsm_k := isPhaseSmooth_guoGammaWith hd hγ₀ hγ₁ hb (measurable_thetaR γ R)
        hth_bd (∑ i, α i + ∑ i, β i)
        (hasPhaseBoundedDerivs_of_infty hg_sm hg_fin _)
        (hasPhaseBoundedDerivs_of_infty hh_sm hh_fin _)
      exact IsPhaseSmooth.phasePartialDeriv_smooth α β (hsm_k.of_le (by simp))
    have hpt : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv α β (fun y w ↦
          guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) q.1 q.2) ^ 2) =
        fun q ↦ (guoGammaWith d γ b (thetaR γ R) (phasePartialDeriv α β g q.1) (h q.1) q.2 +
          guoGammaWith d γ b (thetaR γ R) (g q.1) (phasePartialDeriv α β h q.1) q.2 +
          (1 / 2 : ℝ) * ((L.map fun t ↦ fL p t q).sum +
            (L.map fun t ↦ fR p t q).sum)) ^ 2 := by
      ext q
      rw [hL_eq hd hγ₀ hγ₁ hb (measurable_thetaR γ R) hth_bd hg_bdd hh_bdd q.1 q.2]
    rw [hpt]
    let T1 : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
      guoGammaWith d γ b (thetaR γ R) (phasePartialDeriv α β g q.1) (h q.1) q.2
    let T2 : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
      guoGammaWith d γ b (thetaR γ R) (g q.1) (phasePartialDeriv α β h q.1) q.2
    let TL : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun q ↦ (L.map fun t ↦ fL p t q).sum
    let TR : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun q ↦ (L.map fun t ↦ fR p t q).sum
    have hMaj : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        4 * ((T1 q) ^ 2 + (T2 q) ^ 2) + ((TL q) ^ 2 + (TR q) ^ 2)) (volume.prod volume) :=
      ((hI1.add hI2).const_mul 4).add (hIL.add hIR)
    have hle : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (T1 q + T2 q + (1 / 2 : ℝ) * (TL q + TR q)) ^ 2 ≤
        4 * ((T1 q) ^ 2 + (T2 q) ^ 2) + ((TL q) ^ 2 + (TR q) ^ 2) := fun q ↦ by
      nlinarith [sq_nonneg (T1 q + T2 q - (1 / 2 : ℝ) * (TL q + TR q)),
        sq_nonneg (T1 q - T2 q), sq_nonneg (TL q - TR q)]
    have hsq_aem : AEStronglyMeasurable
        (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (T1 q + T2 q + (1 / 2 : ℝ) * (TL q + TR q)) ^ 2) (volume.prod volume) := by
      rw [← hpt]
      exact (hsm_deriv.continuous.pow 2).aestronglyMeasurable
    have hInt : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (T1 q + T2 q + (1 / 2 : ℝ) * (TL q + TR q)) ^ 2) (volume.prod volume) :=
      hMaj.mono' hsq_aem (.of_forall fun q ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle q)
    refine ⟨hInt, ?_⟩
    rw [← Measure.volume_eq_prod] at hI1 hI2 hIL hIR hBL hBR hMaj hInt
    have h12 : Integrable (fun q ↦ 4 * ((T1 q) ^ 2 + (T2 q) ^ 2)) volume := by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using (hI1.add hI2).const_mul 4
    have h34 : Integrable (fun q ↦ (TL q) ^ 2 + (TR q) ^ 2) volume := hIL.add hIR
    have hL_eq' : (∫ q, 4 * ((T1 q) ^ 2 + (T2 q) ^ 2)) =
        4 * ((∫ q, (T1 q) ^ 2) + ∫ q, (T2 q) ^ 2) := by
      rw [integral_const_mul]
      congr 1; exact integral_add hI1 hI2
    have hMaj_int : (∫ q, 4 * ((T1 q) ^ 2 + (T2 q) ^ 2) + ((TL q) ^ 2 + (TR q) ^ 2)) =
        4 * ((∫ q, (T1 q) ^ 2) + ∫ q, (T2 q) ^ 2) +
        ((∫ q, (TL q) ^ 2) + ∫ q, (TR q) ^ 2) := by
      rw [integral_add h12 h34, hL_eq', integral_add hIL hIR]
    calc (∫ q, (T1 q + T2 q + (1 / 2 : ℝ) * (TL q + TR q)) ^ 2)
        ≤ ∫ q, 4 * ((T1 q) ^ 2 + (T2 q) ^ 2) + ((TL q) ^ 2 + (TR q) ^ 2) :=
          integral_mono hInt hMaj hle
      _ = 4 * ((∫ q, (T1 q) ^ 2) + ∫ q, (T2 q) ^ 2) +
            ((∫ q, (TL q) ^ 2) + ∫ q, (TR q) ^ 2) := hMaj_int
      _ ≤ 4 * (max (torusSobolevConst d) 1 * Kg * R ^ (2 * γ) *
              phaseNormSq d N g * phaseNormSq d N h +
            max (torusSobolevConst d) 1 * Kg * R ^ (2 * γ) *
              phaseNormSq d N g * phaseNormSq d N h) +
          (KL * Rp p + KR * Rp p) := by gcongr
      _ = K * R ^ (2 * γ) * phaseNormSq d N g * phaseNormSq d N h := by
          dsimp only [K, Rp, p]; ring

lemma exists_phase_guoGamma_thetaR_HN_l2 {N : ℕ} (hd : 2 ≤ d)
    (hN : d + 2 ≤ N) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {R : ℝ}, 0 < R →
      ∀ {g h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsPhaseSmooth d ∞ g → (∀ k : ℕ, phaseSobolevENorm k g < ⊤) →
        IsPhaseSmooth d ∞ h → (∀ k : ℕ, phaseSobolevENorm k h < ⊤) →
        (∀ p ∈ phaseMultiIndices d N,
          Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (phasePartialDeriv p.1 p.2 (fun y w ↦
              guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) q.1 q.2) ^ 2)
            (volume.prod volume)) ∧
        phaseNormSq d N (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) ≤
          K * R ^ (2 * γ) * phaseNormSq d N g * phaseNormSq d N h := by
  have hp_bd :=
    fun p : { q : (Fin d → ℕ) × (Fin d → ℕ) // q ∈ phaseMultiIndices d N } ↦
    phasePartialDeriv_guoGamma_thetaR_HN_single hd hN hγ₀ hγ₁ hb p.1.1 p.1.2
      (mem_phaseMultiIndices.mp p.2)
  classical
  choose Kp hKp_nn hKp_bd using hp_bd
  let K : ℝ := ∑ p : { q // q ∈ phaseMultiIndices d N }, Kp p
  refine ⟨K, Finset.sum_nonneg fun p _ ↦ hKp_nn p,
    fun {R} hR {g h} hg_sm hg_fin hh_sm hh_fin ↦ ?_⟩
  refine ⟨fun p hp ↦ (hKp_bd ⟨p, hp⟩ hR hg_sm hg_fin hh_sm hh_fin).1, ?_⟩
  rw [phaseNormSq_def, ← Finset.sum_coe_sort (phaseMultiIndices d N)]
  refine (Finset.sum_le_sum fun p _ ↦
    (hKp_bd p hR hg_sm hg_fin hh_sm hh_fin).2).trans_eq ?_
  simp only [← Finset.sum_mul, K]

lemma exists_phase_guoGamma_thetaR_HN_nuInv {N : ℕ} (hd : 2 ≤ d)
    (hN : d + 2 ≤ N) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {R : ℝ}, 0 < R →
        ∀ {g h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          IsPhaseSmooth d ∞ g → (∀ k : ℕ, phaseSobolevENorm k g < ⊤) →
          IsPhaseSmooth d ∞ h → (∀ k : ℕ, phaseSobolevENorm k h < ⊤) →
          (∀ p ∈ phaseMultiIndices d N,
            Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              (guoCollisionFreq d γ b q.2)⁻¹ * (phasePartialDeriv p.1 p.2 (fun y w ↦
                guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) q.1 q.2) ^ 2)
              (volume.prod volume)) ∧
          ∀ {w : ℝ}, 0 < w → w ≤ 1 →
            wPhaseNuInvNormSq d γ b w N
              (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) ≤
              K * R ^ (2 * γ) * phaseNormSq d N g * phaseNormSq d N h := by
  obtain ⟨K2, hK2_nn, hK2⟩ := exists_phase_guoGamma_thetaR_HN_l2 hd hN hγ₀ hγ₁ hb
  obtain ⟨Cν, hCν_pos, hCν⟩ := phase_nuInv_sq_le_of_l2 hd hγ₀ hγ₁ hb
  refine ⟨Cν * K2, mul_nonneg hCν_pos.le hK2_nn,
    fun {R} hR {g h} hg_sm hg_fin hh_sm hh_fin ↦ ?_⟩
  obtain ⟨hL2_int, hL2_bd⟩ := hK2 hR hg_sm hg_fin hh_sm hh_fin
  refine ⟨fun p hp ↦ (hCν (hL2_int p hp)).1, fun {w} hw₀ hw₁ ↦ ?_⟩
  rw [wPhaseNuInvNormSq_def]
  calc ∑ p ∈ phaseMultiIndices d N, w ^ (∑ i, p.2 i) *
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b q.2)⁻¹ * (phasePartialDeriv p.1 p.2 (fun y w ↦
            guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) q.1 q.2) ^ 2
      ≤ ∑ p ∈ phaseMultiIndices d N, 1 * (Cν *
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (phasePartialDeriv p.1 p.2 (fun y w ↦
              guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) q.1 q.2) ^ 2) := by
        refine Finset.sum_le_sum fun p hp ↦ mul_le_mul (pow_le_one₀ hw₀.le hw₁)
          (hCν (hL2_int p hp)).2 (integral_nonneg fun q ↦
            mul_nonneg (inv_nonneg.mpr (guoCollisionFreq_pos_gamma hd hγ₀ hγ₁ hb q.2).le)
              (sq_nonneg _)) zero_le_one
    _ = Cν * phaseNormSq d N
          (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) := by
        simp only [one_mul, ← Finset.mul_sum, phaseNormSq_def]
    _ ≤ Cν * (K2 * R ^ (2 * γ) * phaseNormSq d N g * phaseNormSq d N h) :=
        mul_le_mul_of_nonneg_left hL2_bd hCν_pos.le
    _ = Cν * K2 * R ^ (2 * γ) * phaseNormSq d N g * phaseNormSq d N h := by ring

lemma exists_phase_guoGamma_thetaR_tame_wNuInv {N m : ℕ} (hd : 2 ≤ d)
    (hN : d + 2 ≤ N) (hm : N + 1 ≤ m) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {R : ℝ}, 0 < R →
        ∀ {g h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          IsPhaseSmooth d ∞ g → (∀ k : ℕ, phaseSobolevENorm k g < ⊤) →
          IsPhaseSmooth d ∞ h → (∀ k : ℕ, phaseSobolevENorm k h < ⊤) →
          (∀ p ∈ phaseMultiIndices d m,
            Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              (guoCollisionFreq d γ b q.2)⁻¹ * (phasePartialDeriv p.1 p.2 (fun y w ↦
                guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) q.1 q.2) ^ 2)
              (volume.prod volume)) ∧
          ∀ {w : ℝ}, 0 < w → w ≤ 1 →
            wPhaseNuInvNormSq d γ b w m
              (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) ≤
              K * R ^ (2 * γ) *
                (phaseNormSq d m g * phaseNormSq d N h +
                 phaseNormSq d N g * phaseNormSq d m h +
                 phaseNormSq d (m - 1) g * phaseNormSq d (m - 1) h) := by
  obtain ⟨K₀, hK₀_nn, hK₀⟩ :=
    exists_phase_guoGamma_thetaR_tame_nuInv hd hN hm hγ₀ hγ₁ hb
  let C_card : ℝ := (phaseMultiIndices d m).card
  refine ⟨C_card * K₀, mul_nonneg (Nat.cast_nonneg _) hK₀_nn,
    fun {R} hR {g h} hg_sm hg_fin hh_sm hh_fin ↦ ?_⟩
  refine ⟨fun p hp ↦
      (hK₀ hR hg_sm hg_fin hh_sm hh_fin p.1 p.2 (mem_phaseMultiIndices.mp hp)).1,
    fun {w} hw₀ hw₁ ↦ ?_⟩
  rw [wPhaseNuInvNormSq_def]
  calc ∑ p ∈ phaseMultiIndices d m, w ^ (∑ i, p.2 i) *
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b q.2)⁻¹ * (phasePartialDeriv p.1 p.2 (fun y w ↦
            guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) q.1 q.2) ^ 2
      ≤ ∑ _p ∈ phaseMultiIndices d m, 1 * (K₀ * R ^ (2 * γ) *
          (phaseNormSq d m g * phaseNormSq d N h +
           phaseNormSq d N g * phaseNormSq d m h +
           phaseNormSq d (m - 1) g * phaseNormSq d (m - 1) h)) := by
        refine Finset.sum_le_sum fun p hp ↦ mul_le_mul (pow_le_one₀ hw₀.le hw₁)
          (hK₀ hR hg_sm hg_fin hh_sm hh_fin p.1 p.2 (mem_phaseMultiIndices.mp hp)).2
          (integral_nonneg fun q ↦
            mul_nonneg (inv_nonneg.mpr (guoCollisionFreq_pos_gamma hd hγ₀ hγ₁ hb q.2).le)
              (sq_nonneg _)) zero_le_one
    _ = C_card * K₀ * R ^ (2 * γ) *
          (phaseNormSq d m g * phaseNormSq d N h +
           phaseNormSq d N g * phaseNormSq d m h +
           phaseNormSq d (m - 1) g * phaseNormSq d (m - 1) h) := by
        rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [C_card]; ring

end PicardGammaHNBounds

end MeasureTheory
