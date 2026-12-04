/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoHypoBound

/-!
# Inductive Tame `H^m` (`m ≥ N`) Hypocoercive Bounds for Approximate Boltzmann Solutions

This module extends `exists_hypo_H_N_bounds` inductively to all higher Sobolev orders `m ≥ N`,
showing that under smallness only of `phaseNormSq d N (h 0)`, every `IsGuoApproxPdeSolOn`
with conserved zero initial moments satisfies uniform-in-`(θ, T)` bounds on `phaseNormSq d m (h t)`
and `∫_0^T phaseNuNormSq d γ b m (h s) ds`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section TameHypoBounds

private lemma mul_le_eps_sq_add {ε C a b : ℝ} (hε : 0 < ε) :
    C * a * b ≤ ε * a ^ 2 + (C ^ 2 / (4 * ε)) * b ^ 2 := by
  have hs : 0 ≤ (Real.sqrt ε * a - (C / (2 * Real.sqrt ε)) * b) ^ 2 := sq_nonneg _
  have hsp : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
  have hid : (Real.sqrt ε * a - (C / (2 * Real.sqrt ε)) * b) ^ 2 =
      ε * a ^ 2 + (C ^ 2 / (4 * ε)) * b ^ 2 - C * a * b := by
    calc (Real.sqrt ε * a - (C / (2 * Real.sqrt ε)) * b) ^ 2
        = Real.sqrt ε ^ 2 * a ^ 2 - 2 * Real.sqrt ε * (C / (2 * Real.sqrt ε)) * a * b +
            (C ^ 2 / (4 * Real.sqrt ε ^ 2)) * b ^ 2 := by ring
      _ = ε * a ^ 2 - C * a * b + (C ^ 2 / (4 * ε)) * b ^ 2 := by
            rw [hsq]
            have h1 : 2 * Real.sqrt ε * (C / (2 * Real.sqrt ε)) = C := by field_simp [hsp]
            rw [h1]
      _ = ε * a ^ 2 + (C ^ 2 / (4 * ε)) * b ^ 2 - C * a * b := by ring
  linarith only [hs, hid]

private lemma microGamTerm_sum_le_tame {d N m : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_m : Measurable θ)
    {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ) (hMθ_le1 : max Mθ 0 ≤ 1)
    {K_gam : ℝ} (hKgam_nn : 0 ≤ K_gam)
    (hKgam : ∀ {θ' : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ' →
      ∀ {Mθ' : ℝ}, (∀ w, |θ' w| ≤ Mθ') →
      ∀ {g h' C : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsPhaseSmooth d ((⊤ : ℕ∞) : WithTop ℕ∞) g →
        (∀ k : ℕ, phaseSobolevENorm k g < ⊤) →
        HasPhaseNuNorm d γ b (m + 1) g →
        IsPhaseSmooth d ((⊤ : ℕ∞) : WithTop ℕ∞) h' →
        (∀ k : ℕ, phaseSobolevENorm k h' < ⊤) →
        HasPhaseNuNorm d γ b (m + 1) h' →
        IsPhaseSmooth d (m + 1) C → HasPhaseNuNorm d γ b (m + 1) C →
        (∀ p ∈ phaseMultiIndices d (m + 1),
          Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            phasePartialDeriv p.1 p.2 (fun y w ↦ guoGammaWith d γ b θ' (g y) (h' y) w) q.1 q.2 *
              phasePartialDeriv p.1 p.2 C q.1 q.2) (volume.prod volume)) ∧
        ∑ p ∈ phaseMultiIndices d (m + 1),
          |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            phasePartialDeriv p.1 p.2 (fun y w ↦ guoGammaWith d γ b θ' (g y) (h' y) w) q.1 q.2 *
              phasePartialDeriv p.1 p.2 C q.1 q.2| ≤
          K_gam * max Mθ' 0 *
            (Real.sqrt (phaseNormSq d (m + 1) g) * Real.sqrt (phaseNuNormSq d γ b N h') +
              Real.sqrt (phaseNuNormSq d γ b (m + 1) g) * Real.sqrt (phaseNormSq d N h') +
              Real.sqrt (phaseNormSq d N g) * Real.sqrt (phaseNuNormSq d γ b (m + 1) h') +
              Real.sqrt (phaseNuNormSq d γ b N g) * Real.sqrt (phaseNormSq d (m + 1) h') +
              Real.sqrt (phaseNormSq d m g) * Real.sqrt (phaseNuNormSq d γ b m h') +
              Real.sqrt (phaseNuNormSq d γ b m g) *
                Real.sqrt (phaseNormSq d m h')) *
            Real.sqrt (phaseNuNormSq d γ b (m + 1) C))
    {μ : ℕ → ℝ} {μmax c_nu : ℝ} (hμ_nn : ∀ k ≤ m + 1, 0 ≤ μ k)
    (hμ_bd : ∀ k ≤ m + 1, μ k ≤ μmax) (hμmax_nn : 0 ≤ μmax) (hcnu_pos : 0 < c_nu)
    {T : ℝ} {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hs : IsGuoApproxPdeSolOn d γ b θ T h) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∑ p ∈ phaseMultiIndices d (m + 1),
        μ (∑ i, p.2 i) * microGamTerm d γ b θ p (h t) ≤
      (c_nu / 3 + 4 * μmax * K_gam * Real.sqrt (phaseNormSq d N (h t))) *
          phaseNuNormSq d γ b (m + 1) (h t) +
        ((4 * μmax * K_gam) ^ 2 / (4 * (c_nu / 6))) *
          phaseNormSq d (m + 1) (h t) * phaseNuNormSq d γ b N (h t) +
        ((4 * μmax * K_gam) ^ 2 / (4 * (c_nu / 6))) *
          phaseNormSq d m (h t) * phaseNuNormSq d γ b m (h t) := by
  have hh_sm := hs.smooth t ht
  have hh_fin := hs.enorm_fin t ht
  have hh_nu := hs.hasPhaseNuNorm hd hγ₀ hγ₁ hb ht (m + 1)
  have hgam_pair := hKgam hθ_m hθ_bd hh_sm hh_fin hh_nu hh_sm hh_fin hh_nu
    (hh_sm.of_infty) hh_nu
  have h1 : ∑ p ∈ phaseMultiIndices d (m + 1),
        μ (∑ i, p.2 i) * microGamTerm d γ b θ p (h t) ≤
      ∑ p ∈ phaseMultiIndices d (m + 1),
        |μ (∑ i, p.2 i) * microGamTerm d γ b θ p (h t)| :=
    Finset.sum_le_sum fun p _ ↦ le_abs_self _
  have h2 : ∑ p ∈ phaseMultiIndices d (m + 1),
        |μ (∑ i, p.2 i) * microGamTerm d γ b θ p (h t)| ≤
      (2 * μmax) * ∑ p ∈ phaseMultiIndices d (m + 1),
        |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          phasePartialDeriv p.1 p.2
              (fun y w ↦ guoGammaWith d γ b θ (h t y) (h t y) w) q.1 q.2 *
            phasePartialDeriv p.1 p.2 (h t) q.1 q.2| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_ord : ∑ i, p.2 i ≤ m + 1 := by have := mem_phaseMultiIndices.mp hp; omega
    have hμp : 0 ≤ μ (∑ i, p.2 i) := hμ_nn (∑ i, p.2 i) hp_ord
    have hmu_le : μ (∑ i, p.2 i) ≤ μmax := hμ_bd (∑ i, p.2 i) hp_ord
    have htwo : (0 : ℝ) ≤ 2 := by norm_num
    rw [microGamTerm_def, abs_mul, abs_mul, abs_of_nonneg hμp, abs_of_nonneg htwo]
    have hia_nn : 0 ≤ |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        phasePartialDeriv p.1 p.2
            (fun y w ↦ guoGammaWith d γ b θ (h t y) (h t y) w) q.1 q.2 *
          phasePartialDeriv p.1 p.2 (h t) q.1 q.2| := abs_nonneg _
    calc μ (∑ i, p.2 i) * (2 * |∫ q, _|)
        = 2 * μ (∑ i, p.2 i) * |∫ q, _| := by ring
      _ ≤ 2 * μmax * |∫ q, _| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmu_le htwo) hia_nn
  let A : ℝ := 4 * μmax * K_gam
  let sNm1 := Real.sqrt (phaseNormSq d (m + 1) (h t))
  let sDm1 := Real.sqrt (phaseNuNormSq d γ b (m + 1) (h t))
  let sNN := Real.sqrt (phaseNormSq d N (h t))
  let sDN := Real.sqrt (phaseNuNormSq d γ b N (h t))
  let sNm := Real.sqrt (phaseNormSq d m (h t))
  let sDm := Real.sqrt (phaseNuNormSq d γ b m (h t))
  have h3 : (2 * μmax) * (K_gam * max Mθ 0 *
        (sNm1 * sDN + sDm1 * sNN + sNN * sDm1 + sDN * sNm1 + sNm * sDm + sDm * sNm) *
        sDm1) ≤
      A * (sNm1 * sDN) * sDm1 + A * sNN * (sDm1 ^ 2) + A * (sNm * sDm) * sDm1 := by
    have hr1 : 2 * μmax * (K_gam * max Mθ 0 *
          (sNm1 * sDN + sDm1 * sNN + sNN * sDm1 + sDN * sNm1 + sNm * sDm + sDm * sNm) *
          sDm1) =
        (4 * μmax * K_gam * max Mθ 0) *
          ((sNm1 * sDN) * sDm1 + sNN * sDm1 ^ 2 + (sNm * sDm) * sDm1) := by ring
    rw [hr1]
    have hK_nn : 0 ≤ 4 * μmax * K_gam := by positivity
    have hfac : 4 * μmax * K_gam * max Mθ 0 ≤ A := by
      calc 4 * μmax * K_gam * max Mθ 0
          ≤ 4 * μmax * K_gam * 1 := mul_le_mul_of_nonneg_left hMθ_le1 hK_nn
        _ = A := by dsimp only [A]; ring
    have hbr_nn : 0 ≤ (sNm1 * sDN) * sDm1 + sNN * sDm1 ^ 2 + (sNm * sDm) * sDm1 := by
      positivity
    calc (4 * μmax * K_gam * max Mθ 0) *
          ((sNm1 * sDN) * sDm1 + sNN * sDm1 ^ 2 + (sNm * sDm) * sDm1)
        ≤ A * ((sNm1 * sDN) * sDm1 + sNN * sDm1 ^ 2 + (sNm * sDm) * sDm1) :=
          mul_le_mul_of_nonneg_right hfac hbr_nn
      _ = A * (sNm1 * sDN) * sDm1 + A * sNN * (sDm1 ^ 2) + A * (sNm * sDm) * sDm1 := by ring
  have hc6 : 0 < c_nu / 6 := by positivity
  have hy1 := mul_le_eps_sq_add (C := A) (a := sDm1) (b := sNm1 * sDN) hc6
  have hy2 := mul_le_eps_sq_add (C := A) (a := sDm1) (b := sNm * sDm) hc6
  have hsq_Dm1 : sDm1 ^ 2 = phaseNuNormSq d γ b (m + 1) (h t) :=
    Real.sq_sqrt (phaseNuNormSq_nonneg hd hγ₀ hγ₁ hb (m + 1) (h t))
  have hsq_Nm1DN : (sNm1 * sDN) ^ 2 =
      phaseNormSq d (m + 1) (h t) * phaseNuNormSq d γ b N (h t) := by
    rw [mul_pow, Real.sq_sqrt (phaseNormSq_nonneg d (m + 1) (h t)),
      Real.sq_sqrt (phaseNuNormSq_nonneg hd hγ₀ hγ₁ hb N (h t))]
  have hsq_NmDm : (sNm * sDm) ^ 2 = phaseNormSq d m (h t) * phaseNuNormSq d γ b m (h t) := by
    rw [mul_pow, Real.sq_sqrt (phaseNormSq_nonneg d m (h t)),
      Real.sq_sqrt (phaseNuNormSq_nonneg hd hγ₀ hγ₁ hb m (h t))]
  have hy1' : A * (sNm1 * sDN) * sDm1 ≤
      (c_nu / 6) * phaseNuNormSq d γ b (m + 1) (h t) +
        (A ^ 2 / (4 * (c_nu / 6))) * phaseNormSq d (m + 1) (h t) *
          phaseNuNormSq d γ b N (h t) := by
    rw [hsq_Dm1, hsq_Nm1DN] at hy1
    linarith only [hy1]
  have hy2' : A * (sNm * sDm) * sDm1 ≤
      (c_nu / 6) * phaseNuNormSq d γ b (m + 1) (h t) +
        (A ^ 2 / (4 * (c_nu / 6))) * phaseNormSq d m (h t) * phaseNuNormSq d γ b m (h t) := by
    rw [hsq_Dm1, hsq_NmDm] at hy2
    linarith only [hy2]
  have hmain := h1.trans (h2.trans ((mul_le_mul_of_nonneg_left hgam_pair.2
    (mul_nonneg (by norm_num) hμmax_nn)).trans h3))
  rw [hsq_Dm1] at hmain
  dsimp only [A, sNN] at hmain hy1' hy2'
  linarith only [hmain, hy1', hy2']

private lemma exists_hypo_tame_succ {d N m : ℕ} (hd : 2 ≤ d) (hN : d + 2 ≤ N)
    (hm : N ≤ m) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {δN C₀ C₁ : ℝ} (hδN : 0 < δN) (hC₀ : 1 ≤ C₀) (hC₁ : 0 < C₁)
    (hHN : ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ} {Mθ T : ℝ}
        {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        Measurable θ → (∀ w, |θ w| ≤ Mθ) →
        (∀ w₁ w₂ : EuclideanSpace ℝ (Fin d),
          ‖w₁‖ = ‖w₂‖ → θ w₁ = θ w₂) →
        Mθ ≤ 1 → 0 ≤ T → IsGuoApproxPdeSolOn d γ b θ T h →
        (∀ j : Fin (d + 2),
          (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            h 0 q.1 q.2 * guoBasis d j q.2) = 0) →
        phaseNormSq d N (h 0) ≤ δN ^ 2 →
        (∀ t ∈ Set.Icc (0 : ℝ) T,
          phaseNormSq d N (h t) ≤ C₀ * phaseNormSq d N (h 0)) ∧
        IntervalIntegrable (fun s ↦ phaseNuNormSq d γ b N (h s)) volume 0 T ∧
        (∫ s in (0 : ℝ)..T, phaseNuNormSq d γ b N (h s)) ≤ C₁ * phaseNormSq d N (h 0))
    {δk : ℝ} {Bk Ik : ℝ → ℝ} (hδk : 0 < δk)
    (hmono_k : ∀ x y : ℝ, 0 ≤ x → x ≤ y → Bk x ≤ Bk y ∧ Ik x ≤ Ik y)
    (hnn_k : ∀ x : ℝ, 0 ≤ x → 0 ≤ Bk x ∧ 0 ≤ Ik x)
    (hIH : ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ} {Mθ T : ℝ}
        {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        Measurable θ → (∀ w, |θ w| ≤ Mθ) →
        (∀ w₁ w₂ : EuclideanSpace ℝ (Fin d),
          ‖w₁‖ = ‖w₂‖ → θ w₁ = θ w₂) →
        Mθ ≤ 1 → 0 ≤ T → IsGuoApproxPdeSolOn d γ b θ T h →
        (∀ j : Fin (d + 2),
          (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            h 0 q.1 q.2 * guoBasis d j q.2) = 0) →
        phaseNormSq d N (h 0) ≤ δk ^ 2 →
        (∀ t ∈ Set.Icc (0 : ℝ) T,
          phaseNormSq d m (h t) ≤ Bk (phaseNormSq d m (h 0))) ∧
        IntervalIntegrable (fun s ↦ phaseNuNormSq d γ b m (h s)) volume 0 T ∧
        (∫ s in (0 : ℝ)..T, phaseNuNormSq d γ b m (h s)) ≤ Ik (phaseNormSq d m (h 0))) :
    ∃ (δk1 : ℝ) (Bk1 Ik1 : ℝ → ℝ),
      0 < δk1 ∧
      (∀ x y : ℝ, 0 ≤ x → x ≤ y → Bk1 x ≤ Bk1 y ∧ Ik1 x ≤ Ik1 y) ∧
      (∀ x : ℝ, 0 ≤ x → 0 ≤ Bk1 x ∧ 0 ≤ Ik1 x) ∧
      ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ} {Mθ T : ℝ}
        {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        Measurable θ → (∀ w, |θ w| ≤ Mθ) →
        (∀ w₁ w₂ : EuclideanSpace ℝ (Fin d),
          ‖w₁‖ = ‖w₂‖ → θ w₁ = θ w₂) →
        Mθ ≤ 1 → 0 ≤ T → IsGuoApproxPdeSolOn d γ b θ T h →
        (∀ j : Fin (d + 2),
          (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            h 0 q.1 q.2 * guoBasis d j q.2) = 0) →
        phaseNormSq d N (h 0) ≤ δk1 ^ 2 →
        (∀ t ∈ Set.Icc (0 : ℝ) T,
          phaseNormSq d (m + 1) (h t) ≤ Bk1 (phaseNormSq d (m + 1) (h 0))) ∧
        IntervalIntegrable (fun s ↦ phaseNuNormSq d γ b (m + 1) (h s)) volume 0 T ∧
        (∫ s in (0 : ℝ)..T, phaseNuNormSq d γ b (m + 1) (h s)) ≤
          Ik1 (phaseNormSq d (m + 1) (h 0)) := by
  let m' : ℕ := m + 1
  have hm'1 : 1 ≤ m' := by omega
  have hm'_ge : N + 1 ≤ m' := by omega
  obtain ⟨Ceq, hCeq_nn, hCeq⟩ :=
    exists_macroHypoFunc_abs_le_zero (d := d) hm'1 (2 / kappaC d) ((d : ℝ) + 1)
  obtain ⟨C_dm, C_Γm, hCdm_nn, hCΓm_nn, hmacro_deriv⟩ :=
    hasDerivWithinAt_macroHypoFunc_tame hd hN hm'_ge hγ₀ hγ₁ hb
  obtain ⟨η, μmin, μmax, c_diss, c_macro, μ, hη_pos, hη_eq, hμ0, hμmin_pos, hμ_bd,
      hcdiss_pos, hcmacro_pos, hlin⟩ :=
    exists_hypoEnergy_weights_linear (m := m') hd hm'1 hγ₀ hγ₁ hb C_dm Ceq hCdm_nn hCeq_nn
  obtain ⟨C_nu, hCnu_pos, hCnu⟩ :=
    phaseNuNormSq_le_diss_add_macroGrad (m := m') hd hm'1 hγ₀ hγ₁ hb
  obtain ⟨K_gam, hKgam_nn, hKgam⟩ :=
    exists_phase_guoGammaWith_tame_const (d := d) (N := N) (m := m') hd hN hm'_ge hγ₀ hγ₁ hb
  let c_min : ℝ := min c_diss c_macro
  have hcmin_pos : 0 < c_min := lt_min hcdiss_pos hcmacro_pos
  let c_nu : ℝ := c_min / C_nu
  have hcnu_pos : 0 < c_nu := div_pos hcmin_pos hCnu_pos
  have hμmax_pos : 0 < μmax := hμmin_pos.trans_le ((hμ_bd 0 (Nat.zero_le m')).1.trans
    (hμ_bd 0 (Nat.zero_le m')).2)
  let C_lo : ℝ := (1 / 2 : ℝ) * μmin
  have hClo_pos : 0 < C_lo := by positivity
  let C_hi : ℝ := μmax + η * Ceq
  have hChi_pos : 0 < C_hi := by linarith [mul_nonneg hη_pos.le hCeq_nn]
  let K₁ : ℝ := (4 * μmax * K_gam) ^ 2 / (4 * (c_nu / 6))
  have hK₁_nn : 0 ≤ K₁ := by positivity
  let K₂ : ℝ := K₁ + η * C_Γm
  have hK₂_nn : 0 ≤ K₂ := by positivity
  let a₁ : ℝ := (c_nu / 6) / ((4 * μmax * K_gam + 1) * Real.sqrt C₀)
  let a₂ : ℝ := Real.sqrt (1 / (2 * ((K₁ / C_lo) * C₁ + 1)))
  have ha₁_pos : 0 < a₁ := by positivity
  have ha₂_pos : 0 < a₂ := Real.sqrt_pos.mpr (by positivity)
  let δk1 : ℝ := min (min δN δk) (min a₁ a₂)
  have hδk1_pos : 0 < δk1 := lt_min (lt_min hδN hδk) (lt_min ha₁_pos ha₂_pos)
  let Bk1 : ℝ → ℝ := fun x ↦ (2 / C_lo) * (C_hi * x + K₂ * Bk x * Ik x)
  let Ik1 : ℝ → ℝ := fun x ↦ (4 / c_nu) * (C_hi * x + K₂ * Bk x * Ik x)
  have hmono_k1 : ∀ x y : ℝ, 0 ≤ x → x ≤ y → Bk1 x ≤ Bk1 y ∧ Ik1 x ≤ Ik1 y := by
    intro x y hx hxy
    have hxy_k := hmono_k x y hx hxy
    have hnn_x := hnn_k x hx
    have hnn_y := hnn_k y (hx.trans hxy)
    have hBI : Bk x * Ik x ≤ Bk y * Ik y :=
      mul_le_mul hxy_k.1 hxy_k.2 hnn_x.2 hnn_y.1
    have hcore : C_hi * x + K₂ * Bk x * Ik x ≤ C_hi * y + K₂ * Bk y * Ik y := by
      have h1 := mul_le_mul_of_nonneg_left hxy hChi_pos.le
      have h2 : K₂ * Bk x * Ik x ≤ K₂ * Bk y * Ik y := by
        calc K₂ * Bk x * Ik x = K₂ * (Bk x * Ik x) := by ring
          _ ≤ K₂ * (Bk y * Ik y) := mul_le_mul_of_nonneg_left hBI hK₂_nn
          _ = K₂ * Bk y * Ik y := by ring
      linarith only [h1, h2]
    exact ⟨mul_le_mul_of_nonneg_left hcore (by positivity),
      mul_le_mul_of_nonneg_left hcore (by positivity)⟩
  have hnn_k1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Bk1 x ∧ 0 ≤ Ik1 x := fun x hx ↦ by
    have hnx := hnn_k x hx
    have hcore : 0 ≤ C_hi * x + K₂ * Bk x * Ik x := by
      have := mul_nonneg (mul_nonneg hK₂_nn hnx.1) hnx.2
      linarith only [mul_nonneg hChi_pos.le hx, this]
    exact ⟨mul_nonneg (by positivity) hcore, mul_nonneg (by positivity) hcore⟩
  refine ⟨δk1, Bk1, Ik1, hδk1_pos, hmono_k1, hnn_k1, ?_⟩
  intro θ Mθ T h hθ_m hθ_bd hθ_rad hMθ hT hs h0 hh0_bd
  have hδk1_le_N : δk1 ≤ δN := (min_le_left _ _).trans (min_le_left _ _)
  have hδk1_le_k : δk1 ≤ δk := (min_le_left _ _).trans (min_le_right _ _)
  have hδk1_le_a₁ : δk1 ≤ a₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδk1_le_a₂ : δk1 ≤ a₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hh0_sq_N : phaseNormSq d N (h 0) ≤ δN ^ 2 :=
    hh0_bd.trans (pow_le_pow_left₀ hδk1_pos.le hδk1_le_N 2)
  have hh0_sq_k : phaseNormSq d N (h 0) ≤ δk ^ 2 :=
    hh0_bd.trans (pow_le_pow_left₀ hδk1_pos.le hδk1_le_k 2)
  obtain ⟨hN_bd, hDN_int, hDN_bd⟩ := hHN hθ_m hθ_bd hθ_rad hMθ hT hs h0 hh0_sq_N
  obtain ⟨hk_bd, hDm_int, hDm_bd⟩ := hIH hθ_m hθ_bd hθ_rad hMθ hT hs h0 hh0_sq_k
  let E : ℝ → ℝ := fun s ↦ hypoEnergy d m' μ η (h s)
  have hMθ_le1 : max Mθ 0 ≤ 1 := max_le hMθ zero_le_one
  have hμ_nn : ∀ k ≤ m', 0 ≤ μ k := fun k hk ↦ hμmin_pos.le.trans (hμ_bd k hk).1
  have hE_equiv : ∀ t ∈ Set.Icc (0 : ℝ) T,
      C_lo * phaseNormSq d m' (h t) ≤ E t ∧ E t ≤ C_hi * phaseNormSq d m' (h t) := by
    intro t ht
    have hh_sm : IsPhaseSmooth d m' (h t) := (hs.smooth t ht).of_infty
    have hh_l2 : ∀ p ∈ phaseMultiIndices d m',
        Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ^ 2) (volume.prod volume) :=
      fun p _ ↦ hs.integrable_sq ht p.1 p.2
    exact hypoEnergy_equiv hm'1 hμ0 hμmin_pos (fun k hk ↦ (hμ_bd k hk).1)
      (fun k hk ↦ (hμ_bd k hk).2) hη_pos.le hCeq_nn hη_eq hh_sm hh_l2 (hCeq hh_sm hh_l2)
  have hE_nn : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ E t := fun t ht ↦
    (mul_nonneg hClo_pos.le (phaseNormSq_nonneg d m' (h t))).trans (hE_equiv t ht).1
  have hgam_const_eq : 4 * μmax * K_gam * Real.sqrt (C₀ * δk1 ^ 2) ≤ c_nu / 6 := by
    have hsqrt_le : Real.sqrt (C₀ * δk1 ^ 2) ≤ a₁ * Real.sqrt C₀ := by
      rw [mul_comm C₀ (δk1 ^ 2), Real.sqrt_mul (sq_nonneg δk1), Real.sqrt_sq hδk1_pos.le]
      exact mul_le_mul_of_nonneg_right hδk1_le_a₁ (Real.sqrt_nonneg C₀)
    have hr1 : (4 * μmax * K_gam) * (a₁ * Real.sqrt C₀) ≤ c_nu / 6 := by
      have hden_pos : 0 < (4 * μmax * K_gam + 1) * Real.sqrt C₀ := by positivity
      calc (4 * μmax * K_gam) * (a₁ * Real.sqrt C₀)
          = (4 * μmax * K_gam) * ((c_nu / 6) / (4 * μmax * K_gam + 1)) := by
              dsimp only [a₁]; field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < C₀)).ne']
        _ ≤ (4 * μmax * K_gam + 1) * ((c_nu / 6) / (4 * μmax * K_gam + 1)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = c_nu / 6 := by field_simp [(by linarith [mul_nonneg hμmax_pos.le hKgam_nn] :
              4 * μmax * K_gam + 1 ≠ 0)]
    calc 4 * μmax * K_gam * Real.sqrt (C₀ * δk1 ^ 2)
        ≤ (4 * μmax * K_gam) * (a₁ * Real.sqrt C₀) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ ≤ c_nu / 6 := hr1
  have hC1_delta : (K₁ / C_lo) * C₁ * δk1 ^ 2 ≤ 1 / 2 := by
    have hsq_le : δk1 ^ 2 ≤ a₂ ^ 2 := pow_le_pow_left₀ hδk1_pos.le hδk1_le_a₂ 2
    have ha₂_sq : a₂ ^ 2 = 1 / (2 * ((K₁ / C_lo) * C₁ + 1)) :=
      Real.sq_sqrt (by positivity)
    rw [ha₂_sq] at hsq_le
    have hpos : 0 < (K₁ / C_lo) * C₁ + 1 := by positivity
    calc (K₁ / C_lo) * C₁ * δk1 ^ 2
        ≤ (K₁ / C_lo) * C₁ * (1 / (2 * ((K₁ / C_lo) * C₁ + 1))) :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ ≤ ((K₁ / C_lo) * C₁ + 1) * (1 / (2 * ((K₁ / C_lo) * C₁ + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / 2 := by field_simp [hpos.ne']
  have hE_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T, ∃ D : ℝ,
      HasDerivWithinAt E D (Set.Icc (0 : ℝ) T) t ∧
      D ≤ -(c_nu / 2) * phaseNuNormSq d γ b m' (h t) +
        (K₁ / C_lo) * E t * phaseNuNormSq d γ b N (h t) +
        K₂ * Bk (phaseNormSq d m (h 0)) * phaseNuNormSq d γ b m (h t) := by
    intro t ht
    have hmic := hasDerivWithinAt_microEnergy (m := m') hd hγ₀ hγ₁ hb hθ_m hθ_bd hs ht μ
    obtain ⟨Dm, hDm, hDm_le⟩ := hmacro_deriv hθ_m hθ_bd hθ_rad hs ht
    have hEt : HasDerivWithinAt E
        ((∑ p ∈ phaseMultiIndices d m', μ (∑ i, p.2 i) * microLinTerm d γ b p (h t) +
          ∑ p ∈ phaseMultiIndices d m', μ (∑ i, p.2 i) * microGamTerm d γ b θ p (h t)) +
          η * Dm) (Set.Icc (0 : ℝ) T) t :=
      hmic.add (hDm.const_mul η)
    refine ⟨_, hEt, ?_⟩
    have hlin_t := hlin hθ_m hθ_bd hθ_rad hs h0 ht
    have hnu_t := hCnu hθ_m hθ_bd hθ_rad hs h0 ht
    have hlin_sum : (∑ p ∈ phaseMultiIndices d m',
          μ (∑ i, p.2 i) * microLinTerm d γ b p (h t)) + η * Dm ≤
        -c_nu * phaseNuNormSq d γ b m' (h t) +
          η * C_Γm * phaseNormSq d m (h t) * phaseNuNormSq d γ b m (h t) := by
      have hlin1 : (∑ p ∈ phaseMultiIndices d m',
            μ (∑ i, p.2 i) * microLinTerm d γ b p (h t)) +
          η * (-(1 / 4 : ℝ) * macroGradTotal d m' (h t) +
            C_dm * phaseZeroDissSq d γ b m' (h t)) ≤
          -c_min * (phaseDissSq d γ b m' (h t) + macroGradTotal d m' (h t)) := by
        have hc1 : -c_diss * phaseDissSq d γ b m' (h t) ≤
            -c_min * phaseDissSq d γ b m' (h t) := by
          have h1 := mul_le_mul_of_nonneg_right (min_le_left c_diss c_macro)
            (phaseDissSq_nonneg hd hγ₀ hγ₁ hb m' (h t))
          linarith only [h1]
        have hc2 : -c_macro * macroGradTotal d m' (h t) ≤
            -c_min * macroGradTotal d m' (h t) := by
          have h2 := mul_le_mul_of_nonneg_right (min_le_right c_diss c_macro)
            (macroGradTotal_nonneg d m' (h t))
          linarith only [h2]
        linarith only [hlin_t, hc1, hc2]
      have hcnu_le : -c_min * (phaseDissSq d γ b m' (h t) + macroGradTotal d m' (h t)) ≤
          -c_nu * phaseNuNormSq d γ b m' (h t) := by
        have hmul := mul_le_mul_of_nonneg_left hnu_t hcmin_pos.le
        have heq : c_nu * phaseNuNormSq d γ b m' (h t) ≤
            c_min * (phaseDissSq d γ b m' (h t) + macroGradTotal d m' (h t)) := by
          dsimp only [c_nu]; rw [div_mul_eq_mul_div, div_le_iff₀ hCnu_pos]
          linarith only [hmul]
        linarith only [heq]
      have hM_sq : (max Mθ 0) ^ 2 ≤ 1 := by nlinarith only [le_max_right Mθ 0, hMθ_le1]
      have hΓ_le : η * (C_Γm * (max Mθ 0) ^ 2 * phaseNormSq d (m' - 1) (h t) *
            phaseNuNormSq d γ b (m' - 1) (h t)) ≤
          η * C_Γm * phaseNormSq d m (h t) * phaseNuNormSq d γ b m (h t) := by
        have hm_sub : m' - 1 = m := by dsimp only [m']; omega
        rw [hm_sub]
        have hpn_nn := phaseNormSq_nonneg d m (h t)
        have hpnu_nn := phaseNuNormSq_nonneg hd hγ₀ hγ₁ hb m (h t)
        calc η * (C_Γm * (max Mθ 0) ^ 2 * phaseNormSq d m (h t) *
              phaseNuNormSq d γ b m (h t))
            ≤ η * (C_Γm * 1 * phaseNormSq d m (h t) * phaseNuNormSq d γ b m (h t)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hM_sq hCΓm_nn) hpn_nn)
                  hpnu_nn)
                hη_pos.le
          _ = η * C_Γm * phaseNormSq d m (h t) * phaseNuNormSq d γ b m (h t) := by ring
      have hDm_scaled := mul_le_mul_of_nonneg_left hDm_le hη_pos.le
      linarith only [hlin_t, hlin1, hcnu_le, hΓ_le, hDm_scaled]
    have hgam := microGamTerm_sum_le_tame (N := N) hd hγ₀ hγ₁ hb hθ_m hθ_bd hMθ_le1
      hKgam_nn hKgam hμ_nn (fun k hk ↦ (hμ_bd k hk).2) hμmax_pos.le hcnu_pos hs ht
    have hNN_le : 4 * μmax * K_gam * Real.sqrt (phaseNormSq d N (h t)) ≤ c_nu / 6 := by
      have h1 : phaseNormSq d N (h t) ≤ C₀ * δk1 ^ 2 :=
        (hN_bd t ht).trans (mul_le_mul_of_nonneg_left hh0_bd (by linarith))
      have h2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1)
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * μmax) hKgam_nn)
      exact h2.trans hgam_const_eq
    have hnu_m1_bd : (c_nu / 3 + 4 * μmax * K_gam * Real.sqrt (phaseNormSq d N (h t)) -
          c_nu) * phaseNuNormSq d γ b m' (h t) ≤
        -(c_nu / 2) * phaseNuNormSq d γ b m' (h t) :=
      mul_le_mul_of_nonneg_right (by linarith only [hNN_le])
        (phaseNuNormSq_nonneg hd hγ₀ hγ₁ hb m' (h t))
    have hNm1_le : K₁ * phaseNormSq d m' (h t) * phaseNuNormSq d γ b N (h t) ≤
        (K₁ / C_lo) * E t * phaseNuNormSq d γ b N (h t) := by
      have hE1 : phaseNormSq d m' (h t) ≤ E t / C_lo :=
        (le_div_iff₀ hClo_pos).mpr (by linarith only [(hE_equiv t ht).1])
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hE1 hK₁_nn)
        (phaseNuNormSq_nonneg hd hγ₀ hγ₁ hb N (h t))
      refine h1.trans_eq (by ring)
    have hNm_le : (K₁ + η * C_Γm) * phaseNormSq d m (h t) * phaseNuNormSq d γ b m (h t) ≤
        K₂ * Bk (phaseNormSq d m (h 0)) * phaseNuNormSq d γ b m (h t) := by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hk_bd t ht) hK₂_nn)
        (phaseNuNormSq_nonneg hd hγ₀ hγ₁ hb m (h t))
      dsimp only [K₂]; exact h1
    dsimp only [K₁] at hNm1_le hNm_le
    linarith only [hlin_sum, hgam, hnu_m1_bd, hNm1_le, hNm_le]
  have hE_cont : ContinuousOn E (Set.Icc 0 T) := fun t ht ↦
    (hE_deriv t ht).choose_spec.1.continuousWithinAt
  obtain ⟨tmax, htmax, hE_isMax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT) hE_cont
  let M_E : ℝ := E tmax
  have hM_E_nn : 0 ≤ M_E := hE_nn tmax htmax
  have hE_le_M : ∀ t ∈ Set.Icc (0 : ℝ) T, E t ≤ M_E := fun t ht ↦ hE_isMax ht
  have hh0_mono : phaseNormSq d m (h 0) ≤ phaseNormSq d m' (h 0) :=
    phaseNormSq_mono (Nat.le_succ m) (h 0)
  have hB0_le : Bk (phaseNormSq d m (h 0)) ≤ Bk (phaseNormSq d m' (h 0)) :=
    (hmono_k _ _ (phaseNormSq_nonneg d m (h 0)) hh0_mono).1
  have hI0_le : Ik (phaseNormSq d m (h 0)) ≤ Ik (phaseNormSq d m' (h 0)) :=
    (hmono_k _ _ (phaseNormSq_nonneg d m (h 0)) hh0_mono).2
  have hB0_nn : 0 ≤ Bk (phaseNormSq d m (h 0)) :=
    (hnn_k _ (phaseNormSq_nonneg d m (h 0))).1
  have hI0'_nn : 0 ≤ Ik (phaseNormSq d m' (h 0)) :=
    (hnn_k _ (phaseNormSq_nonneg d m' (h 0))).2
  let g_rhs : ℝ → ℝ := fun s ↦ (K₁ / C_lo) * M_E * phaseNuNormSq d γ b N (h s) +
    K₂ * Bk (phaseNormSq d m (h 0)) * phaseNuNormSq d γ b m (h s)
  have hg_int : IntervalIntegrable g_rhs volume 0 T :=
    (hDN_int.const_mul _).add (hDm_int.const_mul _)
  have hg_int_bd : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∫ s in (0 : ℝ)..t, g_rhs s ≤
        (1 / 2 : ℝ) * M_E + K₂ * Bk (phaseNormSq d m' (h 0)) * Ik (phaseNormSq d m' (h 0)) := by
    intro t ht
    have hg_nn : ∀ s ∈ Set.Icc (0 : ℝ) T, 0 ≤ g_rhs s := fun s _ ↦ by
      have h1 : 0 ≤ (K₁ / C_lo) * M_E * phaseNuNormSq d γ b N (h s) :=
        mul_nonneg (mul_nonneg (div_nonneg hK₁_nn hClo_pos.le) hM_E_nn)
          (phaseNuNormSq_nonneg hd hγ₀ hγ₁ hb N (h s))
      have h2 : 0 ≤ K₂ * Bk (phaseNormSq d m (h 0)) * phaseNuNormSq d γ b m (h s) :=
        mul_nonneg (mul_nonneg hK₂_nn hB0_nn) (phaseNuNormSq_nonneg hd hγ₀ hγ₁ hb m (h s))
      exact add_nonneg h1 h2
    have hle_T : ∫ s in (0 : ℝ)..t, g_rhs s ≤ ∫ s in (0 : ℝ)..T, g_rhs s := by
      have h0t : (0 : ℝ) ≤ t := ht.1
      have htT : t ≤ T := ht.2
      have hi1 := hg_int.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
        (Set.mem_uIcc_of_le ht.1 ht.2))
      have hi2 := hg_int.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le ht.1 ht.2)
        (Set.right_mem_uIcc))
      have hsub := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have hnonneg_tT : 0 ≤ ∫ s in t..T, g_rhs s :=
        intervalIntegral.integral_nonneg htT fun s hs ↦ hg_nn s ⟨h0t.trans hs.1, hs.2⟩
      linarith only [hsub, hnonneg_tT]
    have hT_eq : ∫ s in (0 : ℝ)..T, g_rhs s =
        (K₁ / C_lo) * M_E * (∫ s in (0 : ℝ)..T, phaseNuNormSq d γ b N (h s)) +
          K₂ * Bk (phaseNormSq d m (h 0)) *
            (∫ s in (0 : ℝ)..T, phaseNuNormSq d γ b m (h s)) := by
      simp only [g_rhs]
      rw [intervalIntegral.integral_add (hDN_int.const_mul _) (hDm_int.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hN_term : (K₁ / C_lo) * M_E * (∫ s in (0 : ℝ)..T, phaseNuNormSq d γ b N (h s)) ≤
        (1 / 2 : ℝ) * M_E := by
      have hDN_le : ∫ s in (0 : ℝ)..T, phaseNuNormSq d γ b N (h s) ≤ C₁ * δk1 ^ 2 :=
        hDN_bd.trans (mul_le_mul_of_nonneg_left hh0_bd hC₁.le)
      have h1 := mul_le_mul_of_nonneg_left hDN_le
        (mul_nonneg (div_nonneg hK₁_nn hClo_pos.le) hM_E_nn)
      have h2 : (K₁ / C_lo) * M_E * (C₁ * δk1 ^ 2) =
          ((K₁ / C_lo) * C₁ * δk1 ^ 2) * M_E := by ring
      have h3 := mul_le_mul_of_nonneg_right hC1_delta hM_E_nn
      linarith only [h1, h2, h3]
    have hm_term : K₂ * Bk (phaseNormSq d m (h 0)) *
          (∫ s in (0 : ℝ)..T, phaseNuNormSq d γ b m (h s)) ≤
        K₂ * Bk (phaseNormSq d m' (h 0)) * Ik (phaseNormSq d m' (h 0)) := by
      have h1 := mul_le_mul_of_nonneg_left (hDm_bd.trans hI0_le) (mul_nonneg hK₂_nn hB0_nn)
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB0_le hK₂_nn) hI0'_nn
      exact h1.trans h2
    linarith only [hle_T, hT_eq, hN_term, hm_term]
  have htrunc_step : ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      E t + (c_nu / 2) * ∫ s in (0 : ℝ)..t, truncPhaseNuNormSq d γ b m' n (h s) ≤
        E 0 + ∫ s in (0 : ℝ)..t, g_rhs s := by
    intro n t ht
    let tr : ℝ → ℝ := fun s ↦ (c_nu / 2) * truncPhaseNuNormSq d γ b m' n (h s)
    have htr_cont : ContinuousOn tr (Set.Icc 0 T) :=
      continuousOn_const.mul (continuousOn_truncPhaseNuNormSq hd hγ₀ hγ₁ hb hs m' n)
    have htr_deriv : ∀ s ∈ Set.Icc (0 : ℝ) T, ∃ D,
        HasDerivWithinAt E D (Set.Icc (0 : ℝ) T) s ∧ D + tr s ≤ g_rhs s := by
      intro s hs_mem
      obtain ⟨D, hD, hD_le⟩ := hE_deriv s hs_mem
      have htr_le : truncPhaseNuNormSq d γ b m' n (h s) ≤ phaseNuNormSq d γ b m' (h s) :=
        truncPhaseNuNormSq_le hd hγ₀ hγ₁ hb m' n
          (hs.hasPhaseNuNorm hd hγ₀ hγ₁ hb hs_mem m')
      have htr_mul := mul_le_mul_of_nonneg_left htr_le (half_pos hcnu_pos).le
      have hE_mul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hE_le_M s hs_mem) (div_nonneg hK₁_nn hClo_pos.le))
        (phaseNuNormSq_nonneg hd hγ₀ hγ₁ hb N (h s))
      refine ⟨D, hD, ?_⟩
      dsimp only [tr, g_rhs]
      linarith only [hD_le, htr_mul, hE_mul]
    have hbd := integral_add_trunc_bound hT hE_cont htr_deriv htr_cont hg_int t ht
    dsimp only [tr] at hbd
    rw [intervalIntegral.integral_const_mul] at hbd
    exact hbd
  have hME_le : M_E ≤
      2 * (C_hi * phaseNormSq d m' (h 0) +
        K₂ * Bk (phaseNormSq d m' (h 0)) * Ik (phaseNormSq d m' (h 0))) := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.mpr hT
    have hstep := htrunc_step 0 tmax htmax
    have htr_nn : 0 ≤ (c_nu / 2) *
        ∫ s in (0 : ℝ)..tmax, truncPhaseNuNormSq d γ b m' 0 (h s) :=
      mul_nonneg (half_pos hcnu_pos).le
        (intervalIntegral.integral_nonneg htmax.1 fun s _ ↦
          truncPhaseNuNormSq_nonneg hd hγ₀ hγ₁ hb m' 0 (h s))
    have hE0 := (hE_equiv 0 h0_mem).2
    have hgr := hg_int_bd tmax htmax
    dsimp only [M_E] at *
    linarith only [hstep, htr_nn, hE0, hgr]
  have hm'_bd : ∀ t ∈ Set.Icc (0 : ℝ) T,
      phaseNormSq d m' (h t) ≤ Bk1 (phaseNormSq d m' (h 0)) := by
    intro t ht
    have h1 : phaseNormSq d m' (h t) ≤ M_E / C_lo :=
      (le_div_iff₀ hClo_pos).mpr (by linarith only [(hE_equiv t ht).1, hE_le_M t ht])
    have h2 : M_E / C_lo ≤ Bk1 (phaseNormSq d m' (h 0)) := by
      have hmul := mul_le_mul_of_nonneg_left hME_le (div_nonneg zero_le_one hClo_pos.le)
      refine hmul.trans_eq' (by ring) |>.trans_eq (by dsimp only [Bk1]; ring)
    exact h1.trans h2
  have htrunc_T : ∀ n : ℕ,
      ∫ s in (0 : ℝ)..T, truncPhaseNuNormSq d γ b m' n (h s) ≤
        Ik1 (phaseNormSq d m' (h 0)) := by
    intro n
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.mpr hT
    have hT_mem : T ∈ Set.Icc 0 T := Set.right_mem_Icc.mpr hT
    have hstep := htrunc_step n T hT_mem
    have hET := hE_nn T hT_mem
    have hE0 := (hE_equiv 0 h0_mem).2
    have hgr := hg_int_bd T hT_mem
    have hcore : (c_nu / 2) * ∫ s in (0 : ℝ)..T, truncPhaseNuNormSq d γ b m' n (h s) ≤
        2 * (C_hi * phaseNormSq d m' (h 0) +
          K₂ * Bk (phaseNormSq d m' (h 0)) * Ik (phaseNormSq d m' (h 0))) := by
      linarith only [hstep, hET, hE0, hgr, hME_le]
    calc ∫ s in (0 : ℝ)..T, truncPhaseNuNormSq d γ b m' n (h s)
        ≤ (2 * (C_hi * phaseNormSq d m' (h 0) +
            K₂ * Bk (phaseNormSq d m' (h 0)) * Ik (phaseNormSq d m' (h 0)))) / (c_nu / 2) :=
          (le_div_iff₀' (half_pos hcnu_pos)).mpr hcore
      _ = Ik1 (phaseNormSq d m' (h 0)) := by dsimp only [Ik1]; ring
  have hnu_int := intervalIntegrable_phaseNuNormSq_of_deriv_bound hd hγ₀ hγ₁ hb hT
    (hnn_k1 _ (phaseNormSq_nonneg d m' (h 0))).2 hs m' htrunc_T
  exact ⟨hm'_bd, hnu_int.1, hnu_int.2⟩

/-- Global-in-`T` inductive tame `H^m` (`m ≥ N`) energy and `ν`-dissipation bounds,
uniform in radial cutoffs `θ` with `|θ w| ≤ Mθ ≤ 1`, assuming smallness only in `H^N`. -/
theorem exists_hypo_tame_bounds {d N m : ℕ} (hd : 2 ≤ d) (hN : d + 2 ≤ N)
    (hm : N ≤ m) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ (δ : ℝ) (B I : ℝ → ℝ),
      0 < δ ∧
      (∀ x y : ℝ, 0 ≤ x → x ≤ y → B x ≤ B y ∧ I x ≤ I y) ∧
      (∀ x : ℝ, 0 ≤ x → 0 ≤ B x ∧ 0 ≤ I x) ∧
      ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ} {Mθ T : ℝ}
        {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        Measurable θ → (∀ w, |θ w| ≤ Mθ) →
        (∀ w₁ w₂ : EuclideanSpace ℝ (Fin d),
          ‖w₁‖ = ‖w₂‖ → θ w₁ = θ w₂) →
        Mθ ≤ 1 → 0 ≤ T → IsGuoApproxPdeSolOn d γ b θ T h →
        (∀ j : Fin (d + 2),
          (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            h 0 q.1 q.2 * guoBasis d j q.2) = 0) →
        phaseNormSq d N (h 0) ≤ δ ^ 2 →
        (∀ t ∈ Set.Icc (0 : ℝ) T,
          phaseNormSq d m (h t) ≤ B (phaseNormSq d m (h 0))) ∧
        IntervalIntegrable (fun s ↦ phaseNuNormSq d γ b m (h s)) volume 0 T ∧
        (∫ s in (0 : ℝ)..T, phaseNuNormSq d γ b m (h s)) ≤
          I (phaseNormSq d m (h 0)) := by
  obtain ⟨δN, C₀, C₁, lam₀, hδN_pos, hC₀_ge1, hC₁_pos, hlam₀_pos, hHN_full⟩ :=
    exists_hypo_H_N_bounds hd hN hγ₀ hγ₁ hb
  have hHN : ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ} {Mθ T : ℝ}
      {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
      Measurable θ → (∀ w, |θ w| ≤ Mθ) →
      (∀ w₁ w₂ : EuclideanSpace ℝ (Fin d),
        ‖w₁‖ = ‖w₂‖ → θ w₁ = θ w₂) →
      Mθ ≤ 1 → 0 ≤ T → IsGuoApproxPdeSolOn d γ b θ T h →
      (∀ j : Fin (d + 2),
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          h 0 q.1 q.2 * guoBasis d j q.2) = 0) →
      phaseNormSq d N (h 0) ≤ δN ^ 2 →
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        phaseNormSq d N (h t) ≤ C₀ * phaseNormSq d N (h 0)) ∧
      IntervalIntegrable (fun s ↦ phaseNuNormSq d γ b N (h s)) volume 0 T ∧
      (∫ s in (0 : ℝ)..T, phaseNuNormSq d γ b N (h s)) ≤ C₁ * phaseNormSq d N (h 0) := by
    intro θ Mθ T h hθ_m hθ_bd hθ_rad hMθ hT hs h0 hh0
    obtain ⟨hdec, hint, hbd⟩ := hHN_full hθ_m hθ_bd hθ_rad hMθ hT hs h0 hh0
    refine ⟨fun t ht ↦ ?_, hint, hbd⟩
    have hexp : Real.exp (-lam₀ * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith only [hlam₀_pos, ht.1])
    calc phaseNormSq d N (h t)
        ≤ C₀ * Real.exp (-lam₀ * t) * phaseNormSq d N (h 0) := hdec t ht
      _ ≤ C₀ * 1 * phaseNormSq d N (h 0) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp (by linarith))
            (phaseNormSq_nonneg d N (h 0))
      _ = C₀ * phaseNormSq d N (h 0) := by ring
  have hbase : ∀ k : ℕ, ∃ (δ : ℝ) (B I : ℝ → ℝ),
      0 < δ ∧
      (∀ x y : ℝ, 0 ≤ x → x ≤ y → B x ≤ B y ∧ I x ≤ I y) ∧
      (∀ x : ℝ, 0 ≤ x → 0 ≤ B x ∧ 0 ≤ I x) ∧
      ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ} {Mθ T : ℝ}
        {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        Measurable θ → (∀ w, |θ w| ≤ Mθ) →
        (∀ w₁ w₂ : EuclideanSpace ℝ (Fin d),
          ‖w₁‖ = ‖w₂‖ → θ w₁ = θ w₂) →
        Mθ ≤ 1 → 0 ≤ T → IsGuoApproxPdeSolOn d γ b θ T h →
        (∀ j : Fin (d + 2),
          (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            h 0 q.1 q.2 * guoBasis d j q.2) = 0) →
        phaseNormSq d N (h 0) ≤ δ ^ 2 →
        (∀ t ∈ Set.Icc (0 : ℝ) T,
          phaseNormSq d (N + k) (h t) ≤ B (phaseNormSq d (N + k) (h 0))) ∧
        IntervalIntegrable (fun s ↦ phaseNuNormSq d γ b (N + k) (h s)) volume 0 T ∧
        (∫ s in (0 : ℝ)..T, phaseNuNormSq d γ b (N + k) (h s)) ≤
          I (phaseNormSq d (N + k) (h 0)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨δN, (fun x ↦ C₀ * x), (fun x ↦ C₁ * x), hδN_pos,
        (fun x y _ hxy ↦ ⟨mul_le_mul_of_nonneg_left hxy (by linarith),
          mul_le_mul_of_nonneg_left hxy hC₁_pos.le⟩),
        (fun x hx ↦ ⟨mul_nonneg (by linarith) hx, mul_nonneg hC₁_pos.le hx⟩), ?_⟩
      intro θ Mθ T h
      simpa only [Nat.add_zero] using hHN (θ := θ) (Mθ := Mθ) (T := T) (h := h)
    | succ k ih =>
      obtain ⟨δk, Bk, Ik, hδk, hmono_k, hnn_k, hIH⟩ := ih
      simpa only [Nat.add_assoc] using
        exists_hypo_tame_succ hd hN (Nat.le_add_right N k) hγ₀ hγ₁ hb
          hδN_pos hC₀_ge1 hC₁_pos hHN hδk hmono_k hnn_k hIH
  obtain ⟨δ, B, I, hδ, hmono, hnn, hres⟩ := hbase (m - N)
  have hm_eq : N + (m - N) = m := Nat.add_sub_of_le hm
  rw [hm_eq] at hres
  exact ⟨δ, B, I, hδ, hmono, hnn, hres⟩

end TameHypoBounds

end MeasureTheory
