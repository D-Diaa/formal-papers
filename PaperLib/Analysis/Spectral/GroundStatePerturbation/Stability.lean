/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.GroundStatePerturbation.Basic

import TauCeti.Analysis.InnerProductSpace.LinearPMap.KatoRellich
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SpectralGap

/-!
# Perturbation Stability of Simple Ground States, Spectral Gaps, and Reduced Resolvents

Quantitative perturbation stability for isolated simple ground states, spectral gaps (`≥ Δ₁ / 2`),
ground-state eigenvectors in `H` and `D(A^{1/2})`, and reduced-resolvent Lipschitz difference
estimates in unweighted and `A^{1/2}`-weighted norms.

## Main declarations

* `LinearPMap.norm_le_rpow_half_of_hasLowerBound_one`,
  `LinearPMap.isSelfAdjoint_add_of_rpow_half_bound`: coercivity norm domination and Kato–Rellich
  self-adjointness for `A^{1/2}`-bounded perturbations.
* `LinearPMap.exists_simpleGroundState_of_coupling`,
  `LinearPMap.exists_simpleGroundState_of_sesquilinearForm`,
  `LinearPMap.exists_simpleGroundState_add_of_rpow_half_bound`: stability of simple ground states,
  spectral gaps, and ground-state vectors in `H` and `D(A^{1/2})`.
* `LinearPMap.inner_reducedResolvent_sub_reducedResolvent`,
  `LinearPMap.reducedResolvent_sub_bounds_of_coupling`: exact reduced-resolvent difference formula
  and Lipschitz bounds for `‖R₁ - R₂‖`, `‖A^{1/2} (R₁ - R₂)‖`, and `‖A^{1/2} (R₁ - R₂) A^{1/2}‖`.
-/

public section
noncomputable section

open Complex MeasureTheory Filter Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal NNReal

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section PerturbationStability

omit [CompleteSpace H] in
private lemma norm_sq_eq_norm_inner_self (x : H) : ‖x‖ ^ 2 = ‖⟪x, x⟫_ℂ‖ := by
  simp [inner_self_eq_norm_sq_to_K]

omit [CompleteSpace H] in
private lemma re_inner_le_mul_norm (x y : H) : (⟪x, y⟫_ℂ).re ≤ ‖x‖ * ‖y‖ :=
  (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm x y))

omit [CompleteSpace H] in
private lemma neg_mul_norm_le_re_inner (x y : H) : -(‖x‖ * ‖y‖) ≤ (⟪x, y⟫_ℂ).re := by
  have h := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm x y); linarith [(abs_le.mp h).1]

omit [CompleteSpace H] in
private lemma re_inner_smul_self (c : ℝ) (x : H) : (⟪x, (c : ℂ) • x⟫_ℂ).re = c * ‖x‖ ^ 2 := by
  rw [inner_smul_right, Complex.re_ofReal_mul, ← RCLike.re_to_complex,
    ← InnerProductSpace.norm_sq_eq_re_inner]

omit [CompleteSpace H] in
private lemma re_ofReal_mul_inner_self (c : ℝ) (x : H) :
    ((c : ℂ) * ⟪x, x⟫_ℂ).re = c * ‖x‖ ^ 2 := by rw [← inner_smul_right, re_inner_smul_self]

private lemma clm_inner_symm {B : H →L[ℂ] H} (hB : IsSelfAdjoint B) (x y : H) :
    ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ := hB.isSymmetric x y

private lemma pvm_proj_comm_resolvent {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {B : Set ℝ}
    (hB : MeasurableSet B) (x : H) : (T.spectralPVM hT).proj B hB (T.resolvent (-Complex.I) x) =
      T.resolvent (-Complex.I) ((T.spectralPVM hT).proj B hB x) := by
  have hne : (-Complex.I).im ≠ 0 := by simp
  rw [← (T.spectralPVM hT).integral_indicator hB, ← spectralPVM_resolvent hT hne]
  change ((T.spectralPVM hT).integral _ * (T.spectralPVM hT).integral _) x =
    ((T.spectralPVM hT).integral _ * (T.spectralPVM hT).integral _) x
  rw [← map_mul, ← map_mul, mul_comm]

/-- If `A ≥ 1` is self-adjoint, then `‖u‖ ≤ ‖A^{1/2} u‖` on `D(A^{1/2})`. -/
theorem norm_le_rpow_half_of_hasLowerBound_one {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (hA1 : A.HasLowerBound 1) (u : (A.rpow hA hA_nn (1 / 2)).domain) :
    ‖(u : H)‖ ≤ ‖A.rpow hA hA_nn (1 / 2) u‖ := by
  have h0 : (A.spectralPVM hA).proj (Set.Ici (1 : ℝ))ᶜ measurableSet_Ici.compl = 0 := by
    rw [(A.spectralPVM hA).proj_congr Set.compl_Ici measurableSet_Ici.compl measurableSet_Iio]
    exact (hasLowerBound_iff_spectralPVM_proj_Iio_eq_zero hA 1).mp hA1
  have hae : ∀ᶠ r in (A.spectralPVM hA).ae, r ∈ Set.Ici (1 : ℝ) := by
    have h := ((A.spectralPVM hA).proj_eq_zero_iff_compl_mem_ae (Set.Ici (1 : ℝ))ᶜ
      measurableSet_Ici.compl).mp h0
    rwa [compl_compl] at h
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_; rw [norm_sq_rpow_apply]
  simpa [integral_const, smul_eq_mul, (A.spectralPVM hA).diag_real_univ] using
    integral_mono_ae (integrable_const (1 : ℝ))
      ((mem_rpow_domain_iff hA hA_nn (1 / 2) (u : H)).mp u.2)
      (((A.spectralPVM hA).ae_diag_of_ae (u : H) hae).mono fun r (hr : (1 : ℝ) ≤ r) ↦ by
        dsimp only; rw [← Real.rpow_natCast (max r 0 ^ (1 / 2 : ℝ)) 2,
          ← Real.rpow_mul (le_max_right r 0), show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num,
          Real.rpow_one]; exact hr.trans (le_max_left r 0))

/-- **Kato–Rellich self-adjointness for `A^{1/2}`-bounded perturbations (`δ < √(2 c₁)`).** -/
theorem isSelfAdjoint_add_of_rpow_half_bound {T₁ V A : H →ₗ.[ℂ] H}
    (hT₁ : IsSelfAdjoint T₁) (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative)
    (hdom₁ : T₁.domain ≤ (A.rpow hA hA_nn (1 / 2)).domain)
    {c₁ C₁ δ : ℝ} (hc₁ : 0 < c₁) (hδ : 0 ≤ δ) (hδ_lt : δ < Real.sqrt (2 * c₁))
    (hcoer₁ : ∀ u : T₁.domain, c₁ * ‖A.rpow hA hA_nn (1 / 2) ⟨(u : H), hdom₁ u.2⟩‖ ^ 2 ≤
      (⟪(u : H), T₁ u⟫_ℂ).re + C₁ * ‖(u : H)‖ ^ 2)
    (hV_sym : V.IsFormalAdjoint V) (hV_dom : T₁.domain ≤ V.domain)
    (hV_bd : ∀ u : T₁.domain, ‖V ⟨(u : H), hV_dom u.2⟩‖ ≤
      δ * ‖A.rpow hA hA_nn (1 / 2) ⟨(u : H), hdom₁ u.2⟩‖) : IsSelfAdjoint (T₁ + V) := by
  set a : ℝ := δ * Real.sqrt (c₁⁻¹ * (|C₁| + 1 / 2)); set b : ℝ := δ / Real.sqrt (2 * c₁)
  refine hT₁.add_of_isRelativelyBounded hV_sym (a := a) (b := b) ⟨hV_dom, fun u ↦ ?_⟩
    ((div_lt_one (Real.sqrt_pos.mpr (by positivity))).mpr hδ_lt)
  have hre : (⟪(u : H), T₁ u⟫_ℂ).re ≤ (1 / 2) * ‖(u : H)‖ ^ 2 + (1 / 2) * ‖T₁ u‖ ^ 2 := by
    have hcs := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (u : H) (T₁ u))
    nlinarith [(abs_le.mp hcs).2, sq_nonneg (‖(u : H)‖ - ‖T₁ u‖)]
  have h1 : c₁ * ‖A.rpow hA hA_nn (1 / 2) ⟨(u : H), hdom₁ u.2⟩‖ ^ 2 ≤
      (|C₁| + 1 / 2) * ‖(u : H)‖ ^ 2 + (1 / 2) * ‖T₁ u‖ ^ 2 := by
    linarith [hcoer₁ u, mul_le_mul_of_nonneg_right (le_abs_self C₁) (sq_nonneg ‖(u : H)‖)]
  have h2 := ((le_inv_mul_iff₀ hc₁).mpr h1).trans_eq
    (show c₁⁻¹ * ((|C₁| + 1 / 2) * ‖(u : H)‖ ^ 2 + (1 / 2) * ‖T₁ u‖ ^ 2) =
      c₁⁻¹ * (|C₁| + 1 / 2) * ‖(u : H)‖ ^ 2 + (2 * c₁)⁻¹ * ‖T₁ u‖ ^ 2 by ring)
  have hAh : ‖A.rpow hA hA_nn (1 / 2) ⟨(u : H), hdom₁ u.2⟩‖ ≤
      Real.sqrt (c₁⁻¹ * (|C₁| + 1 / 2)) * ‖(u : H)‖ + (Real.sqrt (2 * c₁))⁻¹ * ‖T₁ u‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (h2.trans ?_)
    have hsq1 : (Real.sqrt (c₁⁻¹ * (|C₁| + 1 / 2))) ^ 2 = c₁⁻¹ * (|C₁| + 1 / 2) :=
      Real.sq_sqrt (by positivity)
    have hsq2 : ((Real.sqrt (2 * c₁))⁻¹) ^ 2 = (2 * c₁)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (by positivity)]
    have hcr : 0 ≤ 2 * (Real.sqrt (c₁⁻¹ * (|C₁| + 1 / 2)) * ‖(u : H)‖) *
        ((Real.sqrt (2 * c₁))⁻¹ * ‖T₁ u‖) := by positivity
    nlinarith
  exact (hV_bd u).trans ((mul_le_mul_of_nonneg_left hAh hδ).trans_eq (by dsimp [a, b]; ring))

private lemma realSpectrum_subset_of_coupling {A T₁ T₂ : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative) (hT₁ : IsSelfAdjoint T₁)
    (hT₂ : IsSelfAdjoint T₂) (hdom₁ : T₁.domain ≤ (A.rpow hA hA_nn (1 / 2)).domain)
    (hdom₂ : T₂.domain ≤ (A.rpow hA hA_nn (1 / 2)).domain)
    {c₁ C₁ e₁ Δ₁ δ : ℝ} (hc₁ : 0 < c₁) (hΔ₁ : 0 < Δ₁) (hδ : 0 ≤ δ)
    (hgap₁ : T₁.HasSpectralGapAt hT₁ e₁ Δ₁)
    (hcoer₁ : ∀ u : T₁.domain, c₁ * ‖A.rpow hA hA_nn (1 / 2) ⟨(u : H), hdom₁ u.2⟩‖ ^ 2 ≤
      (⟪(u : H), T₁ u⟫_ℂ).re + C₁ * ‖(u : H)‖ ^ 2)
    (hcoer₂ : ∀ u : T₂.domain, c₁ * ‖A.rpow hA hA_nn (1 / 2) ⟨(u : H), hdom₂ u.2⟩‖ ^ 2 ≤
      (⟪(u : H), T₂ u⟫_ℂ).re + C₁ * ‖(u : H)‖ ^ 2)
    (hcoupl : ∀ (u₁ : T₁.domain) (u₂ : T₂.domain),
      ‖⟪(u₁ : H), T₂ u₂⟫_ℂ - ⟪T₁ u₁, (u₂ : H)⟫_ℂ‖ ≤
        δ * ‖A.rpow hA hA_nn (1 / 2) ⟨(u₁ : H), hdom₁ u₁.2⟩‖ *
          ‖A.rpow hA hA_nn (1 / 2) ⟨(u₂ : H), hdom₂ u₂.2⟩‖)
    {B₀ M₁ : ℝ} (hB₀_pos : 0 < B₀) (hB₀_ge : e₁ + 3 * Δ₁ / 4 + C₁ ≤ B₀)
    (hM₁_ge : Real.sqrt (c₁⁻¹ * (16 * B₀ * Δ₁⁻¹ ^ 2 + 4 * Δ₁⁻¹)) ≤ M₁)
    (hδM1 : δ * M₁ ≤ Real.sqrt (c₁ / (2 * B₀))) (hδM2 : δ * M₁ ≤ Real.sqrt c₁) :
    T₂.realSpectrum ⊆ Set.Icc (e₁ - Δ₁ / 4) (e₁ + Δ₁ / 4) ∪ Set.Ici (e₁ + 3 * Δ₁ / 4) := by
  set Ah := A.rpow hA hA_nn (1 / 2); intro r hrS; by_contra hnot
  simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici, not_or, not_and_or, not_le] at hnot
  have hr_gap₁ : ∀ t : ℝ, |t - r| < Δ₁ / 4 → (t : ℂ) ∉ T₁.spectrum := fun t htr htS ↦ by
    rcases (hasSpectralGapAt_iff_realSpectrum_subset hT₁ e₁ Δ₁).mp hgap₁
        (mem_realSpectrum_iff.mpr htS) with rfl | hge
    · rcases hnot.1 with hlt | hgt <;> linarith [(abs_lt.mp htr).1, (abs_lt.mp htr).2]
    · change e₁ + Δ₁ ≤ t at hge
      rcases hnot.1 with hlt | hgt <;> linarith [(abs_lt.mp htr).1, (abs_lt.mp htr).2, hnot.2]
  have hr_res₁ : (r : ℂ) ∈ T₁.resolventSet := by
    by_contra hnr
    exact hr_gap₁ r (by simp [show 0 < Δ₁ / 4 by positivity]) ((T₁.mem_spectrum_iff _).mpr hnr)
  have hR₁_norm : ‖T₁.resolvent (r : ℂ)‖ ≤ 4 * Δ₁⁻¹ :=
    (hT₁.norm_resolvent_le_of_spectrum_gap (by positivity : 0 < Δ₁ / 4) hr_gap₁).trans_eq (by ring)
  have hrC₁ : r + C₁ ≤ B₀ := by
    have hr_ub : r ≤ e₁ + 3 * Δ₁ / 4 := by rcases hnot.1 with hlt | _ <;> linarith [hnot.2]
    linarith
  have hM₁_nn : 0 ≤ M₁ := (Real.sqrt_nonneg _).trans hM₁_ge
  have hsq1 : (δ * M₁) ^ 2 * B₀ ≤ c₁ / 2 := by
    have h := pow_le_pow_left₀ (mul_nonneg hδ hM₁_nn) hδM1 2; rw [Real.sq_sqrt (by positivity)] at h
    exact (mul_le_mul_of_nonneg_right h hB₀_pos.le).trans_eq (by field_simp [hB₀_pos.ne'])
  have hsq2 : (δ * M₁) ^ 2 ≤ c₁ := by
    simpa [Real.sq_sqrt hc₁.le] using pow_le_pow_left₀ (mul_nonneg hδ hM₁_nn) hδM2 2
  have hr_res₂ : (r : ℂ) ∈ T₂.resolventSet := by
    refine hT₂.mem_resolventSet_of_norm_le
      (by positivity : 0 < (4 * (4 * Δ₁⁻¹ + 1 / 2))⁻¹) fun v ↦ ?_
    by_cases hv0 : (v : H) = 0
    · simp [hv0]
    · set y : H := (r : ℂ) • (v : H) - T₂ v; set w_H : H := T₁.resolvent (r : ℂ) (v : H)
      set w : T₁.domain := ⟨w_H, resolvent_mem_domain hr_res₁ (v : H)⟩
      have hTw : T₁ w = (r : ℂ) • w_H - (v : H) := apply_resolvent hr_res₁ (v : H)
      have hw_le : ‖w_H‖ ≤ 4 * Δ₁⁻¹ * ‖(v : H)‖ := ((T₁.resolvent (r : ℂ)).le_opNorm (v : H)).trans
        (mul_le_mul_of_nonneg_right hR₁_norm (norm_nonneg _))
      have hAhw : ‖Ah ⟨w_H, hdom₁ w.2⟩‖ ≤ M₁ * ‖(v : H)‖ := by
        have hc_w := hcoer₁ w; dsimp [w] at hc_w
        rw [hTw, inner_sub_right, Complex.sub_re, re_inner_smul_self] at hc_w
        have hwv : -(4 * Δ₁⁻¹ * ‖(v : H)‖ ^ 2) ≤ (⟪w_H, (v : H)⟫_ℂ).re := by
          linarith [neg_mul_norm_le_re_inner w_H (v : H),
            mul_le_mul_of_nonneg_right hw_le (norm_nonneg (v : H))]
        have hrc_w : (r + C₁) * ‖w_H‖ ^ 2 ≤ B₀ * (4 * Δ₁⁻¹ * ‖(v : H)‖) ^ 2 :=
          (mul_le_mul_of_nonneg_right hrC₁ (sq_nonneg _)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw_le 2) hB₀_pos.le)
        have hsum_w : c₁ * ‖Ah ⟨w_H, hdom₁ w.2⟩‖ ^ 2 ≤
            (16 * B₀ * Δ₁⁻¹ ^ 2 + 4 * Δ₁⁻¹) * ‖(v : H)‖ ^ 2 := by nlinarith
        have hsq_w : ‖Ah ⟨w_H, hdom₁ w.2⟩‖ ^ 2 ≤
            (Real.sqrt (c₁⁻¹ * (16 * B₀ * Δ₁⁻¹ ^ 2 + 4 * Δ₁⁻¹)) * ‖(v : H)‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          exact ((le_inv_mul_iff₀ hc₁).mpr hsum_w).trans_eq (by ring)
        exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_w).trans
          (mul_le_mul_of_nonneg_right hM₁_ge (norm_nonneg _))
      have hAhv_sq : c₁ * ‖Ah ⟨(v : H), hdom₂ v.2⟩‖ ^ 2 ≤ B₀ * ‖(v : H)‖ ^ 2 + ‖(v : H)‖ * ‖y‖ := by
        have hc_v := hcoer₂ v
        rw [show T₂ v = (r : ℂ) • (v : H) - y by simp [y], inner_sub_right, Complex.sub_re,
          re_inner_smul_self] at hc_v
        linarith [neg_mul_norm_le_re_inner (v : H) y,
          mul_le_mul_of_nonneg_right hrC₁ (sq_nonneg ‖(v : H)‖)]
      have hid : ⟪(v : H), (v : H)⟫_ℂ = ⟪w_H, y⟫_ℂ + (⟪w_H, T₂ v⟫_ℂ - ⟪T₁ w, (v : H)⟫_ℂ) := by
        dsimp only [y]; rw [hTw, inner_sub_right, inner_sub_left, inner_smul_right,
          inner_smul_left, Complex.conj_ofReal]; ring
      have hnorm_v2 : ‖(v : H)‖ ^ 2 ≤ 4 * Δ₁⁻¹ * ‖(v : H)‖ * ‖y‖ +
          δ * M₁ * ‖(v : H)‖ * ‖Ah ⟨(v : H), hdom₂ v.2⟩‖ := by
        rw [norm_sq_eq_norm_inner_self, hid]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · exact (norm_inner_le_norm _ _).trans
            ((mul_le_mul_of_nonneg_right hw_le (norm_nonneg y)).trans_eq (by ring))
        · exact (hcoupl w v).trans ((mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hAhw hδ) (norm_nonneg _)).trans_eq (by ring))
      have hy2 : c₁ * ((δ * M₁) ^ 2 * ‖Ah ⟨(v : H), hdom₂ v.2⟩‖ ^ 2) ≤
          c₁ * ((1 / 2) * ‖(v : H)‖ ^ 2 + ‖(v : H)‖ * ‖y‖) := by
        calc c₁ * ((δ * M₁) ^ 2 * ‖Ah ⟨(v : H), hdom₂ v.2⟩‖ ^ 2)
            = (δ * M₁) ^ 2 * (c₁ * ‖Ah ⟨(v : H), hdom₂ v.2⟩‖ ^ 2) := by ring
          _ ≤ ((δ * M₁) ^ 2 * B₀) * ‖(v : H)‖ ^ 2 + (δ * M₁) ^ 2 * (‖(v : H)‖ * ‖y‖) :=
              (mul_le_mul_of_nonneg_left hAhv_sq (sq_nonneg _)).trans_eq (by ring)
          _ ≤ c₁ * ((1 / 2) * ‖(v : H)‖ ^ 2 + ‖(v : H)‖ * ‖y‖) :=
              (add_le_add (mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _))
                (mul_le_mul_of_nonneg_right hsq2 (by positivity))).trans_eq (by ring)
      have hyoung : δ * M₁ * ‖(v : H)‖ * ‖Ah ⟨(v : H), hdom₂ v.2⟩‖ ≤
          (3 / 4) * ‖(v : H)‖ ^ 2 + (1 / 2) * ‖(v : H)‖ * ‖y‖ := by
        nlinarith [sq_nonneg (‖(v : H)‖ - δ * M₁ * ‖Ah ⟨(v : H), hdom₂ v.2⟩‖),
          (mul_le_mul_iff_right₀ hc₁).mp hy2]
      have hmul_y : (1 / 4) * ‖(v : H)‖ ≤ (4 * Δ₁⁻¹ + 1 / 2) * ‖y‖ :=
        le_of_mul_le_mul_left (by nlinarith : ‖(v : H)‖ * ((1 / 4) * ‖(v : H)‖) ≤
          ‖(v : H)‖ * ((4 * Δ₁⁻¹ + 1 / 2) * ‖y‖)) (norm_pos_iff.mpr hv0)
      exact (inv_mul_le_iff₀ (by positivity : 0 < 4 * (4 * Δ₁⁻¹ + 1 / 2))).mpr (by linarith)
  exact ((T₂.mem_spectrum_iff (r : ℂ)).mp (mem_realSpectrum_iff.mp hrS)) hr_res₂

private lemma eig_and_gap_of_rank1_proj [Nontrivial H] {T₂ : H →ₗ.[ℂ] H} (hT₂ : IsSelfAdjoint T₂)
    {e₁ Δ₁ : ℝ} (hΔ₁ : 0 < Δ₁) (hspec₂ : T₂.realSpectrum ⊆
      Set.Icc (e₁ - Δ₁ / 4) (e₁ + Δ₁ / 4) ∪ Set.Ici (e₁ + 3 * Δ₁ / 4))
    {ψ₂_H : H} (hψ₂_norm : ‖ψ₂_H‖ = 1)
    (hP₂_rank1 : ∀ x : H, (T₂.spectralPVM hT₂).proj (Set.Icc (e₁ - Δ₁ / 4) (e₁ + Δ₁ / 4))
      measurableSet_Icc x = ⟪ψ₂_H, x⟫_ℂ • ψ₂_H) :
    ∃ hdom : ψ₂_H ∈ T₂.domain, T₂.IsSimpleGroundState ⟨ψ₂_H, hdom⟩ ∧
      T₂.HasSpectralGapAt hT₂ T₂.groundEnergy (Δ₁ / 2) ∧
      T₂.groundEnergy ∈ Set.Icc (e₁ - Δ₁ / 4) (e₁ + Δ₁ / 4) := by
  set I_low := Set.Icc (e₁ - Δ₁ / 4) (e₁ + Δ₁ / 4)
  have hI_low : MeasurableSet I_low := measurableSet_Icc
  set P₂ := (T₂.spectralPVM hT₂).proj I_low hI_low
  have hP₂_ψ₂ : P₂ ψ₂_H = ψ₂_H := by rw [hP₂_rank1, inner_self_eq_norm_sq_to_K, hψ₂_norm]; simp
  have hψ₂_dom : ψ₂_H ∈ T₂.domain := hP₂_ψ₂ ▸ proj_mem_domain_of_subset_Icc hT₂ hI_low
    (N := |e₁| + Δ₁ / 4) (fun r hr ↦
      ⟨by linarith [hr.1, neg_abs_le e₁], by linarith [hr.2, le_abs_self e₁]⟩) ψ₂_H
  set ψ₂ : T₂.domain := ⟨ψ₂_H, hψ₂_dom⟩
  obtain ⟨μ, hμ_ne, hRψ₂⟩ : ∃ μ : ℂ, μ ≠ 0 ∧ T₂.resolvent (-Complex.I) ψ₂_H = μ • ψ₂_H := by
    set z := T₂.resolvent (-Complex.I) ψ₂_H
    have hPz : P₂ z = z := by
      dsimp [z, P₂]; rw [pvm_proj_comm_resolvent hT₂ hI_low ψ₂_H, hP₂_ψ₂]
    refine ⟨⟪ψ₂_H, z⟫_ℂ, fun hμ0 ↦ ?_, hPz.symm.trans (hP₂_rank1 z)⟩
    have hz0 : z = 0 := by rw [hPz.symm.trans (hP₂_rank1 z), hμ0, zero_smul]
    have happ := apply_resolvent hT₂.neg_I_mem_resolventSet ψ₂_H
    rw [show (⟨z, resolvent_mem_domain hT₂.neg_I_mem_resolventSet ψ₂_H⟩ : T₂.domain) = 0 from
      Subtype.ext hz0, map_zero] at happ
    have hψ0 : ψ₂_H = 0 := by simpa [z, hz0] using happ.symm
    rw [hψ0, norm_zero] at hψ₂_norm; norm_num at hψ₂_norm
  have hT₂_eig_c : T₂ ψ₂ = (-Complex.I - μ⁻¹) • ψ₂_H := by
    have happ := apply_resolvent hT₂.neg_I_mem_resolventSet ψ₂_H
    rw [show (⟨T₂.resolvent (-Complex.I) ψ₂_H,
      resolvent_mem_domain hT₂.neg_I_mem_resolventSet ψ₂_H⟩ : T₂.domain) = μ • ψ₂ from
      Subtype.ext hRψ₂, map_smul, hRψ₂] at happ
    have h1 := congrArg (μ⁻¹ • ·) happ; rw [inv_smul_smul₀ hμ_ne] at h1
    rw [h1, smul_sub, smul_smul, smul_smul, mul_comm μ⁻¹ (-Complex.I), mul_assoc,
      inv_mul_cancel₀ hμ_ne, mul_one, sub_smul]
  set e₂' : ℝ := (⟪ψ₂_H, T₂ ψ₂⟫_ℂ).re
  have hT₂_eig : T₂ ψ₂ = (e₂' : ℂ) • ψ₂_H := by
    have him0 : (⟪ψ₂_H, T₂ ψ₂⟫_ℂ).im = 0 := by
      have h := congrArg Complex.im (inner_conj_symm (T₂ ψ₂) ψ₂_H)
      rw [← (hT₂.isFormalAdjoint ψ₂ ψ₂).symm, Complex.conj_im] at h; linarith
    have h1 : ⟪ψ₂_H, T₂ ψ₂⟫_ℂ = -Complex.I - μ⁻¹ := by
      rw [hT₂_eig_c, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ₂_norm]; simp
    rwa [show -Complex.I - μ⁻¹ = (e₂' : ℂ) from
      Complex.ext (by simp [e₂', ← h1]) (by simp [← h1, him0])] at hT₂_eig_c
  have hP_s_ψ₂ : (T₂.spectralPVM hT₂).proj {e₂'} (measurableSet_singleton e₂') ψ₂_H = ψ₂_H :=
    (spectralPVM_proj_singleton_eq_self_iff hT₂ e₂' ψ₂_H).mpr ⟨hψ₂_dom, hT₂_eig⟩
  have he₂'_mem : e₂' ∈ I_low := by
    by_contra hnot_mem
    have hdisj : ({e₂'} ∩ I_low : Set ℝ) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun r ⟨h1, h2⟩ ↦
      hnot_mem (Set.mem_singleton_iff.mp h1 ▸ h2)
    have h0 : ψ₂_H = 0 := by
      calc ψ₂_H = (T₂.spectralPVM hT₂).proj {e₂'} (measurableSet_singleton e₂') (P₂ ψ₂_H) := by
            rw [hP₂_ψ₂, hP_s_ψ₂]
        _ = (T₂.spectralPVM hT₂).proj ({e₂'} ∩ I_low)
              ((measurableSet_singleton e₂').inter hI_low) ψ₂_H := by
            rw [← mul_apply_eq_comp, (T₂.spectralPVM hT₂).proj_inter]
        _ = 0 := by
            rw [(T₂.spectralPVM hT₂).proj_congr hdisj _ MeasurableSet.empty,
              (T₂.spectralPVM hT₂).proj_empty, _root_.zero_apply]
    rw [h0, norm_zero] at hψ₂_norm; norm_num at hψ₂_norm
  have hdiff_proj : (T₂.spectralPVM hT₂).proj (I_low \ {e₂'})
      (hI_low.diff (measurableSet_singleton e₂')) = 0 := by
    ext x; set z := (T₂.spectralPVM hT₂).proj (I_low \ {e₂'})
      (hI_low.diff (measurableSet_singleton e₂')) x
    have hPz : P₂ z = z := by
      dsimp [P₂, z]; rw [← mul_apply_eq_comp, (T₂.spectralPVM hT₂).proj_mul_eq_right_of_subset
        Set.sdiff_subset (hI_low.diff (measurableSet_singleton e₂')) hI_low]
    have hin0 : ⟪ψ₂_H, z⟫_ℂ = 0 := by
      rw [← hP_s_ψ₂, clm_inner_symm ((T₂.spectralPVM hT₂).isSelfAdjoint_proj _ _)]
      dsimp [z]; rw [← mul_apply_eq_comp, (T₂.spectralPVM hT₂).proj_inter]
      have hd : ({e₂'} ∩ (I_low \ {e₂'}) : Set ℝ) = ∅ := by ext r; simp
      rw [(T₂.spectralPVM hT₂).proj_congr hd _ MeasurableSet.empty,
        (T₂.spectralPVM hT₂).proj_empty, _root_.zero_apply, inner_zero_right]
    change z = 0; rw [← hPz, hP₂_rank1 z, hin0, zero_smul]
  have hproj_e₂' : (T₂.spectralPVM hT₂).proj {e₂'} (measurableSet_singleton e₂') = P₂ := by
    have hu := (T₂.spectralPVM hT₂).proj_union
      (measurableSet_singleton e₂') (hI_low.diff (measurableSet_singleton e₂'))
      disjoint_sdiff_self_right
    rw [(T₂.spectralPVM hT₂).proj_congr
        (Set.union_sdiff_cancel (Set.singleton_subset_iff.mpr he₂'_mem)) _ hI_low,
      hdiff_proj, add_zero] at hu
    exact hu.symm
  have hsupp₂ : (T₂.spectralPVM hT₂).proj (I_low ∪ Set.Ici (e₁ + 3 * Δ₁ / 4))ᶜ
      ((hI_low.union measurableSet_Ici).compl) = 0 := by
    have hopen : IsOpen ((I_low ∪ Set.Ici (e₁ + 3 * Δ₁ / 4))ᶜ : Set ℝ) :=
      (isClosed_Icc.union isClosed_Ici).isOpen_compl
    rw [(T₂.spectralPVM hT₂).proj_congr rfl _ hopen.measurableSet]
    exact (spectralPVM_proj_isOpen_eq_zero_iff hT₂ hopen).mpr
      (Set.disjoint_compl_left_iff_subset.mpr hspec₂)
  have hgap_e₂' : T₂.HasSpectralGapAt hT₂ e₂' (Δ₁ / 2) := by
    have hset : ({e₂'} ∪ Set.Ici (e₁ + 3 * Δ₁ / 4))ᶜ =
        (I_low \ {e₂'}) ∪ (I_low ∪ Set.Ici (e₁ + 3 * Δ₁ / 4))ᶜ := by
      ext s; simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff]
      constructor
      · intro hs; by_cases hsI : s ∈ I_low
        · exact Or.inl ⟨hsI, fun h ↦ hs (Or.inl h)⟩
        · exact Or.inr fun h ↦ h.elim hsI (fun h2 ↦ hs (Or.inr h2))
      · rintro (⟨hsI, hne⟩ | hni) (rfl | hge)
        · exact hne rfl
        · change e₁ + 3 * Δ₁ / 4 ≤ s at hge; linarith [hsI.2]
        · exact hni (Or.inl he₂'_mem)
        · exact hni (Or.inr hge)
    have hd : Disjoint (I_low \ {e₂'}) (I_low ∪ Set.Ici (e₁ + 3 * Δ₁ / 4))ᶜ :=
      Set.disjoint_left.mpr fun s hs1 hs2 ↦ hs2 (Or.inl hs1.1)
    have hsupp_e₂' : (T₂.spectralPVM hT₂).proj ({e₂'} ∪ Set.Ici (e₁ + 3 * Δ₁ / 4))ᶜ
        (((measurableSet_singleton e₂').union measurableSet_Ici).compl) = 0 := by
      have hm1 : MeasurableSet (I_low \ {e₂'}) := hI_low.diff (measurableSet_singleton e₂')
      have hm2 : MeasurableSet (I_low ∪ Set.Ici (e₁ + 3 * Δ₁ / 4))ᶜ :=
        (hI_low.union measurableSet_Ici).compl
      rw [(T₂.spectralPVM hT₂).proj_congr hset _ (hm1.union hm2),
        (T₂.spectralPVM hT₂).proj_union hm1 hm2 hd, hdiff_proj, hsupp₂, add_zero]
    rw [hasSpectralGapAt_iff_realSpectrum_subset]; intro r hr
    have hopen : IsOpen (({e₂'} ∪ Set.Ici (e₁ + 3 * Δ₁ / 4))ᶜ : Set ℝ) :=
      (isClosed_singleton.union isClosed_Ici).isOpen_compl
    have hsub := Set.disjoint_compl_left_iff_subset.mp <|
      (spectralPVM_proj_isOpen_eq_zero_iff hT₂ hopen).mp <| by
        rwa [(T₂.spectralPVM hT₂).proj_congr rfl hopen.measurableSet _]
    rcases hsub hr with rfl | hge
    · exact Or.inl rfl
    · change e₁ + 3 * Δ₁ / 4 ≤ r at hge
      exact Or.inr (show e₂' + Δ₁ / 2 ≤ r by linarith [he₂'_mem.2])
  have he₂_eq : T₂.groundEnergy = e₂' := by
    have hlb := ((hasSpectralGapAt_iff_rayleigh hT₂ (half_pos hΔ₁)).mp hgap_e₂').1
    have hle := groundEnergy_mul_norm_sq_le hlb ψ₂
    dsimp only [ψ₂] at hle; rw [hψ₂_norm, one_pow, mul_one] at hle
    exact le_antisymm hle (le_groundEnergy_of_hasLowerBound hT₂ hlb)
  refine ⟨hψ₂_dom, ?_, he₂_eq.symm ▸ hgap_e₂', he₂_eq.symm ▸ he₂'_mem⟩
  rw [isSimpleGroundState_iff_proj_singleton hT₂ ψ₂]; refine ⟨hψ₂_norm, fun x ↦ ?_⟩
  rw [show (T₂.spectralPVM hT₂).proj {T₂.groundEnergy} (measurableSet_singleton _) = P₂ by
    simpa [he₂_eq] using hproj_e₂']
  exact hP₂_rank1 x

private lemma orth_zero_of_coupling {A T₁ T₂ : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative)
    (hT₁ : IsSelfAdjoint T₁) (hT₂ : IsSelfAdjoint T₂)
    (hdom₁ : T₁.domain ≤ (A.rpow hA hA_nn (1 / 2)).domain)
    (hdom₂ : T₂.domain ≤ (A.rpow hA hA_nn (1 / 2)).domain)
    {c₁ C₁ Δ₁ B₀ K₁ δ : ℝ} (hc₁ : 0 < c₁) (hΔ₁ : 0 < Δ₁) (hB₀_pos : 0 < B₀) (hδ : 0 ≤ δ)
    (hcoer₁ : ∀ u : T₁.domain, c₁ * ‖A.rpow hA hA_nn (1 / 2) ⟨(u : H), hdom₁ u.2⟩‖ ^ 2 ≤
      (⟪(u : H), T₁ u⟫_ℂ).re + C₁ * ‖(u : H)‖ ^ 2)
    (hcoer₂ : ∀ u : T₂.domain, c₁ * ‖A.rpow hA hA_nn (1 / 2) ⟨(u : H), hdom₂ u.2⟩‖ ^ 2 ≤
      (⟪(u : H), T₂ u⟫_ℂ).re + C₁ * ‖(u : H)‖ ^ 2)
    {ψ₁ : T₁.domain} (hψ₁ : T₁.IsSimpleGroundState ψ₁)
    (hgap₁ : T₁.HasSpectralGapAt hT₁ T₁.groundEnergy Δ₁)
    (hcoupl : ∀ (u₁ : T₁.domain) (u₂ : T₂.domain),
      ‖⟪(u₁ : H), T₂ u₂⟫_ℂ - ⟪T₁ u₁, (u₂ : H)⟫_ℂ‖ ≤
        δ * ‖A.rpow hA hA_nn (1 / 2) ⟨(u₁ : H), hdom₁ u₁.2⟩‖ *
          ‖A.rpow hA hA_nn (1 / 2) ⟨(u₂ : H), hdom₂ u₂.2⟩‖)
    (hB_ge : Δ₁ / 4 + T₁.groundEnergy + C₁ ≤ B₀)
    (hK₁_ge : Real.sqrt (c₁⁻¹ * (1 + max (T₁.groundEnergy + C₁) 0 * Δ₁⁻¹)) *
      Δ₁ ^ (-(1 / 2 : ℝ)) ≤ K₁)
    (hδK : δ * (K₁ * Real.sqrt (c₁⁻¹ * B₀)) ≤ 1 / 4)
    {u : H} (hPu : (T₂.spectralPVM hT₂).proj
      (Set.Icc (T₁.groundEnergy - Δ₁ / 4) (T₁.groundEnergy + Δ₁ / 4)) measurableSet_Icc u = u)
    (hu_orth : ⟪(ψ₁ : H), u⟫_ℂ = 0) : u = 0 := by
  set Ah := A.rpow hA hA_nn (1 / 2); set e₁ := T₁.groundEnergy
  set I_low : Set ℝ := Set.Icc (e₁ - Δ₁ / 4) (e₁ + Δ₁ / 4)
  have hI_low : MeasurableSet I_low := measurableSet_Icc
  have hu_dom : u ∈ T₂.domain := hPu ▸ proj_mem_domain_of_subset_Icc hT₂ hI_low
    (N := |e₁| + Δ₁ / 4) (fun r hr ↦
      ⟨by linarith [hr.1, neg_abs_le e₁], by linarith [hr.2, le_abs_self e₁]⟩) u
  have hu_res : ‖T₂ ⟨u, hu_dom⟩ - (e₁ : ℂ) • u‖ ≤ (Δ₁ / 4) * ‖u‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [norm_sub_smul_sq_eq_integral hT₂ e₁ ⟨u, hu_dom⟩,
      show (T₂.spectralPVM hT₂).diag u = ((T₂.spectralPVM hT₂).diag u).restrict I_low by
        conv_lhs => rw [← hPu]; exact pvm_diag_proj_restrict _ hI_low u]
    have hcont : Continuous (fun r : ℝ ↦ (r - e₁) ^ 2) := (continuous_id.sub continuous_const).pow 2
    have hle := integral_mono_ae
      (hcont.integrableOn_Icc (μ := (T₂.spectralPVM hT₂).diag u))
      (integrable_const ((Δ₁ / 4) ^ 2))
      ((ae_restrict_mem hI_low).mono fun r hr ↦ by dsimp only; nlinarith [hr.1, hr.2])
    rw [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ,
      ← (T₂.spectralPVM hT₂).norm_sq_proj_apply I_low hI_low u, hPu, mul_comm] at hle
    exact hle.trans_eq (by ring)
  have hu_Ah : ‖Ah ⟨u, hdom₂ hu_dom⟩‖ ≤ Real.sqrt (c₁⁻¹ * B₀) * ‖u‖ := by
    have hc_u := hcoer₂ ⟨u, hu_dom⟩
    rw [show T₂ ⟨u, hu_dom⟩ = (T₂ ⟨u, hu_dom⟩ - (e₁ : ℂ) • u) + (e₁ : ℂ) • u by abel,
      inner_add_right, Complex.add_re, re_inner_smul_self] at hc_u
    have hre_u : (⟪u, T₂ ⟨u, hu_dom⟩ - (e₁ : ℂ) • u⟫_ℂ).re ≤ (Δ₁ / 4) * ‖u‖ ^ 2 :=
      (re_inner_le_mul_norm _ _).trans
        ((mul_le_mul_of_nonneg_left hu_res (norm_nonneg u)).trans_eq (by ring))
    have hsum_u : c₁ * ‖Ah ⟨u, hdom₂ hu_dom⟩‖ ^ 2 ≤ B₀ * ‖u‖ ^ 2 := by nlinarith [sq_nonneg ‖u‖]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact ((le_inv_mul_iff₀ hc₁).mpr hsum_u).trans_eq (by ring)
  set R₁ := T₁.reducedResolvent hT₁ e₁ Δ₁
  set ru : T₁.domain := ⟨R₁ u, reducedResolvent_mem_domain hT₁ hΔ₁ hgap₁ u⟩
  have hP₁u : (T₁.spectralPVM hT₁).proj {e₁} (measurableSet_singleton e₁) u = 0 := by
    rw [((isSimpleGroundState_iff_proj_singleton hT₁ ψ₁).mp hψ₁).2 u, hu_orth, zero_smul]
  have hR₁_eq : T₁ ru - (e₁ : ℂ) • R₁ u = u := by
    have h := apply_reducedResolvent_sub_smul hT₁ hΔ₁ hgap₁ u
    simpa only [ru, R₁, e₁, hP₁u, _root_.sub_apply, one_apply_eq_self, sub_zero] using h
  obtain ⟨hR₁_dom, hR₁_bd⟩ := reducedResolvent_mem_rpow_half_domain hT₁ hA hA_nn hdom₁
    hΔ₁ hc₁ hgap₁ hcoer₁ u
  have hR₁_Ah : ‖Ah ⟨R₁ u, hdom₁ ru.2⟩‖ ≤ K₁ * ‖u‖ := by
    rw [show (⟨R₁ u, hdom₁ ru.2⟩ : Ah.domain) = ⟨R₁ u, hR₁_dom⟩ from Subtype.ext rfl]
    exact hR₁_bd.trans (mul_le_mul_of_nonneg_right hK₁_ge (norm_nonneg u))
  have hK₁_nn : 0 ≤ K₁ :=
    (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hΔ₁.le _)).trans hK₁_ge
  have hR₁_norm : ‖R₁ u‖ ≤ Δ₁⁻¹ * ‖u‖ := (R₁.le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (norm_reducedResolvent_le hT₁ hΔ₁ hgap₁) (norm_nonneg u))
  have hid_u : ⟪u, u⟫_ℂ = ⟪R₁ u, T₂ ⟨u, hu_dom⟩ - (e₁ : ℂ) • u⟫_ℂ -
      (⟪R₁ u, T₂ ⟨u, hu_dom⟩⟫_ℂ - ⟪T₁ ru, u⟫_ℂ) := by
    calc ⟪u, u⟫_ℂ = ⟪T₁ ru - (e₁ : ℂ) • R₁ u, u⟫_ℂ := by rw [hR₁_eq]
      _ = _ := by
        rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal]; ring
  have hb1 : ‖⟪R₁ u, T₂ ⟨u, hu_dom⟩ - (e₁ : ℂ) • u⟫_ℂ‖ ≤ (1 / 4) * ‖u‖ ^ 2 :=
    (norm_inner_le_norm _ _).trans ((mul_le_mul hR₁_norm hu_res (norm_nonneg _)
      (by positivity)).trans_eq (by field_simp [hΔ₁.ne']))
  have hb2 : ‖⟪R₁ u, T₂ ⟨u, hu_dom⟩⟫_ℂ - ⟪T₁ ru, u⟫_ℂ‖ ≤
      δ * (K₁ * Real.sqrt (c₁⁻¹ * B₀)) * ‖u‖ ^ 2 :=
    (hcoupl ru ⟨u, hu_dom⟩).trans ((mul_le_mul (mul_le_mul_of_nonneg_left hR₁_Ah hδ) hu_Ah
      (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hu2 : ‖u‖ ^ 2 ≤ (1 / 4 + δ * (K₁ * Real.sqrt (c₁⁻¹ * B₀))) * ‖u‖ ^ 2 := by
    conv_lhs => rw [norm_sq_eq_norm_inner_self, hid_u]
    linarith [norm_sub_le ⟪R₁ u, T₂ ⟨u, hu_dom⟩ - (e₁ : ℂ) • u⟫_ℂ
      (⟪R₁ u, T₂ ⟨u, hu_dom⟩⟫_ℂ - ⟪T₁ ru, u⟫_ℂ)]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖u‖]))

/-- **Core coupling stability theorem** for an isolated simple ground state and spectral gap. -/
theorem exists_simpleGroundState_of_coupling [Nontrivial H] {A T₁ : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative) (hA1 : A.HasLowerBound 1)
    (hT₁ : IsSelfAdjoint T₁) (hdom₁ : T₁.domain ≤ (A.rpow hA hA_nn (1 / 2)).domain)
    {c₁ C₁ Δ₁ : ℝ} (hc₁ : 0 < c₁) (hΔ₁ : 0 < Δ₁)
    (hcoer₁ : ∀ u : T₁.domain, c₁ * ‖A.rpow hA hA_nn (1 / 2) ⟨(u : H), hdom₁ u.2⟩‖ ^ 2 ≤
      (⟪(u : H), T₁ u⟫_ℂ).re + C₁ * ‖(u : H)‖ ^ 2)
    {ψ₁ : T₁.domain} (hψ₁ : T₁.IsSimpleGroundState ψ₁)
    (hgap₁ : T₁.HasSpectralGapAt hT₁ T₁.groundEnergy Δ₁) :
    ∃ δs > 0, ∃ K_e > 0, ∃ K₀ > 0,
      ∀ {T₂ : H →ₗ.[ℂ] H} (hT₂ : IsSelfAdjoint T₂)
        (hdom₂ : T₂.domain ≤ (A.rpow hA hA_nn (1 / 2)).domain),
        (∀ u : T₂.domain, c₁ * ‖A.rpow hA hA_nn (1 / 2) ⟨(u : H), hdom₂ u.2⟩‖ ^ 2 ≤
          (⟪(u : H), T₂ u⟫_ℂ).re + C₁ * ‖(u : H)‖ ^ 2) →
        ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ δs →
        (∀ (u₁ : T₁.domain) (u₂ : T₂.domain),
          ‖⟪(u₁ : H), T₂ u₂⟫_ℂ - ⟪T₁ u₁, (u₂ : H)⟫_ℂ‖ ≤
            δ * ‖A.rpow hA hA_nn (1 / 2) ⟨(u₁ : H), hdom₁ u₁.2⟩‖ *
              ‖A.rpow hA hA_nn (1 / 2) ⟨(u₂ : H), hdom₂ u₂.2⟩‖) →
        ∃ ψ₂ : T₂.domain, T₂.IsSimpleGroundState ψ₂ ∧
          3 / 4 ≤ (⟪(ψ₁ : H), (ψ₂ : H)⟫_ℂ).re ∧ (⟪(ψ₁ : H), (ψ₂ : H)⟫_ℂ).im = 0 ∧
          (∀ ψ₂' : T₂.domain, ‖(ψ₂' : H)‖ = 1 → T₂ ψ₂' = (T₂.groundEnergy : ℂ) • (ψ₂' : H) →
            0 ≤ (⟪(ψ₁ : H), (ψ₂' : H)⟫_ℂ).re → (⟪(ψ₁ : H), (ψ₂' : H)⟫_ℂ).im = 0 → ψ₂' = ψ₂) ∧
          T₂.HasSpectralGapAt hT₂ T₂.groundEnergy (Δ₁ / 2) ∧
          ((T₁.realSpectrum \ {T₁.groundEnergy}).Nonempty → Δ₁ / 2 ≤ T₂.spectralGap) ∧
          |T₂.groundEnergy - T₁.groundEnergy| ≤ K_e * δ ∧ ‖(ψ₂ : H) - (ψ₁ : H)‖ ≤ K₀ * δ := by
  let Ah := A.rpow hA hA_nn (1 / 2); let e₁ := T₁.groundEnergy
  set Aψ₁ : ℝ := ‖Ah ⟨(ψ₁ : H), hdom₁ ψ₁.2⟩‖
  have hAψ₁_ge : 1 ≤ Aψ₁ := by
    simpa [Aψ₁, hψ₁.norm_eq] using norm_le_rpow_half_of_hasLowerBound_one hA hA_nn hA1
      ⟨(ψ₁ : H), hdom₁ ψ₁.2⟩
  set B₀ : ℝ := max (e₁ + 3 * Δ₁ / 4 + C₁) 0 + 1; have hB₀_pos : 0 < B₀ := by positivity
  set M₁ : ℝ := Real.sqrt (c₁⁻¹ * (16 * B₀ * Δ₁⁻¹ ^ 2 + 4 * Δ₁⁻¹)) + 1
  have hM₁_pos : 0 < M₁ := by positivity
  set K₁ : ℝ := Real.sqrt (c₁⁻¹ * (1 + max (e₁ + C₁) 0 * Δ₁⁻¹)) * Δ₁ ^ (-(1 / 2 : ℝ)) + 1
  set g₂ : ℝ := (8 / 3) * Δ₁⁻¹
  set K₂ : ℝ := Real.sqrt (c₁⁻¹ * (g₂ + (|e₁ + C₁| + 1) * g₂ ^ 2)) + 1
  set δ₁ : ℝ := min (Real.sqrt (c₁ / (2 * B₀)) / M₁) (Real.sqrt c₁ / M₁)
  set δ₂ : ℝ := min ((1 / 4) / (K₂ * Aψ₁)) ((1 / 4) / (K₁ * Real.sqrt (c₁⁻¹ * B₀)))
  set δs : ℝ := min (min δ₁ δ₂) 1; set K_e : ℝ := (4 / 3) * Aψ₁ * Real.sqrt (c₁⁻¹ * B₀) + 1
  set K₀ : ℝ := 2 * K₂ * Aψ₁ + 1
  refine ⟨δs, by positivity, K_e, by positivity, K₀, by positivity, ?_⟩
  intro T₂ hT₂ hdom₂ hcoer₂ δ hδ hδ_le hcoupl
  set I_low : Set ℝ := Set.Icc (e₁ - Δ₁ / 4) (e₁ + Δ₁ / 4)
  have hI_low : MeasurableSet I_low := measurableSet_Icc
  have hspec₂ : T₂.realSpectrum ⊆ I_low ∪ Set.Ici (e₁ + 3 * Δ₁ / 4) :=
    realSpectrum_subset_of_coupling hA hA_nn hT₁ hT₂ hdom₁ hdom₂ hc₁ hΔ₁ hδ hgap₁ hcoer₁ hcoer₂
      hcoupl hB₀_pos (by dsimp [B₀]; linarith [le_max_left (e₁ + 3 * Δ₁ / 4 + C₁) 0])
      (by dsimp [M₁]; linarith)
      ((le_div_iff₀ hM₁_pos).mp
        (hδ_le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))))
      ((le_div_iff₀ hM₁_pos).mp
        (hδ_le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))
  have hsupp₂ : (T₂.spectralPVM hT₂).proj (I_low ∪ Set.Ici (e₁ + 3 * Δ₁ / 4))ᶜ
      ((hI_low.union measurableSet_Ici).compl) = 0 := by
    have hopen : IsOpen ((I_low ∪ Set.Ici (e₁ + 3 * Δ₁ / 4))ᶜ : Set ℝ) :=
      (isClosed_Icc.union isClosed_Ici).isOpen_compl
    rw [(T₂.spectralPVM hT₂).proj_congr rfl _ hopen.measurableSet]
    exact (spectralPVM_proj_isOpen_eq_zero_iff hT₂ hopen).mpr
      (Set.disjoint_compl_left_iff_subset.mpr hspec₂)
  set P₂ := (T₂.spectralPVM hT₂).proj I_low hI_low; set Q₂ : H →L[ℂ] H := 1 - P₂
  set G₂ := T₂.reducedResolvent hT₂ e₁ (3 * Δ₁ / 4)
  have hG₂_inv (x : H) : ∃ hGx : G₂ x ∈ T₂.domain, T₂ ⟨G₂ x, hGx⟩ - (e₁ : ℂ) • G₂ x = Q₂ x :=
    reducedResolvent_sub_smul_of_support hT₂ (by positivity) hI_low
      (fun r hr ↦ by linarith [hr.2]) hsupp₂ x
  have hG₂_Ah (x : H) : ‖Ah ⟨G₂ x, hdom₂ (hG₂_inv x).1⟩‖ ≤ K₂ * ‖x‖ := by
    have hG_le : ‖G₂ x‖ ≤ g₂ * ‖x‖ := (G₂.le_opNorm x).trans (mul_le_mul_of_nonneg_right
      ((norm_reducedResolvent_le_two_mul_inv hT₂ (by positivity)).trans_eq (by dsimp [g₂]; ring))
      (norm_nonneg x))
    have hQ_le : ‖Q₂ x‖ ≤ ‖x‖ := by
      rw [show Q₂ = (T₂.spectralPVM hT₂).proj I_lowᶜ hI_low.compl from
        ((T₂.spectralPVM hT₂).proj_compl I_low hI_low).symm]
      exact (T₂.spectralPVM hT₂).norm_proj_apply_le _ _ x
    have hc_G := hcoer₂ ⟨G₂ x, (hG₂_inv x).1⟩
    rw [eq_add_of_sub_eq (hG₂_inv x).2, inner_add_right, Complex.add_re, re_inner_smul_self] at hc_G
    have hGQ : (⟪G₂ x, Q₂ x⟫_ℂ).re ≤ g₂ * ‖x‖ ^ 2 := (re_inner_le_mul_norm _ _).trans
      ((mul_le_mul hG_le hQ_le (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have heG : (e₁ + C₁) * ‖G₂ x‖ ^ 2 ≤ (|e₁ + C₁| + 1) * g₂ ^ 2 * ‖x‖ ^ 2 := by
      have h1 : e₁ + C₁ ≤ |e₁ + C₁| + 1 := by linarith [le_abs_self (e₁ + C₁)]
      exact (mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) hG_le 2) (sq_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hsum : c₁ * ‖Ah ⟨G₂ x, hdom₂ (hG₂_inv x).1⟩‖ ^ 2 ≤
        (g₂ + (|e₁ + C₁| + 1) * g₂ ^ 2) * ‖x‖ ^ 2 := by
      dsimp only at hc_G; linarith [hc_G, hGQ, heG]
    have hsq_G : ‖Ah ⟨G₂ x, hdom₂ (hG₂_inv x).1⟩‖ ^ 2 ≤
        (Real.sqrt (c₁⁻¹ * (g₂ + (|e₁ + C₁| + 1) * g₂ ^ 2)) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact ((le_inv_mul_iff₀ hc₁).mpr hsum).trans_eq (by ring)
    exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_G).trans
      (by dsimp [K₂]; nlinarith [norm_nonneg x])
  have hQ₂ψ₁ : ‖Q₂ (ψ₁ : H)‖ ≤ K₂ * Aψ₁ * δ := by
    by_cases hq0 : Q₂ (ψ₁ : H) = 0
    · rw [hq0, norm_zero]; positivity
    · set x := Q₂ (ψ₁ : H)
      have hQ_sa : IsSelfAdjoint Q₂ :=
        (IsSelfAdjoint.one (R := H →L[ℂ] H)).sub ((T₂.spectralPVM hT₂).isSelfAdjoint_proj _ _)
      have hid : ⟪x, Q₂ (ψ₁ : H)⟫_ℂ =
          star (⟪(ψ₁ : H), T₂ ⟨G₂ x, (hG₂_inv x).1⟩⟫_ℂ - ⟪T₁ ψ₁, G₂ x⟫_ℂ) := by
        rw [← clm_inner_symm hQ_sa x (ψ₁ : H), ← (hG₂_inv x).2, inner_sub_left, inner_smul_left,
          Complex.conj_ofReal]
        simp only [RCLike.star_def, _root_.map_sub, inner_conj_symm, hψ₁.apply_eq,
          inner_smul_left, Complex.conj_ofReal]
        dsimp only [e₁]; rw [map_mul, Complex.conj_ofReal, inner_conj_symm]
      have hx2 : ‖x‖ ^ 2 ≤ δ * Aψ₁ * (K₂ * ‖x‖) := by
        rw [norm_sq_eq_norm_inner_self, show ⟪x, x⟫_ℂ = ⟪x, Q₂ (ψ₁ : H)⟫_ℂ from rfl, hid, norm_star]
        exact (hcoupl ψ₁ ⟨G₂ x, (hG₂_inv x).1⟩).trans
          (mul_le_mul_of_nonneg_left (hG₂_Ah x) (by positivity))
      exact le_of_mul_le_mul_left (by nlinarith : ‖x‖ * ‖x‖ ≤ ‖x‖ * (K₂ * Aψ₁ * δ))
        (norm_pos_iff.mpr hq0)
  have hQ₂ψ₁_q : ‖Q₂ (ψ₁ : H)‖ ≤ 1 / 4 := by
    have h1 : δ * (K₂ * Aψ₁) ≤ 1 / 4 := (le_div_iff₀ (by positivity : 0 < K₂ * Aψ₁)).mp
      (hδ_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    linarith
  set w₂ : H := P₂ (ψ₁ : H)
  have hw₂_ge : 3 / 4 ≤ ‖w₂‖ := by
    have hsum : (ψ₁ : H) = w₂ + Q₂ (ψ₁ : H) := by simp [w₂, Q₂]
    have htri := norm_add_le w₂ (Q₂ (ψ₁ : H)); rw [← hsum, hψ₁.norm_eq] at htri; linarith
  have hw₂_pos : 0 < ‖w₂‖ := by linarith
  have horth_zero : ∀ u : H, P₂ u = u → ⟪(ψ₁ : H), u⟫_ℂ = 0 → u = 0 := fun u hPu hu_orth ↦
    orth_zero_of_coupling hA hA_nn hT₁ hT₂ hdom₁ hdom₂ hc₁ hΔ₁ hB₀_pos hδ hcoer₁ hcoer₂ hψ₁ hgap₁
      hcoupl (by dsimp [B₀]; linarith [le_max_left (e₁ + 3 * Δ₁ / 4 + C₁) 0])
      (by dsimp [K₁]; linarith) ((le_div_iff₀ (by positivity : 0 < K₁ * Real.sqrt (c₁⁻¹ * B₀))).mp
        (hδ_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
      hPu hu_orth
  set ψ₂_H : H := ((‖w₂‖⁻¹ : ℝ) : ℂ) • w₂
  have hψ₂_norm : ‖ψ₂_H‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hw₂_pos.le), inv_mul_cancel₀ hw₂_pos.ne']
  have hP₂_ψ₂ : P₂ ψ₂_H = ψ₂_H := by
    dsimp only [ψ₂_H, w₂, P₂]; rw [_root_.map_smul, (T₂.spectralPVM hT₂).proj_apply_proj]
  have hinner_ψ₁_ψ₂ : ⟪(ψ₁ : H), ψ₂_H⟫_ℂ = (‖w₂‖ : ℂ) := by
    have hP_sa := (T₂.spectralPVM hT₂).isSelfAdjoint_proj I_low hI_low
    have hw2_in : ⟪(ψ₁ : H), w₂⟫_ℂ = (‖w₂‖ ^ 2 : ℂ) := by
      dsimp only [w₂, P₂]
      conv_lhs => rw [← (T₂.spectralPVM hT₂).proj_apply_proj I_low hI_low (ψ₁ : H)]
      rw [← clm_inner_symm hP_sa, inner_self_eq_norm_sq_to_K]; rfl
    rw [show ψ₂_H = ((‖w₂‖⁻¹ : ℝ) : ℂ) • w₂ from rfl, inner_smul_right, hw2_in]
    have hne_c : (‖w₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw₂_pos.ne'
    push_cast; field_simp [hne_c]
  have hP₂_rank1 : ∀ x : H, P₂ x = ⟪ψ₂_H, x⟫_ℂ • ψ₂_H := fun x ↦ by
    set c : ℂ := ⟪(ψ₁ : H), P₂ x⟫_ℂ / (‖w₂‖ : ℂ)
    have hPx : P₂ x = c • ψ₂_H := sub_eq_zero.mp <| horth_zero (P₂ x - c • ψ₂_H)
      (by rw [_root_.map_sub, _root_.map_smul, (T₂.spectralPVM hT₂).proj_apply_proj, hP₂_ψ₂])
      (by rw [inner_sub_right, inner_smul_right, hinner_ψ₁_ψ₂]; dsimp [c]
          rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hw₂_pos.ne'), sub_self])
    have hc_eq : c = ⟪ψ₂_H, x⟫_ℂ := by
      have h1 : ⟪ψ₂_H, P₂ x⟫_ℂ = c := by
        rw [hPx, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ₂_norm]; simp
      rw [← h1, ← clm_inner_symm ((T₂.spectralPVM hT₂).isSelfAdjoint_proj _ _), hP₂_ψ₂]
    rwa [hc_eq] at hPx
  obtain ⟨hψ₂_dom, hsimple₂, hgap₂, he₂_mem⟩ :=
    eig_and_gap_of_rank1_proj hT₂ hΔ₁ hspec₂ hψ₂_norm hP₂_rank1
  set ψ₂ : T₂.domain := ⟨ψ₂_H, hψ₂_dom⟩
  have hre_ge : 3 / 4 ≤ (⟪(ψ₁ : H), (ψ₂ : H)⟫_ℂ).re := by
    change 3 / 4 ≤ (⟪(ψ₁ : H), ψ₂_H⟫_ℂ).re; rw [hinner_ψ₁_ψ₂, Complex.ofReal_re]; exact hw₂_ge
  have him_zero : (⟪(ψ₁ : H), (ψ₂ : H)⟫_ℂ).im = 0 := by
    change (⟪(ψ₁ : H), ψ₂_H⟫_ℂ).im = 0; rw [hinner_ψ₁_ψ₂, Complex.ofReal_im]
  have huniq : ∀ ψ₂' : T₂.domain, ‖(ψ₂' : H)‖ = 1 → T₂ ψ₂' = (T₂.groundEnergy : ℂ) • (ψ₂' : H) →
      0 ≤ (⟪(ψ₁ : H), (ψ₂' : H)⟫_ℂ).re → (⟪(ψ₁ : H), (ψ₂' : H)⟫_ℂ).im = 0 → ψ₂' = ψ₂ := by
    intro ψ₂' hnorm' heig' hre' him'; obtain ⟨c, hc⟩ := hsimple₂.eq_smul_of_apply_eq heig'
    have hc_norm : ‖c‖ = 1 := by
      have h1 := congrArg norm hc; rw [hnorm', norm_smul, hψ₂_norm, mul_one] at h1; exact h1.symm
    have hcin : ⟪(ψ₁ : H), (ψ₂' : H)⟫_ℂ = c * (‖w₂‖ : ℂ) := by
      rw [hc, inner_smul_right, show (ψ₂ : H) = ψ₂_H from rfl, hinner_ψ₁_ψ₂]
    have hcim : c.im = 0 := by
      have h1 := him'; rw [hcin, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_add] at h1; exact (mul_eq_zero.mp h1).resolve_right hw₂_pos.ne'
    have hcre : 0 ≤ c.re := by
      have h1 := hre'; rw [hcin, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero] at h1; exact nonneg_of_mul_nonneg_left h1 hw₂_pos
    have hc_eq : c = (c.re : ℂ) := Complex.ext rfl (by simp [hcim])
    have hc1 : c = 1 := by
      rw [hc_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcre] at hc_norm
      rw [hc_eq, hc_norm, Complex.ofReal_one]
    exact Subtype.ext (hc.trans (by rw [hc1, one_smul]))
  have hgap_val : (T₁.realSpectrum \ {e₁}).Nonempty → Δ₁ / 2 ≤ T₂.spectralGap := fun hne₁ ↦ by
    refine le_spectralGap_of_hasSpectralGapAt hT₂ hgap₂ ?_
    by_contra hemp₂; rw [Set.not_nonempty_iff_eq_empty] at hemp₂
    have hcompl0 : (T₂.spectralPVM hT₂).proj ({T₂.groundEnergy}ᶜ)
        (measurableSet_singleton _).compl = 0 := by
      rw [(T₂.spectralPVM hT₂).proj_congr rfl _ isClosed_singleton.isOpen_compl.measurableSet]
      exact (spectralPVM_proj_isOpen_eq_zero_iff hT₂ isClosed_singleton.isOpen_compl).mpr
        (Set.disjoint_compl_left_iff_subset.mpr fun r hr ↦ by
          by_contra hne; exact Set.eq_empty_iff_forall_notMem.mp hemp₂ r ⟨hr, hne⟩)
    have hall_rank1 : ∀ x : H, x = ⟪ψ₂_H, x⟫_ℂ • ψ₂_H := fun x ↦ by
      have hc := DFunLike.congr_fun
        ((T₂.spectralPVM hT₂).proj_compl {T₂.groundEnergy} (measurableSet_singleton _)) x
      rw [hcompl0, _root_.zero_apply, _root_.sub_apply, ContinuousLinearMap.id_apply] at hc
      exact (sub_eq_zero.mp hc.symm).trans
        (((isSimpleGroundState_iff_proj_singleton hT₂ ψ₂).mp hsimple₂).2 x)
    have hne_proj₁ : (T₁.spectralPVM hT₁).proj ({e₁}ᶜ)
        isClosed_singleton.isOpen_compl.measurableSet ≠ 0 := fun h0 ↦ by
      obtain ⟨r₁, hr₁S, hr₁ne⟩ := hne₁
      exact Set.disjoint_left.mp
        ((spectralPVM_proj_isOpen_eq_zero_iff hT₁ isClosed_singleton.isOpen_compl).mp h0) hr₁ne hr₁S
    obtain ⟨y₁, hy₁⟩ : ∃ y₁ : H, (T₁.spectralPVM hT₁).proj ({e₁}ᶜ)
        isClosed_singleton.isOpen_compl.measurableSet y₁ ≠ 0 := by
      by_contra! hall; exact hne_proj₁ (ContinuousLinearMap.ext hall)
    set z₁ := (T₁.spectralPVM hT₁).proj ({e₁}ᶜ) isClosed_singleton.isOpen_compl.measurableSet y₁
    have hz₁_orth : ⟪(ψ₁ : H), z₁⟫_ℂ = 0 := by
      rw [← (spectralPVM_proj_singleton_eq_self_iff hT₁ e₁ (ψ₁ : H)).mpr ⟨ψ₁.2, hψ₁.apply_eq⟩,
        clm_inner_symm ((T₁.spectralPVM hT₁).isSelfAdjoint_proj _ _)]
      dsimp [z₁]; rw [← mul_apply_eq_comp, (T₁.spectralPVM hT₁).proj_inter,
        (T₁.spectralPVM hT₁).proj_congr (Set.inter_compl_self {e₁}) _ MeasurableSet.empty,
        (T₁.spectralPVM hT₁).proj_empty, _root_.zero_apply, inner_zero_right]
    set z₂ : H := z₁ - (⟪ψ₂_H, z₁⟫_ℂ / (‖w₂‖ : ℂ)) • (ψ₁ : H)
    have hz₂_orth : ⟪ψ₂_H, z₂⟫_ℂ = 0 := by
      dsimp [z₂]; rw [inner_sub_right, inner_smul_right, ← inner_conj_symm ψ₂_H (ψ₁ : H),
        hinner_ψ₁_ψ₂, Complex.conj_ofReal,
        div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hw₂_pos.ne'), sub_self]
    have hz₁_smul : z₁ = (⟪ψ₂_H, z₁⟫_ℂ / (‖w₂‖ : ℂ)) • (ψ₁ : H) :=
      sub_eq_zero.mp (by change z₂ = 0; rw [hall_rank1 z₂, hz₂_orth, zero_smul])
    have hcoef : ⟪ψ₂_H, z₁⟫_ℂ / (‖w₂‖ : ℂ) = 0 := by
      have h1 := hz₁_orth
      rw [hz₁_smul, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ₁.norm_eq] at h1
      simpa using h1
    exact hy₁ (by rw [hz₁_smul, hcoef, zero_smul])
  have hdiff_H : ‖(ψ₂ : H) - (ψ₁ : H)‖ ≤ K₀ * δ := by
    have hsplit : (ψ₂ : H) - (ψ₁ : H) = (ψ₂_H - w₂) - Q₂ (ψ₁ : H) := by
      have h1 : (ψ₁ : H) = w₂ + Q₂ (ψ₁ : H) := by simp [w₂, Q₂]
      conv_lhs => rw [show (ψ₂ : H) = ψ₂_H from rfl, h1]
      abel
    have hnw : ‖ψ₂_H - w₂‖ = |1 - ‖w₂‖| := by
      have heq : ψ₂_H - w₂ = ((‖w₂‖⁻¹ - 1 : ℝ) : ℂ) • w₂ := by
        change ((‖w₂‖⁻¹ : ℝ) : ℂ) • w₂ - w₂ = _
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      rw [heq, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      calc |‖w₂‖⁻¹ - 1| * ‖w₂‖
          = |(‖w₂‖⁻¹ - 1) * ‖w₂‖| := by rw [abs_mul, abs_of_pos hw₂_pos]
        _ = |1 - ‖w₂‖| := by rw [sub_mul, inv_mul_cancel₀ hw₂_pos.ne', one_mul]
    have habs_w : |1 - ‖w₂‖| ≤ ‖Q₂ (ψ₁ : H)‖ := by
      rw [← hψ₁.norm_eq]; simpa [show (ψ₁ : H) - w₂ = Q₂ (ψ₁ : H) by simp [w₂, Q₂]] using
        abs_norm_sub_norm_le (ψ₁ : H) w₂
    have h2Q : ‖(ψ₂ : H) - (ψ₁ : H)‖ ≤ 2 * ‖Q₂ (ψ₁ : H)‖ := by
      have hsub := norm_sub_le (ψ₂_H - w₂) (Q₂ (ψ₁ : H)); rw [← hsplit, hnw] at hsub; linarith
    dsimp [K₀]; nlinarith [hQ₂ψ₁, h2Q]
  have hdiff_e : |T₂.groundEnergy - e₁| ≤ K_e * δ := by
    have hAh_ψ₂ : ‖Ah ⟨ψ₂_H, hdom₂ hψ₂_dom⟩‖ ≤ Real.sqrt (c₁⁻¹ * B₀) := by
      have hc2 : c₁ * ‖Ah ⟨ψ₂_H, hdom₂ hψ₂_dom⟩‖ ^ 2 ≤
          (⟪(ψ₂ : H), T₂ ψ₂⟫_ℂ).re + C₁ * ‖(ψ₂ : H)‖ ^ 2 := hcoer₂ ψ₂
      rw [hsimple₂.apply_eq, re_inner_smul_self, show (ψ₂ : H) = ψ₂_H from rfl,
        hψ₂_norm, one_pow, mul_one] at hc2
      have heB : T₂.groundEnergy + C₁ ≤ B₀ := by
        dsimp [B₀]; linarith [he₂_mem.2, le_max_left (e₁ + 3 * Δ₁ / 4 + C₁) 0]
      refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
      rw [Real.sq_sqrt (by positivity)]; exact (le_inv_mul_iff₀ hc₁).mpr (hc2.trans (by linarith))
    have hid_e : (((T₂.groundEnergy - e₁ : ℝ) : ℂ)) * ⟪(ψ₁ : H), (ψ₂ : H)⟫_ℂ =
        ⟪(ψ₁ : H), T₂ ψ₂⟫_ℂ - ⟪T₁ ψ₁, (ψ₂ : H)⟫_ℂ := by
      rw [hsimple₂.apply_eq, hψ₁.apply_eq, Complex.ofReal_sub]
      conv_rhs => rw [inner_smul_right, inner_smul_left, Complex.conj_ofReal]
      dsimp only [e₁]; ring
    have h1 := congrArg norm hid_e
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, show (ψ₂ : H) = ψ₂_H from rfl,
      hinner_ψ₁_ψ₂, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw₂_pos] at h1
    have h3 : |T₂.groundEnergy - e₁| * ‖w₂‖ ≤ δ * Aψ₁ * Real.sqrt (c₁⁻¹ * B₀) := by
      rw [h1]; exact (hcoupl ψ₁ ψ₂).trans (mul_le_mul_of_nonneg_left hAh_ψ₂ (by positivity))
    exact ((le_div_iff₀ (by norm_num : (0 : ℝ) < 3 / 4)).mpr
      ((mul_le_mul_of_nonneg_left hw₂_ge (abs_nonneg _)).trans h3)).trans
      (by dsimp [K_e]; nlinarith)
  exact ⟨ψ₂, hsimple₂, hre_ge, him_zero, huniq, hgap₂, hgap_val, hdiff_e, hdiff_H⟩

private lemma rpow_half_diff_le_of_coer {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) {c₁ C₁ e₁ e₂ K_e K₀ Aψ₁ δ : ℝ} (hc₁ : 0 < c₁) (hKe : 0 < K_e)
    (hK₀ : 0 < K₀) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hde : |e₂ - e₁| ≤ K_e * δ) {d : (A.rpow hA hA_nn (1 / 2)).domain} (hd : ‖(d : H)‖ ≤ K₀ * δ)
    (hbd : c₁ * ‖A.rpow hA hA_nn (1 / 2) d‖ ^ 2 ≤ (e₂ + C₁) * ‖(d : H)‖ ^ 2 +
      |e₂ - e₁| * ‖(d : H)‖ + δ * ‖A.rpow hA hA_nn (1 / 2) d‖ * Aψ₁) :
    ‖A.rpow hA hA_nn (1 / 2) d‖ ≤
      (Real.sqrt (2 * c₁⁻¹ * ((|e₁| + K_e + |C₁|) * K₀ ^ 2 + K_e * K₀ +
        Aψ₁ ^ 2 / (2 * c₁) + 1)) + 1) * δ := by
  let Ah := A.rpow hA hA_nn (1 / 2)
  set M_d : ℝ := (|e₁| + K_e + |C₁|) * K₀ ^ 2 + K_e * K₀ + Aψ₁ ^ 2 / (2 * c₁) + 1
  have he₂_abs : |e₂| ≤ |e₁| + K_e := by
    have h1 := abs_add_le (e₂ - e₁) e₁; rw [sub_add_cancel] at h1; nlinarith
  have hle_e : e₂ + C₁ ≤ |e₁| + K_e + |C₁| := by linarith [le_abs_self e₂, le_abs_self C₁]
  have hb1 : (e₂ + C₁) * ‖(d : H)‖ ^ 2 ≤ (|e₁| + K_e + |C₁|) * K₀ ^ 2 * δ ^ 2 := by
    have h1 := (mul_le_mul_of_nonneg_right hle_e (sq_nonneg ‖(d : H)‖)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2) (by positivity))
    exact h1.trans_eq (by ring)
  have hb2 : |e₂ - e₁| * ‖(d : H)‖ ≤ K_e * K₀ * δ ^ 2 :=
    (mul_le_mul hde hd (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hyoung : δ * ‖Ah d‖ * Aψ₁ ≤ (c₁ / 2) * ‖Ah d‖ ^ 2 + (Aψ₁ ^ 2 / (2 * c₁)) * δ ^ 2 := by
    refine (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * c₁)).mp ?_
    have h1 : 2 * c₁ * ((c₁ / 2) * ‖Ah d‖ ^ 2 + (Aψ₁ ^ 2 / (2 * c₁)) * δ ^ 2) =
        c₁ ^ 2 * ‖Ah d‖ ^ 2 + Aψ₁ ^ 2 * δ ^ 2 := by field_simp [hc₁.ne']
    nlinarith [sq_nonneg (c₁ * ‖Ah d‖ - Aψ₁ * δ)]
  have hsum : (c₁ / 2) * ‖Ah d‖ ^ 2 ≤ M_d * δ ^ 2 := by dsimp [M_d]; nlinarith [sq_nonneg δ]
  have hsq : ‖Ah d‖ ^ 2 ≤ (Real.sqrt (2 * c₁⁻¹ * M_d) * δ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact ((le_inv_mul_iff₀ (half_pos hc₁)).mpr hsum).trans_eq (by ring)
  exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq).trans (by nlinarith)

/-- **Perturbation stability of simple ground state and spectral gap (sesquilinear form version).**
-/
theorem exists_simpleGroundState_of_sesquilinearForm [Nontrivial H] {A T₁ : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative) (hA1 : A.HasLowerBound 1)
    (hT₁ : IsSelfAdjoint T₁) (hdom₁ : T₁.domain ≤ (A.rpow hA hA_nn (1 / 2)).domain)
    {c₁ C₁ Δ₁ : ℝ} (hc₁ : 0 < c₁) (hΔ₁ : 0 < Δ₁)
    (hcoer₁ : ∀ u : T₁.domain, c₁ * ‖A.rpow hA hA_nn (1 / 2) ⟨(u : H), hdom₁ u.2⟩‖ ^ 2 ≤
      (⟪(u : H), T₁ u⟫_ℂ).re + C₁ * ‖(u : H)‖ ^ 2)
    {q₁ : (A.rpow hA hA_nn (1 / 2)).domain →ₗ⋆[ℂ] (A.rpow hA hA_nn (1 / 2)).domain →ₗ[ℂ] ℂ}
    (hq₁_left : ∀ (u : T₁.domain) (v : (A.rpow hA hA_nn (1 / 2)).domain),
      q₁ ⟨(u : H), hdom₁ u.2⟩ v = ⟪T₁ u, (v : H)⟫_ℂ)
    (hq₁_right : ∀ (v : (A.rpow hA hA_nn (1 / 2)).domain) (u : T₁.domain),
      q₁ v ⟨(u : H), hdom₁ u.2⟩ = ⟪(v : H), T₁ u⟫_ℂ)
    {ψ₁ : T₁.domain} (hψ₁ : T₁.IsSimpleGroundState ψ₁)
    (hgap₁ : T₁.HasSpectralGapAt hT₁ T₁.groundEnergy Δ₁) :
    ∃ δs > 0, ∃ K_e > 0, ∃ K₀ > 0, ∃ K_half > 0,
      ∀ {T₂ : H →ₗ.[ℂ] H} (hT₂ : IsSelfAdjoint T₂)
        (hdom₂ : T₂.domain ≤ (A.rpow hA hA_nn (1 / 2)).domain)
        {q₂ : (A.rpow hA hA_nn (1 / 2)).domain →ₗ⋆[ℂ] (A.rpow hA hA_nn (1 / 2)).domain →ₗ[ℂ] ℂ},
        (∀ (v : (A.rpow hA hA_nn (1 / 2)).domain) (u : T₂.domain),
          q₂ v ⟨(u : H), hdom₂ u.2⟩ = ⟪(v : H), T₂ u⟫_ℂ) →
        (∀ w : (A.rpow hA hA_nn (1 / 2)).domain,
          c₁ * ‖A.rpow hA hA_nn (1 / 2) w‖ ^ 2 ≤ (q₂ w w).re + C₁ * ‖(w : H)‖ ^ 2) →
        ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ δs →
        (∀ v w : (A.rpow hA hA_nn (1 / 2)).domain,
          ‖q₂ v w - q₁ v w‖ ≤
            δ * ‖A.rpow hA hA_nn (1 / 2) v‖ * ‖A.rpow hA hA_nn (1 / 2) w‖) →
        ∃ ψ₂ : T₂.domain, T₂.IsSimpleGroundState ψ₂ ∧
          0 ≤ (⟪(ψ₁ : H), (ψ₂ : H)⟫_ℂ).re ∧ (⟪(ψ₁ : H), (ψ₂ : H)⟫_ℂ).im = 0 ∧
          (∀ ψ₂' : T₂.domain, ‖(ψ₂' : H)‖ = 1 → T₂ ψ₂' = (T₂.groundEnergy : ℂ) • (ψ₂' : H) →
            0 ≤ (⟪(ψ₁ : H), (ψ₂' : H)⟫_ℂ).re → (⟪(ψ₁ : H), (ψ₂' : H)⟫_ℂ).im = 0 → ψ₂' = ψ₂) ∧
          T₂.HasSpectralGapAt hT₂ T₂.groundEnergy (Δ₁ / 2) ∧
          ((T₁.realSpectrum \ {T₁.groundEnergy}).Nonempty → Δ₁ / 2 ≤ T₂.spectralGap) ∧
          |T₂.groundEnergy - T₁.groundEnergy| ≤ K_e * δ ∧ ‖(ψ₂ : H) - (ψ₁ : H)‖ ≤ K₀ * δ ∧
          ‖A.rpow hA hA_nn (1 / 2)
              (⟨(ψ₂ : H), hdom₂ ψ₂.2⟩ - ⟨(ψ₁ : H), hdom₁ ψ₁.2⟩)‖ ≤ K_half * δ := by
  obtain ⟨δ₀, hδ₀, K_e, hKe, K₀, hK₀, hcore⟩ :=
    exists_simpleGroundState_of_coupling hA hA_nn hA1 hT₁ hdom₁ hc₁ hΔ₁ hcoer₁ hψ₁ hgap₁
  let Ah := A.rpow hA hA_nn (1 / 2); let e₁ := T₁.groundEnergy
  set Aψ₁ : ℝ := ‖Ah ⟨(ψ₁ : H), hdom₁ ψ₁.2⟩‖
  set K_half : ℝ := Real.sqrt (2 * c₁⁻¹ * ((|e₁| + K_e + |C₁|) * K₀ ^ 2 + K_e * K₀ +
    Aψ₁ ^ 2 / (2 * c₁) + 1)) + 1
  refine ⟨min δ₀ 1, by positivity, K_e, hKe, K₀, hK₀, K_half, by positivity, ?_⟩
  intro T₂ hT₂ hdom₂ q₂ hq₂ hcoer_q₂ δ hδ hδ_le hq_diff
  have hcoer₂ : ∀ u : T₂.domain, c₁ * ‖Ah ⟨(u : H), hdom₂ u.2⟩‖ ^ 2 ≤
      (⟪(u : H), T₂ u⟫_ℂ).re + C₁ * ‖(u : H)‖ ^ 2 := fun u ↦ by
    have h := hcoer_q₂ ⟨(u : H), hdom₂ u.2⟩; rwa [hq₂ ⟨(u : H), hdom₂ u.2⟩ u] at h
  obtain ⟨ψ₂, hsimple₂, hre_ge, him_zero, huniq, hgap₂, hgap_val, hdiff_e, hdiff_H⟩ :=
    hcore hT₂ hdom₂ hcoer₂ hδ (hδ_le.trans (min_le_left _ _)) fun u₁ u₂ ↦ by
      rw [← hq₂ ⟨(u₁ : H), hdom₁ u₁.2⟩ u₂, ← hq₁_left u₁ ⟨(u₂ : H), hdom₂ u₂.2⟩]; exact hq_diff _ _
  refine ⟨ψ₂, hsimple₂, by linarith, him_zero, huniq, hgap₂, hgap_val, hdiff_e, hdiff_H, ?_⟩
  set d : Ah.domain := ⟨(ψ₂ : H), hdom₂ ψ₂.2⟩ - ⟨(ψ₁ : H), hdom₁ ψ₁.2⟩
  have hq₂_dd : q₂ d d = (T₂.groundEnergy : ℂ) * ⟪(d : H), (d : H)⟫_ℂ +
      (((T₂.groundEnergy - e₁ : ℝ) : ℂ)) * ⟪(d : H), (ψ₁ : H)⟫_ℂ -
      (q₂ d ⟨(ψ₁ : H), hdom₁ ψ₁.2⟩ - q₁ d ⟨(ψ₁ : H), hdom₁ ψ₁.2⟩) := by
    rw [_root_.map_sub (q₂ d), hq₂ d ψ₂, hsimple₂.apply_eq, inner_smul_right,
      show q₂ d ⟨(ψ₁ : H), hdom₁ ψ₁.2⟩ =
        q₁ d ⟨(ψ₁ : H), hdom₁ ψ₁.2⟩ + (q₂ d ⟨(ψ₁ : H), hdom₁ ψ₁.2⟩ - q₁ d ⟨(ψ₁ : H), hdom₁ ψ₁.2⟩)
        by ring,
      hq₁_right d ψ₁, hψ₁.apply_eq, inner_smul_right,
      show (ψ₂ : H) = (d : H) + (ψ₁ : H) by simp [d], inner_add_right, Complex.ofReal_sub]; ring
  refine rpow_half_diff_le_of_coer hA hA_nn hc₁ hKe hK₀ hδ
    (hδ_le.trans (min_le_right _ _)) hdiff_e (by simpa [d] using hdiff_H) ((hcoer_q₂ d).trans ?_)
  rw [hq₂_dd, Complex.sub_re, Complex.add_re, re_ofReal_mul_inner_self]
  have hb2 : ((((T₂.groundEnergy - e₁ : ℝ) : ℂ) * ⟪(d : H), (ψ₁ : H)⟫_ℂ)).re ≤
      |T₂.groundEnergy - e₁| * ‖(d : H)‖ :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans <| by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        ((norm_inner_le_norm _ _).trans (by rw [hψ₁.norm_eq, mul_one])) (abs_nonneg _))
  have hb3 : |((q₂ d ⟨(ψ₁ : H), hdom₁ ψ₁.2⟩ - q₁ d ⟨(ψ₁ : H), hdom₁ ψ₁.2⟩)).re| ≤
      δ * ‖Ah d‖ * Aψ₁ :=
    (Complex.abs_re_le_norm _).trans (hq_diff d ⟨(ψ₁ : H), hdom₁ ψ₁.2⟩)
  linarith [(abs_le.mp hb3).1]

/-- **Perturbation stability of simple ground state and spectral gap (Kato–Rellich version).** -/
theorem exists_simpleGroundState_add_of_rpow_half_bound [Nontrivial H] {A T₁ : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative) (hA1 : A.HasLowerBound 1)
    (hT₁ : IsSelfAdjoint T₁) (hdom₁ : T₁.domain ≤ (A.rpow hA hA_nn (1 / 2)).domain)
    {c₁ C₁ Δ₁ : ℝ} (hc₁ : 0 < c₁) (hΔ₁ : 0 < Δ₁)
    (hcoer₁ : ∀ u : T₁.domain, c₁ * ‖A.rpow hA hA_nn (1 / 2) ⟨(u : H), hdom₁ u.2⟩‖ ^ 2 ≤
      (⟪(u : H), T₁ u⟫_ℂ).re + C₁ * ‖(u : H)‖ ^ 2)
    {ψ₁ : T₁.domain} (hψ₁ : T₁.IsSimpleGroundState ψ₁)
    (hgap₁ : T₁.HasSpectralGapAt hT₁ T₁.groundEnergy Δ₁) :
    ∃ δs > 0, ∃ K_e > 0, ∃ K₀ > 0, ∃ K_half > 0,
      ∀ {V : H →ₗ.[ℂ] H}, V.IsFormalAdjoint V → ∀ (hV_dom : T₁.domain ≤ V.domain)
        {δ : ℝ}, 0 ≤ δ → δ ≤ δs →
        (∀ u : T₁.domain, ‖V ⟨(u : H), hV_dom u.2⟩‖ ≤
          δ * ‖A.rpow hA hA_nn (1 / 2) ⟨(u : H), hdom₁ u.2⟩‖) →
        ∃ hTV : IsSelfAdjoint (T₁ + V), ∃ ψ₂ : (T₁ + V).domain,
          (T₁ + V).IsSimpleGroundState ψ₂ ∧
          0 ≤ (⟪(ψ₁ : H), (ψ₂ : H)⟫_ℂ).re ∧ (⟪(ψ₁ : H), (ψ₂ : H)⟫_ℂ).im = 0 ∧
          (∀ ψ₂' : (T₁ + V).domain, ‖(ψ₂' : H)‖ = 1 →
            (T₁ + V) ψ₂' = ((T₁ + V).groundEnergy : ℂ) • (ψ₂' : H) →
            0 ≤ (⟪(ψ₁ : H), (ψ₂' : H)⟫_ℂ).re → (⟪(ψ₁ : H), (ψ₂' : H)⟫_ℂ).im = 0 → ψ₂' = ψ₂) ∧
          (T₁ + V).HasSpectralGapAt hTV (T₁ + V).groundEnergy (Δ₁ / 2) ∧
          ((T₁.realSpectrum \ {T₁.groundEnergy}).Nonempty → Δ₁ / 2 ≤ (T₁ + V).spectralGap) ∧
          |(T₁ + V).groundEnergy - T₁.groundEnergy| ≤ K_e * δ ∧
          ‖(ψ₂ : H) - (ψ₁ : H)‖ ≤ K₀ * δ ∧
          ‖A.rpow hA hA_nn (1 / 2)
              (⟨(ψ₂ : H), hdom₁ ψ₂.2.1⟩ - ⟨(ψ₁ : H), hdom₁ ψ₁.2⟩)‖ ≤ K_half * δ := by
  have hcoer₁_half : ∀ u : T₁.domain,
      (c₁ / 2) * ‖A.rpow hA hA_nn (1 / 2) ⟨(u : H), hdom₁ u.2⟩‖ ^ 2 ≤
        (⟪(u : H), T₁ u⟫_ℂ).re + C₁ * ‖(u : H)‖ ^ 2 := fun u ↦
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans (hcoer₁ u)
  obtain ⟨δ₀, hδ₀, K_e, hKe, K₀, hK₀, hcore⟩ :=
    exists_simpleGroundState_of_coupling hA hA_nn hA1 hT₁ hdom₁ (half_pos hc₁) hΔ₁ hcoer₁_half
      hψ₁ hgap₁
  let Ah := A.rpow hA hA_nn (1 / 2); let e₁ := T₁.groundEnergy
  set Aψ₁ : ℝ := ‖Ah ⟨(ψ₁ : H), hdom₁ ψ₁.2⟩‖
  set δs : ℝ := min (min δ₀ (min (c₁ / 2) (Real.sqrt c₁))) 1
  set K_half : ℝ := Real.sqrt (2 * (c₁ / 2)⁻¹ * ((|e₁| + K_e + |C₁|) * K₀ ^ 2 + K_e * K₀ +
    Aψ₁ ^ 2 / (2 * (c₁ / 2)) + 1)) + 1
  refine ⟨δs, by positivity, K_e, hKe, K₀, hK₀, K_half, by positivity, ?_⟩
  intro V hV_sym hV_dom δ hδ hδ_le hV_bd
  have hTV : IsSelfAdjoint (T₁ + V) := isSelfAdjoint_add_of_rpow_half_bound hT₁ hA hA_nn hdom₁ hc₁
    hδ ((hδ_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      |>.trans_lt (Real.sqrt_lt_sqrt hc₁.le (by linarith))) hcoer₁ hV_sym hV_dom hV_bd
  have hdom₂ : (T₁ + V).domain ≤ Ah.domain := fun x hx ↦ hdom₁ hx.1
  have hδ_c : δ ≤ c₁ / 2 :=
    hδ_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hcoer₂ : ∀ u : (T₁ + V).domain, (c₁ / 2) * ‖Ah ⟨(u : H), hdom₂ u.2⟩‖ ^ 2 ≤
      (⟪(u : H), (T₁ + V) u⟫_ℂ).re + C₁ * ‖(u : H)‖ ^ 2 := fun u ↦ by
    rw [LinearPMap.add_apply, inner_add_right, Complex.add_re]
    have hnorm_u := norm_le_rpow_half_of_hasLowerBound_one hA hA_nn hA1 ⟨(u : H), hdom₁ u.2.1⟩
    have hv_re : -(δ * ‖Ah ⟨(u : H), hdom₁ u.2.1⟩‖ ^ 2) ≤ (⟪(u : H), V ⟨(u : H), u.2.2⟩⟫_ℂ).re := by
      have hprod : ‖(u : H)‖ * ‖V ⟨(u : H), u.2.2⟩‖ ≤ δ * ‖Ah ⟨(u : H), hdom₁ u.2.1⟩‖ ^ 2 :=
        (mul_le_mul hnorm_u (hV_bd ⟨(u : H), u.2.1⟩) (norm_nonneg _)
          (norm_nonneg _)).trans_eq (by ring)
      linarith [neg_mul_norm_le_re_inner (u : H) (V ⟨(u : H), u.2.2⟩)]
    nlinarith [hcoer₁ ⟨(u : H), u.2.1⟩, sq_nonneg ‖Ah ⟨(u : H), hdom₁ u.2.1⟩‖]
  have hcoupl : ∀ (u₁ : T₁.domain) (u₂ : (T₁ + V).domain),
      ‖⟪(u₁ : H), (T₁ + V) u₂⟫_ℂ - ⟪T₁ u₁, (u₂ : H)⟫_ℂ‖ ≤
        δ * ‖Ah ⟨(u₁ : H), hdom₁ u₁.2⟩‖ * ‖Ah ⟨(u₂ : H), hdom₂ u₂.2⟩‖ := fun u₁ u₂ ↦ by
    rw [LinearPMap.add_apply, inner_add_right, hT₁.isFormalAdjoint u₁ ⟨(u₂ : H), u₂.2.1⟩,
      add_sub_cancel_left]
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul
      (norm_le_rpow_half_of_hasLowerBound_one hA hA_nn hA1 ⟨(u₁ : H), hdom₁ u₁.2⟩)
      (hV_bd ⟨(u₂ : H), u₂.2.1⟩) (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))
  obtain ⟨ψ₂, hsimple₂, hre_ge, him_zero, huniq, hgap₂, hgap_val, hdiff_e, hdiff_H⟩ :=
    hcore hTV hdom₂ hcoer₂ hδ (hδ_le.trans ((min_le_left _ _).trans (min_le_left _ _))) hcoupl
  refine ⟨hTV, ψ₂, hsimple₂, by linarith, him_zero, huniq, hgap₂, hgap_val, hdiff_e, hdiff_H, ?_⟩
  set ψ₁_TV : (T₁ + V).domain := ⟨(ψ₁ : H), ⟨ψ₁.2, hV_dom ψ₁.2⟩⟩
  set d_TV : (T₁ + V).domain := ψ₂ - ψ₁_TV
  set d : Ah.domain := ⟨(ψ₂ : H), hdom₁ ψ₂.2.1⟩ - ⟨(ψ₁ : H), hdom₁ ψ₁.2⟩
  have hd_eq : (⟨(d_TV : H), hdom₂ d_TV.2⟩ : Ah.domain) = d := Subtype.ext rfl
  have hdH : (d_TV : H) = (d : H) := rfl
  have hid_d : ⟪(d : H), (T₁ + V) d_TV⟫_ℂ =
      ((T₁ + V).groundEnergy : ℂ) * ⟪(d : H), (d : H)⟫_ℂ +
      ((((T₁ + V).groundEnergy - e₁ : ℝ) : ℂ)) * ⟪(d : H), (ψ₁ : H)⟫_ℂ -
      ⟪(d : H), V ⟨(ψ₁ : H), hV_dom ψ₁.2⟩⟫_ℂ := by
    have hTV_ψ₁ : (T₁ + V) ψ₁_TV = (e₁ : ℂ) • (ψ₁ : H) + V ⟨(ψ₁ : H), hV_dom ψ₁.2⟩ := by
      rw [LinearPMap.add_apply, show T₁ ⟨(ψ₁ : H), ψ₁.2⟩ = T₁ ψ₁ from congrArg T₁ (Subtype.ext rfl),
        hψ₁.apply_eq]
    rw [← hdH, map_sub, hsimple₂.apply_eq, hTV_ψ₁, inner_sub_right, inner_add_right,
      inner_smul_right, inner_smul_right,
      show (ψ₂ : H) = (d_TV : H) + (ψ₁ : H) by simp [d_TV, ψ₁_TV],
      inner_add_right, Complex.ofReal_sub]; ring
  refine rpow_half_diff_le_of_coer hA hA_nn (half_pos hc₁) hKe hK₀ hδ
    (hδ_le.trans (min_le_right _ _)) hdiff_e (by simpa [d] using hdiff_H) ?_
  have hc_d := hcoer₂ d_TV; rw [hd_eq, hdH, hid_d, Complex.sub_re, Complex.add_re,
    re_ofReal_mul_inner_self] at hc_d
  refine hc_d.trans ?_
  have hb2 : (((((T₁ + V).groundEnergy - e₁ : ℝ) : ℂ) * ⟪(d : H), (ψ₁ : H)⟫_ℂ)).re ≤
      |(T₁ + V).groundEnergy - e₁| * ‖(d : H)‖ :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans <| by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        ((norm_inner_le_norm _ _).trans (by rw [hψ₁.norm_eq, mul_one])) (abs_nonneg _))
  have hb3 : -(⟪(d : H), V ⟨(ψ₁ : H), hV_dom ψ₁.2⟩⟫_ℂ).re ≤ δ * ‖Ah d‖ * Aψ₁ := by
    have hprod : ‖(d : H)‖ * ‖V ⟨(ψ₁ : H), hV_dom ψ₁.2⟩‖ ≤ δ * ‖Ah d‖ * Aψ₁ :=
      (mul_le_mul (norm_le_rpow_half_of_hasLowerBound_one hA hA_nn hA1 d) (hV_bd ψ₁)
        (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
    linarith [neg_mul_norm_le_re_inner (d : H) (V ⟨(ψ₁ : H), hV_dom ψ₁.2⟩)]
  linarith

private lemma norm_le_of_dense_inner_le {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {z : H} {M : ℝ}
    (hM : 0 ≤ M) (hbd : ∀ u : T.domain, ‖⟪(u : H), z⟫_ℂ‖ ≤ M * ‖(u : H)‖) : ‖z‖ ≤ M := by
  by_cases hz : z = 0
  · rw [hz, norm_zero]; exact hM
  · have hle : ∀ ε > 0, ‖z‖ ^ 2 ≤ M * (‖z‖ + ε) + ε * ‖z‖ := fun ε hε ↦ by
      obtain ⟨u_H, hu_mem, hu_dist⟩ := Metric.mem_closure_iff.mp (hT.dense_domain z) ε hε
      set u : T.domain := ⟨u_H, hu_mem⟩
      have h1 : (⟪(u : H), z⟫_ℂ).re ≤ M * (‖z‖ + ε) :=
        ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hbd u))).trans
          (mul_le_mul_of_nonneg_left (by
            have := norm_sub_norm_le (u : H) z
            rw [norm_sub_rev, ← dist_eq_norm] at this; linarith) hM)
      have h2 : (⟪z - (u : H), z⟫_ℂ).re ≤ ε * ‖z‖ := (re_inner_le_mul_norm _ _).trans
        (mul_le_mul_of_nonneg_right (by rw [← dist_eq_norm]; exact hu_dist.le) (norm_nonneg z))
      have h3 : ‖z‖ ^ 2 = (⟪(u : H), z⟫_ℂ).re + (⟪z - (u : H), z⟫_ℂ).re := by
        rw [← Complex.add_re, ← inner_add_left, add_sub_cancel,
          InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex]
      linarith
    have hsq : ‖z‖ ^ 2 ≤ M * ‖z‖ := le_of_forall_pos_lt_add fun ε hε ↦ by
      have hε' : 0 < ε / (2 * (M + ‖z‖ + 1)) := by positivity
      have := hle (ε / (2 * (M + ‖z‖ + 1))) hε'
      have hmul : (M + ‖z‖) * (ε / (2 * (M + ‖z‖ + 1))) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < 2 * (M + ‖z‖ + 1))]
        nlinarith [hM, norm_nonneg z]
      linarith
    exact le_of_mul_le_mul_left (by nlinarith : ‖z‖ * ‖z‖ ≤ ‖z‖ * M) (norm_pos_iff.mpr hz)

/-- Exact algebraic inner-product formula for the difference of two reduced resolvents
`R₁ - R₂`. -/
theorem inner_reducedResolvent_sub_reducedResolvent {T₁ T₂ : H →ₗ.[ℂ] H}
    (hT₁ : IsSelfAdjoint T₁) (hT₂ : IsSelfAdjoint T₂)
    {Δ₁ Δ₂ : ℝ} (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂)
    (hgap₁ : T₁.HasSpectralGapAt hT₁ T₁.groundEnergy Δ₁)
    (hgap₂ : T₂.HasSpectralGapAt hT₂ T₂.groundEnergy Δ₂) (x y : H) :
    let e₁ := T₁.groundEnergy; let e₂ := T₂.groundEnergy
    let R₁ := T₁.reducedResolvent hT₁ e₁ Δ₁; let R₂ := T₂.reducedResolvent hT₂ e₂ Δ₂
    let P₁ : H →L[ℂ] H := (T₁.spectralPVM hT₁).proj {e₁} (measurableSet_singleton e₁)
    let P₂ : H →L[ℂ] H := (T₂.spectralPVM hT₂).proj {e₂} (measurableSet_singleton e₂)
    ⟪x, (R₁ - R₂) y⟫_ℂ = ⟪x, (P₂ - P₁) (R₁ y) + R₂ ((P₂ - P₁) y)⟫_ℂ +
      (⟪T₂ ⟨R₂ x, reducedResolvent_mem_domain hT₂ hΔ₂ hgap₂ x⟩, R₁ y⟫_ℂ -
       ⟪R₂ x, T₁ ⟨R₁ y, reducedResolvent_mem_domain hT₁ hΔ₁ hgap₁ y⟩⟫_ℂ) -
      ((e₂ - e₁ : ℝ) : ℂ) * ⟪R₂ x, R₁ y⟫_ℂ := by
  intro e₁ e₂ R₁ R₂ P₁ P₂
  have hP₂_sa : IsSelfAdjoint P₂ := (T₂.spectralPVM hT₂).isSelfAdjoint_proj _ _
  have hR₂_sa : IsSelfAdjoint R₂ := isSelfAdjoint_reducedResolvent hT₂ e₂ Δ₂
  have hQ₁ : T₁ ⟨R₁ y, reducedResolvent_mem_domain hT₁ hΔ₁ hgap₁ y⟩ - (e₁ : ℂ) • R₁ y =
      y - P₁ y := by simpa [P₁] using apply_reducedResolvent_sub_smul hT₁ hΔ₁ hgap₁ y
  have hQ₂ : T₂ ⟨R₂ x, reducedResolvent_mem_domain hT₂ hΔ₂ hgap₂ x⟩ - (e₂ : ℂ) • R₂ x =
      x - P₂ x := by simpa [P₂] using apply_reducedResolvent_sub_smul hT₂ hΔ₂ hgap₂ x
  have hP₁R₁ : P₁ (R₁ y) = 0 := proj_singleton_reducedResolvent_apply hT₁ e₁ Δ₁ y
  have hP₂R₂ : P₂ (R₂ x) = 0 := proj_singleton_reducedResolvent_apply hT₂ e₂ Δ₂ x
  have h1 : ⟪x, R₁ y⟫_ℂ = ⟪x, (P₂ - P₁) (R₁ y)⟫_ℂ +
      ⟪T₂ ⟨R₂ x, reducedResolvent_mem_domain hT₂ hΔ₂ hgap₂ x⟩ - (e₂ : ℂ) • R₂ x, R₁ y⟫_ℂ := by
    rw [hQ₂, inner_sub_left, _root_.sub_apply, inner_sub_right,
      ← clm_inner_symm hP₂_sa x (R₁ y), hP₁R₁, inner_zero_right]
    ring
  have h2 : ⟪x, R₂ y⟫_ℂ = -⟪x, R₂ ((P₂ - P₁) y)⟫_ℂ +
      ⟪R₂ x, T₁ ⟨R₁ y, reducedResolvent_mem_domain hT₁ hΔ₁ hgap₁ y⟩ - (e₁ : ℂ) • R₁ y⟫_ℂ := by
    rw [hQ₁, inner_sub_right, _root_.sub_apply, ← clm_inner_symm hR₂_sa x (P₂ y - P₁ y),
      inner_sub_right, ← clm_inner_symm hR₂_sa x y, ← clm_inner_symm hP₂_sa (R₂ x) y, hP₂R₂,
      inner_zero_left]
    ring
  rw [_root_.sub_apply, inner_sub_right, h1, h2, inner_add_right, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.ofReal_sub]
  ring

/-- **Lipschitz difference bounds for `R₁ - R₂` in `H →L[ℂ] H`, `D(A^{1/2})`, and
`A^{1/2} (R₁ - R₂) A^{1/2}`.** -/
theorem reducedResolvent_sub_bounds_of_coupling {A T₁ T₂ : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative)
    (hT₁ : IsSelfAdjoint T₁) (hT₂ : IsSelfAdjoint T₂)
    (hdom₁ : T₁.domain ≤ (A.rpow hA hA_nn (1 / 2)).domain)
    (hdom₂ : T₂.domain ≤ (A.rpow hA hA_nn (1 / 2)).domain)
    {c₁ C₁ Δ₁ Δ₂ Δ₀ E₀ A₀ K_e K₀ K_half δ : ℝ}
    (hc₁ : 0 < c₁) (hΔ₀ : 0 < Δ₀) (hΔ₁ : Δ₀ ≤ Δ₁) (hΔ₂ : Δ₀ ≤ Δ₂) (hδ : 0 ≤ δ)
    (he₁ : |T₁.groundEnergy| ≤ E₀) (he₂ : |T₂.groundEnergy| ≤ E₀)
    (hKe : 0 ≤ K_e) (hK₀ : 0 ≤ K₀) (hK_half : 0 ≤ K_half)
    (hcoer₁ : ∀ u : T₁.domain, c₁ * ‖A.rpow hA hA_nn (1 / 2) ⟨(u : H), hdom₁ u.2⟩‖ ^ 2 ≤
      (⟪(u : H), T₁ u⟫_ℂ).re + C₁ * ‖(u : H)‖ ^ 2)
    (hcoer₂ : ∀ u : T₂.domain, c₁ * ‖A.rpow hA hA_nn (1 / 2) ⟨(u : H), hdom₂ u.2⟩‖ ^ 2 ≤
      (⟪(u : H), T₂ u⟫_ℂ).re + C₁ * ‖(u : H)‖ ^ 2)
    {ψ₁ : T₁.domain} (hψ₁ : T₁.IsSimpleGroundState ψ₁)
    {ψ₂ : T₂.domain} (hψ₂ : T₂.IsSimpleGroundState ψ₂)
    (hAψ₁ : ‖A.rpow hA hA_nn (1 / 2) ⟨(ψ₁ : H), hdom₁ ψ₁.2⟩‖ ≤ A₀)
    (hAψ₂ : ‖A.rpow hA hA_nn (1 / 2) ⟨(ψ₂ : H), hdom₂ ψ₂.2⟩‖ ≤ A₀)
    (hgap₁ : T₁.HasSpectralGapAt hT₁ T₁.groundEnergy Δ₁)
    (hgap₂ : T₂.HasSpectralGapAt hT₂ T₂.groundEnergy Δ₂)
    (hcoupl : ∀ (u₁ : T₁.domain) (u₂ : T₂.domain),
      ‖⟪(u₁ : H), T₂ u₂⟫_ℂ - ⟪T₁ u₁, (u₂ : H)⟫_ℂ‖ ≤
        δ * ‖A.rpow hA hA_nn (1 / 2) ⟨(u₁ : H), hdom₁ u₁.2⟩‖ *
          ‖A.rpow hA hA_nn (1 / 2) ⟨(u₂ : H), hdom₂ u₂.2⟩‖)
    (hde : |T₂.groundEnergy - T₁.groundEnergy| ≤ K_e * δ)
    (hdH : ‖(ψ₂ : H) - (ψ₁ : H)‖ ≤ K₀ * δ)
    (hdA : ‖A.rpow hA hA_nn (1 / 2) (⟨(ψ₂ : H), hdom₂ ψ₂.2⟩ - ⟨(ψ₁ : H), hdom₁ ψ₁.2⟩)‖ ≤
      K_half * δ) :
    let R₁ := T₁.reducedResolvent hT₁ T₁.groundEnergy Δ₁
    let R₂ := T₂.reducedResolvent hT₂ T₂.groundEnergy Δ₂
    let Ah := A.rpow hA hA_nn (1 / 2)
    let M := c₁⁻¹ * (1 + max (E₀ + |C₁|) 0 * Δ₀⁻¹)
    let K_r := Real.sqrt M * Δ₀ ^ (-(1 / 2 : ℝ))
    let C_R0 := 4 * K₀ * Δ₀⁻¹ + K_r ^ 2 + K_e * Δ₀⁻¹ ^ 2
    let C_R1 := (K_half + K₀ * A₀) * Δ₀⁻¹ + 2 * K_r * K₀ + K_r * M + K_e * K_r * Δ₀⁻¹
    let C_R2 := (2 * K_half + 2 * K₀ * A₀) * K_r + M ^ 2 + K_e * K_r ^ 2
    ‖R₁ - R₂‖ ≤ C_R0 * δ ∧
      (∀ x : H, ∃ hx : (R₁ - R₂) x ∈ Ah.domain, ‖Ah ⟨(R₁ - R₂) x, hx⟩‖ ≤ C_R1 * δ * ‖x‖) ∧
      (∀ u v : Ah.domain, ‖⟪(Ah u : H), (R₁ - R₂) (Ah v)⟫_ℂ‖ ≤ C_R2 * δ * ‖(u : H)‖ * ‖(v : H)‖) ∧
      (∀ v : Ah.domain, ∃ hx : (R₁ - R₂) (Ah v) ∈ Ah.domain,
        ‖Ah ⟨(R₁ - R₂) (Ah v), hx⟩‖ ≤ C_R2 * δ * ‖(v : H)‖) := by
  intro R₁ R₂ Ah M K_r C_R0 C_R1 C_R2
  have hΔ₁_pos : 0 < Δ₁ := hΔ₀.trans_le hΔ₁; have hΔ₂_pos : 0 < Δ₂ := hΔ₀.trans_le hΔ₂
  have hA₀_nn : 0 ≤ A₀ := (norm_nonneg _).trans hAψ₁
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hKr_nn : 0 ≤ K_r := by dsimp [K_r]; positivity
  have hM_bd (e Δ : ℝ) (he : |e| ≤ E₀) (hΔ : Δ₀ ≤ Δ) :
      c₁⁻¹ * (1 + max (e + C₁) 0 * Δ⁻¹) ≤ M := by
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (inv_nonneg.mpr hc₁.le)
    exact mul_le_mul (max_le_max (by linarith [(abs_le.mp he).2, le_abs_self C₁]) le_rfl)
      (inv_anti₀ hΔ₀ hΔ) (inv_nonneg.mpr (hΔ₀.trans_le hΔ).le) (le_max_right _ _)
  have hrpow_bd (Δ : ℝ) (hΔ : Δ₀ ≤ Δ) : Δ ^ (-(1 / 2 : ℝ)) ≤ Δ₀ ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg (hΔ₀.trans_le hΔ).le, Real.rpow_neg hΔ₀.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hΔ₀ _) (Real.rpow_le_rpow hΔ₀.le hΔ (by norm_num))
  have hR₁_op : ‖R₁‖ ≤ Δ₀⁻¹ :=
    (norm_reducedResolvent_le hT₁ hΔ₁_pos hgap₁).trans (inv_anti₀ hΔ₀ hΔ₁)
  have hR₂_op : ‖R₂‖ ≤ Δ₀⁻¹ :=
    (norm_reducedResolvent_le hT₂ hΔ₂_pos hgap₂).trans (inv_anti₀ hΔ₀ hΔ₂)
  have hR₁_Ah (x : H) : ∃ hx : R₁ x ∈ Ah.domain, ‖Ah ⟨R₁ x, hx⟩‖ ≤ K_r * ‖x‖ := by
    obtain ⟨hx, hbd⟩ := reducedResolvent_mem_rpow_half_domain hT₁ hA hA_nn hdom₁ hΔ₁_pos hc₁ hgap₁
      hcoer₁ x
    exact ⟨hx, hbd.trans (mul_le_mul_of_nonneg_right (mul_le_mul (Real.sqrt_le_sqrt
      (hM_bd _ _ he₁ hΔ₁)) (hrpow_bd _ hΔ₁) (Real.rpow_nonneg hΔ₁_pos.le _)
      (Real.sqrt_nonneg _)) (norm_nonneg x))⟩
  have hR₂_Ah (x : H) : ∃ hx : R₂ x ∈ Ah.domain, ‖Ah ⟨R₂ x, hx⟩‖ ≤ K_r * ‖x‖ := by
    obtain ⟨hx, hbd⟩ := reducedResolvent_mem_rpow_half_domain hT₂ hA hA_nn hdom₂ hΔ₂_pos hc₁ hgap₂
      hcoer₂ x
    exact ⟨hx, hbd.trans (mul_le_mul_of_nonneg_right (mul_le_mul (Real.sqrt_le_sqrt
      (hM_bd _ _ he₂ hΔ₂)) (hrpow_bd _ hΔ₂) (Real.rpow_nonneg hΔ₂_pos.le _)
      (Real.sqrt_nonneg _)) (norm_nonneg x))⟩
  have hR₁_AA (v : Ah.domain) :
      ∃ hx : R₁ (Ah v) ∈ Ah.domain, ‖Ah ⟨R₁ (Ah v), hx⟩‖ ≤ M * ‖(v : H)‖ := by
    obtain ⟨_, hx, hbd⟩ := reducedResolvent_rpow_half_mem_rpow_half_domain hT₁ hA hA_nn hdom₁
      hΔ₁_pos hc₁ hgap₁ hcoer₁ v
    exact ⟨hx, hbd.trans (mul_le_mul_of_nonneg_right (hM_bd _ _ he₁ hΔ₁) (norm_nonneg _))⟩
  have hR₂_AA (u : Ah.domain) :
      ∃ hx : R₂ (Ah u) ∈ Ah.domain, ‖Ah ⟨R₂ (Ah u), hx⟩‖ ≤ M * ‖(u : H)‖ := by
    obtain ⟨_, hx, hbd⟩ := reducedResolvent_rpow_half_mem_rpow_half_domain hT₂ hA hA_nn hdom₂
      hΔ₂_pos hc₁ hgap₂ hcoer₂ u
    exact ⟨hx, hbd.trans (mul_le_mul_of_nonneg_right (hM_bd _ _ he₂ hΔ₂) (norm_nonneg _))⟩
  have hAh_sa : IsSelfAdjoint Ah := isSelfAdjoint_rpow hA hA_nn (1 / 2)
  have hR₁_A_norm (v : Ah.domain) : ‖R₁ (Ah v)‖ ≤ K_r * ‖(v : H)‖ := by
    by_cases hz : R₁ (Ah v) = 0
    · rw [hz, norm_zero]; positivity
    · obtain ⟨hRx, hbd⟩ := hR₁_Ah (R₁ (Ah v))
      have hsq : ‖R₁ (Ah v)‖ ^ 2 ≤ K_r * ‖R₁ (Ah v)‖ * ‖(v : H)‖ := by
        rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex,
          ← clm_inner_symm (isSelfAdjoint_reducedResolvent hT₁ _ _) (R₁ (Ah v)) (Ah v),
          ← hAh_sa.isFormalAdjoint ⟨R₁ (R₁ (Ah v)), hRx⟩ v]
        exact (re_inner_le_mul_norm _ _).trans (mul_le_mul_of_nonneg_right hbd (norm_nonneg _))
      exact le_of_mul_le_mul_left (by nlinarith : ‖R₁ (Ah v)‖ * ‖R₁ (Ah v)‖ ≤
        ‖R₁ (Ah v)‖ * (K_r * ‖(v : H)‖)) (norm_pos_iff.mpr hz)
  have hR₂_A_norm (u : Ah.domain) : ‖R₂ (Ah u)‖ ≤ K_r * ‖(u : H)‖ := by
    by_cases hz : R₂ (Ah u) = 0
    · rw [hz, norm_zero]; positivity
    · obtain ⟨hRx, hbd⟩ := hR₂_Ah (R₂ (Ah u))
      have hsq : ‖R₂ (Ah u)‖ ^ 2 ≤ K_r * ‖R₂ (Ah u)‖ * ‖(u : H)‖ := by
        rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex,
          ← clm_inner_symm (isSelfAdjoint_reducedResolvent hT₂ _ _) (R₂ (Ah u)) (Ah u),
          ← hAh_sa.isFormalAdjoint ⟨R₂ (R₂ (Ah u)), hRx⟩ u]
        exact (re_inner_le_mul_norm _ _).trans (mul_le_mul_of_nonneg_right hbd (norm_nonneg _))
      exact le_of_mul_le_mul_left (by nlinarith : ‖R₂ (Ah u)‖ * ‖R₂ (Ah u)‖ ≤
        ‖R₂ (Ah u)‖ * (K_r * ‖(u : H)‖)) (norm_pos_iff.mpr hz)
  set P₁ : H →L[ℂ] H := (T₁.spectralPVM hT₁).proj {T₁.groundEnergy} (measurableSet_singleton _)
  set P₂ : H →L[ℂ] H := (T₂.spectralPVM hT₂).proj {T₂.groundEnergy} (measurableSet_singleton _)
  have hP₁_eq (z : H) : P₁ z = ⟪(ψ₁ : H), z⟫_ℂ • (ψ₁ : H) :=
    ((isSimpleGroundState_iff_proj_singleton hT₁ ψ₁).mp hψ₁).2 z
  have hP₂_eq (z : H) : P₂ z = ⟪(ψ₂ : H), z⟫_ℂ • (ψ₂ : H) :=
    ((isSimpleGroundState_iff_proj_singleton hT₂ ψ₂).mp hψ₂).2 z
  have hPdiff_split (z : H) : (P₂ - P₁) z =
      ⟪(ψ₂ : H), z⟫_ℂ • ((ψ₂ : H) - (ψ₁ : H)) + ⟪(ψ₂ : H) - (ψ₁ : H), z⟫_ℂ • (ψ₁ : H) := by
    rw [_root_.sub_apply, hP₂_eq, hP₁_eq, smul_sub, inner_sub_left, sub_smul]; abel
  have hPdiff_norm (z : H) : ‖(P₂ - P₁) z‖ ≤ 2 * K₀ * δ * ‖z‖ := by
    rw [hPdiff_split]
    have hb1 : ‖⟪(ψ₂ : H), z⟫_ℂ • ((ψ₂ : H) - (ψ₁ : H))‖ ≤ K₀ * δ * ‖z‖ := by
      rw [norm_smul]
      exact (mul_le_mul ((norm_inner_le_norm _ _).trans (by rw [hψ₂.norm_eq, one_mul])) hdH
        (norm_nonneg _) (norm_nonneg z)).trans_eq (by ring)
    have hb2 : ‖⟪(ψ₂ : H) - (ψ₁ : H), z⟫_ℂ • (ψ₁ : H)‖ ≤ K₀ * δ * ‖z‖ := by
      rw [norm_smul, hψ₁.norm_eq, mul_one]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hdH (norm_nonneg z))
    linarith [norm_add_le (⟪(ψ₂ : H), z⟫_ℂ • ((ψ₂ : H) - (ψ₁ : H)))
      (⟪(ψ₂ : H) - (ψ₁ : H), z⟫_ℂ • (ψ₁ : H))]
  have hPdiff_Ah_left (u : Ah.domain) (z : H) :
      ‖⟪(Ah u : H), (P₂ - P₁) z⟫_ℂ‖ ≤ (K_half + K₀ * A₀) * δ * ‖(u : H)‖ * ‖z‖ := by
    rw [hPdiff_split, inner_add_right, inner_smul_right, inner_smul_right]
    have hA_d : ⟪(Ah u : H), (ψ₂ : H) - (ψ₁ : H)⟫_ℂ =
        ⟪(u : H), Ah (⟨(ψ₂ : H), hdom₂ ψ₂.2⟩ - ⟨(ψ₁ : H), hdom₁ ψ₁.2⟩)⟫_ℂ :=
      hAh_sa.isFormalAdjoint u (⟨(ψ₂ : H), hdom₂ ψ₂.2⟩ - ⟨(ψ₁ : H), hdom₁ ψ₁.2⟩)
    have hA_1 : ⟪(Ah u : H), (ψ₁ : H)⟫_ℂ = ⟪(u : H), Ah ⟨(ψ₁ : H), hdom₁ ψ₁.2⟩⟫_ℂ :=
      hAh_sa.isFormalAdjoint u ⟨(ψ₁ : H), hdom₁ ψ₁.2⟩
    have hb1 : ‖⟪(ψ₂ : H), z⟫_ℂ * ⟪(Ah u : H), (ψ₂ : H) - (ψ₁ : H)⟫_ℂ‖ ≤
        K_half * δ * ‖(u : H)‖ * ‖z‖ := by
      rw [norm_mul, hA_d]
      exact (mul_le_mul ((norm_inner_le_norm _ _).trans (by rw [hψ₂.norm_eq, one_mul]))
        ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hdA (norm_nonneg _)))
        (norm_nonneg _) (norm_nonneg z)).trans_eq (by ring)
    have hb2 : ‖⟪(ψ₂ : H) - (ψ₁ : H), z⟫_ℂ * ⟪(Ah u : H), (ψ₁ : H)⟫_ℂ‖ ≤
        K₀ * A₀ * δ * ‖(u : H)‖ * ‖z‖ := by
      rw [norm_mul, hA_1]
      exact (mul_le_mul ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hdH
        (norm_nonneg z))) ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hAψ₁
        (norm_nonneg _))) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact (norm_add_le _ _).trans ((add_le_add hb1 hb2).trans_eq (by ring))
  have hPdiff_Ah_right (v : Ah.domain) :
      ‖(P₂ - P₁) (Ah v)‖ ≤ (K_half + K₀ * A₀) * δ * ‖(v : H)‖ := by
    rw [hPdiff_split]
    have h2 : ⟪(ψ₂ : H), (Ah v : H)⟫_ℂ = ⟪(Ah ⟨(ψ₂ : H), hdom₂ ψ₂.2⟩ : H), (v : H)⟫_ℂ :=
      (hAh_sa.isFormalAdjoint ⟨(ψ₂ : H), hdom₂ ψ₂.2⟩ v).symm
    have hd : ⟪(ψ₂ : H) - (ψ₁ : H), (Ah v : H)⟫_ℂ =
        ⟪(Ah (⟨(ψ₂ : H), hdom₂ ψ₂.2⟩ - ⟨(ψ₁ : H), hdom₁ ψ₁.2⟩) : H), (v : H)⟫_ℂ :=
      (hAh_sa.isFormalAdjoint (⟨(ψ₂ : H), hdom₂ ψ₂.2⟩ - ⟨(ψ₁ : H), hdom₁ ψ₁.2⟩) v).symm
    have hb1 : ‖⟪(ψ₂ : H), (Ah v : H)⟫_ℂ • ((ψ₂ : H) - (ψ₁ : H))‖ ≤
        K₀ * A₀ * δ * ‖(v : H)‖ := by
      rw [norm_smul, h2]
      exact (mul_le_mul ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hAψ₂
        (norm_nonneg _))) hdH (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hb2 : ‖⟪(ψ₂ : H) - (ψ₁ : H), (Ah v : H)⟫_ℂ • (ψ₁ : H)‖ ≤ K_half * δ * ‖(v : H)‖ := by
      rw [norm_smul, hψ₁.norm_eq, mul_one, hd]
      exact (norm_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right hdA (norm_nonneg _)).trans_eq (by ring))
    exact (norm_add_le _ _).trans ((add_le_add hb1 hb2).trans_eq (by ring))
  have hcoupl_symm (u₁ : T₁.domain) (u₂ : T₂.domain) :
      ‖⟪T₂ u₂, (u₁ : H)⟫_ℂ - ⟪(u₂ : H), T₁ u₁⟫_ℂ‖ ≤
        δ * ‖Ah ⟨(u₁ : H), hdom₁ u₁.2⟩‖ * ‖Ah ⟨(u₂ : H), hdom₂ u₂.2⟩‖ := by
    rw [show ⟪T₂ u₂, (u₁ : H)⟫_ℂ - ⟪(u₂ : H), T₁ u₁⟫_ℂ =
        star (⟪(u₁ : H), T₂ u₂⟫_ℂ - ⟪T₁ u₁, (u₂ : H)⟫_ℂ) by
      simp only [RCLike.star_def, _root_.map_sub, inner_conj_symm], norm_star]
    exact hcoupl u₁ u₂
  have hB0 : ‖R₁ - R₂‖ ≤ C_R0 * δ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    by_cases hy0 : (R₁ - R₂) y = 0
    · rw [hy0, norm_zero]; positivity
    · set x := (R₁ - R₂) y
      have hid := inner_reducedResolvent_sub_reducedResolvent hT₁ hT₂ hΔ₁_pos hΔ₂_pos
        hgap₁ hgap₂ x y
      dsimp only at hid
      have h1 : ‖⟪x, (P₂ - P₁) (R₁ y) + R₂ ((P₂ - P₁) y)⟫_ℂ‖ ≤
          4 * K₀ * Δ₀⁻¹ * δ * ‖x‖ * ‖y‖ := by
        refine (norm_inner_le_norm _ _).trans ?_
        have hPR : ‖(P₂ - P₁) (R₁ y)‖ ≤ 2 * K₀ * Δ₀⁻¹ * δ * ‖y‖ := (hPdiff_norm (R₁ y)).trans
          ((mul_le_mul_of_nonneg_left ((R₁.le_opNorm y).trans (mul_le_mul_of_nonneg_right hR₁_op
            (norm_nonneg y))) (by positivity)).trans_eq (by ring))
        have hRP : ‖R₂ ((P₂ - P₁) y)‖ ≤ 2 * K₀ * Δ₀⁻¹ * δ * ‖y‖ := (R₂.le_opNorm _).trans
          ((mul_le_mul hR₂_op (hPdiff_norm y) (norm_nonneg _) (by positivity)).trans_eq (by ring))
        exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hPR hRP))
          (norm_nonneg x)).trans_eq (by ring)
      have h2 : ‖⟪T₂ ⟨R₂ x, reducedResolvent_mem_domain hT₂ hΔ₂_pos hgap₂ x⟩, R₁ y⟫_ℂ -
          ⟪R₂ x, T₁ ⟨R₁ y, reducedResolvent_mem_domain hT₁ hΔ₁_pos hgap₁ y⟩⟫_ℂ‖ ≤
          K_r ^ 2 * δ * ‖x‖ * ‖y‖ := by
        refine (hcoupl_symm ⟨R₁ y, reducedResolvent_mem_domain hT₁ hΔ₁_pos hgap₁ y⟩
          ⟨R₂ x, reducedResolvent_mem_domain hT₂ hΔ₂_pos hgap₂ x⟩).trans ?_
        have hbd1 : ‖Ah ⟨R₁ y, hdom₁ (reducedResolvent_mem_domain hT₁ hΔ₁_pos hgap₁ y)⟩‖ ≤
            K_r * ‖y‖ := (Subtype.ext rfl : (⟨R₁ y, _⟩ : Ah.domain) =
          ⟨R₁ y, (hR₁_Ah y).1⟩) ▸ (hR₁_Ah y).2
        have hbd2 : ‖Ah ⟨R₂ x, hdom₂ (reducedResolvent_mem_domain hT₂ hΔ₂_pos hgap₂ x)⟩‖ ≤
            K_r * ‖x‖ := (Subtype.ext rfl : (⟨R₂ x, _⟩ : Ah.domain) =
          ⟨R₂ x, (hR₂_Ah x).1⟩) ▸ (hR₂_Ah x).2
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hbd1 hδ) hbd2 (norm_nonneg _)
          (by positivity)).trans_eq (by ring)
      have h3 : ‖((T₂.groundEnergy - T₁.groundEnergy : ℝ) : ℂ) * ⟪R₂ x, R₁ y⟫_ℂ‖ ≤
          K_e * Δ₀⁻¹ ^ 2 * δ * ‖x‖ * ‖y‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hin : ‖⟪R₂ x, R₁ y⟫_ℂ‖ ≤ Δ₀⁻¹ ^ 2 * ‖x‖ * ‖y‖ := (norm_inner_le_norm _ _).trans
          ((mul_le_mul ((R₂.le_opNorm x).trans (mul_le_mul_of_nonneg_right hR₂_op (norm_nonneg x)))
            ((R₁.le_opNorm y).trans (mul_le_mul_of_nonneg_right hR₁_op (norm_nonneg y)))
            (norm_nonneg _) (by positivity)).trans_eq (by ring))
        exact (mul_le_mul hde hin (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hsq : ‖x‖ ^ 2 ≤ C_R0 * δ * ‖x‖ * ‖y‖ := by
        rw [norm_sq_eq_norm_inner_self, show ⟪x, x⟫_ℂ = ⟪x, (R₁ - R₂) y⟫_ℂ from rfl, hid]
        exact ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add h1 h2)) h3)).trans_eq (by dsimp [C_R0]; ring)
      exact le_of_mul_le_mul_left (by nlinarith : ‖x‖ * ‖x‖ ≤ ‖x‖ * (C_R0 * δ * ‖y‖))
        (norm_pos_iff.mpr hy0)
  have hB1 (y : H) : ∃ hx : (R₁ - R₂) y ∈ Ah.domain, ‖Ah ⟨(R₁ - R₂) y, hx⟩‖ ≤ C_R1 * δ * ‖y‖ := by
    have hx : (R₁ - R₂) y ∈ Ah.domain := Ah.domain.sub_mem (hR₁_Ah y).1 (hR₂_Ah y).1
    refine ⟨hx, norm_le_of_dense_inner_le hAh_sa (by positivity) fun u ↦ ?_⟩
    rw [← hAh_sa.isFormalAdjoint u ⟨(R₁ - R₂) y, hx⟩]
    have hid := inner_reducedResolvent_sub_reducedResolvent hT₁ hT₂ hΔ₁_pos hΔ₂_pos
      hgap₁ hgap₂ (Ah u) y
    dsimp only at hid; rw [hid]
    have h1a : ‖⟪(Ah u : H), (P₂ - P₁) (R₁ y)⟫_ℂ‖ ≤ (K_half + K₀ * A₀) * Δ₀⁻¹ * δ *
        ‖(u : H)‖ * ‖y‖ := (hPdiff_Ah_left u (R₁ y)).trans ((mul_le_mul_of_nonneg_left
      ((R₁.le_opNorm y).trans (mul_le_mul_of_nonneg_right hR₁_op (norm_nonneg y)))
      (by positivity)).trans_eq (by ring))
    have h1b : ‖⟪(Ah u : H), R₂ ((P₂ - P₁) y)⟫_ℂ‖ ≤ 2 * K_r * K₀ * δ * ‖(u : H)‖ * ‖y‖ := by
      rw [← clm_inner_symm (isSelfAdjoint_reducedResolvent hT₂ _ _) (Ah u) ((P₂ - P₁) y)]
      exact (norm_inner_le_norm _ _).trans ((mul_le_mul (hR₂_A_norm u) (hPdiff_norm y)
        (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have h2 : ‖⟪T₂ ⟨R₂ (Ah u), reducedResolvent_mem_domain hT₂ hΔ₂_pos hgap₂ (Ah u)⟩, R₁ y⟫_ℂ -
        ⟪R₂ (Ah u), T₁ ⟨R₁ y, reducedResolvent_mem_domain hT₁ hΔ₁_pos hgap₁ y⟩⟫_ℂ‖ ≤
        K_r * M * δ * ‖(u : H)‖ * ‖y‖ := by
      refine (hcoupl_symm ⟨R₁ y, reducedResolvent_mem_domain hT₁ hΔ₁_pos hgap₁ y⟩
        ⟨R₂ (Ah u), reducedResolvent_mem_domain hT₂ hΔ₂_pos hgap₂ (Ah u)⟩).trans ?_
      have hbd1 : ‖Ah ⟨R₁ y, hdom₁ (reducedResolvent_mem_domain hT₁ hΔ₁_pos hgap₁ y)⟩‖ ≤
          K_r * ‖y‖ := (Subtype.ext rfl : (⟨R₁ y, _⟩ : Ah.domain) =
        ⟨R₁ y, (hR₁_Ah y).1⟩) ▸ (hR₁_Ah y).2
      have hbd2 : ‖Ah ⟨R₂ (Ah u),
            hdom₂ (reducedResolvent_mem_domain hT₂ hΔ₂_pos hgap₂ (Ah u))⟩‖ ≤
          M * ‖(u : H)‖ := (Subtype.ext rfl : (⟨R₂ (Ah u), _⟩ : Ah.domain) =
        ⟨R₂ (Ah u), (hR₂_AA u).1⟩) ▸ (hR₂_AA u).2
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hbd1 hδ) hbd2 (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    have h3 : ‖((T₂.groundEnergy - T₁.groundEnergy : ℝ) : ℂ) * ⟪R₂ (Ah u), R₁ y⟫_ℂ‖ ≤
        K_e * K_r * Δ₀⁻¹ * δ * ‖(u : H)‖ * ‖y‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hin : ‖⟪R₂ (Ah u), R₁ y⟫_ℂ‖ ≤ K_r * Δ₀⁻¹ * ‖(u : H)‖ * ‖y‖ :=
        (norm_inner_le_norm _ _).trans ((mul_le_mul (hR₂_A_norm u) ((R₁.le_opNorm y).trans
          (mul_le_mul_of_nonneg_right hR₁_op (norm_nonneg y))) (norm_nonneg _)
          (by positivity)).trans_eq (by ring))
      exact (mul_le_mul hde hin (norm_nonneg _) (by positivity)).trans_eq (by ring)
    rw [inner_add_right]
    exact ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add h1a h1b)) h2)) h3)).trans_eq
      (by dsimp [C_R1]; ring)
  have hB2 (u v : Ah.domain) : ‖⟪(Ah u : H), (R₁ - R₂) (Ah v)⟫_ℂ‖ ≤
      C_R2 * δ * ‖(u : H)‖ * ‖(v : H)‖ := by
    have hid := inner_reducedResolvent_sub_reducedResolvent hT₁ hT₂ hΔ₁_pos hΔ₂_pos
      hgap₁ hgap₂ (Ah u) (Ah v)
    dsimp only at hid; rw [hid, inner_add_right]
    have h1a : ‖⟪(Ah u : H), (P₂ - P₁) (R₁ (Ah v))⟫_ℂ‖ ≤
        (K_half + K₀ * A₀) * K_r * δ * ‖(u : H)‖ * ‖(v : H)‖ :=
      (hPdiff_Ah_left u (R₁ (Ah v))).trans ((mul_le_mul_of_nonneg_left (hR₁_A_norm v)
        (by positivity)).trans_eq (by ring))
    have h1b : ‖⟪(Ah u : H), R₂ ((P₂ - P₁) (Ah v))⟫_ℂ‖ ≤
        (K_half + K₀ * A₀) * K_r * δ * ‖(u : H)‖ * ‖(v : H)‖ := by
      rw [← clm_inner_symm (isSelfAdjoint_reducedResolvent hT₂ _ _) (Ah u) ((P₂ - P₁) (Ah v))]
      exact (norm_inner_le_norm _ _).trans ((mul_le_mul (hR₂_A_norm u) (hPdiff_Ah_right v)
        (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have h2 : ‖⟪T₂ ⟨R₂ (Ah u), reducedResolvent_mem_domain hT₂ hΔ₂_pos hgap₂ (Ah u)⟩,
          R₁ (Ah v)⟫_ℂ -
        ⟪R₂ (Ah u), T₁ ⟨R₁ (Ah v), reducedResolvent_mem_domain hT₁ hΔ₁_pos hgap₁ (Ah v)⟩⟫_ℂ‖ ≤
        M ^ 2 * δ * ‖(u : H)‖ * ‖(v : H)‖ := by
      refine (hcoupl_symm ⟨R₁ (Ah v), reducedResolvent_mem_domain hT₁ hΔ₁_pos hgap₁ (Ah v)⟩
        ⟨R₂ (Ah u), reducedResolvent_mem_domain hT₂ hΔ₂_pos hgap₂ (Ah u)⟩).trans ?_
      have hbd1 : ‖Ah ⟨R₁ (Ah v),
            hdom₁ (reducedResolvent_mem_domain hT₁ hΔ₁_pos hgap₁ (Ah v))⟩‖ ≤
          M * ‖(v : H)‖ := (Subtype.ext rfl : (⟨R₁ (Ah v), _⟩ : Ah.domain) =
        ⟨R₁ (Ah v), (hR₁_AA v).1⟩) ▸ (hR₁_AA v).2
      have hbd2 : ‖Ah ⟨R₂ (Ah u),
            hdom₂ (reducedResolvent_mem_domain hT₂ hΔ₂_pos hgap₂ (Ah u))⟩‖ ≤
          M * ‖(u : H)‖ := (Subtype.ext rfl : (⟨R₂ (Ah u), _⟩ : Ah.domain) =
        ⟨R₂ (Ah u), (hR₂_AA u).1⟩) ▸ (hR₂_AA u).2
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hbd1 hδ) hbd2 (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    have h3 : ‖((T₂.groundEnergy - T₁.groundEnergy : ℝ) : ℂ) * ⟪R₂ (Ah u), R₁ (Ah v)⟫_ℂ‖ ≤
        K_e * K_r ^ 2 * δ * ‖(u : H)‖ * ‖(v : H)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hin : ‖⟪R₂ (Ah u), R₁ (Ah v)⟫_ℂ‖ ≤ K_r ^ 2 * ‖(u : H)‖ * ‖(v : H)‖ :=
        (norm_inner_le_norm _ _).trans ((mul_le_mul (hR₂_A_norm u) (hR₁_A_norm v) (norm_nonneg _)
          (by positivity)).trans_eq (by ring))
      exact (mul_le_mul hde hin (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add h1a h1b)) h2)) h3)).trans_eq
      (by dsimp [C_R2]; ring)
  have hB3 (v : Ah.domain) : ∃ hx : (R₁ - R₂) (Ah v) ∈ Ah.domain,
      ‖Ah ⟨(R₁ - R₂) (Ah v), hx⟩‖ ≤ C_R2 * δ * ‖(v : H)‖ := by
    have hx : (R₁ - R₂) (Ah v) ∈ Ah.domain := Ah.domain.sub_mem (hR₁_AA v).1 (hR₂_AA v).1
    refine ⟨hx, norm_le_of_dense_inner_le hAh_sa (by positivity) fun u ↦ ?_⟩
    rw [← hAh_sa.isFormalAdjoint u ⟨(R₁ - R₂) (Ah v), hx⟩]
    exact (hB2 u v).trans_eq (by ring)
  exact ⟨hB0, hB1, hB2, hB3⟩

end PerturbationStability

end LinearPMap

end
