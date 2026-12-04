/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.QuasilinearElliptic.Caccioppoli

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.BoundedMeanOscillation
import TauCeti.Analysis.Sobolev.W1p.ChainRule

/-!
# Logarithmic Caccioppoli Estimate and Uniform BMO of `log (u + δ)`

This module deduces the interior-ball logarithmic Caccioppoli energy bound for
`(u + δ)⁻¹ gradU` (`log_caccioppoli_ball_supersol`) and the resulting uniform BMO bound for
`log (u + δ)` (`log_bmo_ball_supersol`) for nonnegative weak divergence supersolutions
`-div A(x, ∇u) ≥ a(x)` with `a ≥ 0` under Carathéodory `p`-ellipticity (`1 < p`).

## Main declarations

* `PDE.log_caccioppoli_ball_supersol`: logarithmic gradient `Lᵖ` ball bound for `(u + δ)⁻¹ gradU`.
* `PDE.log_bmo_ball_supersol`: uniform BMO bound for `log (u + δ)` on interior balls.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace PDE

section LogCaccioppoli

/-- **Logarithmic Caccioppoli estimate on interior balls**: for `1 < p`, `C₁, C₂ > 0`, there is a
constant `C > 0` depending only on `(n, p, C₁, C₂)` such that every nonnegative weak divergence
supersolution `-div A(x, ∇u) ≥ a(x)` (`0 ≤ᵐ a`) on `Ω` satisfies
`∫_{B(x₀, r)} ‖(u + δ)⁻¹ gradU‖^p ≤ C r^(-p) |B(x₀, r)|` whenever `closedBall x₀ (2 * r) ⊆ Ω`
(`r > 0`, `δ > 0`). -/
theorem log_caccioppoli_ball_supersol {n : ℕ} {p C₁ C₂ : ℝ}
    (hp1 : 1 < p) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
        {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {a : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {r δ : ℝ},
        IsWeakDivSupersol p C₁ C₂ A Ω u gradU a →
        0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] u →
        0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] a →
        0 < r → 0 < δ → Metric.closedBall x₀ (2 * r) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        (∫ x in Metric.ball x₀ r, ‖(u x + δ)⁻¹ • gradU x‖ ^ p ∂volume) ≤
          C * r ^ (-p) * volume.real (Metric.ball x₀ r) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨c, hc_nn, hcut⟩ := exists_forall_contDiff_cutoff_closedBall (E := E)
  set γ : ℝ := p - 1
  have hγ : 0 < γ := sub_pos.2 hp1
  set q : ℝ := p / (p - 1)
  set m : ℕ := Nat.floor p + 1
  have hm : p < (m : ℝ) := by exact_mod_cast Nat.lt_floor_add_one p
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hq_pos : 0 < q := div_pos hp_pos hγ
  set C₀ : ℝ :=
    (1 / p) * ((m : ℝ) * C₂) ^ p * (2 / (q * C₁ * γ)) ^ (p - 1) / (C₁ * γ / 2) *
      (2 * c) ^ p * (2 : ℝ) ^ n
  refine ⟨max 1 C₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro A Ω u gradU a x₀ r δ hu hu_nn ha_nn hr hδ hBΩ
  obtain ⟨ψ, hψ, hψ_rng, hψ_one, hψ_supp, hψ_grad, -⟩ := hcut x₀ hr.le (by linarith : r < 3 * r / 2)
  have hψ01 : ∀ x, ψ x ∈ Set.Icc 0 1 := fun x ↦ hψ_rng ⟨x, rfl⟩
  have hψ_sub : tsupport ψ ⊆ Metric.ball x₀ (2 * r) :=
    hψ_supp.trans (Metric.closedBall_subset_ball (by linarith))
  have hψΩ : tsupport ψ ⊆ (Ω : Set E) := hψ_sub.trans (Metric.ball_subset_closedBall.trans hBΩ)
  have hψc : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (3 * r / 2))
      ((subset_tsupport ψ).trans hψ_supp)
  let L : Set E := tsupport ψ
  have hnp := negPow_caccioppoli_supersol hu hu_nn hγ hδ hm hψ hψc hψΩ hψ01
  obtain ⟨_, hg_int, hrhs_int⟩ :=
    negPow_caccioppoli_integrableOn hu hu_nn hγ hδ m hψ hψc hψΩ hψ01
  have ha_ge0 : 0 ≤ ∫ x in L, a x * (ψ x ^ m * (u x + δ) ^ (-γ)) ∂volume := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hψΩ ha_nn,
      ae_restrict_of_ae_restrict_of_subset hψΩ hu_nn] with x hax hux
    have hax0 : 0 ≤ a x := hax
    have hux0 : 0 ≤ u x := hux
    exact mul_nonneg hax0 (mul_nonneg (pow_nonneg (hψ01 x).1 _)
      (Real.rpow_nonneg (by linarith) _))
  have hB_sub_L : Metric.ball x₀ r ⊆ L := fun x hx ↦ subset_tsupport ψ
    (by rw [Function.mem_support, hψ_one (Metric.ball_subset_closedBall hx)]; norm_num)
  have h_ball_le :
      (∫ x in Metric.ball x₀ r, ‖(u x + δ)⁻¹ • gradU x‖ ^ p ∂volume) ≤
        ∫ x in L, ψ x ^ m * (u x + δ) ^ (-γ - 1) * ‖gradU x‖ ^ p ∂volume := by
    have h_eq : (∫ x in Metric.ball x₀ r, ‖(u x + δ)⁻¹ • gradU x‖ ^ p ∂volume) =
        ∫ x in Metric.ball x₀ r, ψ x ^ m * (u x + δ) ^ (-γ - 1) * ‖gradU x‖ ^ p ∂volume := by
      refine setIntegral_congr_ae measurableSet_ball ?_
      have h_ball_sub : Metric.ball x₀ r ⊆ (Ω : Set E) :=
        Metric.ball_subset_closedBall.trans
          ((Metric.closedBall_subset_closedBall (by linarith : r ≤ 2 * r)).trans hBΩ)
      filter_upwards [(ae_restrict_iff' measurableSet_ball).1
        (ae_restrict_of_ae_restrict_of_subset h_ball_sub hu_nn)] with x hux hxB
      have hux0 : 0 ≤ u x := hux hxB
      have hpos : 0 < u x + δ := by linarith
      have hψx : ψ x = 1 := hψ_one (Metric.ball_subset_closedBall hxB)
      rw [hψx, one_pow, one_mul,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
        Real.mul_rpow (inv_nonneg.2 hpos.le) (norm_nonneg _), ← Real.rpow_neg_one,
        ← Real.rpow_mul hpos.le]
      have hexp : (-1 : ℝ) * p = -γ - 1 := by dsimp only [γ]; ring
      rw [hexp]
    rw [h_eq]
    refine setIntegral_mono_set hg_int ?_ hB_sub_L.eventuallySubset
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hψΩ hu_nn] with x hux
    have hux0 : 0 ≤ u x := hux
    exact mul_nonneg (mul_nonneg (pow_nonneg (hψ01 x).1 _) (Real.rpow_nonneg (by linarith) _))
      (Real.rpow_nonneg (norm_nonneg _) _)
  have h_rhs_le :
      (∫ x in L, ‖∇ ψ x‖ ^ p * (u x + δ) ^ (p - 1 - γ) ∂volume) ≤
        (2 * c) ^ p * r ^ (-p) * (2 : ℝ) ^ n * volume.real (Metric.ball x₀ r) := by
    have hrhs_eq : (∫ x in L, ‖∇ ψ x‖ ^ p * (u x + δ) ^ (p - 1 - γ) ∂volume) =
        ∫ x in L, ‖∇ ψ x‖ ^ p ∂volume := by
      refine setIntegral_congr_ae hψc.isCompact.measurableSet ?_
      filter_upwards with x _
      have hz : p - 1 - γ = 0 := by dsimp only [γ]; ring
      rw [hz, Real.rpow_zero, mul_one]
    have hgrad_le : ∀ x, ‖∇ ψ x‖ ^ p ≤ (2 * c) ^ p * r ^ (-p) := fun x ↦ by
      have h1 : ‖∇ ψ x‖ ≤ (2 * c) * r⁻¹ := by
        have h' := hψ_grad x
        have hgap : 3 * r / 2 - r = r / 2 := by ring
        rw [hgap] at h'
        calc ‖∇ ψ x‖ ≤ c / (r / 2) := h'
          _ = 2 * c * r⁻¹ := by ring
      calc ‖∇ ψ x‖ ^ p ≤ (2 * c * r⁻¹) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) h1 hp_pos.le
        _ = (2 * c) ^ p * (r⁻¹) ^ p := Real.mul_rpow (by positivity) (inv_nonneg.2 hr.le)
        _ = (2 * c) ^ p * r ^ (-p) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_mul hr.le, neg_one_mul]
    have h_gradp_int : IntegrableOn (fun x ↦ ‖∇ ψ x‖ ^ p) L volume :=
      ((hψ.continuous_gradient (by simp)).norm.rpow_const
        (fun _ ↦ Or.inr hp_pos.le)).continuousOn.integrableOn_compact hψc.isCompact
    have hL_int : IntegrableOn (fun _ : E ↦ (2 * c) ^ p * r ^ (-p)) L volume :=
      integrableOn_const hψc.isCompact.measure_lt_top.ne
    have h_mono : (∫ x in L, ‖∇ ψ x‖ ^ p ∂volume) ≤
        ∫ _ in L, (2 * c) ^ p * r ^ (-p) ∂volume :=
      integral_mono_ae h_gradp_int hL_int (ae_of_all _ fun x ↦ hgrad_le x)
    rw [hrhs_eq]
    calc ∫ x in L, ‖∇ ψ x‖ ^ p ∂volume
        ≤ ∫ _ in L, (2 * c) ^ p * r ^ (-p) ∂volume := h_mono
      _ = ((2 * c) ^ p * r ^ (-p)) * volume.real L := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ((2 * c) ^ p * r ^ (-p)) * volume.real (Metric.ball x₀ (2 * r)) :=
          mul_le_mul_of_nonneg_left
            (measureReal_mono hψ_sub measure_ball_lt_top.ne) (by positivity)
      _ = (2 * c) ^ p * r ^ (-p) * (2 : ℝ) ^ n * volume.real (Metric.ball x₀ r) := by
          rw [volume_real_ball_mul_pos x₀ zero_lt_two hr]; ring
  have hden_pos : 0 < C₁ * γ / 2 := by positivity
  have h_mid : (C₁ * γ / 2) * (∫ x in Metric.ball x₀ r, ‖(u x + δ)⁻¹ • gradU x‖ ^ p ∂volume) ≤
      (1 / p) * ((m : ℝ) * C₂) ^ p * (2 / (q * C₁ * γ)) ^ (p - 1) *
        ((2 * c) ^ p * r ^ (-p) * (2 : ℝ) ^ n * volume.real (Metric.ball x₀ r)) := by
    have h1 : (C₁ * γ / 2) * (∫ x in Metric.ball x₀ r, ‖(u x + δ)⁻¹ • gradU x‖ ^ p ∂volume) ≤
        (C₁ * γ / 2) * ∫ x in L, ψ x ^ m * (u x + δ) ^ (-γ - 1) * ‖gradU x‖ ^ p ∂volume :=
      mul_le_mul_of_nonneg_left h_ball_le hden_pos.le
    have h2 : (C₁ * γ / 2) * ∫ x in L, ψ x ^ m * (u x + δ) ^ (-γ - 1) * ‖gradU x‖ ^ p ∂volume ≤
        (1 / p) * ((m : ℝ) * C₂) ^ p * (2 / (q * C₁ * γ)) ^ (p - 1) *
          ∫ x in L, ‖∇ ψ x‖ ^ p * (u x + δ) ^ (p - 1 - γ) ∂volume := by
      linarith [hnp]
    have h3 : (1 / p) * ((m : ℝ) * C₂) ^ p * (2 / (q * C₁ * γ)) ^ (p - 1) *
          ∫ x in L, ‖∇ ψ x‖ ^ p * (u x + δ) ^ (p - 1 - γ) ∂volume ≤
        (1 / p) * ((m : ℝ) * C₂) ^ p * (2 / (q * C₁ * γ)) ^ (p - 1) *
          ((2 * c) ^ p * r ^ (-p) * (2 : ℝ) ^ n * volume.real (Metric.ball x₀ r)) := by
      gcongr
    exact h1.trans (h2.trans h3)
  have h_div := (le_div_iff₀' hden_pos).2 h_mid
  have h_rew :
      ((1 / p) * ((m : ℝ) * C₂) ^ p * (2 / (q * C₁ * γ)) ^ (p - 1) *
          ((2 * c) ^ p * r ^ (-p) * (2 : ℝ) ^ n * volume.real (Metric.ball x₀ r))) /
        (C₁ * γ / 2) =
        C₀ * r ^ (-p) * volume.real (Metric.ball x₀ r) := by
    dsimp only [C₀]; ring
  rw [h_rew] at h_div
  refine h_div.trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right 1 C₀) (Real.rpow_nonneg hr.le _))
    measureReal_nonneg

/-- **Uniform BMO estimate for `log (u + δ)`**: for `1 < p`, `C₁, C₂ > 0`, there exists `M > 0`
depending only on `(n, p, C₁, C₂)` such that whenever `IsWeakDivSupersol p C₁ C₂ A Ω u gradU a`
with `0 ≤ᵐ u` and `0 ≤ᵐ a` on `Ω`, `r > 0`, `δ > 0`, and `closedBall x₀ (2 * r) ⊆ Ω`, the
logarithm `log (u + δ)` is integrable on `ball x₀ r` with mean oscillation at most `M`. -/
theorem log_bmo_ball_supersol {n : ℕ} {p C₁ C₂ : ℝ}
    (hp1 : 1 < p) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ M : ℝ, 0 < M ∧
      ∀ {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
        {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {a : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {r δ : ℝ},
        IsWeakDivSupersol p C₁ C₂ A Ω u gradU a →
        0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] u →
        0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] a →
        0 < r → 0 < δ → Metric.closedBall x₀ (2 * r) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        IntegrableOn (fun x ↦ Real.log (u x + δ)) (Metric.ball x₀ r) volume ∧
          (⨍ x in Metric.ball x₀ r,
            |Real.log (u x + δ) - ⨍ z in Metric.ball x₀ r, Real.log (u z + δ) ∂volume| ∂volume) ≤
            M := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨C_log, hC_log_pos, hlog⟩ := log_caccioppoli_ball_supersol (n := n) hp1 hC₁ hC₂
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hpE_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpE0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp1.le⟩
  set M : ℝ := 2 ^ (n + 1) * C_log ^ (1 / p)
  refine ⟨M, by positivity, ?_⟩
  intro A Ω u gradU a x₀ r δ hu hu_nn ha_nn hr hδ hBΩ
  let B : Opens E := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
  have hBΩ' : (B : Set E) ⊆ (Ω : Set E) :=
    Metric.ball_subset_closedBall.trans
      ((Metric.closedBall_subset_closedBall (by linarith : r ≤ 2 * r)).trans hBΩ)
  have hB_cl : closure (B : Set E) ⊆ (Ω : Set E) :=
    Metric.closure_ball_subset_closedBall.trans
      ((Metric.closedBall_subset_closedBall (by linarith : r ≤ 2 * r)).trans hBΩ)
  obtain ⟨v_B, hv_val, hv_grad⟩ :=
    (hu.w1pLoc.add_const δ).exists_w1p_of_isBounded hp1.le Metric.isBounded_ball hB_cl
  have hv_ge : ∀ᵐ x ∂volume.restrict (B : Set E), δ ≤ W1p.value v_B x := by
    filter_upwards [hv_val, ae_restrict_of_ae_restrict_of_subset hBΩ' hu_nn] with x hxv hux
    have hux0 : 0 ≤ u x := hux
    linarith
  obtain ⟨w, hw_val, hw_grad⟩ := W1p.exists_value_gradient_ae_eq_log hpE_top hδ hv_ge
  have hw_val' : (W1p.value w : E → ℝ) =ᵐ[volume.restrict (B : Set E)] fun x ↦ Real.log (u x + δ) :=
    hw_val.trans (hv_val.mono fun _ h ↦ by dsimp only; rw [h])
  have hw_grad' :
      (W1p.gradient w : E → E) =ᵐ[volume.restrict (B : Set E)]
        fun x ↦ (u x + δ)⁻¹ • gradU x := by
    filter_upwards [hw_grad, hv_val, hv_grad] with x hgw hvx hgx
    rw [hgw, hvx, hgx]
  have hint_v := W1p.integrableOn_log_value hpE_top hδ hv_ge Subset.rfl measure_ball_lt_top.ne
  have hint_log : IntegrableOn (fun x ↦ Real.log (u x + δ)) (Metric.ball x₀ r) volume :=
    hint_v.congr_fun_ae (hv_val.mono fun _ h ↦ by dsimp only; rw [h])
  refine ⟨hint_log, ?_⟩
  have h_bmo := W1p.setLAverage_enorm_value_sub_setAverage_ball_le_mul_measure_rpow
    (x := x₀) (r := r) Subset.rfl w
  have h_avg_eq : (⨍ z in Metric.ball x₀ r, W1p.value w z ∂volume) =
      ⨍ z in Metric.ball x₀ r, Real.log (u z + δ) ∂volume := by
    have hw_val_b : (W1p.value w : E → ℝ) =ᵐ[volume.restrict (Metric.ball x₀ r)]
        fun x ↦ Real.log (u x + δ) := hw_val'
    simp only [setAverage_eq, integral_congr_ae hw_val_b]
  have h_ball_pos : volume (Metric.ball x₀ r) ≠ 0 := (measure_ball_pos volume x₀ hr).ne'
  have h_ball_top : volume (Metric.ball x₀ r) ≠ ⊤ := measure_ball_lt_top.ne
  have h_osc_int : IntegrableOn
      (fun x ↦ Real.log (u x + δ) - ⨍ z in Metric.ball x₀ r, Real.log (u z + δ) ∂volume)
      (Metric.ball x₀ r) volume :=
    hint_log.sub (integrableOn_const h_ball_top)
  have h_enorm_lhs :
      (⨍⁻ y in Metric.ball x₀ r,
          ‖W1p.value w y - ⨍ z in Metric.ball x₀ r, W1p.value w z ∂volume‖ₑ ∂volume) =
        ENNReal.ofReal (⨍ x in Metric.ball x₀ r,
          |Real.log (u x + δ) - ⨍ z in Metric.ball x₀ r, Real.log (u z + δ) ∂volume| ∂volume) := by
    have h_l_eq :
        (∫⁻ y in Metric.ball x₀ r,
            ‖W1p.value w y - ⨍ z in Metric.ball x₀ r, W1p.value w z ∂volume‖ₑ ∂volume) =
          ∫⁻ x in Metric.ball x₀ r,
            ‖Real.log (u x + δ) - ⨍ z in Metric.ball x₀ r, Real.log (u z + δ) ∂volume‖ₑ ∂volume :=
      lintegral_congr_ae (hw_val'.mono fun _ hx ↦ by dsimp only; rw [hx, h_avg_eq])
    rw [setLAverage_eq, h_l_eq, ← ofReal_integral_norm_eq_lintegral_eNorm h_osc_int]
    simp only [Real.norm_eq_abs, setAverage_eq, smul_eq_mul, inv_mul_eq_div, Measure.real_def]
    rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos h_ball_pos h_ball_top),
      ENNReal.ofReal_toReal h_ball_top]
  have h_cac := hlog hu hu_nn ha_nn hr hδ hBΩ
  have h_elp :
      eLpNorm (W1p.gradient w) (ENNReal.ofReal p) (volume.restrict (Metric.ball x₀ r)) ≤
        ENNReal.ofReal ((C_log ^ (1 / p) * r⁻¹) * volume.real (Metric.ball x₀ r) ^ (1 / p)) := by
    have hsm : AEStronglyMeasurable (W1p.gradient w : E → E) (volume.restrict (Metric.ball x₀ r)) :=
      Lp.aestronglyMeasurable _
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE0 hpE_top hsm, ENNReal.toReal_ofReal hp_pos.le]
    have h_lint :
        (∫⁻ x in Metric.ball x₀ r, ‖W1p.gradient w x‖ₑ ^ p ∂volume) =
          ENNReal.ofReal (∫ x in Metric.ball x₀ r, ‖(u x + δ)⁻¹ • gradU x‖ ^ p ∂volume) := by
      have h_congr :
          (∫⁻ x in Metric.ball x₀ r, ‖W1p.gradient w x‖ₑ ^ p ∂volume) =
            ∫⁻ x in Metric.ball x₀ r, ENNReal.ofReal (‖(u x + δ)⁻¹ • gradU x‖ ^ p) ∂volume := by
        refine lintegral_congr_ae (hw_grad'.mono fun _ hx ↦ ?_)
        dsimp only
        rw [hx, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
      have h_int_p : IntegrableOn (fun x ↦ ‖(u x + δ)⁻¹ • gradU x‖ ^ p)
          (Metric.ball x₀ r) volume := by
        have hg_lp : MemLp (W1p.gradient w) (ENNReal.ofReal p) (volume.restrict (B : Set E)) :=
          Lp.memLp _
        have hg_lp' : MemLp (fun x ↦ (u x + δ)⁻¹ • gradU x) (ENNReal.ofReal p)
            (volume.restrict (Metric.ball x₀ r)) := hg_lp.ae_eq hw_grad'
        change Integrable (fun x ↦ ‖(u x + δ)⁻¹ • gradU x‖ ^ p) (volume.restrict (Metric.ball x₀ r))
        simpa only [ENNReal.toReal_ofReal hp_pos.le] using hg_lp'.integrable_norm_rpow hpE0 hpE_top
      have h_norm_eq : (∫ x in Metric.ball x₀ r, ‖(u x + δ)⁻¹ • gradU x‖ ^ p ∂volume) =
          ∫ x in Metric.ball x₀ r, ‖‖(u x + δ)⁻¹ • gradU x‖ ^ p‖ ∂volume :=
        integral_congr_ae (ae_of_all _ fun x ↦
          (Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).symm)
      rw [h_congr, h_norm_eq, ofReal_integral_norm_eq_lintegral_eNorm h_int_p]
      refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rw [h_lint, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (∫ x in Metric.ball x₀ r, ‖(u x + δ)⁻¹ • gradU x‖ ^ p ∂volume) ^ (1 / p)
        ≤ (C_log * r ^ (-p) * volume.real (Metric.ball x₀ r)) ^ (1 / p) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) h_cac
            (by positivity)
      _ = (C_log * r ^ (-p)) ^ (1 / p) * volume.real (Metric.ball x₀ r) ^ (1 / p) :=
          Real.mul_rpow (mul_nonneg hC_log_pos.le (Real.rpow_nonneg hr.le _))
            measureReal_nonneg
      _ = C_log ^ (1 / p) * (r ^ (-p)) ^ (1 / p) * volume.real (Metric.ball x₀ r) ^ (1 / p) := by
          rw [Real.mul_rpow hC_log_pos.le (Real.rpow_nonneg hr.le _)]
      _ = (C_log ^ (1 / p) * r⁻¹) * volume.real (Metric.ball x₀ r) ^ (1 / p) := by
          rw [← Real.rpow_mul hr.le, neg_mul, mul_one_div_cancel hp_pos.ne', Real.rpow_neg_one]
  have h_fin : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  have h_rhs_eq :
      ENNReal.ofReal (2 ^ (Module.finrank ℝ E + 1) * r) * volume (Metric.ball x₀ r) ^
          (-(ENNReal.ofReal p).toReal⁻¹) *
          ENNReal.ofReal ((C_log ^ (1 / p) * r⁻¹) * volume.real (Metric.ball x₀ r) ^ (1 / p)) =
        ENNReal.ofReal M := by
    have hvol_pos : 0 < volume.real (Metric.ball x₀ r) := ENNReal.toReal_pos h_ball_pos h_ball_top
    rw [h_fin, ENNReal.toReal_ofReal hp_pos.le,
      ← ENNReal.ofReal_toReal h_ball_top, ← Measure.real_def,
      ENNReal.ofReal_rpow_of_pos hvol_pos, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h_rad : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
    have h_vol : volume.real (Metric.ball x₀ r) ^ (-p⁻¹) *
        volume.real (Metric.ball x₀ r) ^ (1 / p) = 1 := by
      rw [← Real.rpow_add hvol_pos, one_div, neg_add_cancel, Real.rpow_zero]
    calc 2 ^ (n + 1) * r * volume.real (Metric.ball x₀ r) ^ (-p⁻¹) *
          (C_log ^ (1 / p) * r⁻¹ * volume.real (Metric.ball x₀ r) ^ (1 / p))
        = (2 ^ (n + 1) * C_log ^ (1 / p)) * (r * r⁻¹) *
            (volume.real (Metric.ball x₀ r) ^ (-p⁻¹) *
              volume.real (Metric.ball x₀ r) ^ (1 / p)) := by ring
      _ = M := by rw [h_rad, h_vol, mul_one, mul_one]
  have h_fin_enn :
      ENNReal.ofReal (⨍ x in Metric.ball x₀ r,
        |Real.log (u x + δ) - ⨍ z in Metric.ball x₀ r, Real.log (u z + δ) ∂volume| ∂volume) ≤
        ENNReal.ofReal M := by
    rw [← h_enorm_lhs, ← h_rhs_eq]
    exact h_bmo.trans (mul_le_mul' le_rfl h_elp)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h_fin_enn

end LogCaccioppoli

end PDE
