/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.HyperbolicPersistence

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Dichotomy Tail Decay and Green-Integral Parameter Continuity

Provides exponential-dichotomy tail decay and weighted Green-integral parameter continuity for
families of retracted Green fixed points and asymptotic ODE deviations in Banach spaces `E`.

## Main declarations

* `ODE.tendsto_atBot_of_dichotomy_tail`: bounded perturbations of an exponentially dichotomic
  linear ODE on `(-∞, p₀]` with small Lipschitz forcing converge to `0` as `t → -∞`.
* `ODE.exists_nhdsWithin_forall_Icc_norm_lt`: uniform-in-compact-interval parameter neighborhood
  for continuous families vanishing at a base parameter `p₀`.
* `ODE.continuousOn_retracted_green_fixedPt`: joint continuity `(p, t) ↦ u_star p t` of
  parameter-dependent Green-integral fixed points `u_star p = A.greenIntegral P (F p (u_star p))`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric NormedSpace Real Set Topology
open scoped BoundedContinuousFunction NNReal

namespace ODE

section ParametricContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hasDerivAt_exp_sub_smul_apply [CompleteSpace E] {A : E →L[ℝ] E} {Δ R : ℝ → E}
    {τ s : ℝ} (hΔ : HasDerivAt Δ (A (Δ τ) + R τ) τ) :
    HasDerivAt (fun r ↦ exp ((s - r) • A) (Δ r)) (exp ((s - τ) • A) (R τ)) τ := by
  have hexp : HasDerivAt (fun r ↦ exp ((s - r) • A)) (-(A * exp ((s - τ) • A))) τ := by
    simpa only [Function.comp_def, smul_neg, neg_smul, one_smul] using
      (hasDerivAt_exp_smul_const' A (s - τ)).scomp τ ((hasDerivAt_id τ).const_sub s)
  have hcA (v : E) : exp ((s - τ) • A) (A v) = A (exp ((s - τ) • A) v) := by
    have h := DFunLike.congr_fun ((Commute.refl A).smul_right (s - τ)).exp_right.eq v
    simpa only [mul_apply_eq_comp, Function.comp_apply] using h.symm
  refine (hexp.clm_apply hΔ).congr_deriv ?_
  simp only [neg_apply, mul_apply_eq_comp, map_add, hcA]
  abel

private lemma norm_integral_exp_sub_le {a b s μ M : ℝ} {φ : ℝ → E} (hab : a ≤ b) (hμ : μ ≠ 0)
    (hφ_bd : ∀ τ ∈ Ioc a b, ‖φ τ‖ ≤ M * Real.exp (μ * (s - τ))) :
    ‖∫ τ in a..b, φ τ‖ ≤ M * ((Real.exp (μ * (s - a)) - Real.exp (μ * (s - b))) / μ) := by
  have hd (τ : ℝ) : HasDerivAt (fun r ↦ Real.exp (μ * (s - r)) / (-μ))
      (Real.exp (μ * (s - τ))) τ := by
    have h1 : HasDerivAt (fun r ↦ μ * (s - r)) (-μ) τ := by
      simpa using ((hasDerivAt_const τ s).sub (hasDerivAt_id τ)).const_mul μ
    convert h1.exp.div_const (-μ) using 1
    field_simp [hμ]
  have hint : (∫ τ in a..b, Real.exp (μ * (s - τ))) =
      (Real.exp (μ * (s - a)) - Real.exp (μ * (s - b))) / μ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ)
      ((by fun_prop : Continuous fun τ : ℝ ↦ Real.exp (μ * (s - τ))).intervalIntegrable a b)]
    ring
  have hbd : ‖∫ τ in a..b, φ τ‖ ≤ ∫ τ in a..b, M * Real.exp (μ * (s - τ)) :=
    intervalIntegral.norm_integral_le_of_norm_le hab (Eventually.of_forall hφ_bd)
      ((by fun_prop : Continuous fun τ : ℝ ↦ M * Real.exp (μ * (s - τ))).intervalIntegrable a b)
  rwa [intervalIntegral.integral_const_mul, hint] at hbd

private lemma dichotomy_tail_step [CompleteSpace E] {A P : E →L[ℝ] E} {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hα : 0 < α) (hAP : Commute A P) {p₀ q M_Δ B M : ℝ} {Δ R : ℝ → E}
    (hM_pos : 0 < M_Δ) (hB_pos : 0 < B) (hM_le : M ≤ p₀)
    (hΔ_cont : ContinuousOn Δ (Iic p₀)) (hR_cont : ContinuousOn R (Iic p₀))
    (hΔ_deriv : ∀ τ < p₀, HasDerivAt Δ (A (Δ τ) + R τ) τ)
    (hΔ_bdd : ∀ τ ≤ p₀, ‖Δ τ‖ ≤ M_Δ) (hR_le : ∀ τ ≤ p₀, ‖R τ‖ ≤ q * ‖Δ τ‖)
    (hq_nn : 0 ≤ q) (hq_bd : 2 * (K : ℝ) * q / (α : ℝ) ≤ 1 / 4)
    (hMB : ∀ τ ≤ M, ‖Δ τ‖ ≤ B) :
    ∃ L > 0, ∀ s ≤ M - L, ‖Δ s‖ ≤ (3 / 4 : ℝ) * B := by
  have hα_pos : (0 : ℝ) < α := hα
  let C₀ : ℝ := 2 * (K : ℝ) + 1
  have hC₀_pos : 0 < C₀ := by positivity
  let L : ℝ := max 1 (Real.log (2 * C₀ * M_Δ / B) / (α : ℝ))
  refine ⟨L, lt_of_lt_of_le one_pos (le_max_left _ _), fun s hs_le ↦ ?_⟩
  have hL_pos : 0 < L := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hs_M : s ≤ M := by linarith
  have hs_p₀ : s ≤ p₀ := hs_M.trans hM_le
  have hcomm (r : ℝ) (v : E) : P (exp (r • A) v) = exp (r • A) (P v) := by
    let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
    simpa only [mul_apply_eq_comp, Function.comp_apply] using
      (DFunLike.congr_fun (hAP.smul_left r).exp_left.eq v).symm
  have h_exp_L : C₀ * M_Δ * Real.exp (-(α : ℝ) * L) ≤ (1 / 2 : ℝ) * B := by
    have hlog : Real.log (2 * C₀ * M_Δ / B) ≤ (α : ℝ) * L := by
      rw [mul_comm (α : ℝ) L]
      exact (div_le_iff₀ hα_pos).1
        (le_max_right (1 : ℝ) (Real.log (2 * C₀ * M_Δ / B) / (α : ℝ)))
    have hexp : Real.exp (-(α : ℝ) * L) ≤ B / (2 * C₀ * M_Δ) := by
      calc Real.exp (-(α : ℝ) * L)
          ≤ Real.exp (-Real.log (2 * C₀ * M_Δ / B)) := Real.exp_le_exp.2 (by linarith)
        _ = B / (2 * C₀ * M_Δ) := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    calc C₀ * M_Δ * Real.exp (-(α : ℝ) * L)
        ≤ C₀ * M_Δ * (B / (2 * C₀ * M_Δ)) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (1 / 2 : ℝ) * B := by field_simp [hC₀_pos.ne', hM_pos.ne']
  have hexp_c : Continuous fun τ : ℝ ↦ exp ((s - τ) • A) :=
    (differentiable_exp_smul_const ℝ A).continuous.comp (continuous_const.sub continuous_id)
  have hφ_cont : ContinuousOn (fun τ ↦ exp ((s - τ) • A) (P (R τ))) (Iic p₀) :=
    hexp_c.continuousOn.clm_apply (P.continuous.comp_continuousOn hR_cont)
  have hψ_cont : ContinuousOn (fun τ ↦ exp ((s - τ) • A) (R τ - P (R τ))) (Iic p₀) :=
    hexp_c.continuousOn.clm_apply (hR_cont.sub (P.continuous.comp_continuousOn hR_cont))
  have hP_est : ‖P (Δ s)‖ ≤
      (K : ℝ) * Real.exp (-(α : ℝ) * L) * M_Δ + (K : ℝ) * q * B / (α : ℝ) := by
    have hT_le_s : s - L ≤ s := by linarith
    have hsub_Icc : Icc (s - L) s ⊆ Iic p₀ := fun _ hτ ↦ hτ.2.trans hs_p₀
    have hφ_deriv : ∀ τ ∈ Ioo (s - L) s, HasDerivAt
        (fun r ↦ exp ((s - r) • A) (P (Δ r))) (exp ((s - τ) • A) (P (R τ))) τ := fun τ hτ ↦ by
      have hd := hasDerivAt_exp_sub_smul_apply (s := s) (hΔ_deriv τ (hτ.2.trans_le hs_p₀))
      rw [show (fun r ↦ exp ((s - r) • A) (P (Δ r))) = fun r ↦ P (exp ((s - r) • A) (Δ r)) from
        funext fun r ↦ (hcomm (s - r) (Δ r)).symm, ← hcomm]
      exact P.hasFDerivAt.comp_hasDerivAt τ hd
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT_le_s
      ((hexp_c.continuousOn.clm_apply (P.continuous.comp_continuousOn hΔ_cont)).mono hsub_Icc)
      hφ_deriv ((hφ_cont.mono hsub_Icc).intervalIntegrable_of_Icc hT_le_s)
    simp only [sub_self, zero_smul, NormedSpace.exp_zero, one_apply_eq_self,
      Function.comp_apply] at hftc
    have hP_eq : P (Δ s) = exp (L • A) (P (Δ (s - L))) +
        ∫ τ in (s - L)..s, exp ((s - τ) • A) (P (R τ)) := by
      rw [show s - (s - L) = L by ring] at hftc; rw [hftc]; abel
    have h_free : ‖exp (L • A) (P (Δ (s - L)))‖ ≤ (K : ℝ) * Real.exp (-(α : ℝ) * L) * M_Δ :=
      (hs L hL_pos.le (Δ (s - L))).trans
        (mul_le_mul_of_nonneg_left (hΔ_bdd (s - L) (by linarith)) (by positivity))
    have h_int_bd : ‖∫ τ in (s - L)..s, exp ((s - τ) • A) (P (R τ))‖ ≤
        (K : ℝ) * q * B / (α : ℝ) := by
      have hbd := norm_integral_exp_sub_le (M := (K : ℝ) * q * B) (μ := -(α : ℝ)) hT_le_s
        (neg_ne_zero.2 hα_pos.ne') fun τ hτ ↦ by
          calc ‖exp ((s - τ) • A) (P (R τ))‖
              ≤ (K : ℝ) * Real.exp (-(α : ℝ) * (s - τ)) * ‖R τ‖ :=
                hs (s - τ) (sub_nonneg.2 hτ.2) (R τ)
            _ ≤ (K : ℝ) * Real.exp (-(α : ℝ) * (s - τ)) * (q * B) := by
                gcongr; exact (hR_le τ (hτ.2.trans hs_p₀)).trans
                  (mul_le_mul_of_nonneg_left (hMB τ (hτ.2.trans hs_M)) hq_nn)
            _ = ((K : ℝ) * q * B) * Real.exp (-(α : ℝ) * (s - τ)) := by ring
      refine hbd.trans ?_
      rw [show (K : ℝ) * q * B * ((Real.exp (-(α : ℝ) * (s - (s - L))) -
          Real.exp (-(α : ℝ) * (s - s))) / -(α : ℝ)) =
          ((K : ℝ) * q * B / (α : ℝ)) * (1 - Real.exp (-(α : ℝ) * L)) by
        simp only [sub_self, mul_zero, Real.exp_zero, show s - (s - L) = L by ring]; ring]
      exact (mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-(α : ℝ) * L)])
        (by positivity)).trans_eq (mul_one _)
    exact hP_eq ▸ (norm_add_le _ _).trans (add_le_add h_free h_int_bd)
  have hQ_est : ‖Δ s - P (Δ s)‖ ≤
      ((K : ℝ) + (K : ℝ) * q / (α : ℝ)) * Real.exp (-(α : ℝ) * L) * M_Δ +
        (K : ℝ) * q * B / (α : ℝ) := by
    have hsub_Icc : Icc s p₀ ⊆ Iic p₀ := fun _ hτ ↦ hτ.2
    have hψ_deriv : ∀ τ ∈ Ioo s p₀, HasDerivAt (fun r ↦ exp ((s - r) • A) (Δ r - P (Δ r)))
        (exp ((s - τ) • A) (R τ - P (R τ))) τ := fun τ hτ ↦ by
      have hd := hasDerivAt_exp_sub_smul_apply (s := s) (hΔ_deriv τ hτ.2)
      rw [show (fun r ↦ exp ((s - r) • A) (Δ r - P (Δ r))) =
          fun r ↦ exp ((s - r) • A) (Δ r) - P (exp ((s - r) • A) (Δ r)) from
        funext fun r ↦ by rw [map_sub, hcomm]]
      refine (hd.sub (P.hasFDerivAt.comp_hasDerivAt τ hd)).congr_deriv ?_
      rw [map_sub, hcomm]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs_p₀
      ((hexp_c.continuousOn.clm_apply (hΔ_cont.sub (P.continuous.comp_continuousOn hΔ_cont))).mono
        hsub_Icc)
      hψ_deriv ((hψ_cont.mono hsub_Icc).intervalIntegrable_of_Icc hs_p₀)
    simp only [sub_self, zero_smul, NormedSpace.exp_zero, one_apply_eq_self,
      Pi.sub_apply, Function.comp_apply] at hftc
    have hQ_eq : Δ s - P (Δ s) = exp ((s - p₀) • A) (Δ p₀ - P (Δ p₀)) -
        ∫ τ in s..p₀, exp ((s - τ) • A) (R τ - P (R τ)) := by rw [hftc]; abel
    have h_free : ‖exp ((s - p₀) • A) (Δ p₀ - P (Δ p₀))‖ ≤
        (K : ℝ) * Real.exp (-(α : ℝ) * L) * M_Δ := by
      have hexp_le : Real.exp ((α : ℝ) * (s - p₀)) ≤ Real.exp (-(α : ℝ) * L) :=
        Real.exp_le_exp.2 (by nlinarith)
      calc ‖exp ((s - p₀) • A) (Δ p₀ - P (Δ p₀))‖
          ≤ (K : ℝ) * Real.exp ((α : ℝ) * (s - p₀)) * ‖Δ p₀‖ := hu _ (sub_nonpos.2 hs_p₀) _
        _ ≤ (K : ℝ) * Real.exp (-(α : ℝ) * L) * M_Δ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_le K.coe_nonneg)
              (hΔ_bdd p₀ le_rfl) (norm_nonneg _) (by positivity)
    have h_split : (∫ τ in s..p₀, exp ((s - τ) • A) (R τ - P (R τ))) =
        (∫ τ in s..M, exp ((s - τ) • A) (R τ - P (R τ))) +
          ∫ τ in M..p₀, exp ((s - τ) • A) (R τ - P (R τ)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hψ_cont.mono
          (Icc_subset_Iic_self.trans (Iic_subset_Iic.2 hM_le))).intervalIntegrable_of_Icc hs_M)
        ((hψ_cont.mono Icc_subset_Iic_self).intervalIntegrable_of_Icc hM_le)).symm
    have h_int_est (a b B' : ℝ) (hsa : s ≤ a) (hab : a ≤ b) (hbp : b ≤ p₀)
        (hB' : ∀ τ ∈ Ioc a b, ‖Δ τ‖ ≤ B') :
        ‖∫ τ in a..b, exp ((s - τ) • A) (R τ - P (R τ))‖ ≤ ((K : ℝ) * q * B' / (α : ℝ)) *
            (Real.exp ((α : ℝ) * (s - a)) - Real.exp ((α : ℝ) * (s - b))) := by
      refine (norm_integral_exp_sub_le (M := (K : ℝ) * q * B') (μ := (α : ℝ)) hab
        hα_pos.ne' fun τ hτ ↦ ?_).trans_eq (by ring)
      calc ‖exp ((s - τ) • A) (R τ - P (R τ))‖
          ≤ (K : ℝ) * Real.exp ((α : ℝ) * (s - τ)) * ‖R τ‖ :=
            hu (s - τ) (sub_nonpos.2 (hsa.trans hτ.1.le)) (R τ)
        _ ≤ (K : ℝ) * Real.exp ((α : ℝ) * (s - τ)) * (q * B') := by
            gcongr; exact (hR_le τ (hτ.2.trans hbp)).trans
              (mul_le_mul_of_nonneg_left (hB' τ hτ) hq_nn)
        _ = ((K : ℝ) * q * B') * Real.exp ((α : ℝ) * (s - τ)) := by ring
    have h_int1 : ‖∫ τ in s..M, exp ((s - τ) • A) (R τ - P (R τ))‖ ≤
        (K : ℝ) * q * B / (α : ℝ) := by
      refine (h_int_est s M B le_rfl hs_M hM_le fun τ hτ ↦ hMB τ hτ.2).trans ?_
      have hle1 : Real.exp ((α : ℝ) * (s - s)) - Real.exp ((α : ℝ) * (s - M)) ≤ 1 := by
        simp only [sub_self, mul_zero, Real.exp_zero]; linarith [Real.exp_pos ((α : ℝ) * (s - M))]
      exact (mul_le_mul_of_nonneg_left hle1 (by positivity)).trans_eq (mul_one _)
    have h_int2 : ‖∫ τ in M..p₀, exp ((s - τ) • A) (R τ - P (R τ))‖ ≤
        ((K : ℝ) * q / (α : ℝ)) * Real.exp (-(α : ℝ) * L) * M_Δ := by
      refine (h_int_est M p₀ M_Δ hs_M hM_le le_rfl fun τ hτ ↦ hΔ_bdd τ hτ.2).trans ?_
      have hexp_M : Real.exp ((α : ℝ) * (s - M)) - Real.exp ((α : ℝ) * (s - p₀)) ≤
          Real.exp (-(α : ℝ) * L) := by
        have h1 : Real.exp ((α : ℝ) * (s - M)) ≤ Real.exp (-(α : ℝ) * L) :=
          Real.exp_le_exp.2 (by nlinarith)
        linarith [Real.exp_pos ((α : ℝ) * (s - p₀))]
      calc ((K : ℝ) * q * M_Δ / (α : ℝ)) *
            (Real.exp ((α : ℝ) * (s - M)) - Real.exp ((α : ℝ) * (s - p₀)))
          ≤ ((K : ℝ) * q * M_Δ / (α : ℝ)) * Real.exp (-(α : ℝ) * L) :=
            mul_le_mul_of_nonneg_left hexp_M (by positivity)
        _ = ((K : ℝ) * q / (α : ℝ)) * Real.exp (-(α : ℝ) * L) * M_Δ := by ring
    rw [hQ_eq, h_split]
    calc ‖exp ((s - p₀) • A) (Δ p₀ - P (Δ p₀)) -
            ((∫ τ in s..M, exp ((s - τ) • A) (R τ - P (R τ))) +
              ∫ τ in M..p₀, exp ((s - τ) • A) (R τ - P (R τ)))‖
        ≤ ‖exp ((s - p₀) • A) (Δ p₀ - P (Δ p₀))‖ +
            (‖∫ τ in s..M, exp ((s - τ) • A) (R τ - P (R τ))‖ +
              ‖∫ τ in M..p₀, exp ((s - τ) • A) (R τ - P (R τ))‖) :=
          (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ ≤ ((K : ℝ) + (K : ℝ) * q / (α : ℝ)) * Real.exp (-(α : ℝ) * L) * M_Δ +
            (K : ℝ) * q * B / (α : ℝ) := by linarith
  have hKq1 : (K : ℝ) * q / (α : ℝ) ≤ 1 := by
    have hnn : 0 ≤ (K : ℝ) * q / (α : ℝ) := by positivity
    have h2 : 2 * ((K : ℝ) * q / (α : ℝ)) ≤ 1 / 4 := by
      linarith [show 2 * ((K : ℝ) * q / (α : ℝ)) = 2 * (K : ℝ) * q / (α : ℝ) by ring]
    linarith
  have hcoeff_B : 2 * ((K : ℝ) * q * B / (α : ℝ)) ≤ (1 / 4 : ℝ) * B := by
    calc 2 * ((K : ℝ) * q * B / (α : ℝ)) = (2 * (K : ℝ) * q / (α : ℝ)) * B := by ring
      _ ≤ (1 / 4 : ℝ) * B := mul_le_mul_of_nonneg_right hq_bd hB_pos.le
  calc ‖Δ s‖
      = ‖P (Δ s) + (Δ s - P (Δ s))‖ := congrArg norm (by abel)
    _ ≤ ‖P (Δ s)‖ + ‖Δ s - P (Δ s)‖ := norm_add_le _ _
    _ ≤ (2 * (K : ℝ) + (K : ℝ) * q / (α : ℝ)) * M_Δ * Real.exp (-(α : ℝ) * L) +
          2 * ((K : ℝ) * q * B / (α : ℝ)) := by linarith
    _ ≤ C₀ * M_Δ * Real.exp (-(α : ℝ) * L) + (1 / 4 : ℝ) * B := by gcongr; linarith
    _ ≤ (1 / 2 : ℝ) * B + (1 / 4 : ℝ) * B := add_le_add h_exp_L le_rfl
    _ = (3 / 4 : ℝ) * B := by ring

/-- Bounded perturbations `Δ'(τ) = A(Δ(τ)) + R(τ)` of an exponentially dichotomic linear ODE
on `(-∞, p₀]` with `‖R(τ)‖ ≤ q ‖Δ(τ)‖` and `2 K q / α ≤ 1 / 4` converge to `0` as `τ → -∞`. -/
lemma tendsto_atBot_of_dichotomy_tail [CompleteSpace E] {A P : E →L[ℝ] E} {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hα : 0 < α) (hAP : Commute A P) {p₀ q M_Δ : ℝ} {Δ R : ℝ → E}
    (hΔ_cont : ContinuousOn Δ (Iic p₀)) (hR_cont : ContinuousOn R (Iic p₀))
    (hΔ_deriv : ∀ τ < p₀, HasDerivAt Δ (A (Δ τ) + R τ) τ)
    (hΔ_bdd : ∀ τ ≤ p₀, ‖Δ τ‖ ≤ M_Δ) (hR_le : ∀ τ ≤ p₀, ‖R τ‖ ≤ q * ‖Δ τ‖)
    (hq_nn : 0 ≤ q) (hq_bd : 2 * (K : ℝ) * q / (α : ℝ) ≤ 1 / 4) :
    Tendsto Δ atBot (𝓝 0) := by
  have hM_nn : 0 ≤ M_Δ := (norm_nonneg (Δ p₀)).trans (hΔ_bdd p₀ le_rfl)
  rcases hM_nn.eq_or_lt with rfl | hM_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot p₀] with τ hτ
    exact (norm_eq_zero.1 (le_antisymm (hΔ_bdd τ hτ) (norm_nonneg _))).symm
  have hind : ∀ n : ℕ, ∃ M ≤ p₀, ∀ τ ≤ M, ‖Δ τ‖ ≤ (3 / 4 : ℝ) ^ n * M_Δ := by
    intro n
    induction n with
    | zero => exact ⟨p₀, le_rfl, fun τ hτ ↦ by simpa using hΔ_bdd τ hτ⟩
    | succ n ih =>
      obtain ⟨M, hM_le, hMB⟩ := ih
      obtain ⟨L, _, hnext⟩ := dichotomy_tail_step hs hu hα hAP hM_pos (by positivity) hM_le hΔ_cont
        hR_cont hΔ_deriv hΔ_bdd hR_le hq_nn hq_bd hMB
      exact ⟨M - L, by linarith, fun s hs ↦ by simpa [pow_succ', mul_assoc] using hnext s hs⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htend_pow : Tendsto (fun n : ℕ ↦ (3 / 4 : ℝ) ^ n * M_Δ) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const M_Δ
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 htend_pow ε hε)
  obtain ⟨M, _, hMB⟩ := hind N
  refine eventually_atBot.2 ⟨M, fun s hs ↦ ?_⟩
  rw [dist_zero_right]
  have hNB : (3 / 4 : ℝ) ^ N * M_Δ < ε := by
    have := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  exact (hMB s hs).trans_lt hNB

omit [NormedSpace ℝ E] in
/-- Uniform-in-compact-interval parameter neighborhood for a continuous family `φ` vanishing at
`p₀` across `[a, b]`. -/
lemma exists_nhdsWithin_forall_Icc_norm_lt {Prm : Type*} [TopologicalSpace Prm]
    {SP : Set Prm} {p₀ : Prm} (hp₀ : p₀ ∈ SP) {a b δ : ℝ} (hδ : 0 < δ)
    {φ : Prm → ℝ → E}
    (hφ_cont : ContinuousOn (Function.uncurry φ) (SP ×ˢ Icc a b))
    (hφ_zero : ∀ r ∈ Icc a b, φ p₀ r = 0) :
    ∃ W ∈ 𝓝[SP] p₀, ∀ p ∈ W, ∀ r ∈ Icc a b, ‖φ p r‖ < δ := by
  classical
  rcases lt_or_ge b a with hba | hab
  · exact ⟨SP, self_mem_nhdsWithin, fun _ _ r hr ↦ absurd (hr.1.trans hr.2) (not_le.2 hba)⟩
  have hloc : ∀ r ∈ Icc a b,
      ∃ A ∈ 𝓝[SP] p₀, ∃ V : Set ℝ, IsOpen V ∧ r ∈ V ∧
        ∀ p ∈ A, ∀ s ∈ V ∩ Icc a b, ‖φ p s‖ < δ := by
    intro r hr
    have hct := (hφ_cont (p₀, r) ⟨hp₀, hr⟩).tendsto
    rw [nhdsWithin_prod_eq] at hct
    change Tendsto (Function.uncurry φ) (𝓝[SP] p₀ ×ˢ 𝓝[Icc a b] r) (𝓝 (φ p₀ r)) at hct
    rw [hφ_zero r hr] at hct
    obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.1 (hct (ball_mem_nhds 0 hδ))
    obtain ⟨V, hV_open, hrV, hVB⟩ := mem_nhdsWithin.1 hB
    exact ⟨A, hA, V, hV_open, hrV, fun p hp s hs ↦ by
      simpa [dist_zero_right] using hAB (mk_mem_prod hp (hVB hs))⟩
  choose A hA V hV_open hrV hAV using hloc
  let U : ↑(Icc a b) → Set ℝ := fun x ↦ V x.1 x.2
  obtain ⟨T, hT⟩ := isCompact_Icc.elim_finite_subcover U (fun x ↦ hV_open x.1 x.2) fun r hr ↦
    mem_iUnion.2 ⟨⟨r, hr⟩, hrV r hr⟩
  refine ⟨⋂ x ∈ T, A x.1 x.2, (Filter.biInter_finset_mem T).2 fun x _ ↦ hA x.1 x.2,
    fun p hp r hr ↦ ?_⟩
  rcases mem_iUnion₂.1 (hT hr) with ⟨x, hxT, hrx⟩
  exact hAV x.1 x.2 p ((mem_iInter₂.1 hp) x hxT) r ⟨hrx, hr⟩

/-- Joint continuity `(p, t) ↦ u_star p t` of parameter-dependent Green-integral fixed points
`u_star p = A.greenIntegral P (F p (u_star p))` under uniform contraction (`L_Φ ≤ α / (4(K+1))`)
and uniform forcing bounds. -/
theorem continuousOn_retracted_green_fixedPt [CompleteSpace E]
    {Prm : Type*} [TopologicalSpace Prm] {SP : Set Prm}
    {A P : E →L[ℝ] E} {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hα : 0 < α) {L_Φ M_Φ : ℝ} (hL_Φ : L_Φ ≤ (α : ℝ) / (4 * ((K : ℝ) + 1))) (hM_Φ : 0 ≤ M_Φ)
    {F : Prm → (ℝ →ᵇ E) → ℝ → E} {u_star : Prm → ℝ →ᵇ E}
    (hu_fp : ∀ p ∈ SP, ∀ t : ℝ, u_star p t = A.greenIntegral P (F p (u_star p)) t)
    (hF_cont : ∀ p ∈ SP, ∀ u : ℝ →ᵇ E, Continuous (F p u))
    (hF_bdd : ∀ p ∈ SP, ∀ u : ℝ →ᵇ E, ∀ s : ℝ, ‖F p u s‖ ≤ M_Φ)
    (hF_lip : ∀ p ∈ SP, ∀ u v : ℝ →ᵇ E, ∀ s : ℝ, ‖F p u s - F p v s‖ ≤ L_Φ * ‖u s - v s‖)
    (hF_param : ∀ u : ℝ →ᵇ E, ContinuousOn (fun q : Prm × ℝ ↦ F q.1 u q.2) (SP ×ˢ univ)) :
    ContinuousOn (fun q : Prm × ℝ ↦ u_star q.1 q.2) (SP ×ˢ univ) := by
  intro q₀ hq₀
  rcases q₀ with ⟨p₀, t₀⟩
  have hp₀ : p₀ ∈ SP := hq₀.1
  have hα_pos : (0 : ℝ) < α := hα
  let β : ℝ := (α : ℝ) / 3
  have hβ_pos : 0 < β := by positivity
  have hαβ_pos : 0 < (α : ℝ) - β := by dsimp only [β]; linarith
  have hαβ_eq : (α : ℝ) - β = 2 * (α : ℝ) / 3 := by dsimp only [β]; ring
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε_tol hε_tol
  have hu₀_cont : ContinuousAt (fun s : ℝ ↦ u_star p₀ s) t₀ := (u_star p₀).continuous.continuousAt
  obtain ⟨δ_s, hδ_s, h_s_ball⟩ :=
    Metric.mem_nhds_iff.1 (Metric.tendsto_nhds.1 hu₀_cont (ε_tol / 2) (half_pos hε_tol))
  let δ_Q : ℝ := (ε_tol / 2) / (Real.exp β * (12 * (K : ℝ) / (α : ℝ) + 1))
  have hδ_Q : 0 < δ_Q := by positivity
  let R : ℝ := max 1 (Real.log (2 * (2 * M_Φ + 1) / δ_Q) / β)
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h_tail_exp : Real.exp (-β * R) * (2 * M_Φ) ≤ δ_Q / 2 := by
    have hlog : Real.log (2 * (2 * M_Φ + 1) / δ_Q) ≤ β * R := by
      rw [mul_comm β R]
      exact (div_le_iff₀ hβ_pos).1 (le_max_right 1 _)
    have hexp : Real.exp (-β * R) ≤ δ_Q / (2 * (2 * M_Φ + 1)) := by
      calc Real.exp (-β * R)
          ≤ Real.exp (-Real.log (2 * (2 * M_Φ + 1) / δ_Q)) := Real.exp_le_exp.2 (by linarith)
        _ = δ_Q / (2 * (2 * M_Φ + 1)) := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    calc Real.exp (-β * R) * (2 * M_Φ)
        ≤ (δ_Q / (2 * (2 * M_Φ + 1))) * (2 * M_Φ) := by gcongr
      _ ≤ (δ_Q / (2 * (2 * M_Φ + 1))) * (2 * M_Φ + 1) := by gcongr; linarith
      _ = δ_Q / 2 := by field_simp [show 2 * M_Φ + 1 ≠ 0 by linarith]
  let φ : Prm → ℝ → E := fun p r ↦ F p (u_star p₀) r - F p₀ (u_star p₀) r
  have hφ_cont : ContinuousOn (Function.uncurry φ) (SP ×ˢ Icc (t₀ - R) (t₀ + R)) :=
    ((hF_param (u_star p₀)).mono (prod_mono_right (subset_univ _))).sub
      ((hF_param (u_star p₀)).comp (continuousOn_const.prodMk continuousOn_snd)
        fun _ _ ↦ ⟨hp₀, mem_univ _⟩)
  obtain ⟨W, hW_mem, hW_lt⟩ := exists_nhdsWithin_forall_Icc_norm_lt hp₀ (half_pos hδ_Q)
    hφ_cont (fun r _ ↦ sub_self _)
  have h_prod_mem : W ×ˢ (ball t₀ (min δ_s 1)) ∈ 𝓝[SP ×ˢ univ] (p₀, t₀) := by
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact Filter.prod_mem_prod hW_mem (ball_mem_nhds t₀ (lt_min hδ_s zero_lt_one))
  filter_upwards [h_prod_mem, self_mem_nhdsWithin] with q hqW hqSP
  rcases hqW with ⟨hpW, hs_ball⟩
  have hqp : q.1 ∈ SP := hqSP.1
  have hQ_pt (r : ℝ) : Real.exp (-β * |r - t₀|) * ‖φ q.1 r‖ ≤ δ_Q / 2 := by
    by_cases hr : r ∈ Icc (t₀ - R) (t₀ + R)
    · calc Real.exp (-β * |r - t₀|) * ‖φ q.1 r‖
          ≤ 1 * (δ_Q / 2) := mul_le_mul
              (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg (r - t₀)]))
              (hW_lt q.1 hpW r hr).le (norm_nonneg _) zero_le_one
        _ = δ_Q / 2 := one_mul _
    · have hR_le : R ≤ |r - t₀| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hr
        rcases hr with hr | hr
        · exact (le_abs_self (t₀ - r)).trans' (by linarith) |>.trans_eq (abs_sub_comm t₀ r)
        · exact (le_abs_self (r - t₀)).trans' (by linarith)
      have hφ_bd : ‖φ q.1 r‖ ≤ 2 * M_Φ := by
        calc ‖φ q.1 r‖ ≤ ‖F q.1 (u_star p₀) r‖ + ‖F p₀ (u_star p₀) r‖ := norm_sub_le _ _
          _ ≤ M_Φ + M_Φ := add_le_add (hF_bdd q.1 hqp _ r) (hF_bdd p₀ hp₀ _ r)
          _ = 2 * M_Φ := by ring
      calc Real.exp (-β * |r - t₀|) * ‖φ q.1 r‖
          ≤ Real.exp (-β * R) * (2 * M_Φ) :=
            mul_le_mul (Real.exp_le_exp.2 (by nlinarith)) hφ_bd (norm_nonneg _)
              (Real.exp_pos _).le
        _ ≤ δ_Q / 2 := h_tail_exp
  let w_u : ℝ → ℝ := fun r ↦ Real.exp (-β * |r - t₀|) * ‖u_star q.1 r - u_star p₀ r‖
  have hw_bdd : BddAbove (range w_u) := by
    refine ⟨‖u_star q.1‖ + ‖u_star p₀‖, ?_⟩
    rintro _ ⟨r, rfl⟩
    calc w_u r ≤ 1 * ‖u_star q.1 r - u_star p₀ r‖ :=
          mul_le_mul_of_nonneg_right
            (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg (r - t₀)])) (norm_nonneg _)
      _ ≤ ‖u_star q.1 r‖ + ‖u_star p₀ r‖ := by rw [one_mul]; exact norm_sub_le _ _
      _ ≤ ‖u_star q.1‖ + ‖u_star p₀‖ :=
          add_le_add ((u_star q.1).norm_coe_le_norm r) ((u_star p₀).norm_coe_le_norm r)
  let S_sup : ℝ := ⨆ r : ℝ, w_u r
  have hS_sup_nn : 0 ≤ S_sup :=
    le_ciSup_of_le hw_bdd 0 (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  have h_diff_eq (s : ℝ) :
      u_star q.1 s - u_star p₀ s =
        A.greenIntegral P (fun r ↦ F q.1 (u_star q.1) r - F p₀ (u_star p₀) r) s := by
    rw [hu_fp q.1 hqp s, hu_fp p₀ hp₀ s]
    exact (A.greenIntegral_sub hs hu hα (hF_cont q.1 hqp (u_star q.1))
      (hF_bdd q.1 hqp (u_star q.1)) (hF_cont p₀ hp₀ (u_star p₀))
      (hF_bdd p₀ hp₀ (u_star p₀)) s).symm
  have hS_le : S_sup ≤ (3 / 4 : ℝ) * S_sup + (3 * (K : ℝ) / (α : ℝ)) * (δ_Q / 2) := by
    refine ciSup_le fun s ↦ ?_
    have hLΦ_nn : 0 ≤ max L_Φ 0 := le_max_right _ _
    let C_rad : ℝ := max L_Φ 0 * S_sup + δ_Q / 2
    have hC_rad_nn : 0 ≤ C_rad := by positivity
    have h_enorm := A.enorm_greenIntegral_le hs hu
      (fun r ↦ F q.1 (u_star q.1) r - F p₀ (u_star p₀) r) s
    rw [← h_diff_eq s] at h_enorm
    have h_mul := mul_le_mul_right h_enorm (ENNReal.ofReal (Real.exp (-β * |s - t₀|)))
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      mul_comm (Real.exp (-β * |s - t₀|)), mul_comm (ENNReal.ofReal (Real.exp (-β * |s - t₀|))),
      ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top] at h_mul
    have h_pt (r : ℝ) :
        ENNReal.ofReal (K * Real.exp (-(α * |s - r|))) *
            ‖F q.1 (u_star q.1) r - F p₀ (u_star p₀) r‖ₑ *
            ENNReal.ofReal (Real.exp (-β * |s - t₀|)) ≤
          ENNReal.ofReal (((K : ℝ) * C_rad) * Real.exp (-(((α : ℝ) - β) * |s - r|))) := by
      have h_rhs_norm : ‖F q.1 (u_star q.1) r - F p₀ (u_star p₀) r‖ ≤
          Real.exp (β * |r - t₀|) * C_rad := by
        have h1 : ‖F q.1 (u_star q.1) r - F q.1 (u_star p₀) r‖ ≤
            max L_Φ 0 * (Real.exp (β * |r - t₀|) * S_sup) := by
          have hlip := hF_lip q.1 hqp (u_star q.1) (u_star p₀) r
          have hw_le : w_u r ≤ S_sup := le_ciSup hw_bdd r
          have heq : ‖u_star q.1 r - u_star p₀ r‖ = Real.exp (β * |r - t₀|) * w_u r := by
            dsimp only [w_u]
            rw [← mul_assoc, ← Real.exp_add, show β * |r - t₀| + -β * |r - t₀| = 0 by ring,
              Real.exp_zero, one_mul]
          rw [heq] at hlip
          exact hlip.trans (mul_le_mul (le_max_left _ _)
            (mul_le_mul_of_nonneg_left hw_le (Real.exp_pos _).le) (by positivity) hLΦ_nn)
        have h2 : ‖φ q.1 r‖ ≤ Real.exp (β * |r - t₀|) * (δ_Q / 2) := by
          have heq : ‖φ q.1 r‖ =
              Real.exp (β * |r - t₀|) * (Real.exp (-β * |r - t₀|) * ‖φ q.1 r‖) := by
            rw [← mul_assoc, ← Real.exp_add, show β * |r - t₀| + -β * |r - t₀| = 0 by ring,
              Real.exp_zero, one_mul]
          rw [heq]
          exact mul_le_mul_of_nonneg_left (hQ_pt r) (Real.exp_pos _).le
        have htri := norm_add_le (F q.1 (u_star q.1) r - F q.1 (u_star p₀) r) (φ q.1 r)
        rw [show (F q.1 (u_star q.1) r - F q.1 (u_star p₀) r) + φ q.1 r =
          F q.1 (u_star q.1) r - F p₀ (u_star p₀) r by dsimp only [φ]; abel] at htri
        calc ‖F q.1 (u_star q.1) r - F p₀ (u_star p₀) r‖
            ≤ max L_Φ 0 * (Real.exp (β * |r - t₀|) * S_sup) +
                Real.exp (β * |r - t₀|) * (δ_Q / 2) := htri.trans (add_le_add h1 h2)
          _ = Real.exp (β * |r - t₀|) * C_rad := by dsimp only [C_rad]; ring
      rw [← ofReal_norm,
        ← ENNReal.ofReal_mul (mul_nonneg K.coe_nonneg (Real.exp_pos _).le),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg K.coe_nonneg (Real.exp_pos _).le)
          (norm_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have h_abs : |r - t₀| - |s - t₀| ≤ |s - r| := by
        rw [abs_sub_comm s r]
        exact (abs_sub_abs_le_abs_sub (r - t₀) (s - t₀)).trans_eq (by ring_nf)
      have h_exp : Real.exp (-(α : ℝ) * |s - r|) * Real.exp (β * |r - t₀|) *
          Real.exp (-β * |s - t₀|) ≤ Real.exp (-(((α : ℝ) - β) * |s - r|)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith)
      calc (K : ℝ) * Real.exp (-((α : ℝ) * |s - r|)) *
              ‖F q.1 (u_star q.1) r - F p₀ (u_star p₀) r‖ * Real.exp (-β * |s - t₀|)
          ≤ (K : ℝ) * Real.exp (-(α : ℝ) * |s - r|) * (Real.exp (β * |r - t₀|) * C_rad) *
              Real.exp (-β * |s - t₀|) := by gcongr; rw [neg_mul]
        _ = (K : ℝ) * C_rad *
              (Real.exp (-(α : ℝ) * |s - r|) * Real.exp (β * |r - t₀|) *
                Real.exp (-β * |s - t₀|)) := by ring
        _ ≤ (K : ℝ) * C_rad * Real.exp (-(((α : ℝ) - β) * |s - r|)) := by gcongr
    have h_lint : (∫⁻ r : ℝ,
        ENNReal.ofReal (((K : ℝ) * C_rad) * Real.exp (-(((α : ℝ) - β) * |s - r|)))) =
        ENNReal.ofReal (3 * (K : ℝ) / (α : ℝ) * C_rad) := by
      have hshift : (∫⁻ r : ℝ,
          ENNReal.ofReal (((K : ℝ) * C_rad) * Real.exp (-(((α : ℝ) - β) * |s - r|)))) =
          ∫⁻ x : ℝ, ENNReal.ofReal (((K : ℝ) * C_rad) * Real.exp (-(((α : ℝ) - β) * |x|))) := by
        rw [← lintegral_add_left_eq_self (f := fun x : ℝ ↦
          ENNReal.ofReal (((K : ℝ) * C_rad) * Real.exp (-(((α : ℝ) - β) * |x|)))) (-s)]
        refine lintegral_congr fun r ↦ ?_
        rw [show (-s) + r = -(s - r) by ring, abs_neg]
      rw [hshift, TauCeti.lintegral_ofReal_mul_exp_neg_mul_abs hαβ_pos, hαβ_eq]
      congr 1; field_simp [hα_pos.ne']
    have h_le_enn := h_mul.trans ((lintegral_mono h_pt).trans_eq h_lint)
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h_le_enn
    have h_coeff : 3 * (K : ℝ) / (α : ℝ) * max L_Φ 0 ≤ 3 / 4 := by
      have hmax : max L_Φ 0 ≤ (α : ℝ) / (4 * ((K : ℝ) + 1)) := max_le hL_Φ (by positivity)
      calc 3 * (K : ℝ) / (α : ℝ) * max L_Φ 0
          ≤ 3 * (K : ℝ) / (α : ℝ) * ((α : ℝ) / (4 * ((K : ℝ) + 1))) := by gcongr
        _ = 3 * (K : ℝ) / (4 * ((K : ℝ) + 1)) := by field_simp [hα_pos.ne']
        _ ≤ 3 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith [K.coe_nonneg]
    calc w_u s
        = ‖u_star q.1 s - u_star p₀ s‖ * Real.exp (-β * |s - t₀|) := by dsimp only [w_u]; ring
      _ ≤ 3 * (K : ℝ) / (α : ℝ) * C_rad := h_le_enn
      _ = (3 * (K : ℝ) / (α : ℝ) * max L_Φ 0) * S_sup + (3 * (K : ℝ) / (α : ℝ)) * (δ_Q / 2) := by
          dsimp only [C_rad]; ring
      _ ≤ (3 / 4 : ℝ) * S_sup + (3 * (K : ℝ) / (α : ℝ)) * (δ_Q / 2) := by gcongr
  have hS_bd : S_sup ≤ (12 * (K : ℝ) / (α : ℝ)) * (δ_Q / 2) := by
    calc S_sup ≤ 4 * ((3 * (K : ℝ) / (α : ℝ)) * (δ_Q / 2)) := by linarith
      _ = (12 * (K : ℝ) / (α : ℝ)) * (δ_Q / 2) := by ring
  have hs_abs : |q.2 - t₀| < 1 := by
    rw [Metric.mem_ball, Real.dist_eq] at hs_ball
    exact hs_ball.trans_le (min_le_right _ _)
  have h_unif_q2 : ‖u_star q.1 q.2 - u_star p₀ q.2‖ < ε_tol / 2 := by
    have h_exp_inv : Real.exp (β * |q.2 - t₀|) ≤ Real.exp β :=
      Real.exp_le_exp.2 (by nlinarith [hs_abs.le])
    have heq : ‖u_star q.1 q.2 - u_star p₀ q.2‖ = Real.exp (β * |q.2 - t₀|) * w_u q.2 := by
      dsimp only [w_u]
      rw [← mul_assoc, ← Real.exp_add, show β * |q.2 - t₀| + -β * |q.2 - t₀| = 0 by ring,
        Real.exp_zero, one_mul]
    have hw_le : w_u q.2 ≤ S_sup := le_ciSup hw_bdd q.2
    have h_mul_lt : Real.exp β * ((12 * (K : ℝ) / (α : ℝ)) * (δ_Q / 2)) < ε_tol / 2 := by
      have hden_pos : 0 < Real.exp β * (12 * (K : ℝ) / (α : ℝ) + 1) := by positivity
      calc Real.exp β * ((12 * (K : ℝ) / (α : ℝ)) * (δ_Q / 2))
          < Real.exp β * ((12 * (K : ℝ) / (α : ℝ) + 1) * δ_Q) := by
            have h1 : (12 * (K : ℝ) / (α : ℝ)) * (δ_Q / 2) <
                (12 * (K : ℝ) / (α : ℝ) + 1) * δ_Q := by
              nlinarith [show 0 ≤ 12 * (K : ℝ) / (α : ℝ) by positivity]
            exact mul_lt_mul_of_pos_left h1 (Real.exp_pos _)
        _ = (Real.exp β * (12 * (K : ℝ) / (α : ℝ) + 1)) *
              ((ε_tol / 2) / (Real.exp β * (12 * (K : ℝ) / (α : ℝ) + 1))) := by
            dsimp only [δ_Q]; ring
        _ = ε_tol / 2 := mul_div_cancel₀ _ hden_pos.ne'
    calc ‖u_star q.1 q.2 - u_star p₀ q.2‖
        = Real.exp (β * |q.2 - t₀|) * w_u q.2 := heq
      _ ≤ Real.exp β * S_sup := mul_le_mul h_exp_inv hw_le
          (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (Real.exp_pos _).le
      _ ≤ Real.exp β * ((12 * (K : ℝ) / (α : ℝ)) * (δ_Q / 2)) :=
          mul_le_mul_of_nonneg_left hS_bd (Real.exp_pos _).le
      _ < ε_tol / 2 := h_mul_lt
  have h_s_lt : ‖u_star p₀ q.2 - u_star p₀ t₀‖ < ε_tol / 2 := by
    have hs_mem : q.2 ∈ ball t₀ δ_s :=
      mem_ball.2 ((mem_ball.1 hs_ball).trans_le (min_le_left _ _))
    have hball_pt : dist (u_star p₀ q.2) (u_star p₀ t₀) < ε_tol / 2 := h_s_ball hs_mem
    rwa [dist_eq_norm] at hball_pt
  rw [dist_eq_norm]
  calc ‖u_star q.1 q.2 - u_star p₀ t₀‖
      ≤ ‖u_star q.1 q.2 - u_star p₀ q.2‖ + ‖u_star p₀ q.2 - u_star p₀ t₀‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε_tol / 2 + ε_tol / 2 := add_lt_add h_unif_q2 h_s_lt
    _ = ε_tol := add_halves _

end ParametricContinuity

end ODE
