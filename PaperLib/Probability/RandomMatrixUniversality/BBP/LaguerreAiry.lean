module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.LaguerreSaddle

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Unshifted Plancherel--Rotach Airy Asymptotics for `laguerrePhi`

This module combines the saddle-point estimates from `LaguerreSaddle` with the circular Cauchy
contour integral from `LaguerreContour` to prove:
* `ProbabilityTheory.uniform_exp_bound_laguerrePhi_self`: uniform exponential decay of
  `(μ / σ)^(1/2) * laguerrePhi d k (μ + σ u)` for `u ≥ s₀`,
* `ProbabilityTheory.tendsto_laguerrePhi_self`: pointwise Plancherel--Rotach convergence to
  `Real.airyAi u₀` along any convergent sequence `u n → u₀`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Core Unshifted Plancherel--Rotach Theorem for `laguerrePhi` -/

/-- Uniform exponential bound for `laguerrePhi` at its own soft edge `(edgeCenter, edgeScale)`. -/
theorem uniform_exp_bound_laguerrePhi_self {k d : ℕ → ℕ} {γ : ℝ} (hγ0 : 0 < γ)
    (hk : Tendsto k atTop atTop)
    (hratio : Tendsto (fun n ↦ (k n : ℝ) / ((k n + d n : ℕ) : ℝ)) atTop (nhds γ))
    (s₀ : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ u ≥ s₀,
      |(edgeCenter (k n) (d n) / edgeScale (k n) (d n)) ^ (1 / 2 : ℝ) *
        laguerrePhi (d n) (k n) (edgeCenter (k n) (d n) + edgeScale (k n) (d n) * u)| ≤
      C * Real.exp (-c * u) := by
  have hz_lim := tendsto_saddlePt hγ0 hk hratio
  have hsig_top := tendsto_edgeScale_atTop (d := d) hk
  have hs2_lim := tendsto_edgeScale_sq_div_edgeCenter (d := d) hk
  have hs1_lim := tendsto_edgeScale_div_edgeCenter (d := d) hk
  have hz_pos_lim : 0 < Real.sqrt γ / (1 + Real.sqrt γ) := by positivity
  -- Eventually all side conditions hold!
  have hev_sz : Tendsto (fun n ↦ edgeScale (k n) (d n) * saddlePt (k n) (d n)) atTop atTop :=
    Filter.Tendsto.atTop_mul_pos hz_pos_lim hsig_top hz_lim
  have hev_all : ∀ᶠ n : ℕ in atTop,
      1 ≤ k n ∧
      c / (edgeScale (k n) (d n) * saddlePt (k n) (d n)) ≤ 1 / 2 ∧
      2 * c ^ 4 / (edgeScale (k n) (d n) * saddlePt (k n) (d n)) ≤ 1 ∧
      edgeScale (k n) (d n) ^ 2 / edgeCenter (k n) (d n) * |s₀| ≤ c / 4 ∧
      edgeScale (k n) (d n) / edgeCenter (k n) (d n) * |s₀| ≤ 1 / 2 := by
    have hinv1 : Tendsto (fun n ↦ c / (edgeScale (k n) (d n) * saddlePt (k n) (d n)))
        atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hev_sz).const_mul c
    have hinv2 : Tendsto (fun n ↦ 2 * c ^ 4 / (edgeScale (k n) (d n) * saddlePt (k n) (d n)))
        atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hev_sz).const_mul (2 * c ^ 4)
    have hs2s : Tendsto (fun n ↦ edgeScale (k n) (d n) ^ 2 / edgeCenter (k n) (d n) * |s₀|)
        atTop (nhds 0) := by simpa using hs2_lim.mul_const |s₀|
    have hs1s : Tendsto (fun n ↦ edgeScale (k n) (d n) / edgeCenter (k n) (d n) * |s₀|)
        atTop (nhds 0) := by simpa using hs1_lim.mul_const |s₀|
    refine (hk.eventually (eventually_ge_atTop 1)).and <|
      (hinv1.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and <|
      (hinv2.eventually (eventually_le_nhds zero_lt_one)).and <|
      (hs2s.eventually (eventually_le_nhds (by positivity : (0 : ℝ) < c / 4))).and
      (hs1s.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_all
  let S₁ : ℝ := Real.sqrt (Stirling.stirlingSeq 1 / Real.sqrt Real.pi)
  have hS1_pos : 0 < S₁ := Real.sqrt_pos.mpr (div_pos (Stirling.stirlingSeq'_pos 0)
    (Real.sqrt_pos.mpr Real.pi_pos))
  let G : ℝ := ∫ t : ℝ, Real.exp (-(c / (4 * Real.pi ^ 2)) * t ^ 2)
  have hG_pos : 0 < G := by
    dsimp only [G]; rw [integral_gaussian (c / (4 * Real.pi ^ 2))]; positivity
  refine ⟨S₁ * Real.exp (c ^ 3 / 3 + 1) * (1 / (2 * Real.pi)) * G, by positivity, N₀, ?_⟩
  intro n hn u hu
  obtain ⟨hkn, hsz1, hsz2, hs2b, hs1b⟩ := hN₀ n hn
  set z₀ := saddlePt (k n) (d n)
  set μ := edgeCenter (k n) (d n)
  set σ := edgeScale (k n) (d n)
  set r := z₀ - c / σ
  set x := μ + σ * u
  have hz0 : 0 < z₀ := saddlePt_pos hkn (d n)
  have h1z0 : 0 < 1 - z₀ := by linarith [one_sub_saddlePt_ge_half hkn (d n)]
  have hsig : 0 < σ := edgeScale_pos hkn
  have hmu : 0 < μ := edgeCenter_pos hkn
  have hz_le_1z : z₀ ≤ 1 - z₀ := by linarith [saddlePt_le_half hkn (d n)]
  have hsz1' : c / (σ * (1 - z₀)) ≤ 1 / 2 :=
    (div_le_div_of_nonneg_left hc.le (by positivity)
      (mul_le_mul_of_nonneg_left hz_le_1z hsig.le)).trans hsz1
  have hr_lo : z₀ / 2 ≤ r := by
    dsimp only [r]
    have : c / σ ≤ z₀ / 2 := by
      rw [div_le_iff₀ hsig]; rw [div_le_iff₀ (by positivity)] at hsz1; linarith
    linarith
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr_lo
  have h1r_pos : 0 < 1 - r := by dsimp only [r]; linarith [div_pos hc hsig]
  have hx_pos : 0 < x := by
    dsimp only [x]
    have h1 : σ / μ * (-u) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (by linarith [neg_le_abs s₀, hu]) (by positivity)).trans hs1b
    rw [div_mul_eq_mul_div, div_le_iff₀ hmu] at h1; linarith
  have hs0_small : σ * |s₀| ≤ c * μ / (4 * σ * (1 - z₀)) := by
    have h1 : σ ^ 2 * |s₀| ≤ c / 4 * μ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hmu] at hs2b; linarith
    rw [le_div_iff₀ (by positivity)]
    have h4 : σ * |s₀| * (4 * σ * (1 - z₀)) = (σ ^ 2 * |s₀|) * (4 * (1 - z₀)) := by ring
    rw [h4]
    have : σ ^ 2 * |s₀| * (4 * (1 - z₀)) ≤ c / 4 * μ * (4 * (1 - z₀)) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h1z1 : 1 - z₀ ≤ 1 := (one_sub_saddlePt_lt_one hkn (d n)).le
    nlinarith [mul_pos hc hmu]
  have hcirc := ofReal_neg_one_pow_mul_laguerrePoly_eq_circle_integral (d n) (k n) x hr_pos
  have hL_norm : |laguerrePoly (d n) (k n) x| =
      ‖(1 / (2 * (Real.pi : ℂ))) *
        ∫ θ in (-Real.pi)..Real.pi,
          (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (k n + d n) *
            ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ (-(k n : ℤ)) *
            Complex.exp ((x : ℂ) * (r : ℂ) * Complex.exp (Complex.I * θ))‖ := by
    rw [← hcirc, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul]
  set P0 : ℝ := (1 - z₀) ^ (k n + d n) * z₀ ^ (-(k n : ℤ)) * Real.exp (x * z₀)
  set Pr : ℝ := (1 - r) ^ (k n + d n) * r ^ (-(k n : ℤ)) * Real.exp (x * r)
  have hP0_pos : 0 < P0 := mul_pos (mul_pos (pow_pos h1z0 _) (zpow_pos hz0 _)) (Real.exp_pos _)
  have hPr_pos : 0 < Pr :=
    mul_pos (mul_pos (pow_pos h1r_pos _) (zpow_pos hr_pos _)) (Real.exp_pos _)
  have hint_le : ‖∫ θ in (-Real.pi)..Real.pi,
      (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (k n + d n) *
        ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ (-(k n : ℤ)) *
        Complex.exp ((x : ℂ) * (r : ℂ) * Complex.exp (Complex.I * θ))‖ ≤
      Pr * (σ * z₀)⁻¹ * G := by
    have hbound_int : ‖∫ θ in (-Real.pi)..Real.pi,
        (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (k n + d n) *
          ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ (-(k n : ℤ)) *
          Complex.exp ((x : ℂ) * (r : ℂ) * Complex.exp (Complex.I * θ))‖ ≤
        ∫ θ in (-Real.pi)..Real.pi,
          Pr * Real.exp (-(c / (4 * Real.pi ^ 2)) * (σ * z₀ * θ) ^ 2) := by
      refine intervalIntegral.norm_integral_le_of_norm_le (by linarith [Real.pi_pos]) ?_
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      filter_upwards with θ hθ
      have hθ' : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ.1.le, hθ.2⟩
      have hstep := norm_circle_integrand_ratio_le hkn hc hu hθ' hr_lo (hsz1'.trans (by norm_num))
        hs0_small
      dsimp only at hstep
      have hstep' : ‖(1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (k n + d n) *
          ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ (-(k n : ℤ)) *
          Complex.exp ((x : ℂ) * (r : ℂ) * Complex.exp (Complex.I * θ))‖ / Pr ≤
          Real.exp (-(c / (4 * Real.pi ^ 2)) * (σ * z₀ * θ) ^ 2) := hstep
      exact ((div_le_iff₀ hPr_pos).mp hstep').trans_eq (mul_comm _ _)
    have hcomp : ∫ θ in (-Real.pi)..Real.pi,
        Pr * Real.exp (-(c / (4 * Real.pi ^ 2)) * (σ * z₀ * θ) ^ 2) ≤ Pr * (σ * z₀)⁻¹ * G := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left
          (fun t : ℝ ↦ Real.exp (-(c / (4 * Real.pi ^ 2)) * t ^ 2)) (by positivity : σ * z₀ ≠ 0),
        smul_eq_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [intervalIntegral.integral_of_le (by nlinarith [Real.pi_pos, mul_pos hsig hz0])]
      exact setIntegral_le_integral (integrable_exp_neg_mul_sq (by positivity))
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    exact hbound_int.trans hcomp
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (div_pos hmu hsig) _), laguerrePhi_def,
    abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_pos (Real.rpow_pos_of_pos hx_pos _), abs_of_pos (Real.exp_pos _), hL_norm,
    norm_mul, show ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) by
      rw [show (1 : ℂ) / (2 * (Real.pi : ℂ)) = (((1 / (2 * Real.pi) : ℝ) : ℂ)) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]]
  have hPr_P0 : Pr / P0 ≤ Real.exp (c ^ 3 / 3 + 1 - c * u) :=
    real_saddle_prefactor_le hkn hc hsz1' hsz1 hsz2
  have hx_wt : x ^ ((d n : ℝ) / 2) * Real.exp ((z₀ - 1 / 2) * x) ≤
      μ ^ ((d n : ℝ) / 2) * Real.exp ((z₀ - 1 / 2) * μ) :=
    saddle_x_weight_le hkn (d n) hx_pos
  have hstirl : (μ / σ) ^ (1 / 2 : ℝ) *
      Real.sqrt (((k n).factorial : ℝ) / ((k n + d n).factorial : ℝ)) *
      μ ^ ((d n : ℝ) / 2) * Real.exp ((z₀ - 1 / 2) * μ) *
      (1 - z₀) ^ (k n + d n) * z₀ ^ (-(k n : ℤ)) * (σ * z₀)⁻¹ ≤ S₁ := by
    rw [stirling_saddle_const_eq hkn (d n)]; exact stirling_ratio_le_const hkn (d n)
  have hPr_le : Pr ≤ P0 * Real.exp (c ^ 3 / 3 + 1 - c * u) := by
    rwa [div_le_iff₀ hP0_pos, mul_comm] at hPr_P0
  have hexp_split : Real.exp (-x / 2) * Real.exp (x * z₀) = Real.exp ((z₀ - 1 / 2) * x) := by
    rw [← Real.exp_add]; congr 1; ring
  calc _ ≤ (μ / σ) ^ (1 / 2 : ℝ) *
        (Real.sqrt (((k n).factorial : ℝ) / ((k n + d n).factorial : ℝ)) *
          x ^ ((d n : ℝ) / 2) * Real.exp (-x / 2) *
          (1 / (2 * Real.pi) * (Pr * (σ * z₀)⁻¹ * G))) := by gcongr
    _ ≤ (μ / σ) ^ (1 / 2 : ℝ) *
        (Real.sqrt (((k n).factorial : ℝ) / ((k n + d n).factorial : ℝ)) *
          x ^ ((d n : ℝ) / 2) * Real.exp (-x / 2) *
          (1 / (2 * Real.pi) * (P0 * Real.exp (c ^ 3 / 3 + 1 - c * u) * (σ * z₀)⁻¹ * G))) := by
            gcongr
    _ = (μ / σ) ^ (1 / 2 : ℝ) * Real.sqrt (((k n).factorial : ℝ) / ((k n + d n).factorial : ℝ)) *
        (x ^ ((d n : ℝ) / 2) * (Real.exp (-x / 2) * Real.exp (x * z₀))) *
        (1 - z₀) ^ (k n + d n) * z₀ ^ (-(k n : ℤ)) * (σ * z₀)⁻¹ *
        Real.exp (c ^ 3 / 3 + 1 - c * u) * (1 / (2 * Real.pi)) * G := by dsimp only [P0]; ring
    _ = (μ / σ) ^ (1 / 2 : ℝ) * Real.sqrt (((k n).factorial : ℝ) / ((k n + d n).factorial : ℝ)) *
        (x ^ ((d n : ℝ) / 2) * Real.exp ((z₀ - 1 / 2) * x)) *
        (1 - z₀) ^ (k n + d n) * z₀ ^ (-(k n : ℤ)) * (σ * z₀)⁻¹ *
        Real.exp (c ^ 3 / 3 + 1 - c * u) * (1 / (2 * Real.pi)) * G := by rw [hexp_split]
    _ ≤ (μ / σ) ^ (1 / 2 : ℝ) * Real.sqrt (((k n).factorial : ℝ) / ((k n + d n).factorial : ℝ)) *
        (μ ^ ((d n : ℝ) / 2) * Real.exp ((z₀ - 1 / 2) * μ)) *
        (1 - z₀) ^ (k n + d n) * z₀ ^ (-(k n : ℤ)) * (σ * z₀)⁻¹ *
        Real.exp (c ^ 3 / 3 + 1 - c * u) * (1 / (2 * Real.pi)) * G := by gcongr
    _ ≤ S₁ * Real.exp (c ^ 3 / 3 + 1 - c * u) * (1 / (2 * Real.pi)) * G := by
          have h2 := mul_le_mul_of_nonneg_right hstirl
            (show 0 ≤ Real.exp (c ^ 3 / 3 + 1 - c * u) * (1 / (2 * Real.pi)) * G by positivity)
          linarith
    _ = S₁ * Real.exp (c ^ 3 / 3 + 1) * (1 / (2 * Real.pi)) * G * Real.exp (-c * u) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring

/-- **Pointwise Plancherel--Rotach Airy limit** for `laguerrePhi` at its own soft edge
`(edgeCenter, edgeScale)`, along any convergent sequence `u n → u₀`. -/
theorem tendsto_laguerrePhi_self {k d : ℕ → ℕ} {γ : ℝ} (hγ0 : 0 < γ)
    (hk : Tendsto k atTop atTop)
    (hratio : Tendsto (fun n ↦ (k n : ℝ) / ((k n + d n : ℕ) : ℝ)) atTop (nhds γ))
    {u : ℕ → ℝ} {u₀ : ℝ} (hu : Tendsto u atTop (nhds u₀)) :
    Tendsto (fun n ↦ (-1 : ℝ) ^ (k n) *
        (edgeCenter (k n) (d n) / edgeScale (k n) (d n)) ^ (1 / 2 : ℝ) *
        laguerrePhi (d n) (k n) (edgeCenter (k n) (d n) + edgeScale (k n) (d n) * u n))
      atTop (nhds (Real.airyAi u₀)) := by
  have hz_lim := tendsto_saddlePt hγ0 hk hratio
  have hsig_top := tendsto_edgeScale_atTop (d := d) hk
  have hs2_lim := tendsto_edgeScale_sq_div_edgeCenter (d := d) hk
  have hs1_lim := tendsto_edgeScale_div_edgeCenter (d := d) hk
  have hz_pos_lim : 0 < Real.sqrt γ / (1 + Real.sqrt γ) := by positivity
  have hsz_top : Tendsto (fun n ↦ edgeScale (k n) (d n) * saddlePt (k n) (d n)) atTop atTop :=
    Filter.Tendsto.atTop_mul_pos hz_pos_lim hsig_top hz_lim
  -- Choose s₀ = u₀ - 1 so u n ∈ [s₀, u₀ + 1] eventually!
  set s₀ : ℝ := u₀ - 1
  have hu_bdd : ∀ᶠ n in atTop, s₀ ≤ u n ∧ u n ≤ u₀ + 1 := by
    have h1 := hu.eventually (Icc_mem_nhds (show s₀ < u₀ by dsimp only [s₀]; linarith)
      (show u₀ < u₀ + 1 by linarith))
    exact h1
  -- Set c = 1, r n = z₀ n - 1 / σ n
  let r : ℕ → ℝ := fun n ↦ saddlePt (k n) (d n) - 1 / edgeScale (k n) (d n)
  let x : ℕ → ℝ := fun n ↦ edgeCenter (k n) (d n) + edgeScale (k n) (d n) * u n
  let P0 : ℕ → ℝ := fun n ↦
    (1 - saddlePt (k n) (d n)) ^ (k n + d n) * (saddlePt (k n) (d n)) ^ (-(k n : ℤ)) *
      Real.exp (x n * saddlePt (k n) (d n))
  let A : ℕ → ℝ := fun n ↦ Real.sqrt (Stirling.stirlingSeq (k n) / Stirling.stirlingSeq (k n + d n))
  let B : ℕ → ℝ := fun n ↦
    (x n / edgeCenter (k n) (d n)) ^ ((d n : ℝ) / 2) *
      Real.exp ((saddlePt (k n) (d n) - 1 / 2) * (x n - edgeCenter (k n) (d n)))
  let F : ℕ → ℝ → ℂ := fun n t ↦
    Set.indicator (Set.Ioc (-Real.pi * (edgeScale (k n) (d n) * saddlePt (k n) (d n)))
      (Real.pi * (edgeScale (k n) (d n) * saddlePt (k n) (d n))))
      (fun t ↦
        let θ : ℂ := ((t / (edgeScale (k n) (d n) * saddlePt (k n) (d n)) : ℝ) : ℂ)
        ((1 - (r n : ℂ) * Complex.exp (Complex.I * θ)) ^ (k n + d n) *
          ((r n : ℂ) * Complex.exp (Complex.I * θ)) ^ (-(k n : ℤ)) *
          Complex.exp ((x n : ℂ) * (r n : ℂ) * Complex.exp (Complex.I * θ))) /
        (P0 n : ℂ)) t
  -- 1. A n → 1
  have hA_lim : Tendsto A atTop (nhds 1) := by
    have hkd_top : Tendsto (fun n ↦ k n + d n) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ by
        obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hk b
        exact ⟨N, fun n hn ↦ le_trans (hN n hn) (Nat.le_add_right _ _)⟩
    have h1 := Stirling.tendsto_stirlingSeq_sqrt_pi.comp hk
    have h2 := Stirling.tendsto_stirlingSeq_sqrt_pi.comp hkd_top
    have hne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hq : Tendsto (fun n ↦ Stirling.stirlingSeq (k n) / Stirling.stirlingSeq (k n + d n))
        atTop (nhds 1) := by
      have h := h1.div h2 hne
      rw [div_self hne] at h; exact h
    have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp hq
    rw [Real.sqrt_one] at hsq
    exact hsq
  -- 2. B n → 1
  have hB_lim : Tendsto B atTop (nhds 1) := by
    have hlog_lim : Tendsto (fun n ↦ ((d n : ℝ) / 2) *
        (Real.log (1 + edgeScale (k n) (d n) * u n / edgeCenter (k n) (d n)) -
          edgeScale (k n) (d n) * u n / edgeCenter (k n) (d n))) atTop (nhds 0) := by
      have hu2 : Tendsto (fun n ↦ edgeScale (k n) (d n) ^ 2 / edgeCenter (k n) (d n) * (u n) ^ 2)
          atTop (nhds 0) := by simpa using hs2_lim.mul (hu.pow 2)
      have ha_lim : Tendsto (fun n ↦ edgeScale (k n) (d n) * u n / edgeCenter (k n) (d n))
          atTop (nhds 0) := by
        have : Tendsto (fun n ↦ edgeScale (k n) (d n) / edgeCenter (k n) (d n) * u n)
            atTop (nhds 0) := by simpa using hs1_lim.mul hu
        exact this.congr fun n ↦ by ring
      refine squeeze_zero_norm' ?_ hu2
      filter_upwards [hk.eventually (eventually_ge_atTop 1),
        ha_lim.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with n hn ha
      rw [dist_zero_right, Real.norm_eq_abs] at ha
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      have hlog := abs_real_log_one_add_sub_self_le_two ha.le
      have hd_le : (d n : ℝ) ≤ edgeCenter (k n) (d n) := by
        rw [edgeCenter_def]
        have h1 : Real.sqrt ((k n + d n : ℕ) : ℝ) ≤
            Real.sqrt ((k n + d n : ℕ) : ℝ) + Real.sqrt (k n : ℝ) :=
          le_add_of_nonneg_right (Real.sqrt_nonneg _)
        have h2 : ((k n + d n : ℕ) : ℝ) ≤
            (Real.sqrt ((k n + d n : ℕ) : ℝ) + Real.sqrt (k n : ℝ)) ^ 2 := by
          calc ((k n + d n : ℕ) : ℝ) = (Real.sqrt ((k n + d n : ℕ) : ℝ)) ^ 2 :=
                (Real.sq_sqrt (Nat.cast_nonneg _)).symm
            _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        have h3 : (d n : ℝ) ≤ ((k n + d n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left (d n) (k n)
        linarith
      have hmu : 0 < edgeCenter (k n) (d n) := edgeCenter_pos hn
      calc ((d n : ℝ) / 2) * |Real.log (1 + edgeScale (k n) (d n) * u n / edgeCenter (k n) (d n)) -
            edgeScale (k n) (d n) * u n / edgeCenter (k n) (d n)|
          ≤ ((d n : ℝ) / 2) * (2 * (edgeScale (k n) (d n) * u n / edgeCenter (k n) (d n)) ^ 2) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = (d n : ℝ) / edgeCenter (k n) (d n) *
            (edgeScale (k n) (d n) ^ 2 / edgeCenter (k n) (d n) * (u n) ^ 2) := by
              field_simp [hmu.ne']
        _ ≤ 1 * (edgeScale (k n) (d n) ^ 2 / edgeCenter (k n) (d n) * (u n) ^ 2) :=
            mul_le_mul_of_nonneg_right ((div_le_one hmu).mpr hd_le) (by positivity)
        _ = _ := one_mul _
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog_lim
    rw [Real.exp_zero] at hexp
    refine hexp.congr' ?_
    filter_upwards [hk.eventually (eventually_ge_atTop 1),
      (show Tendsto (fun n ↦ edgeScale (k n) (d n) * u n / edgeCenter (k n) (d n)) atTop (nhds 0) by
        simpa [mul_div_right_comm] using hs1_lim.mul hu).eventually
        (Ioi_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0))] with n hn ha
    have hmu : 0 < edgeCenter (k n) (d n) := edgeCenter_pos hn
    have ha1 : 0 < 1 + edgeScale (k n) (d n) * u n / edgeCenter (k n) (d n) := by
      have : -(1 / 2 : ℝ) < edgeScale (k n) (d n) * u n / edgeCenter (k n) (d n) := ha; linarith
    have hxrat : x n / edgeCenter (k n) (d n) =
        1 + edgeScale (k n) (d n) * u n / edgeCenter (k n) (d n) := by
      dsimp only [x]; field_simp [hmu.ne']
    dsimp only [Function.comp_apply, B]
    rw [hxrat, saddle_sub_half hn (d n), Real.rpow_def_of_pos ha1, ← Real.exp_add]
    congr 1; dsimp only [x]; field_simp [hmu.ne']; ring
  -- 3. Dominated convergence for ∫ F n → ∫ exp ((1 - I * t)^3 / 3 - u₀ * (1 - I * t))
  have hF_lim : Tendsto (fun n ↦ ∫ t : ℝ, F n t) atTop
      (nhds (∫ t : ℝ, Complex.exp (((1 : ℂ) - Complex.I * t) ^ 3 / 3 -
        (u₀ : ℂ) * ((1 : ℂ) - Complex.I * t)))) := by
    have hinv1 : Tendsto (fun n ↦ 1 / (edgeScale (k n) (d n) * saddlePt (k n) (d n)))
        atTop (nhds 0) := by
      exact (tendsto_inv_atTop_zero.comp hsz_top).congr fun n ↦ by simp [one_div]
    have hinv2 : Tendsto (fun n ↦ 2 / (edgeScale (k n) (d n) * saddlePt (k n) (d n)))
        atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsz_top).const_mul 2
    have hs2s : Tendsto (fun n ↦ edgeScale (k n) (d n) ^ 2 / edgeCenter (k n) (d n) * |s₀|)
        atTop (nhds 0) := by simpa using hs2_lim.mul_const |s₀|
    have hev_dom : ∀ᶠ n in atTop,
        1 ≤ k n ∧
        (s₀ ≤ u n ∧ u n ≤ u₀ + 1) ∧
        1 / (edgeScale (k n) (d n) * saddlePt (k n) (d n)) ≤ 1 / 2 ∧
        2 / (edgeScale (k n) (d n) * saddlePt (k n) (d n)) ≤ 1 ∧
        edgeScale (k n) (d n) ^ 2 / edgeCenter (k n) (d n) * |s₀| ≤ 1 / 4 :=
      (hk.eventually (eventually_ge_atTop 1)).and <| hu_bdd.and <|
        (hinv1.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and <|
        (hinv2.eventually (eventually_le_nhds zero_lt_one)).and
        (hs2s.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev_dom
    suffices hsh : Tendsto (fun m ↦ ∫ t : ℝ, F (m + N₁) t) atTop
        (nhds (∫ t : ℝ, Complex.exp (((1 : ℂ) - Complex.I * t) ^ 3 / 3 -
          (u₀ : ℂ) * ((1 : ℂ) - Complex.I * t)))) from
      (tendsto_add_atTop_iff_nat N₁).mp hsh
    let bound : ℝ → ℝ := fun t ↦
      Real.exp (1 / 3 + 1 - s₀) * Real.exp (-(1 / (4 * Real.pi ^ 2)) * t ^ 2)
    refine MeasureTheory.tendsto_integral_of_dominated_convergence bound ?_ ?_ ?_ ?_
    · intro m
      dsimp only [F]
      set n := m + N₁
      obtain ⟨hkn, _, hsz1, _, _⟩ := hN₁ n (Nat.le_add_left N₁ m)
      have hz0 : 0 < saddlePt (k n) (d n) := saddlePt_pos hkn _
      have hsig : 0 < edgeScale (k n) (d n) := edgeScale_pos hkn
      have hr_pos : 0 < r n := by
        dsimp only [r]
        have : 1 / edgeScale (k n) (d n) ≤ saddlePt (k n) (d n) / 2 := by
          rw [div_le_iff₀ hsig]; rw [div_le_iff₀ (by positivity)] at hsz1; linarith
        linarith
      set szn : ℝ := edgeScale (k n) (d n) * saddlePt (k n) (d n)
      have hc0 : Continuous (fun t : ℝ ↦ Complex.exp (Complex.I * ((t / szn : ℝ) : ℂ))) := by
        fun_prop
      have hc1 : Continuous (fun t : ℝ ↦
          (r n : ℂ) * Complex.exp (Complex.I * ((t / szn : ℝ) : ℂ))) :=
        continuous_const.mul hc0
      have hne : ∀ t : ℝ, (r n : ℂ) * Complex.exp (Complex.I * ((t / szn : ℝ) : ℂ)) ≠ 0 :=
        fun _ ↦ mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') (Complex.exp_ne_zero _)
      have hcont : Continuous (fun t : ℝ ↦
          ((1 - (r n : ℂ) * Complex.exp (Complex.I * ((t / szn : ℝ) : ℂ))) ^ (k n + d n) *
            ((r n : ℂ) * Complex.exp (Complex.I * ((t / szn : ℝ) : ℂ))) ^ (-(k n : ℤ)) *
            Complex.exp ((x n : ℂ) * (r n : ℂ) *
              Complex.exp (Complex.I * ((t / szn : ℝ) : ℂ)))) / (P0 n : ℂ)) :=
        (((((continuous_const.sub hc1).pow _).mul (hc1.zpow₀ _ fun t ↦ Or.inl (hne t))).mul
          ((continuous_const.mul hc0).cexp)).div_const _)
      exact hcont.aestronglyMeasurable.indicator measurableSet_Ioc
    · exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _
    · intro m
      refine Eventually.of_forall fun t ↦ ?_
      dsimp only [F, bound]
      set n := m + N₁
      by_cases ht : t ∈ Set.Ioc (-Real.pi * (edgeScale (k n) (d n) * saddlePt (k n) (d n)))
          (Real.pi * (edgeScale (k n) (d n) * saddlePt (k n) (d n)))
      · rw [Set.indicator_of_mem ht]
        obtain ⟨hkn, ⟨hsu, _⟩, hsz1, hsz2, hs2b⟩ := hN₁ n (Nat.le_add_left N₁ m)
        set z₀ := saddlePt (k n) (d n)
        set μ := edgeCenter (k n) (d n)
        set σ := edgeScale (k n) (d n)
        have hz0 : 0 < z₀ := saddlePt_pos hkn (d n)
        have h1z0 : 0 < 1 - z₀ := by linarith [one_sub_saddlePt_ge_half hkn (d n)]
        have hsig : 0 < σ := edgeScale_pos hkn
        have hmu : 0 < μ := edgeCenter_pos hkn
        have hz_le_1z : z₀ ≤ 1 - z₀ := by linarith [saddlePt_le_half hkn (d n)]
        have hsz1' : 1 / (σ * (1 - z₀)) ≤ 1 / 2 :=
          (div_le_div_of_nonneg_left zero_le_one (by positivity)
            (mul_le_mul_of_nonneg_left hz_le_1z hsig.le)).trans hsz1
        have hr_lo : z₀ / 2 ≤ z₀ - 1 / σ := by
          have : 1 / σ ≤ z₀ / 2 := by
            rw [div_le_iff₀ hsig]; rw [div_le_iff₀ (by positivity)] at hsz1; linarith
          linarith
        have hr_pos : 0 < z₀ - 1 / σ := lt_of_lt_of_le (by positivity) hr_lo
        have h1r_pos : 0 < 1 - (z₀ - 1 / σ) := by linarith [div_pos zero_lt_one hsig, h1z0]
        have hs0_small : σ * |s₀| ≤ 1 * μ / (4 * σ * (1 - z₀)) := by
          have h1 : σ ^ 2 * |s₀| ≤ 1 / 4 * μ := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hmu] at hs2b; linarith
          rw [le_div_iff₀ (by positivity)]
          have : σ * |s₀| * (4 * σ * (1 - z₀)) = (σ ^ 2 * |s₀|) * (4 * (1 - z₀)) := by ring
          rw [this]
          have h1z1 : 1 - z₀ ≤ 1 := (one_sub_saddlePt_lt_one hkn (d n)).le
          nlinarith [hmu]
        set θ : ℝ := t / (σ * z₀)
        have hθ : |θ| ≤ Real.pi := by
          rw [abs_le]
          have hszp : 0 < σ * z₀ := by positivity
          exact ⟨by rw [le_div_iff₀ hszp]; linarith [ht.1],
            by rw [div_le_iff₀ hszp]; linarith [ht.2]⟩
        have hP0_pos : 0 < P0 n :=
          mul_pos (mul_pos (pow_pos h1z0 _) (zpow_pos hz0 _)) (Real.exp_pos _)
        have hPr_pos : 0 < (1 - r n) ^ (k n + d n) * (r n) ^ (-(k n : ℤ)) * Real.exp (x n * r n) :=
          mul_pos (mul_pos (pow_pos h1r_pos _) (zpow_pos hr_pos _)) (Real.exp_pos _)
        have h1 : ‖(1 - (r n : ℂ) * Complex.exp (Complex.I * θ)) ^ (k n + d n) *
            ((r n : ℂ) * Complex.exp (Complex.I * θ)) ^ (-(k n : ℤ)) *
            Complex.exp ((x n : ℂ) * (r n : ℂ) * Complex.exp (Complex.I * θ))‖ /
            ((1 - r n) ^ (k n + d n) * (r n) ^ (-(k n : ℤ)) * Real.exp (x n * r n)) ≤
            Real.exp (-(1 / (4 * Real.pi ^ 2)) * t ^ 2) := by
          have h := norm_circle_integrand_ratio_le hkn zero_lt_one hsu hθ hr_lo
            (hsz1'.trans (by norm_num)) hs0_small
          dsimp only at h
          rwa [mul_div_cancel₀ t (by positivity)] at h
        have h2 : ((1 - r n) ^ (k n + d n) * (r n) ^ (-(k n : ℤ)) * Real.exp (x n * r n)) / P0 n ≤
            Real.exp (1 ^ 3 / 3 + 1 - 1 * u n) :=
          real_saddle_prefactor_le hkn (u := u n) zero_lt_one hsz1' hsz1 (by simpa using hsz2)
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP0_pos,
          ← div_mul_div_cancel₀ hPr_pos.ne']
        calc _ ≤ Real.exp (-(1 / (4 * Real.pi ^ 2)) * t ^ 2) *
              Real.exp (1 ^ 3 / 3 + 1 - 1 * u n) :=
                mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
          _ ≤ Real.exp (-(1 / (4 * Real.pi ^ 2)) * t ^ 2) * Real.exp (1 / 3 + 1 - s₀) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num; linarith))
                  (Real.exp_pos _).le
          _ = _ := mul_comm _ _
      · rw [Set.indicator_of_notMem ht, norm_zero]; positivity
    · refine Eventually.of_forall fun t ↦ ?_
      suffices hpt : Tendsto (fun n ↦ F n t) atTop
          (nhds (Complex.exp (((1 : ℂ) - Complex.I * t) ^ 3 / 3 -
            (u₀ : ℂ) * ((1 : ℂ) - Complex.I * t)))) from
        hpt.comp (tendsto_add_atTop_nat N₁)
      let θn : ℕ → ℝ := fun n ↦ t / (edgeScale (k n) (d n) * saddlePt (k n) (d n))
      let Δn : ℕ → ℂ := fun n ↦
        (r n : ℂ) * Complex.exp (Complex.I * (θn n : ℂ)) - (saddlePt (k n) (d n) : ℂ)
      have hθ_lim : Tendsto θn atTop (nhds 0) := by
        simpa [θn, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsz_top).const_mul t
      have hσΔ_lim : Tendsto (fun n ↦ (edgeScale (k n) (d n) : ℂ) * Δn n) atTop
          (nhds (-((1 : ℂ) - Complex.I * t))) := by
        have hderiv : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ))) Complex.I 0 := by
          have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I 0 := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I
          simpa using h1.cexp
        have hslope : Tendsto (fun s : ℝ ↦ (s : ℂ)⁻¹ * (Complex.exp (Complex.I * (s : ℂ)) - 1))
            (nhdsWithin 0 {0}ᶜ) (nhds Complex.I) := by
          have h := hasDerivAt_iff_tendsto_slope.mp hderiv
          refine h.congr' (Eventually.of_forall fun s ↦ ?_)
          rw [slope_def_module, sub_zero, Complex.real_smul, Complex.ofReal_inv,
            Complex.ofReal_zero, mul_zero, Complex.exp_zero]
        have hterm1 : Tendsto (fun n ↦ (edgeScale (k n) (d n) * saddlePt (k n) (d n) : ℂ) *
            (Complex.exp (Complex.I * (θn n : ℂ)) - 1)) atTop (nhds (Complex.I * t)) := by
          by_cases ht0 : t = 0
          · subst ht0; simp [θn]
          · have hθ_ne : ∀ᶠ n in atTop, θn n ∈ ({0}ᶜ : Set ℝ) := by
              filter_upwards [hsz_top.eventually (eventually_gt_atTop 0)] with n hn
              exact div_ne_zero ht0 hn.ne'
            have hmul := (hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              hθ_lim hθ_ne)).const_mul (t : ℂ)
            rw [mul_comm (t : ℂ) Complex.I] at hmul
            refine hmul.congr' ?_
            filter_upwards [hsz_top.eventually (eventually_gt_atTop 0)] with n hn
            dsimp only [Function.comp_apply, θn]; push_cast
            field_simp [Complex.ofReal_ne_zero.mpr ht0, Complex.ofReal_ne_zero.mpr hn.ne']
        have hterm2 : Tendsto (fun n ↦ Complex.exp (Complex.I * (θn n : ℂ))) atTop (nhds 1) := by
          have hcont : Continuous (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ))) := by fun_prop
          have h := hcont.continuousAt.tendsto.comp hθ_lim
          rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
          exact h
        have hsub := hterm1.sub hterm2
        rw [show Complex.I * (t : ℂ) - 1 = -((1 : ℂ) - Complex.I * (t : ℂ)) by ring] at hsub
        refine hsub.congr' ?_
        filter_upwards [hk.eventually (eventually_ge_atTop 1)] with n hn
        have hsig : (edgeScale (k n) (d n) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (edgeScale_pos (d := d n) hn).ne'
        dsimp only [Δn, r]; push_cast; field_simp [hsig]; ring
      have hΔ_lim : Tendsto Δn atTop (nhds 0) := by
        have hinv : Tendsto (fun n ↦ ((edgeScale (k n) (d n) : ℂ))⁻¹) atTop (nhds 0) := by
          have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
            (tendsto_inv_atTop_zero.comp hsig_top)
          rw [Complex.ofReal_zero] at h
          exact h.congr fun n ↦ Complex.ofReal_inv _
        have h := hinv.mul hσΔ_lim
        rw [zero_mul] at h
        refine h.congr' ?_
        filter_upwards [hk.eventually (eventually_ge_atTop 1)] with n hn
        have hsig : (edgeScale (k n) (d n) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (edgeScale_pos (d := d n) hn).ne'
        field_simp [hsig]
      have hw1_lim : Tendsto (fun n ↦ ‖Δn n / ((1 - saddlePt (k n) (d n) : ℝ) : ℂ)‖)
          atTop (nhds 0) := by
        have h1 : Tendsto (fun n ↦ ((1 - saddlePt (k n) (d n) : ℝ) : ℂ)) atTop
            (nhds ((1 - Real.sqrt γ / (1 + Real.sqrt γ) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.continuousAt.tendsto.comp
            ((tendsto_const_nhds (x := (1 : ℝ))).sub hz_lim)
        have hne : ((1 - Real.sqrt γ / (1 + Real.sqrt γ) : ℝ) : ℂ) ≠ 0 := by
          rw [Complex.ofReal_ne_zero]
          have : Real.sqrt γ / (1 + Real.sqrt γ) < 1 := by rw [div_lt_one (by positivity)]; linarith
          linarith
        simpa [zero_div, norm_zero] using (hΔ_lim.div h1 hne).norm
      have hw2_lim : Tendsto (fun n ↦ ‖Δn n / (saddlePt (k n) (d n) : ℂ)‖) atTop (nhds 0) := by
        have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp hz_lim
        have hne : ((Real.sqrt γ / (1 + Real.sqrt γ) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr hz_pos_lim.ne'
        simpa [zero_div, norm_zero] using (hΔ_lim.div h1 hne).norm
      let Ψn : ℕ → ℂ := fun n ↦
        ((k n + d n : ℕ) : ℂ) * Complex.log (1 - Δn n / ((1 - saddlePt (k n) (d n) : ℝ) : ℂ)) -
        (k n : ℂ) * Complex.log (1 + Δn n / (saddlePt (k n) (d n) : ℂ)) + (x n : ℂ) * Δn n
      have hΨ_lim : Tendsto Ψn atTop
          (nhds (((1 : ℂ) - Complex.I * t) ^ 3 / 3 - (u₀ : ℂ) * ((1 : ℂ) - Complex.I * t))) := by
        have hmain : Tendsto (fun n ↦ (u n : ℂ) * ((edgeScale (k n) (d n) : ℂ) * Δn n) -
            (1 / 3 : ℂ) * ((edgeScale (k n) (d n) : ℂ) * Δn n) ^ 3) atTop
            (nhds (((1 : ℂ) - Complex.I * t) ^ 3 / 3 - (u₀ : ℂ) * ((1 : ℂ) - Complex.I * t))) := by
          have h1 : Tendsto (fun n ↦ (u n : ℂ) * ((edgeScale (k n) (d n) : ℂ) * Δn n))
              atTop (nhds ((u₀ : ℂ) * (-((1 : ℂ) - Complex.I * t)))) :=
            (Complex.continuous_ofReal.continuousAt.tendsto.comp hu).mul hσΔ_lim
          have h2 := (hσΔ_lim.pow 3).const_mul (1 / 3 : ℂ)
          have hsub := h1.sub h2
          have halg : (u₀ : ℂ) * (-((1 : ℂ) - Complex.I * t)) -
              (1 / 3 : ℂ) * (-((1 : ℂ) - Complex.I * t)) ^ 3 =
              ((1 : ℂ) - Complex.I * t) ^ 3 / 3 - (u₀ : ℂ) * ((1 : ℂ) - Complex.I * t) := by ring
          rw [halg] at hsub
          exact hsub
        have hdiff_zero : Tendsto (fun n ↦ Ψn n -
            ((u n : ℂ) * ((edgeScale (k n) (d n) : ℂ) * Δn n) -
              (1 / 3 : ℂ) * ((edgeScale (k n) (d n) : ℂ) * Δn n) ^ 3)) atTop (nhds 0) := by
          have hnorm_lim : Tendsto (fun n ↦ 2 * ‖(edgeScale (k n) (d n) : ℂ) * Δn n‖ ^ 4 /
              (edgeScale (k n) (d n) * saddlePt (k n) (d n))) atTop (nhds 0) := by
            have h1 := (hσΔ_lim.norm.pow 4).const_mul 2
            have h2 := tendsto_inv_atTop_zero.comp hsz_top
            simpa [div_eq_mul_inv] using h1.mul h2
          refine squeeze_zero_norm' ?_ hnorm_lim
          filter_upwards [hk.eventually (eventually_ge_atTop 1),
            hw1_lim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
            hw2_lim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
            with n hkn h1 h2
          have herr := phase_cubic_error_le hkn (x := x n) h1 h2
          dsimp only at herr
          have heq_t : (((x n - edgeCenter (k n) (d n) : ℝ) : ℂ) * Δn n -
              ((edgeScale (k n) (d n) ^ 3 / 3 : ℝ) : ℂ) * Δn n ^ 3) =
              ((u n : ℂ) * ((edgeScale (k n) (d n) : ℂ) * Δn n) -
                (1 / 3 : ℂ) * ((edgeScale (k n) (d n) : ℂ) * Δn n) ^ 3) := by
            dsimp only [x]; push_cast; ring
          rw [heq_t] at herr
          set z₀ := saddlePt (k n) (d n)
          set σ := edgeScale (k n) (d n)
          have hz0 : 0 < z₀ := saddlePt_pos hkn (d n)
          have h1z0 : 0 < 1 - z₀ := by linarith [one_sub_saddlePt_ge_half hkn (d n)]
          have hsig : 0 < σ := edgeScale_pos hkn
          have htd := saddle_third_deriv hkn (d n)
          have hkd_le : ((k n + d n : ℕ) : ℝ) / (1 - z₀) ^ 3 ≤ σ ^ 3 := by
            linarith [show 0 ≤ (k n : ℝ) / z₀ ^ 3 by positivity]
          have hk_le : (k n : ℝ) / z₀ ^ 3 ≤ σ ^ 3 := by
            linarith [show 0 ≤ ((k n + d n : ℕ) : ℝ) / (1 - z₀) ^ 3 by positivity]
          have hσΔ_norm : ‖(σ : ℂ) * Δn n‖ = σ * ‖Δn n‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsig]
          have ht1 : ((k n + d n : ℕ) : ℝ) * ‖Δn n / ((1 - z₀ : ℝ) : ℂ)‖ ^ 4 ≤
              ‖(σ : ℂ) * Δn n‖ ^ 4 / (σ * z₀) := by
            rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1z0, div_pow, hσΔ_norm,
              mul_pow]
            have h1z_ge : z₀ ≤ 1 - z₀ := by linarith [saddlePt_le_half hkn (d n)]
            have ha : ((k n + d n : ℕ) : ℝ) * (‖Δn n‖ ^ 4 / (1 - z₀) ^ 4) =
                (((k n + d n : ℕ) : ℝ) / (1 - z₀) ^ 3) * (‖Δn n‖ ^ 4 / (1 - z₀)) := by
              field_simp [h1z0.ne']
            rw [ha]
            calc (((k n + d n : ℕ) : ℝ) / (1 - z₀) ^ 3) * (‖Δn n‖ ^ 4 / (1 - z₀))
                ≤ σ ^ 3 * (‖Δn n‖ ^ 4 / z₀) :=
                  mul_le_mul hkd_le (div_le_div_of_nonneg_left (by positivity) hz0 h1z_ge)
                    (by positivity) (by positivity)
              _ = σ ^ 4 * ‖Δn n‖ ^ 4 / (σ * z₀) := by field_simp [hsig.ne', hz0.ne']
          have ht2 : (k n : ℝ) * ‖Δn n / (z₀ : ℂ)‖ ^ 4 ≤ ‖(σ : ℂ) * Δn n‖ ^ 4 / (σ * z₀) := by
            rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz0, div_pow, hσΔ_norm,
              mul_pow]
            have ha : (k n : ℝ) * (‖Δn n‖ ^ 4 / z₀ ^ 4) =
                ((k n : ℝ) / z₀ ^ 3) * (‖Δn n‖ ^ 4 / z₀) := by field_simp [hz0.ne']
            rw [ha]
            calc ((k n : ℝ) / z₀ ^ 3) * (‖Δn n‖ ^ 4 / z₀)
                ≤ σ ^ 3 * (‖Δn n‖ ^ 4 / z₀) := mul_le_mul_of_nonneg_right hk_le (by positivity)
              _ = σ ^ 4 * ‖Δn n‖ ^ 4 / (σ * z₀) := by field_simp [hsig.ne', hz0.ne']
          have h2a : ‖(σ : ℂ) * Δn n‖ ^ 4 / (σ * z₀) + ‖(σ : ℂ) * Δn n‖ ^ 4 / (σ * z₀) =
              2 * ‖(σ : ℂ) * Δn n‖ ^ 4 / (σ * z₀) := by ring
          have hsum : ((k n + d n : ℕ) : ℝ) * ‖Δn n / ((1 - z₀ : ℝ) : ℂ)‖ ^ 4 +
              (k n : ℝ) * ‖Δn n / (z₀ : ℂ)‖ ^ 4 ≤ 2 * ‖(σ : ℂ) * Δn n‖ ^ 4 / (σ * z₀) := by
            linarith
          exact herr.trans hsum
        simpa using hdiff_zero.add hmain
      have hexp_lim := Complex.continuous_exp.continuousAt.tendsto.comp hΨ_lim
      refine hexp_lim.congr' ?_
      filter_upwards [hk.eventually (eventually_ge_atTop 1),
        hsz_top.eventually (eventually_gt_atTop (|t| / Real.pi)),
        hw1_lim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        hw2_lim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
        with n hkn hbig h1 h2
      have ht_mem : t ∈ Set.Ioc (-Real.pi * (edgeScale (k n) (d n) * saddlePt (k n) (d n)))
          (Real.pi * (edgeScale (k n) (d n) * saddlePt (k n) (d n))) := by
        have hpi : 0 < Real.pi := Real.pi_pos
        have habs : |t| < Real.pi * (edgeScale (k n) (d n) * saddlePt (k n) (d n)) := by
          rw [div_lt_iff₀ hpi] at hbig; linarith
        exact ⟨by linarith [(abs_lt.mp habs).1], (abs_lt.mp habs).2.le⟩
      dsimp only [Function.comp_apply, F, Ψn, P0]
      rw [Set.indicator_of_mem ht_mem]
      have h := exp_phase_eq_integrand_ratio hkn (x := x n) h1 h2
      dsimp only [Δn, θn] at h ⊢
      rw [← mul_assoc (x n : ℂ)] at h
      exact h
  -- 4. Identify the limit integral with Real.airyAi u₀ and conclude!
  have hAiry_eq : (1 / (2 * (Real.pi : ℂ))) *
      ∫ t : ℝ, Complex.exp (((1 : ℂ) - Complex.I * t) ^ 3 / 3 -
        (u₀ : ℂ) * ((1 : ℂ) - Complex.I * t)) = (Real.airyAi u₀ : ℂ) := by
    rw [ofReal_airyAi_eq_vertical_integral zero_lt_one u₀]
    congr 1
    simp only [Complex.ofReal_one]
    rw [← MeasureTheory.integral_neg_eq_self (fun t : ℝ ↦
      Complex.exp (((1 : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3 -
        (u₀ : ℂ) * ((1 : ℂ) + (t : ℂ) * Complex.I)))]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    push_cast; congr 1; ring
  have hC_lim : Tendsto (fun n ↦
      (((-1 : ℝ) ^ (k n) * (edgeCenter (k n) (d n) / edgeScale (k n) (d n)) ^ (1 / 2 : ℝ) *
        laguerrePhi (d n) (k n) (x n) : ℝ) : ℂ)) atTop (nhds (Real.airyAi u₀ : ℂ)) := by
    have hprod : Tendsto (fun n ↦ (A n : ℂ) * (B n : ℂ) *
        ((1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, F n t)) atTop (nhds (Real.airyAi u₀ : ℂ)) := by
      have h1 := ((Complex.continuous_ofReal.continuousAt.tendsto.comp hA_lim).mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hB_lim)).mul
        (hF_lim.const_mul (1 / (2 * (Real.pi : ℂ))))
      rw [Complex.ofReal_one, one_mul, one_mul, hAiry_eq] at h1
      exact h1
    refine hprod.congr' ?_
    filter_upwards [hk.eventually (eventually_ge_atTop 1),
      (tendsto_inv_atTop_zero.comp hsz_top).eventually
        (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      (show Tendsto (fun n ↦ edgeScale (k n) (d n) * u n / edgeCenter (k n) (d n)) atTop (nhds 0) by
        simpa [mul_div_right_comm] using hs1_lim.mul hu).eventually
        (Ioi_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0))] with n hkn hsz_inv hxu
    set z₀ := saddlePt (k n) (d n)
    set μ := edgeCenter (k n) (d n)
    set σ := edgeScale (k n) (d n)
    have hz0 : 0 < z₀ := saddlePt_pos hkn (d n)
    have h1z0 : 0 < 1 - z₀ := by linarith [one_sub_saddlePt_ge_half hkn (d n)]
    have hsig : 0 < σ := edgeScale_pos hkn
    have hmu : 0 < μ := edgeCenter_pos hkn
    have hr_pos : 0 < r n := by
      dsimp only [r]
      have h1 : (σ * z₀)⁻¹ < 1 / 2 := hsz_inv
      have h2 : 1 / σ < z₀ / 2 := by
        rw [div_lt_iff₀ hsig]; rw [inv_lt_iff_one_lt_mul₀ (by positivity)] at h1; linarith
      linarith
    have hx_pos : 0 < x n := by
      dsimp only [x]
      have : -(1 / 2 : ℝ) < σ * u n / μ := hxu
      rw [lt_div_iff₀ hmu] at this; linarith
    have hP0_pos : 0 < P0 n := mul_pos (mul_pos (pow_pos h1z0 _) (zpow_pos hz0 _)) (Real.exp_pos _)
    have hF_eq : ∫ t : ℝ, F n t = ((σ * z₀ / P0 n : ℝ) : ℂ) *
        ∫ θ in (-Real.pi)..Real.pi,
          (1 - (r n : ℂ) * Complex.exp (Complex.I * θ)) ^ (k n + d n) *
            ((r n : ℂ) * Complex.exp (Complex.I * θ)) ^ (-(k n : ℤ)) *
            Complex.exp ((x n : ℂ) * (r n : ℂ) * Complex.exp (Complex.I * θ)) := by
      dsimp only [F]
      rw [MeasureTheory.integral_indicator measurableSet_Ioc,
        ← intervalIntegral.integral_of_le (by nlinarith [Real.pi_pos, mul_pos hsig hz0]),
        intervalIntegral.integral_div]
      have hcomp := intervalIntegral.integral_comp_mul_left
        (f := fun θ : ℝ ↦
          (1 - (r n : ℂ) * Complex.exp (Complex.I * θ)) ^ (k n + d n) *
            ((r n : ℂ) * Complex.exp (Complex.I * θ)) ^ (-(k n : ℤ)) *
            Complex.exp ((x n : ℂ) * (r n : ℂ) * Complex.exp (Complex.I * θ)))
        (a := -Real.pi * (σ * z₀)) (b := Real.pi * (σ * z₀)) (c := (σ * z₀)⁻¹)
        (inv_ne_zero (by positivity))
      simp only [inv_inv, Complex.real_smul] at hcomp
      have hlim1 : (σ * z₀)⁻¹ * (-Real.pi * (σ * z₀)) = -Real.pi := by
        field_simp [(by positivity : σ * z₀ ≠ 0)]
      have hlim2 : (σ * z₀)⁻¹ * (Real.pi * (σ * z₀)) = Real.pi := by
        field_simp [(by positivity : σ * z₀ ≠ 0)]
      rw [hlim1, hlim2] at hcomp
      have hsub_eq : ∫ t in (-Real.pi * (σ * z₀))..(Real.pi * (σ * z₀)),
          (1 - (r n : ℂ) * Complex.exp (Complex.I * ((t / (σ * z₀) : ℝ) : ℂ))) ^ (k n + d n) *
            ((r n : ℂ) * Complex.exp (Complex.I * ((t / (σ * z₀) : ℝ) : ℂ))) ^ (-(k n : ℤ)) *
            Complex.exp ((x n : ℂ) * (r n : ℂ) *
              Complex.exp (Complex.I * ((t / (σ * z₀) : ℝ) : ℂ))) =
          ((σ * z₀ : ℝ) : ℂ) * ∫ θ in (-Real.pi)..Real.pi,
            (1 - (r n : ℂ) * Complex.exp (Complex.I * θ)) ^ (k n + d n) *
              ((r n : ℂ) * Complex.exp (Complex.I * θ)) ^ (-(k n : ℤ)) *
              Complex.exp ((x n : ℂ) * (r n : ℂ) * Complex.exp (Complex.I * θ)) := by
        rw [← hcomp]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [div_eq_inv_mul]
      rw [hsub_eq]; push_cast; ring
    rw [hF_eq, mul_left_comm (1 / (2 * (Real.pi : ℂ))) ((σ * z₀ / P0 n : ℝ) : ℂ),
      ← ofReal_neg_one_pow_mul_laguerrePoly_eq_circle_integral (d n) (k n) (x n) hr_pos]
    have hreal : A n * B n * (σ * z₀ / P0 n) * ((-1 : ℝ) ^ (k n) * laguerrePoly (d n) (k n) (x n)) =
        (-1 : ℝ) ^ (k n) * (μ / σ) ^ (1 / 2 : ℝ) * laguerrePhi (d n) (k n) (x n) := by
      have hst := stirling_saddle_const_eq hkn (d n)
      dsimp only [A, B, P0]
      rw [← hst, laguerrePhi_def, Real.div_rpow hx_pos.le hmu.le]
      have hexp : Real.exp ((z₀ - 1 / 2) * (x n - μ)) * Real.exp ((z₀ - 1 / 2) * μ) /
          Real.exp (x n * z₀) = Real.exp (-x n / 2) := by
        rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
      have hmu_rpow : μ ^ ((d n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hmu _).ne'
      have hsz_ne : σ * z₀ ≠ 0 := by positivity
      have h1z_ne : (1 - z₀) ^ (k n + d n) ≠ 0 := (pow_pos h1z0 _).ne'
      have hz_ne : z₀ ^ (-(k n : ℤ)) ≠ 0 := (zpow_pos hz0 _).ne'
      have hexp_ne : Real.exp (x n * z₀) ≠ 0 := (Real.exp_pos _).ne'
      calc (μ / σ) ^ (1 / 2 : ℝ) *
            Real.sqrt (((k n).factorial : ℝ) / ((k n + d n).factorial : ℝ)) *
            μ ^ ((d n : ℝ) / 2) * Real.exp ((z₀ - 1 / 2) * μ) *
            (1 - z₀) ^ (k n + d n) * z₀ ^ (-(k n : ℤ)) * (σ * z₀)⁻¹ *
            ((x n) ^ ((d n : ℝ) / 2) / μ ^ ((d n : ℝ) / 2) *
              Real.exp ((z₀ - 1 / 2) * (x n - μ))) *
            (σ * z₀ / ((1 - z₀) ^ (k n + d n) * z₀ ^ (-(k n : ℤ)) * Real.exp (x n * z₀))) *
            ((-1 : ℝ) ^ (k n) * laguerrePoly (d n) (k n) (x n))
          = (-1 : ℝ) ^ (k n) * (μ / σ) ^ (1 / 2 : ℝ) *
            (Real.sqrt (((k n).factorial : ℝ) / ((k n + d n).factorial : ℝ)) *
              (x n) ^ ((d n : ℝ) / 2) *
              (Real.exp ((z₀ - 1 / 2) * (x n - μ)) * Real.exp ((z₀ - 1 / 2) * μ) /
                Real.exp (x n * z₀)) * laguerrePoly (d n) (k n) (x n)) := by
            field_simp [hmu_rpow, hsz_ne, h1z_ne, hz_ne, hexp_ne]
        _ = _ := by rw [hexp]
    rw [← hreal]; push_cast; ring
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hC_lim
  rw [Complex.ofReal_re] at hre
  refine hre.congr fun n ↦ ?_
  dsimp only [Function.comp_apply, x]
  exact Complex.ofReal_re _


end ProbabilityTheory
