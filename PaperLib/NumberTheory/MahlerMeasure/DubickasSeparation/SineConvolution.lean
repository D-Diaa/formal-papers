/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.Complex.MaxModulus
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Fejér Convolution Weights and Unit-Disk Logarithmic Bounds

This module proves the trigonometric and complex-analytic weight bounds used in Dubickas's
separation theorem for algebraic numbers near `1`, unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.Real.fejer_convolution_cos_identity` and
  `PaperLib.Real.neg_half_sum_sq_le_convolution_cos`: Fejér cosine identity and lower bound for
  real convolution weights.
* `PaperLib.Complex.sum_convolution_log_norm_one_sub_pow_le`: unit-disk logarithmic bound for
  nonnegative integer convolution weights.
* `PaperLib.Real.sum_sin_sq_pi_div_succ`, `PaperLib.Real.sum_sin_pi_div_succ`,
  `PaperLib.Real.sum_abs_sub_mul_sin_pi_div_succ`,
  `PaperLib.Real.quantized_sine_convolution_identities`, and
  `PaperLib.Real.quantized_sine_convolution_bounds`: exact trigonometric identities and quantitative
  bounds for quantized sine convolution weights.

## References

* A. Dubickas, *On algebraic numbers of small measure*,
  Lithuanian Mathematical Journal **35** (1995), 333–342.
-/

open scoped Real BigOperators

public section

/-! ### Section 1: Fejér cosine bound -/

namespace PaperLib.Real

/-- **Fejér cosine identity for convolution weights**:
$\frac{1}{2}\sum_{j=0}^N a_j^2 + \sum_{k=1}^N \Bigl(\sum_{j=0}^{N-k} a_j a_{j+k}\Bigr)\cos(k\phi) =
\frac{1}{2}\left\|\sum_{j=0}^N a_j e^{i j \phi}\right\|^2$. -/
theorem fejer_convolution_cos_identity (N : ℕ) (a : ℕ → ℝ) (φ : ℝ) :
    (∑ j ∈ Finset.range (N + 1), a j ^ 2) / 2 +
        ∑ k ∈ Finset.Icc 1 N, (∑ j ∈ Finset.range (N + 1 - k), a j * a (j + k)) *
          Real.cos ((k : ℝ) * φ) =
      ‖∑ j ∈ Finset.range (N + 1),
        (a j : ℂ) * Complex.exp ((j : ℂ) * (φ : ℂ) * Complex.I)‖ ^ 2 / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    set S : ℂ := ∑ j ∈ Finset.range (N + 1),
      (a j : ℂ) * Complex.exp ((j : ℂ) * (φ : ℂ) * Complex.I)
    set term : ℂ :=
      (a (N + 1) : ℂ) * Complex.exp (((N + 1 : ℕ) : ℂ) * (φ : ℂ) * Complex.I)
    have hnorm_succ : ‖S + term‖ ^ 2 =
        ‖S‖ ^ 2 + a (N + 1) ^ 2 +
          2 * ∑ j ∈ Finset.range (N + 1),
            a j * a (N + 1) * Real.cos (((N + 1 - j : ℕ) : ℝ) * φ) := by
      have hsq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := fun z ↦
        (Complex.mul_conj' z).symm
      have hterm_norm : ‖term‖ ^ 2 = a (N + 1) ^ 2 := by
        simp only [term, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hcexp : ‖Complex.exp (((N + 1 : ℕ) : ℂ) * (φ : ℂ) * Complex.I)‖ = 1 := by
          have harg : (((N + 1 : ℕ) : ℂ) * (φ : ℂ) * Complex.I) =
              ((((N + 1 : ℕ) : ℝ) * φ : ℝ) : ℂ) * Complex.I := by
            push_cast
            ring
          rw [harg]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [hcexp, mul_one, sq_abs]
      have hcross : ((S * starRingEnd ℂ term).re) =
          ∑ j ∈ Finset.range (N + 1),
            a j * a (N + 1) * Real.cos (((N + 1 - j : ℕ) : ℝ) * φ) := by
        rw [Finset.sum_mul, Complex.re_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ N + 1 := (Finset.mem_range.mp hj).le
        have hconj_term : starRingEnd ℂ term =
            (a (N + 1) : ℂ) * Complex.exp (-(((N + 1 : ℕ) : ℂ) * (φ : ℂ) * Complex.I)) := by
          simp only [term, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
          congr 2
          simp [Complex.conj_I]
        rw [hconj_term]
        have hexp_mul :
            (a j : ℂ) * Complex.exp ((j : ℂ) * (φ : ℂ) * Complex.I) *
              ((a (N + 1) : ℂ) *
                Complex.exp (-(((N + 1 : ℕ) : ℂ) * (φ : ℂ) * Complex.I))) =
            ((a j * a (N + 1) : ℝ) : ℂ) *
              Complex.exp (-((((N + 1 - j : ℕ) : ℝ) * φ : ℝ) : ℂ) * Complex.I) := by
          have hsub : ((j : ℂ) * (φ : ℂ) * Complex.I) +
                (-(((N + 1 : ℕ) : ℂ) * (φ : ℂ) * Complex.I)) =
              -((((N + 1 - j : ℕ) : ℝ) * φ : ℝ) : ℂ) * Complex.I := by
            push_cast [Nat.cast_sub hj_le]
            ring
          calc (a j : ℂ) * Complex.exp ((j : ℂ) * (φ : ℂ) * Complex.I) *
                ((a (N + 1) : ℂ) *
                  Complex.exp (-(((N + 1 : ℕ) : ℂ) * (φ : ℂ) * Complex.I)))
              = ((a j * a (N + 1) : ℝ) : ℂ) *
                  (Complex.exp ((j : ℂ) * (φ : ℂ) * Complex.I) *
                    Complex.exp (-(((N + 1 : ℕ) : ℂ) * (φ : ℂ) * Complex.I))) := by
                push_cast; ring
            _ = ((a j * a (N + 1) : ℝ) : ℂ) *
                  Complex.exp (((j : ℂ) * (φ : ℂ) * Complex.I) +
                    (-(((N + 1 : ℕ) : ℂ) * (φ : ℂ) * Complex.I))) := by
                rw [← Complex.exp_add]
            _ = _ := by rw [hsub]
        rw [hexp_mul]
        simp [Complex.exp_re]
      have hre : ‖S + term‖ ^ 2 = ‖S‖ ^ 2 + ‖term‖ ^ 2 + 2 * (S * starRingEnd ℂ term).re := by
        have hC : ((‖S + term‖ : ℂ) ^ 2) =
            ((‖S‖ : ℂ) ^ 2 + (‖term‖ : ℂ) ^ 2) +
              (S * starRingEnd ℂ term + starRingEnd ℂ S * term) := by
          rw [hsq (S + term), hsq S, hsq term, map_add]
          ring
        have hconj_pair : (S * starRingEnd ℂ term + starRingEnd ℂ S * term).re =
            2 * (S * starRingEnd ℂ term).re := by
          have h2 : starRingEnd ℂ S * term = starRingEnd ℂ (S * starRingEnd ℂ term) := by
            simp [map_mul]
          rw [h2, Complex.add_re, Complex.conj_re]
          ring
        have hre_C := congrArg Complex.re hC
        simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.add_re,
          hconj_pair] at hre_C
        exact hre_C
      rw [hre, hterm_norm, hcross]
    have hsplit_range :
        ∑ k ∈ Finset.Icc 1 (N + 1), (∑ j ∈ Finset.range (N + 2 - k), a j * a (j + k)) *
          Real.cos ((k : ℝ) * φ) =
        ∑ k ∈ Finset.Icc 1 N, (∑ j ∈ Finset.range (N + 1 - k), a j * a (j + k)) *
          Real.cos ((k : ℝ) * φ) +
        ∑ j ∈ Finset.range (N + 1), a j * a (N + 1) * Real.cos (((N + 1 - j : ℕ) : ℝ) * φ) := by
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hsum_inner : ∀ k ∈ Finset.Icc 1 N,
          ∑ j ∈ Finset.range (N + 2 - k), a j * a (j + k) =
            ∑ j ∈ Finset.range (N + 1 - k), a j * a (j + k) + a (N + 1 - k) * a (N + 1) := by
        intro k hk
        have hk_le : k ≤ N := (Finset.mem_Icc.mp hk).2
        have hsub : N + 2 - k = N + 1 - k + 1 := by omega
        have hadd : N + 1 - k + k = N + 1 := by omega
        rw [hsub, Finset.sum_range_succ, hadd]
      have htop : (∑ j ∈ Finset.range (N + 2 - (N + 1)), a j * a (j + (N + 1))) *
          Real.cos (((N + 1 : ℕ) : ℝ) * φ) =
          a 0 * a (N + 1) * Real.cos (((N + 1 : ℕ) : ℝ) * φ) := by
        simp [show N + 2 - (N + 1) = 1 by omega]
      rw [htop]
      have hcongr : ∑ k ∈ Finset.Icc 1 N,
          (∑ j ∈ Finset.range (N + 2 - k), a j * a (j + k)) * Real.cos ((k : ℝ) * φ) =
          ∑ k ∈ Finset.Icc 1 N,
            (∑ j ∈ Finset.range (N + 1 - k), a j * a (j + k)) * Real.cos ((k : ℝ) * φ) +
          ∑ k ∈ Finset.Icc 1 N, a (N + 1 - k) * a (N + 1) * Real.cos ((k : ℝ) * φ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [hsum_inner k hk]
        ring
      rw [hcongr]
      have hbij : ∑ j ∈ Finset.range (N + 1),
            a j * a (N + 1) * Real.cos (((N + 1 - j : ℕ) : ℝ) * φ) =
          a 0 * a (N + 1) * Real.cos (((N + 1 : ℕ) : ℝ) * φ) +
            ∑ k ∈ Finset.Icc 1 N, a (N + 1 - k) * a (N + 1) * Real.cos ((k : ℝ) * φ) := by
        rw [Finset.sum_range_succ']
        have hswap : ∑ x ∈ Finset.range N,
            a (x + 1) * a (N + 1) * Real.cos (((N + 1 - (x + 1) : ℕ) : ℝ) * φ) =
            ∑ k ∈ Finset.Icc 1 N, a (N + 1 - k) * a (N + 1) * Real.cos ((k : ℝ) * φ) := by
          refine Finset.sum_bij (fun x _ ↦ N - x) ?_ ?_ ?_ ?_
          · intro x hx
            have hxlt : x < N := Finset.mem_range.mp hx
            simp only [Finset.mem_Icc]
            omega
          · intro x₁ hx₁ x₂ hx₂ heq
            have hx1 : x₁ < N := Finset.mem_range.mp hx₁
            have hx2 : x₂ < N := Finset.mem_range.mp hx₂
            omega
          · intro k hk
            obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
            refine ⟨N - k, Finset.mem_range.mpr (by omega), by omega⟩
          · intro x hx
            have hxlt : x < N := Finset.mem_range.mp hx
            have h1 : N + 1 - (x + 1) = N - x := by omega
            have h2 : N + 1 - (N - x) = x + 1 := by omega
            rw [h1, h2]
        rw [hswap]
        simp [add_comm]
      rw [hbij]
      ring
    have hsq_sum : ∑ j ∈ Finset.range (N + 1 + 1), a j ^ 2 =
        ∑ j ∈ Finset.range (N + 1), a j ^ 2 + a (N + 1) ^ 2 := Finset.sum_range_succ _ _
    have hS_sum : ∑ j ∈ Finset.range (N + 1 + 1),
        (a j : ℂ) * Complex.exp ((j : ℂ) * (φ : ℂ) * Complex.I) = S + term :=
      Finset.sum_range_succ _ _
    have hIcc_eq : ∀ k, N + 1 + 1 - k = N + 2 - k := fun _ ↦ rfl
    rw [hsq_sum, hS_sum]
    simp_rw [hIcc_eq]
    rw [hsplit_range, hnorm_succ]
    linarith [ih]

/-- **Cosine lower bound for convolution weights**:
$\sum_{k=1}^N \Bigl(\sum_{j=0}^{N-k} a_j a_{j+k}\Bigr)\cos(k\phi) \ge
-\frac{1}{2}\sum_{j=0}^N a_j^2$. -/
theorem neg_half_sum_sq_le_convolution_cos (N : ℕ) (a : ℕ → ℝ) (φ : ℝ) :
    -(∑ j ∈ Finset.range (N + 1), a j ^ 2) / 2 ≤
      ∑ k ∈ Finset.Icc 1 N, (∑ j ∈ Finset.range (N + 1 - k), a j * a (j + k)) *
        Real.cos ((k : ℝ) * φ) := by
  have hid := fejer_convolution_cos_identity N a φ
  have hnonneg : 0 ≤ ‖∑ j ∈ Finset.range (N + 1),
      (a j : ℂ) * Complex.exp ((j : ℂ) * (φ : ℂ) * Complex.I)‖ ^ 2 / 2 := by positivity
  linarith

end PaperLib.Real

/-! ### Section 2: Unit-disk logarithmic bound -/

namespace PaperLib.Complex

private lemma exp_neg_tsum_pow_div_eq_one_sub {z : ℂ} (hz : ‖z‖ < 1) :
    Complex.exp (-∑' m : ℕ, z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) = 1 - z := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := fun n ↦
    ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (if n = 0 then 0 else ((n : ℂ)⁻¹))
  have hp_bound : ∀ r : NNReal, r < 1 → (↑r : ENNReal) ≤ p.radius := by
    intro r hr
    refine p.le_radius_of_bound 1 fun n ↦ ?_
    have hp_norm : ‖p n‖ ≤ 1 := by
      rw [ContinuousMultilinearMap.norm_mkPiRing]
      split_ifs with hn
      · simp
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        rw [norm_inv, Complex.norm_natCast]
        exact inv_le_one_of_one_le₀ hn1
    have hr_pow : (r : ℝ) ^ n ≤ 1 := pow_le_one₀ r.coe_nonneg hr.le
    calc ‖p n‖ * (r : ℝ) ^ n ≤ 1 * 1 := mul_le_mul hp_norm hr_pow (by positivity) zero_le_one
      _ = 1 := mul_one 1
  have hrad : (1 : ENNReal) ≤ p.radius := by
    refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
    rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hr with ⟨q, hq_lt, hq_le⟩
    have hq1 : q < 1 := by exact_mod_cast hq_le
    exact le_trans hq_lt.le (hp_bound q hq1)
  have hrad_pos : 0 < p.radius := lt_of_lt_of_le zero_lt_one hrad
  have hfps : HasFPowerSeriesOnBall p.sum p 0 p.radius := p.hasFPowerSeriesOnBall hrad_pos
  have han : AnalyticOnNhd ℂ p.sum (Metric.ball (0 : ℂ) 1) := by
    refine hfps.analyticOnNhd.mono ?_
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [Metric.mem_eball, edist_zero_right]
    exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hw) hrad
  have hf_an : AnalyticOnNhd ℂ (fun w ↦ Complex.exp (-p.sum w)) (Metric.ball (0 : ℂ) 1) :=
    fun w hw ↦ (han w hw).neg.cexp
  have hg_an : AnalyticOnNhd ℂ (fun w : ℂ ↦ 1 - w) (Metric.ball (0 : ℂ) 1) :=
    analyticOnNhd_const.sub analyticOnNhd_id
  have hp_sum_eq : ∀ w : ℂ, ‖w‖ < 1 →
      p.sum w = ∑' m : ℕ, w ^ (m + 1) / ((m + 1 : ℕ) : ℂ) := by
    intro w hw
    have hw_eb : w ∈ Metric.eball (0 : ℂ) p.radius := by
      rw [Metric.mem_eball, edist_zero_right]
      exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hw) hrad
    have hhas : HasSum (fun n ↦ (p n) fun _ ↦ w) (p.sum w) := by
      simpa using hfps.hasSum hw_eb
    have hsumm : Summable (fun n : ℕ ↦ (p n) fun _ ↦ w) := hhas.summable
    have hsum_eq := hhas.tsum_eq.symm
    rw [hsum_eq, hsumm.tsum_eq_zero_add]
    have h0 : (p 0) (fun _ ↦ w) = 0 := by simp [p]
    rw [h0, zero_add]
    refine tsum_congr fun m ↦ ?_
    simp [p, ContinuousMultilinearMap.mkPiRing_apply, div_eq_mul_inv, mul_comm]
  have hfreq : ∃ᶠ w in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ,
      Complex.exp (-p.sum w) = 1 - w := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    obtain ⟨V, hV_open, h0V, hVU⟩ := hU
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hδ_pos one_pos)
    set x : ℝ := 1 / ((n : ℝ) + 1)
    have hx_pos : 0 < x := by positivity
    have hx_lt1 : x < 1 := lt_of_lt_of_le hn (min_le_right _ _)
    have hx_ltδ : x < δ := lt_of_lt_of_le hn (min_le_left _ _)
    have hx_ne : (x : ℂ) ≠ 0 := by exact_mod_cast hx_pos.ne'
    have hx_memV : (x : ℂ) ∈ V :=
      hδ_sub (by simpa [Metric.mem_ball, dist_zero_right, abs_of_pos hx_pos] using hx_ltδ)
    have hx_memU : (x : ℂ) ∈ U := hVU ⟨hx_memV, hx_ne⟩
    refine ⟨(x : ℂ), hx_memU, ?_⟩
    have hx_norm : ‖(x : ℂ)‖ < 1 := by simpa [abs_of_pos hx_pos] using hx_lt1
    rw [hp_sum_eq (x : ℂ) hx_norm]
    have hreal : HasSum (fun m : ℕ ↦ x ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) (-Real.log (1 - x)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_pos hx_pos]; exact hx_lt1)
    have hcomp := Complex.ofRealCLM.hasSum hreal
    have htsum : (∑' m : ℕ, (x : ℂ) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) =
        ((-Real.log (1 - x) : ℝ) : ℂ) := by
      calc (∑' m : ℕ, (x : ℂ) ^ (m + 1) / ((m + 1 : ℕ) : ℂ))
          = ∑' m : ℕ, Complex.ofRealCLM (x ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) := by
              refine tsum_congr fun m ↦ ?_
              simp [Complex.ofRealCLM_apply]
        _ = Complex.ofRealCLM (-Real.log (1 - x)) := hcomp.tsum_eq
        _ = ((-Real.log (1 - x) : ℝ) : ℂ) := rfl
    rw [htsum, Complex.ofReal_neg, neg_neg, ← Complex.ofReal_exp,
      Real.exp_log (sub_pos.mpr hx_lt1)]
    simp
  have heqOn := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hf_an hg_an
    (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one) hfreq
  have heq := heqOn (Metric.mem_ball.mpr (by simpa [dist_zero_right] using hz))
  dsimp only at heq
  rwa [hp_sum_eq z hz] at heq

private lemma log_norm_one_sub_mul_exp_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (φ : ℝ) :
    Real.log ‖1 - (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ =
      -∑' m : ℕ, r ^ (m + 1) / ((m + 1 : ℕ) : ℝ) * Real.cos (((m + 1 : ℕ) : ℝ) * φ) := by
  set z : ℂ := (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  have hz_norm : ‖z‖ = r := by
    simp [z, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr0]
  have hz_lt : ‖z‖ < 1 := by rwa [hz_norm]
  have hid := exp_neg_tsum_pow_div_eq_one_sub hz_lt
  have hnorm : ‖1 - z‖ = Real.exp (-(∑' m : ℕ, z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)).re) := by
    rw [← hid, Complex.norm_exp, Complex.neg_re]
  have hlog : Real.log ‖1 - z‖ = -(∑' m : ℕ, z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)).re := by
    rw [hnorm, Real.log_exp]
  have hsumm : Summable (fun m : ℕ ↦ z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) := by
    refine Summable.of_norm_bounded (g := fun m : ℕ ↦ r ^ (m + 1))
      (summable_geometric_of_lt_one hr0 hr1 |>.comp_injective Nat.succ_injective) fun m ↦ ?_
    rw [norm_div, norm_pow, hz_norm, Complex.norm_natCast]
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    exact div_le_self (pow_nonneg hr0 _) hm1
  have hre : (∑' m : ℕ, z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)).re =
      ∑' m : ℕ, (z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)).re := by
    simpa [Complex.reCLM_apply] using (Complex.reCLM.map_tsum hsumm)
  rw [hlog, hre]
  congr 1
  refine tsum_congr fun m ↦ ?_
  have hz_pow : z ^ (m + 1) / ((m + 1 : ℕ) : ℂ) =
      ((r ^ (m + 1) / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
        Complex.exp ((((m + 1 : ℕ) : ℝ) * φ : ℝ) * Complex.I) := by
    simp only [z, mul_pow, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  rw [hz_pow, Complex.re_ofReal_mul]
  simp [Complex.exp_re]

private lemma circle_log_one_sub_exp_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (φ : ℝ)
    (hφ_ne : Complex.exp ((φ : ℂ) * Complex.I) ≠ 1) :
    Real.log ‖1 - Complex.exp ((φ : ℂ) * Complex.I)‖ ≤
      Real.log (1 / r) / 2 -
        ∑' m : ℕ, r ^ (m + 1) / ((m + 1 : ℕ) : ℝ) * Real.cos (((m + 1 : ℕ) : ℝ) * φ) := by
  have hsq_id : ‖1 - (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ ^ 2 =
      (1 - r) ^ 2 + r * ‖1 - Complex.exp ((φ : ℂ) * Complex.I)‖ ^ 2 := by
    have hid : ∀ z : ℂ, ‖1 - z‖ ^ 2 = 1 - 2 * z.re + ‖z‖ ^ 2 := fun z ↦ by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
      ring
    have h1 := hid ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
    have h2 := hid (Complex.exp ((φ : ℂ) * Complex.I))
    have hnorm_e : ‖Complex.exp ((φ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
    have hnorm_re : ‖(r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ = r := by
      rw [norm_mul, hnorm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have hre1 : ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)).re = r * Real.cos φ := by
      simp [Complex.exp_re]
    have hre2 : (Complex.exp ((φ : ℂ) * Complex.I)).re = Real.cos φ := by
      simp [Complex.exp_re]
    rw [h1, h2, hnorm_e, hnorm_re, hre1, hre2]
    ring
  have hnorm_sq_ge : r * ‖1 - Complex.exp ((φ : ℂ) * Complex.I)‖ ^ 2 ≤
      ‖1 - (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ ^ 2 := by
    rw [hsq_id]
    linarith [sq_nonneg (1 - r)]
  have hpos1 : 0 < ‖1 - Complex.exp ((φ : ℂ) * Complex.I)‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hφ_ne))
  have hpos2 : 0 < r * ‖1 - Complex.exp ((φ : ℂ) * Complex.I)‖ ^ 2 := by positivity
  have hlog := Real.log_le_log hpos2 hnorm_sq_ge
  rw [Real.log_mul hr0.ne' (pow_ne_zero 2 hpos1.ne'), Real.log_pow, Real.log_pow] at hlog
  have hlog_inv : Real.log (1 / r) = -Real.log r := by
    rw [Real.log_div one_ne_zero hr0.ne', Real.log_one, zero_sub]
  have hcircle : Real.log ‖1 - Complex.exp ((φ : ℂ) * Complex.I)‖ ≤
      Real.log (1 / r) / 2 + Real.log ‖1 - (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ := by
    rw [hlog_inv]
    norm_num at hlog
    linarith
  linarith [hcircle, log_norm_one_sub_mul_exp_eq hr0.le hr1 φ]

/-- **Unit-disk logarithmic bound for integer convolution weights**:
for $N \ge 2$, nonnegative integers $a_0, \dots, a_N$, convolution weights
$c_k = \sum_{j=0}^{N-k} a_j a_{j+k}$ with $S = \sum_{k=1}^N c_k \ge 1$, and any $w \in \mathbb{C}$
with $|w| \le 1$ and $w^k \ne 1$ whenever $c_k > 0$,
$$\sum_{k=1}^N c_k \log |1 - w^k| \le \frac{c_0}{2} \log N + \frac{S}{2(N - 1)}.$$
-/
theorem sum_convolution_log_norm_one_sub_pow_le {N : ℕ} (hN : 2 ≤ N) (a : ℕ → ℕ)
    (_hS : 1 ≤ ∑ k ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range (N + 1 - k), a j * a (j + k))
    {w : ℂ} (hw : ‖w‖ ≤ 1)
    (hw_ne : ∀ k ∈ Finset.Icc 1 N,
      0 < (∑ j ∈ Finset.range (N + 1 - k), a j * a (j + k)) → w ^ k ≠ 1) :
    ∑ k ∈ Finset.Icc 1 N,
        ((∑ j ∈ Finset.range (N + 1 - k), a j * a (j + k) : ℕ) : ℝ) *
          Real.log ‖1 - w ^ k‖ ≤
      ((∑ j ∈ Finset.range (N + 1), a j ^ 2 : ℕ) : ℝ) / 2 * Real.log (N : ℝ) +
        ((∑ k ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range (N + 1 - k), a j * a (j + k) : ℕ) : ℝ) /
          (2 * ((N : ℝ) - 1)) := by
  let c : ℕ → ℕ := fun k ↦ ∑ j ∈ Finset.range (N + 1 - k), a j * a (j + k)
  let c0 : ℕ := ∑ j ∈ Finset.range (N + 1), a j ^ 2
  let S : ℕ := ∑ k ∈ Finset.Icc 1 N, c k
  let F : ℂ → ℂ := fun z ↦ ∏ k ∈ Finset.Icc 1 N, (1 - z ^ k) ^ c k
  have hF_cont : Continuous F := by simp only [F]; fun_prop
  have hF_diff : Differentiable ℂ F := by simp only [F]; fun_prop
  obtain ⟨ζ₀, hζ₀_fr, hζ₀_max⟩ :=
    Complex.exists_mem_frontier_isMaxOn_norm_of_isCompact (isCompact_closedBall (0 : ℂ) 1)
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hF_cont.continuousOn hF_diff.differentiableOn
  have hζ₀_sphere : ζ₀ ∈ Metric.sphere (0 : ℂ) 1 := by
    rwa [frontier_closedBall' (0 : ℂ) 1] at hζ₀_fr
  have hζ₀_norm : ‖ζ₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ₀_sphere
  set θ₀ : ℝ := ζ₀.arg
  have hζ₀_eq : Complex.exp ((θ₀ : ℂ) * Complex.I) = ζ₀ := by
    simpa [hζ₀_norm] using Complex.norm_mul_exp_arg_mul_I ζ₀
  have hF_zero : F 0 = 1 := by
    simp only [F]
    refine Finset.prod_eq_one fun k hk ↦ ?_
    have hk_ne : k ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1
    simp [zero_pow hk_ne]
  have hF_ζ₀_ge_one : (1 : ℝ) ≤ ‖F ζ₀‖ := by
    have h0 := hζ₀_max (Metric.mem_closedBall_self zero_le_one)
    simpa [Function.comp, hF_zero] using h0
  have hζ₀_ne : ∀ k ∈ Finset.Icc 1 N, 0 < c k → ζ₀ ^ k ≠ 1 := by
    intro k hk hck hpow
    have hFk : (1 - ζ₀ ^ k) ^ c k = 0 := by simp [hpow, hck.ne']
    have hF0 : F ζ₀ = 0 := Finset.prod_eq_zero hk hFk
    rw [hF0, norm_zero] at hF_ζ₀_ge_one
    linarith
  have hw_mem : w ∈ Metric.closedBall (0 : ℂ) 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hw
  have hFw_le : ‖F w‖ ≤ ‖F ζ₀‖ := hζ₀_max hw_mem
  have hFw_pos : 0 < ‖F w‖ := by
    simp only [F, norm_prod, norm_pow]
    refine Finset.prod_pos fun k hk ↦ ?_
    by_cases hck : c k = 0
    · simp [hck]
    · have hwk := hw_ne k hk (Nat.pos_of_ne_zero hck)
      have hpos : 0 < ‖1 - w ^ k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hwk))
      positivity
  have hlog_F_le :
      (∑ k ∈ Finset.Icc 1 N, (c k : ℝ) * Real.log ‖1 - w ^ k‖) ≤
        ∑ k ∈ Finset.Icc 1 N, (c k : ℝ) * Real.log ‖1 - ζ₀ ^ k‖ := by
    have hlog_le := Real.log_le_log hFw_pos hFw_le
    have hlog_Fw : Real.log ‖F w‖ = ∑ k ∈ Finset.Icc 1 N, (c k : ℝ) * Real.log ‖1 - w ^ k‖ := by
      simp only [F, norm_prod, norm_pow]
      rw [Real.log_prod fun k hk ↦ ?_]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        by_cases hck : c k = 0
        · simp [hck]
        · rw [Real.log_pow]
      · by_cases hck : c k = 0
        · simp [hck]
        · have hwk := hw_ne k hk (Nat.pos_of_ne_zero hck)
          exact pow_ne_zero _ (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hwk))).ne'
    have hlog_Fζ : Real.log ‖F ζ₀‖ = ∑ k ∈ Finset.Icc 1 N, (c k : ℝ) * Real.log ‖1 - ζ₀ ^ k‖ := by
      simp only [F, norm_prod, norm_pow]
      rw [Real.log_prod fun k hk ↦ ?_]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        by_cases hck : c k = 0
        · simp [hck]
        · rw [Real.log_pow]
      · by_cases hck : c k = 0
        · simp [hck]
        · have hζk := hζ₀_ne k hk (Nat.pos_of_ne_zero hck)
          exact pow_ne_zero _ (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hζk))).ne'
    rwa [← hlog_Fw, ← hlog_Fζ]
  set r : ℝ := 1 - 1 / (N : ℝ)
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hr_pos : 0 < r := by
    simp only [r, sub_pos]
    rw [div_lt_one (by linarith)]
    linarith
  have hr_lt1 : r < 1 := by
    simp only [r, sub_lt_self_iff]
    positivity
  have hterm_bound : ∀ k ∈ Finset.Icc 1 N, 0 < c k →
      (c k : ℝ) * Real.log ‖1 - ζ₀ ^ k‖ ≤
        (c k : ℝ) * (Real.log (1 / r) / 2) -
          (c k : ℝ) * ∑' m : ℕ, r ^ (m + 1) / ((m + 1 : ℕ) : ℝ) *
            Real.cos (((m + 1 : ℕ) : ℝ) * ((k : ℝ) * θ₀)) := by
    intro k hk hck
    have hζk_eq : ζ₀ ^ k = Complex.exp ((((k : ℝ) * θ₀ : ℝ) : ℂ) * Complex.I) := by
      rw [← hζ₀_eq, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hne : Complex.exp ((((k : ℝ) * θ₀ : ℝ) : ℂ) * Complex.I) ≠ 1 := by
      rw [← hζk_eq]
      exact hζ₀_ne k hk hck
    have h3 := circle_log_one_sub_exp_le hr_pos hr_lt1 ((k : ℝ) * θ₀) hne
    rw [← hζk_eq] at h3
    have hck_nonneg : (0 : ℝ) ≤ (c k : ℝ) := by positivity
    nlinarith
  have hsumm_term : ∀ k ∈ Finset.Icc 1 N,
      Summable (fun m : ℕ ↦ (c k : ℝ) * (r ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) *
        Real.cos (((m + 1 : ℕ) : ℝ) * ((k : ℝ) * θ₀))) := by
    intro k _
    refine Summable.of_norm_bounded (g := fun m : ℕ ↦ (c k : ℝ) * r ^ (m + 1))
      ((summable_geometric_of_lt_one hr_pos.le hr_lt1 |>.comp_injective Nat.succ_injective).mul_left
        (c k : ℝ)) fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
      abs_div, abs_of_nonneg (pow_nonneg hr_pos.le _), abs_of_nonneg (by positivity)]
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    calc (c k : ℝ) * (r ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) *
          |Real.cos (((m + 1 : ℕ) : ℝ) * ((k : ℝ) * θ₀))|
        ≤ (c k : ℝ) * r ^ (m + 1) * 1 := by
          gcongr
          · exact div_le_self (pow_nonneg hr_pos.le _) hm1
          · exact Real.abs_cos_le_one _
      _ = (c k : ℝ) * r ^ (m + 1) := mul_one _
  have hsum_ζ_le : ∑ k ∈ Finset.Icc 1 N, (c k : ℝ) * Real.log ‖1 - ζ₀ ^ k‖ ≤
      (S : ℝ) * (Real.log (1 / r) / 2) -
        ∑' m : ℕ, (r ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) *
          ∑ k ∈ Finset.Icc 1 N, (c k : ℝ) * Real.cos ((k : ℝ) * (((m + 1 : ℕ) : ℝ) * θ₀)) := by
    have h1 : ∑ k ∈ Finset.Icc 1 N, (c k : ℝ) * Real.log ‖1 - ζ₀ ^ k‖ ≤
        ∑ k ∈ Finset.Icc 1 N, ((c k : ℝ) * (Real.log (1 / r) / 2) -
          ∑' m : ℕ, (c k : ℝ) * (r ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) *
            Real.cos (((m + 1 : ℕ) : ℝ) * ((k : ℝ) * θ₀))) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      by_cases hck : c k = 0
      · simp [hck]
      · have hle := hterm_bound k hk (Nat.pos_of_ne_zero hck)
        have hmul_sum : (c k : ℝ) * ∑' m : ℕ, r ^ (m + 1) / ((m + 1 : ℕ) : ℝ) *
              Real.cos (((m + 1 : ℕ) : ℝ) * ((k : ℝ) * θ₀)) =
            ∑' m : ℕ, (c k : ℝ) * (r ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) *
              Real.cos (((m + 1 : ℕ) : ℝ) * ((k : ℝ) * θ₀)) := by
          rw [← tsum_mul_left]
          refine tsum_congr fun m ↦ by ring
        linarith
    have hswap :
        ∑ k ∈ Finset.Icc 1 N, ∑' m : ℕ, (c k : ℝ) * (r ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) *
          Real.cos (((m + 1 : ℕ) : ℝ) * ((k : ℝ) * θ₀)) =
        ∑' m : ℕ, (r ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) *
          ∑ k ∈ Finset.Icc 1 N, (c k : ℝ) * Real.cos ((k : ℝ) * (((m + 1 : ℕ) : ℝ) * θ₀)) := by
      rw [(Summable.tsum_finsetSum hsumm_term).symm]
      refine tsum_congr fun m ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show (((m + 1 : ℕ) : ℝ) * ((k : ℝ) * θ₀)) =
        (k : ℝ) * (((m + 1 : ℕ) : ℝ) * θ₀) by ring]
      ring
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hswap] at h1
    have hS_cast : (∑ k ∈ Finset.Icc 1 N, (c k : ℝ)) = (S : ℝ) := by simp [S]
    rwa [hS_cast] at h1
  have hreal_sum : HasSum (fun m : ℕ ↦ r ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) (-Real.log (1 - r)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_pos hr_pos]; exact hr_lt1)
  have hsumm_r : Summable (fun m : ℕ ↦ r ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) := hreal_sum.summable
  have hcos_lower :
      ∑' m : ℕ, (r ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) * (-(c0 : ℝ) / 2) ≤
      ∑' m : ℕ, (r ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) *
        ∑ k ∈ Finset.Icc 1 N, (c k : ℝ) * Real.cos ((k : ℝ) * (((m + 1 : ℕ) : ℝ) * θ₀)) := by
    have hsumm_lhs : Summable (fun m : ℕ ↦
        (r ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) * (-(c0 : ℝ) / 2)) := hsumm_r.mul_right _
    have hsumm_rhs : Summable (fun m : ℕ ↦
        (r ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) *
          ∑ k ∈ Finset.Icc 1 N, (c k : ℝ) * Real.cos ((k : ℝ) * (((m + 1 : ℕ) : ℝ) * θ₀))) := by
      refine Summable.of_norm_bounded
        (g := fun m : ℕ ↦ (r ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) * (S : ℝ))
        (hsumm_r.mul_right _) fun m ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      gcongr
      calc |∑ k ∈ Finset.Icc 1 N, (c k : ℝ) * Real.cos ((k : ℝ) * (((m + 1 : ℕ) : ℝ) * θ₀))|
          ≤ ∑ k ∈ Finset.Icc 1 N,
              |(c k : ℝ) * Real.cos ((k : ℝ) * (((m + 1 : ℕ) : ℝ) * θ₀))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 N, (c k : ℝ) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
        _ = (S : ℝ) := by simp [S]
    refine Summable.tsum_le_tsum (fun m ↦ ?_) hsumm_lhs hsumm_rhs
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hfej := PaperLib.Real.neg_half_sum_sq_le_convolution_cos N (fun j ↦ (a j : ℝ))
      (((m + 1 : ℕ) : ℝ) * θ₀)
    have hc0_eq : (∑ j ∈ Finset.range (N + 1), (a j : ℝ) ^ 2) = (c0 : ℝ) := by
      simp [c0]
    have hck_eq : ∑ k ∈ Finset.Icc 1 N,
        (∑ j ∈ Finset.range (N + 1 - k), (a j : ℝ) * (a (j + k) : ℝ)) *
          Real.cos ((k : ℝ) * (((m + 1 : ℕ) : ℝ) * θ₀)) =
        ∑ k ∈ Finset.Icc 1 N, (c k : ℝ) * Real.cos ((k : ℝ) * (((m + 1 : ℕ) : ℝ) * θ₀)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [c]
    linarith [hfej, hc0_eq, hck_eq]
  have htsum_log :
      ∑' m : ℕ, (r ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) * (-(c0 : ℝ) / 2) =
        -((c0 : ℝ) / 2 * Real.log (N : ℝ)) := by
    have h1_sub_r : 1 - r = 1 / (N : ℝ) := by simp [r]
    have hlog_eq : -Real.log (1 - r) = Real.log (N : ℝ) := by
      rw [h1_sub_r, Real.log_div one_ne_zero (by linarith)]
      simp
    rw [tsum_mul_right, hreal_sum.tsum_eq, hlog_eq]
    ring
  have hlog_inv_r : Real.log (1 / r) ≤ 1 / ((N : ℝ) - 1) := by
    have h1_r_eq : 1 / r = 1 + 1 / ((N : ℝ) - 1) := by
      simp only [r]
      field_simp [show (N : ℝ) ≠ 0 by linarith, show (N : ℝ) - 1 ≠ 0 by linarith]
      ring
    rw [h1_r_eq]
    have hN1_pos : 0 < (N : ℝ) - 1 := by linarith
    have hpos : 0 < 1 + 1 / ((N : ℝ) - 1) := by positivity
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hS_nonneg : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
  have hstep1 : ∑ k ∈ Finset.Icc 1 N, (c k : ℝ) * Real.log ‖1 - w ^ k‖ ≤
      (S : ℝ) * (Real.log (1 / r) / 2) -
        ∑' m : ℕ, (r ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) * (-(c0 : ℝ) / 2) :=
    le_trans hlog_F_le (le_trans hsum_ζ_le (sub_le_sub_left hcos_lower _))
  have hstep2 : (S : ℝ) * (Real.log (1 / r) / 2) ≤ (S : ℝ) / (2 * ((N : ℝ) - 1)) := by
    calc (S : ℝ) * (Real.log (1 / r) / 2)
        ≤ (S : ℝ) * ((1 / ((N : ℝ) - 1)) / 2) := by gcongr
      _ = (S : ℝ) / (2 * ((N : ℝ) - 1)) := by
          field_simp [show (N : ℝ) - 1 ≠ 0 by linarith]
  rw [htsum_log] at hstep1
  change ∑ k ∈ Finset.Icc 1 N, (c k : ℝ) * Real.log ‖1 - w ^ k‖ ≤
    (c0 : ℝ) / 2 * Real.log (N : ℝ) + (S : ℝ) / (2 * ((N : ℝ) - 1))
  linarith [hstep1, hstep2]

end PaperLib.Complex

/-! ### Section 3: Trigonometric identities and quantized sine convolution bounds -/

namespace PaperLib.Real

/-- Exact sum of squared sines: $\sum_{j=0}^N \sin^2\bigl(\frac{j\pi}{N+1}\bigr) = \frac{N+1}{2}$
for $N \ge 1$. -/
theorem sum_sin_sq_pi_div_succ {N : ℕ} (hN : 1 ≤ N) :
    ∑ j ∈ Finset.range (N + 1), Real.sin ((j : ℝ) * (Real.pi / (N + 1))) ^ 2 =
      ((N : ℝ) + 1) / 2 := by
  set α : ℝ := Real.pi / ((N : ℝ) + 1)
  have h1 : ∀ j : ℕ, Real.sin ((j : ℝ) * α) ^ 2 =
      1 / 2 - (Complex.exp (2 * α * Complex.I) ^ j).re / 2 := fun j ↦ by
    rw [Real.sin_sq_eq_half_sub, ← Complex.exp_nat_mul]
    have hre : (Complex.exp ((j : ℕ) * (2 * α * Complex.I))).re = Real.cos (2 * ((j : ℝ) * α)) := by
      have harg : ((j : ℕ) : ℂ) * (2 * (α : ℂ) * Complex.I) =
          (((2 * ((j : ℝ) * α) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [harg]
      simp [Complex.exp_re]
    rw [hre]
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.sum_div, ← Complex.re_sum]
  set ζ : ℂ := Complex.exp (2 * (α : ℂ) * Complex.I)
  have hζ_pow : ζ ^ (N + 1) = 1 := by
    rw [← Complex.exp_nat_mul]
    have harg : ((N + 1 : ℕ) : ℂ) * (2 * (α : ℂ) * Complex.I) =
        2 * (Real.pi : ℂ) * Complex.I := by
      simp only [α]
      push_cast
      field_simp [show (N : ℝ) + 1 ≠ 0 by positivity]
    rw [harg]
    exact Complex.exp_two_pi_mul_I
  have hζ_ne : ζ ≠ 1 := by
    intro h1'
    have him := congrArg Complex.im h1'
    have hα_pos : 0 < 2 * α := by positivity
    have hα_lt : 2 * α ≤ Real.pi := by
      simp only [α]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have hN1 : (2 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hN
      nlinarith [Real.pi_pos]
    have hsin0 : Real.sin (2 * α) = 0 := by
      simpa [ζ, Complex.exp_im] using him
    have hsin_ne : Real.sin (2 * α) ≠ 0 := by
      rcases eq_or_lt_of_le hα_lt with heq | hlt
      · exfalso
        have hre := congrArg Complex.re h1'
        have hcos : Real.cos (2 * α) = -1 := by rw [heq, Real.cos_pi]
        have hre_ζ : ζ.re = -1 := by simpa [ζ, Complex.exp_re] using hcos
        rw [hre_ζ] at hre
        norm_num at hre
      · exact (Real.sin_pos_of_pos_of_lt_pi hα_pos hlt).ne'
    exact hsin_ne hsin0
  have hgeom : ∑ j ∈ Finset.range (N + 1), ζ ^ j = 0 := by
    have h := mul_geom_sum ζ (N + 1)
    rw [hζ_pow, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hζ_ne)
  rw [hgeom]
  simp only [Complex.zero_re, zero_div, sub_zero]
  push_cast
  ring

/-- Exact sum of sines:
$\sum_{j=0}^N \sin\bigl(\frac{j\pi}{N+1}\bigr) = \frac{\cos(\alpha/2)}{\sin(\alpha/2)}$ where
$\alpha = \frac{\pi}{N+1}$. -/
theorem sum_sin_pi_div_succ {N : ℕ} (hN : 1 ≤ N) :
    ∑ j ∈ Finset.range (N + 1), Real.sin ((j : ℝ) * (Real.pi / (N + 1))) =
      Real.cos (Real.pi / (2 * ((N : ℝ) + 1))) / Real.sin (Real.pi / (2 * ((N : ℝ) + 1))) := by
  set α : ℝ := Real.pi / ((N : ℝ) + 1)
  have hα_half_pos : 0 < α / 2 := by positivity
  have hα_half_lt : α / 2 < Real.pi := by
    have hN1 : (2 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hN
    simp only [α]
    rw [div_div, div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi hα_half_pos hα_half_lt
  have htele : ∀ j : ℕ, 2 * Real.sin (α / 2) * Real.sin ((j : ℝ) * α) =
      Real.cos (((j : ℝ) - 1 / 2) * α) - Real.cos ((((j + 1 : ℕ) : ℝ) - 1 / 2) * α) :=
    fun j ↦ by
      have hsub := Real.cos_sub ((j : ℝ) * α) (α / 2)
      have hadd := Real.cos_add ((j : ℝ) * α) (α / 2)
      have h1 : ((j : ℝ) - 1 / 2) * α = (j : ℝ) * α - α / 2 := by ring
      have h2 : (((j + 1 : ℕ) : ℝ) - 1 / 2) * α = (j : ℝ) * α + α / 2 := by push_cast; ring
      rw [h1, h2, hsub, hadd]
      ring
  have hsum : 2 * Real.sin (α / 2) * ∑ j ∈ Finset.range (N + 1), Real.sin ((j : ℝ) * α) =
      2 * Real.cos (α / 2) := by
    rw [Finset.mul_sum]
    simp_rw [htele]
    have hdiff := Finset.sum_range_sub' (fun j ↦ Real.cos (((j : ℝ) - 1 / 2) * α)) (N + 1)
    rw [hdiff]
    have hleft : ((0 : ℝ) - 1 / 2) * α = -(α / 2) := by ring
    have hright : (((N + 1 : ℕ) : ℝ) - 1 / 2) * α = Real.pi - α / 2 := by
      simp only [α]
      push_cast
      field_simp [show (N : ℝ) + 1 ≠ 0 by positivity]
    simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] at hleft hright ⊢
    rw [hleft, hright, Real.cos_neg, Real.cos_pi_sub]
    ring
  have hα_half_eq : α / 2 = Real.pi / (2 * ((N : ℝ) + 1)) := by
    simp only [α]
    rw [div_div, mul_comm ((N : ℝ) + 1) 2]
  rw [← hα_half_eq, eq_div_iff hsin_pos.ne']
  linarith [hsum]

/-- Exact weighted distance sum of sines:
$\frac{1}{2}\sum_{i=0}^N \sum_{j=0}^N |i - j|\sin(i\alpha)\sin(j\alpha) =
\frac{(N+1)\cos\alpha}{8\sin^2(\alpha/2)}$ where $\alpha = \frac{\pi}{N+1}$. -/
theorem sum_abs_sub_mul_sin_pi_div_succ {N : ℕ} (hN : 1 ≤ N) :
    (1 / 2 : ℝ) * ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        |(i : ℝ) - (j : ℝ)| * Real.sin ((i : ℝ) * (Real.pi / (N + 1))) *
          Real.sin ((j : ℝ) * (Real.pi / (N + 1))) =
      ((N : ℝ) + 1) * Real.cos (Real.pi / ((N : ℝ) + 1)) /
        (8 * Real.sin (Real.pi / (2 * ((N : ℝ) + 1))) ^ 2) := by
  set α : ℝ := Real.pi / ((N : ℝ) + 1)
  let f : ℕ → ℝ := fun j ↦ Real.sin ((j : ℝ) * α)
  have hf0 : f 0 = 0 := by simp [f]
  have hfN1 : f (N + 1) = 0 := by
    simp only [f, α]
    have hpi : ((N + 1 : ℕ) : ℝ) * (Real.pi / ((N : ℝ) + 1)) = Real.pi := by
      push_cast
      field_simp [show (N : ℝ) + 1 ≠ 0 by positivity]
    rw [hpi, Real.sin_pi]
  have hfN : f N = f 1 := by
    simp only [f, α]
    have hpi : (N : ℝ) * (Real.pi / ((N : ℝ) + 1)) = Real.pi - 1 * (Real.pi / ((N : ℝ) + 1)) := by
      field_simp [show (N : ℝ) + 1 ≠ 0 by positivity]
      ring
    rw [hpi, Real.sin_pi_sub]
    simp
  have hf_lap : ∀ j : ℕ, 1 ≤ j → f (j + 1) - 2 * f j + f (j - 1) =
      -4 * Real.sin (α / 2) ^ 2 * f j := fun j hj ↦ by
    have hj_eq : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := Nat.cast_pred hj
    simp only [f, Nat.cast_add, Nat.cast_one, hj_eq]
    have h1 : ((j : ℝ) + 1) * α = (j : ℝ) * α + α := by ring
    have h2 : ((j : ℝ) - 1) * α = (j : ℝ) * α - α := by ring
    have hcos : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
      have hc := Real.cos_two_mul (α / 2)
      rw [show 2 * (α / 2) = α by ring] at hc
      linarith [Real.cos_sq_add_sin_sq (α / 2)]
    rw [h1, h2, Real.sin_add, Real.sin_sub, hcos]
    ring
  have hrow : ∀ i ∈ Finset.Icc 1 N,
      -4 * Real.sin (α / 2) ^ 2 * ∑ j ∈ Finset.Icc 1 N, |(i : ℝ) - (j : ℝ)| * f j =
        2 * f i - ((N : ℝ) + 1) * f 1 := fun i hi ↦ by
    obtain ⟨hi1, hiN⟩ := Finset.mem_Icc.mp hi
    let g : ℕ → ℝ := fun j ↦ |(i : ℝ) - (j : ℝ)|
    have hsbp : ∑ j ∈ Finset.Icc 1 N, (f (j + 1) - 2 * f j + f (j - 1)) * g j =
        ∑ j ∈ Finset.Icc 1 N, f j * (g (j + 1) - 2 * g j + g (j - 1)) -
          f 1 * g 0 - f N * g (N + 1) := by
      have h1 : ∑ j ∈ Finset.Icc 1 N, f (j + 1) * g j =
          ∑ j ∈ Finset.Icc 1 N, f j * g (j - 1) - f 1 * g 0 := by
        have hshift : ∑ j ∈ Finset.Icc 1 N, f (j + 1) * g j =
            ∑ j ∈ Finset.Icc 2 (N + 1), f j * g (j - 1) := by
          refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
          · intro j₁ _ j₂ _ h; omega
          · intro j hj; simp only [Finset.mem_Icc] at hj
            exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j _; simp
        rw [hshift]
        have hIcc1 : Finset.Icc 1 (N + 1) = insert 1 (Finset.Icc 2 (N + 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hIcc2 : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hsum1 := Finset.sum_insert (s := Finset.Icc 2 (N + 1)) (a := 1)
          (f := fun j ↦ f j * g (j - 1)) (by simp)
        have hsum2 := Finset.sum_insert (s := Finset.Icc 1 N) (a := N + 1)
          (f := fun j ↦ f j * g (j - 1)) (by simp)
        rw [← hIcc1, hIcc2] at hsum1
        rw [hsum2, hfN1, zero_mul, zero_add] at hsum1
        linarith
      have h2 : ∑ j ∈ Finset.Icc 1 N, f (j - 1) * g j =
          ∑ j ∈ Finset.Icc 1 N, f j * g (j + 1) - f N * g (N + 1) := by
        have hshift : ∑ j ∈ Finset.Icc 1 N, f (j - 1) * g j =
            ∑ j ∈ Finset.Icc 0 (N - 1), f j * g (j + 1) := by
          refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
          · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
          · intro j hj; simp only [Finset.mem_Icc] at hj
            exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j hj; simp only [Finset.mem_Icc] at hj; rw [Nat.sub_add_cancel hj.1]
        rw [hshift]
        have hIcc1 : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hIcc2 : Finset.Icc 0 N = insert N (Finset.Icc 0 (N - 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hsum1 := Finset.sum_insert (s := Finset.Icc 1 N) (a := 0)
          (f := fun j ↦ f j * g (j + 1)) (by simp)
        have hsum2 := Finset.sum_insert (s := Finset.Icc 0 (N - 1)) (a := N)
          (f := fun j ↦ f j * g (j + 1)) (by simp; omega)
        rw [← hIcc1, hIcc2] at hsum1
        rw [hsum2, hf0, zero_mul, zero_add] at hsum1
        linarith
      simp only [sub_mul, add_mul, mul_add, mul_sub, Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
      have hmid : ∑ j ∈ Finset.Icc 1 N, 2 * f j * g j =
          ∑ j ∈ Finset.Icc 1 N, f j * (2 * g j) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      linarith [h1, h2, hmid]
    have hg_lap : ∀ j ∈ Finset.Icc 1 N,
        g (j + 1) - 2 * g j + g (j - 1) = if j = i then (2 : ℝ) else 0 := fun j hj ↦ by
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj_eq : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := Nat.cast_pred hj1
      simp only [g, Nat.cast_add, Nat.cast_one, hj_eq]
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · have h1 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hlt
        have h2 : (j : ℝ) ≤ (i : ℝ) := by linarith
        have h3 : (j : ℝ) - 1 ≤ (i : ℝ) := by linarith
        rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr h2),
          abs_of_nonneg (sub_nonneg.mpr h3), ite_eq_right (fun h ↦ (hlt.ne h).elim)]
        ring
      · simp only [↓reduceIte, sub_self, abs_zero]
        have h1 : |((j : ℝ) - ((j : ℝ) + 1))| = 1 := by
          rw [show (j : ℝ) - ((j : ℝ) + 1) = -1 by ring, abs_neg, abs_one]
        have h2 : |((j : ℝ) - ((j : ℝ) - 1))| = 1 := by
          rw [show (j : ℝ) - ((j : ℝ) - 1) = 1 by ring, abs_one]
        rw [h1, h2]
        ring
      · have h1 : (i : ℝ) ≤ (j : ℝ) - 1 := by
          have : i ≤ j - 1 := by omega
          have := (Nat.cast_le (α := ℝ)).mpr this
          rwa [hj_eq] at this
        have h2 : (i : ℝ) ≤ (j : ℝ) := by linarith
        have h3 : (i : ℝ) ≤ (j : ℝ) + 1 := by linarith
        rw [abs_of_nonpos (sub_nonpos.mpr h3), abs_of_nonpos (sub_nonpos.mpr h2),
          abs_of_nonpos (sub_nonpos.mpr h1), ite_eq_right (fun h ↦ (hgt.ne' h).elim)]
        ring
    have hlhs : ∑ j ∈ Finset.Icc 1 N, (f (j + 1) - 2 * f j + f (j - 1)) * g j =
        -4 * Real.sin (α / 2) ^ 2 * ∑ j ∈ Finset.Icc 1 N, |(i : ℝ) - (j : ℝ)| * f j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hf_lap j (Finset.mem_Icc.mp hj).1]
      simp only [g]
      ring
    have hrhs_sum : ∑ j ∈ Finset.Icc 1 N, f j * (g (j + 1) - 2 * g j + g (j - 1)) = 2 * f i := by
      calc ∑ j ∈ Finset.Icc 1 N, f j * (g (j + 1) - 2 * g j + g (j - 1))
          = ∑ j ∈ Finset.Icc 1 N, (if j = i then 2 * f i else 0) := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [hg_lap j hj]
              split_ifs with hji
              · subst hji; ring
              · ring
        _ = 2 * f i := by simp [hi]
    have hg0 : g 0 = (i : ℝ) := by simp [g]
    have hgN1 : g (N + 1) = (N : ℝ) + 1 - (i : ℝ) := by
      simp only [g, Nat.cast_add, Nat.cast_one]
      have hle : (i : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hiN.trans (Nat.le_succ N)
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      ring
    rw [hlhs, hrhs_sum, hg0, hgN1, hfN] at hsbp
    linarith [hsbp]
  have hsum_Icc : ∀ F : ℕ → ℝ, F 0 = 0 →
      ∑ j ∈ Finset.range (N + 1), F j = ∑ j ∈ Finset.Icc 1 N, F j := fun F hF0 ↦ by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N), hF0, zero_add]
    congr 1
  have hdouble :
      -4 * Real.sin (α / 2) ^ 2 *
        ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          |(i : ℝ) - (j : ℝ)| * f i * f j =
        ((N : ℝ) + 1) -
          ((N : ℝ) + 1) * (f 1 * (Real.cos (α / 2) / Real.sin (α / 2))) := by
    have hsplit :
        ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), |(i : ℝ) - (j : ℝ)| * f i * f j =
          ∑ i ∈ Finset.Icc 1 N, f i * ∑ j ∈ Finset.Icc 1 N, |(i : ℝ) - (j : ℝ)| * f j := by
      rw [hsum_Icc (fun i ↦ ∑ j ∈ Finset.range (N + 1), |(i : ℝ) - (j : ℝ)| * f i * f j)
        (by simp [hf0])]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsum_Icc (fun j ↦ |(i : ℝ) - (j : ℝ)| * f i * f j) (by simp [hf0]), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, Finset.mul_sum]
    have hcongr : ∑ i ∈ Finset.Icc 1 N,
          (-4 * Real.sin (α / 2) ^ 2) * (f i * ∑ j ∈ Finset.Icc 1 N, |(i : ℝ) - (j : ℝ)| * f j) =
        ∑ i ∈ Finset.Icc 1 N, (2 * (f i ^ 2) - ((N : ℝ) + 1) * f 1 * f i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_eq := hrow i hi
      calc (-4 * Real.sin (α / 2) ^ 2) *
              (f i * ∑ j ∈ Finset.Icc 1 N, |(i : ℝ) - (j : ℝ)| * f j)
          = f i * (-4 * Real.sin (α / 2) ^ 2 *
              ∑ j ∈ Finset.Icc 1 N, |(i : ℝ) - (j : ℝ)| * f j) := by
            ring
        _ = f i * (2 * f i - ((N : ℝ) + 1) * f 1) := by rw [hi_eq]
        _ = 2 * f i ^ 2 - ((N : ℝ) + 1) * f 1 * f i := by ring
    rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsq := sum_sin_sq_pi_div_succ hN
    have hlin := sum_sin_pi_div_succ hN
    have hf_sq : ∑ i ∈ Finset.Icc 1 N, f i ^ 2 = ((N : ℝ) + 1) / 2 := by
      rw [← hsum_Icc (fun i ↦ f i ^ 2) (by simp [hf0])]
      exact hsq
    have hf_lin : ∑ i ∈ Finset.Icc 1 N, f i = Real.cos (α / 2) / Real.sin (α / 2) := by
      rw [← hsum_Icc f hf0]
      simpa [α, div_div, mul_comm 2 ((N : ℝ) + 1)] using hlin
    rw [hf_sq, hf_lin]
    ring
  have hα_half_pos : 0 < α / 2 := by positivity
  have hα_half_lt : α / 2 < Real.pi := by
    have hN1 : (2 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hN
    simp only [α]
    rw [div_div, div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi hα_half_pos hα_half_lt
  have hf1_eq : f 1 * (Real.cos (α / 2) / Real.sin (α / 2)) = 2 * Real.cos (α / 2) ^ 2 := by
    have hs := Real.sin_two_mul (α / 2)
    rw [show 2 * (α / 2) = α by ring] at hs
    have hf1 : f 1 = Real.sin α := by simp [f]
    rw [hf1, hs]
    field_simp [hsin_pos.ne']
  have hcos_id : 2 * Real.cos (α / 2) ^ 2 - 1 = Real.cos α := by
    simpa [show 2 * (α / 2) = α by ring] using (Real.cos_two_mul (α / 2)).symm
  have hneg : 4 * Real.sin (α / 2) ^ 2 *
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        |(i : ℝ) - (j : ℝ)| * f i * f j =
      ((N : ℝ) + 1) * Real.cos α := by
    rw [hf1_eq] at hdouble
    calc 4 * Real.sin (α / 2) ^ 2 *
          ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
            |(i : ℝ) - (j : ℝ)| * f i * f j
        = -(-4 * Real.sin (α / 2) ^ 2 *
            ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
              |(i : ℝ) - (j : ℝ)| * f i * f j) := by ring
      _ = -(((N : ℝ) + 1) - ((N : ℝ) + 1) * (2 * Real.cos (α / 2) ^ 2)) := by
            rw [hdouble]
      _ = ((N : ℝ) + 1) * (2 * Real.cos (α / 2) ^ 2 - 1) := by ring
      _ = ((N : ℝ) + 1) * Real.cos α := by rw [hcos_id]
  have hα_half_eq : α / 2 = Real.pi / (2 * ((N : ℝ) + 1)) := by
    simp only [α]
    rw [div_div, mul_comm ((N : ℝ) + 1) 2]
  rw [← hα_half_eq]
  change (1 / 2 : ℝ) * ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
      |(i : ℝ) - (j : ℝ)| * f i * f j =
    ((N : ℝ) + 1) * Real.cos α / (8 * Real.sin (α / 2) ^ 2)
  rw [eq_div_iff (by positivity)]
  linarith [hneg]

private lemma sum_weighted_convolution_eq (N : ℕ) (a : ℕ → ℝ) :
    ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), |(i : ℝ) - (j : ℝ)| * a i * a j =
      2 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * ∑ j ∈ Finset.range (N + 1 - k), a j * a (j + k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit_lhs :
        ∑ i ∈ Finset.range (N + 2), ∑ j ∈ Finset.range (N + 2), |(i : ℝ) - (j : ℝ)| * a i * a j =
        ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), |(i : ℝ) - (j : ℝ)| * a i * a j +
          2 * ∑ j ∈ Finset.range (N + 1), ((N + 1 - j : ℕ) : ℝ) * a j * a (N + 1) := by
      rw [Finset.sum_range_succ]
      have hinner : ∑ i ∈ Finset.range (N + 1),
            ∑ j ∈ Finset.range (N + 2), |(i : ℝ) - (j : ℝ)| * a i * a j =
          ∑ i ∈ Finset.range (N + 1),
            (∑ j ∈ Finset.range (N + 1), |(i : ℝ) - (j : ℝ)| * a i * a j +
              |(i : ℝ) - ((N + 1 : ℕ) : ℝ)| * a i * a (N + 1)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_range_succ _ _
      rw [hinner, Finset.sum_add_distrib]
      have h1 : ∑ i ∈ Finset.range (N + 1),
          |(i : ℝ) - ((N + 1 : ℕ) : ℝ)| * a i * a (N + 1) =
          ∑ j ∈ Finset.range (N + 1), ((N + 1 - j : ℕ) : ℝ) * a j * a (N + 1) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ N + 1 := (Finset.mem_range.mp hj).le
        rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hj_le)), neg_sub]
        push_cast [Nat.cast_sub hj_le]
        rfl
      have h2 : ∑ j ∈ Finset.range (N + 2),
          |((N + 1 : ℕ) : ℝ) - (j : ℝ)| * a (N + 1) * a j =
          ∑ j ∈ Finset.range (N + 1), ((N + 1 - j : ℕ) : ℝ) * a j * a (N + 1) := by
        rw [Finset.sum_range_succ, sub_self, abs_zero, zero_mul, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ N + 1 := (Finset.mem_range.mp hj).le
        rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hj_le))]
        push_cast [Nat.cast_sub hj_le]
        ring
      rw [h1, h2]
      ring
    have hsplit_rhs :
        ∑ k ∈ Finset.Icc 1 (N + 1), (k : ℝ) * ∑ j ∈ Finset.range (N + 2 - k), a j * a (j + k) =
        ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * ∑ j ∈ Finset.range (N + 1 - k), a j * a (j + k) +
          ∑ j ∈ Finset.range (N + 1), ((N + 1 - j : ℕ) : ℝ) * a j * a (N + 1) := by
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hsum_inner : ∀ k ∈ Finset.Icc 1 N,
          ∑ j ∈ Finset.range (N + 2 - k), a j * a (j + k) =
            ∑ j ∈ Finset.range (N + 1 - k), a j * a (j + k) + a (N + 1 - k) * a (N + 1) := by
        intro k hk
        have hk_le : k ≤ N := (Finset.mem_Icc.mp hk).2
        have hsub : N + 2 - k = N + 1 - k + 1 := by omega
        have hadd : N + 1 - k + k = N + 1 := by omega
        rw [hsub, Finset.sum_range_succ, hadd]
      have htop : ((N + 1 : ℕ) : ℝ) *
            ∑ j ∈ Finset.range (N + 2 - (N + 1)), a j * a (j + (N + 1)) =
          ((N + 1 : ℕ) : ℝ) * a 0 * a (N + 1) := by
        simp [show N + 2 - (N + 1) = 1 by omega, mul_assoc]
      rw [htop]
      have hcongr : ∑ k ∈ Finset.Icc 1 N,
          (k : ℝ) * ∑ j ∈ Finset.range (N + 2 - k), a j * a (j + k) =
          ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * ∑ j ∈ Finset.range (N + 1 - k), a j * a (j + k) +
          ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * a (N + 1 - k) * a (N + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [hsum_inner k hk]
        ring
      rw [hcongr]
      have hbij : ∑ j ∈ Finset.range (N + 1), ((N + 1 - j : ℕ) : ℝ) * a j * a (N + 1) =
          ((N + 1 : ℕ) : ℝ) * a 0 * a (N + 1) +
            ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * a (N + 1 - k) * a (N + 1) := by
        rw [Finset.sum_range_succ']
        have hswap : ∑ x ∈ Finset.range N,
            ((N + 1 - (x + 1) : ℕ) : ℝ) * a (x + 1) * a (N + 1) =
            ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * a (N + 1 - k) * a (N + 1) := by
          refine Finset.sum_bij (fun x _ ↦ N - x) ?_ ?_ ?_ ?_
          · intro x hx; have := Finset.mem_range.mp hx; simp only [Finset.mem_Icc]; omega
          · intro x₁ hx₁ x₂ hx₂ heq
            have := Finset.mem_range.mp hx₁; have := Finset.mem_range.mp hx₂; omega
          · intro k hk; obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
            exact ⟨N - k, Finset.mem_range.mpr (by omega), by omega⟩
          · intro x hx
            have hxlt := Finset.mem_range.mp hx
            have h1 : N + 1 - (x + 1) = N - x := by omega
            have h2 : N + 1 - (N - x) = x + 1 := by omega
            rw [h1, h2]
        rw [hswap, Nat.sub_zero]
        ring
      rw [hbij]
      ring
    change ∑ i ∈ Finset.range (N + 2), ∑ j ∈ Finset.range (N + 2), |(i : ℝ) - (j : ℝ)| * a i * a j =
      2 * ∑ k ∈ Finset.Icc 1 (N + 1), (k : ℝ) * ∑ j ∈ Finset.range (N + 2 - k), a j * a (j + k)
    rw [hsplit_lhs, hsplit_rhs, ih]
    ring

/-- **Quantized sine convolution identities**: for $a_j = \lfloor N \sin(\frac{j\pi}{N+1}) \rfloor$,
$c_0 = \sum_{j=0}^N a_j^2$, $c_k = \sum_{j=0}^{N-k} a_j a_{j+k}$, $S = \sum_{k=1}^N c_k$, and
$T = \sum_{k=1}^N k c_k$, one has
$S = \frac{1}{2}\bigl((\sum_{j=0}^N a_j)^2 - c_0\bigr)$ and
$T = \frac{1}{2}\sum_{i=0}^N \sum_{j=0}^N |i - j| a_i a_j$. -/
theorem quantized_sine_convolution_identities (N : ℕ) (a : ℕ → ℕ) :
    let c0 : ℕ := ∑ j ∈ Finset.range (N + 1), a j ^ 2
    let c : ℕ → ℕ := fun k ↦ ∑ j ∈ Finset.range (N + 1 - k), a j * a (j + k)
    let S : ℕ := ∑ k ∈ Finset.Icc 1 N, c k
    let T : ℕ := ∑ k ∈ Finset.Icc 1 N, k * c k
    ((S : ℝ) = ((∑ j ∈ Finset.range (N + 1), (a j : ℝ)) ^ 2 - (c0 : ℝ)) / 2) ∧
      ((T : ℝ) = (1 / 2 : ℝ) * ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        |(i : ℝ) - (j : ℝ)| * (a i : ℝ) * (a j : ℝ)) := by
  intro c0 c S T
  constructor
  · have hfej := fejer_convolution_cos_identity N (fun j ↦ (a j : ℝ)) 0
    simp only [mul_zero, Real.cos_zero, mul_one, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
      sq_abs] at hfej
    have hc0_eq : ∑ j ∈ Finset.range (N + 1), (a j : ℝ) ^ 2 = (c0 : ℝ) := by simp [c0]
    have hS_eq : ∑ k ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range (N + 1 - k), (a j : ℝ) * (a (j + k) : ℝ) =
        (S : ℝ) := by simp [S, c]
    linarith [hfej, hc0_eq, hS_eq]
  · have hwt := sum_weighted_convolution_eq N (fun j ↦ (a j : ℝ))
    have hT_eq : ∑ k ∈ Finset.Icc 1 N,
        (k : ℝ) * ∑ j ∈ Finset.range (N + 1 - k), (a j : ℝ) * (a (j + k) : ℝ) = (T : ℝ) := by
      simp [T, c]
    linarith [hwt, hT_eq]

/-- **Quantitative bounds for quantized sine convolution weights**: for $N \ge 20$ and
$a_j = \lfloor N \sin(\frac{j\pi}{N+1}) \rfloor$, setting $c_0 = \sum_{j=0}^N a_j^2$,
$c_k = \sum_{j=0}^{N-k} a_j a_{j+k}$, $S = \sum_{k=1}^N c_k$, and $T = \sum_{k=1}^N k c_k$, we have
$0 < S$, $S \ge \frac{2 N^4}{\pi^2}\bigl(1 - \frac{7}{2 N}\bigr)$,
$\frac{c_0}{2 S} \le \frac{\pi^2}{8 N}\bigl(1 + \frac{6}{N}\bigr)$, and
$\frac{T}{S} \le \frac{N}{4}\bigl(1 + \frac{11}{N}\bigr)$. -/
theorem quantized_sine_convolution_bounds {N : ℕ} (hN : 20 ≤ N) :
    let α : ℝ := Real.pi / ((N : ℝ) + 1)
    let a : ℕ → ℕ := fun j ↦ Nat.floor ((N : ℝ) * Real.sin ((j : ℝ) * α))
    let c0 : ℕ := ∑ j ∈ Finset.range (N + 1), a j ^ 2
    let c : ℕ → ℕ := fun k ↦ ∑ j ∈ Finset.range (N + 1 - k), a j * a (j + k)
    let S : ℕ := ∑ k ∈ Finset.Icc 1 N, c k
    let T : ℕ := ∑ k ∈ Finset.Icc 1 N, k * c k
    0 < S ∧
      2 * (N : ℝ) ^ 4 / Real.pi ^ 2 * (1 - 7 / (2 * (N : ℝ))) ≤ (S : ℝ) ∧
      (c0 : ℝ) / (2 * (S : ℝ)) ≤ Real.pi ^ 2 / (8 * (N : ℝ)) * (1 + 6 / (N : ℝ)) ∧
      (T : ℝ) / (S : ℝ) ≤ (N : ℝ) / 4 * (1 + 11 / (N : ℝ)) := by
  intro α a c0 c S T
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ge20 : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpi_gt : 3.1415 < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hsin_nonneg : ∀ j ∈ Finset.range (N + 1), 0 ≤ Real.sin ((j : ℝ) * α) := by
    intro j hj
    have hj_le : (j : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (Finset.mem_range.mp hj).le
    have h1 : 0 ≤ (j : ℝ) * α := by positivity
    have h2 : (j : ℝ) * α ≤ Real.pi := by
      simp only [α]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    exact Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
  have ha_le : ∀ j ∈ Finset.range (N + 1), (a j : ℝ) ≤ (N : ℝ) * Real.sin ((j : ℝ) * α) := by
    intro j hj
    exact Nat.floor_le (mul_nonneg hN_pos.le (hsin_nonneg j hj))
  have ha_gt : ∀ j ∈ Finset.Icc 1 N, (N : ℝ) * Real.sin ((j : ℝ) * α) - 1 < (a j : ℝ) := by
    intro j _
    exact Nat.sub_one_lt_floor _
  have hc0_le : (c0 : ℝ) ≤ (N : ℝ) ^ 2 * ((N : ℝ) + 1) / 2 := by
    calc (c0 : ℝ) = ∑ j ∈ Finset.range (N + 1), (a j : ℝ) ^ 2 := by simp [c0]
      _ ≤ ∑ j ∈ Finset.range (N + 1), ((N : ℝ) * Real.sin ((j : ℝ) * α)) ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have h1 := ha_le j hj
          have h0 : (0 : ℝ) ≤ (a j : ℝ) := by positivity
          nlinarith
      _ = (N : ℝ) ^ 2 * ∑ j ∈ Finset.range (N + 1), Real.sin ((j : ℝ) * α) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (N : ℝ) ^ 2 * ((N : ℝ) + 1) / 2 := by
          rw [sum_sin_sq_pi_div_succ hN1]
          ring
  have hα_pos : 0 < α := by positivity
  have hα_half_pos : 0 < α / 2 := by positivity
  have hα_half_lt : α / 2 < Real.pi / 2 := by
    simp only [α]
    rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  have hsin_half_pos : 0 < Real.sin (α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hα_half_pos (by linarith [Real.pi_pos])
  have hsin_half_le : Real.sin (α / 2) ≤ α / 2 := Real.sin_le hα_half_pos.le
  have hcos_half_ge : 1 - α ^ 2 / 8 ≤ Real.cos (α / 2) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := α / 2)
    linarith
  have hα_lt1 : α < 1 := by
    simp only [α]
    rw [div_lt_one (by positivity)]
    linarith
  have hsum_a_gt : 2 * (N : ℝ) ^ 2 / Real.pi * (1 - 1 / (N : ℝ)) ≤
      ∑ j ∈ Finset.range (N + 1), (a j : ℝ) := by
    have hcot : (N : ℝ) * ((1 - α ^ 2 / 8) / (α / 2)) ≤
        (N : ℝ) * (Real.cos (α / 2) / Real.sin (α / 2)) := by
      have hnum_nonneg : 0 ≤ 1 - α ^ 2 / 8 := by nlinarith
      have hcos_nonneg : 0 ≤ Real.cos (α / 2) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith, hα_half_lt.le⟩
      have hdiv : (1 - α ^ 2 / 8) / (α / 2) ≤ Real.cos (α / 2) / Real.sin (α / 2) :=
        div_le_div₀ hcos_nonneg hcos_half_ge hsin_half_pos hsin_half_le
      exact mul_le_mul_of_nonneg_left hdiv hN_pos.le
    have hsum_sin : (N : ℝ) * (Real.cos (α / 2) / Real.sin (α / 2)) =
        (N : ℝ) * ∑ j ∈ Finset.range (N + 1), Real.sin ((j : ℝ) * α) := by
      have hlin := sum_sin_pi_div_succ hN1
      rw [show Real.pi / (2 * ((N : ℝ) + 1)) = α / 2 by
        simp only [α]; rw [div_div, mul_comm ((N : ℝ) + 1) 2]] at hlin
      rw [hlin]
    have ha0 : a 0 = 0 := by simp [a]
    have hsum_lower : (N : ℝ) * ∑ j ∈ Finset.range (N + 1), Real.sin ((j : ℝ) * α) - (N : ℝ) <
        ∑ j ∈ Finset.range (N + 1), (a j : ℝ) := by
      have hsplit1 : ∑ j ∈ Finset.range (N + 1), (a j : ℝ) =
          ∑ j ∈ Finset.Icc 1 N, (a j : ℝ) := by
        rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N), ha0, Nat.cast_zero, zero_add]
        congr 1
      have hsplit2 : ∑ j ∈ Finset.range (N + 1), Real.sin ((j : ℝ) * α) =
          ∑ j ∈ Finset.Icc 1 N, Real.sin ((j : ℝ) * α) := by
        rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N), Nat.cast_zero, zero_mul, Real.sin_zero,
          zero_add]
        congr 1
      rw [hsplit1, hsplit2, Finset.mul_sum]
      have hsub : ∑ j ∈ Finset.Icc 1 N, ((N : ℝ) * Real.sin ((j : ℝ) * α) - 1) =
          (∑ j ∈ Finset.Icc 1 N, (N : ℝ) * Real.sin ((j : ℝ) * α)) - (N : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
        simp
      rw [← hsub]
      exact Finset.sum_lt_sum (fun j hj ↦ (ha_gt j hj).le)
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩, ha_gt 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩)⟩
    have halg : 2 * (N : ℝ) ^ 2 / Real.pi * (1 - 1 / (N : ℝ)) ≤
        (N : ℝ) * ((1 - α ^ 2 / 8) / (α / 2)) - (N : ℝ) := by
      have hval : (N : ℝ) * ((1 - α ^ 2 / 8) / (α / 2)) - (N : ℝ) -
          2 * (N : ℝ) ^ 2 / Real.pi * (1 - 1 / (N : ℝ)) =
          (N : ℝ) * (2 / Real.pi * 2 - 1 - Real.pi ^ 2 / (4 * Real.pi * ((N : ℝ) + 1))) := by
        simp only [α]
        field_simp [hpi_gt.ne', hN_pos.ne', show (N : ℝ) + 1 ≠ 0 by positivity]
        ring
      have hrem : 0 ≤ 2 / Real.pi * 2 - 1 - Real.pi ^ 2 / (4 * Real.pi * ((N : ℝ) + 1)) := by
        rw [sub_nonneg]
        have hN21 : (21 : ℝ) ≤ (N : ℝ) + 1 := by linarith
        have hnum : Real.pi ^ 2 / (4 * Real.pi * ((N : ℝ) + 1)) ≤
            3.1416 ^ 2 / (4 * 3.1415 * 21) := by
          gcongr
        have hlow : 4 / 3.1416 - 1 ≤ 2 / Real.pi * 2 - 1 := by
          have : 2 / 3.1416 * 2 ≤ 2 / Real.pi * 2 := by gcongr
          linarith
        linarith
      nlinarith
    linarith [hcot, hsum_sin, hsum_lower, halg]
  have hid := quantized_sine_convolution_identities N a
  have hT_le_exact : (T : ℝ) ≤
      (N : ℝ) ^ 2 * ((N : ℝ) + 1) * Real.cos α / (8 * Real.sin (α / 2) ^ 2) := by
    have hsum_le : (1 / 2 : ℝ) * ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          |(i : ℝ) - (j : ℝ)| * (a i : ℝ) * (a j : ℝ) ≤
        (N : ℝ) ^ 2 * ((1 / 2 : ℝ) * ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          |(i : ℝ) - (j : ℝ)| * Real.sin ((i : ℝ) * α) * Real.sin ((j : ℝ) * α)) := by
      have hinner : ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
            |(i : ℝ) - (j : ℝ)| * (a i : ℝ) * (a j : ℝ) ≤
          (N : ℝ) ^ 2 * ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
            |(i : ℝ) - (j : ℝ)| * Real.sin ((i : ℝ) * α) * Real.sin ((j : ℝ) * α) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have h1 := ha_le i hi
        have h2 := ha_le j hj
        have hs1 := hsin_nonneg i hi
        have hs2 := hsin_nonneg j hj
        have habs : 0 ≤ |(i : ℝ) - (j : ℝ)| := abs_nonneg _
        calc |(i : ℝ) - (j : ℝ)| * (a i : ℝ) * (a j : ℝ)
            ≤ |(i : ℝ) - (j : ℝ)| * ((N : ℝ) * Real.sin ((i : ℝ) * α)) *
                ((N : ℝ) * Real.sin ((j : ℝ) * α)) := by gcongr
          _ = (N : ℝ) ^ 2 * (|(i : ℝ) - (j : ℝ)| * Real.sin ((i : ℝ) * α) *
                Real.sin ((j : ℝ) * α)) := by ring
      linarith
    have hsin_eq := sum_abs_sub_mul_sin_pi_div_succ hN1
    rw [show Real.pi / (2 * ((N : ℝ) + 1)) = α / 2 by
      simp only [α]; rw [div_div, mul_comm ((N : ℝ) + 1) 2]] at hsin_eq
    change (1 / 2 : ℝ) * ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        |(i : ℝ) - (j : ℝ)| * Real.sin ((i : ℝ) * α) * Real.sin ((j : ℝ) * α) =
      ((N : ℝ) + 1) * Real.cos α / (8 * Real.sin (α / 2) ^ 2) at hsin_eq
    rw [hsin_eq] at hsum_le
    linarith [hid.2, hsum_le, show (N : ℝ) ^ 2 * (((N : ℝ) + 1) * Real.cos α /
        (8 * Real.sin (α / 2) ^ 2)) =
      (N : ℝ) ^ 2 * ((N : ℝ) + 1) * Real.cos α / (8 * Real.sin (α / 2) ^ 2) by ring]
  have hid1 : (S : ℝ) = ((∑ j ∈ Finset.range (N + 1), (a j : ℝ)) ^ 2 - (c0 : ℝ)) / 2 := hid.1
  have hc0_nonneg : (0 : ℝ) ≤ (c0 : ℝ) := Nat.cast_nonneg c0
  have hS_nonneg : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
  have hT_nonneg : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  set c0R : ℝ := (c0 : ℝ)
  set SR : ℝ := (S : ℝ)
  set TR : ℝ := (T : ℝ)
  set sumA : ℝ := ∑ j ∈ Finset.range (N + 1), (a j : ℝ)
  have h1_sub_invN : 0 ≤ 1 - 1 / (N : ℝ) := by
    rw [sub_nonneg, div_le_one hN_pos]; linarith
  have hS_ge : 2 * (N : ℝ) ^ 4 / Real.pi ^ 2 * (1 - 7 / (2 * (N : ℝ))) ≤ SR := by
    have hsum_nonneg : 0 ≤ 2 * (N : ℝ) ^ 2 / Real.pi * (1 - 1 / (N : ℝ)) := by positivity
    have hsq_ge : (2 * (N : ℝ) ^ 2 / Real.pi * (1 - 1 / (N : ℝ))) ^ 2 ≤ sumA ^ 2 :=
      pow_le_pow_left₀ hsum_nonneg hsum_a_gt 2
    have hS_mid : ((2 * (N : ℝ) ^ 2 / Real.pi * (1 - 1 / (N : ℝ))) ^ 2 -
          (N : ℝ) ^ 2 * ((N : ℝ) + 1) / 2) / 2 ≤ SR := by
      linarith [hid1, hc0_le, hsq_ge]
    have hcomp : 2 * (N : ℝ) ^ 4 / Real.pi ^ 2 * (1 - 7 / (2 * (N : ℝ))) ≤
        ((2 * (N : ℝ) ^ 2 / Real.pi * (1 - 1 / (N : ℝ))) ^ 2 -
          (N : ℝ) ^ 2 * ((N : ℝ) + 1) / 2) / 2 := by
      have heq1 : ((2 * (N : ℝ) ^ 2 / Real.pi * (1 - 1 / (N : ℝ))) ^ 2 -
            (N : ℝ) ^ 2 * ((N : ℝ) + 1) / 2) / 2 -
          2 * (N : ℝ) ^ 4 / Real.pi ^ 2 * (1 - 7 / (2 * (N : ℝ))) =
          (N : ℝ) ^ 2 / (Real.pi ^ 2 * 4) *
            (12 * (N : ℝ) + 8 - Real.pi ^ 2 * ((N : ℝ) + 1)) := by
        field_simp [hpi_gt.ne', hN_pos.ne']
        ring
      have hpi_sq : Real.pi ^ 2 < 10 := by
        have h1 : Real.pi ^ 2 ≤ 3.1416 ^ 2 :=
          pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 2
        linarith
      have hpos2 : 0 ≤ 12 * (N : ℝ) + 8 - Real.pi ^ 2 * ((N : ℝ) + 1) := by
        clear * - hN_ge20 hpi_sq
        nlinarith
      have hfac : 0 ≤ (N : ℝ) ^ 2 / (Real.pi ^ 2 * 4) *
          (12 * (N : ℝ) + 8 - Real.pi ^ 2 * ((N : ℝ) + 1)) := by positivity
      linarith
    linarith
  have hS_pos_real : 0 < SR := by
    have hpar : 0 < 1 - 7 / (2 * (N : ℝ)) := by
      rw [sub_pos, div_lt_one (by linarith)]
      linarith
    have h1 : 0 < 2 * (N : ℝ) ^ 4 / Real.pi ^ 2 * (1 - 7 / (2 * (N : ℝ))) := by positivity
    linarith
  have hc0_bound : c0R / (2 * SR) ≤ Real.pi ^ 2 / (8 * (N : ℝ)) * (1 + 6 / (N : ℝ)) := by
    have hnum_nonneg : 0 ≤ (N : ℝ) ^ 2 * ((N : ℝ) + 1) / 2 := by positivity
    have hden_pos : 0 < 2 * (2 * (N : ℝ) ^ 4 / Real.pi ^ 2 * (1 - 7 / (2 * (N : ℝ)))) := by
      have hpar : 0 < 1 - 7 / (2 * (N : ℝ)) := by
        rw [sub_pos, div_lt_one (by linarith)]; linarith
      positivity
    have h1 : c0R / (2 * SR) ≤
        ((N : ℝ) ^ 2 * ((N : ℝ) + 1) / 2) /
          (2 * (2 * (N : ℝ) ^ 4 / Real.pi ^ 2 * (1 - 7 / (2 * (N : ℝ))))) :=
      div_le_div₀ hnum_nonneg hc0_le hden_pos (by linarith)
    have h2 : ((N : ℝ) ^ 2 * ((N : ℝ) + 1) / 2) /
          (2 * (2 * (N : ℝ) ^ 4 / Real.pi ^ 2 * (1 - 7 / (2 * (N : ℝ))))) ≤
        Real.pi ^ 2 / (8 * (N : ℝ)) * (1 + 6 / (N : ℝ)) := by
      rw [div_le_iff₀ hden_pos]
      have hdiff : Real.pi ^ 2 / (8 * (N : ℝ)) * (1 + 6 / (N : ℝ)) *
            (2 * (2 * (N : ℝ) ^ 4 / Real.pi ^ 2 * (1 - 7 / (2 * (N : ℝ))))) -
          (N : ℝ) ^ 2 * ((N : ℝ) + 1) / 2 =
          (N : ℝ) * (3 / 2 * (N : ℝ) - 21) / 2 := by
        field_simp [hpi_gt.ne', hN_pos.ne']
        ring
      have hpos3 : 0 ≤ (N : ℝ) * (3 / 2 * (N : ℝ) - 21) / 2 := by
        clear * - hN_ge20
        nlinarith
      linarith
    exact le_trans h1 h2
  have hT_bound : TR / SR ≤ (N : ℝ) / 4 * (1 + 11 / (N : ℝ)) := by
    have hsin_lb : α / 2 * (1 - 1 / (2 * (N : ℝ))) ≤ Real.sin (α / 2) := by
      have hcube := Real.sin_gt_sub_cube hα_half_pos
      have hdiff : α / 2 - (α / 2) ^ 3 / 6 - α / 2 * (1 - 1 / (2 * (N : ℝ))) =
          α / 2 * (1 / (2 * (N : ℝ)) - α ^ 2 / 24) := by ring
      have hrem : 0 ≤ 1 / (2 * (N : ℝ)) - α ^ 2 / 24 := by
        rw [sub_nonneg]
        simp only [α]
        rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hpi_sq : Real.pi ^ 2 ≤ 10 := by
          have h1 : Real.pi ^ 2 ≤ 3.1416 ^ 2 :=
            pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 2
          linarith
        have hN_sq : 10 * (2 * (N : ℝ)) ≤ 1 * (((N : ℝ) + 1) ^ 2 * 24) := by
          clear * - hN_ge20
          nlinarith
        exact le_trans (mul_le_mul_of_nonneg_right hpi_sq (by positivity)) hN_sq
      have hprod_nonneg : 0 ≤ α / 2 * (1 / (2 * (N : ℝ)) - α ^ 2 / 24) := by positivity
      linarith
    have hsin_lb_pos : 0 < α / 2 * (1 - 1 / (2 * (N : ℝ))) := by
      have hpar : 0 < 1 - 1 / (2 * (N : ℝ)) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
      positivity
    have hT_le_num : TR ≤
        (N : ℝ) ^ 2 * ((N : ℝ) + 1) / (8 * (α / 2 * (1 - 1 / (2 * (N : ℝ)))) ^ 2) := by
      have hcos_le1 : Real.cos α ≤ 1 := Real.cos_le_one α
      have hnum_le : (N : ℝ) ^ 2 * ((N : ℝ) + 1) * Real.cos α ≤ (N : ℝ) ^ 2 * ((N : ℝ) + 1) :=
        mul_le_of_le_one_right (by positivity) hcos_le1
      have hden_le : 8 * (α / 2 * (1 - 1 / (2 * (N : ℝ)))) ^ 2 ≤ 8 * Real.sin (α / 2) ^ 2 := by
        gcongr
      calc TR ≤ (N : ℝ) ^ 2 * ((N : ℝ) + 1) * Real.cos α / (8 * Real.sin (α / 2) ^ 2) :=
            hT_le_exact
        _ ≤ (N : ℝ) ^ 2 * ((N : ℝ) + 1) / (8 * Real.sin (α / 2) ^ 2) := by
            gcongr
        _ ≤ (N : ℝ) ^ 2 * ((N : ℝ) + 1) / (8 * (α / 2 * (1 - 1 / (2 * (N : ℝ)))) ^ 2) := by
            gcongr
    have hden_pos1 : 0 < 8 * (α / 2 * (1 - 1 / (2 * (N : ℝ)))) ^ 2 := by positivity
    have hden_pos2 : 0 < 2 * (N : ℝ) ^ 4 / Real.pi ^ 2 * (1 - 7 / (2 * (N : ℝ))) := by
      have hpar : 0 < 1 - 7 / (2 * (N : ℝ)) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
      positivity
    have hT_div : TR / SR ≤
        ((N : ℝ) ^ 2 * ((N : ℝ) + 1) / (8 * (α / 2 * (1 - 1 / (2 * (N : ℝ)))) ^ 2)) /
          (2 * (N : ℝ) ^ 4 / Real.pi ^ 2 * (1 - 7 / (2 * (N : ℝ)))) :=
      div_le_div₀ (by positivity) hT_le_num hden_pos2 hS_ge
    have hT_final : ((N : ℝ) ^ 2 * ((N : ℝ) + 1) / (8 * (α / 2 * (1 - 1 / (2 * (N : ℝ)))) ^ 2)) /
          (2 * (N : ℝ) ^ 4 / Real.pi ^ 2 * (1 - 7 / (2 * (N : ℝ)))) ≤
        (N : ℝ) / 4 * (1 + 11 / (N : ℝ)) := by
      have hsimp : ((N : ℝ) ^ 2 * ((N : ℝ) + 1) / (8 * (α / 2 * (1 - 1 / (2 * (N : ℝ)))) ^ 2)) /
            (2 * (N : ℝ) ^ 4 / Real.pi ^ 2 * (1 - 7 / (2 * (N : ℝ)))) =
          (N : ℝ) / 4 * (((1 + 1 / (N : ℝ)) ^ 3) /
            ((1 - 1 / (2 * (N : ℝ))) ^ 2 * (1 - 7 / (2 * (N : ℝ))))) := by
        simp only [α]
        field_simp [hpi_gt.ne', hN_pos.ne', show (N : ℝ) + 1 ≠ 0 by positivity,
          show 1 - 1 / (2 * (N : ℝ)) ≠ 0 by
            have hpar : 0 < 1 - 1 / (2 * (N : ℝ)) := by
              rw [sub_pos, div_lt_one (by linarith)]; linarith
            exact hpar.ne',
          show 1 - 7 / (2 * (N : ℝ)) ≠ 0 by
            have hpar : 0 < 1 - 7 / (2 * (N : ℝ)) := by
              rw [sub_pos, div_lt_one (by linarith)]; linarith
            exact hpar.ne']
        ring
      rw [hsimp]
      gcongr
      have hd1 : 0 < 1 - 1 / (2 * (N : ℝ)) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
      have hd2 : 0 < 1 - 7 / (2 * (N : ℝ)) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
      rw [div_le_iff₀ (by positivity)]
      have hpoly : (1 + 11 / (N : ℝ)) * ((1 - 1 / (2 * (N : ℝ))) ^ 2 * (1 - 7 / (2 * (N : ℝ)))) -
            (1 + 1 / (N : ℝ)) ^ 3 =
          (28 * (N : ℝ) ^ 3 - 390 * (N : ℝ) ^ 2 + 315 * (N : ℝ) - 77) / (8 * (N : ℝ) ^ 4) := by
        field_simp [hN_pos.ne']
        ring
      have hnum : 0 ≤ 28 * (N : ℝ) ^ 3 - 390 * (N : ℝ) ^ 2 + 315 * (N : ℝ) - 77 := by
        clear * - hN_ge20
        have hstep1 : 0 ≤ (28 * (N : ℝ) - 390) * (N : ℝ) ^ 2 := by nlinarith
        have hstep2 : 0 ≤ 315 * (N : ℝ) - 77 := by linarith
        linarith
      have hfrac : 0 ≤ (28 * (N : ℝ) ^ 3 - 390 * (N : ℝ) ^ 2 + 315 * (N : ℝ) - 77) /
          (8 * (N : ℝ) ^ 4) := by positivity
      linarith
    exact le_trans hT_div hT_final
  have hS_pos : 0 < S := by
    have : (0 : ℝ) < (S : ℝ) := hS_pos_real
    exact_mod_cast this
  exact ⟨hS_pos, hS_ge, hc0_bound, hT_bound⟩

end PaperLib.Real
