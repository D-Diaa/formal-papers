/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Vertical-Line Complex Gamma Ratio Asymptotics

This module establishes exact rational evaluations and quantitative vertical-line asymptotics for
ratios of the complex Euler Gamma function along vertical rays in the right half-plane, proved
under standard Lean axioms.

1. **Natural-number vertical shift reduction**: for every `k : ℕ` and nonzero `t : ℝ`,
   `Γ(i * t) / Γ(k + i * t) = (∏ j ∈ Finset.range k, (j + i * t))⁻¹`.
2. **Vertical-line Gamma ratio asymptotic**: for every real `a ≥ 0`, there exists `C > 0` such
   that for all `t ≥ 1`,
   `‖Γ(i * t) / Γ(a + i * t) - exp (-i * π * a / 2) * t ^ (-a)‖ ≤ C * t ^ (-(a + 1))`.
3. **Shifted rational-factor asymptotic**: for every real `a ≥ 0`, there exists `C > 0` such that
   for all `t ≥ 1`,
   `‖Γ(i * t) / (Γ(a + i * t) * (1 + i * t)) - exp (-i * π * (a + 1) / 2) * t ^ (-(a + 1))‖`
   is bounded by `C * t ^ (-(a + 2))`.

## Main results

* `PaperLib.Complex.gamma_mul_I_div_gamma_add_natCast`: exact reciprocal-Pochhammer evaluation of
  `Γ(i * t) / Γ(k + i * t)` for `k : ℕ` and `t ≠ 0`.
* `PaperLib.Complex.exists_norm_gamma_mul_I_div_gamma_add_sub_le`: uniform `O(t ^ (-(a + 1)))`
  asymptotic expansion for `Γ(i * t) / Γ(a + i * t)` along `t ≥ 1` (`0 ≤ a`).
* `PaperLib.Complex.exists_norm_gamma_mul_I_div_gamma_add_mul_sub_le`: uniform `O(t ^ (-(a + 2)))`
  asymptotic expansion for `Γ(i * t) / (Γ(a + i * t) * (1 + i * t))` along `t ≥ 1` (`0 ≤ a`).

## References

* F. Tricomi and A. Erdélyi, *The asymptotic expansion of a ratio of gamma functions*,
  Pacific J. Math. **1** (1951), no. 1, 133–142. DOI: `10.2140/pjm.1951.1.133`.
* W. G. C. Boyd, *Gamma function asymptotics by an extension of the method of steepest descents*,
  Proc. R. Soc. Lond. A **447** (1994), no. 1931, 609–630. DOI: `10.1098/rspa.1994.0158`.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, New York, 1996. DOI: `10.1002/9781118032572`.
* R. Wong, *Asymptotic Approximations of Integrals*, Classics in Applied Mathematics, Vol. 34,
  SIAM, Philadelphia, PA, 2001. DOI: `10.1137/1.9780898719260`.
-/

public section

open Set

namespace PaperLib.Complex

open _root_.Complex

private lemma gamma_add_mul_I_ne_zero {a t : ℝ} (ht : t ≠ 0) :
    Complex.Gamma ((a : ℂ) + Complex.I * t) ≠ 0 := by
  refine Complex.Gamma_ne_zero fun m hm ↦ ht ?_
  have him := congrArg Complex.im hm
  simpa using him

private lemma add_mul_I_mem_slitPlane {a t : ℝ} (ht : 0 < t) :
    (a : ℂ) + Complex.I * t ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inr (by simp [ht.ne']))

private lemma abs_arg_add_mul_I_le_pi_div_two {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    |((a : ℂ) + Complex.I * t).arg| ≤ Real.pi / 2 := by
  have hz : ((a : ℂ) + Complex.I * t).re = a := by simp
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have harg : (Complex.I * (t : ℂ)).arg = Real.pi / 2 := by
      rw [Complex.arg_mul_real ht, Complex.arg_I]
    rw [Complex.ofReal_zero, zero_add, harg, abs_of_pos Real.pi_div_two_pos]
  · exact (abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simpa [hz] using ha_pos))).le

private lemma log_I_mul_of_pos {t : ℝ} (ht : 0 < t) :
    Complex.log (Complex.I * t) = (Real.log t : ℂ) + (Real.pi / 2 : ℂ) * Complex.I := by
  have harg : (Complex.I * (t : ℂ)).arg = Real.pi / 2 := by
    rw [Complex.arg_mul_real ht, Complex.arg_I]
  apply Complex.ext
  · simp [Complex.log_re]
  · simp [Complex.log_im, harg]

private lemma exp_neg_I_pi_mul_div_two_mul_cpow {a t : ℝ} (ht : 0 < t) :
    Complex.exp (-Complex.I * Real.pi * (a : ℂ) / 2) * (t : ℂ) ^ (-(a : ℂ)) =
      Complex.exp (-(a : ℂ) * Complex.log (Complex.I * t)) := by
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [Complex.cpow_def_of_ne_zero ht_ne, ← Complex.ofReal_log ht.le, ← Complex.exp_add,
    log_I_mul_of_pos ht]
  congr 1
  ring

private lemma norm_exp_neg_I_pi_mul_div_two_mul_cpow (a : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖Complex.exp (-Complex.I * Real.pi * (a : ℂ) / 2) * (t : ℂ) ^ (-(a : ℂ))‖ =
      t ^ (-a) := by
  have hre : (-Complex.I * Real.pi * (a : ℂ) / 2).re = 0 := by
    simp [div_eq_mul_inv]
  rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos ht]
  simp

private lemma log_add_I_mul_eq {a t : ℝ} (ht : 0 < t) :
    Complex.log ((a : ℂ) + Complex.I * t) =
      Complex.log (Complex.I * t) + Complex.log (1 + (-Complex.I * ((a : ℂ) / t))) := by
  set w : ℂ := -Complex.I * ((a : ℂ) / t)
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hit_ne : Complex.I * t ≠ 0 := mul_ne_zero Complex.I_ne_zero ht_ne
  have h1w_re : (1 + w).re = 1 := by simp [w]
  have h1w_ne : 1 + w ≠ 0 := fun h ↦ by simp [h] at h1w_re
  have hfac : (a : ℂ) + Complex.I * t = (Complex.I * t) * (1 + w) := by
    simp only [w]
    calc
      (a : ℂ) + Complex.I * t = Complex.I * t + -(Complex.I ^ 2) * (a : ℂ) := by
        rw [Complex.I_sq]; ring
      _ = (Complex.I * t) * (1 + -Complex.I * ((a : ℂ) / t)) := by
        field_simp [ht_ne]
  have harg_it : (Complex.I * (t : ℂ)).arg = Real.pi / 2 := by
    rw [Complex.arg_mul_real ht, Complex.arg_I]
  have harg_1w : |(1 + w).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith))
  have hsum : (Complex.I * (t : ℂ)).arg + (1 + w).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    have hlt := abs_lt.mp harg_1w
    rw [harg_it]
    exact ⟨by linarith [Real.pi_pos], by linarith⟩
  rw [hfac, Complex.log_mul hit_ne h1w_ne hsum]

private lemma norm_stirling_tail_est {a t : ℝ} (ha : 0 ≤ a) (ht : 1 ≤ t) (hat : 2 * a ≤ t)
    (htK : 4 + a ^ 2 + (3 / 2) * max a (1 / 2) * a ≤ t) :
    ‖Complex.Gamma (Complex.I * t) / Complex.Gamma ((a : ℂ) + Complex.I * t) -
        Complex.exp (-Complex.I * Real.pi * (a : ℂ) / 2) * (t : ℂ) ^ (-(a : ℂ))‖ ≤
      (2 * (4 + a ^ 2 + (3 / 2) * max a (1 / 2) * a)) * t ^ (-(a + 1)) := by
  have ht_pos : 0 < t := lt_of_lt_of_le one_pos ht
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
  set z₁ : ℂ := Complex.I * t
  set z₂ : ℂ := (a : ℂ) + Complex.I * t
  set w : ℂ := -Complex.I * ((a : ℂ) / t)
  set K : ℝ := 4 + a ^ 2 + (3 / 2) * max a (1 / 2) * a
  have hz₁_ne : z₁ ≠ 0 := mul_ne_zero Complex.I_ne_zero ht_ne
  have hz₂_ne : z₂ ≠ 0 := fun h ↦ ht_pos.ne' (by simpa [z₂] using congrArg Complex.im h)
  have hz₁_slit : z₁ ∈ slitPlane := by
    simpa [z₁] using add_mul_I_mem_slitPlane (a := 0) ht_pos
  have hz₂_slit : z₂ ∈ slitPlane := add_mul_I_mem_slitPlane ht_pos
  have hz₁_arg : |z₁.arg| ≤ Real.pi - Real.pi / 2 := by
    have h := abs_arg_add_mul_I_le_pi_div_two (a := 0) le_rfl ht_pos
    rw [Complex.ofReal_zero, zero_add] at h
    exact h.trans (by linarith)
  have hz₂_arg : |z₂.arg| ≤ Real.pi - Real.pi / 2 := by
    have h := abs_arg_add_mul_I_le_pi_div_two ha ht_pos
    linarith
  have hz₁_norm : ‖z₁‖ = t := by
    simp [z₁, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
  have hz₂_norm : t ≤ ‖z₂‖ := by
    have h := Complex.abs_im_le_norm z₂
    simpa [z₂, abs_of_pos ht_pos] using h
  have hst₁ :
      ‖TauCeti.logGamma z₁ -
          ((z₁ - 1 / 2) * Complex.log z₁ - z₁ + (Real.log (2 * Real.pi) / 2 : ℝ))‖ ≤
        2 / t := by
    have h := TauCeti.norm_logGamma_sub_stirling_le (s := z₁) (δ := Real.pi / 2)
      Real.pi_div_two_pos (half_lt_self Real.pi_pos) hz₁_arg hz₁_ne
    rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul, hz₁_norm] at h
    exact h
  have hst₂ :
      ‖TauCeti.logGamma z₂ -
          ((z₂ - 1 / 2) * Complex.log z₂ - z₂ + (Real.log (2 * Real.pi) / 2 : ℝ))‖ ≤
        2 / t := by
    have h := TauCeti.norm_logGamma_sub_stirling_le (s := z₂) (δ := Real.pi / 2)
      Real.pi_div_two_pos (half_lt_self Real.pi_pos) hz₂_arg hz₂_ne
    rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at h
    exact h.trans (div_le_div_of_nonneg_left zero_le_two ht_pos hz₂_norm)
  have hw_norm : ‖w‖ = a / t := by
    simp [w, Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg ht_pos.le]
  have hw_half : ‖w‖ ≤ 1 / 2 := by
    rw [hw_norm, div_le_iff₀ ht_pos]
    linarith
  have hw_lt : ‖w‖ < 1 := lt_of_le_of_lt hw_half (by norm_num)
  have hlog_sub : ‖Complex.log (1 + w) - w‖ ≤ a ^ 2 / t ^ 2 := by
    have h1 := Complex.norm_log_one_add_sub_self_le hw_lt
    have hinv : (1 - ‖w‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]
      linarith
    calc
      ‖Complex.log (1 + w) - w‖ ≤ ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 := h1
      _ ≤ ‖w‖ ^ 2 * 2 / 2 := by gcongr
      _ = ‖w‖ ^ 2 := by ring
      _ = a ^ 2 / t ^ 2 := by rw [hw_norm, div_pow]
  have hlog_half : ‖Complex.log (1 + w)‖ ≤ (3 / 2) * (a / t) := by
    have h1 := Complex.norm_log_one_add_half_le_self hw_half
    rwa [hw_norm] at h1
  have ha_half : ‖(a : ℂ) - 1 / 2‖ ≤ max a (1 / 2) := by
    rw [show (a : ℂ) - 1 / 2 = ((a - 1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [le_max_right a (1 / 2)], by linarith [le_max_left a (1 / 2)]⟩
  have hlog_split : Complex.log z₂ = Complex.log z₁ + Complex.log (1 + w) :=
    log_add_I_mul_eq ht_pos
  set Δ : ℂ := TauCeti.logGamma z₁ - TauCeti.logGamma z₂ + (a : ℂ) * Complex.log z₁
  have hΔ_eq :
      Δ = (TauCeti.logGamma z₁ -
            ((z₁ - 1 / 2) * Complex.log z₁ - z₁ + (Real.log (2 * Real.pi) / 2 : ℝ))) -
          (TauCeti.logGamma z₂ -
            ((z₂ - 1 / 2) * Complex.log z₂ - z₂ + (Real.log (2 * Real.pi) / 2 : ℝ))) -
          z₁ * (Complex.log (1 + w) - w) -
          ((a : ℂ) - 1 / 2) * Complex.log (1 + w) := by
    have hz₁w : z₁ * w = (a : ℂ) := by
      simp only [z₁, w]
      calc
        (Complex.I * t) * (-Complex.I * ((a : ℂ) / t)) =
            -(Complex.I ^ 2) * (t * ((a : ℂ) / t)) := by ring
        _ = (a : ℂ) := by rw [Complex.I_sq]; field_simp [ht_ne]
    simp only [Δ]
    rw [hlog_split]
    simp only [z₂]
    linear_combination -hz₁w
  have ht1 : ‖z₁ * (Complex.log (1 + w) - w)‖ ≤ a ^ 2 / t := by
    rw [norm_mul, hz₁_norm]
    calc
      t * ‖Complex.log (1 + w) - w‖ ≤ t * (a ^ 2 / t ^ 2) := by gcongr
      _ = a ^ 2 / t := by field_simp [ht_pos.ne']
  have ht2 : ‖((a : ℂ) - 1 / 2) * Complex.log (1 + w)‖ ≤
      (3 / 2) * max a (1 / 2) * a / t := by
    rw [norm_mul]
    calc
      ‖(a : ℂ) - 1 / 2‖ * ‖Complex.log (1 + w)‖ ≤
          max a (1 / 2) * ((3 / 2) * (a / t)) :=
        mul_le_mul ha_half hlog_half (norm_nonneg _) (by positivity)
      _ = (3 / 2) * max a (1 / 2) * a / t := by ring
  have hΔ_norm : ‖Δ‖ ≤ K / t := by
    rw [hΔ_eq]
    have htri1 := (norm_sub_le _ _).trans (add_le_add hst₁ hst₂)
    have htri2 := (norm_sub_le _ _).trans (add_le_add htri1 ht1)
    have htri3 := (norm_sub_le _ _).trans (add_le_add htri2 ht2)
    refine htri3.trans_eq ?_
    simp only [K]
    ring
  have hΔ_le_one : ‖Δ‖ ≤ 1 := hΔ_norm.trans ((div_le_one ht_pos).mpr htK)
  set M : ℂ := Complex.exp (-Complex.I * Real.pi * (a : ℂ) / 2) * (t : ℂ) ^ (-(a : ℂ))
  have hexp_Δ : Complex.exp Δ = (Complex.Gamma z₁ / Complex.Gamma z₂) / M := by
    have hM : M = Complex.exp (-(a : ℂ) * Complex.log z₁) :=
      exp_neg_I_pi_mul_div_two_mul_cpow ht_pos
    rw [hM, show Δ = (TauCeti.logGamma z₁ - TauCeti.logGamma z₂) -
        (-(a : ℂ) * Complex.log z₁) by simp only [Δ]; ring,
      Complex.exp_sub, Complex.exp_sub, TauCeti.exp_logGamma hz₁_slit,
      TauCeti.exp_logGamma hz₂_slit]
  have hM_ne : M ≠ 0 := by
    dsimp only [M]
    rw [exp_neg_I_pi_mul_div_two_mul_cpow ht_pos]
    exact Complex.exp_ne_zero _
  have hfac : Complex.Gamma z₁ / Complex.Gamma z₂ - M = (Complex.exp Δ - 1) * M := by
    rw [hexp_Δ, sub_mul, one_mul, div_mul_cancel₀ _ hM_ne]
  rw [show Complex.Gamma (Complex.I * t) / Complex.Gamma ((a : ℂ) + Complex.I * t) - M =
      (Complex.exp Δ - 1) * M from hfac, norm_mul, norm_exp_neg_I_pi_mul_div_two_mul_cpow a ht_pos]
  calc
    ‖Complex.exp Δ - 1‖ * t ^ (-a) ≤ (2 * ‖Δ‖) * t ^ (-a) := by
      gcongr
      exact Complex.norm_exp_sub_one_le hΔ_le_one
    _ ≤ (2 * (K / t)) * t ^ (-a) := by gcongr
    _ = (2 * K) * (t ^ (-1 : ℝ) * t ^ (-a)) := by
      rw [Real.rpow_neg_one]; ring
    _ = (2 * K) * t ^ (-(a + 1)) := by
      rw [← Real.rpow_add ht_pos]; congr 2; ring

/-- Exact reciprocal-Pochhammer evaluation of the vertical Gamma ratio at natural-number shifts:
for every `k : ℕ` and nonzero `t : ℝ`,
`Γ(i * t) / Γ(k + i * t) = (∏ j ∈ Finset.range k, (j + i * t))⁻¹`. -/
theorem gamma_mul_I_div_gamma_add_natCast (k : ℕ) {t : ℝ} (ht : t ≠ 0) :
    Complex.Gamma (Complex.I * t) / Complex.Gamma ((k : ℂ) + Complex.I * t) =
      (∏ j ∈ Finset.range k, ((j : ℂ) + Complex.I * t))⁻¹ := by
  induction k with
  | zero =>
    have hg0 : Complex.Gamma (Complex.I * t) ≠ 0 := by
      simpa using gamma_add_mul_I_ne_zero (a := 0) ht
    simp [div_self hg0]
  | succ k ih =>
    have hkt_ne : (k : ℂ) + Complex.I * t ≠ 0 := fun h ↦
      ht (by simpa using congrArg Complex.im h)
    have hrec : Complex.Gamma (((k + 1 : ℕ) : ℂ) + Complex.I * t) =
        ((k : ℂ) + Complex.I * t) * Complex.Gamma ((k : ℂ) + Complex.I * t) := by
      rw [show (((k + 1 : ℕ) : ℂ) + Complex.I * t) = ((k : ℂ) + Complex.I * t) + 1 by
          push_cast; ring,
        Complex.Gamma_add_one _ hkt_ne]
    rw [hrec, mul_comm ((k : ℂ) + Complex.I * t), div_mul_eq_div_div, ih, div_eq_mul_inv,
      mul_comm, ← mul_inv, mul_comm ((k : ℂ) + Complex.I * t), ← Finset.prod_range_succ]

/-- Quantitative vertical-line complex Gamma ratio asymptotic along the upper imaginary ray:
for every real `a ≥ 0`, there exists `C > 0` such that for all `t ≥ 1`,
`‖Γ(i * t) / Γ(a + i * t) - exp (-i * π * a / 2) * t ^ (-a)‖ ≤ C * t ^ (-(a + 1))`. -/
theorem exists_norm_gamma_mul_I_div_gamma_add_sub_le {a : ℝ} (ha : 0 ≤ a) :
    ∃ C > 0, ∀ t : ℝ, 1 ≤ t →
      ‖Complex.Gamma (Complex.I * t) / Complex.Gamma ((a : ℂ) + Complex.I * t) -
          Complex.exp (-Complex.I * Real.pi * (a : ℂ) / 2) * (t : ℂ) ^ (-(a : ℂ))‖ ≤
        C * t ^ (-(a + 1)) := by
  set K : ℝ := 4 + a ^ 2 + (3 / 2) * max a (1 / 2) * a
  set T₁ : ℝ := max 1 (max (2 * a) K)
  have hT₁_ge_one : 1 ≤ T₁ := le_max_left _ _
  let g : ℝ → ℝ := fun t ↦
    ‖Complex.Gamma (Complex.I * t) / Complex.Gamma ((a : ℂ) + Complex.I * t) -
        Complex.exp (-Complex.I * Real.pi * (a : ℂ) / 2) * (t : ℂ) ^ (-(a : ℂ))‖ *
      t ^ (a + 1)
  have hg_cont : ContinuousOn g (Icc 1 T₁) := by
    refine ContinuousOn.mul (ContinuousOn.norm (ContinuousOn.sub ?_ ?_)) ?_
    · refine ContinuousOn.div ?_ ?_ fun t ht ↦
        gamma_add_mul_I_ne_zero (by linarith [ht.1])
      · intro t ht
        have hd : DifferentiableAt ℂ Complex.Gamma ((fun r : ℝ ↦ Complex.I * (r : ℂ)) t) :=
          Complex.differentiableAt_Gamma _ fun m hm ↦ by
            have him := congrArg Complex.im hm
            have ht_pos : (0 : ℝ) < t := by linarith [ht.1]
            have ht0 : t = 0 := by simpa using him
            linarith
        have hc : Continuous fun r : ℝ ↦ Complex.I * (r : ℂ) := by fun_prop
        exact (hd.continuousAt.comp (f := fun r : ℝ ↦ Complex.I * (r : ℂ))
          hc.continuousAt).continuousWithinAt
      · intro t ht
        have hd : DifferentiableAt ℂ Complex.Gamma
            ((fun r : ℝ ↦ (a : ℂ) + Complex.I * (r : ℂ)) t) :=
          Complex.differentiableAt_Gamma _ fun m hm ↦ by
            have him := congrArg Complex.im hm
            have ht_pos : (0 : ℝ) < t := by linarith [ht.1]
            have ht0 : t = 0 := by simpa using him
            linarith
        have hc : Continuous fun r : ℝ ↦ (a : ℂ) + Complex.I * (r : ℂ) := by fun_prop
        exact (hd.continuousAt.comp (f := fun r : ℝ ↦ (a : ℂ) + Complex.I * (r : ℂ))
          hc.continuousAt).continuousWithinAt
    · refine ContinuousOn.mul continuousOn_const ?_
      exact ContinuousOn.cpow Complex.continuous_ofReal.continuousOn continuousOn_const
        fun t ht ↦ mem_slitPlane_iff.mpr
          (Or.inl (by simp only [Complex.ofReal_re]; linarith [ht.1]))
    · exact ContinuousOn.rpow continuousOn_id continuousOn_const
        fun t ht ↦ Or.inl (by linarith [ht.1])
  obtain ⟨t₀, _, ht₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨1, left_mem_Icc.mpr hT₁_ge_one⟩ hg_cont
  set B : ℝ := g t₀
  have hK_pos : 0 < 2 * K := by positivity
  refine ⟨max (2 * K) B, lt_max_of_lt_left hK_pos, fun t ht ↦ ?_⟩
  rcases le_total t T₁ with ht_le | ht_ge
  · have ht_pos : 0 < t := lt_of_lt_of_le one_pos ht
    have hgt_le : g t ≤ B := ht₀_max ⟨ht, ht_le⟩
    have hrpow_pos : 0 < t ^ (-(a + 1)) := Real.rpow_pos_of_pos ht_pos _
    have hmul : g t * t ^ (-(a + 1)) =
        ‖Complex.Gamma (Complex.I * t) / Complex.Gamma ((a : ℂ) + Complex.I * t) -
            Complex.exp (-Complex.I * Real.pi * (a : ℂ) / 2) * (t : ℂ) ^ (-(a : ℂ))‖ := by
      dsimp only [g]
      rw [mul_assoc, ← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    calc
      ‖Complex.Gamma (Complex.I * t) / Complex.Gamma ((a : ℂ) + Complex.I * t) -
          Complex.exp (-Complex.I * Real.pi * (a : ℂ) / 2) * (t : ℂ) ^ (-(a : ℂ))‖ =
          g t * t ^ (-(a + 1)) := hmul.symm
      _ ≤ B * t ^ (-(a + 1)) := mul_le_mul_of_nonneg_right hgt_le hrpow_pos.le
      _ ≤ max (2 * K) B * t ^ (-(a + 1)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hrpow_pos.le
  · have hat : 2 * a ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht_ge)
    have htK : K ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht_ge)
    have hrpow_pos : 0 < t ^ (-(a + 1)) := Real.rpow_pos_of_pos (by linarith) _
    exact (norm_stirling_tail_est ha ht hat htK).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hrpow_pos.le)

/-- Shifted rational-factor vertical-line complex Gamma ratio asymptotic:
for every real `a ≥ 0`, there exists `C > 0` such that for all `t ≥ 1`,
`‖Γ(i * t) / (Γ(a + i * t) * (1 + i * t)) - exp (-i * π * (a + 1) / 2) * t ^ (-(a + 1))‖ ≤`
`C * t ^ (-(a + 2))`. -/
theorem exists_norm_gamma_mul_I_div_gamma_add_mul_sub_le {a : ℝ} (ha : 0 ≤ a) :
    ∃ C > 0, ∀ t : ℝ, 1 ≤ t →
      ‖Complex.Gamma (Complex.I * t) /
            (Complex.Gamma ((a : ℂ) + Complex.I * t) * (1 + Complex.I * t)) -
          Complex.exp (-Complex.I * Real.pi * ((a : ℂ) + 1) / 2) *
            (t : ℂ) ^ (-((a : ℂ) + 1))‖ ≤
        C * t ^ (-(a + 2)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_norm_gamma_mul_I_div_gamma_add_sub_le ha
  refine ⟨C₁ + 1, by linarith, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le one_pos ht
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
  have hit_ne : Complex.I * t ≠ 0 := mul_ne_zero Complex.I_ne_zero ht_ne
  have h1it_ne : 1 + Complex.I * t ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp at hre
  set Mₐ : ℂ := Complex.exp (-Complex.I * Real.pi * (a : ℂ) / 2) * (t : ℂ) ^ (-(a : ℂ))
  set Mₐ₁ : ℂ :=
    Complex.exp (-Complex.I * Real.pi * ((a : ℂ) + 1) / 2) * (t : ℂ) ^ (-((a : ℂ) + 1))
  have hM_rel : Mₐ₁ = Mₐ / (Complex.I * t) := by
    have hexp_half : Complex.exp (-(Real.pi / 2 : ℂ) * Complex.I) = -Complex.I := by
      rw [neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
    have hcpow_step : (t : ℂ) ^ (-((a : ℂ) + 1)) = (t : ℂ) ^ (-(a : ℂ)) * (t : ℂ)⁻¹ := by
      rw [show -((a : ℂ) + 1) = -(a : ℂ) + (-1 : ℂ) by ring,
        Complex.cpow_add _ _ ht_ne, Complex.cpow_neg_one]
    have hexp_step : Complex.exp (-Complex.I * Real.pi * ((a : ℂ) + 1) / 2) =
        Complex.exp (-Complex.I * Real.pi * (a : ℂ) / 2) * (-Complex.I) := by
      rw [show -Complex.I * Real.pi * ((a : ℂ) + 1) / 2 =
          (-Complex.I * Real.pi * (a : ℂ) / 2) + (-(Real.pi / 2 : ℂ) * Complex.I) by ring,
        Complex.exp_add, hexp_half]
    dsimp only [Mₐ₁, Mₐ]
    rw [hexp_step, hcpow_step, div_eq_mul_inv (Complex.exp _ * _) _, mul_inv, inv_I]
    ring
  have hsplit :
      Complex.Gamma (Complex.I * t) /
            (Complex.Gamma ((a : ℂ) + Complex.I * t) * (1 + Complex.I * t)) - Mₐ₁ =
        (Complex.Gamma (Complex.I * t) / Complex.Gamma ((a : ℂ) + Complex.I * t) - Mₐ) /
            (1 + Complex.I * t) -
          Mₐ / ((1 + Complex.I * t) * (Complex.I * t)) := by
    rw [hM_rel, div_mul_eq_div_div]
    field_simp [h1it_ne, hit_ne]
    ring
  have h1it_norm : t ≤ ‖1 + Complex.I * t‖ := by
    have h := Complex.abs_im_le_norm (1 + Complex.I * t)
    simpa [abs_of_pos ht_pos] using h
  have hit_norm : ‖Complex.I * (t : ℂ)‖ = t := by
    simp [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
  have hterm1 :
      ‖(Complex.Gamma (Complex.I * t) / Complex.Gamma ((a : ℂ) + Complex.I * t) - Mₐ) /
          (1 + Complex.I * t)‖ ≤ C₁ * t ^ (-(a + 2)) := by
    rw [norm_div]
    calc
      ‖Complex.Gamma (Complex.I * t) / Complex.Gamma ((a : ℂ) + Complex.I * t) - Mₐ‖ /
          ‖1 + Complex.I * t‖ ≤ (C₁ * t ^ (-(a + 1))) / t :=
        div_le_div₀ (by positivity) (hC₁ t ht) ht_pos h1it_norm
      _ = C₁ * (t ^ (-(a + 1)) * t ^ (-1 : ℝ)) := by
        rw [Real.rpow_neg_one]; ring
      _ = C₁ * t ^ (-(a + 2)) := by
        rw [← Real.rpow_add ht_pos]; congr 2; ring
  have hterm2 : ‖Mₐ / ((1 + Complex.I * t) * (Complex.I * t))‖ ≤ t ^ (-(a + 2)) := by
    rw [norm_div, show ‖Mₐ‖ = t ^ (-a) from norm_exp_neg_I_pi_mul_div_two_mul_cpow a ht_pos,
      norm_mul, hit_norm]
    calc
      t ^ (-a) / (‖1 + Complex.I * t‖ * t) ≤ t ^ (-a) / (t * t) :=
        div_le_div₀ (by positivity) le_rfl (mul_pos ht_pos ht_pos)
          (mul_le_mul_of_nonneg_right h1it_norm ht_pos.le)
      _ = t ^ (-a) * t ^ (-2 : ℝ) := by
        have hinv2 : (t * t)⁻¹ = t ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
          simp only [Int.reduceNeg, zpow_neg, zpow_two, mul_inv]
        rw [div_eq_mul_inv, hinv2]
      _ = t ^ (-(a + 2)) := by
        rw [← Real.rpow_add ht_pos]; congr 2; ring
  rw [hsplit]
  exact (norm_sub_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

example {t : ℝ} (ht : t ≠ 0) :
    Complex.Gamma (Complex.I * t) /
        (Complex.Gamma (2 + Complex.I * t) * (1 + Complex.I * t)) =
      (-2 : ℂ) / ((1 + t ^ 2) ^ 2 : ℝ) +
        Complex.I * (((t ^ 2 - 1) / (t * (1 + t ^ 2) ^ 2) : ℝ) : ℂ) := by
  have hnat := gamma_mul_I_div_gamma_add_natCast 2 ht
  have hfac : Complex.Gamma (Complex.I * t) /
      (Complex.Gamma (2 + Complex.I * t) * (1 + Complex.I * t)) =
      (Complex.I * t * (1 + Complex.I * t) ^ 2)⁻¹ := by
    rw [div_mul_eq_div_div]
    norm_cast at hnat ⊢
    rw [hnat, Finset.prod_range_succ, Finset.prod_range_one]
    simp only [Nat.cast_zero, zero_add, Nat.cast_one]
    rw [div_eq_mul_inv, ← mul_inv, mul_assoc (Complex.I * ↑t), ← pow_two]
  rw [hfac]
  refine inv_eq_of_mul_eq_one_right ?_
  have h1t_ne : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
  have h1t_c : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1t_ne
  have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hconj : (1 + Complex.I * (t : ℂ)) * (1 - Complex.I * t) = 1 + (t : ℂ) ^ 2 := by
    linear_combination -(t : ℂ) ^ 2 * Complex.I_sq
  have hnum : (-2 : ℂ) * t + Complex.I * ((t : ℂ) ^ 2 - 1) =
      (-Complex.I) * (1 - Complex.I * t) ^ 2 := by
    calc
      (-2 : ℂ) * t + Complex.I * ((t : ℂ) ^ 2 - 1)
          = (-Complex.I) * (1 - 2 * Complex.I * t) + Complex.I * (t : ℂ) ^ 2 := by
            rw [show -Complex.I * (1 - 2 * Complex.I * t) =
                -Complex.I + 2 * Complex.I ^ 2 * t by ring, Complex.I_sq]
            ring
      _ = (-Complex.I) * (1 - 2 * Complex.I * t + Complex.I ^ 2 * t ^ 2) := by
            rw [Complex.I_sq]; ring
      _ = (-Complex.I) * (1 - Complex.I * t) ^ 2 := by ring
  push_cast
  calc
    Complex.I * (t : ℂ) * (1 + Complex.I * t) ^ 2 *
        ((-2 : ℂ) / (1 + (t : ℂ) ^ 2) ^ 2 +
          Complex.I * (((t : ℂ) ^ 2 - 1) / ((t : ℂ) * (1 + (t : ℂ) ^ 2) ^ 2)))
        = Complex.I * (t : ℂ) * (1 + Complex.I * t) ^ 2 *
            (((-2 : ℂ) * t + Complex.I * ((t : ℂ) ^ 2 - 1)) /
              ((t : ℂ) * (1 + (t : ℂ) ^ 2) ^ 2)) := by
          congr 1; field_simp [ht_c, h1t_c]
    _ = Complex.I * (t : ℂ) * (1 + Complex.I * t) ^ 2 *
            (((-Complex.I) * (1 - Complex.I * t) ^ 2) /
              ((t : ℂ) * ((1 + Complex.I * t) * (1 - Complex.I * t)) ^ 2)) := by
          rw [hnum, hconj]
    _ = -(Complex.I ^ 2) := by
          have h1it : 1 + Complex.I * (t : ℂ) ≠ 0 :=
            fun h ↦ h1t_c (by rw [← hconj, h, zero_mul])
          have h1sub : 1 - Complex.I * (t : ℂ) ≠ 0 :=
            fun h ↦ h1t_c (by rw [← hconj, h, mul_zero])
          field_simp [ht_c, h1it, h1sub]
    _ = 1 := by rw [Complex.I_sq]; ring

end PaperLib.Complex
