module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentLimit
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import PaperLib.Probability.Distributions.AkmShadowed

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerSpecial
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Special-Function Limits and Regimes of the $(\alpha\text{-}\kappa\text{-}\mu)$-Shadowed Law

This module proves Kummer–Bessel, Gauss hypergeometric, and variable-argument confluent limit
identities linking `ProbabilityTheory.akmShadowedScale` and `ProbabilityTheory.akmShadowedPDFReal`
to the $\eta$-$\mu$ (Format 1), $\alpha$-$\kappa$-$\mu$, $\kappa$-$\mu$, and Nakagami-$m$ laws.
-/

public section

noncomputable section

open Filter Finset Polynomial Topology
open scoped Nat

/-! ### Section 1: Hypergeometric and Kummer identities -/

namespace Complex

/-- Regularized Kummer–Bessel identity without imaginary unit: for `a + n ≠ 0` (`n : ℕ`) and
`z : ℂ`, `kummerM (a / 2) a (2 * z) = exp z * Γ((a + 1) / 2) * ₀F̃₁(; (a + 1) / 2; (z / 2)²)`. -/
theorem kummerM_half_two_mul_eq_exp_mul_regularizedHGFun {a : ℂ} (ha : ∀ n : ℕ, a + n ≠ 0)
    (z : ℂ) :
    kummerM (a / 2) a (2 * z) =
      exp z * Gamma ((a + 1) / 2) * regularizedHGFun 0 {(a + 1) / 2} ((z / 2) ^ 2) := by
  have h := kummerM_half_eq_exp_mul_regularizedHGFun ha (-I * z)
  have h1 : 2 * I * (-I * z) = 2 * z := by linear_combination -2 * z * I_sq
  have h2 : I * (-I * z) = z := by linear_combination -z * I_sq
  have h3 : -((-I * z / 2) ^ 2) = (z / 2) ^ 2 := by linear_combination -(z / 2) ^ 2 * I_sq
  rwa [h1, h2, h3] at h

/-- **Kummer–Bessel identity (`besselI` form)**: for `a : ℂ` with `a + n ≠ 0` (`n : ℕ`) and
`z ≠ 0`, `kummerM (a / 2) a (2 * z) = exp z * Γ((a + 1) / 2) * (z / 2)^((1 - a) / 2) *`
`I_{(a - 1) / 2}(z)`. -/
theorem kummerM_half_eq_exp_mul_besselI {a : ℂ} (ha : ∀ n : ℕ, a + n ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    kummerM (a / 2) a (2 * z) =
      exp z * Gamma ((a + 1) / 2) * (z / 2) ^ ((1 - a) / 2) * besselI ((a - 1) / 2) z := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  rw [kummerM_half_two_mul_eq_exp_mul_regularizedHGFun ha z, besselI_def,
    show (a - 1) / 2 + 1 = (a + 1) / 2 by ring]
  have hpow : (z / 2) ^ ((1 - a) / 2) * (z / 2) ^ ((a - 1) / 2) = 1 := by
    rw [← cpow_add _ _ hz2, show (1 - a) / 2 + (a - 1) / 2 = 0 by ring, cpow_zero]
  calc exp z * Gamma ((a + 1) / 2) * regularizedHGFun 0 {(a + 1) / 2} ((z / 2) ^ 2)
      = exp z * Gamma ((a + 1) / 2) * (((z / 2) ^ ((1 - a) / 2) * (z / 2) ^ ((a - 1) / 2)) *
          regularizedHGFun 0 {(a + 1) / 2} ((z / 2) ^ 2)) := by rw [hpow, one_mul]
    _ = _ := by ring

private lemma norm_ascPochhammer_eval_le_factorial_mul_pow {a : ℂ} (ha : 1 ≤ ‖a‖) (n : ℕ) :
    ‖(ascPochhammer ℂ n).eval a‖ ≤ (n ! : ℝ) * ‖a‖ ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, norm_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      pow_succ]
    have hstep : ‖a + (k : ℂ)‖ ≤ ((k : ℝ) + 1) * ‖a‖ := by
      have hk : (k : ℝ) ≤ (k : ℝ) * ‖a‖ := le_mul_of_one_le_right (Nat.cast_nonneg k) ha
      calc ‖a + (k : ℂ)‖ ≤ ‖a‖ + ‖(k : ℂ)‖ := norm_add_le a (k : ℂ)
        _ = ‖a‖ + (k : ℝ) := by rw [Complex.norm_natCast]
        _ ≤ ((k : ℝ) + 1) * ‖a‖ := by linarith
    exact (mul_le_mul ih hstep (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma ascPochhammer_eval_div_pow {a : ℂ} (ha : a ≠ 0) (n : ℕ) :
    (ascPochhammer ℂ n).eval a / a ^ n = ∏ k ∈ range n, (1 + (k : ℂ) / a) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, pow_succ, prod_range_succ, ← ih, mul_div_mul_comm]
    congr 1; field_simp [ha]

/-- **Variable-numerator confluent limit of Kummer's `₁F₁`**: if `b + n ≠ 0` for all `n : ℕ` and
`z x → z₀` as `x → ∞` in `ℝ`, then `kummerM (x : ℂ) b (z x / x) → hypergeometric0F1 b z₀`. -/
theorem tendsto_kummerM_ofReal_div_atTop' {b z₀ : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0)
    {z : ℝ → ℂ} (hz : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun x : ℝ ↦ kummerM (x : ℂ) b (z x / x))
      atTop (𝓝 (hypergeometric0F1 b z₀)) := by
  simp_rw [kummerM_def, hypergeometric0F1_def]
  have hb' : ∀ k : ℕ, b ≠ -k := fun k hk ↦ hb k (by linear_combination hk)
  have hΓ : Gamma b ≠ 0 := Gamma_ne_zero hb'
  set R : ℝ := ‖z₀‖ + 1
  have hbound_sum : Summable (fun n : ℕ ↦ R ^ n / ‖(ascPochhammer ℂ n).eval b‖) := by
    refine ((summable_norm_regularizedHGFun (a := {1}) (b := {b}) (by simp)
      (R : ℂ)).mul_left ‖Gamma b‖).congr fun n ↦ ?_
    have hbn : Gamma (b + n) = (ascPochhammer ℂ n).eval b * Gamma b :=
      (div_eq_iff hΓ).mp (Gamma_add_nat_div_Gamma_eq (n := n) b hb')
    rw [regularizedHGFunCoeff_one_singleton, norm_mul, norm_inv, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ R), hbn, norm_mul, mul_inv]
    field_simp [norm_ne_zero_iff.mpr hΓ]
  have hinv_zero : Tendsto (fun x : ℝ ↦ ((x : ℂ))⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_inv, Complex.norm_real, Real.norm_eq_abs, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp tendsto_abs_atTop_atTop)
  refine tendsto_tsum_of_dominated_convergence hbound_sum (fun n ↦ ?_) ?_
  · have hprod : Tendsto (fun x : ℝ ↦ ∏ k ∈ range n, (1 + (k : ℂ) / (x : ℂ))) atTop (𝓝 1) := by
      induction n with
      | zero => simp
      | succ m ih =>
        have hm : Tendsto (fun x : ℝ ↦ 1 + (m : ℂ) / (x : ℂ)) atTop (𝓝 1) := by
          simpa only [div_eq_mul_inv, mul_zero, add_zero] using
            (hinv_zero.const_mul (m : ℂ)).const_add 1
        simpa only [prod_range_succ, mul_one] using ih.mul hm
    have hterm_lim := (hz.pow n).div_const ((ascPochhammer ℂ n).eval b * (n ! : ℂ))
    have hlim : Tendsto (fun x : ℝ ↦ (∏ k ∈ range n, (1 + (k : ℂ) / (x : ℂ))) *
        ((z x) ^ n / ((ascPochhammer ℂ n).eval b * (n ! : ℂ))))
        atTop (𝓝 (z₀ ^ n / ((ascPochhammer ℂ n).eval b * (n ! : ℂ)))) := by
      simpa only [one_mul] using hprod.mul hterm_lim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [← ascPochhammer_eval_div_pow (ofReal_ne_zero.mpr (by linarith)) n, div_pow]; ring
  · have hz_norm : ∀ᶠ x : ℝ in atTop, ‖z x‖ ≤ R :=
      (hz.norm.eventually (Iio_mem_nhds (by dsimp [R]; linarith))).mono fun _ hx ↦ hx.le
    filter_upwards [eventually_ge_atTop (1 : ℝ), hz_norm] with x hx hzR n
    have hx_pos : 0 < x := by linarith
    have hx_norm : 1 ≤ ‖(x : ℂ)‖ := by rwa [Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
    have hn_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
    rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, norm_pow, norm_div,
      Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
    calc ‖(ascPochhammer ℂ n).eval (x : ℂ)‖ /
          (‖(ascPochhammer ℂ n).eval b‖ * (n ! : ℝ)) * (‖z x‖ / x) ^ n
        ≤ ((n ! : ℝ) * ‖(x : ℂ)‖ ^ n) /
            (‖(ascPochhammer ℂ n).eval b‖ * (n ! : ℝ)) * (R / x) ^ n := by
          gcongr; exact norm_ascPochhammer_eval_le_factorial_mul_pow hx_norm n
      _ = R ^ n / ‖(ascPochhammer ℂ n).eval b‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hx_pos.le, div_pow]
          field_simp [hn_pos.ne', pow_ne_zero n hx_pos.ne']

end Complex

namespace Real

private lemma ofReal_add_natCast_ne_zero {c : ℝ} (hc : 0 < c) (n : ℕ) : (c : ℂ) + n ≠ 0 := by
  exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) n] : c + n ≠ 0)

/-- **Real Kummer–Bessel identity (regularized `₀F₁` form)**: for `0 < μ` and all `z : ℝ`,
`(Complex.kummerM μ (2 * μ) (2 * z)).re = exp z * Γ(μ + 1 / 2) * (₀F₁(; μ + 1 / 2; (z / 2)²)).re`.
-/
theorem kummerM_re_half_eq_exp_mul_regularizedHGFun {μ : ℝ} (hμ : 0 < μ) (z : ℝ) :
    (Complex.kummerM (μ : ℂ) ((2 * μ : ℝ) : ℂ) ((2 * z : ℝ) : ℂ)).re =
      exp z * Gamma (μ + 1 / 2) *
        (Complex.regularizedHGFun 0 {((μ + 1 / 2 : ℝ) : ℂ)} ((z / 2) ^ 2 : ℝ)).re := by
  have ha : ∀ n : ℕ, ((2 * μ : ℝ) : ℂ) + n ≠ 0 := ofReal_add_natCast_ne_zero (by positivity)
  have h := Complex.kummerM_half_two_mul_eq_exp_mul_regularizedHGFun ha (z : ℂ)
  rw [show ((2 * μ : ℝ) : ℂ) / 2 = (μ : ℂ) by push_cast; ring,
    show 2 * (z : ℂ) = ((2 * z : ℝ) : ℂ) by push_cast; ring,
    show (((2 * μ : ℝ) : ℂ) + 1) / 2 = ((μ + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
    show ((z : ℂ) / 2) ^ 2 = (((z / 2) ^ 2 : ℝ) : ℂ) by push_cast; ring] at h
  rw [h, Complex.re_ofReal_mul]

/-- **Real Kummer–Bessel identity (`Real.besselI` form)**: for `0 < μ` and `0 < z`,
`(Complex.kummerM μ (2 * μ) (2 * z)).re =`
`exp z * Γ(μ + 1 / 2) * (z / 2)^(1 / 2 - μ) * I_{μ - 1 / 2}(z)`. -/
theorem kummerM_re_half_eq_exp_mul_besselI {μ z : ℝ} (hμ : 0 < μ) (hz : 0 < z) :
    (Complex.kummerM (μ : ℂ) ((2 * μ : ℝ) : ℂ) ((2 * z : ℝ) : ℂ)).re =
      exp z * Gamma (μ + 1 / 2) * (z / 2) ^ (1 / 2 - μ) * besselI (μ - 1 / 2) z := by
  rw [kummerM_re_half_eq_exp_mul_regularizedHGFun hμ z, besselI_eq_rpow_mul,
    show μ - 1 / 2 + 1 = μ + 1 / 2 by ring]
  have hpow : (z / 2) ^ (1 / 2 - μ) * (z / 2) ^ (μ - 1 / 2) = 1 := by
    rw [← rpow_add (half_pos hz), show (1 / 2 - μ) + (μ - 1 / 2) = 0 by ring, rpow_zero]
  set R := (Complex.regularizedHGFun 0 {((μ + 1 / 2 : ℝ) : ℂ)} ((z / 2) ^ 2 : ℝ)).re
  rw [show exp z * Gamma (μ + 1 / 2) * R =
      exp z * Gamma (μ + 1 / 2) * (((z / 2) ^ (1 / 2 - μ) * (z / 2) ^ (μ - 1 / 2)) * R) by
    rw [hpow, one_mul]]; ring

/-- **Closed form for `₂F₁(a, c + 1; c; z)`**: whenever `c + n ≠ 0` (`∀ n : ℕ`) and `‖z‖ < 1`,
`ordinaryHypergeometric a (c + 1) c z = (1 - z) ^ (-a - 1) * (1 - (1 - a / c) * z)`. -/
theorem ordinaryHypergeometric_add_one_right (a : ℝ) {c z : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hz : ‖z‖ < 1) :
    ordinaryHypergeometric a (c + 1) c z = (1 - z) ^ (-a - 1) * (1 - (1 - a / c) * z) := by
  rw [ordinaryHypergeometric_euler_transform a (c + 1) hc (by simpa [Real.norm_eq_abs] using hz)]
  have h2f1 : ordinaryHypergeometric (c - a) (c - (c + 1)) c z = 1 - (1 - a / c) * z := by
    rw [show c - (c + 1) = (-1 : ℝ) by ring,
      (hasSum_ordinaryHypergeometric (c - a) (-1) c hz).tsum_eq.symm, tsum_eq_sum (s := range 2)]
    · simp only [sum_range_succ, sum_range_zero, zero_add, ordinaryHypergeometricCoefficient,
        Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, Nat.factorial_one, pow_one,
        ascPochhammer_zero, ascPochhammer_one, Polynomial.eval_one, Polynomial.eval_X, mul_one,
        one_mul]
      field_simp [(by simpa using hc 0 : c ≠ 0)]; ring
    · intro n hn; simp only [mem_range, not_lt] at hn
      have h0 : (ascPochhammer ℝ n).eval (-1 : ℝ) = 0 := by
        rw [ascPochhammer_eval_eq_zero_iff]; exact ⟨1, hn, by norm_num⟩
      simp [ordinaryHypergeometricCoefficient, h0]
  rw [h2f1, show c - a - (c + 1) = -a - 1 by ring]

private lemma ascPochhammer_eval_div_add_pow_le_factorial {x w : ℝ}
    (hx : 1 ≤ x) (hw : 0 ≤ w) (n : ℕ) :
    0 ≤ (ascPochhammer ℝ n).eval x / (w + x) ^ n ∧
      (ascPochhammer ℝ n).eval x / (w + x) ^ n ≤ (n ! : ℝ) := by
  have hx_pos : 0 < x := by linarith
  induction n with
  | zero => simp
  | succ k ih =>
    have hk_le : (x + k) / (w + x) ≤ (k : ℝ) + 1 := by
      have h1 : (x + k) / (w + x) ≤ (x + k) / x :=
        div_le_div_of_nonneg_left (by positivity) hx_pos (by linarith)
      have h2 : (x + k) / x = 1 + (k : ℝ) / x := by field_simp [hx_pos.ne']
      linarith [div_le_self (Nat.cast_nonneg k) hx]
    have hk_nn : 0 ≤ (x + k) / (w + x) := by positivity
    rw [ascPochhammer_succ_eval, pow_succ, mul_div_mul_comm, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ]
    refine ⟨mul_nonneg ih.1 hk_nn, ?_⟩
    exact (mul_le_mul ih.2 hk_le hk_nn (by positivity)).trans_eq (by ring)

private lemma ascPochhammer_eval_div_add_pow_tendsto_one (w : ℝ) (n : ℕ) :
    Tendsto (fun x : ℝ ↦ (ascPochhammer ℝ n).eval x / (w + x) ^ n) atTop (𝓝 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep : Tendsto (fun x : ℝ ↦ (x + (k : ℝ)) / (w + x)) atTop (𝓝 1) := by
      have hnum : Tendsto (fun x : ℝ ↦ (1 : ℝ) + (k : ℝ) / x) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (k : ℝ))).div_atTop tendsto_id)
      have hden : Tendsto (fun x : ℝ ↦ w / x + (1 : ℝ)) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := w)).div_atTop tendsto_id).add
          (tendsto_const_nhds (x := (1 : ℝ)))
      refine (by simpa only [Pi.div_def, div_one] using hnum.div hden one_ne_zero :
          Tendsto (fun x : ℝ ↦ (1 + (k : ℝ) / x) / (w / x + 1)) atTop (𝓝 1)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; field_simp [hx.ne']
    refine (by simpa only [mul_one] using ih.mul hstep :
        Tendsto (fun x : ℝ ↦ ((ascPochhammer ℝ k).eval x / (w + x) ^ k) *
          ((x + (k : ℝ)) / (w + x))) atTop (𝓝 1)).congr fun x ↦ ?_
    rw [ascPochhammer_succ_eval, pow_succ, mul_div_mul_comm]

private lemma kummerM_ofReal_re_hasSum {a b w : ℝ} (hb : 0 < b) :
    HasSum (fun n : ℕ ↦
      (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * w ^ n)
      (Complex.kummerM (a : ℂ) (b : ℂ) (w : ℂ)).re := by
  have hbC : ∀ n : ℕ, (b : ℂ) + n ≠ 0 := ofReal_add_natCast_ne_zero hb
  refine (Complex.reCLM.hasSum (Complex.hasSum_kummerM (a : ℂ) hbC (w : ℂ))).congr_fun fun n ↦ ?_
  have hap : ∀ r : ℝ,
      (ascPochhammer ℂ n).eval (r : ℂ) = (((ascPochhammer ℝ n).eval r : ℝ) : ℂ) := fun r ↦ by
    induction n with
    | zero => simp
    | succ m ihm => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ihm]; push_cast; ring
  rw [hap a, hap b]
  have hterm : (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) /
      ((((ascPochhammer ℝ n).eval b : ℝ) : ℂ) * (n ! : ℂ)) * (w : ℂ) ^ n =
      (((ascPochhammer ℝ n).eval a /
        ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * w ^ n : ℝ) : ℂ) := by push_cast; rfl
  rw [Complex.reCLM_apply, hterm, Complex.ofReal_re]

private lemma ordinaryHypergeometric_ratio_le_three_fourths {w β μ x : ℝ}
    (hw : 0 ≤ w) (hβ : 0 < β) (hμ : 0 < μ) (hx : 4 * w + 1 ≤ x) {n : ℕ}
    (hn : max ⌈4 * w⌉₊ ⌈2 * (β - μ)⌉₊ ≤ n) :
    ordinaryHypergeometricCoefficient x β μ (n + 1) * (w / (w + x)) ^ (n + 1) ≤
      (3 / 4 : ℝ) * (ordinaryHypergeometricCoefficient x β μ n * (w / (w + x)) ^ n) := by
  have hx_pos : 0 < x := by linarith
  have hwx_pos : 0 < w + x := by positivity
  have hμn_ne : μ + n ≠ 0 := by positivity
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hrec : ordinaryHypergeometricCoefficient x β μ (n + 1) * (w / (w + x)) ^ (n + 1) =
      ((w / (w + x)) * ((x + n) / (n + 1)) * ((β + n) / (μ + n))) *
        (ordinaryHypergeometricCoefficient x β μ n * (w / (w + x)) ^ n) := by
    simp only [ordinaryHypergeometricCoefficient]
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    field_simp [hwx_pos.ne', (ascPochhammer_pos n μ hμ).ne', hμn_ne, hn1_ne]
  have hfac1 : (w / (w + x)) * ((x + n) / (n + 1)) ≤ 1 / 2 := by
    have h1 : w / (w + x) ≤ w / x := div_le_div_of_nonneg_left hw hx_pos (by linarith)
    have h2 : (x + n) / (n + 1) ≤ x / (n + 1) + 1 := by
      rw [add_div]; gcongr; exact div_le_one_of_le₀ (by linarith) (by positivity)
    have hN1 : 4 * w ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans hn))
    have hw1 : w / (n + 1) ≤ 1 / 4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hw2 : w / x ≤ 1 / 4 := (div_le_iff₀ hx_pos).mpr (by linarith)
    calc (w / (w + x)) * ((x + n) / (n + 1))
        ≤ (w / x) * (x / (n + 1) + 1) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = w / (n + 1) + w / x := by field_simp [hx_pos.ne', hn1_ne]
      _ ≤ 1 / 2 := by linarith
  have hfac2 : (β + n) / (μ + n) ≤ 3 / 2 := by
    rcases le_or_gt β μ with hle | hlt
    · exact ((div_le_one (by positivity)).mpr (by linarith)).trans (by norm_num)
    · have hN2 : 2 * (β - μ) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
      have hdiff : (β - μ) / (μ + n) ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hsplit : (β + n) / (μ + n) = 1 + (β - μ) / (μ + n) := by
        field_simp [hμn_ne]; ring
      linarith
  have hT_nn : 0 ≤ ordinaryHypergeometricCoefficient x β μ n * (w / (w + x)) ^ n := by
    have h1 := ascPochhammer_pos n x hx_pos; have h2 := ascPochhammer_pos n β hβ
    have h3 := ascPochhammer_pos n μ hμ; dsimp [ordinaryHypergeometricCoefficient]; positivity
  rw [hrec]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hfac1 hfac2 (by positivity) (by norm_num))
    hT_nn).trans_eq (by ring)

/-- **Confluent limit of `₂F₁(x, β; μ; w / (w + x))`**: for `0 ≤ w`, `0 < β`, `0 < μ`,
`ordinaryHypergeometric x β μ (w / (w + x)) → (Complex.kummerM β μ w).re` as `x → ∞`. -/
theorem tendsto_ordinaryHypergeometric_div_atTop {w β μ : ℝ}
    (hw : 0 ≤ w) (hβ : 0 < β) (hμ : 0 < μ) :
    Tendsto (fun x : ℝ ↦ ordinaryHypergeometric x β μ (w / (w + x)))
      atTop (𝓝 (Complex.kummerM (β : ℂ) (μ : ℂ) (w : ℂ)).re) := by
  let T : ℝ → ℕ → ℝ := fun x n ↦ ordinaryHypergeometricCoefficient x β μ n * (w / (w + x)) ^ n
  let B : ℕ → ℝ := fun n ↦ (ascPochhammer ℝ n).eval β / (ascPochhammer ℝ n).eval μ * w ^ n
  let N : ℕ := max ⌈4 * w⌉₊ ⌈2 * (β - μ)⌉₊
  let bound : ℕ → ℝ := fun n ↦ if n < N then B n else B N * (3 / 4 : ℝ) ^ (n - N)
  have hbound_sum : Summable bound := by
    rw [← summable_nat_add_iff N]
    have heq : (fun n : ℕ ↦ bound (n + N)) = fun n : ℕ ↦ B N * (3 / 4 : ℝ) ^ n := by
      ext n; dsimp [bound]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), Nat.add_sub_cancel]
    rw [heq]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (B N)
  have hT_nn : ∀ x : ℝ, 0 < x → ∀ n : ℕ, 0 ≤ T x n := fun x hx n ↦ by
    have h1 := ascPochhammer_pos n x hx; have h2 := ascPochhammer_pos n β hβ
    have h3 := ascPochhammer_pos n μ hμ; dsimp [T, ordinaryHypergeometricCoefficient]; positivity
  have hT_eq : ∀ x : ℝ, 0 < x → ∀ n : ℕ, T x n = ((ascPochhammer ℝ n).eval x / (w + x) ^ n) *
      ((ascPochhammer ℝ n).eval β / ((ascPochhammer ℝ n).eval μ * (n ! : ℝ)) * w ^ n) := by
    intro x hx n
    have hn : (0 : ℝ) < n ! := Nat.cast_pos.mpr n.factorial_pos
    dsimp [T, ordinaryHypergeometricCoefficient]; rw [div_pow]
    field_simp [hn.ne', (ascPochhammer_pos n μ hμ).ne', (by positivity : 0 < w + x).ne']
  have hT_le_B : ∀ x : ℝ, 1 ≤ x → ∀ n : ℕ, T x n ≤ B n := fun x hx n ↦ by
    have hn : (0 : ℝ) < n ! := Nat.cast_pos.mpr n.factorial_pos
    have h1 := ascPochhammer_pos n β hβ; have h2 := ascPochhammer_pos n μ hμ
    rw [hT_eq x (by linarith) n]
    have hf := (ascPochhammer_eval_div_add_pow_le_factorial hx hw n).2
    calc ((ascPochhammer ℝ n).eval x / (w + x) ^ n) *
          ((ascPochhammer ℝ n).eval β / ((ascPochhammer ℝ n).eval μ * (n ! : ℝ)) * w ^ n)
        ≤ (n ! : ℝ) * ((ascPochhammer ℝ n).eval β /
            ((ascPochhammer ℝ n).eval μ * (n ! : ℝ)) * w ^ n) := by gcongr
      _ = B n := by dsimp [B]; field_simp [hn.ne', h2.ne']
  have hlim_tsum : Tendsto (fun x : ℝ ↦ ∑' n : ℕ, T x n)
      atTop (𝓝 (∑' n : ℕ, (ascPochhammer ℝ n).eval β /
        ((ascPochhammer ℝ n).eval μ * (n ! : ℝ)) * w ^ n)) := by
    refine tendsto_tsum_of_dominated_convergence hbound_sum (fun n ↦ ?_) ?_
    · have hp : Tendsto (fun x : ℝ ↦ ((ascPochhammer ℝ n).eval x / (w + x) ^ n) *
          ((ascPochhammer ℝ n).eval β / ((ascPochhammer ℝ n).eval μ * (n ! : ℝ)) * w ^ n))
          atTop (𝓝 ((ascPochhammer ℝ n).eval β /
            ((ascPochhammer ℝ n).eval μ * (n ! : ℝ)) * w ^ n)) := by
        simpa only [one_mul] using (ascPochhammer_eval_div_add_pow_tendsto_one w n).mul_const _
      refine hp.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; rw [hT_eq x hx n]
    · filter_upwards [eventually_ge_atTop (4 * w + 1)] with x hx n
      have hx1 : 1 ≤ x := by linarith
      rw [Real.norm_of_nonneg (hT_nn x (by linarith) n)]
      by_cases hn : n < N
      · simp only [bound, hn, ↓reduceIte]; exact hT_le_B x hx1 n
      · simp only [bound, hn, ↓reduceIte]
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hn)
        subst hk; clear hn; rw [Nat.add_sub_cancel_left]
        induction k with
        | zero => simpa using hT_le_B x hx1 N
        | succ m ihm =>
          rw [show N + (m + 1) = (N + m) + 1 by omega]
          have hst := ordinaryHypergeometric_ratio_le_three_fourths
            hw hβ hμ hx (by omega : N ≤ N + m)
          calc T x ((N + m) + 1) ≤ (3 / 4 : ℝ) * T x (N + m) := hst
            _ ≤ (3 / 4 : ℝ) * (B N * (3 / 4 : ℝ) ^ m) :=
                mul_le_mul_of_nonneg_left ihm (by norm_num)
            _ = B N * (3 / 4 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
  rw [(kummerM_ofReal_re_hasSum (a := β) (b := μ) (w := w) hμ).tsum_eq] at hlim_tsum
  refine hlim_tsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hnorm : ‖w / (w + x)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_lt_one (by positivity)]; linarith
  exact (hasSum_ordinaryHypergeometric x β μ hnorm).tsum_eq

end Real

/-! ### Section 2: Exact scale simplification and $\eta$-$\mu$ Format 1 distribution -/

namespace ProbabilityTheory

/-- **Closed-form scale constant for `α = 2`**: whenever `0 ≤ κ`, `0 < μ`, and `0 < x`,
`akmShadowedScale 2 κ μ x = (μ * (1 + κ))⁻¹`. -/
theorem akmShadowedScale_two_eq {κ μ x : ℝ} (hκ : 0 ≤ κ) (hμ : 0 < μ) (hx : 0 < x) :
    akmShadowedScale 2 κ μ x = (μ * (1 + κ))⁻¹ := by
  rw [akmShadowedScale_def]; simp only [two_pos, hκ, hμ, hx, and_self, ↓reduceIte]
  have hμx_pos : 0 < μ * κ + x := by positivity
  have hz_norm : ‖μ * κ / (μ * κ + x)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_lt_one hμx_pos]; linarith
  rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one,
    Real.ordinaryHypergeometric_add_one_right x (fun n ↦ by positivity) hz_norm,
    Real.Gamma_add_one hμ.ne']
  have h1sub : 1 - μ * κ / (μ * κ + x) = x / (μ * κ + x) := by field_simp [hμx_pos.ne']; ring
  have hlin : 1 - (1 - x / μ) * (μ * κ / (μ * κ + x)) = x * (1 + κ) / (μ * κ + x) := by
    field_simp [hμ.ne', hμx_pos.ne']; ring
  have hpow : (x / (μ * κ + x)) ^ (-x - 1) * (x * (1 + κ) / (μ * κ + x)) =
      ((μ * κ + x) ^ x / x ^ x) * (1 + κ) := by
    have hzx : 0 < x / (μ * κ + x) := div_pos hx hμx_pos
    rw [show (-x - 1 : ℝ) = -x + (-1) by ring, Real.rpow_add hzx, Real.rpow_neg_one,
      Real.rpow_neg hzx.le, Real.div_rpow hx.le hμx_pos.le, inv_div, inv_div]
    field_simp [hx.ne', hμx_pos.ne']
  rw [h1sub, hlin, hpow]
  field_simp [(Real.rpow_pos_of_pos hx x).ne', (Real.rpow_pos_of_pos hμx_pos x).ne',
    (Real.Gamma_pos_of_pos hμ).ne', hμ.ne', (by positivity : 1 + κ ≠ 0)]

/-- Real-valued probability density function of Yacoub's Format 1 $\eta$-$\mu$ power SNR
distribution on `(0, ∞)` for `0 < η < 1`, `0 < μ`, and `0 < Ω`, extended by `0` elsewhere. -/
def etaMuPDFReal (η μ Ω γ : ℝ) : ℝ :=
  if 0 < η ∧ η < 1 ∧ 0 < μ ∧ 0 < Ω ∧ 0 < γ then
    let h := (1 + η) ^ 2 / (4 * η); let H := (1 - η ^ 2) / (4 * η)
    2 * Real.sqrt Real.pi * μ ^ (μ + 1 / 2) * h ^ μ /
      (Real.Gamma μ * H ^ (μ - 1 / 2) * Ω ^ (μ + 1 / 2)) * γ ^ (μ - 1 / 2) *
      Real.exp (-2 * μ * h * γ / Ω) * Real.besselI (μ - 1 / 2) (2 * μ * H * γ / Ω)
  else 0

/-- Unfolding formula for `ProbabilityTheory.etaMuPDFReal`. -/
theorem etaMuPDFReal_def (η μ Ω γ : ℝ) :
    etaMuPDFReal η μ Ω γ =
      if 0 < η ∧ η < 1 ∧ 0 < μ ∧ 0 < Ω ∧ 0 < γ then
        let h := (1 + η) ^ 2 / (4 * η); let H := (1 - η ^ 2) / (4 * η)
        2 * Real.sqrt Real.pi * μ ^ (μ + 1 / 2) * h ^ μ /
          (Real.Gamma μ * H ^ (μ - 1 / 2) * Ω ^ (μ + 1 / 2)) * γ ^ (μ - 1 / 2) *
          Real.exp (-2 * μ * h * γ / Ω) * Real.besselI (μ - 1 / 2) (2 * μ * H * γ / Ω)
      else 0 := by rfl

/-- Origin evaluation `etaMuPDFReal η μ Ω 0 = 0`. -/
@[simp, grind =]
theorem etaMuPDFReal_zero (η μ Ω : ℝ) : etaMuPDFReal η μ Ω 0 = 0 := by simp [etaMuPDFReal_def]

/-- Vanishing of `ProbabilityTheory.etaMuPDFReal` on `γ ≤ 0`. -/
theorem etaMuPDFReal_of_nonpos {η μ Ω γ : ℝ} (hγ : γ ≤ 0) : etaMuPDFReal η μ Ω γ = 0 := by
  rw [etaMuPDFReal_def]; split_ifs with h <;> [linarith [h.2.2.2.2]; rfl]

/-- Strict positivity of `ProbabilityTheory.etaMuPDFReal` on its parameter and support domain. -/
theorem etaMuPDFReal_pos {η μ Ω γ : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hμ : 0 < μ) (hΩ : 0 < Ω) (hγ : 0 < γ) :
    0 < etaMuPDFReal η μ Ω γ := by
  rw [etaMuPDFReal_def]; simp only [hη0, hη1, hμ, hΩ, hγ, and_self, ↓reduceIte]
  have hh : 0 < (1 + η) ^ 2 / (4 * η) := by positivity
  have hH : 0 < (1 - η ^ 2) / (4 * η) := div_pos (by nlinarith) (by positivity)
  have hΓ := Real.Gamma_pos_of_pos hμ
  have hI : 0 < Real.besselI (μ - 1 / 2) (2 * μ * ((1 - η ^ 2) / (4 * η)) * γ / Ω) :=
    Real.besselI_pos (by linarith) (by positivity)
  have hpi := Real.sqrt_pos.mpr Real.pi_pos
  positivity

/-- **Format 1 $\eta$-$\mu$ reduction**: for `0 < η < 1`, `0 < μ`, `0 < Ω`, and `0 < γ`,
`akmShadowedPDFReal 2 ((1 - η) / (2 * η)) (2 * μ) μ Ω γ = etaMuPDFReal η μ Ω γ`. -/
theorem akmShadowedPDFReal_eta_mu_eq {η μ Ω γ : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hμ : 0 < μ) (hΩ : 0 < Ω) (hγ : 0 < γ) :
    akmShadowedPDFReal 2 ((1 - η) / (2 * η)) (2 * μ) μ Ω γ = etaMuPDFReal η μ Ω γ := by
  set κ := (1 - η) / (2 * η); set h := (1 + η) ^ 2 / (4 * η); set H := (1 - η ^ 2) / (4 * η)
  have hκ : 0 ≤ κ := div_nonneg (sub_nonneg.mpr hη1.le) (by positivity)
  have h2μ : 0 < 2 * μ := by positivity
  have hh : 0 < h := by dsimp [h]; positivity
  have hH : 0 < H := div_pos (by nlinarith) (by positivity)
  have hd : akmShadowedScale 2 κ (2 * μ) μ = η / (μ * (1 + η)) := by
    rw [akmShadowedScale_two_eq hκ h2μ hμ]; dsimp [κ]
    field_simp [hη0.ne', hμ.ne', (by positivity : 1 + η ≠ 0)]; ring
  have hmκ : (2 * μ) * κ + μ = μ / η := by dsimp [κ]; field_simp [hη0.ne']; ring
  have hA1 : akmShadowedCoeffA1 2 κ (2 * μ) μ Ω =
      μ ^ (2 * μ) * 4 ^ μ * h ^ μ / (Real.Gamma (2 * μ) * Ω ^ (2 * μ)) := by
    rw [akmShadowedCoeffA1_def, hd, hmκ, show (2 : ℝ) * (2 * μ) / 2 = 2 * μ by ring,
      Real.rpow_neg hΩ.le, Real.div_rpow hη0.le (by positivity),
      Real.mul_rpow hμ.le (by positivity), Real.div_rpow hμ.le hη0.le]
    have hpow_mul : (1 + η) ^ (2 * μ) = 4 ^ μ * h ^ μ * η ^ μ := by
      have h4h : 4 * h * η = (1 + η) ^ 2 := by dsimp [h]; field_simp [hη0.ne']
      rw [← Real.mul_rpow (by norm_num) hh.le, ← Real.mul_rpow (by positivity) hη0.le, h4h,
        ← Real.rpow_natCast (1 + η) 2, ← Real.rpow_mul (by positivity)]
      congr 1
    rw [hpow_mul, show (2 * μ : ℝ) = μ + μ by ring, Real.rpow_add hμ, Real.rpow_add hη0]
    field_simp [(Real.rpow_pos_of_pos hμ μ).ne', (Real.rpow_pos_of_pos hη0 μ).ne',
      (Real.rpow_pos_of_pos hΩ (μ + μ)).ne', (Real.Gamma_pos_of_pos h2μ).ne']
  have hA2 : akmShadowedCoeffA2 2 κ (2 * μ) μ Ω = μ * (1 + η) / (η * Ω) := by
    rw [akmShadowedCoeffA2_def, hd, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    field_simp [hη0.ne', hμ.ne', (by positivity : 1 + η ≠ 0), hΩ.ne']
  have hA3 : akmShadowedCoeffA3 2 κ (2 * μ) μ Ω = 4 * μ * H / Ω := by
    rw [akmShadowedCoeffA3_def, hd, hmκ, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    dsimp [κ, H]; field_simp [hη0.ne', hμ.ne', (by positivity : 1 + η ≠ 0), hΩ.ne']; ring
  rw [akmShadowedPDFReal_def, etaMuPDFReal_def]
  simp only [two_pos, hκ, h2μ, hμ, hΩ, hγ, hη0, hη1, and_self, ↓reduceIte]
  set z := 2 * μ * H * γ / Ω
  have hkum_arg : akmShadowedCoeffA3 2 κ (2 * μ) μ Ω * γ ^ ((2 : ℝ) / 2) = 2 * z := by
    rw [hA3, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]; dsimp [z]; ring
  rw [hkum_arg, Real.kummerM_re_half_eq_exp_mul_besselI hμ (by positivity), hA1, hA2,
    show (2 : ℝ) * (2 * μ) / 2 - 1 = 2 * μ - 1 by ring,
    show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  have hexp : Real.exp (-(μ * (1 + η) / (η * Ω)) * γ) * Real.exp z =
      Real.exp (-2 * μ * h * γ / Ω) := by
    rw [← Real.exp_add]; congr 1; dsimp [h, H, z]; field_simp [hη0.ne', hΩ.ne']; ring
  have hz2_pow : (z / 2) ^ (1 / 2 - μ) =
      Ω ^ (μ - 1 / 2) / (μ ^ (μ - 1 / 2) * H ^ (μ - 1 / 2)) * γ ^ (1 / 2 - μ) := by
    rw [show z / 2 = (μ * H / Ω) * γ by dsimp [z]; ring, Real.mul_rpow (by positivity) hγ.le,
      show (1 / 2 - μ : ℝ) = -(μ - 1 / 2) by ring, Real.rpow_neg (by positivity),
      Real.div_rpow (by positivity) hΩ.le, Real.mul_rpow hμ.le hH.le, inv_div]
  have hγ_pow : γ ^ (2 * μ - 1) * γ ^ (1 / 2 - μ) = γ ^ (μ - 1 / 2) := by
    rw [← Real.rpow_add hγ]; congr 1; ring
  have hΓμ_ne := (Real.Gamma_pos_of_pos hμ).ne'
  have hΓ2μ_ne := (Real.Gamma_pos_of_pos h2μ).ne'
  have hcoeff : (μ ^ (2 * μ) * 4 ^ μ * h ^ μ / (Real.Gamma (2 * μ) * Ω ^ (2 * μ))) *
        (Real.Gamma (μ + 1 / 2) * (Ω ^ (μ - 1 / 2) / (μ ^ (μ - 1 / 2) * H ^ (μ - 1 / 2)))) =
      2 * Real.sqrt Real.pi * μ ^ (μ + 1 / 2) * h ^ μ /
        (Real.Gamma μ * H ^ (μ - 1 / 2) * Ω ^ (μ + 1 / 2)) := by
    have h42 : (4 : ℝ) ^ μ * (2 : ℝ) ^ (1 - 2 * μ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add two_pos, show 2 * μ + (1 - 2 * μ) = 1 by ring, Real.rpow_one]
    have hΓh : Real.Gamma (μ + 1 / 2) =
        Real.Gamma (2 * μ) * 2 ^ (1 - 2 * μ) * Real.sqrt Real.pi / Real.Gamma μ :=
      (eq_div_iff hΓμ_ne).mpr (by rw [mul_comm]; exact Real.Gamma_mul_Gamma_add_half μ)
    have hμ_s : μ ^ (2 * μ) = μ ^ (μ + 1 / 2) * μ ^ (μ - 1 / 2) := by
      rw [← Real.rpow_add hμ]; congr 1; ring
    have hΩ_s : Ω ^ (2 * μ) = Ω ^ (μ + 1 / 2) * Ω ^ (μ - 1 / 2) := by
      rw [← Real.rpow_add hΩ]; congr 1; ring
    rw [hμ_s, hΩ_s, hΓh]
    calc (μ ^ (μ + 1 / 2) * μ ^ (μ - 1 / 2) * 4 ^ μ * h ^ μ /
            (Real.Gamma (2 * μ) * (Ω ^ (μ + 1 / 2) * Ω ^ (μ - 1 / 2)))) *
          (Real.Gamma (2 * μ) * 2 ^ (1 - 2 * μ) * Real.sqrt Real.pi / Real.Gamma μ *
            (Ω ^ (μ - 1 / 2) / (μ ^ (μ - 1 / 2) * H ^ (μ - 1 / 2))))
        = (4 ^ μ * (2 : ℝ) ^ (1 - 2 * μ)) * Real.sqrt Real.pi * μ ^ (μ + 1 / 2) * h ^ μ /
            (Real.Gamma μ * H ^ (μ - 1 / 2) * Ω ^ (μ + 1 / 2)) := by
          field_simp [hΓμ_ne, hΓ2μ_ne, (Real.rpow_pos_of_pos hμ _).ne',
            (Real.rpow_pos_of_pos hH _).ne', (Real.rpow_pos_of_pos hΩ _).ne']
      _ = _ := by rw [h42]
  calc μ ^ (2 * μ) * 4 ^ μ * h ^ μ / (Real.Gamma (2 * μ) * Ω ^ (2 * μ)) * γ ^ (2 * μ - 1) *
        Real.exp (-(μ * (1 + η) / (η * Ω)) * γ) *
        (Real.exp z * Real.Gamma (μ + 1 / 2) * (z / 2) ^ (1 / 2 - μ) *
          Real.besselI (μ - 1 / 2) z)
      = (μ ^ (2 * μ) * 4 ^ μ * h ^ μ / (Real.Gamma (2 * μ) * Ω ^ (2 * μ)) *
          (Real.Gamma (μ + 1 / 2) * (Ω ^ (μ - 1 / 2) / (μ ^ (μ - 1 / 2) * H ^ (μ - 1 / 2))))) *
          (γ ^ (2 * μ - 1) * γ ^ (1 / 2 - μ)) *
          (Real.exp (-(μ * (1 + η) / (η * Ω)) * γ) * Real.exp z) *
          Real.besselI (μ - 1 / 2) z := by rw [hz2_pow]; ring
    _ = _ := by rw [hcoeff, hγ_pow, hexp]

/-- **Nakagami-`m` boundary at `η = 1`**: at `η = 1`, the $\eta$-$\mu$ parameterization of
`akmShadowedPDFReal` reduces to the Gamma power density of a squared Nakagami-`2μ` envelope. -/
theorem akmShadowedPDFReal_eta_mu_one_eq_nakagami {μ Ω γ : ℝ}
    (hμ : 0 < μ) (hΩ : 0 < Ω) (hγ : 0 < γ) :
    akmShadowedPDFReal 2 ((1 - 1) / (2 * 1)) (2 * μ) μ Ω γ =
      (2 * μ / Ω) ^ (2 * μ) / Real.Gamma (2 * μ) * γ ^ (2 * μ - 1) *
        Real.exp (-(2 * μ / Ω) * γ) := by
  rw [show (1 - 1 : ℝ) / (2 * 1) = 0 by norm_num]
  exact akmShadowedPDFReal_nakagami (by positivity) hμ hΩ hγ

/-! ### Section 3: $(\alpha\text{-}\kappa\text{-}\mu)$ and $(\kappa\text{-}\mu)$ limits as `x → ∞`
-/

private lemma one_le_kummerM_ofReal_re {a b w : ℝ} (ha : 0 < a) (hb : 0 < b) (hw : 0 ≤ w) :
    1 ≤ (Complex.kummerM (a : ℂ) (b : ℂ) (w : ℂ)).re := by
  have hsum := Real.kummerM_ofReal_re_hasSum (a := a) (b := b) (w := w) hb
  have hle := hsum.summable.le_tsum 0 fun n _ ↦ by
    have h1 := ascPochhammer_pos n a ha; have h2 := ascPochhammer_pos n b hb; positivity
  rw [hsum.tsum_eq] at hle; simpa using hle

private lemma one_le_hypergeometric0F1_ofReal_re {b w : ℝ} (hb : 0 < b) (hw : 0 ≤ w) :
    1 ≤ (Complex.hypergeometric0F1 (b : ℂ) (w : ℂ)).re := by
  have hsum := Complex.hasSum_hypergeometric0F1_ofReal (fun n ↦ by positivity) w
  have hle := hsum.summable.le_tsum 0 fun n _ ↦ by have h1 := ascPochhammer_pos n b hb; positivity
  rw [hsum.tsum_eq] at hle; simpa using hle

private lemma kummerM_add_one_left_ofReal_re {μ w : ℝ} (hμ : 0 < μ) :
    (Complex.kummerM ((μ + 1 : ℝ) : ℂ) (μ : ℂ) (w : ℂ)).re = Real.exp w * (1 + w / μ) := by
  have hμC : ∀ n : ℕ, (μ : ℂ) + n ≠ 0 := fun n ↦ by exact_mod_cast (by positivity : μ + n ≠ 0)
  have htr := Complex.kummerM_kummer_transform ((μ : ℂ) + 1) hμC (w : ℂ)
  have hneg : Complex.kummerM (-1 : ℂ) (μ : ℂ) (-(w : ℂ)) = 1 + (w : ℂ) / (μ : ℂ) := by
    rw [Complex.kummerM_def, tsum_eq_sum (s := range 2)]
    · simp only [sum_range_succ, sum_range_zero, zero_add, Nat.factorial_zero, Nat.cast_one,
        pow_zero, Nat.factorial_one, pow_one, ascPochhammer_zero, ascPochhammer_one,
        Polynomial.eval_one, Polynomial.eval_X, mul_one, div_one]
      field_simp [Complex.ofReal_ne_zero.mpr hμ.ne']
    · intro n hn; simp only [mem_range, not_lt] at hn
      have h0 : (ascPochhammer ℂ n).eval (-1 : ℂ) = 0 := by
        rw [ascPochhammer_eval_eq_zero_iff]; exact ⟨1, hn, by norm_num⟩
      simp [h0]
  rw [show (μ : ℂ) - ((μ : ℂ) + 1) = (-1 : ℂ) by ring, hneg] at htr
  rw [show ((μ + 1 : ℝ) : ℂ) = (μ : ℂ) + 1 by push_cast; ring, htr, ← Complex.ofReal_exp,
    ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_add, ← Complex.ofReal_mul,
    Complex.ofReal_re]

/-- Limiting scale constant `d_∞(α, κ, μ) = lim_{x → ∞} d(α, κ, μ, x)` for the
$(\alpha\text{-}\kappa\text{-}\mu)$ fading model, extended by `0` outside
`{0 < α, 0 ≤ κ, 0 < μ}`. -/
def alphaKappaMuScale (α κ μ : ℝ) : ℝ :=
  if 0 < α ∧ 0 ≤ κ ∧ 0 < μ then
    ((Real.exp (μ * κ) * Real.Gamma μ) / (Real.Gamma (μ + 2 / α) *
      (Complex.kummerM ((μ + 2 / α : ℝ) : ℂ) (μ : ℂ) ((μ * κ : ℝ) : ℂ)).re)) ^ (α / 2)
  else 0

/-- Unfolding formula for `ProbabilityTheory.alphaKappaMuScale`. -/
theorem alphaKappaMuScale_def (α κ μ : ℝ) :
    alphaKappaMuScale α κ μ =
      if 0 < α ∧ 0 ≤ κ ∧ 0 < μ then
        ((Real.exp (μ * κ) * Real.Gamma μ) / (Real.Gamma (μ + 2 / α) *
          (Complex.kummerM ((μ + 2 / α : ℝ) : ℂ) (μ : ℂ) ((μ * κ : ℝ) : ℂ)).re)) ^ (α / 2)
      else 0 := by rfl

/-- Strict positivity of `ProbabilityTheory.alphaKappaMuScale` on its parameter domain. -/
theorem alphaKappaMuScale_pos {α κ μ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hμ : 0 < μ) :
    0 < alphaKappaMuScale α κ μ := by
  rw [alphaKappaMuScale_def]; simp only [hα, hκ, hμ, and_self, ↓reduceIte]
  have hM : 0 < (Complex.kummerM ((μ + 2 / α : ℝ) : ℂ) (μ : ℂ) ((μ * κ : ℝ) : ℂ)).re :=
    lt_of_lt_of_le zero_lt_one (one_le_kummerM_ofReal_re (by positivity) hμ (by positivity))
  have hΓ1 : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ
  have hΓ2 : 0 < Real.Gamma (μ + 2 / α) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Closed form of `ProbabilityTheory.alphaKappaMuScale` at `α = 2`. -/
theorem alphaKappaMuScale_two_eq {κ μ : ℝ} (hκ : 0 ≤ κ) (hμ : 0 < μ) :
    alphaKappaMuScale 2 κ μ = (μ * (1 + κ))⁻¹ := by
  rw [alphaKappaMuScale_def]; simp only [two_pos, hκ, hμ, and_self, ↓reduceIte]
  rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, kummerM_add_one_left_ofReal_re hμ,
    Real.Gamma_add_one hμ.ne', show 1 + μ * κ / μ = 1 + κ by field_simp [hμ.ne']]
  field_simp [(Real.Gamma_pos_of_pos hμ).ne', (Real.exp_pos _).ne', hμ.ne',
    (by positivity : 1 + κ ≠ 0)]

/-- Real-valued probability density function of the $(\alpha\text{-}\kappa\text{-}\mu)$ power SNR
distribution on `(0, ∞)` for `0 < α`, `0 ≤ κ`, `0 < μ`, `0 < Ω`, expressed via
`Complex.hypergeometric0F1` so it remains valid at `κ = 0`, and extended by `0` elsewhere. -/
def alphaKappaMuPDFReal (α κ μ Ω γ : ℝ) : ℝ :=
  if 0 < α ∧ 0 ≤ κ ∧ 0 < μ ∧ 0 < Ω ∧ 0 < γ then
    let d := alphaKappaMuScale α κ μ
    (α * Real.exp (-μ * κ) / (2 * d ^ μ * Real.Gamma μ * Ω ^ (α * μ / 2))) *
      γ ^ (α * μ / 2 - 1) * Real.exp (-γ ^ (α / 2) / (d * Ω ^ (α / 2))) *
      (Complex.hypergeometric0F1 (μ : ℂ)
        ((μ * κ * γ ^ (α / 2) / (d * Ω ^ (α / 2)) : ℝ) : ℂ)).re
  else 0

/-- Unfolding formula for `ProbabilityTheory.alphaKappaMuPDFReal`. -/
theorem alphaKappaMuPDFReal_def (α κ μ Ω γ : ℝ) :
    alphaKappaMuPDFReal α κ μ Ω γ =
      if 0 < α ∧ 0 ≤ κ ∧ 0 < μ ∧ 0 < Ω ∧ 0 < γ then
        let d := alphaKappaMuScale α κ μ
        (α * Real.exp (-μ * κ) / (2 * d ^ μ * Real.Gamma μ * Ω ^ (α * μ / 2))) *
          γ ^ (α * μ / 2 - 1) * Real.exp (-γ ^ (α / 2) / (d * Ω ^ (α / 2))) *
          (Complex.hypergeometric0F1 (μ : ℂ)
            ((μ * κ * γ ^ (α / 2) / (d * Ω ^ (α / 2)) : ℝ) : ℂ)).re
      else 0 := by rfl

/-- Origin evaluation `alphaKappaMuPDFReal α κ μ Ω 0 = 0`. -/
@[simp, grind =]
theorem alphaKappaMuPDFReal_zero (α κ μ Ω : ℝ) : alphaKappaMuPDFReal α κ μ Ω 0 = 0 := by
  simp [alphaKappaMuPDFReal_def]

/-- Vanishing of `ProbabilityTheory.alphaKappaMuPDFReal` on `γ ≤ 0`. -/
theorem alphaKappaMuPDFReal_of_nonpos {α κ μ Ω γ : ℝ} (hγ : γ ≤ 0) :
    alphaKappaMuPDFReal α κ μ Ω γ = 0 := by
  rw [alphaKappaMuPDFReal_def]; split_ifs with h <;> [linarith [h.2.2.2.2]; rfl]

/-- Strict positivity of `ProbabilityTheory.alphaKappaMuPDFReal` on its parameter and support
domain. -/
theorem alphaKappaMuPDFReal_pos {α κ μ Ω γ : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hμ : 0 < μ) (hΩ : 0 < Ω) (hγ : 0 < γ) :
    0 < alphaKappaMuPDFReal α κ μ Ω γ := by
  rw [alphaKappaMuPDFReal_def]; simp only [hα, hκ, hμ, hΩ, hγ, and_self, ↓reduceIte]
  have hd := alphaKappaMuScale_pos hα hκ hμ
  have hΓ := Real.Gamma_pos_of_pos hμ
  have hF : 0 < (Complex.hypergeometric0F1 (μ : ℂ)
      ((μ * κ * γ ^ (α / 2) / (alphaKappaMuScale α κ μ * Ω ^ (α / 2)) : ℝ) : ℂ)).re :=
    lt_of_lt_of_le zero_lt_one (one_le_hypergeometric0F1_ofReal_re hμ (by positivity))
  positivity

/-- **Bessel-$I$ representation of the $(\alpha\text{-}\kappa\text{-}\mu)$ density**: for
`0 < α`, `0 < κ`, `0 < μ`, `0 < Ω`, and `0 < γ`, `alphaKappaMuPDFReal` equals the
Fraidenraich–Yacoub modified Bessel density. -/
theorem alphaKappaMuPDFReal_eq_besselI {α κ μ Ω γ : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hμ : 0 < μ) (hΩ : 0 < Ω) (hγ : 0 < γ) :
    alphaKappaMuPDFReal α κ μ Ω γ =
      let d := alphaKappaMuScale α κ μ
      α * Real.exp (-μ * κ) /
        (2 * (μ * κ) ^ ((μ - 1) / 2) * d ^ ((μ + 1) / 2) * Ω ^ (α * (μ + 1) / 4)) *
        γ ^ (α * (μ + 1) / 4 - 1) * Real.exp (-γ ^ (α / 2) / (d * Ω ^ (α / 2))) *
        Real.besselI (μ - 1) (2 * Real.sqrt (μ * κ / d) * (γ / Ω) ^ (α / 4)) := by
  rw [alphaKappaMuPDFReal_def]; simp only [hα, hκ.le, hμ, hΩ, hγ, and_self, ↓reduceIte]
  set d := alphaKappaMuScale α κ μ
  have hd : 0 < d := alphaKappaMuScale_pos hα hκ.le hμ
  set w := μ * κ * γ ^ (α / 2) / (d * Ω ^ (α / 2))
  have hw : 0 < w := by positivity
  set y := 2 * Real.sqrt (μ * κ / d) * (γ / Ω) ^ (α / 4)
  have hy : 0 < y := by positivity
  have hy2_sq : (y / 2) ^ 2 = w := by
    have hpow2 : ((γ / Ω) ^ (α / 4)) ^ 2 = γ ^ (α / 2) / Ω ^ (α / 2) := by
      rw [← Real.rpow_natCast ((γ / Ω) ^ (α / 4)) 2, ← Real.rpow_mul (by positivity),
        show α / 4 * (2 : ℕ) = α / 2 by push_cast; ring, Real.div_rpow hγ.le hΩ.le]
    rw [show y / 2 = Real.sqrt (μ * κ / d) * (γ / Ω) ^ (α / 4) by dsimp [y]; ring,
      mul_pow, Real.sq_sqrt (by positivity), hpow2]; dsimp [w]; ring
  have hμC : ∀ n : ℕ, (μ : ℂ) + n ≠ 0 := fun n ↦ by exact_mod_cast (by positivity : μ + n ≠ 0)
  have h0F1 : (Complex.hypergeometric0F1 (μ : ℂ) (w : ℂ)).re =
      Real.Gamma μ * (y / 2) ^ (1 - μ) * Real.besselI (μ - 1) y := by
    rw [Complex.hypergeometric0F1_eq_Gamma_mul_regularizedHGFun hμC (w : ℂ), Complex.Gamma_ofReal,
      ← hy2_sq, show (((y / 2) ^ 2 : ℝ) : ℂ) = ((y / 2) ^ 2 : ℝ) by rfl,
      Complex.re_ofReal_mul, Real.besselI_eq_rpow_mul, show μ - 1 + 1 = μ by ring]
    have hpow : (y / 2) ^ (1 - μ) * (y / 2) ^ (μ - 1) = 1 := by
      rw [← Real.rpow_add (half_pos hy), show (1 - μ) + (μ - 1) = 0 by ring, Real.rpow_zero]
    set R := (Complex.regularizedHGFun 0 {(μ : ℂ)} ((y / 2) ^ 2 : ℝ)).re
    rw [show Real.Gamma μ * R = Real.Gamma μ * (((y / 2) ^ (1 - μ) * (y / 2) ^ (μ - 1)) * R) by
      rw [hpow, one_mul]]
    ring
  have hy2_eq : (y / 2) ^ (1 - μ) = ((μ * κ) ^ ((μ - 1) / 2))⁻¹ *
      d ^ ((μ - 1) / 2) * Ω ^ (α * (μ - 1) / 4) * γ ^ (α * (1 - μ) / 4) := by
    have hsq : y / 2 = w ^ (1 / 2 : ℝ) := by
      rw [← hy2_sq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (half_pos hy).le]
    rw [hsq, ← Real.rpow_mul hw.le, show (1 / 2 : ℝ) * (1 - μ) = (1 - μ) / 2 by ring]
    dsimp [w]
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hd.le (by positivity),
      ← Real.rpow_mul hγ.le, ← Real.rpow_mul hΩ.le, div_eq_mul_inv, mul_inv,
      show (μ * κ) ^ ((1 - μ) / 2) = ((μ * κ) ^ ((μ - 1) / 2))⁻¹ by
        rw [← Real.rpow_neg (by positivity)]; congr 1; ring,
      show (d ^ ((1 - μ) / 2))⁻¹ = d ^ ((μ - 1) / 2) by rw [← Real.rpow_neg hd.le]; congr 1; ring,
      show (Ω ^ (α / 2 * ((1 - μ) / 2)))⁻¹ = Ω ^ (α * (μ - 1) / 4) by
        rw [← Real.rpow_neg hΩ.le]; congr 1; ring,
      show α / 2 * ((1 - μ) / 2) = α * (1 - μ) / 4 by ring]
    ring
  have hd_s : d ^ μ = d ^ ((μ + 1) / 2) * d ^ ((μ - 1) / 2) := by
    rw [← Real.rpow_add hd]; congr 1; ring
  have hΩ_s : Ω ^ (α * μ / 2) = Ω ^ (α * (μ + 1) / 4) * Ω ^ (α * (μ - 1) / 4) := by
    rw [← Real.rpow_add hΩ]; congr 1; ring
  have hγ_s : γ ^ (α * μ / 2 - 1) * γ ^ (α * (1 - μ) / 4) = γ ^ (α * (μ + 1) / 4 - 1) := by
    rw [← Real.rpow_add hγ]; congr 1; ring
  have hmk_ne : (μ * κ) ^ ((μ - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  rw [h0F1, hy2_eq, hd_s, hΩ_s]
  calc α * Real.exp (-μ * κ) / (2 * (d ^ ((μ + 1) / 2) * d ^ ((μ - 1) / 2)) *
          Real.Gamma μ * (Ω ^ (α * (μ + 1) / 4) * Ω ^ (α * (μ - 1) / 4))) *
        γ ^ (α * μ / 2 - 1) * Real.exp (-γ ^ (α / 2) / (d * Ω ^ (α / 2))) *
        (Real.Gamma μ * (((μ * κ) ^ ((μ - 1) / 2))⁻¹ * d ^ ((μ - 1) / 2) *
          Ω ^ (α * (μ - 1) / 4) * γ ^ (α * (1 - μ) / 4)) * Real.besselI (μ - 1) y)
      = α * Real.exp (-μ * κ) /
          (2 * (μ * κ) ^ ((μ - 1) / 2) * d ^ ((μ + 1) / 2) * Ω ^ (α * (μ + 1) / 4)) *
          (γ ^ (α * μ / 2 - 1) * γ ^ (α * (1 - μ) / 4)) *
          Real.exp (-γ ^ (α / 2) / (d * Ω ^ (α / 2))) * Real.besselI (μ - 1) y := by
        field_simp [(Real.Gamma_pos_of_pos hμ).ne', (Real.rpow_pos_of_pos hd _).ne',
          (Real.rpow_pos_of_pos hΩ _).ne', hmk_ne]
    _ = _ := by rw [hγ_s]

/-- Real-valued probability density function of Yacoub's $\kappa$-$\mu$ power SNR distribution
on `(0, ∞)` for `0 < κ`, `0 < μ`, `0 < Ω`, extended by `0` elsewhere. -/
def kappaMuPDFReal (κ μ Ω γ : ℝ) : ℝ :=
  if 0 < κ ∧ 0 < μ ∧ 0 < Ω ∧ 0 < γ then
    μ * (1 + κ) ^ ((μ + 1) / 2) * Real.exp (-μ * κ) /
      (κ ^ ((μ - 1) / 2) * Ω ^ ((μ + 1) / 2)) *
      γ ^ ((μ - 1) / 2) * Real.exp (-μ * (1 + κ) * γ / Ω) *
      Real.besselI (μ - 1) (2 * μ * Real.sqrt (κ * (1 + κ) * γ / Ω))
  else 0

/-- Unfolding formula for `ProbabilityTheory.kappaMuPDFReal`. -/
theorem kappaMuPDFReal_def (κ μ Ω γ : ℝ) :
    kappaMuPDFReal κ μ Ω γ =
      if 0 < κ ∧ 0 < μ ∧ 0 < Ω ∧ 0 < γ then
        μ * (1 + κ) ^ ((μ + 1) / 2) * Real.exp (-μ * κ) /
          (κ ^ ((μ - 1) / 2) * Ω ^ ((μ + 1) / 2)) *
          γ ^ ((μ - 1) / 2) * Real.exp (-μ * (1 + κ) * γ / Ω) *
          Real.besselI (μ - 1) (2 * μ * Real.sqrt (κ * (1 + κ) * γ / Ω))
      else 0 := by rfl

/-- Origin evaluation `kappaMuPDFReal κ μ Ω 0 = 0`. -/
@[simp, grind =]
theorem kappaMuPDFReal_zero (κ μ Ω : ℝ) : kappaMuPDFReal κ μ Ω 0 = 0 := by
  simp [kappaMuPDFReal_def]

/-- Vanishing of `ProbabilityTheory.kappaMuPDFReal` on `γ ≤ 0`. -/
theorem kappaMuPDFReal_of_nonpos {κ μ Ω γ : ℝ} (hγ : γ ≤ 0) : kappaMuPDFReal κ μ Ω γ = 0 := by
  rw [kappaMuPDFReal_def]; split_ifs with h <;> [linarith [h.2.2.2]; rfl]

/-- Strict positivity of `ProbabilityTheory.kappaMuPDFReal` on its parameter and support domain.
-/
theorem kappaMuPDFReal_pos {κ μ Ω γ : ℝ}
    (hκ : 0 < κ) (hμ : 0 < μ) (hΩ : 0 < Ω) (hγ : 0 < γ) :
    0 < kappaMuPDFReal κ μ Ω γ := by
  rw [kappaMuPDFReal_def]; simp only [hκ, hμ, hΩ, hγ, and_self, ↓reduceIte]
  have hI : 0 < Real.besselI (μ - 1) (2 * μ * Real.sqrt (κ * (1 + κ) * γ / Ω)) :=
    Real.besselI_pos (by linarith) (by positivity)
  positivity

/-- Identification of Yacoub's $\kappa$-$\mu$ power density as the `α = 2` specialization of
`ProbabilityTheory.alphaKappaMuPDFReal` for `0 < κ`. -/
theorem kappaMuPDFReal_eq_alphaKappaMuPDFReal {κ μ Ω γ : ℝ} (hκ : 0 < κ) :
    kappaMuPDFReal κ μ Ω γ = alphaKappaMuPDFReal 2 κ μ Ω γ := by
  by_cases h : 0 < μ ∧ 0 < Ω ∧ 0 < γ
  · rcases h with ⟨hμ, hΩ, hγ⟩
    rw [alphaKappaMuPDFReal_eq_besselI two_pos hκ hμ hΩ hγ, kappaMuPDFReal_def]
    simp only [hκ, hμ, hΩ, hγ, and_self, ↓reduceIte, alphaKappaMuScale_two_eq hκ.le hμ]
    have hμ_diff : μ ^ ((μ + 1) / 2) / μ ^ ((μ - 1) / 2) = μ := by
      rw [← Real.rpow_sub hμ, show (μ + 1) / 2 - (μ - 1) / 2 = 1 by ring, Real.rpow_one]
    have harg : 2 * Real.sqrt (μ * κ / (μ * (1 + κ))⁻¹) * (γ / Ω) ^ ((2 : ℝ) / 4) =
        2 * μ * Real.sqrt (κ * (1 + κ) * γ / Ω) := by
      rw [show μ * κ / (μ * (1 + κ))⁻¹ = μ ^ 2 * (κ * (1 + κ)) by rw [div_inv_eq_mul]; ring,
        show (γ / Ω) ^ ((2 : ℝ) / 4) = Real.sqrt (γ / Ω) by
          rw [show (2 : ℝ) / 4 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow],
        Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ.le, mul_assoc, mul_assoc,
        ← Real.sqrt_mul (by positivity), show κ * (1 + κ) * (γ / Ω) = κ * (1 + κ) * γ / Ω by ring]
      ring
    have hexp : -γ ^ ((2 : ℝ) / 2) / ((μ * (1 + κ))⁻¹ * Ω ^ ((2 : ℝ) / 2)) =
        -μ * (1 + κ) * γ / Ω := by
      rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Real.rpow_one]; field_simp [hΩ.ne']
    rw [harg, hexp, show (2 : ℝ) * (μ + 1) / 4 = (μ + 1) / 2 by ring,
      show (μ + 1) / 2 - 1 = (μ - 1) / 2 by ring, Real.inv_rpow (by positivity),
      Real.mul_rpow hμ.le hκ.le, Real.mul_rpow hμ.le (by positivity)]
    nth_rw 1 [← hμ_diff]
    field_simp [(Real.rpow_pos_of_pos hμ _).ne', (Real.rpow_pos_of_pos hκ _).ne',
      (Real.rpow_pos_of_pos (by positivity : 0 < 1 + κ) _).ne', (Real.rpow_pos_of_pos hΩ _).ne']
  · rw [kappaMuPDFReal_def, alphaKappaMuPDFReal_def]
    simp only [show ¬ (0 < κ ∧ 0 < μ ∧ 0 < Ω ∧ 0 < γ) from fun x ↦ h ⟨x.2.1, x.2.2⟩,
      show ¬ (0 < (2 : ℝ) ∧ 0 ≤ κ ∧ 0 < μ ∧ 0 < Ω ∧ 0 < γ) from fun x ↦ h ⟨x.2.2.1, x.2.2.2⟩,
      ↓reduceIte]

private lemma tendsto_add_div_rpow_exp {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun x : ℝ ↦ (a + x) ^ x / x ^ x) atTop (𝓝 (Real.exp a)) := by
  refine (Real.tendsto_one_add_div_rpow_exp a).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [← Real.div_rpow (by linarith) hx.le]; congr 1; field_simp [hx.ne']; ring

/-- **Convergence of the scale constant `akmShadowedScale` as `x → ∞`**:
`akmShadowedScale α κ μ x → alphaKappaMuScale α κ μ` as `x → ∞`. -/
theorem tendsto_akmShadowedScale_atTop (α κ μ : ℝ) :
    Tendsto (fun x : ℝ ↦ akmShadowedScale α κ μ x)
      atTop (𝓝 (alphaKappaMuScale α κ μ)) := by
  by_cases hp : 0 < α ∧ 0 ≤ κ ∧ 0 < μ
  · rcases hp with ⟨hα, hκ, hμ⟩
    have hnum_lim := (tendsto_add_div_rpow_exp (mul_nonneg hμ.le hκ)).mul_const (Real.Gamma μ)
    have hden_lim := (Real.tendsto_ordinaryHypergeometric_div_atTop
      (w := μ * κ) (β := μ + 2 / α) (μ := μ)
      (mul_nonneg hμ.le hκ) (by positivity) hμ).const_mul (Real.Gamma (μ + 2 / α))
    have hM : 0 < (Complex.kummerM ((μ + 2 / α : ℝ) : ℂ) (μ : ℂ) ((μ * κ : ℝ) : ℂ)).re :=
      lt_of_lt_of_le zero_lt_one (one_le_kummerM_ofReal_re (by positivity) hμ (by positivity))
    have hΓ1 : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ
    have hΓ2 : 0 < Real.Gamma (μ + 2 / α) := Real.Gamma_pos_of_pos (by positivity)
    have hden_ne : Real.Gamma (μ + 2 / α) *
        (Complex.kummerM ((μ + 2 / α : ℝ) : ℂ) (μ : ℂ) ((μ * κ : ℝ) : ℂ)).re ≠ 0 := by positivity
    have hbase_pos : 0 < (Real.exp (μ * κ) * Real.Gamma μ) / (Real.Gamma (μ + 2 / α) *
        (Complex.kummerM ((μ + 2 / α : ℝ) : ℂ) (μ : ℂ) ((μ * κ : ℝ) : ℂ)).re) := by positivity
    have hrpow_lim : Tendsto
        (fun x : ℝ ↦ (((μ * κ + x) ^ x / x ^ x * Real.Gamma μ) / (Real.Gamma (μ + 2 / α) *
            ordinaryHypergeometric x (μ + 2 / α) μ (μ * κ / (μ * κ + x)))) ^ (α / 2))
        atTop (𝓝 (alphaKappaMuScale α κ μ)) := by
      rw [alphaKappaMuScale_def]; simp only [hα, hκ, hμ, and_self, ↓reduceIte]
      exact (Real.continuousAt_rpow_const _ (α / 2) (Or.inl hbase_pos.ne')).tendsto.comp
        (hnum_lim.div hden_lim hden_ne)
    refine hrpow_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [akmShadowedScale_def]; simp only [hα, hκ, hμ, hx, and_self, ↓reduceIte]; congr 1; ring
  · refine tendsto_const_nhds.congr fun x ↦ ?_
    rw [akmShadowedScale_def, alphaKappaMuScale_def]
    have hL : ¬ (0 < α ∧ 0 ≤ κ ∧ 0 < μ ∧ 0 < x) := fun h ↦ hp ⟨h.1, h.2.1, h.2.2.1⟩
    simp only [hL, hp, ↓reduceIte]

/-- **Asymptotic $\alpha$-$\kappa$-$\mu$ limit of `akmShadowedPDFReal` as `x → ∞`**:
`akmShadowedPDFReal α κ μ x Ω γ → alphaKappaMuPDFReal α κ μ Ω γ` as `x → ∞`. -/
theorem tendsto_akmShadowedPDFReal_alpha_kappa_mu (α κ μ Ω γ : ℝ) :
    Tendsto (fun x : ℝ ↦ akmShadowedPDFReal α κ μ x Ω γ)
      atTop (𝓝 (alphaKappaMuPDFReal α κ μ Ω γ)) := by
  by_cases hp : 0 < α ∧ 0 ≤ κ ∧ 0 < μ ∧ 0 < Ω ∧ 0 < γ
  · rcases hp with ⟨hα, hκ, hμ, hΩ, hγ⟩
    set d₀ := alphaKappaMuScale α κ μ
    have hd₀ : 0 < d₀ := alphaKappaMuScale_pos hα hκ hμ
    have hd_lim := tendsto_akmShadowedScale_atTop α κ μ
    have hpow_lim := tendsto_add_div_rpow_exp (mul_nonneg hμ.le hκ)
    have hdμ_lim : Tendsto (fun x : ℝ ↦ (akmShadowedScale α κ μ x) ^ μ) atTop (𝓝 (d₀ ^ μ)) :=
      (Real.continuousAt_rpow_const d₀ μ (Or.inl hd₀.ne')).tendsto.comp hd_lim
    have hA1_lim : Tendsto (fun x : ℝ ↦ akmShadowedCoeffA1 α κ μ x Ω) atTop
        (𝓝 (α * Real.exp (-μ * κ) / (2 * d₀ ^ μ * Real.Gamma μ * Ω ^ (α * μ / 2)))) := by
      have hden_lim := ((hdμ_lim.const_mul 2).mul_const (Real.Gamma μ)).mul hpow_lim
      have hden_ne : 2 * d₀ ^ μ * Real.Gamma μ * Real.exp (μ * κ) ≠ 0 := by positivity
      have hq : Tendsto (fun x : ℝ ↦ (α * Ω ^ (-(α * μ / 2))) /
          (2 * (akmShadowedScale α κ μ x) ^ μ * Real.Gamma μ * ((μ * κ + x) ^ x / x ^ x)))
          atTop (𝓝 (α * Real.exp (-μ * κ) / (2 * d₀ ^ μ * Real.Gamma μ * Ω ^ (α * μ / 2)))) := by
        convert (tendsto_const_nhds (x := α * Ω ^ (-(α * μ / 2)))).div hden_lim hden_ne using 1
        rw [Real.rpow_neg hΩ.le, show -μ * κ = -(μ * κ) by ring, Real.exp_neg]
        field_simp [(Real.rpow_pos_of_pos hΩ (α * μ / 2)).ne', (Real.Gamma_pos_of_pos hμ).ne',
          hd₀.ne', (Real.rpow_pos_of_pos hd₀ μ).ne', (Real.exp_pos _).ne']
      refine hq.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [akmShadowedCoeffA1_def]; field_simp [(Real.rpow_pos_of_pos hx x).ne']
    have hA2_lim : Tendsto (fun x : ℝ ↦ akmShadowedCoeffA2 α κ μ x Ω) atTop
        (𝓝 (1 / (d₀ * Ω ^ (α / 2)))) := by
      simpa only [akmShadowedCoeffA2_def, Pi.div_def] using
        (tendsto_const_nhds (x := (1 : ℝ))).div (hd_lim.mul_const (Ω ^ (α / 2)))
          (by positivity : d₀ * Ω ^ (α / 2) ≠ 0)
    have hexp_lim : Tendsto (fun x : ℝ ↦ Real.exp (-akmShadowedCoeffA2 α κ μ x Ω * γ ^ (α / 2)))
        atTop (𝓝 (Real.exp (-γ ^ (α / 2) / (d₀ * Ω ^ (α / 2))))) :=
      Real.continuous_exp.continuousAt.tendsto.comp <| by
        simpa only [show -(1 / (d₀ * Ω ^ (α / 2))) * γ ^ (α / 2) =
          -γ ^ (α / 2) / (d₀ * Ω ^ (α / 2)) by ring] using (hA2_lim.neg).mul_const (γ ^ (α / 2))
    have hratio_lim : Tendsto (fun x : ℝ ↦ x / (μ * κ + x)) atTop (𝓝 1) := by
      have hden : Tendsto (fun x : ℝ ↦ (μ * κ) / x + (1 : ℝ)) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := μ * κ)).div_atTop tendsto_id).add
          (tendsto_const_nhds (x := (1 : ℝ)))
      refine (by simpa only [Pi.div_def, div_one] using
          (tendsto_const_nhds (x := (1 : ℝ))).div hden one_ne_zero :
          Tendsto (fun x : ℝ ↦ (1 : ℝ) / ((μ * κ) / x + 1)) atTop (𝓝 1)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; field_simp [hx.ne']
    set z₀ : ℝ := μ * κ * γ ^ (α / 2) / (d₀ * Ω ^ (α / 2))
    have hz_lim : Tendsto (fun x : ℝ ↦ ((μ * κ * (x / (μ * κ + x)) * γ ^ (α / 2) /
        (akmShadowedScale α κ μ x * Ω ^ (α / 2)) : ℝ) : ℂ)) atTop (𝓝 (z₀ : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp <|
        ((by simpa only [mul_one] using
          ((hratio_lim.const_mul (μ * κ)).mul_const (γ ^ (α / 2))) :
          Tendsto (fun x : ℝ ↦ μ * κ * (x / (μ * κ + x)) * γ ^ (α / 2))
            atTop (𝓝 (μ * κ * γ ^ (α / 2)))).div
          (hd_lim.mul_const _) (by positivity : d₀ * Ω ^ (α / 2) ≠ 0))
    have hμC : ∀ n : ℕ, (μ : ℂ) + n ≠ 0 := fun n ↦ by exact_mod_cast (by positivity : μ + n ≠ 0)
    have hkum_lim : Tendsto (fun x : ℝ ↦ (Complex.kummerM (x : ℂ) (μ : ℂ)
        ((akmShadowedCoeffA3 α κ μ x Ω * γ ^ (α / 2) : ℝ) : ℂ)).re)
        atTop (𝓝 (Complex.hypergeometric0F1 (μ : ℂ) (z₀ : ℂ)).re) := by
      refine (Complex.continuous_re.continuousAt.tendsto.comp
        (Complex.tendsto_kummerM_ofReal_div_atTop' hμC hz_lim)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      dsimp only [Function.comp_apply]; congr 2
      rw [akmShadowedCoeffA3_def, ← Complex.ofReal_div]; congr 1
      field_simp [hx.ne', (by positivity : μ * κ + x ≠ 0)]
    have hprod_lim : Tendsto (fun x : ℝ ↦ akmShadowedCoeffA1 α κ μ x Ω * γ ^ (α * μ / 2 - 1) *
        Real.exp (-akmShadowedCoeffA2 α κ μ x Ω * γ ^ (α / 2)) *
        (Complex.kummerM (x : ℂ) (μ : ℂ)
          ((akmShadowedCoeffA3 α κ μ x Ω * γ ^ (α / 2) : ℝ) : ℂ)).re)
        atTop (𝓝 (alphaKappaMuPDFReal α κ μ Ω γ)) := by
      rw [alphaKappaMuPDFReal_def]; simp only [hα, hκ, hμ, hΩ, hγ, and_self, ↓reduceIte]
      exact (((hA1_lim.mul_const _).mul hexp_lim).mul hkum_lim)
    refine hprod_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [akmShadowedPDFReal_def]; simp only [hα, hκ, hμ, hx, hΩ, hγ, and_self, ↓reduceIte]
  · refine tendsto_const_nhds.congr fun x ↦ ?_
    rw [akmShadowedPDFReal_def, alphaKappaMuPDFReal_def]
    simp only [show ¬ (0 < α ∧ 0 ≤ κ ∧ 0 < μ ∧ 0 < x ∧ 0 < Ω ∧ 0 < γ) from
      fun h ↦ hp ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, hp, ↓reduceIte]

/-- **Asymptotic $\kappa$-$\mu$ limit of `akmShadowedPDFReal` as `x → ∞`**: for `0 < κ`,
`akmShadowedPDFReal 2 κ μ x Ω γ → kappaMuPDFReal κ μ Ω γ` as `x → ∞`. -/
theorem tendsto_akmShadowedPDFReal_kappa_mu {κ : ℝ} (hκ : 0 < κ) (μ Ω γ : ℝ) :
    Tendsto (fun x : ℝ ↦ akmShadowedPDFReal 2 κ μ x Ω γ)
      atTop (𝓝 (kappaMuPDFReal κ μ Ω γ)) := by
  rw [kappaMuPDFReal_eq_alphaKappaMuPDFReal hκ]
  exact tendsto_akmShadowedPDFReal_alpha_kappa_mu 2 κ μ Ω γ

/-! ### Section 4: Concrete evaluation and non-vacuity witnesses -/

/-- Concrete evaluation witness: `akmShadowedScale 2 1 2 3 = 4⁻¹` and positive. -/
theorem akmShadowedScale_two_witness :
    akmShadowedScale 2 1 2 3 = (4 : ℝ)⁻¹ ∧ 0 < akmShadowedScale 2 1 2 3 := by
  have heq : akmShadowedScale 2 1 2 3 = (4 : ℝ)⁻¹ := by
    rw [akmShadowedScale_two_eq zero_le_one two_pos (by norm_num)]; norm_num
  exact ⟨heq, by rw [heq]; norm_num⟩

/-- Concrete non-vacuity witness for the Format 1 $\eta$-$\mu$ reduction. -/
theorem etaMuPDFReal_witness_pos :
    0 < etaMuPDFReal (1 / 2) 2 1 1 ∧
      akmShadowedPDFReal 2 (1 / 2) 4 2 1 1 = etaMuPDFReal (1 / 2) 2 1 1 := by
  have hpos := etaMuPDFReal_pos (η := 1 / 2) (μ := 2) (Ω := 1) (γ := 1)
    (by norm_num) (by norm_num) two_pos one_pos one_pos
  have heq := akmShadowedPDFReal_eta_mu_eq (η := 1 / 2) (μ := 2) (Ω := 1) (γ := 1)
    (by norm_num) (by norm_num) two_pos one_pos one_pos
  norm_num at heq; exact ⟨hpos, heq⟩

/-- Concrete non-vacuity witness for the $(\alpha\text{-}\kappa\text{-}\mu)$ limit. -/
theorem alphaKappaMuPDFReal_witness_pos :
    0 < alphaKappaMuScale 4 1 2 ∧ 0 < alphaKappaMuPDFReal 4 1 2 1 1 ∧
      Tendsto (fun x : ℝ ↦ akmShadowedPDFReal 4 1 2 x 1 1)
        atTop (𝓝 (alphaKappaMuPDFReal 4 1 2 1 1)) :=
  ⟨alphaKappaMuScale_pos (by norm_num) zero_le_one two_pos,
    alphaKappaMuPDFReal_pos (by norm_num) zero_le_one two_pos one_pos one_pos,
    tendsto_akmShadowedPDFReal_alpha_kappa_mu 4 1 2 1 1⟩

/-- Concrete non-vacuity witness for the $(\kappa\text{-}\mu)$ limit. -/
theorem kappaMuPDFReal_witness_pos :
    0 < kappaMuPDFReal 1 2 1 1 ∧
      Tendsto (fun x : ℝ ↦ akmShadowedPDFReal 2 1 2 x 1 1)
        atTop (𝓝 (kappaMuPDFReal 1 2 1 1)) :=
  ⟨kappaMuPDFReal_pos one_pos two_pos one_pos one_pos,
    tendsto_akmShadowedPDFReal_kappa_mu one_pos 2 1 1⟩

end ProbabilityTheory

end
