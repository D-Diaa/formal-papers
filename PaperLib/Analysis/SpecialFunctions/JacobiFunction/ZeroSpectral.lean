/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.JacobiFunction.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexConnection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Zero-Spectral Asymptotics of Jacobi Functions

At the spectral origin $\lambda = 0$, the Jacobi function $\phi_0^{(\alpha, \beta)}(t)$ reduces to
the zero-balanced Gauss hypergeometric series
$$(\cosh t)^{-(\alpha + \beta + 1)}\,
  {}_2F_1\!\left(\frac{\alpha + \beta + 1}{2}, \frac{\alpha - \beta + 1}{2};
    \alpha + 1; \tanh^2 t\right),$$
whose $n$-th series coefficient decays like $n^{-1}$ when $\alpha + \beta + 1 > 0$ and
$\alpha - \beta + 1 > 0$, producing the exact two-sided $(1 + t) e^{-(\alpha + \beta + 1)t}$
asymptotic for $t \ge 0$, all established under standard Lean axioms.

## Main definitions

None; builds on `PaperLib.SpecialFunctions.jacobiFunction`.

## Main results

* `PaperLib.SpecialFunctions.jacobiFunction_zero_im_eq_zero`:
  unconditional reality $\mathrm{Im}\,\phi_0^{(\alpha, \beta)}(t) = 0$.
* `PaperLib.SpecialFunctions.jacobiFunction_zero_pos`:
  strict positivity $\mathrm{Re}\,\phi_0^{(\alpha, \beta)}(t) > 0$ when $\alpha + \beta + 1 \ge 0$,
  $\alpha - \beta + 1 \ge 0$, and $\alpha + 1 > 0$.
* `PaperLib.SpecialFunctions.jacobiFunction_zero_asymp`,
  `PaperLib.SpecialFunctions.norm_jacobiFunction_zero_asymp`:
  two-sided asymptotic $\mathrm{Re}\,\phi_0^{(\alpha, \beta)}(t) = |\phi_0^{(\alpha, \beta)}(t)|
  \asymp (1 + t) e^{-(\alpha + \beta + 1)t}$ for $t \ge 0$.
* `PaperLib.SpecialFunctions.jacobiFunction_zero_one_zero_eq`,
  `PaperLib.SpecialFunctions.not_jacobiFunction_zero_asymp_zero_one`:
  closed-form evaluation at $(\alpha, \beta) = (0, 1)$ and sharpness of $\alpha - \beta + 1 > 0$.

## References

* M. Flensted-Jensen, *Paley-Wiener type theorems for a differential operator connected with
  symmetric spaces*, Ark. Mat. **10** (1972), 143–162, doi:10.1007/BF02384806.
* G. Gasper, *Banach algebras for Jacobi series and positivity of a kernel*, Ann. of Math.
  (1972), doi:10.2307/1970800.
* R. Askey, *Orthogonal Polynomials and Special Functions*, Society for Industrial and Applied
  Mathematics (1975), doi:10.1137/1.9781611970470.
* T. H. Koornwinder, *A new proof of a Paley-Wiener type theorem for the Jacobi transform*,
  Ark. Mat. **13** (1975), 145–159, doi:10.1007/BF02386203.
* R. J. Stanton and P. A. Tomas, *Expansions for spherical functions on noncompact symmetric
  spaces*, Acta Math. (1978), doi:10.1007/BF02392309.
* S. Helgason, *Geometric Analysis on Symmetric Spaces*, Mathematical Surveys and Monographs
  **39**, American Mathematical Society (2008), doi:10.1090/surv/039.

## Tags

Jacobi function, zero-balanced hypergeometric series, asymptotics, special functions
-/

public section

noncomputable section

open Complex Finset Polynomial Real
open scoped Nat

namespace PaperLib.SpecialFunctions

/-! ### 1. Reality and Positivity at $\lambda = 0$ -/

/-- Unconditional reality $\mathrm{Im}\,\phi_0^{(\alpha, \beta)}(t) = 0$ (`ZeroSpectral.tex`,
Proposition `\ref{prop:jf-zero-positivity}`(i)). -/
@[simp]
theorem jacobiFunction_zero_im_eq_zero (α β t : ℝ) :
    (jacobiFunction α β 0 t).im = 0 :=
  im_jacobiFunction_eq_zero_of_re_eq_zero α β Complex.zero_re t

private lemma one_le_hg_real_of_nonneg {a b c x : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    1 ≤ ordinaryHypergeometric a b c x := by
  have hnorm : ‖x‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hx0]
  have hs := hasSum_ordinaryHypergeometric a b c hnorm
  rw [← hs.tsum_eq, hs.summable.tsum_eq_zero_add]
  have h0 : ordinaryHypergeometricCoefficient a b c 0 * x ^ 0 = 1 := by
    simp [ordinaryHypergeometricCoefficient]
  have hpc_pos : ∀ k : ℕ, 0 < (ascPochhammer ℝ k).eval c := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by positivity)
  have hpa_nn : ∀ {u : ℝ}, 0 ≤ u → ∀ k : ℕ, 0 ≤ (ascPochhammer ℝ k).eval u := fun hu k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_nonneg ih (by positivity)
  have htail : 0 ≤ ∑' n : ℕ, ordinaryHypergeometricCoefficient a b c (n + 1) * x ^ (n + 1) := by
    refine tsum_nonneg fun n ↦ ?_
    simp only [ordinaryHypergeometricCoefficient]
    have h1 := hpa_nn ha (n + 1)
    have h2 := hpa_nn hb (n + 1)
    have h3 := hpc_pos (n + 1)
    positivity
  linarith

private lemma jacobiFunction_zero_re_eq_real_hg (α β t : ℝ) :
    (jacobiFunction α β 0 t).re =
      (Real.cosh t) ^ (-(α + β + 1)) *
        ordinaryHypergeometric ((α + β + 1) / 2) ((α - β + 1) / 2) (α + 1)
          (Real.tanh t ^ 2) := by
  rw [jacobiFunction_def]
  have hexp : -((α + β + 1 : ℂ) - Complex.I * 0) = ((-(α + β + 1) : ℝ) : ℂ) := by
    push_cast; ring
  have ha : (((α + β + 1 : ℂ) - Complex.I * 0) / 2) = (((α + β + 1) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hb : (((α - β + 1 : ℂ) - Complex.I * 0) / 2) = (((α - β + 1) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hc : (α + 1 : ℂ) = ((α + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hexp, ha, hb, hc, ← Complex.ofReal_cpow (Real.cosh_pos t).le,
    Complex.ordinaryHypergeometric_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Strict positivity $\mathrm{Re}\,\phi_0^{(\alpha, \beta)}(t) > 0$ when
$\alpha + \beta + 1 \ge 0$, $\alpha - \beta + 1 \ge 0$, and $\alpha + 1 > 0$ (`ZeroSpectral.tex`,
Proposition `\ref{prop:jf-zero-positivity}`(ii)). -/
theorem jacobiFunction_zero_pos {α β : ℝ} (hab1 : 0 ≤ α + β + 1)
    (hab2 : 0 ≤ α - β + 1) (hc : 0 < α + 1) (t : ℝ) :
    0 < (jacobiFunction α β 0 t).re := by
  rw [jacobiFunction_zero_re_eq_real_hg]
  have htanh_lt : Real.tanh t ^ 2 < 1 := by
    have h := Real.one_sub_tanh_sq t
    have hpos : 0 < 1 / Real.cosh t ^ 2 := by positivity
    linarith
  exact mul_pos (Real.rpow_pos_of_pos (Real.cosh_pos t) _)
    (lt_of_lt_of_le zero_lt_one
      (one_le_hg_real_of_nonneg (by linarith) (by linarith) hc (sq_nonneg _) htanh_lt))

/-! ### 2. Zero-Balanced Hypergeometric Coefficient Bounds and Asymptotics -/

private lemma zero_balanced_hg_bounds {a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    let u₀ := a * b / (a + b)
    let M := u₀ * Real.exp (2 * a * b)
    1 + u₀ * (-Real.log (1 - x)) ≤ ordinaryHypergeometric a b (a + b) x ∧
      ordinaryHypergeometric a b (a + b) x ≤ 1 + M * (-Real.log (1 - x)) := by
  intro u₀ M
  let d : ℕ → ℝ := ordinaryHypergeometricCoefficient a b (a + b)
  let u : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1) * d (m + 1)
  have hu0_eq : u 0 = u₀ := by
    dsimp [u, u₀, d, ordinaryHypergeometricCoefficient]
    simp only [Nat.cast_zero, zero_add, one_mul, Nat.cast_one, inv_one,
      ascPochhammer_one, eval_X]
    ring
  have hu0_pos : 0 < u₀ := by dsimp [u₀]; positivity
  have hpc_pos : ∀ k : ℕ, 0 < (ascPochhammer ℝ k).eval (a + b) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by positivity)
  have hu_step : ∀ m : ℕ,
      u (m + 1) = u m * (1 + a * b / (((m : ℝ) + 1) * (a + b + ((m : ℝ) + 1)))) := fun m ↦ by
    dsimp only [u, d, ordinaryHypergeometricCoefficient]
    rw [ascPochhammer_succ_eval (m + 1) a, ascPochhammer_succ_eval (m + 1) b,
      ascPochhammer_succ_eval (m + 1) (a + b), Nat.factorial_succ (m + 1)]
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hm2 : (((m + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    have hfac : ((m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero
    have hpc1 : (ascPochhammer ℝ (m + 1)).eval (a + b) ≠ 0 := (hpc_pos (m + 1)).ne'
    have habm : a + b + ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have habm' : a + b + ((m : ℝ) + 1) ≠ 0 := by positivity
    push_cast at hm2 habm ⊢
    field_simp [hm1, hm2, hfac, hpc1, habm, habm']
    ring
  have hu_lo : ∀ m : ℕ, u₀ ≤ u m := fun m ↦ by
    induction m with
    | zero => exact hu0_eq.ge
    | succ m ih =>
      have hum_pos : 0 < u m := lt_of_lt_of_le hu0_pos ih
      have hfrac : 0 ≤ a * b / (((m : ℝ) + 1) * (a + b + ((m : ℝ) + 1))) := by positivity
      rw [hu_step m]
      calc u₀ ≤ u m := ih
        _ = u m * 1 := (mul_one _).symm
        _ ≤ u m * (1 + a * b / (((m : ℝ) + 1) * (a + b + ((m : ℝ) + 1)))) :=
            mul_le_mul_of_nonneg_left (by linarith) hum_pos.le
  have hu_tel : ∀ m : ℕ, u m ≤ u₀ * Real.exp (2 * a * b * (1 - 1 / ((m : ℝ) + 1))) := fun m ↦ by
    induction m with
    | zero =>
      rw [hu0_eq]
      simp
    | succ m ih =>
      set k : ℝ := (m : ℝ) + 1
      have hk : 1 ≤ k := by dsimp [k]; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hstep_exp :
          1 + a * b / (k * (a + b + k)) ≤ Real.exp (2 * a * b * (1 / k - 1 / (k + 1))) := by
        have hfrac_le : a * b / (k * (a + b + k)) ≤ 2 * a * b * (1 / k - 1 / (k + 1)) := by
          have hdiff : 1 / k - 1 / (k + 1) = 1 / (k * (k + 1)) := by field_simp; ring
          rw [hdiff, show 2 * a * b * (1 / (k * (k + 1))) = (2 * a * b) / (k * (k + 1)) by ring,
            div_le_div_iff₀ (by positivity) (by positivity)]
          have hk_le : k * (k + 1) ≤ 2 * (k * (a + b + k)) := by nlinarith
          calc a * b * (k * (k + 1))
              ≤ a * b * (2 * (k * (a + b + k))) :=
                mul_le_mul_of_nonneg_left hk_le (by positivity)
            _ = 2 * a * b * (k * (a + b + k)) := by ring
        have h1 : 1 + a * b / (k * (a + b + k)) ≤ 2 * a * b * (1 / k - 1 / (k + 1)) + 1 := by
          linarith
        exact h1.trans (Real.add_one_le_exp _)
      have hcast_k1 : (((m + 1 : ℕ) : ℝ) + 1) = k + 1 := by push_cast; rfl
      rw [hu_step m, hcast_k1]
      calc u m * (1 + a * b / (k * (a + b + k)))
          ≤ (u₀ * Real.exp (2 * a * b * (1 - 1 / k))) *
              Real.exp (2 * a * b * (1 / k - 1 / (k + 1))) :=
            mul_le_mul ih hstep_exp (by positivity) (by positivity)
        _ = u₀ * Real.exp (2 * a * b * (1 - 1 / (k + 1))) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2; ring
  have hu_hi : ∀ m : ℕ, u m ≤ M := fun m ↦ by
    refine (hu_tel m).trans ?_
    dsimp [M]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hu0_pos.le
    have hinv_nn : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
    have hab_pos : 0 < a * b := mul_pos ha hb
    nlinarith
  have hd_lo : ∀ m : ℕ, u₀ * (x ^ (m + 1) / ((m : ℝ) + 1)) ≤ d (m + 1) * x ^ (m + 1) := fun m ↦ by
    have hm_pos : 0 < (m : ℝ) + 1 := by positivity
    have hd_eq : d (m + 1) = u m / ((m : ℝ) + 1) := by dsimp [u]; field_simp [hm_pos.ne']
    rw [hd_eq, show u₀ * (x ^ (m + 1) / ((m : ℝ) + 1)) = (u₀ / ((m : ℝ) + 1)) * x ^ (m + 1)
      by ring]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hu_lo m) hm_pos.le)
      (pow_nonneg hx0 _)
  have hd_hi : ∀ m : ℕ, d (m + 1) * x ^ (m + 1) ≤ M * (x ^ (m + 1) / ((m : ℝ) + 1)) := fun m ↦ by
    have hm_pos : 0 < (m : ℝ) + 1 := by positivity
    have hd_eq : d (m + 1) = u m / ((m : ℝ) + 1) := by dsimp [u]; field_simp [hm_pos.ne']
    rw [hd_eq, show M * (x ^ (m + 1) / ((m : ℝ) + 1)) = (M / ((m : ℝ) + 1)) * x ^ (m + 1)
      by ring]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hu_hi m) hm_pos.le)
      (pow_nonneg hx0 _)
  have hnorm : ‖x‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hx0]
  have habs : |x| < 1 := by rwa [abs_of_nonneg hx0]
  have hs_hg := hasSum_ordinaryHypergeometric a b (a + b) hnorm
  have hs_tail : Summable (fun m : ℕ ↦ d (m + 1) * x ^ (m + 1)) :=
    hs_hg.summable.comp_injective Nat.succ_injective
  have hs_log := Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hs_lo := hs_log.mul_left u₀
  have hs_hi := hs_log.mul_left M
  rw [← hs_hg.tsum_eq, hs_hg.summable.tsum_eq_zero_add]
  have hd0 : ordinaryHypergeometricCoefficient a b (a + b) 0 * x ^ 0 = 1 := by
    simp [ordinaryHypergeometricCoefficient]
  rw [hd0]
  have hsum_lo : u₀ * (-Real.log (1 - x)) ≤ ∑' m : ℕ, d (m + 1) * x ^ (m + 1) := by
    rw [← hs_lo.tsum_eq]
    exact hs_lo.summable.tsum_le_tsum hd_lo hs_tail
  have hsum_hi : ∑' m : ℕ, d (m + 1) * x ^ (m + 1) ≤ M * (-Real.log (1 - x)) := by
    rw [← hs_hi.tsum_eq]
    exact hs_tail.tsum_le_tsum hd_hi hs_hi.summable
  exact ⟨by linarith, by linarith⟩

/-- **Zero-spectral asymptotic of $\phi_0^{(\alpha, \beta)}$** (`ZeroSpectral.tex`, Theorem
`\ref{thm:jf-zero-asymp}`): for $\alpha + \beta + 1 > 0$ and $\alpha - \beta + 1 > 0$,
$\mathrm{Re}\,\phi_0^{(\alpha, \beta)}(t) \asymp (1 + t) e^{-(\alpha + \beta + 1)t}$ for all
$t \ge 0$. -/
theorem jacobiFunction_zero_asymp {α β : ℝ} (hab1 : 0 < α + β + 1) (hab2 : 0 < α - β + 1) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ t ≥ 0,
      C₁ * ((1 + t) * Real.exp (-((α + β + 1) * t))) ≤ (jacobiFunction α β 0 t).re ∧
      (jacobiFunction α β 0 t).re ≤ C₂ * ((1 + t) * Real.exp (-((α + β + 1) * t))) := by
  set a : ℝ := (α + β + 1) / 2
  set b : ℝ := (α - β + 1) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hab_sum : a + b = α + 1 := by dsimp [a, b]; ring
  set u₀ : ℝ := a * b / (a + b)
  have hu₀_pos : 0 < u₀ := by dsimp [u₀]; positivity
  set M : ℝ := u₀ * Real.exp (2 * a * b)
  have hM_pos : 0 < M := by dsimp [M]; positivity
  set κ₁ : ℝ := min (1 / 3) (2 * u₀ / 3)
  have hκ₁_pos : 0 < κ₁ := lt_min (by norm_num) (by positivity)
  set κ₂ : ℝ := (1 + 4 * M) * (2 : ℝ) ^ (α + β + 1)
  have hκ₂_pos : 0 < κ₂ := by dsimp [κ₂]; positivity
  refine ⟨κ₁, hκ₁_pos, κ₂, hκ₂_pos, fun t ht ↦ ?_⟩
  rw [jacobiFunction_zero_re_eq_real_hg, ← hab_sum]
  have htanh_lt : Real.tanh t ^ 2 < 1 := by
    have h := Real.one_sub_tanh_sq t
    have hpos : 0 < 1 / Real.cosh t ^ 2 := by positivity
    linarith
  have hhg := zero_balanced_hg_bounds ha hb (sq_nonneg _) htanh_lt
  have hlog_eq : -Real.log (1 - Real.tanh t ^ 2) = 2 * Real.log (Real.cosh t) := by
    rw [Real.one_sub_tanh_sq, one_div, Real.log_inv, neg_neg, Real.log_pow]
    push_cast; rfl
  rw [hlog_eq] at hhg
  have hcosh_le : Real.cosh t ≤ Real.exp t := by
    rw [Real.cosh_eq]
    have hle : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hcosh_ge : Real.exp t / 2 ≤ Real.cosh t := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-t)]
  have hlog_nn : 0 ≤ Real.log (Real.cosh t) := Real.log_nonneg (Real.one_le_cosh t)
  have hlog_le : Real.log (Real.cosh t) ≤ t := by
    calc Real.log (Real.cosh t) ≤ Real.log (Real.exp t) :=
          Real.log_le_log (Real.cosh_pos t) hcosh_le
      _ = t := Real.log_exp t
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log two_pos h2
      _ = 1 := Real.log_exp 1
  have hlog_ge : t - 1 ≤ Real.log (Real.cosh t) := by
    have h1 : t - Real.log 2 ≤ Real.log (Real.cosh t) := by
      calc t - Real.log 2 = Real.log (Real.exp t) - Real.log 2 := by rw [Real.log_exp]
        _ = Real.log (Real.exp t / 2) := (Real.log_div (Real.exp_pos t).ne' two_ne_zero).symm
        _ ≤ Real.log (Real.cosh t) := Real.log_le_log (by positivity) hcosh_ge
    linarith
  have hlin_lo : κ₁ * (1 + t) ≤ 1 + u₀ * (2 * Real.log (Real.cosh t)) := by
    rcases le_total t 2 with ht2 | ht2
    · calc κ₁ * (1 + t) ≤ (1 / 3 : ℝ) * (1 + t) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
        _ ≤ 1 := by linarith
        _ ≤ 1 + u₀ * (2 * Real.log (Real.cosh t)) := by nlinarith
    · calc κ₁ * (1 + t) ≤ (2 * u₀ / 3) * (1 + t) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
        _ ≤ u₀ * (2 * (t - 1)) := by nlinarith
        _ ≤ u₀ * (2 * Real.log (Real.cosh t)) := by nlinarith
        _ ≤ 1 + u₀ * (2 * Real.log (Real.cosh t)) := by linarith
  have hlin_hi : 1 + M * (2 * Real.log (Real.cosh t)) ≤ (1 + 4 * M) * (1 + t) := by
    nlinarith
  set p : ℝ := α + β + 1
  have hp_pos : 0 < p := hab1
  have hpow_lo : Real.exp (-(p * t)) ≤ (Real.cosh t) ^ (-p) := by
    rw [Real.rpow_neg (Real.cosh_pos t).le, Real.exp_neg]
    refine inv_anti₀ (Real.rpow_pos_of_pos (Real.cosh_pos t) p) ?_
    calc (Real.cosh t) ^ p ≤ (Real.exp t) ^ p :=
          Real.rpow_le_rpow (Real.cosh_pos t).le hcosh_le hp_pos.le
      _ = Real.exp (p * t) := by rw [← Real.exp_mul, mul_comm]
  have hpow_hi : (Real.cosh t) ^ (-p) ≤ (2 : ℝ) ^ p * Real.exp (-(p * t)) := by
    rw [Real.rpow_neg (Real.cosh_pos t).le, Real.exp_neg]
    have hexp_div : (Real.exp t / 2) ^ p = Real.exp (p * t) / (2 : ℝ) ^ p := by
      rw [Real.div_rpow (Real.exp_pos t).le two_pos.le, ← Real.exp_mul, mul_comm]
    have hle : Real.exp (p * t) / (2 : ℝ) ^ p ≤ (Real.cosh t) ^ p := by
      rw [← hexp_div]
      exact Real.rpow_le_rpow (by positivity) hcosh_ge hp_pos.le
    have hpos_lhs : 0 < Real.exp (p * t) / (2 : ℝ) ^ p := by positivity
    calc ((Real.cosh t) ^ p)⁻¹ ≤ (Real.exp (p * t) / (2 : ℝ) ^ p)⁻¹ := inv_anti₀ hpos_lhs hle
      _ = (2 : ℝ) ^ p * (Real.exp (p * t))⁻¹ := by rw [inv_div, div_eq_mul_inv]
  refine ⟨?_, ?_⟩
  · calc κ₁ * ((1 + t) * Real.exp (-(p * t)))
        = Real.exp (-(p * t)) * (κ₁ * (1 + t)) := by ring
      _ ≤ (Real.cosh t) ^ (-p) * (1 + u₀ * (2 * Real.log (Real.cosh t))) :=
          mul_le_mul hpow_lo hlin_lo (by positivity) (by positivity)
      _ ≤ (Real.cosh t) ^ (-p) * ordinaryHypergeometric a b (a + b) (Real.tanh t ^ 2) :=
          mul_le_mul_of_nonneg_left hhg.1 (by positivity)
  · calc (Real.cosh t) ^ (-p) * ordinaryHypergeometric a b (a + b) (Real.tanh t ^ 2)
        ≤ ((2 : ℝ) ^ p * Real.exp (-(p * t))) * ((1 + 4 * M) * (1 + t)) :=
          mul_le_mul hpow_hi (hhg.2.trans hlin_hi)
            (le_trans (by positivity) hhg.1) (by positivity)
      _ = κ₂ * ((1 + t) * Real.exp (-(p * t))) := by dsimp [κ₂, p]; ring

/-- Norm form of the zero-spectral asymptotic (`ZeroSpectral.tex`, Theorem
`\ref{thm:jf-zero-asymp}`). -/
theorem norm_jacobiFunction_zero_asymp {α β : ℝ} (hab1 : 0 < α + β + 1) (hab2 : 0 < α - β + 1) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ t ≥ 0,
      C₁ * ((1 + t) * Real.exp (-((α + β + 1) * t))) ≤ ‖jacobiFunction α β 0 t‖ ∧
      ‖jacobiFunction α β 0 t‖ ≤ C₂ * ((1 + t) * Real.exp (-((α + β + 1) * t))) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hbd⟩ := jacobiFunction_zero_asymp hab1 hab2
  have hc : 0 < α + 1 := by linarith
  refine ⟨C₁, hC₁, C₂, hC₂, fun t ht ↦ ?_⟩
  have hpos := jacobiFunction_zero_pos hab1.le hab2.le hc t
  have him := jacobiFunction_zero_im_eq_zero α β t
  have hnorm : ‖jacobiFunction α β 0 t‖ = (jacobiFunction α β 0 t).re := by
    conv_lhs => rw [← Complex.re_add_im (jacobiFunction α β 0 t)]
    rw [him, Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hpos]
  simpa only [hnorm] using hbd t ht

/-! ### 3. Sharpness of $\alpha - \beta + 1 > 0$ and Concrete Witnesses -/

/-- Closed-form evaluation $\phi_0^{(0, 1)}(t) = (\cosh t)^{-2}$ at the boundary
$\alpha - \beta + 1 = 0$ (`ZeroSpectral.tex`, Remark `\ref{rem:jf-zero-witnesses}`(i)). -/
theorem jacobiFunction_zero_one_zero_eq (t : ℝ) :
    jacobiFunction 0 1 0 t = ((Real.cosh t ^ (-2 : ℤ) : ℝ) : ℂ) := by
  rw [jacobiFunction_def]
  have hexp : -(((0 : ℝ) + (1 : ℝ) + 1 : ℂ) - Complex.I * 0) = (-2 : ℤ) := by norm_num
  have hb : ((((0 : ℝ) - (1 : ℝ) + 1 : ℂ) - Complex.I * 0) / 2) = 0 := by norm_num
  rw [hexp, Complex.cpow_intCast, hb, ordinaryHypergeometric_symm _ (0 : ℂ)]
  have hhg0 : ∀ (b c z : ℂ), ‖z‖ < 1 → ordinaryHypergeometric 0 b c z = 1 := fun b c z hz ↦ by
    have hs := hasSum_ordinaryHypergeometric 0 b c hz
    rw [← hs.tsum_eq, hs.summable.tsum_eq_zero_add]
    have h0 : ordinaryHypergeometricCoefficient (0 : ℂ) b c 0 * z ^ 0 = 1 := by
      simp [ordinaryHypergeometricCoefficient]
    have htail : ∑' n : ℕ, ordinaryHypergeometricCoefficient (0 : ℂ) b c (n + 1) * z ^ (n + 1) =
        0 := by
      simp [ordinaryHypergeometricCoefficient, ascPochhammer_succ_left, eval_mul, eval_X]
    rw [h0, htail, add_zero]
  have htanh : ‖((Real.tanh t ^ 2 : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := Real.one_sub_tanh_sq t
    have hpos : 0 < 1 / Real.cosh t ^ 2 := by positivity
    linarith
  rw [hhg0 _ _ _ htanh, mul_one, Complex.ofReal_zpow]

/-- **Sharpness of $\alpha - \beta + 1 > 0$**: at $(\alpha, \beta) = (0, 1)$,
$\alpha + \beta + 1 = 2 > 0$ holds while $\alpha - \beta + 1 = 0$, and no positive constant $C_1$
can bound $\mathrm{Re}\,\phi_0^{(0, 1)}(t)$ from below by $C_1 (1 + t) e^{-2t}$ on $t \ge 0$
(`ZeroSpectral.tex`, Remark `\ref{rem:jf-zero-witnesses}`(i)). -/
theorem not_jacobiFunction_zero_asymp_zero_one :
    ¬ ∃ C₁ > 0, ∀ t ≥ 0,
      C₁ * ((1 + t) * Real.exp (-(((0 : ℝ) + 1 + 1) * t))) ≤ (jacobiFunction 0 1 0 t).re := by
  rintro ⟨C₁, hC₁, hbd⟩
  set t₀ : ℝ := 4 / C₁
  have ht₀ : 0 ≤ t₀ := by dsimp [t₀]; positivity
  have hlo := hbd t₀ ht₀
  rw [jacobiFunction_zero_one_zero_eq, Complex.ofReal_re, show ((0 : ℝ) + 1 + 1) * t₀ = 2 * t₀
    by ring] at hlo
  have hcosh_ge : Real.exp t₀ / 2 ≤ Real.cosh t₀ := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-t₀)]
  have hsq_ge : Real.exp (2 * t₀) / 4 ≤ Real.cosh t₀ ^ 2 := by
    calc Real.exp (2 * t₀) / 4 = (Real.exp t₀ / 2) ^ 2 := by
          rw [div_pow, ← Real.exp_nat_mul]; norm_num
      _ ≤ Real.cosh t₀ ^ 2 := pow_le_pow_left₀ (by positivity) hcosh_ge 2
  have hup : (Real.cosh t₀) ^ (-2 : ℤ) ≤ 4 * Real.exp (-(2 * t₀)) := by
    rw [zpow_neg, zpow_two, Real.exp_neg]
    calc (Real.cosh t₀ * Real.cosh t₀)⁻¹ = (Real.cosh t₀ ^ 2)⁻¹ := by rw [sq]
      _ ≤ (Real.exp (2 * t₀) / 4)⁻¹ := inv_anti₀ (by positivity) hsq_ge
      _ = 4 * (Real.exp (2 * t₀))⁻¹ := by rw [inv_div, div_eq_mul_inv]
  have hmul_eq : C₁ * (1 + t₀) = C₁ + 4 := by
    dsimp [t₀]; field_simp [hC₁.ne']
  have hexp_pos : 0 < Real.exp (-(2 * t₀)) := Real.exp_pos _
  have hgt : 4 * Real.exp (-(2 * t₀)) < C₁ * ((1 + t₀) * Real.exp (-(2 * t₀))) := by
    calc 4 * Real.exp (-(2 * t₀)) < (C₁ + 4) * Real.exp (-(2 * t₀)) :=
          mul_lt_mul_of_pos_right (by linarith) hexp_pos
      _ = C₁ * ((1 + t₀) * Real.exp (-(2 * t₀))) := by rw [← hmul_eq, mul_assoc]
  linarith

/- Concrete witness at $(\alpha, \beta) = (0, 0)$ realizing Theorem `\ref{thm:jf-zero-asymp}`
(`ZeroSpectral.tex`, Remark `\ref{rem:jf-zero-witnesses}`(ii)). -/
example :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ t ≥ 0,
      C₁ * ((1 + t) * Real.exp (-t)) ≤ (jacobiFunction 0 0 0 t).re ∧
      (jacobiFunction 0 0 0 t).re ≤ C₂ * ((1 + t) * Real.exp (-t)) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hbd⟩ :=
    jacobiFunction_zero_asymp (α := 0) (β := 0) (by norm_num) (by norm_num)
  exact ⟨C₁, hC₁, C₂, hC₂, fun t ht ↦ by simpa using hbd t ht⟩

end PaperLib.SpecialFunctions

end
