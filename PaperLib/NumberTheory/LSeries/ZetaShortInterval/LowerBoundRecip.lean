module

public import PaperLib.NumberTheory.LSeries.ZetaShortInterval.SincMertens

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Reciprocal Short-Interval $L^1$ Lower Bound and Euler-Product Log Average

This module proves Andersson's unconditional short-interval $L^1$ lower bounds for
$\|\zeta(1 + i t)\|$ (when $0 \notin [T, T + \delta]$) and $\|\zeta(1 + i t)\|^{-1}$ (for all
$T \in \mathbb{R}$) across $\delta \in (0, 1]$:
- using the Euler product on $\mathrm{Re}(s) = 1 + \sigma$ ($\sigma > 0$), Jensen's inequality for
  $\exp$, prime-by-prime comparison against
  `RiemannZeta.exists_abs_tsum_prime_abs_sinc_add_defect_sub_le`, $\zeta(2) = \pi^2 / 6$, and
  dominated convergence as $\sigma \to 0^+$.

## Main declarations

- `RiemannZeta.log_norm_riemannZeta_eq_tsum_prime_pow`
- `RiemannZeta.exists_short_interval_integral_inv_norm_ge`
-/

@[expose] public section

open Complex Filter Finset MeasureTheory
open scoped Interval Real Topology

namespace RiemannZeta

/-! ### 1. Elementary Helpers: Jensen for $\exp$, Cosine Average, and $\zeta(2)$ Prime Sum -/

lemma exp_avg_le_avg_exp {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    Real.exp ((b - a)⁻¹ * ∫ t in a..b, f t) ≤ (b - a)⁻¹ * ∫ t in a..b, Real.exp (f t) := by
  set m : ℝ := (b - a)⁻¹ * ∫ t in a..b, f t
  have hba : 0 < b - a := sub_pos.mpr hab
  have h1 : (∫ t in a..b, Real.exp m * (1 + (f t - m))) ≤ ∫ t in a..b, Real.exp (f t) := by
    refine intervalIntegral.integral_mono_on hab.le
      ((continuousOn_const.mul (continuousOn_const.add (hf.sub continuousOn_const)))
        |>.intervalIntegrable_of_Icc hab.le)
      ((Real.continuous_exp.comp_continuousOn hf).intervalIntegrable_of_Icc hab.le) fun t _ ↦ ?_
    have hle : 1 + (f t - m) ≤ Real.exp (f t - m) := by linarith [Real.add_one_le_exp (f t - m)]
    calc Real.exp m * (1 + (f t - m))
        ≤ Real.exp m * Real.exp (f t - m) := mul_le_mul_of_nonneg_left hle (Real.exp_pos m).le
      _ = Real.exp (f t) := by rw [← Real.exp_add, add_sub_cancel]
  have h2 : (∫ t in a..b, Real.exp m * (1 + (f t - m))) = (b - a) * Real.exp m := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const
        ((hf.intervalIntegrable_of_Icc hab.le).sub intervalIntegrable_const),
      intervalIntegral.integral_sub (hf.intervalIntegrable_of_Icc hab.le) intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
    have hm : (∫ t in a..b, f t) = (b - a) * m := by
      dsimp only [m]; field_simp [hba.ne']
    rw [hm]; ring
  rw [h2] at h1
  have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hba.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hba.ne', one_mul] at this

private lemma avg_cos_shift {T₀ a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    (2 * a)⁻¹ * ∫ u in (-a)..a, Real.cos (ω * (T₀ + u)) =
      Real.cos (ω * T₀) * (Real.sin (ω * a) / (ω * a)) := by
  have hd : ∀ u ∈ Set.uIcc (-a) a,
      HasDerivAt (fun x : ℝ ↦ Real.sin (ω * (T₀ + x)) / ω) (Real.cos (ω * (T₀ + u))) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ ↦ ω * (T₀ + x)) ω u := by
      simpa using ((hasDerivAt_id u).const_add T₀).const_mul ω
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.sin (ω * (T₀ + x))) (Real.cos (ω * (T₀ + u)) * ω) u :=
      by simpa [Function.comp_def] using (Real.hasDerivAt_sin (ω * (T₀ + u))).comp u h1
    exact (h2.div_const ω).congr_deriv (by field_simp [hω.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have htrig : Real.sin (ω * (T₀ + a)) - Real.sin (ω * (T₀ + -a)) =
      2 * Real.cos (ω * T₀) * Real.sin (ω * a) := by
    rw [show ω * (T₀ + a) = ω * T₀ + ω * a by ring,
      show ω * (T₀ + -a) = ω * T₀ - ω * a by ring, Real.sin_add, Real.sin_sub]
    ring
  rw [← sub_div, htrig]
  field_simp [ha.ne', hω.ne']

private lemma abs_sin_nat_mul_le (k : ℕ) (x : ℝ) :
    |Real.sin ((k : ℝ) * x)| ≤ (k : ℝ) * |Real.sin x| := by
  induction k with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [add_mul, one_mul, Real.sin_add]
    calc |Real.sin ((m : ℝ) * x) * Real.cos x + Real.cos ((m : ℝ) * x) * Real.sin x|
        ≤ |Real.sin ((m : ℝ) * x) * Real.cos x| + |Real.cos ((m : ℝ) * x) * Real.sin x| :=
          abs_add_le _ _
      _ = |Real.sin ((m : ℝ) * x)| * |Real.cos x| + |Real.cos ((m : ℝ) * x)| * |Real.sin x| := by
          rw [abs_mul, abs_mul]
      _ ≤ ((m : ℝ) * |Real.sin x|) * 1 + 1 * |Real.sin x| :=
          add_le_add (mul_le_mul ih (Real.abs_cos_le_one x) (abs_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _))
      _ = ((m : ℝ) + 1) * |Real.sin x| := by ring

lemma abs_cos_nat_mul_sub_neg_one_pow_le (k : ℕ) (θ : ℝ) :
    |Real.cos ((k : ℝ) * θ) - (-1 : ℝ) ^ k| ≤ (k : ℝ) ^ 2 * (1 + Real.cos θ) := by
  set φ : ℝ := θ - Real.pi
  have hθ : θ = φ + Real.pi := by dsimp only [φ]; ring
  have hcos_θ : 1 + Real.cos θ = 2 * Real.sin (φ / 2) ^ 2 := by
    rw [hθ, Real.cos_add_pi]
    have h2 : Real.cos φ = Real.cos (2 * (φ / 2)) := by congr 1; ring
    rw [h2, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (φ / 2)]
  have hcos_k : Real.cos ((k : ℝ) * θ) = (-1 : ℝ) ^ k * Real.cos ((k : ℝ) * φ) := by
    rw [hθ, mul_add, Real.cos_add_nat_mul_pi]
  have h1 : |Real.cos ((k : ℝ) * θ) - (-1 : ℝ) ^ k| = 1 - Real.cos ((k : ℝ) * φ) := by
    rw [hcos_k, show (-1 : ℝ) ^ k * Real.cos ((k : ℝ) * φ) - (-1 : ℝ) ^ k =
      -((-1 : ℝ) ^ k * (1 - Real.cos ((k : ℝ) * φ))) by ring,
      abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
  have h2 : 1 - Real.cos ((k : ℝ) * φ) = 2 * Real.sin ((k : ℝ) * (φ / 2)) ^ 2 := by
    rw [show (k : ℝ) * φ = 2 * ((k : ℝ) * (φ / 2)) by ring, Real.cos_two_mul']
    have := Real.sin_sq_add_cos_sq ((k : ℝ) * (φ / 2)); linarith
  rw [h1, h2, hcos_θ]
  have hsin := abs_sin_nat_mul_le k (φ / 2)
  have hsq : Real.sin ((k : ℝ) * (φ / 2)) ^ 2 ≤ ((k : ℝ) * |Real.sin (φ / 2)|) ^ 2 := by
    rw [← sq_abs (Real.sin ((k : ℝ) * (φ / 2)))]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  rw [mul_pow, sq_abs] at hsq
  linarith

lemma tsum_prime_neg_log_one_sub_sq :
    Real.exp (∑' p : ℕ, if p.Prime then -Real.log (1 - (p : ℝ) ^ (-2 : ℤ)) else 0) =
      Real.pi ^ 2 / 6 := by
  have h2 : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have he := riemannZeta_eulerProduct_exp_log h2
  rw [riemannZeta_two] at he
  have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) he
  rw [Complex.norm_exp, norm_div, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, norm_ofNat] at hnorm
  have hsum_c : Summable (fun p : Nat.Primes ↦ -Complex.log (1 - ((p : ℕ) : ℂ) ^ (-(2 : ℂ)))) := by
    refine Summable.of_norm ?_
    have hsq : Summable (fun p : Nat.Primes ↦ 2 / ((p : ℕ) : ℝ) ^ 2) :=
      ((EulerProduct.summable_prime_one_div_sq.mul_left 2).comp_injective
        Subtype.val_injective).congr fun p ↦ by simp [p.2]; ring
    refine hsq.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
    have hp_pos : (0 : ℝ) < (p : ℕ) := zero_lt_two.trans_le hp2
    have hz : ((p : ℕ) : ℂ) ^ (-(2 : ℂ)) = ((((p : ℕ) : ℝ) ^ (-2 : ℤ) : ℝ) : ℂ) := by
      rw [Complex.cpow_neg, Complex.cpow_two, zpow_neg, zpow_two]; push_cast; ring
    have hnorm_z : ‖((p : ℕ) : ℂ) ^ (-(2 : ℂ))‖ ≤ 1 / 2 := by
      rw [hz, Complex.norm_real, Real.norm_eq_abs, zpow_neg, zpow_two, abs_inv,
        abs_of_pos (mul_pos hp_pos hp_pos), inv_eq_one_div]
      rw [div_le_div_iff₀ (mul_pos hp_pos hp_pos) zero_lt_two]; nlinarith
    have hlog_eq : -Complex.log (1 - ((p : ℕ) : ℂ) ^ (-(2 : ℂ))) =
        ((-Real.log (1 - ((p : ℕ) : ℝ) ^ (-2 : ℤ)) : ℝ) : ℂ) := by
      rw [hz, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_log (by
          rw [zpow_neg, zpow_two, sub_nonneg, inv_le_one_iff₀]; right; nlinarith)]
      push_cast; rfl
    rw [hlog_eq, Complex.norm_real, Real.norm_eq_abs]
    have hpos : 0 ≤ -Real.log (1 - ((p : ℕ) : ℝ) ^ (-2 : ℤ)) :=
      neg_nonneg.mpr (Real.log_nonpos (by
        rw [zpow_neg, zpow_two, sub_nonneg, inv_le_one_iff₀]; right; nlinarith)
        (by rw [zpow_neg, zpow_two]; linarith [inv_pos.mpr (mul_pos hp_pos hp_pos)]))
    rw [abs_of_nonneg hpos]
    have hx_le : ((p : ℕ) : ℝ) ^ (-2 : ℤ) ≤ 1 / 2 := by
      rw [zpow_neg, zpow_two, inv_eq_one_div,
        div_le_div_iff₀ (mul_pos hp_pos hp_pos) zero_lt_two]
      nlinarith
    have hden_pos : 0 < 1 - ((p : ℕ) : ℝ) ^ (-2 : ℤ) := by linarith
    have hbd : -Real.log (1 - ((p : ℕ) : ℝ) ^ (-2 : ℤ)) ≤
        ((p : ℕ) : ℝ) ^ (-2 : ℤ) / (1 - ((p : ℕ) : ℝ) ^ (-2 : ℤ)) := by
      set x : ℝ := ((p : ℕ) : ℝ) ^ (-2 : ℤ)
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hden_pos)
      rw [Real.log_inv] at h1
      have h2 : (1 - x)⁻¹ - 1 = x / (1 - x) := by
        rw [inv_eq_one_div]; field_simp [hden_pos.ne']; ring
      linarith
    have hrhs : ((p : ℕ) : ℝ) ^ (-2 : ℤ) / (1 - ((p : ℕ) : ℝ) ^ (-2 : ℤ)) ≤
        2 / ((p : ℕ) : ℝ) ^ 2 := by
      rw [zpow_neg, zpow_two, inv_eq_one_div, sq]
      have hden : (1 / 2 : ℝ) ≤ 1 - 1 / (((p : ℕ) : ℝ) * ((p : ℕ) : ℝ)) := by
        have : 1 / (((p : ℕ) : ℝ) * ((p : ℕ) : ℝ)) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (mul_pos hp_pos hp_pos) (by norm_num)]; nlinarith
        linarith
      calc (1 / (((p : ℕ) : ℝ) * ((p : ℕ) : ℝ))) / (1 - 1 / (((p : ℕ) : ℝ) * ((p : ℕ) : ℝ)))
          ≤ (1 / (((p : ℕ) : ℝ) * ((p : ℕ) : ℝ))) / (1 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
        _ = 2 / (((p : ℕ) : ℝ) * ((p : ℕ) : ℝ)) := by ring
    exact hbd.trans hrhs
  have hre : (∑' p : Nat.Primes, -Complex.log (1 - ((p : ℕ) : ℂ) ^ (-(2 : ℂ)))).re =
      ∑' p : ℕ, if p.Prime then -Real.log (1 - (p : ℝ) ^ (-2 : ℤ)) else 0 := by
    rw [Complex.re_tsum hsum_c]
    have hsub : (∑' p : ℕ, if p.Prime then -Real.log (1 - (p : ℝ) ^ (-2 : ℤ)) else 0) =
        ∑' p : Nat.Primes, -Real.log (1 - ((p : ℕ) : ℝ) ^ (-2 : ℤ)) := by
      have h1 : (∑' p : ℕ, if p.Prime then -Real.log (1 - (p : ℝ) ^ (-2 : ℤ)) else 0) =
          ∑' p : {p : ℕ // p.Prime},
            if (p : ℕ).Prime then -Real.log (1 - ((p : ℕ) : ℝ) ^ (-2 : ℤ)) else 0 :=
        (tsum_subtype_eq_of_support_subset (s := {p : ℕ | p.Prime})
          (fun p hp ↦ by by_contra h; exact hp (ite_eq_right_iff.mpr fun h' ↦ (h h').elim))).symm
      rw [h1]
      refine Equiv.tsum_eq (Equiv.refl _) _ |>.symm.trans (tsum_congr fun p ↦ ?_)
      exact ite_eq_left_iff.mpr fun h ↦ (h p.2).elim
    rw [hsub]
    refine tsum_congr fun p ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
    have hz : ((p : ℕ) : ℂ) ^ (-(2 : ℂ)) = ((((p : ℕ) : ℝ) ^ (-2 : ℤ) : ℝ) : ℂ) := by
      rw [Complex.cpow_neg, Complex.cpow_two, zpow_neg, zpow_two]; push_cast; ring
    rw [hz, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_log (by
        rw [zpow_neg, zpow_two, sub_nonneg, inv_le_one_iff₀]; right; nlinarith)]
    simp
  rwa [hre] at hnorm

/-! ### 2. Euler Product Expansion of $\log \|\zeta(1 + \sigma + i t)\|$ -/

private lemma neg_log_one_sub_re_eq_tsum {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    (-Complex.log (1 - (p : ℂ) ^ (-(1 + (σ : ℂ) + (t : ℂ) * I)))).re =
      ∑' k : ℕ, Real.cos (((k + 1 : ℕ) : ℝ) * t * Real.log p) /
        (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ))) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := zero_lt_two.trans_le hp2
  set s : ℂ := 1 + (σ : ℂ) + (t : ℂ) * I
  set z : ℂ := (p : ℂ) ^ (-s)
  have hre_s : s.re = 1 + σ := by simp [s]
  have hz_norm : ‖z‖ = (p : ℝ) ^ (-(1 + σ)) := by
    dsimp only [z]
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp0, neg_re, hre_s]
  have hz_lt1 : ‖z‖ < 1 := by
    rw [hz_norm]
    exact Real.rpow_lt_one_of_one_lt_of_neg (one_lt_two.trans_le hp2) (by linarith)
  have hlog : -Complex.log (1 - z) = ∑' k : ℕ, z ^ (k + 1) / ((k + 1 : ℕ) : ℂ) := by
    have h := Complex.hasSum_taylorSeries_neg_log hz_lt1
    have h' : HasSum (fun k : ℕ ↦ z ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) (-Complex.log (1 - z)) := by
      have h0 : (fun n : ℕ ↦ z ^ n / (n : ℂ)) 0 = 0 := by simp
      rw [← hasSum_nat_add_iff' 1] at h
      simpa [h0] using h
    exact h'.tsum_eq.symm
  have hsum : Summable (fun k : ℕ ↦ z ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) := by
    have h := (Complex.hasSum_taylorSeries_neg_log hz_lt1).summable
    exact h.comp_injective Nat.succ_injective
  rw [hlog, Complex.re_tsum hsum]
  refine tsum_congr fun k ↦ ?_
  have hpow : z ^ (k + 1) =
      (((p : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * (1 + σ))) : ℝ) : ℂ) *
        Complex.exp (-((((((k + 1 : ℕ) : ℝ) * t * Real.log p) : ℝ) : ℂ) * I)) := by
    dsimp only [z, s]
    rw [← Complex.cpow_nat_mul, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero),
      ← Complex.ofReal_natCast, ← Complex.ofReal_log hp0.le,
      Real.rpow_def_of_pos hp0, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hdiv : z ^ (k + 1) / ((k + 1 : ℕ) : ℂ) =
      (((((p : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * (1 + σ))) / ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) *
        Complex.exp (((-(((k + 1 : ℕ) : ℝ) * t * Real.log p) : ℝ) : ℂ) * I) := by
    rw [hpow, mul_div_right_comm, Complex.ofReal_div, Complex.ofReal_natCast]
    congr 2; push_cast; ring
  rw [hdiv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    zero_mul, sub_zero, Real.cos_neg, Real.rpow_neg hp0.le]
  ring

/-- **Euler product log-norm expansion** on $\mathrm{Re}(s) = 1 + \sigma$ ($\sigma > 0$):
$\log \|\zeta(1 + \sigma + i t)\| = \sum_{p} \sum_{k=1}^\infty
\frac{\cos(k t \log p)}{k \, p^{k(1 + \sigma)}}$, with the outer prime series summable
uniformly in $t \in \mathbb{R}$. -/
theorem log_norm_riemannZeta_eq_tsum_prime_pow {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    Real.log ‖riemannZeta (1 + (σ : ℂ) + (t : ℂ) * I)‖ =
      ∑' p : ℕ, if p.Prime then
        ∑' k : ℕ, Real.cos (((k + 1 : ℕ) : ℝ) * t * Real.log p) /
          (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ)))
      else 0 := by
  set s : ℂ := 1 + (σ : ℂ) + (t : ℂ) * I
  have hs : 1 < s.re := by simp [s, hσ]
  have he := riemannZeta_eulerProduct_exp_log hs
  have hnorm := congrArg (fun z : ℂ ↦ Real.log ‖z‖) he
  rw [Complex.norm_exp, Real.log_exp] at hnorm
  have hsum_c : Summable (fun p : Nat.Primes ↦ -Complex.log (1 - ((p : ℕ) : ℂ) ^ (-s))) := by
    refine Summable.of_norm ?_
    have hpow_sum : Summable (fun n : ℕ ↦ 2 * ((n : ℝ) ^ (1 + σ))⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr (by linarith)).mul_left 2
    have hsub : Summable (fun p : Nat.Primes ↦ 2 * (((p : ℕ) : ℝ) ^ (1 + σ))⁻¹) :=
      hpow_sum.comp_injective Subtype.val_injective
    refine hsub.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
    have hp0 : (0 : ℝ) < (p : ℕ) := zero_lt_two.trans_le hp2
    have hz_norm : ‖((p : ℕ) : ℂ) ^ (-s)‖ = (((p : ℕ) : ℝ) ^ (1 + σ))⁻¹ := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp0, neg_re,
        show s.re = 1 + σ by simp [s], Real.rpow_neg hp0.le]
    have hz_le : ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
      rw [hz_norm, inv_eq_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hp0 _) zero_lt_two]
      have hge2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) ^ (1 + σ) := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ (1 + σ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          _ ≤ ((p : ℕ) : ℝ) ^ (1 + σ) := Real.rpow_le_rpow zero_le_two hp2 (by linarith)
      linarith
    have hlog_bd : ‖-Complex.log (1 - ((p : ℕ) : ℂ) ^ (-s))‖ ≤
        2 * ‖((p : ℕ) : ℂ) ^ (-s)‖ := by
      have hts := Complex.hasSum_taylorSeries_neg_log (hz_le.trans_lt (by norm_num))
      have hbd : ∀ n : ℕ, ‖(((p : ℕ) : ℂ) ^ (-s)) ^ (n + 1) / ((n + 1 : ℕ) : ℂ)‖ ≤
          ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ (n + 1) := by
        intro n
        rw [norm_div, norm_pow, Complex.norm_natCast]
        exact div_le_self (pow_nonneg (norm_nonneg _) _) (by exact_mod_cast Nat.succ_pos n)
      have hgeom : HasSum (fun n : ℕ ↦ ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ (n + 1))
          (‖((p : ℕ) : ℂ) ^ (-s)‖ * (1 - ‖((p : ℕ) : ℂ) ^ (-s)‖)⁻¹) := by
        simpa [pow_succ'] using (hasSum_geometric_of_lt_one (norm_nonneg _)
          (hz_le.trans_lt (by norm_num))).mul_left ‖((p : ℕ) : ℂ) ^ (-s)‖
      have h0 : (fun n : ℕ ↦ (((p : ℕ) : ℂ) ^ (-s)) ^ n / (n : ℂ)) 0 = 0 := by simp
      rw [← hasSum_nat_add_iff' 1] at hts
      have hts' : HasSum (fun n : ℕ ↦ (((p : ℕ) : ℂ) ^ (-s)) ^ (n + 1) / ((n + 1 : ℕ) : ℂ))
          (-Complex.log (1 - ((p : ℕ) : ℂ) ^ (-s))) := by simpa [h0] using hts
      calc ‖-Complex.log (1 - ((p : ℕ) : ℂ) ^ (-s))‖
          = ‖∑' n : ℕ, (((p : ℕ) : ℂ) ^ (-s)) ^ (n + 1) / ((n + 1 : ℕ) : ℂ)‖ := by
            rw [hts'.tsum_eq]
        _ ≤ ∑' n : ℕ, ‖(((p : ℕ) : ℂ) ^ (-s)) ^ (n + 1) / ((n + 1 : ℕ) : ℂ)‖ :=
            norm_tsum_le_tsum_norm (hgeom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd)
        _ ≤ ∑' n : ℕ, ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ (n + 1) :=
            Summable.tsum_le_tsum hbd
              (hgeom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd) hgeom.summable
        _ = ‖((p : ℕ) : ℂ) ^ (-s)‖ * (1 - ‖((p : ℕ) : ℂ) ^ (-s)‖)⁻¹ := hgeom.tsum_eq
        _ ≤ ‖((p : ℕ) : ℂ) ^ (-s)‖ * 2 := by
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
        _ = 2 * ‖((p : ℕ) : ℂ) ^ (-s)‖ := mul_comm _ _
    rwa [hz_norm] at hlog_bd
  rw [← hnorm, Complex.re_tsum hsum_c]
  have hsub : (∑' p : ℕ, if p.Prime then
        ∑' k : ℕ, Real.cos (((k + 1 : ℕ) : ℝ) * t * Real.log p) /
          (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ))) else 0) =
      ∑' p : Nat.Primes,
        ∑' k : ℕ, Real.cos (((k + 1 : ℕ) : ℝ) * t * Real.log (p : ℕ)) /
          (((k + 1 : ℕ) : ℝ) * ((p : ℕ) : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ))) := by
    have h1 : (∑' p : ℕ, if p.Prime then
          ∑' k : ℕ, Real.cos (((k + 1 : ℕ) : ℝ) * t * Real.log p) /
            (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ))) else 0) =
        ∑' p : {p : ℕ // p.Prime},
          if (p : ℕ).Prime then
            ∑' k : ℕ, Real.cos (((k + 1 : ℕ) : ℝ) * t * Real.log (p : ℕ)) /
              (((k + 1 : ℕ) : ℝ) * ((p : ℕ) : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ))) else 0 := by
      exact (tsum_subtype_eq_of_support_subset (s := {p : ℕ | p.Prime})
        (fun p hp ↦ by by_contra h; exact hp (ite_eq_right_iff.mpr fun h' ↦ (h h').elim))).symm
    rw [h1]
    refine Equiv.tsum_eq (Equiv.refl _) _ |>.symm.trans (tsum_congr fun p ↦ ?_)
    exact ite_eq_left_iff.mpr fun h ↦ (h p.2).elim
  rw [hsub]
  exact tsum_congr fun p ↦ neg_log_one_sub_re_eq_tsum p.2 hσ t

/-- Short-interval average of $\log \|\zeta(1 + \sigma + i t)\|$ on $[T_0 - a, T_0 + a]$
($\sigma > 0$, $a > 0$). -/
lemma avg_log_norm_riemannZeta {σ a : ℝ} (hσ : 0 < σ) (ha : 0 < a) (T₀ : ℝ) :
    (2 * a)⁻¹ * ∫ u in (-a)..a, Real.log ‖riemannZeta (1 + (σ : ℂ) + ((T₀ + u : ℝ) : ℂ) * I)‖ =
      ∑' p : ℕ, if p.Prime then
        ∑' k : ℕ, Real.cos (((k + 1 : ℕ) : ℝ) * T₀ * Real.log p) *
          (Real.sin (((k + 1 : ℕ) : ℝ) * a * Real.log p) / (((k + 1 : ℕ) : ℝ) * a * Real.log p)) /
          (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ)))
      else 0 := by
  -- Termwise integration via dominated convergence on [-a, a]
  let f : ℕ → ℝ → ℝ := fun p u ↦ if p.Prime then
    ∑' k : ℕ, Real.cos (((k + 1 : ℕ) : ℝ) * (T₀ + u) * Real.log p) /
      (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ))) else 0
  let M : ℕ → ℝ := fun p ↦ if p.Prime then 2 * ((p : ℝ) ^ (1 + σ))⁻¹ else 0
  have hM_sum : Summable M :=
    ((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + σ)).mul_left 2).of_nonneg_of_le
      (fun p ↦ by dsimp only [M]; split_ifs <;> positivity)
      (fun p ↦ by dsimp only [M]; split_ifs <;> [exact le_rfl; positivity])
  have hf_le_M : ∀ p : ℕ, ∀ u : ℝ, ‖f p u‖ ≤ M p := by
    intro p u; dsimp only [f, M]; split_ifs with hp
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hp0 : (0 : ℝ) < p := zero_lt_two.trans_le hp2
      set r : ℝ := ((p : ℝ) ^ (1 + σ))⁻¹
      have hr0 : 0 ≤ r := by positivity
      have hr_le : r ≤ 1 / 2 := by
        dsimp only [r]
        rw [inv_eq_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hp0 _) zero_lt_two]
        have hge2 : (2 : ℝ) ≤ (p : ℝ) ^ (1 + σ) := by
          calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
            _ ≤ (2 : ℝ) ^ (1 + σ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
            _ ≤ (p : ℝ) ^ (1 + σ) := Real.rpow_le_rpow zero_le_two hp2 (by linarith)
        linarith
      have hgeom : HasSum (fun k : ℕ ↦ r ^ (k + 1)) (r * (1 - r)⁻¹) := by
        simpa [pow_succ'] using
          (hasSum_geometric_of_lt_one hr0 (hr_le.trans_lt (by norm_num))).mul_left r
      have hterm_le : ∀ k : ℕ,
          ‖Real.cos (((k + 1 : ℕ) : ℝ) * (T₀ + u) * Real.log p) /
            (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ)))‖ ≤ r ^ (k + 1) := by
        intro k
        rw [Real.norm_eq_abs, abs_div,
          abs_of_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hp0 _))]
        have hrp : ((p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ)))⁻¹ = r ^ (k + 1) := by
          dsimp only [r]
          rw [mul_comm (((k + 1 : ℕ) : ℝ)), Real.rpow_mul hp0.le, Real.rpow_natCast, inv_pow]
        calc |Real.cos (((k + 1 : ℕ) : ℝ) * (T₀ + u) * Real.log p)| /
              (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ)))
            ≤ 1 / (1 * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ))) :=
              div_le_div₀ zero_le_one (Real.abs_cos_le_one _)
                (mul_pos zero_lt_one (Real.rpow_pos_of_pos hp0 _))
                (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_pos k)
                  (Real.rpow_pos_of_pos hp0 _).le)
          _ = r ^ (k + 1) := by rw [one_mul, one_div, hrp]
      calc ‖∑' k : ℕ, Real.cos (((k + 1 : ℕ) : ℝ) * (T₀ + u) * Real.log p) /
              (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ)))‖
          ≤ ∑' k : ℕ, ‖Real.cos (((k + 1 : ℕ) : ℝ) * (T₀ + u) * Real.log p) /
              (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ)))‖ :=
            norm_tsum_le_tsum_norm (hgeom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le)
        _ ≤ ∑' k : ℕ, r ^ (k + 1) :=
            Summable.tsum_le_tsum hterm_le
              (hgeom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le) hgeom.summable
        _ = r * (1 - r)⁻¹ := hgeom.tsum_eq
        _ ≤ r * 2 := by
            apply mul_le_mul_of_nonneg_left _ hr0
            rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
        _ = 2 * r := mul_comm _ _
    · simp
  have hf_cont : ∀ p : ℕ, Continuous (f p) := by
    intro p; dsimp only [f]; split_ifs with hp
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hp0 : (0 : ℝ) < p := zero_lt_two.trans_le hp2
      set r : ℝ := ((p : ℝ) ^ (1 + σ))⁻¹
      have hr_le : r ≤ 1 / 2 := by
        dsimp only [r]
        rw [inv_eq_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hp0 _) zero_lt_two]
        have hge2 : (2 : ℝ) ≤ (p : ℝ) ^ (1 + σ) := by
          calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
            _ ≤ (2 : ℝ) ^ (1 + σ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
            _ ≤ (p : ℝ) ^ (1 + σ) := Real.rpow_le_rpow zero_le_two hp2 (by linarith)
        linarith
      refine continuous_tsum (fun k ↦ by fun_prop)
        (summable_geometric_of_lt_one (by positivity) (hr_le.trans_lt (by norm_num))
          |>.comp_injective Nat.succ_injective) fun k u ↦ ?_
      rw [Real.norm_eq_abs, abs_div,
        abs_of_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hp0 _))]
      have hrp : ((p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ)))⁻¹ = r ^ (k + 1) := by
        dsimp only [r]
        rw [mul_comm (((k + 1 : ℕ) : ℝ)), Real.rpow_mul hp0.le, Real.rpow_natCast, inv_pow]
      calc |Real.cos (((k + 1 : ℕ) : ℝ) * (T₀ + u) * Real.log p)| /
            (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ)))
          ≤ 1 / (1 * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ))) :=
            div_le_div₀ zero_le_one (Real.abs_cos_le_one _)
              (mul_pos zero_lt_one (Real.rpow_pos_of_pos hp0 _))
              (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_pos k)
                (Real.rpow_pos_of_pos hp0 _).le)
        _ = r ^ (k + 1) := by rw [one_mul, one_div, hrp]
    · exact continuous_const
  have hint_outer : (∫ u in (-a)..a, ∑' p : ℕ, f p u) = ∑' p : ℕ, ∫ u in (-a)..a, f p u := by
    have hsum_int : Summable (fun p : ℕ ↦ ∫ u in Set.Ioc (-a) a, ‖f p u‖) := by
      refine (hM_sum.mul_left (2 * a)).of_nonneg_of_le
        (fun p ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _) fun p ↦ ?_
      calc (∫ u in Set.Ioc (-a) a, ‖f p u‖)
          ≤ ∫ _ in Set.Ioc (-a) a, M p :=
            setIntegral_mono_on ((hf_cont p).norm.integrableOn_Ioc)
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
              fun u _ ↦ hf_le_M p u
        _ = (2 * a) * M p := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
              ENNReal.toReal_ofReal (by linarith)]; ring
    rw [intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
    simp_rw [intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
    exact MeasureTheory.integral_tsum (fun p ↦ (hf_cont p).aestronglyMeasurable.restrict)
      (by
        have h := hsum_int
        have heq : (fun p ↦ ∫⁻ u in Set.Ioc (-a) a, ‖f p u‖ₑ) =
            fun p ↦ ENNReal.ofReal (∫ u in Set.Ioc (-a) a, ‖f p u‖) := by
          ext p
          rw [MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm
            ((hf_cont p).integrableOn_Ioc)]
        rw [heq, ← ENNReal.ofReal_tsum_of_nonneg
          (fun p ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _) h]
        exact ENNReal.ofReal_ne_top)
  have heq_fn : (fun u : ℝ ↦ Real.log ‖riemannZeta (1 + (σ : ℂ) + ((T₀ + u : ℝ) : ℂ) * I)‖) =
      fun u ↦ ∑' p : ℕ, f p u := by
    ext u; exact log_norm_riemannZeta_eq_tsum_prime_pow hσ (T₀ + u)
  rw [heq_fn, hint_outer, ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  dsimp only [f]; split_ifs with hp
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : (0 : ℝ) < p := zero_lt_two.trans_le hp2
    have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (one_lt_two.trans_le hp2)
    set r : ℝ := ((p : ℝ) ^ (1 + σ))⁻¹
    have hr_le : r ≤ 1 / 2 := by
      dsimp only [r]
      rw [inv_eq_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hp0 _) zero_lt_two]
      have hge2 : (2 : ℝ) ≤ (p : ℝ) ^ (1 + σ) := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ (1 + σ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          _ ≤ (p : ℝ) ^ (1 + σ) := Real.rpow_le_rpow zero_le_two hp2 (by linarith)
      linarith
    have hint_inner : (∫ u in (-a)..a,
        ∑' k : ℕ, Real.cos (((k + 1 : ℕ) : ℝ) * (T₀ + u) * Real.log p) /
          (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ)))) =
        ∑' k : ℕ, ∫ u in (-a)..a,
          Real.cos (((k + 1 : ℕ) : ℝ) * (T₀ + u) * Real.log p) /
            (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ))) := by
      have hsum_k : Summable (fun k : ℕ ↦ (2 * a) * r ^ (k + 1)) :=
        ((summable_geometric_of_lt_one (by positivity)
          (hr_le.trans_lt (by norm_num))).comp_injective Nat.succ_injective).mul_left (2 * a)
      rw [intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
      simp_rw [intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
      refine MeasureTheory.integral_tsum
        (fun k ↦ (by fun_prop : Continuous _).aestronglyMeasurable) ?_
      have hle_k : ∀ k : ℕ, ∫ u in Set.Ioc (-a) a,
          ‖Real.cos (((k + 1 : ℕ) : ℝ) * (T₀ + u) * Real.log p) /
            (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ)))‖ ≤
          (2 * a) * r ^ (k + 1) := by
        intro k
        calc (∫ u in Set.Ioc (-a) a,
              ‖Real.cos (((k + 1 : ℕ) : ℝ) * (T₀ + u) * Real.log p) /
                (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ)))‖)
            ≤ ∫ _ in Set.Ioc (-a) a, r ^ (k + 1) := by
              refine setIntegral_mono_on ((by fun_prop : Continuous _).integrableOn_Ioc)
                (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun u _ ↦ ?_
              rw [Real.norm_eq_abs, abs_div,
                abs_of_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hp0 _))]
              have hrp : ((p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ)))⁻¹ = r ^ (k + 1) := by
                dsimp only [r]
                rw [mul_comm (((k + 1 : ℕ) : ℝ)), Real.rpow_mul hp0.le, Real.rpow_natCast, inv_pow]
              calc |Real.cos (((k + 1 : ℕ) : ℝ) * (T₀ + u) * Real.log p)| /
                    (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ)))
                  ≤ 1 / (1 * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ))) :=
                    div_le_div₀ zero_le_one (Real.abs_cos_le_one _)
                      (mul_pos zero_lt_one (Real.rpow_pos_of_pos hp0 _))
                      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_pos k)
                        (Real.rpow_pos_of_pos hp0 _).le)
                _ = r ^ (k + 1) := by rw [one_mul, one_div, hrp]
          _ = (2 * a) * r ^ (k + 1) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
                ENNReal.toReal_ofReal (by linarith)]; ring
      have hs_int : Summable (fun k : ℕ ↦ ∫ u in Set.Ioc (-a) a,
          ‖Real.cos (((k + 1 : ℕ) : ℝ) * (T₀ + u) * Real.log p) /
            (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ)))‖) :=
        hsum_k.of_nonneg_of_le
          (fun _ ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _) hle_k
      have heq : (fun k : ℕ ↦ ∫⁻ u in Set.Ioc (-a) a,
            ‖Real.cos (((k + 1 : ℕ) : ℝ) * (T₀ + u) * Real.log p) /
              (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ)))‖ₑ) =
          fun k ↦ ENNReal.ofReal (∫ u in Set.Ioc (-a) a,
            ‖Real.cos (((k + 1 : ℕ) : ℝ) * (T₀ + u) * Real.log p) /
              (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ)))‖) := by
        ext k
        exact (MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm
          ((by fun_prop : Continuous _).integrableOn_Ioc)).symm
      rw [heq, ← ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _) hs_int]
      exact ENNReal.ofReal_ne_top
    rw [hint_inner, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [intervalIntegral.integral_div]
    have hcos := avg_cos_shift (T₀ := T₀) (a := a)
      (ω := ((k + 1 : ℕ) : ℝ) * Real.log p) ha (mul_pos (by positivity) hlp)
    have hcongr : (∫ u in (-a)..a, Real.cos (((k + 1 : ℕ) : ℝ) * (T₀ + u) * Real.log p)) =
        ∫ u in (-a)..a, Real.cos (((k + 1 : ℕ) : ℝ) * Real.log p * (T₀ + u)) :=
      intervalIntegral.integral_congr fun u _ ↦ by ring_nf
    rw [hcongr, show (2 * a)⁻¹ * ((∫ u in (-a)..a,
        Real.cos (((k + 1 : ℕ) : ℝ) * Real.log p * (T₀ + u))) /
        (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ)))) =
      ((2 * a)⁻¹ * ∫ u in (-a)..a,
        Real.cos (((k + 1 : ℕ) : ℝ) * Real.log p * (T₀ + u))) /
        (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ))) by ring, hcos]
    ring_nf
  · simp

/-! ### 3. Reciprocal Short-Interval Lower Bound -/

/-- **Unconditional short-interval $L^1$ lower bound for $\|\zeta(1 + i t)\|^{-1}$**
(`\label{thm:lseries-zeta-short-lower}`(ii)): there exists an absolute constant
$C_{\mathrm{low}} > 0$ such that for all $\delta \in (0, 1]$ and **all** $T \in \mathbb{R}$,
$$\int_T^{T + \delta} \|\zeta(1 + i t)\|^{-1}\,dt
  \ge \frac{e^{-\gamma}}{4}\,\delta^2 - C_{\mathrm{low}}\,\delta^4.$$ -/
theorem exists_short_interval_integral_inv_norm_ge :
    ∃ C_low : ℝ, 0 < C_low ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ T : ℝ,
      shortIntervalRecipConst * δ ^ 2 - C_low * δ ^ 4 ≤
        ∫ t in T..(T + δ), ‖riemannZeta (1 + (t : ℂ) * I)‖⁻¹ := by
  obtain ⟨C, hC, hSM⟩ := exists_abs_tsum_prime_abs_sinc_add_defect_sub_le
  refine ⟨shortIntervalRecipConst * C / 4, by
      have := shortIntervalRecipConst_pos; positivity,
    fun δ hδ hδ1 T ↦ ?_⟩
  set a : ℝ := δ / 2
  set T₀ : ℝ := T + a
  have ha : 0 < a := half_pos hδ
  have ha_half : a ≤ 1 / 2 := by dsimp only [a]; linarith
  -- Step 1: Uniform lower bound on Re(s) = 1 + σ for all σ > 0
  have hσ_lb : ∀ σ : ℝ, 0 < σ →
      shortIntervalRecipConst * δ ^ 2 - (shortIntervalRecipConst * C / 4) * δ ^ 4 ≤
        ∫ t in T..(T + δ), ‖riemannZeta (1 + (σ : ℂ) + (t : ℂ) * I)‖⁻¹ := by
    intro σ hσ
    have hcont : ContinuousOn (fun u : ℝ ↦
        -Real.log ‖riemannZeta (1 + (σ : ℂ) + ((T₀ + u : ℝ) : ℂ) * I)‖) (Set.Icc (-a) a) := by
      have hc1 : Continuous (fun u : ℝ ↦ (1 : ℂ) + (σ : ℂ) + ((T₀ + u : ℝ) : ℂ) * I) := by
        fun_prop
      have hc2 : Continuous (fun u : ℝ ↦ riemannZeta (1 + (σ : ℂ) + ((T₀ + u : ℝ) : ℂ) * I)) :=
        continuous_iff_continuousAt.mpr fun u ↦
          (differentiableAt_riemannZeta (by
            intro h; have := congrArg Complex.re h; simp at this; linarith)).continuousAt.comp
            hc1.continuousAt
      exact (hc2.continuousOn.norm.log fun u _ ↦
        norm_ne_zero_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by simp [hσ]))).neg
    have hj := exp_avg_le_avg_exp (a := -a) (b := a) (by linarith) hcont
    have hba : a - -a = 2 * a := by ring
    rw [hba] at hj
    have hexp_eq : (∫ u in (-a)..a,
        Real.exp (-Real.log ‖riemannZeta (1 + (σ : ℂ) + ((T₀ + u : ℝ) : ℂ) * I)‖)) =
        ∫ t in T..(T + δ), ‖riemannZeta (1 + (σ : ℂ) + (t : ℂ) * I)‖⁻¹ := by
      have h1 : (∫ u in (-a)..a,
          Real.exp (-Real.log ‖riemannZeta (1 + (σ : ℂ) + ((T₀ + u : ℝ) : ℂ) * I)‖)) =
          ∫ u in (-a)..a, ‖riemannZeta (1 + (σ : ℂ) + ((T₀ + u : ℝ) : ℂ) * I)‖⁻¹ := by
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        have hpos : 0 < ‖riemannZeta (1 + (σ : ℂ) + ((T₀ + u : ℝ) : ℂ) * I)‖ :=
          norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by simp [hσ]))
        rw [Real.exp_neg, Real.exp_log hpos]
      rw [h1]
      have hsh := intervalIntegral.integral_comp_add_left
        (fun t : ℝ ↦ ‖riemannZeta (1 + (σ : ℂ) + (t : ℂ) * I)‖⁻¹) T₀ (a := -a) (b := a)
      rw [show T₀ + -a = T by dsimp only [T₀]; ring,
        show T₀ + a = T + δ by dsimp only [T₀, a]; ring] at hsh
      exact hsh
    rw [hexp_eq, intervalIntegral.integral_neg, mul_neg, avg_log_norm_riemannZeta hσ ha T₀] at hj
    -- Compare the exponent against -(∑' |sinc|/p + ∑' d_p)
    have hexp_ge : -((∑' p : ℕ, if p.Prime then
          |Real.sin (a * Real.log p)| / ((p : ℝ) * (a * Real.log p)) else 0) +
        (∑' p : ℕ, EulerProduct.primeLogDefect p)) ≤
        -(∑' p : ℕ, if p.Prime then
          ∑' k : ℕ, Real.cos (((k + 1 : ℕ) : ℝ) * T₀ * Real.log p) *
            (Real.sin (((k + 1 : ℕ) : ℝ) * a * Real.log p) /
              (((k + 1 : ℕ) : ℝ) * a * Real.log p)) /
            (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ))) else 0) := by
      rw [neg_le_neg_iff, ← Summable.tsum_add (summable_prime_abs_sinc ha)
        EulerProduct.summable_primeLogDefect]
      refine Summable.tsum_le_tsum (fun p ↦ ?_) ?_
        ((summable_prime_abs_sinc ha).add EulerProduct.summable_primeLogDefect)
      · split_ifs with hp
        · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
          have hp0 : (0 : ℝ) < p := zero_lt_two.trans_le hp2
          have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (one_lt_two.trans_le hp2)
          have hdef_sum : HasSum (fun k : ℕ ↦ 1 / (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2)))
              (EulerProduct.primeLogDefect p) := by
            rw [EulerProduct.primeLogDefect_apply_of_prime hp]
            have h1 := Real.hasSum_pow_div_log_of_abs_lt_one (x := (p : ℝ)⁻¹)
              (by
                rw [abs_inv, abs_of_pos hp0, inv_lt_one_iff₀]; right
                exact one_lt_two.trans_le hp2)
            rw [← hasSum_nat_add_iff' 1] at h1
            simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one] at h1
            rw [one_div]
            refine h1.congr_fun fun k ↦ ?_
            rw [inv_pow]
            have hcast : ((k + 1 : ℕ) : ℝ) + 1 = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
            rw [hcast]
            field_simp [hp0.ne', (show ((k + 2 : ℕ) : ℝ) ≠ 0 by positivity)]
          have hterm_k : ∀ k : ℕ,
              Real.cos (((k + 1 : ℕ) : ℝ) * T₀ * Real.log p) *
                (Real.sin (((k + 1 : ℕ) : ℝ) * a * Real.log p) /
                  (((k + 1 : ℕ) : ℝ) * a * Real.log p)) /
                (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ))) ≤
              if k = 0 then |Real.sin (a * Real.log p)| / ((p : ℝ) * (a * Real.log p))
              else 1 / (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (k + 1)) := by
            intro k
            have hpk : (p : ℝ) ^ (k + 1) ≤ (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ)) := by
              rw [← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le (one_le_two.trans hp2) (by nlinarith)
            split_ifs with hk
            · subst hk
              simp only [zero_add, Nat.cast_one, one_mul]
              have hle1 : Real.cos (T₀ * Real.log p) *
                  (Real.sin (a * Real.log p) / (a * Real.log p)) ≤
                  |Real.sin (a * Real.log p)| / (a * Real.log p) := by
                calc _ ≤ |Real.cos (T₀ * Real.log p) *
                      (Real.sin (a * Real.log p) / (a * Real.log p))| := le_abs_self _
                  _ = |Real.cos (T₀ * Real.log p)| *
                      (|Real.sin (a * Real.log p)| / (a * Real.log p)) := by
                      rw [abs_mul, abs_div, abs_of_pos (mul_pos ha hlp)]
                  _ ≤ 1 * (|Real.sin (a * Real.log p)| / (a * Real.log p)) :=
                      mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)
                  _ = |Real.sin (a * Real.log p)| / (a * Real.log p) := one_mul _
              calc _ ≤ (|Real.sin (a * Real.log p)| / (a * Real.log p)) /
                    ((p : ℝ) ^ (1 + σ)) :=
                    div_le_div_of_nonneg_right hle1 (Real.rpow_pos_of_pos hp0 _).le
                _ ≤ (|Real.sin (a * Real.log p)| / (a * Real.log p)) / (p : ℝ) :=
                    div_le_div_of_nonneg_left (by positivity) hp0 (by simpa using hpk)
                _ = |Real.sin (a * Real.log p)| / ((p : ℝ) * (a * Real.log p)) := by ring
            · have hsinc_le : |Real.sin (((k + 1 : ℕ) : ℝ) * a * Real.log p) /
                  (((k + 1 : ℕ) : ℝ) * a * Real.log p)| ≤ 1 := by
                have hy : 0 < ((k + 1 : ℕ) : ℝ) * a * Real.log p := by positivity
                rw [abs_div, abs_of_pos hy, div_le_one hy]
                exact Real.abs_sin_le_abs.trans_eq (abs_of_pos hy)
              have hnum_le : Real.cos (((k + 1 : ℕ) : ℝ) * T₀ * Real.log p) *
                  (Real.sin (((k + 1 : ℕ) : ℝ) * a * Real.log p) /
                    (((k + 1 : ℕ) : ℝ) * a * Real.log p)) ≤ 1 := by
                calc _ ≤ |Real.cos (((k + 1 : ℕ) : ℝ) * T₀ * Real.log p) *
                      (Real.sin (((k + 1 : ℕ) : ℝ) * a * Real.log p) /
                        (((k + 1 : ℕ) : ℝ) * a * Real.log p))| := le_abs_self _
                  _ = |Real.cos (((k + 1 : ℕ) : ℝ) * T₀ * Real.log p)| *
                      |Real.sin (((k + 1 : ℕ) : ℝ) * a * Real.log p) /
                        (((k + 1 : ℕ) : ℝ) * a * Real.log p)| := abs_mul _ _
                  _ ≤ 1 * 1 :=
                      mul_le_mul (Real.abs_cos_le_one _) hsinc_le (abs_nonneg _) zero_le_one
                  _ = 1 := mul_one 1
              calc _ ≤ 1 / (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ))) :=
                    div_le_div_of_nonneg_right hnum_le (by positivity)
                _ ≤ 1 / (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (k + 1)) :=
                    div_le_div_of_nonneg_left zero_le_one (by positivity)
                      (mul_le_mul_of_nonneg_left hpk (by positivity))
          have hrhs_sum : HasSum (fun k : ℕ ↦
                if k = 0 then |Real.sin (a * Real.log p)| / ((p : ℝ) * (a * Real.log p))
                else 1 / (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (k + 1)))
              (|Real.sin (a * Real.log p)| / ((p : ℝ) * (a * Real.log p)) +
                EulerProduct.primeLogDefect p) := by
            rw [← hasSum_nat_add_iff' 1]
            simp only [Finset.sum_range_one, ↓reduceIte, add_sub_cancel_left]
            exact hdef_sum.congr_fun fun k ↦ by
              rw [ite_eq_right_iff.mpr fun h ↦ (Nat.succ_ne_zero k h).elim]
          have hlhs_sum : Summable (fun k : ℕ ↦
              Real.cos (((k + 1 : ℕ) : ℝ) * T₀ * Real.log p) *
                (Real.sin (((k + 1 : ℕ) : ℝ) * a * Real.log p) /
                  (((k + 1 : ℕ) : ℝ) * a * Real.log p)) /
                (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ)))) := by
            refine Summable.of_norm ?_
            have hgeom := (summable_geometric_of_lt_one (by positivity)
              (show ((p : ℝ) ^ (1 + σ))⁻¹ < 1 by
                rw [inv_lt_one_iff₀]; right
                calc (1 : ℝ) < 2 := one_lt_two
                  _ = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
                  _ ≤ (2 : ℝ) ^ (1 + σ) :=
                      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
                  _ ≤ (p : ℝ) ^ (1 + σ) := Real.rpow_le_rpow zero_le_two hp2 (by linarith))
              ).comp_injective Nat.succ_injective
            refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
            rw [Real.norm_eq_abs, abs_div, abs_mul,
              abs_of_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hp0 _))]
            have hy : 0 < ((k + 1 : ℕ) : ℝ) * a * Real.log p := by positivity
            have hsinc_le : |Real.sin (((k + 1 : ℕ) : ℝ) * a * Real.log p) /
                (((k + 1 : ℕ) : ℝ) * a * Real.log p)| ≤ 1 := by
              rw [abs_div, abs_of_pos hy, div_le_one hy]
              exact Real.abs_sin_le_abs.trans_eq (abs_of_pos hy)
            have hrp : ((p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ)))⁻¹ =
                (((p : ℝ) ^ (1 + σ))⁻¹) ^ (k + 1) := by
              rw [mul_comm (((k + 1 : ℕ) : ℝ)), Real.rpow_mul hp0.le, Real.rpow_natCast, inv_pow]
            calc _ ≤ (1 * 1) / (1 * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ))) :=
                  div_le_div₀ (by norm_num)
                    (mul_le_mul (Real.abs_cos_le_one _) hsinc_le (abs_nonneg _) zero_le_one)
                    (mul_pos zero_lt_one (Real.rpow_pos_of_pos hp0 _))
                    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_pos k)
                      (Real.rpow_pos_of_pos hp0 _).le)
              _ = (((p : ℝ) ^ (1 + σ))⁻¹) ^ (k + 1) := by rw [mul_one, one_mul, one_div, hrp]
          rw [← hrhs_sum.tsum_eq]
          exact Summable.tsum_le_tsum hterm_k hlhs_sum hrhs_sum.summable
        · simp [EulerProduct.primeLogDefect_apply_of_not_prime hp]
      · refine Summable.of_norm ?_
        have hpow_sum : Summable (fun p : ℕ ↦ if p.Prime then 2 * ((p : ℝ) ^ (1 + σ))⁻¹ else 0) :=
          ((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + σ)).mul_left 2).of_nonneg_of_le
            (fun p ↦ by split_ifs <;> positivity)
            (fun p ↦ by split_ifs <;> [exact le_rfl; positivity])
        refine hpow_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
        split_ifs with hp
        · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
          have hp0 : (0 : ℝ) < p := zero_lt_two.trans_le hp2
          set r : ℝ := ((p : ℝ) ^ (1 + σ))⁻¹
          have hr_le : r ≤ 1 / 2 := by
            dsimp only [r]
            rw [inv_eq_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hp0 _) zero_lt_two]
            have hge2 : (2 : ℝ) ≤ (p : ℝ) ^ (1 + σ) := by
              calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
                _ ≤ (2 : ℝ) ^ (1 + σ) :=
                    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
                _ ≤ (p : ℝ) ^ (1 + σ) := Real.rpow_le_rpow zero_le_two hp2 (by linarith)
            linarith
          have hgeom : HasSum (fun k : ℕ ↦ r ^ (k + 1)) (r * (1 - r)⁻¹) := by
            simpa [pow_succ'] using
              (hasSum_geometric_of_lt_one (by positivity)
                (hr_le.trans_lt (by norm_num))).mul_left r
          have hle_k : ∀ k : ℕ, ‖Real.cos (((k + 1 : ℕ) : ℝ) * T₀ * Real.log p) *
              (Real.sin (((k + 1 : ℕ) : ℝ) * a * Real.log p) /
                (((k + 1 : ℕ) : ℝ) * a * Real.log p)) /
              (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ)))‖ ≤ r ^ (k + 1) := by
            intro k
            have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (one_lt_two.trans_le hp2)
            have hy : 0 < ((k + 1 : ℕ) : ℝ) * a * Real.log p := by positivity
            rw [Real.norm_eq_abs, abs_div, abs_mul,
              abs_of_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hp0 _))]
            have hsinc_le : |Real.sin (((k + 1 : ℕ) : ℝ) * a * Real.log p) /
                (((k + 1 : ℕ) : ℝ) * a * Real.log p)| ≤ 1 := by
              rw [abs_div, abs_of_pos hy, div_le_one hy]
              exact Real.abs_sin_le_abs.trans_eq (abs_of_pos hy)
            have hrp : ((p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ)))⁻¹ = r ^ (k + 1) := by
              dsimp only [r]
              rw [mul_comm (((k + 1 : ℕ) : ℝ)), Real.rpow_mul hp0.le, Real.rpow_natCast, inv_pow]
            calc _ ≤ (1 * 1) / (1 * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ))) :=
                  div_le_div₀ (by norm_num)
                    (mul_le_mul (Real.abs_cos_le_one _) hsinc_le (abs_nonneg _) zero_le_one)
                    (mul_pos zero_lt_one (Real.rpow_pos_of_pos hp0 _))
                    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_pos k)
                      (Real.rpow_pos_of_pos hp0 _).le)
              _ = r ^ (k + 1) := by rw [mul_one, one_mul, one_div, hrp]
          calc _ ≤ ∑' k : ℕ, ‖Real.cos (((k + 1 : ℕ) : ℝ) * T₀ * Real.log p) *
                (Real.sin (((k + 1 : ℕ) : ℝ) * a * Real.log p) /
                  (((k + 1 : ℕ) : ℝ) * a * Real.log p)) /
                (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ)))‖ :=
              norm_tsum_le_tsum_norm (hgeom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_k)
            _ ≤ ∑' k : ℕ, r ^ (k + 1) :=
              Summable.tsum_le_tsum hle_k
                (hgeom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_k) hgeom.summable
            _ = r * (1 - r)⁻¹ := hgeom.tsum_eq
            _ ≤ 2 * r := by
                rw [mul_comm]; apply mul_le_mul_of_nonneg_right _ (by positivity)
                rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
        · simp
    have hSM_ub := (abs_le.mp (hSM a ha ha_half)).2
    have h2a_eq : 2 * a = δ := by dsimp only [a]; ring
    have hexp_chain : shortIntervalRecipConst * δ - (shortIntervalRecipConst * C / 4) * δ ^ 3 ≤
        (2 * a)⁻¹ * ∫ t in T..(T + δ), ‖riemannZeta (1 + (σ : ℂ) + (t : ℂ) * I)‖⁻¹ := by
      have h1 : -(Real.eulerMascheroniConstant - Real.log (a / 2)) - C * a ^ 2 ≤
          -((∑' p : ℕ, if p.Prime then
              |Real.sin (a * Real.log p)| / ((p : ℝ) * (a * Real.log p)) else 0) +
            (∑' p : ℕ, EulerProduct.primeLogDefect p)) := by linarith
      calc shortIntervalRecipConst * δ - (shortIntervalRecipConst * C / 4) * δ ^ 3
          = (Real.exp (-Real.eulerMascheroniConstant) * (a / 2)) * (1 - C * a ^ 2) := by
            rw [shortIntervalRecipConst_def]; dsimp only [a]; ring
        _ ≤ (Real.exp (-Real.eulerMascheroniConstant) * (a / 2)) * Real.exp (-C * a ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith [Real.add_one_le_exp (-C * a ^ 2)]
        _ = Real.exp (-(Real.eulerMascheroniConstant - Real.log (a / 2)) - C * a ^ 2) := by
            rw [show -(Real.eulerMascheroniConstant - Real.log (a / 2)) - C * a ^ 2 =
                -Real.eulerMascheroniConstant + Real.log (a / 2) + (-C * a ^ 2) by ring,
              Real.exp_add, Real.exp_add, Real.exp_log (half_pos ha)]
        _ ≤ Real.exp (-((∑' p : ℕ, if p.Prime then
                |Real.sin (a * Real.log p)| / ((p : ℝ) * (a * Real.log p)) else 0) +
              (∑' p : ℕ, EulerProduct.primeLogDefect p))) := Real.exp_le_exp.mpr h1
        _ ≤ Real.exp (-(∑' p : ℕ, if p.Prime then
              ∑' k : ℕ, Real.cos (((k + 1 : ℕ) : ℝ) * T₀ * Real.log p) *
                (Real.sin (((k + 1 : ℕ) : ℝ) * a * Real.log p) /
                  (((k + 1 : ℕ) : ℝ) * a * Real.log p)) /
                (((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 + σ))) else 0)) :=
            Real.exp_le_exp.mpr hexp_ge
        _ ≤ (2 * a)⁻¹ * ∫ t in T..(T + δ), ‖riemannZeta (1 + (σ : ℂ) + (t : ℂ) * I)‖⁻¹ := hj
    have hmul := mul_le_mul_of_nonneg_left hexp_chain hδ.le
    rw [h2a_eq, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul] at hmul
    linarith
  -- Step 2: Dominated convergence as σ → 0+
  let g : ℝ × ℝ → ℝ := fun x ↦
    if x.1 = 0 ∧ x.2 = 0 then 0 else ‖riemannZeta (1 + (x.1 : ℂ) + (x.2 : ℂ) * I)‖⁻¹
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc T (T + δ)) := by
    intro ⟨σ, t⟩ hmem
    by_cases h0 : σ = 0 ∧ t = 0
    · rcases h0 with ⟨rfl, rfl⟩
      have hres := riemannZeta_residue_one
      have hlim : Tendsto (fun x : ℝ × ℝ ↦ g x)
          (𝓝[Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc T (T + δ)] (0, 0)) (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ × ℝ ↦ ((x.1 : ℂ) + (x.2 : ℂ) * I) *
            riemannZeta (1 + (x.1 : ℂ) + (x.2 : ℂ) * I))
            (𝓝[≠] (0, 0)) (𝓝 1) := by
          have hmap : Tendsto (fun x : ℝ × ℝ ↦ (1 : ℂ) + (x.1 : ℂ) + (x.2 : ℂ) * I)
              (𝓝[≠] (0, 0)) (𝓝[≠] (1 : ℂ)) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨by
              have hc : Continuous (fun x : ℝ × ℝ ↦ (1 : ℂ) + (x.1 : ℂ) + (x.2 : ℂ) * I) := by
                fun_prop
              simpa using (hc.continuousAt (x := ((0 : ℝ), (0 : ℝ)))).tendsto.mono_left
                nhdsWithin_le_nhds, ?_⟩
            filter_upwards [self_mem_nhdsWithin] with x hx
            intro heq
            apply hx
            have hre : x.1 = 0 := by simpa using congrArg Complex.re heq
            have him : x.2 = 0 := by simpa using congrArg Complex.im heq
            exact Prod.ext hre him
          have hc := hres.comp hmap
          refine hc.congr fun x ↦ ?_
          dsimp only [Function.comp_def]; ring_nf
        have hnorm_lim : Tendsto (fun x : ℝ × ℝ ↦ ‖(x.1 : ℂ) + (x.2 : ℂ) * I‖ *
            ‖riemannZeta (1 + (x.1 : ℂ) + (x.2 : ℂ) * I)‖) (𝓝[≠] (0, 0)) (𝓝 1) := by
          simpa [norm_mul] using h1.norm
        have hnum_lim : Tendsto (fun x : ℝ × ℝ ↦ ‖(x.1 : ℂ) + (x.2 : ℂ) * I‖)
            (𝓝[≠] (0, 0)) (𝓝 0) := by
          have hc : Continuous (fun x : ℝ × ℝ ↦ ‖(x.1 : ℂ) + (x.2 : ℂ) * I‖) := by fun_prop
          simpa using (hc.continuousAt (x := ((0 : ℝ), (0 : ℝ)))).tendsto.mono_left
            nhdsWithin_le_nhds
        have hquot : Tendsto (fun x : ℝ × ℝ ↦ g x) (𝓝[≠] (0, 0)) (𝓝 0) := by
          have hdiv := hnum_lim.div hnorm_lim one_ne_zero
          rw [zero_div] at hdiv
          refine hdiv.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with x hx
          have hne : ¬ (x.1 = 0 ∧ x.2 = 0) := fun ⟨h1, h2⟩ ↦ hx (Prod.ext h1 h2)
          have hznz : ‖(x.1 : ℂ) + (x.2 : ℂ) * I‖ ≠ 0 := by
            intro h; rw [norm_eq_zero] at h
            exact hne ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩
          simp only [Pi.div_apply, g, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
          field_simp [hznz]
        have hca : ContinuousAt g (0, 0) :=
          continuousWithinAt_compl_self.mp (by simpa [ContinuousWithinAt, g] using hquot)
        simpa [g] using hca.continuousWithinAt.tendsto
      simpa [ContinuousWithinAt, g] using hlim
    · have hne1 : (1 : ℂ) + (σ : ℂ) + (t : ℂ) * I ≠ 1 := by
        intro h; apply h0
        exact ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩
      have hre : 1 ≤ ((1 : ℂ) + (σ : ℂ) + (t : ℂ) * I).re := by simp [hmem.1.1]
      have hznz : ‖riemannZeta (1 + (σ : ℂ) + (t : ℂ) * I)‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (riemannZeta_ne_zero_of_one_le_re hre)
      have hf : Continuous (fun x : ℝ × ℝ ↦ (1 : ℂ) + (x.1 : ℂ) + (x.2 : ℂ) * I) := by fun_prop
      have hc : ContinuousAt (fun x : ℝ × ℝ ↦
          ‖riemannZeta (1 + (x.1 : ℂ) + (x.2 : ℂ) * I)‖⁻¹) (σ, t) :=
        ((differentiableAt_riemannZeta hne1).continuousAt.comp
          (f := fun x : ℝ × ℝ ↦ (1 : ℂ) + (x.1 : ℂ) + (x.2 : ℂ) * I)
          hf.continuousAt).norm.inv₀ hznz
      have hev : ∀ᶠ x : ℝ × ℝ in 𝓝 (σ, t), g x =
          ‖riemannZeta (1 + (x.1 : ℂ) + (x.2 : ℂ) * I)‖⁻¹ := by
        have hset : {x : ℝ × ℝ | ¬ (x.1 = 0 ∧ x.2 = 0)} = {((0 : ℝ), (0 : ℝ))}ᶜ := by
          ext ⟨x1, x2⟩; simp [Prod.ext_iff]
        have hopen : IsOpen {x : ℝ × ℝ | ¬ (x.1 = 0 ∧ x.2 = 0)} := by
          rw [hset]; exact isClosed_singleton.isOpen_compl
        filter_upwards [hopen.mem_nhds h0] with x hx
        dsimp only [g]; exact ite_eq_right_iff.mpr (fun h ↦ (hx h).elim)
      exact (hc.congr (hev.mono fun _ h ↦ h.symm)).continuousWithinAt
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc T (T + δ)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hg_cont
  have htend : Tendsto (fun σ : ℝ ↦
      ∫ t in T..(T + δ), ‖riemannZeta (1 + (σ : ℂ) + (t : ℂ) * I)‖⁻¹) (𝓝[>] 0)
      (𝓝 (∫ t in T..(T + δ), ‖riemannZeta (1 + (t : ℂ) * I)‖⁻¹)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
      ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with σ hσ
      have hcont : Continuous (fun t : ℝ ↦ ‖riemannZeta (1 + (σ : ℂ) + (t : ℂ) * I)‖⁻¹) := by
        have hf : Continuous (fun t : ℝ ↦ (1 : ℂ) + (σ : ℂ) + (t : ℂ) * I) := by fun_prop
        refine continuous_iff_continuousAt.mpr fun t ↦ ?_
        have hne : (1 : ℂ) + (σ : ℂ) + (t : ℂ) * I ≠ 1 := by
          intro h; have := congrArg Complex.re h; simp at this; linarith [hσ.1]
        have hnz : ‖riemannZeta (1 + (σ : ℂ) + (t : ℂ) * I)‖ ≠ 0 :=
          norm_ne_zero_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by simp [hσ.1]))
        exact ((differentiableAt_riemannZeta hne).continuousAt.comp
          (f := fun t : ℝ ↦ (1 : ℂ) + (σ : ℂ) + (t : ℂ) * I) hf.continuousAt).norm.inv₀ hnz
      exact hcont.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with σ hσ
      refine Eventually.of_forall fun t ht ↦ ?_
      rw [Set.uIoc_of_le (by linarith)] at ht
      have hmem : (σ, t) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc T (T + δ) :=
        ⟨⟨hσ.1.le, hσ.2.le⟩, ⟨ht.1.le, ht.2⟩⟩
      have hbd := hM (σ, t) hmem
      dsimp only [g] at hbd
      rw [ite_eq_right_iff.mpr (fun h ↦ (hσ.1.ne' h.1).elim)] at hbd
      exact hbd
    · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with t ht _
      have ht0 : t ≠ 0 := by simpa using ht
      have hne : (1 : ℂ) + (t : ℂ) * I ≠ 1 := by
        intro h; exact ht0 (by simpa using congrArg Complex.im h)
      have hnz : ‖riemannZeta (1 + (t : ℂ) * I)‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (riemannZeta_ne_zero_of_one_le_re (by simp))
      have hc : ContinuousAt (fun σ : ℝ ↦ ‖riemannZeta (1 + (σ : ℂ) + (t : ℂ) * I)‖⁻¹) 0 := by
        have h1 : ContinuousAt (fun σ : ℝ ↦ (1 : ℂ) + (σ : ℂ) + (t : ℂ) * I) 0 := by fun_prop
        have h2 : ContinuousAt riemannZeta ((1 : ℂ) + ((0 : ℝ) : ℂ) + (t : ℂ) * I) :=
          (differentiableAt_riemannZeta (by simpa using hne)).continuousAt
        have hcomp : ContinuousAt (fun σ : ℝ ↦ riemannZeta (1 + (σ : ℂ) + (t : ℂ) * I)) 0 :=
          h2.comp (f := fun σ : ℝ ↦ (1 : ℂ) + (σ : ℂ) + (t : ℂ) * I) h1
        exact hcomp.norm.inv₀ (by simpa using hnz)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (by filter_upwards [self_mem_nhdsWithin] with σ hσ; exact hσ_lb σ hσ)

end RiemannZeta
