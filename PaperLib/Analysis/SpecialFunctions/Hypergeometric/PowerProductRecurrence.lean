module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Probability.Distributions.Digamma
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Hypergeometric Power-Product Recurrences, Digamma Sums, and Barnard–Richards–Tiedeman

This module develops four reusable components around Gauss's ordinary hypergeometric function
`ordinaryHypergeometric` (`₂F₁`):

1. **Gauss contiguous identity on the open unit ball** (`Hypergeometric`):
   `c * ₂F₁(a, b; c; z) - b * (1 - z) * ₂F₁(a + 1, b + 1; c + 1; z) =`
   `(c - b) * ₂F₁(a + 1, b; c + 1; z)` over `[RCLike 𝕂]` when `c + n ≠ 0` (`∀ n : ℕ`) and
   `‖z‖ < 1`.
2. **Cauchy-product expansion and three-term recurrence for `(1 - x) ^ p * ₂F₁(a, b; c; x)`**
   (`Real.rpowMulOrdinaryHypergeometricCoeff`):
   explicit power-series coefficients `u_n` on `|x| < 1`, initial values `u_0 = 1` and
   `u_1 = a * b / c - p`, Cauchy-product convergence `Real.rpow_mul_ordinaryHypergeometric_hasSum`,
   and the general three-term recurrence `Real.rpowMulOrdinaryHypergeometricCoeff_recurrence`
   for `n ≥ 1` derived from the degree-3 polynomial differential equation satisfied by
   `U(x) = (1 - x) ^ p * ₂F₁(a, b; c; x)` and power-series coefficient uniqueness.
3. **Digamma-difference Pochhammer series** (`Real.tsum_ascPochhammer_div_mul_inv_eq_digamma_sub`):
   for `0 < b` and `b < c`,
   `∑' n : ℕ, ((b)_{n + 1} / (c)_{n + 1}) / (n + 1) = ψ(c) - ψ(c - b)`,
   proved via Tonelli's theorem on `(0, 1)` against Euler's Beta integral and the integral
   representation of the digamma difference.
4. **Barnard–Richards–Tiedeman (2010) Conjecture I**
   (`Hypergeometric.barnardRichardsTiedemanConjecture`):
   pure `Prop` definition (no extra axioms) of the conjectured second-type power mean comparison for
   `[₂F₁(-a, b; c; x)] ^ (1 / a)` on `x ∈ (0, 1)` with threshold
   `p₀* = a * log (1 - b / c) / log (Γ(c) * Γ(c + a - b) / (Γ(c + a) * Γ(c - b)))`,
   together with concrete rational evaluation witnesses.

## Main declarations

* `Hypergeometric.mul_ordinaryHypergeometric_sub_one_sub_mul`.
* `Real.rpowMulOrdinaryHypergeometricCoeff`,
  `Real.rpowMulOrdinaryHypergeometricCoeff_def`,
  `Real.rpowMulOrdinaryHypergeometricCoeff_zero`,
  `Real.rpowMulOrdinaryHypergeometricCoeff_one`,
  `Real.rpow_mul_ordinaryHypergeometric_hasSum`,
  `Real.rpowMulOrdinaryHypergeometricCoeff_recurrence`.
* `Real.tsum_ascPochhammer_div_mul_inv_eq_digamma_sub`.
* `Hypergeometric.barnardRichardsTiedemanConjecture`,
  `Hypergeometric.barnardRichardsTiedemanConjecture_def`,
  `Hypergeometric.barnardRichardsTiedemanConjecture_iff`.
* `Real.rpow_mul_ordinaryHypergeometric_witness`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped ENNReal Nat Topology

section ContiguousUnitBall

namespace Hypergeometric

private lemma hasSum_mul_pow_shift₁ {𝕂 : Type*} [RCLike 𝕂] (g : ℕ → 𝕂) (z S : 𝕂)
    (hg : HasSum (fun m : ℕ ↦ g m * z ^ m) S) :
    HasSum (fun n : ℕ ↦ if n = 0 then 0 else g (n - 1) * z ^ n) (z * S) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one, sum_singleton, ↓reduceIte, sub_zero, Nat.add_one_ne_zero,
    Nat.add_sub_cancel]
  exact (hg.mul_left z).congr_fun fun m ↦ by rw [pow_succ]; ring

private lemma mul_ordinaryHypergeometric_sub_one_sub_mul_coeff {𝕂 : Type*} [RCLike 𝕂]
    (a b : 𝕂) {c : 𝕂} (hc : ∀ n : ℕ, c + n ≠ 0) (n : ℕ) :
    c * ordinaryHypergeometricCoefficient a b c n -
        b * ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) n +
        (if n = 0 then 0
          else b * ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) (n - 1)) =
      (c - b) * ordinaryHypergeometricCoefficient (a + 1) b (c + 1) n := by
  have hcn_ne : ∀ k : ℕ, (ascPochhammer 𝕂 k).eval (c + 1) ≠ 0 := fun k h0 ↦ by
    obtain ⟨j, _, hj⟩ := (ascPochhammer_eval_eq_zero_iff k (c + 1)).mp h0
    exact hc (j + 1) (by push_cast; linear_combination hj)
  have hck_ne : ∀ k : ℕ, (ascPochhammer 𝕂 k).eval c ≠ 0 := fun k h0 ↦ by
    obtain ⟨j, _, hj⟩ := (ascPochhammer_eval_eq_zero_iff k c).mp h0
    exact hc j (by linear_combination hj)
  cases n with
  | zero => simp [ordinaryHypergeometricCoefficient]
  | succ m =>
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hm1 : ((m : 𝕂) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hmf : (m ! : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hc_split : (ascPochhammer 𝕂 (m + 1)).eval c =
        c * (ascPochhammer 𝕂 m).eval (c + 1) := ascPochhammer_eval_succ_left m c
    have hc_step : (ascPochhammer 𝕂 (m + 1)).eval (c + 1) =
        (ascPochhammer 𝕂 m).eval (c + 1) * ((c + 1) + m) := ascPochhammer_succ_eval m (c + 1)
    have ha_step : (ascPochhammer 𝕂 (m + 1)).eval a =
        a * (ascPochhammer 𝕂 m).eval (a + 1) := ascPochhammer_eval_succ_left m a
    have ha1_step : (ascPochhammer 𝕂 (m + 1)).eval (a + 1) =
        (ascPochhammer 𝕂 m).eval (a + 1) * ((a + 1) + m) := ascPochhammer_succ_eval m (a + 1)
    have hb_step : (ascPochhammer 𝕂 (m + 1)).eval b =
        b * (ascPochhammer 𝕂 m).eval (b + 1) := ascPochhammer_eval_succ_left m b
    have hb1_step : (ascPochhammer 𝕂 (m + 1)).eval (b + 1) =
        (ascPochhammer 𝕂 m).eval (b + 1) * ((b + 1) + m) := ascPochhammer_succ_eval m (b + 1)
    have hc0 : c ≠ 0 := by simpa using hc 0
    have hcm : (ascPochhammer 𝕂 m).eval (c + 1) ≠ 0 := hcn_ne m
    have hc_m1 : c + 1 + (m : 𝕂) ≠ 0 := by
      simpa [add_assoc, Nat.cast_succ, add_comm (1 : 𝕂)] using hc (m + 1)
    simp only [ordinaryHypergeometricCoefficient, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    rw [hc_split, hc_step, ha_step, ha1_step, hb_step, hb1_step]
    field_simp [hc0, hcm, hm1, hmf, hc_m1]
    ring

/-- **Gauss contiguous identity on the open unit ball**: over `[RCLike 𝕂]`, for any `a b : 𝕂`,
`{c : 𝕂}` with `∀ n : ℕ, c + n ≠ 0`, and `{z : 𝕂}` with `‖z‖ < 1`,
`c * ₂F₁(a, b; c; z) - b * (1 - z) * ₂F₁(a + 1, b + 1; c + 1; z) =`
`(c - b) * ₂F₁(a + 1, b; c + 1; z)`. -/
theorem mul_ordinaryHypergeometric_sub_one_sub_mul {𝕂 : Type*} [RCLike 𝕂] (a b : 𝕂)
    {c : 𝕂} (hc : ∀ n : ℕ, c + n ≠ 0) {z : 𝕂} (hz : ‖z‖ < 1) :
    c * ordinaryHypergeometric a b c z -
        b * (1 - z) * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) z =
      (c - b) * ordinaryHypergeometric (a + 1) b (c + 1) z := by
  have h1 := (hasSum_ordinaryHypergeometric a b c hz).mul_left c
  have h2 := (hasSum_ordinaryHypergeometric (a + 1) (b + 1) (c + 1) hz).mul_left b
  have h2z := hasSum_mul_pow_shift₁
    (fun m ↦ b * ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) m) z
    (b * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) z)
    (h2.congr_fun fun m ↦ by ring)
  have hlhs := (h1.sub h2).add h2z
  have hrhs := (hasSum_ordinaryHypergeometric (a + 1) b (c + 1) hz).mul_left (c - b)
  have hval : c * ordinaryHypergeometric a b c z -
        b * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) z +
        z * (b * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) z) =
      (c - b) * ordinaryHypergeometric (a + 1) b (c + 1) z := by
    refine hlhs.unique (hrhs.congr_fun fun n ↦ ?_)
    have hc_eq := mul_ordinaryHypergeometric_sub_one_sub_mul_coeff a b hc n
    cases n with
    | zero => simp [mul_assoc]
    | succ m =>
      have hterm := congrArg (· * z ^ (m + 1)) hc_eq
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hterm ⊢
      linear_combination hterm
  linear_combination hval

end Hypergeometric

end ContiguousUnitBall

section PowerProductRecurrence

namespace Real

/-- Cauchy-product coefficients of `(1 - x) ^ p * ordinaryHypergeometric a b c x` around `x = 0`:
`u_n = ∑ k ∈ range (n + 1), ((-p)_{n - k} / (n - k)!) * ordinaryHypergeometricCoefficient a b c k`.
-/
@[expose] def rpowMulOrdinaryHypergeometricCoeff (a b c p : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    ((ascPochhammer ℝ (n - k)).eval (-p) / ((n - k)! : ℝ)) *
      ordinaryHypergeometricCoefficient a b c k

/-- Definitional expansion of `Real.rpowMulOrdinaryHypergeometricCoeff`. -/
theorem rpowMulOrdinaryHypergeometricCoeff_def (a b c p : ℝ) (n : ℕ) :
    rpowMulOrdinaryHypergeometricCoeff a b c p n =
      ∑ k ∈ Finset.range (n + 1),
        ((ascPochhammer ℝ (n - k)).eval (-p) / ((n - k)! : ℝ)) *
          ordinaryHypergeometricCoefficient a b c k :=
  rfl

/-- Zero-th Cauchy-product coefficient of `(1 - x) ^ p * ₂F₁(a, b; c; x)` is `1`. -/
@[simp, grind =]
theorem rpowMulOrdinaryHypergeometricCoeff_zero (a b c p : ℝ) :
    rpowMulOrdinaryHypergeometricCoeff a b c p 0 = 1 := by
  simp [rpowMulOrdinaryHypergeometricCoeff_def, ordinaryHypergeometricCoefficient]

/-- First Cauchy-product coefficient of `(1 - x) ^ p * ₂F₁(a, b; c; x)` is `a * b / c - p`. -/
@[simp, grind =]
theorem rpowMulOrdinaryHypergeometricCoeff_one (a b c p : ℝ) :
    rpowMulOrdinaryHypergeometricCoeff a b c p 1 = a * b / c - p := by
  rw [rpowMulOrdinaryHypergeometricCoeff_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
    div_one, ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X,
    ordinaryHypergeometricCoefficient, one_mul, inv_one, mul_one]
  ring

private lemma hasSum_one_sub_rpow_neg_local (b : ℝ) {y : ℝ} (hy : |y| < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval b / (n ! : ℝ) * y ^ n) ((1 - y) ^ (-b)) := by
  have hy_ball : -y ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_neg]
    exact ENNReal.ofReal_lt_one.mpr hy
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -b)).hasSum hy_ball
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun n ↦ ?_
  have hmc : Ring.choose (-b) n * (-1 : ℝ) ^ n = (ascPochhammer ℝ n).eval b / (n ! : ℝ) := by
    have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer b n
    rw [nsmul_eq_mul, ascPochhammer_smeval_eq_eval] at h1
    have h2 : Ring.multichoose b n = (ascPochhammer ℝ n).eval b / (n ! : ℝ) := by
      rw [eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero), mul_comm, h1]
    rw [← h2, Ring.multichoose_eq, Ring.choose_neg, Units.smul_def, zsmul_eq_mul,
      Int.negOnePow_def, zpow_natCast, Units.val_pow_eq_pow_val]
    push_cast
    rw [← mul_rotate, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul n), one_mul]
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [neg_eq_neg_one_mul y, mul_pow, ← mul_assoc, mul_comm (Ring.choose (-b) n),
    mul_comm ((-1 : ℝ) ^ n), hmc]

private lemma summable_norm_ascPochhammer_div_factorial_mul_pow_local (b : ℝ) {x : ℝ}
    (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ ‖(ascPochhammer ℝ n).eval b / (n ! : ℝ) * x ^ n‖) := by
  have h := (hasSum_one_sub_rpow_neg_local b (y := |x|) (by rwa [abs_abs])).summable
  refine h.norm.congr fun n ↦ ?_
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs]

private lemma summable_norm_ordinaryHypergeometric_local (a b c : ℝ) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ ‖ordinaryHypergeometricCoefficient a b c n * x ^ n‖) := by
  have hmem : x ∈ Metric.eball (0 : ℝ) (ordinaryHypergeometricSeries ℝ a b c).radius :=
    Metric.eball_subset_eball (TauCeti.one_le_radius_ordinaryHypergeometricSeries ℝ a b c)
      (by rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs]
          exact ENNReal.ofReal_lt_one.mpr hx)
  refine ((ordinaryHypergeometricSeries ℝ a b c).summable_norm_apply hmem).congr fun n ↦ ?_
  rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul]

/-- **Cauchy-product power series for `(1 - x) ^ p * ₂F₁(a, b; c; x)`**: for all real `a, b, c, p`
and `|x| < 1`,
`∑' n, rpowMulOrdinaryHypergeometricCoeff a b c p n * x ^ n = (1 - x) ^ p * ₂F₁(a, b; c; x)`.
-/
theorem rpow_mul_ordinaryHypergeometric_hasSum (a b c p : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ rpowMulOrdinaryHypergeometricCoeff a b c p n * x ^ n)
      ((1 - x) ^ p * ordinaryHypergeometric a b c x) := by
  let f : ℕ → ℝ := fun j ↦ (ascPochhammer ℝ j).eval (-p) / (j ! : ℝ) * x ^ j
  let g : ℕ → ℝ := fun k ↦ ordinaryHypergeometricCoefficient a b c k * x ^ k
  have hf_sum : HasSum f ((1 - x) ^ p) := by
    simpa only [f, neg_neg] using hasSum_one_sub_rpow_neg_local (-p) hx
  have hg_sum : HasSum g (ordinaryHypergeometric a b c x) :=
    hasSum_ordinaryHypergeometric a b c (by simpa [Real.norm_eq_abs] using hx)
  have hf_norm : Summable (fun j ↦ ‖f j‖) :=
    summable_norm_ascPochhammer_div_factorial_mul_pow_local (-p) hx
  have hg_norm : Summable (fun k ↦ ‖g k‖) :=
    summable_norm_ordinaryHypergeometric_local a b c hx
  have hprod := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
  rw [hf_sum.tsum_eq, hg_sum.tsum_eq] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  rw [← Finset.sum_range_reflect (fun k ↦ f k * g (n - k)) (n + 1)]
  simp only [Nat.add_succ_sub_one, add_zero, rpowMulOrdinaryHypergeometricCoeff_def,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.sub_sub_self hkn]
  dsimp only [f, g]
  have hxpow : x ^ (n - k) * x ^ k = x ^ n := by rw [← pow_add, Nat.sub_add_cancel hkn]
  calc ((ascPochhammer ℝ (n - k)).eval (-p) / ((n - k)! : ℝ)) *
          ordinaryHypergeometricCoefficient a b c k * x ^ n
      = ((ascPochhammer ℝ (n - k)).eval (-p) / ((n - k)! : ℝ)) *
          ordinaryHypergeometricCoefficient a b c k * (x ^ (n - k) * x ^ k) := by rw [hxpow]
    _ = (ascPochhammer ℝ (n - k)).eval (-p) / ((n - k)! : ℝ) * x ^ (n - k) *
          (ordinaryHypergeometricCoefficient a b c k * x ^ k) := by ring

private lemma hasDerivAt_one_sub_rpow_local (p : ℝ) {x : ℝ} (hx : 0 < 1 - x) :
    HasDerivAt (fun t : ℝ ↦ (1 - t) ^ p) (-p * (1 - x) ^ (p - 1)) x :=
  (((hasDerivAt_id x).const_sub (1 : ℝ)).rpow_const (Or.inl hx.ne') (p := p)).congr_deriv
    (by dsimp only [id_eq]; ring)

private lemma rpow_mul_ordinaryHypergeometric_poly_ode (a b p : ℝ) {c : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) {x : ℝ} (hx : |x| < 1) :
    let U : ℝ → ℝ := fun t ↦ (1 - t) ^ p * ordinaryHypergeometric a b c t
    (x - 2 * x ^ 2 + x ^ 3) * deriv (deriv U) x +
        (c - (a + b + c - 2 * p + 1) * x + (a + b - 2 * p + 1) * x ^ 2) * deriv U x +
        ((c * p - a * b) + (a - p) * (b - p) * x) * U x = 0 := by
  intro U
  let F : ℝ → ℝ := ordinaryHypergeometric a b c
  have h1x : ∀ t ∈ Metric.ball (0 : ℝ) 1, 0 < 1 - t := fun t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at ht
    linarith [ht.2]
  have hx_ball : x ∈ Metric.ball (0 : ℝ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hx
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hc1 : ∀ n : ℕ, (c + 1) + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using hc (n + 1)
  have hF_deriv_eq : ∀ t ∈ Metric.ball (0 : ℝ) 1,
      deriv F t = a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) t := fun t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right] at ht
    exact deriv_ordinaryHypergeometric a b hc ht
  have hF_deriv2 : DifferentiableAt ℝ (deriv F) x := by
    have hnhd : deriv F =ᶠ[𝓝 x]
        fun t ↦ a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) t := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx_ball] with t ht
      exact hF_deriv_eq t ht
    exact ((hasDerivAt_ordinaryHypergeometric (a + 1) (b + 1) hc1
      (by simpa [Metric.mem_ball, dist_zero_right] using hx_ball)).const_mul
      (a * b / c)).differentiableAt.congr_of_eventuallyEq hnhd
  have hU_deriv_eq : ∀ t ∈ Metric.ball (0 : ℝ) 1,
      deriv U t = -p * (1 - t) ^ (p - 1) * F t + (1 - t) ^ p * deriv F t := fun t ht ↦ by
    have ht_norm : ‖t‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using ht
    have hpow := hasDerivAt_one_sub_rpow_local p (h1x t ht)
    have hFt : HasDerivAt F (deriv F t) t :=
      (hasDerivAt_ordinaryHypergeometric a b hc ht_norm).deriv ▸
        hasDerivAt_ordinaryHypergeometric a b hc ht_norm
    exact HasDerivAt.deriv (f := U) (hpow.mul hFt)
  have hU_nhd : deriv U =ᶠ[𝓝 x]
      fun t ↦ -p * (1 - t) ^ (p - 1) * F t + (1 - t) ^ p * deriv F t := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx_ball] with t ht
    exact hU_deriv_eq t ht
  have hx1 : 0 < 1 - x := h1x x hx_ball
  have hx_norm : ‖x‖ < 1 := by simpa [Real.norm_eq_abs] using hx
  have hFx : HasDerivAt F (deriv F x) x :=
    (hasDerivAt_ordinaryHypergeometric a b hc hx_norm).deriv ▸
      hasDerivAt_ordinaryHypergeometric a b hc hx_norm
  have hd2_F : HasDerivAt (deriv F) (deriv (deriv F) x) x := hF_deriv2.hasDerivAt
  have hd_term1 : HasDerivAt (fun t ↦ -p * (1 - t) ^ (p - 1) * F t)
      ((p * (p - 1) * (1 - x) ^ (p - 2)) * F x +
        (-p * (1 - x) ^ (p - 1)) * deriv F x) x := by
    have h1 : HasDerivAt (fun t ↦ -p * (1 - t) ^ (p - 1)) (p * (p - 1) * (1 - x) ^ (p - 2)) x := by
      refine ((hasDerivAt_one_sub_rpow_local (p - 1) hx1).const_mul (-p)).congr_deriv ?_
      rw [show p - 1 - 1 = p - 2 by ring]
      ring
    exact h1.mul hFx
  have hd_term2 : HasDerivAt (fun t ↦ (1 - t) ^ p * deriv F t)
      ((-p * (1 - x) ^ (p - 1)) * deriv F x + (1 - x) ^ p * deriv (deriv F) x) x :=
    (hasDerivAt_one_sub_rpow_local p hx1).mul hd2_F
  have hd2_U : deriv (deriv U) x =
      p * (p - 1) * (1 - x) ^ (p - 2) * F x - 2 * p * (1 - x) ^ (p - 1) * deriv F x +
        (1 - x) ^ p * deriv (deriv F) x := by
    have hd_sum : HasDerivAt (fun t ↦ -p * (1 - t) ^ (p - 1) * F t + (1 - t) ^ p * deriv F t)
        (((p * (p - 1) * (1 - x) ^ (p - 2)) * F x + (-p * (1 - x) ^ (p - 1)) * deriv F x) +
          ((-p * (1 - x) ^ (p - 1)) * deriv F x + (1 - x) ^ p * deriv (deriv F) x)) x :=
      hd_term1.add hd_term2
    rw [Filter.EventuallyEq.deriv_eq hU_nhd, hd_sum.deriv]
    ring
  have hd1_U : deriv U x = -p * (1 - x) ^ (p - 1) * F x + (1 - x) ^ p * deriv F x :=
    hU_deriv_eq x hx_ball
  have hp1 : (1 - x) * (1 - x) ^ (p - 1) = (1 - x) ^ p := by
    calc (1 - x) * (1 - x) ^ (p - 1)
        = (1 - x) ^ (1 : ℝ) * (1 - x) ^ (p - 1) := by rw [Real.rpow_one]
      _ = (1 - x) ^ (1 + (p - 1)) := (Real.rpow_add hx1 1 (p - 1)).symm
      _ = (1 - x) ^ p := by ring_nf
  have hp2 : (1 - x) ^ 2 * (1 - x) ^ (p - 2) = (1 - x) ^ p := by
    calc (1 - x) ^ 2 * (1 - x) ^ (p - 2)
        = (1 - x) ^ (2 : ℝ) * (1 - x) ^ (p - 2) := by rw [Real.rpow_two]
      _ = (1 - x) ^ (2 + (p - 2)) := (Real.rpow_add hx1 2 (p - 2)).symm
      _ = (1 - x) ^ p := by ring_nf
  have hgauss := ordinaryHypergeometric_ode a b hc hx_norm
  change x * (1 - x) * deriv (deriv F) x + (c - (a + b + 1) * x) * deriv F x -
    a * b * F x = 0 at hgauss
  rw [hd2_U, hd1_U]
  dsimp only [U]
  have hfac : x - 2 * x ^ 2 + x ^ 3 = x * (1 - x) ^ 2 := by ring
  have hfac1 : c - (a + b + c - 2 * p + 1) * x + (a + b - 2 * p + 1) * x ^ 2 =
      (1 - x) * (c - (a + b - 2 * p + 1) * x) := by ring
  rw [hfac, hfac1]
  have hcomb : (x * (1 - x) ^ 2) * (p * (p - 1) * (1 - x) ^ (p - 2) * F x -
          2 * p * (1 - x) ^ (p - 1) * deriv F x + (1 - x) ^ p * deriv (deriv F) x) +
        ((1 - x) * (c - (a + b - 2 * p + 1) * x)) *
          (-p * (1 - x) ^ (p - 1) * F x + (1 - x) ^ p * deriv F x) +
        ((c * p - a * b) + (a - p) * (b - p) * x) * ((1 - x) ^ p * F x) =
      (1 - x) ^ p * (1 - x) *
        (x * (1 - x) * deriv (deriv F) x + (c - (a + b + 1) * x) * deriv F x -
          a * b * F x) := by
    linear_combination
      (x * p * (p - 1) * F x) * hp2 +
      (-2 * x * (1 - x) * p * deriv F x - (c - (a + b - 2 * p + 1) * x) * p * F x) * hp1
  rw [hcomb, hgauss, mul_zero]

private lemma hasFPowerSeriesOnBall_of_hasSum_ball {c : ℕ → ℝ} {g : ℝ → ℝ}
    (hg : ∀ x : ℝ, |x| < 1 → HasSum (fun n : ℕ ↦ c n * x ^ n) (g x)) :
    HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℝ c) 0 1 := by
  have hrad : (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℝ c).radius := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    by_cases hε1 : (1 : ℝ) ≤ (ε : ℝ)
    · have h1_le : (1 : ℝ≥0∞) ≤ (ε : ℝ≥0∞) := by exact_mod_cast hε1
      exact h1_le.trans (le_add_self)
    · push Not at hε1
      have hε_pos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
      let r : NNReal := ⟨1 - (ε : ℝ) / 2, by linarith⟩
      have hr : (r : ℝ) < 1 := by change 1 - (ε : ℝ) / 2 < 1; linarith
      have hr_le : (r : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℝ c).radius := by
        refine FormalMultilinearSeries.le_radius_of_tendsto _ (l := 0) ?_
        have hr_abs : |(r : ℝ)| < 1 := by rw [abs_of_nonneg r.coe_nonneg]; exact hr
        have hlim := (hg (r : ℝ) hr_abs).summable.norm.tendsto_atTop_zero
        refine hlim.congr fun n ↦ ?_
        simp only [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, norm_mul, norm_pow]
        rw [abs_of_nonneg r.coe_nonneg]
      have h1_le_add : (1 : ℝ≥0∞) ≤ (r : ℝ≥0∞) + (ε : ℝ≥0∞) := by
        have h_nn : (1 : NNReal) ≤ r + ε := by
          rw [← NNReal.coe_le_coe]
          change (1 : ℝ) ≤ (1 - (ε : ℝ) / 2) + (ε : ℝ)
          linarith
        exact_mod_cast h_nn
      exact h1_le_add.trans (add_le_add_left hr_le _)
  refine ⟨hrad, zero_lt_one, fun {y} hy ↦ ?_⟩
  rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_one] at hy
  rw [zero_add]
  refine (hg y hy).congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

private lemma eq_zero_of_hasSum_zero_ball {c : ℕ → ℝ}
    (hc : ∀ x : ℝ, |x| < 1 → HasSum (fun n : ℕ ↦ c n * x ^ n) 0) (n : ℕ) : c n = 0 := by
  have hfp := hasFPowerSeriesOnBall_of_hasSum_ball hc
  have h0 : FormalMultilinearSeries.ofScalars ℝ c = 0 :=
    hfp.hasFPowerSeriesAt.eq_zero_of_eventually (Eventually.of_forall fun _ ↦ rfl)
  simpa using congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ ↦ p n (fun _ ↦ (1 : ℝ))) h0

private lemma hasSum_ball_shift {c : ℕ → ℝ} {g : ℝ → ℝ}
    (hg : ∀ x : ℝ, |x| < 1 → HasSum (fun n : ℕ ↦ c n * x ^ n) (g x))
    (r : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (if n < r then 0 else c (n - r)) * x ^ n) (x ^ r * g x) := by
  rw [← hasSum_nat_add_iff' r]
  have h0 : ∑ i ∈ Finset.range r, (if i < r then (0 : ℝ) else c (i - r)) * x ^ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [Finset.mem_range.mp hi]
  rw [h0, sub_zero]
  refine ((hg x hx).mul_left (x ^ r)).congr_fun fun m ↦ ?_
  have hnr : ¬ m + r < r := by omega
  simp only [hnr, ↓reduceIte, Nat.add_sub_cancel, pow_add]
  ring

private lemma hasSum_ball_deriv {c : ℕ → ℝ} {g : ℝ → ℝ}
    (hg : ∀ x : ℝ, |x| < 1 → HasSum (fun n : ℕ ↦ c n * x ^ n) (g x))
    {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * c (n + 1) * x ^ n) (deriv g x) := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (|x| + 1) / 2 := ⟨_, rfl⟩
  have hx_nonneg : 0 ≤ |x| := abs_nonneg x
  have hR0 : 0 < R := by linarith
  have hR1 : R < 1 := by linarith
  have hxR : x ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith
  obtain ⟨R', hR'⟩ : ∃ R' : ℝ, R' = (R + 1) / 2 := ⟨_, rfl⟩
  have hR'0 : 0 < R' := by linarith
  have hRR' : R < R' := by linarith
  have hR'1 : R' < 1 := by linarith
  have hsum_R' : Summable (fun k : ℕ ↦ ‖c k * R' ^ k‖) :=
    (hg R' (by rw [abs_of_pos hR'0]; exact hR'1)).summable.norm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum_R'.tendsto_atTop_zero 1 zero_lt_one
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + ∑ k ∈ Finset.range N, ‖c k * R' ^ k‖ := ⟨_, rfl⟩
  have hM_bound : ∀ k : ℕ, ‖c k * R' ^ k‖ ≤ M := by
    intro k
    by_cases hk : k < N
    · have hle := Finset.single_le_sum (f := fun j ↦ ‖c j * R' ^ j‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hk)
      linarith
    · have hlt : ‖c k * R' ^ k‖ < 1 := by
        simpa [Real.dist_eq] using hN k (Nat.le_of_not_lt hk)
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, ‖c j * R' ^ j‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
  let q : ℝ := R / R'
  have hq0 : 0 ≤ q := div_nonneg hR0.le hR'0.le
  have hq1 : q < 1 := (div_lt_one hR'0).mpr hRR'
  have hq_norm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
  let f : ℕ → ℝ → ℝ := fun n t ↦ c n * t ^ n
  let f' : ℕ → ℝ → ℝ := fun n t ↦ (n : ℝ) * c n * t ^ (n - 1)
  let u : ℕ → ℝ := fun n ↦ (n : ℝ) * (M / R') * q ^ (n - 1)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hgeom0 : Summable (fun m : ℕ ↦ q ^ m) := summable_geometric_of_lt_one hq0 hq1
    have hgeom1 : Summable (fun m : ℕ ↦ ((m : ℝ) ^ 1) * q ^ m) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 hq_norm
    refine ((hgeom1.add hgeom0).mul_left (M / R')).congr fun m ↦ ?_
    dsimp only [u]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_one]
    ring
  have hf_deriv : ∀ n t, t ∈ Metric.ball (0 : ℝ) R → HasDerivAt (f n) (f' n t) t := by
    intro n t _
    dsimp only [f, f']
    exact ((hasDerivAt_pow n t).const_mul (c n)).congr_deriv (by ring)
  have hf_bound : ∀ n t, t ∈ Metric.ball (0 : ℝ) R → ‖f' n t‖ ≤ u n := by
    intro n t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    cases n with
    | zero => simp [f', u]
    | succ m =>
      dsimp only [f', u]
      simp only [Nat.add_sub_cancel]
      have hm1_nn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have h1 : ‖((m + 1 : ℕ) : ℝ) * c (m + 1) * t ^ m‖ =
          ((m + 1 : ℕ) : ℝ) * (|c (m + 1)| * |t| ^ m) := by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hm1_nn, abs_pow, mul_assoc]
      have h2 : |c (m + 1)| * |t| ^ m ≤ |c (m + 1)| * R ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht.le m) (abs_nonneg _)
      have h3 : |c (m + 1)| * R ^ m = (|c (m + 1)| * R' ^ (m + 1) / R') * q ^ m := by
        dsimp only [q]
        rw [pow_succ, div_pow]
        field_simp [hR'0.ne']
      have h4 : |c (m + 1)| * R' ^ (m + 1) ≤ M := by
        simpa [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hR'0] using hM_bound (m + 1)
      have h5 : |c (m + 1)| * R' ^ (m + 1) / R' * q ^ m ≤ (M / R') * q ^ m :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h4 hR'0.le) (pow_nonneg hq0 m)
      rw [h1]
      calc ((m + 1 : ℕ) : ℝ) * (|c (m + 1)| * |t| ^ m)
          ≤ ((m + 1 : ℕ) : ℝ) * (|c (m + 1)| * R ^ m) := mul_le_mul_of_nonneg_left h2 hm1_nn
        _ = ((m + 1 : ℕ) : ℝ) * ((|c (m + 1)| * R' ^ (m + 1) / R') * q ^ m) := by rw [h3]
        _ ≤ ((m + 1 : ℕ) : ℝ) * ((M / R') * q ^ m) := mul_le_mul_of_nonneg_left h5 hm1_nn
        _ = ((m + 1 : ℕ) : ℝ) * (M / R') * q ^ m := by ring
  have hf0 : Summable (fun n ↦ f n 0) :=
    (hg 0 (by simp)).summable.congr fun n ↦ by simp [f]
  have hd_sum := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℝ) R) (y₀ := 0) hu
    Metric.isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected hf_deriv hf_bound
    (Metric.mem_ball_self hR0) hf0 hxR
  have hev : (fun z ↦ ∑' n : ℕ, f n z) =ᶠ[𝓝 x] g := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hxR] with z hz
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hz
    exact (hg z (hz.trans hR1)).tsum_eq
  have hdg : HasDerivAt g (∑' n : ℕ, f' n x) x := hd_sum.congr_of_eventuallyEq hev.symm
  have hsum_all : HasSum (fun n : ℕ ↦ f' n x) (deriv g x) := by
    rw [hdg.deriv]
    exact (Summable.of_norm_bounded hu fun n ↦ hf_bound n x hxR).hasSum
  rw [← hasSum_nat_add_iff' 1] at hsum_all
  simp only [Finset.sum_range_one] at hsum_all
  have hf'0 : f' 0 x = 0 := by simp [f']
  rw [hf'0, sub_zero] at hsum_all
  refine hsum_all.congr_fun fun n ↦ ?_
  dsimp only [f']
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]

/-- **Three-term recurrence for the Cauchy-product coefficients of
`(1 - x) ^ p * ₂F₁(a, b; c; x)`**: for all `a b c p : ℝ` with `∀ n : ℕ, c + n ≠ 0` and `n ≥ 1`,
`u_{n + 1} = ((2n² + (a + b + c - 2p - 1)n + ab - cp) / ((n + 1)(n + c))) * u_n -`
`(((n + a - p - 1)(n + b - p - 1)) / ((n + 1)(n + c))) * u_{n - 1}`. -/
theorem rpowMulOrdinaryHypergeometricCoeff_recurrence (a b : ℝ) {c : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (p : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    rpowMulOrdinaryHypergeometricCoeff a b c p (n + 1) =
      ((2 * (n : ℝ) ^ 2 + (a + b + c - 2 * p - 1) * n + a * b - c * p) /
          (((n : ℝ) + 1) * (n + c))) *
        rpowMulOrdinaryHypergeometricCoeff a b c p n -
      ((((n : ℝ) + a - p - 1) * (n + b - p - 1)) / (((n : ℝ) + 1) * (n + c))) *
        rpowMulOrdinaryHypergeometricCoeff a b c p (n - 1) := by
  let U : ℝ → ℝ := fun t ↦ (1 - t) ^ p * ordinaryHypergeometric a b c t
  let u : ℕ → ℝ := rpowMulOrdinaryHypergeometricCoeff a b c p
  have hU : ∀ t : ℝ, |t| < 1 → HasSum (fun m : ℕ ↦ u m * t ^ m) (U t) := fun t ht ↦
    rpow_mul_ordinaryHypergeometric_hasSum a b c p ht
  let d1 : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1) * u (m + 1)
  let d2 : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1) * d1 (m + 1)
  have hU1 : ∀ t : ℝ, |t| < 1 → HasSum (fun m : ℕ ↦ d1 m * t ^ m) (deriv U t) := fun t ht ↦
    hasSum_ball_deriv hU ht
  have hU2 : ∀ t : ℝ, |t| < 1 → HasSum (fun m : ℕ ↦ d2 m * t ^ m) (deriv (deriv U) t) :=
    fun t ht ↦ hasSum_ball_deriv hU1 ht
  let C : ℕ → ℝ := fun m ↦
    (if m < 1 then 0 else d2 (m - 1)) - 2 * (if m < 2 then 0 else d2 (m - 2)) +
        (if m < 3 then 0 else d2 (m - 3)) +
      c * d1 m - (a + b + c - 2 * p + 1) * (if m < 1 then 0 else d1 (m - 1)) +
        (a + b - 2 * p + 1) * (if m < 2 then 0 else d1 (m - 2)) +
      (c * p - a * b) * u m + (a - p) * (b - p) * (if m < 1 then 0 else u (m - 1))
  have hC : ∀ t : ℝ, |t| < 1 → HasSum (fun m : ℕ ↦ C m * t ^ m) 0 := fun t ht ↦ by
    have hs1 := hasSum_ball_shift hU2 1 ht
    have hs2 := (hasSum_ball_shift hU2 2 ht).mul_left 2
    have hs3 := hasSum_ball_shift hU2 3 ht
    have ht1 := (hU1 t ht).mul_left c
    have ht2 := (hasSum_ball_shift hU1 1 ht).mul_left (a + b + c - 2 * p + 1)
    have ht3 := (hasSum_ball_shift hU1 2 ht).mul_left (a + b - 2 * p + 1)
    have hu0 := (hU t ht).mul_left (c * p - a * b)
    have hu1 := (hasSum_ball_shift hU 1 ht).mul_left ((a - p) * (b - p))
    have hsum := (((((((hs1.sub hs2).add hs3).add ht1).sub ht2).add ht3).add hu0).add hu1)
    have hode := rpow_mul_ordinaryHypergeometric_poly_ode a b p hc ht
    have hval : t ^ 1 * deriv (deriv U) t - 2 * (t ^ 2 * deriv (deriv U) t) +
          t ^ 3 * deriv (deriv U) t + c * deriv U t -
          (a + b + c - 2 * p + 1) * (t ^ 1 * deriv U t) +
          (a + b - 2 * p + 1) * (t ^ 2 * deriv U t) +
          (c * p - a * b) * U t + (a - p) * (b - p) * (t ^ 1 * U t) = 0 := by
      dsimp only [U] at hode ⊢
      linear_combination hode
    rw [hval] at hsum
    refine hsum.congr_fun fun m ↦ ?_
    dsimp only [C]
    ring
  have hCn := eq_zero_of_hasSum_zero_ball hC n
  have hn1 : ¬ n < 1 := by omega
  have hne1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hnec : (n : ℝ) + c ≠ 0 := by
    simpa [add_comm] using hc n
  dsimp only [C, d2, d1] at hCn
  simp only [hn1, ↓reduceIte] at hCn
  rcases Nat.lt_trichotomy n 2 with hn_lt2 | rfl | hn_gt2
  · have hn_eq1 : n = 1 := by omega
    subst hn_eq1
    have hn2 : (1 : ℕ) < 2 := by omega
    have hn3 : (1 : ℕ) < 3 := by omega
    simp only [hn2, hn3, ↓reduceIte, Nat.sub_self, Nat.zero_add, Nat.cast_zero, Nat.cast_one]
      at hCn ⊢
    change (0 + 1) * ((1 + 1) * u 2) - 2 * 0 + 0 + c * ((1 + 1) * u 2) -
        (a + b + c - 2 * p + 1) * ((0 + 1) * u 1) + (a + b - 2 * p + 1) * 0 +
        (c * p - a * b) * u 1 + (a - p) * (b - p) * u 0 = 0 at hCn
    change u 2 = ((2 * 1 ^ 2 + (a + b + c - 2 * p - 1) * 1 + a * b - c * p) /
        ((1 + 1) * (1 + c))) * u 1 -
      (((1 + a - p - 1) * (1 + b - p - 1)) / ((1 + 1) * (1 + c))) * u 0
    have hc1' : (1 : ℝ) + c ≠ 0 := by
      simpa [add_comm] using hc 1
    field_simp [hc1']
    linear_combination hCn
  · have hn2 : ¬ (2 : ℕ) < 2 := by omega
    have hn3 : (2 : ℕ) < 3 := by omega
    simp only [hn2, hn3, ↓reduceIte, Nat.reduceSub, Nat.reduceAdd, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat] at hCn ⊢
    change u 3 = ((2 * 2 ^ 2 + (a + b + c - 2 * p - 1) * 2 + a * b - c * p) /
        ((2 + 1) * (2 + c))) * u 2 -
      (((2 + a - p - 1) * (2 + b - p - 1)) / ((2 + 1) * (2 + c))) * u 1
    have hc2 : (2 : ℝ) + c ≠ 0 := by
      simpa [add_comm] using hc 2
    field_simp [hc2]
    linear_combination hCn
  · have hn2 : ¬ n < 2 := by omega
    have hn3 : ¬ n < 3 := by omega
    simp only [hn2, hn3, ↓reduceIte] at hCn
    have hs1 : n - 1 + 1 = n := by omega
    have hs2 : n - 2 + 1 = n - 1 := by omega
    have hs3 : n - 3 + 1 = n - 2 := by omega
    have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have h2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
    have h3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_ofNat]
    rw [hs3, hs2, hs1, h3, h2, h1] at hCn
    have hmul : (((n : ℝ) + 1) * ((n : ℝ) + c)) * u (n + 1) =
        (2 * (n : ℝ) ^ 2 + (a + b + c - 2 * p - 1) * n + a * b - c * p) * u n -
          ((n : ℝ) + a - p - 1) * (n + b - p - 1) * u (n - 1) := by
      linear_combination hCn
    change u (n + 1) =
      ((2 * (n : ℝ) ^ 2 + (a + b + c - 2 * p - 1) * n + a * b - c * p) /
          (((n : ℝ) + 1) * (n + c))) * u n -
      ((((n : ℝ) + a - p - 1) * (n + b - p - 1)) / (((n : ℝ) + 1) * (n + c))) * u (n - 1)
    field_simp [hne1, hnec]
    linear_combination hmul

end Real

end PowerProductRecurrence

section DigammaPochhammerSum

namespace Real

/-- **Digamma-difference Pochhammer series**: for `0 < b` and `b < c`,
`∑' n : ℕ, ((b)_{n + 1} / (c)_{n + 1}) / (n + 1) = digamma c - digamma (c - b)`. -/
theorem tsum_ascPochhammer_div_mul_inv_eq_digamma_sub {b c : ℝ} (hb : 0 < b) (hbc : b < c) :
    HasSum
      (fun n : ℕ ↦
        ((ascPochhammer ℝ (n + 1)).eval b / (ascPochhammer ℝ (n + 1)).eval c) / (n + 1 : ℝ))
      (Real.digamma c - Real.digamma (c - b)) := by
  have hcb : 0 < c - b := sub_pos.mpr hbc
  have hc : 0 < c := hb.trans hbc
  let g : ℕ → ℝ → ℝ := fun n p ↦
    ((ascPochhammer ℝ (n + 1)).eval b / ((n + 1).factorial : ℝ)) *
      p ^ n * (1 - p) ^ (c - 1)
  have hg_nn (n : ℕ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ g n p := by
    have hp0 : 0 < p := hp.1
    have h1p : 0 < 1 - p := sub_pos.mpr hp.2
    have hpoch : 0 < (ascPochhammer ℝ (n + 1)).eval b := ascPochhammer_pos (n + 1) b hb
    dsimp only [g]
    positivity
  let K : ℝ → ℝ := fun p ↦ (1 - (1 - p) ^ b) / p * (1 - p) ^ (c - b - 1)
  have hK_nn {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ K p := by
    have hp0 : 0 < p := hp.1
    have h1p : 0 < 1 - p := sub_pos.mpr hp.2
    have hpow : (1 - p) ^ b ≤ 1 := Real.rpow_le_one h1p.le (by linarith) hb.le
    dsimp only [K]
    positivity
  have hK_eq_tsum (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
      ENNReal.ofReal (K p) = ∑' n : ℕ, ENNReal.ofReal (g n p) := by
    have hp0 : 0 < p := hp.1
    have h1p : 0 < 1 - p := sub_pos.mpr hp.2
    have hbin := (hasSum_nat_add_iff' 1).mpr
      (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := b)
        (by rw [abs_of_pos hp0]; exact hp.2))
    simp only [Finset.sum_range_one, Ring.multichoose_zero_right, pow_zero, mul_one] at hbin
    rw [one_div, ← Real.rpow_neg h1p.le] at hbin
    have hscaled := hbin.mul_right ((1 - p) ^ (c - 1) / p)
    have hval : ((1 - p) ^ (-b) - 1) * ((1 - p) ^ (c - 1) / p) = K p := by
      dsimp only [K]
      have hsub1 : c - 1 + (-b) = c - b - 1 := by ring
      calc ((1 - p) ^ (-b) - 1) * ((1 - p) ^ (c - 1) / p)
          = ((1 - p) ^ (c - 1) * (1 - p) ^ (-b) - (1 - p) ^ (c - 1)) / p := by ring
        _ = ((1 - p) ^ (c - b - 1) - (1 - p) ^ (c - b - 1) * (1 - p) ^ b) / p := by
            rw [← Real.rpow_add h1p, hsub1, ← Real.rpow_add h1p, show c - b - 1 + b = c - 1 by ring]
        _ = (1 - (1 - p) ^ b) / p * (1 - p) ^ (c - b - 1) := by ring
    rw [hval] at hscaled
    have hsum_g : HasSum (fun n : ℕ ↦ g n p) (K p) := hscaled.congr_fun fun n ↦ by
      have hmc := Ring.factorial_nsmul_multichoose_eq_ascPochhammer b (n + 1)
      rw [nsmul_eq_mul, ascPochhammer_smeval_eq_eval] at hmc
      have hmc' : Ring.multichoose b (n + 1) =
          (ascPochhammer ℝ (n + 1)).eval b / ((n + 1).factorial : ℝ) := by
        rw [eq_div_iff (by positivity), mul_comm, hmc]
      rw [hmc', pow_succ]
      dsimp only [g]
      field_simp [hp0.ne']
    rw [← hsum_g.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hg_nn n hp) hsum_g.summable]
  have hterm (n : ℕ) :
      ∫⁻ p in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (g n p) =
        ENNReal.ofReal
          (((ascPochhammer ℝ (n + 1)).eval b / (ascPochhammer ℝ (n + 1)).eval c) /
            (n + 1 : ℝ)) := by
    have hint_beta : IntegrableOn (fun p : ℝ ↦ p ^ (((n + 1 : ℕ) : ℝ) - 1) * (1 - p) ^ (c - 1))
        (Set.Ioo 0 1) :=
      TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by positivity, hc⟩
    have hval_beta : ∫ p in Set.Ioo (0 : ℝ) 1, p ^ (((n + 1 : ℕ) : ℝ) - 1) * (1 - p) ^ (c - 1) =
        ProbabilityTheory.beta ((n + 1 : ℕ) : ℝ) c := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      exact TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) hc
    have hgeq (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
        g n p = ((ascPochhammer ℝ (n + 1)).eval b / ((n + 1).factorial : ℝ)) *
          (p ^ (((n + 1 : ℕ) : ℝ) - 1) * (1 - p) ^ (c - 1)) := by
      have hpow : p ^ n = p ^ (((n + 1 : ℕ) : ℝ) - 1) := by
        rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast]
      dsimp only [g]
      rw [hpow]
      ring
    have hint_g : IntegrableOn (g n) (Set.Ioo 0 1) :=
      IntegrableOn.congr_fun (hint_beta.const_mul _) (fun p hp ↦ (hgeq p hp).symm)
        measurableSet_Ioo
    have hpoch_c : (ascPochhammer ℝ (n + 1)).eval c =
        Real.Gamma (c + (n + 1 : ℕ)) / Real.Gamma c :=
      (Real.Gamma_add_nat_div_Gamma_eq c fun k ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) k]).symm
    have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * Real.Gamma ((n + 1 : ℕ) : ℝ) := by
      rw [← Real.Gamma_nat_eq_factorial, Nat.cast_add, Nat.cast_one, Real.Gamma_add_one
        (by positivity : (n : ℝ) + 1 ≠ 0)]
    have hval_g : ∫ p in Set.Ioo (0 : ℝ) 1, g n p =
        ((ascPochhammer ℝ (n + 1)).eval b / (ascPochhammer ℝ (n + 1)).eval c) / (n + 1 : ℝ) := by
      rw [setIntegral_congr_fun measurableSet_Ioo hgeq, integral_const_mul, hval_beta,
        ProbabilityTheory.beta, hpoch_c, hfac, add_comm ((n + 1 : ℕ) : ℝ) c]
      have hGn1 : Real.Gamma ((n + 1 : ℕ) : ℝ) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))).ne'
      have hGc : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc).ne'
      have hGcn : Real.Gamma (c + ((n + 1 : ℕ) : ℝ)) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hGn1, hGc, hGcn, hn1]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_g
      ((ae_restrict_mem measurableSet_Ioo).mono fun p hp ↦ hg_nn n hp), hval_g]
  have hK_int : IntegrableOn K (Set.Ioo 0 1) :=
    Real.integrableOn_one_sub_one_sub_rpow_div_mul_Ioo hb hcb
  have hK_val : ∫ p in Set.Ioo (0 : ℝ) 1, K p = Real.digamma c - Real.digamma (c - b) := by
    have h := Real.integral_one_sub_one_sub_rpow_div_mul_Ioo hb hcb
    rwa [show b + (c - b) = c by ring] at h
  have htonelli :
      ∑' n : ℕ, ENNReal.ofReal
          (((ascPochhammer ℝ (n + 1)).eval b / (ascPochhammer ℝ (n + 1)).eval c) /
            (n + 1 : ℝ)) =
        ENNReal.ofReal (Real.digamma c - Real.digamma (c - b)) := by
    simp_rw [← hterm]
    rw [← lintegral_tsum fun n ↦ (by fun_prop : Measurable fun p ↦ ENNReal.ofReal (g n p))
        |>.aemeasurable, ← setLIntegral_congr_fun measurableSet_Ioo hK_eq_tsum,
      ← ofReal_integral_eq_lintegral_ofReal hK_int
        ((ae_restrict_mem measurableSet_Ioo).mono fun p hp ↦ hK_nn hp), hK_val]
  have hlt :
      ∑' n : ℕ, ENNReal.ofReal
          (((ascPochhammer ℝ (n + 1)).eval b / (ascPochhammer ℝ (n + 1)).eval c) /
            (n + 1 : ℝ)) ≠ ∞ := by
    rw [htonelli]
    exact ENNReal.ofReal_ne_top
  have hsumReal :
      ∑' n : ℕ, (ENNReal.ofReal
          (((ascPochhammer ℝ (n + 1)).eval b / (ascPochhammer ℝ (n + 1)).eval c) /
            (n + 1 : ℝ))).toReal =
        Real.digamma c - Real.digamma (c - b) := by
    have hnonneg : 0 ≤ Real.digamma c - Real.digamma (c - b) := by
      rw [← hK_val]
      exact setIntegral_nonneg measurableSet_Ioo fun p hp ↦ hK_nn hp
    rw [← ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top), htonelli,
      ENNReal.toReal_ofReal hnonneg]
  have hto := ENNReal.hasSum_toReal hlt
  rw [hsumReal] at hto
  refine hto.congr_fun fun n ↦ (ENNReal.toReal_ofReal ?_).symm
  have hpb : 0 < (ascPochhammer ℝ (n + 1)).eval b := ascPochhammer_pos (n + 1) b hb
  have hpc : 0 < (ascPochhammer ℝ (n + 1)).eval c := ascPochhammer_pos (n + 1) c hc
  positivity

end Real

end DigammaPochhammerSum

section BarnardRichardsTiedeman

namespace Hypergeometric

/-- **Barnard–Richards–Tiedeman (2010) Conjecture I**: open problem (pure `Prop` definition, no
additional axioms).

For `a ≤ 1` and `0 < b` with `max b (b - a) < c` (so `0 < c`, `0 < c - b`, `0 < c + a`, and
`0 < c + a - b`), set
`p₀* = a * log (1 - b / c) / log (Γ(c) * Γ(c + a - b) / (Γ(c + a) * Γ(c - b)))`
(taking the `a = 0` limit `log (1 - b / c) / (digamma (c - b) - digamma c)`).
The conjecture asserts that for every `x ∈ (0, 1)`:
- if `max (1 - 2 * a) (2 * b) ≤ c`, then
  `ordinaryHypergeometric (-a) b c x ^ (1 / a) ≤ (1 - w + w * (1 - x) ^ p) ^ (1 / p)`
  (or `(1 - x) ^ w` when `p = 0`) for `p ≥ p₀*`, with sharp threshold `p₀*`; and
- if `c ≤ min (1 - 2 * a) (2 * b)` (with `max b (b - a) < c`), then the reversed inequality holds
  for `p ≤ p₀*`, with sharp threshold `p₀*`. -/
@[expose] def barnardRichardsTiedemanConjecture : Prop :=
  ∀ a b c : ℝ, a ≤ 1 → 0 < b → max b (b - a) < c →
    let w : ℝ := b / c
    let p₀Star : ℝ := if a = 0 then
        Real.log (1 - w) / (Real.digamma (c - b) - Real.digamma c)
      else
        a * Real.log (1 - w) /
          Real.log (Real.Gamma c * Real.Gamma (c + a - b) /
            (Real.Gamma (c + a) * Real.Gamma (c - b)))
    let hyperMean : ℝ → ℝ := fun x ↦
      if a = 0 then Real.exp (-∑' n : ℕ, ((ascPochhammer ℝ (n + 1)).eval b /
          (ascPochhammer ℝ (n + 1)).eval c) * x ^ (n + 1) / (n + 1 : ℝ))
      else ordinaryHypergeometric (-a) b c x ^ (1 / a)
    let powMean : ℝ → ℝ → ℝ := fun p x ↦
      if p = 0 then (1 - x) ^ w else (1 - w + w * (1 - x) ^ p) ^ (1 / p)
    (max (1 - 2 * a) (2 * b) ≤ c →
      ∀ p : ℝ, (∀ x ∈ Set.Ioo (0 : ℝ) 1, hyperMean x ≤ powMean p x) ↔ p₀Star ≤ p) ∧
    (c ≤ min (1 - 2 * a) (2 * b) →
      ∀ p : ℝ, (∀ x ∈ Set.Ioo (0 : ℝ) 1, powMean p x ≤ hyperMean x) ↔ p ≤ p₀Star)

/-- Definitional expansion of `Hypergeometric.barnardRichardsTiedemanConjecture`. -/
theorem barnardRichardsTiedemanConjecture_def :
    barnardRichardsTiedemanConjecture =
      ∀ a b c : ℝ, a ≤ 1 → 0 < b → max b (b - a) < c →
        let w : ℝ := b / c
        let p₀Star : ℝ := if a = 0 then
            Real.log (1 - w) / (Real.digamma (c - b) - Real.digamma c)
          else
            a * Real.log (1 - w) /
              Real.log (Real.Gamma c * Real.Gamma (c + a - b) /
                (Real.Gamma (c + a) * Real.Gamma (c - b)))
        let hyperMean : ℝ → ℝ := fun x ↦
          if a = 0 then Real.exp (-∑' n : ℕ, ((ascPochhammer ℝ (n + 1)).eval b /
              (ascPochhammer ℝ (n + 1)).eval c) * x ^ (n + 1) / (n + 1 : ℝ))
          else ordinaryHypergeometric (-a) b c x ^ (1 / a)
        let powMean : ℝ → ℝ → ℝ := fun p x ↦
          if p = 0 then (1 - x) ^ w else (1 - w + w * (1 - x) ^ p) ^ (1 / p)
        (max (1 - 2 * a) (2 * b) ≤ c →
          ∀ p : ℝ, (∀ x ∈ Set.Ioo (0 : ℝ) 1, hyperMean x ≤ powMean p x) ↔ p₀Star ≤ p) ∧
        (c ≤ min (1 - 2 * a) (2 * b) →
          ∀ p : ℝ, (∀ x ∈ Set.Ioo (0 : ℝ) 1, powMean p x ≤ hyperMean x) ↔ p ≤ p₀Star) :=
  rfl

/-- Logical unfolding equivalence for `Hypergeometric.barnardRichardsTiedemanConjecture`. -/
@[simp, grind =]
theorem barnardRichardsTiedemanConjecture_iff :
    barnardRichardsTiedemanConjecture ↔
      ∀ a b c : ℝ, a ≤ 1 → 0 < b → max b (b - a) < c →
        let w : ℝ := b / c
        let p₀Star : ℝ := if a = 0 then
            Real.log (1 - w) / (Real.digamma (c - b) - Real.digamma c)
          else
            a * Real.log (1 - w) /
              Real.log (Real.Gamma c * Real.Gamma (c + a - b) /
                (Real.Gamma (c + a) * Real.Gamma (c - b)))
        let hyperMean : ℝ → ℝ := fun x ↦
          if a = 0 then Real.exp (-∑' n : ℕ, ((ascPochhammer ℝ (n + 1)).eval b /
              (ascPochhammer ℝ (n + 1)).eval c) * x ^ (n + 1) / (n + 1 : ℝ))
          else ordinaryHypergeometric (-a) b c x ^ (1 / a)
        let powMean : ℝ → ℝ → ℝ := fun p x ↦
          if p = 0 then (1 - x) ^ w else (1 - w + w * (1 - x) ^ p) ^ (1 / p)
        (max (1 - 2 * a) (2 * b) ≤ c →
          ∀ p : ℝ, (∀ x ∈ Set.Ioo (0 : ℝ) 1, hyperMean x ≤ powMean p x) ↔ p₀Star ≤ p) ∧
        (c ≤ min (1 - 2 * a) (2 * b) →
          ∀ p : ℝ, (∀ x ∈ Set.Ioo (0 : ℝ) 1, powMean p x ≤ hyperMean x) ↔ p ≤ p₀Star) :=
  Iff.rfl

end Hypergeometric

end BarnardRichardsTiedeman

section Witnesses

namespace Real

/-- Concrete rational non-vacuity witness for `Real.rpowMulOrdinaryHypergeometricCoeff`,
`Real.rpowMulOrdinaryHypergeometricCoeff_recurrence`, and
`Hypergeometric.mul_ordinaryHypergeometric_sub_one_sub_mul`. -/
theorem rpow_mul_ordinaryHypergeometric_witness :
    rpowMulOrdinaryHypergeometricCoeff (1 : ℝ) 1 2 (-1 / 2) 0 = 1 ∧
    rpowMulOrdinaryHypergeometricCoeff (1 : ℝ) 1 2 (-1 / 2) 1 = 1 ∧
    rpowMulOrdinaryHypergeometricCoeff (1 : ℝ) 1 2 (-1 / 2) 2 = 23 / 24 ∧
    (2 : ℝ) * ordinaryHypergeometric (1 : ℝ) 1 2 (1 / 2 : ℝ) -
        (1 : ℝ) * (1 - (1 / 2 : ℝ)) * ordinaryHypergeometric (2 : ℝ) 2 3 (1 / 2 : ℝ) =
      (2 - 1 : ℝ) * ordinaryHypergeometric (2 : ℝ) 1 3 (1 / 2 : ℝ) := by
  have hc : ∀ n : ℕ, (2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  refine ⟨rpowMulOrdinaryHypergeometricCoeff_zero 1 1 2 (-1 / 2), ?_, ?_, ?_⟩
  · rw [rpowMulOrdinaryHypergeometricCoeff_one]
    norm_num
  · have hrec :=
      rpowMulOrdinaryHypergeometricCoeff_recurrence (1 : ℝ) 1 hc (-1 / 2) (n := 1) le_rfl
    rw [rpowMulOrdinaryHypergeometricCoeff_zero, rpowMulOrdinaryHypergeometricCoeff_one]
      at hrec
    norm_num at hrec ⊢
    exact hrec
  · have hcont := Hypergeometric.mul_ordinaryHypergeometric_sub_one_sub_mul
      (𝕂 := ℝ) (1 : ℝ) 1 hc (z := (1 / 2 : ℝ)) (by norm_num)
    simpa [one_add_one_eq_two, show (2 : ℝ) + 1 = 3 by norm_num] using hcont

end Real

end Witnesses

end
