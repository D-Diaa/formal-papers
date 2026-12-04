module

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Gegenbauer Generating Function, Rodrigues Formula, and Hypergeometric Integrals

Develops analytic formulas for the classical Gegenbauer polynomials `Polynomial.gegenbauerPoly`:
1. **Generating function**: for `0 < lam`, `x ∈ [-1, 1]`, and `|t| < 1`,
   `∑' k, C_k^λ(x) * t^k = (1 - 2xt + t^2)^(-λ)`, proved via the first-order ODE on `(-1, 1)`.
2. **Rodrigues formula**: weighted and pointwise Rodrigues formulas on `(-1, 1)` for `0 < lam`,
   bridged from `Polynomial.jacobiWeight_mul_jacobiPoly_eq_iteratedDeriv`.
3. **Rodrigues integration by parts and Gegenbauer shifts**: `l`-fold integration by parts against
   `(1 - t^2)^(l + μ - 1)` for `0 < μ`, vanishing (`k < l`) and shifted (`l ≤ k`) mixed-parameter
   Gegenbauer integrals, and termwise integration of the generating kernel.
4. **Monomial expansion and Gegenbauer–sine integrals**: exact monomial formula for `C_n^α`,
   odd/even Gegenbauer–sine integrals on `[0, π]` via Euler's Beta integral and Chu–Vandermonde
   summation, and the trigonometric generating integral via `ordinaryHypergeometric`.

## Main declarations

* `Polynomial.hasSum_gegenbauerPoly_mul_pow`, `Polynomial.tsum_gegenbauerPoly_mul_pow`,
  `Polynomial.one_sub_sq_rpow_mul_gegenbauerPoly_eq_iteratedDeriv`,
  `Polynomial.gegenbauerPoly_eq_rodrigues`.
* `Polynomial.integral_mul_iteratedDeriv_one_sub_sq`,
  `Polynomial.integral_gegenbauerPoly_mul_gegenbauerPoly_weight_of_lt`,
  `Polynomial.integral_gegenbauerPoly_mul_gegenbauerPoly_weight`,
  `Polynomial.integral_gegenbauer_generating_mul_gegenbauerPoly`.
* `Polynomial.gegenbauerPoly_eq_sum_monomial`,
  `Polynomial.integral_gegenbauerPoly_cos_mul_sin_rpow_odd`,
  `Polynomial.integral_gegenbauerPoly_cos_mul_sin_rpow_even`,
  `Polynomial.integral_sin_rpow_div_generating_eq_ordinaryHypergeometric`.
-/

public section
noncomputable section

open Filter Finset MeasureTheory Set
open scoped Nat Topology

namespace Polynomial

section Helpers

private lemma one_sub_two_mul_add_sq_pos {x t : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (ht : |t| < 1) :
    0 < 1 - 2 * x * t + t ^ 2 := by
  have hxt : x * t ≤ |t| := (le_abs_self _).trans <| by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (abs_le.mpr hx) (abs_nonneg t)).trans_eq (one_mul _)
  have hsq : (1 - |t|) ^ 2 = 1 - 2 * |t| + t ^ 2 := by rw [sub_sq, sq_abs]; ring
  nlinarith [sq_pos_of_pos (sub_pos.mpr ht)]

private lemma neg_one_pow_mul_self (n : ℕ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma summable_eval_one_gegenbauerPoly_mul_pow (lam : ℝ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ (gegenbauerPoly ℝ lam k).eval 1 * r ^ k) := by
  have hball : -r ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_neg, abs_of_nonneg hr0]
    exact ENNReal.ofReal_lt_one.mpr hr1
  refine ((Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -(2 * lam))).hasSum
    hball).summable.congr fun k ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
    eval_one_gegenbauerPoly]
  have hneg := Ring.choose_neg (2 * lam) k
  rw [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast] at hneg
  rw [hneg, neg_eq_neg_one_mul r, mul_pow,
    show 2 * lam + (k : ℝ) - 1 = (k : ℝ) + 2 * lam - 1 by ring]
  linear_combination (Ring.choose ((k : ℝ) + 2 * lam - 1) k * r ^ k) * neg_one_pow_mul_self k

private lemma summable_mul_eval_one_gegenbauerPoly_mul_pow {lam r : ℝ} (hlam : 0 < lam)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) * (gegenbauerPoly ℝ lam (k + 1)).eval 1 * r ^ k) := by
  refine ((summable_eval_one_gegenbauerPoly_mul_pow (lam + 1 / 2) hr0 hr1).mul_left
    (2 * lam)).congr fun k ↦ ?_
  rw [eval_one_gegenbauerPoly_eq_gamma hlam (k + 1),
    eval_one_gegenbauerPoly_eq_gamma (show 0 < lam + 1 / 2 by linarith) k,
    show 2 * (lam + 1 / 2) = 2 * lam + 1 by ring, Real.Gamma_add_one (by linarith),
    show (k : ℝ) + (2 * lam + 1) = ((k + 1 : ℕ) : ℝ) + 2 * lam by push_cast; ring,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero, (by positivity : ((k : ℝ) + 1) ≠ 0),
    (Real.Gamma_pos_of_pos (by linarith : 0 < 2 * lam)).ne', hlam.ne']

private lemma hasSum_gegenbauer_shift₁ {lam x t S : ℝ}
    (hS : HasSum (fun k : ℕ ↦ (gegenbauerPoly ℝ lam k).eval x * t ^ k) S) :
    HasSum (fun k : ℕ ↦ if k = 0 then 0 else (gegenbauerPoly ℝ lam (k - 1)).eval x * t ^ k)
      (t * S) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one, sum_singleton, ↓reduceIte, sub_zero, Nat.add_one_ne_zero,
    Nat.add_sub_cancel]
  exact (hS.mul_left t).congr_fun fun m ↦ by rw [pow_succ]; ring

private lemma summable_gegenbauerPoly_mul_pow {lam x t : ℝ} (hlam : 0 < lam)
    (hx : x ∈ Icc (-1 : ℝ) 1) (ht : |t| < 1) :
    Summable (fun k : ℕ ↦ (gegenbauerPoly ℝ lam k).eval x * t ^ k) :=
  Summable.of_norm_bounded (summable_eval_one_gegenbauerPoly_mul_pow lam (abs_nonneg t) ht)
    fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_right (abs_gegenbauerPoly_eval_le_eval_one hlam k hx)
        (by positivity)

private lemma hasDerivAt_gegenbauer_tsum {lam x t : ℝ} (hlam : 0 < lam)
    (hx : x ∈ Icc (-1 : ℝ) 1) (ht : |t| < 1) :
    HasDerivAt (fun u : ℝ ↦ ∑' k : ℕ, (gegenbauerPoly ℝ lam k).eval x * u ^ k)
      (∑' k : ℕ, ((k : ℝ) + 1) * (gegenbauerPoly ℝ lam (k + 1)).eval x * t ^ k) t := by
  set R : ℝ := (|t| + 1) / 2 with hR_def
  have hR0 : 0 < R := by rw [hR_def]; positivity
  have hR1 : R < 1 := by rw [hR_def]; linarith
  have htR : t ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, hR_def]; linarith
  let g' : ℕ → ℝ → ℝ := fun k u ↦ (k : ℝ) * (gegenbauerPoly ℝ lam k).eval x * u ^ (k - 1)
  let u : ℕ → ℝ := fun k ↦ match k with
    | 0 => 0
    | m + 1 => ((m : ℝ) + 1) * (gegenbauerPoly ℝ lam (m + 1)).eval 1 * R ^ m
  have hu : Summable u := (summable_nat_add_iff 1).mp <|
    summable_mul_eval_one_gegenbauerPoly_mul_pow hlam hR0.le hR1
  have hg_bound : ∀ k w, w ∈ Metric.ball (0 : ℝ) R → ‖g' k w‖ ≤ u k := by
    intro k w hw; rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hw
    cases k with
    | zero => simp [g', u]
    | succ m =>
      dsimp only [g', u]
      rw [Nat.add_sub_cancel, Nat.cast_succ, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
        abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (abs_gegenbauerPoly_eval_le_eval_one hlam (m + 1) hx)
          (by positivity))
        (pow_le_pow_left₀ (abs_nonneg w) hw.le m) (by positivity)
        (mul_nonneg (by positivity) (eval_one_gegenbauerPoly_pos hlam (m + 1)).le)
  have hd := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℝ) R) (y₀ := 0) hu
    Metric.isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected
    (fun k w _ ↦ ((hasDerivAt_pow k w).const_mul ((gegenbauerPoly ℝ lam k).eval x)).congr_deriv
      (by dsimp only [g']; ring))
    hg_bound (Metric.mem_ball_self hR0) (summable_gegenbauerPoly_mul_pow hlam hx (by simp)) htR
  refine hd.congr_deriv ?_
  have hshift := (hasSum_nat_add_iff' (f := fun k ↦ g' k t) 1).mpr
    (Summable.of_norm_bounded hu fun k ↦ hg_bound k t htR).hasSum
  simp only [range_one, sum_singleton, g', Nat.cast_zero, zero_mul, sub_zero, Nat.add_sub_cancel,
    Nat.cast_succ] at hshift
  exact hshift.tsum_eq.symm

private lemma intervalIntegrable_one_sub_sq_rpow_mul {a : ℝ} (ha : -1 < a) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ a * f t) volume (-1) 1 := by
  refine (intervalIntegrable_jacobiWeight_mul ha ha hf).congr fun t ht ↦ ?_
  rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
  rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring,
    Real.mul_rpow (sub_nonneg.mpr ht.2) (by linarith [ht.1])]

private lemma sin_rpow_eq_one_sub_cos_sq_rpow_mul_sin {μ θ : ℝ} (hsin : 0 < Real.sin θ) :
    (1 - Real.cos θ ^ 2) ^ (μ - 1) * Real.sin θ = (Real.sin θ) ^ (2 * μ - 1) := by
  rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
    ← Real.rpow_natCast (Real.sin θ) 2, ← Real.rpow_mul hsin.le]
  conv_lhs => rhs; rw [← Real.rpow_one (Real.sin θ)]
  rw [← Real.rpow_add hsin]; congr 1; push_cast; ring

private lemma deriv_cos_nonpos_on_uIoo {θ : ℝ}
    (hθ : θ ∈ Ioo (min (0 : ℝ) Real.pi) (max (0 : ℝ) Real.pi)) : -Real.sin θ ≤ 0 := by
  rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hθ
  exact neg_nonpos.mpr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le

private lemma intervalIntegrable_cos_mul_sin_rpow {μ : ℝ} (hμ : 0 < μ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    IntervalIntegrable (fun θ : ℝ ↦ g (Real.cos θ) * (Real.sin θ) ^ (2 * μ - 1))
      volume 0 Real.pi := by
  have hcomp : IntervalIntegrable
      (fun θ : ℝ ↦ ((fun t ↦ (1 - t ^ 2) ^ (μ - 1) * g t) ∘ Real.cos) θ * (-Real.sin θ))
      volume 0 Real.pi := by
    rw [intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonpos
      Real.continuous_cos.continuousOn (fun θ _ ↦ Real.hasDerivAt_cos θ)
      (fun _ hθ ↦ deriv_cos_nonpos_on_uIoo hθ), Real.cos_zero, Real.cos_pi]
    exact (intervalIntegrable_one_sub_sq_rpow_mul (a := μ - 1) (by linarith) hg).symm
  refine hcomp.neg.congr_ae ?_
  filter_upwards [ae_restrict_of_ae (show ∀ᵐ θ ∂volume, θ ≠ Real.pi by rw [ae_iff]; simp),
    ae_restrict_mem measurableSet_uIoc] with θ hθpi hθ
  rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
  have hrp := sin_rpow_eq_one_sub_cos_sq_rpow_mul_sin (μ := μ)
    (Real.sin_pos_of_pos_of_lt_pi hθ.1 (lt_of_le_of_ne hθ.2 hθpi))
  simp only [Function.comp_apply, Pi.neg_apply]; linear_combination g (Real.cos θ) * hrp

private lemma integral_cos_mul_sin_rpow_eq_intervalIntegral {μ : ℝ} (g : ℝ → ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * (Real.sin θ) ^ (2 * μ - 1) =
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (μ - 1) * g t := by
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (a := (0 : ℝ)) (b := Real.pi) (f := Real.cos) (f' := fun θ ↦ -Real.sin θ)
    (g := fun t ↦ (1 - t ^ 2) ^ (μ - 1) * g t) Real.continuous_cos.continuousOn
    (fun θ _ ↦ Real.hasDerivAt_cos θ) (fun _ hθ ↦ deriv_cos_nonpos_on_uIoo hθ)
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1 : ℝ) 1] at hsub
  dsimp only [Function.comp_apply] at hsub
  have hneg : ∫ θ in (0 : ℝ)..Real.pi,
        ((1 - Real.cos θ ^ 2) ^ (μ - 1) * g (Real.cos θ)) * (-Real.sin θ) =
      -(∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * (Real.sin θ) ^ (2 * μ - 1)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ θ ∂volume, θ ≠ Real.pi by rw [ae_iff]; simp] with θ hθpi hθ
    rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
    have hrp := sin_rpow_eq_one_sub_cos_sq_rpow_mul_sin (μ := μ)
      (Real.sin_pos_of_pos_of_lt_pi hθ.1 (lt_of_le_of_ne hθ.2 hθpi))
    linear_combination -g (Real.cos θ) * hrp
  linarith

private lemma intervalIntegral_weighted_tsum {a b : ℝ} (hab : a ≤ b) {c : ℕ → ℝ} {w : ℝ → ℝ}
    {F : ℕ → ℝ → ℝ} (hc : Summable c) (hw : IntegrableOn (fun t ↦ ‖w t‖) (Ioc a b) volume)
    (hF_int : ∀ n, IntervalIntegrable (F n) volume a b)
    (hF_le : ∀ n, ∀ t ∈ Ioc a b, ‖F n t‖ ≤ c n * ‖w t‖) :
    ∫ t in a..b, ∑' n, F n t = ∑' n, ∫ t in a..b, F n t := by
  have hIoc : ∀ n, IntegrableOn (F n) (Ioc a b) volume := fun n ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hF_int n)
  have hsum : Summable fun n ↦ ∫ t in Ioc a b, ‖F n t‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hc.mul_right (∫ t in Ioc a b, ‖w t‖))
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hIoc n).norm (hw.const_mul (c n)) measurableSet_Ioc (hF_le n)
  simp_rw [intervalIntegral.integral_of_le hab]
  exact (MeasureTheory.integral_tsum_of_summable_integral_norm hIoc hsum).symm

private lemma ascPochhammer_eval_ne_zero_of_pos {a : ℝ} (ha : 0 < a) (m : ℕ) :
    (ascPochhammer ℝ m).eval a ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨r, _, hr⟩; linarith [Nat.cast_nonneg (α := ℝ) r]

private lemma gamma_add_nat_eq_ascPochhammer_mul {a : ℝ} (ha : 0 < a) (m : ℕ) :
    Real.Gamma ((m : ℝ) + a) = (ascPochhammer ℝ m).eval a * Real.Gamma a := by
  have hp := Real.Gamma_add_nat_div_Gamma_eq a (n := m)
    (fun r _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) r])
  rw [add_comm a (m : ℝ)] at hp; exact (div_eq_iff (Real.Gamma_pos_of_pos ha).ne').mp hp

end Helpers

section GeneratingFunction

/-- **Generating function for classical Gegenbauer polynomials** (`HasSum` form):
for `0 < lam`, `x ∈ [-1, 1]`, and `|t| < 1`,
`HasSum (fun k ↦ C_k^λ(x) * t^k) ((1 - 2 * x * t + t^2) ^ (-lam))`. -/
theorem hasSum_gegenbauerPoly_mul_pow {lam x t : ℝ} (hlam : 0 < lam)
    (hx : x ∈ Icc (-1 : ℝ) 1) (ht : |t| < 1) :
    HasSum (fun k : ℕ ↦ (gegenbauerPoly ℝ lam k).eval x * t ^ k)
      ((1 - 2 * x * t + t ^ 2) ^ (-lam)) := by
  let S : ℝ → ℝ := fun u ↦ ∑' k : ℕ, (gegenbauerPoly ℝ lam k).eval x * u ^ k
  let Q : ℝ → ℝ := fun u ↦ 1 - 2 * x * u + u ^ 2
  let F : ℝ → ℝ := fun u ↦ Q u ^ lam * S u
  have hS_sum : ∀ u : ℝ, |u| < 1 →
      HasSum (fun k : ℕ ↦ (gegenbauerPoly ℝ lam k).eval x * u ^ k) (S u) := fun u hu ↦
    (summable_gegenbauerPoly_mul_pow hlam hx hu).hasSum
  have hF_deriv : ∀ u ∈ Ioo (-1 : ℝ) 1, HasDerivAt F 0 u := by
    intro u hu
    have hu_abs : |u| < 1 := abs_lt.mpr hu
    have hQ_pos : 0 < Q u := one_sub_two_mul_add_sq_pos hx hu_abs
    have hQ_d : HasDerivAt Q (2 * (u - x)) u :=
      (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).const_mul (2 * x))).add
        (hasDerivAt_pow 2 u)).congr_deriv (by ring)
    have hQl_d : HasDerivAt (fun v : ℝ ↦ Q v ^ lam) (lam * Q u ^ (lam - 1) * (2 * (u - x))) u :=
      (hQ_d.rpow_const (Or.inl hQ_pos.ne')).congr_deriv (by ring)
    have hS_d := hasDerivAt_gegenbauer_tsum hlam hx hu_abs
    set S' : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) * (gegenbauerPoly ℝ lam (k + 1)).eval x * u ^ k
    have hS'_sum : HasSum (fun k : ℕ ↦ ((k : ℝ) + 1) * (gegenbauerPoly ℝ lam (k + 1)).eval x *
        u ^ k) S' := by
      refine (Summable.of_norm_bounded
        (summable_mul_eval_one_gegenbauerPoly_mul_pow hlam (abs_nonneg u) hu_abs) fun k ↦ ?_).hasSum
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
        abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (abs_gegenbauerPoly_eval_le_eval_one hlam (k + 1) hx)
          (by positivity)) (by positivity)
    have hS0 := hS_sum u hu_abs
    have h_uS' : HasSum (fun k : ℕ ↦ (k : ℝ) * (gegenbauerPoly ℝ lam k).eval x * u ^ k)
        (u * S') := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [range_one, sum_singleton, Nat.cast_zero, zero_mul, sub_zero, Nat.cast_succ]
      exact (hS'_sum.mul_left u).congr_fun fun m ↦ by rw [pow_succ]; ring
    have h_u2S' : HasSum (fun k : ℕ ↦ if k = 0 then 0 else
        ((k : ℝ) - 1) * (gegenbauerPoly ℝ lam (k - 1)).eval x * u ^ k) (u ^ 2 * S') := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [range_one, sum_singleton, ↓reduceIte, sub_zero, Nat.add_one_ne_zero,
        Nat.add_sub_cancel]
      have hmul := h_uS'.mul_left u
      rw [← mul_assoc, ← sq] at hmul
      exact hmul.congr_fun fun m ↦ by rw [pow_succ, Nat.cast_succ]; ring
    have hcomb := (hS'_sum.sub (h_uS'.mul_left (2 * x))).add h_u2S'
    have hcomb2 :=
      (hS0.mul_left (2 * lam * x)).sub ((hasSum_gegenbauer_shift₁ hS0).mul_left (2 * lam))
    have hode : Q u * S' = 2 * lam * (x - u) * S u := by
      have heq := hcomb.unique (hcomb2.congr_fun fun k ↦ ?_)
      · dsimp only [Q]; linear_combination heq
      · cases k with
        | zero => simp
        | succ m =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_succ]
          linear_combination -u ^ (m + 1) * eval_gegenbauerPoly_recurrence ℝ lam m x
    refine (hQl_d.mul hS_d).congr_deriv ?_
    rw [show Q u ^ lam = Q u ^ (lam - 1) * Q u by
      conv_lhs => rw [show lam = (lam - 1) + 1 by ring, Real.rpow_add_one hQ_pos.ne']]
    linear_combination Q u ^ (lam - 1) * hode
  have hF_const : F t = F 0 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-1 : ℝ) 1).isPreconnected
      (fun u hu ↦ (hF_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hF_deriv u hu).deriv) (abs_lt.mp ht) (by norm_num)
  have hS0_val : S 0 = 1 := by
    have h0 : HasSum (fun k : ℕ ↦ (gegenbauerPoly ℝ lam k).eval x * (0 : ℝ) ^ k)
        ((gegenbauerPoly ℝ lam 0).eval x * (0 : ℝ) ^ 0) :=
      hasSum_single 0 fun k hk ↦ by simp [zero_pow hk]
    simpa using h0.tsum_eq
  rw [show F 0 = 1 by simp [F, Q, hS0_val]] at hF_const
  have hQt_pos : 0 < Q t := one_sub_two_mul_add_sq_pos hx ht
  have hSt : S t = Q t ^ (-lam) := by
    have hmul := congrArg (Q t ^ (-lam) * ·) hF_const
    dsimp only [F] at hmul
    rwa [← mul_assoc, ← Real.rpow_add hQt_pos, neg_add_cancel, Real.rpow_zero, one_mul,
      mul_one] at hmul
  simpa [hSt, Q] using hS_sum t ht

/-- **Generating function for classical Gegenbauer polynomials** (`tsum` form):
for `0 < lam`, `x ∈ [-1, 1]`, and `|t| < 1`,
`∑' k, C_k^λ(x) * t^k = (1 - 2 * x * t + t^2) ^ (-lam)`. -/
theorem tsum_gegenbauerPoly_mul_pow {lam x t : ℝ} (hlam : 0 < lam)
    (hx : x ∈ Icc (-1 : ℝ) 1) (ht : |t| < 1) :
    ∑' k : ℕ, (gegenbauerPoly ℝ lam k).eval x * t ^ k = (1 - 2 * x * t + t ^ 2) ^ (-lam) :=
  (hasSum_gegenbauerPoly_mul_pow hlam hx ht).tsum_eq

end GeneratingFunction

section Rodrigues

private lemma choose_ratio_gegenbauer_eq_gamma {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    Ring.choose ((k : ℝ) + 2 * lam - 1) k / Ring.choose ((k : ℝ) + lam - 1 / 2) k =
      Real.Gamma (lam + 1 / 2) * Real.Gamma ((k : ℝ) + 2 * lam) /
        (Real.Gamma (2 * lam) * Real.Gamma (lam + (k : ℝ) + 1 / 2)) := by
  have h1 : Ring.choose ((k : ℝ) + 2 * lam - 1) k =
      Real.Gamma ((k : ℝ) + 2 * lam) / ((k ! : ℝ) * Real.Gamma (2 * lam)) := by
    rw [← eval_one_gegenbauerPoly ℝ lam k, eval_one_gegenbauerPoly_eq_gamma hlam k]
  have h2 : Ring.choose ((k : ℝ) + lam - 1 / 2) k =
      Real.Gamma (lam + (k : ℝ) + 1 / 2) / ((k ! : ℝ) * Real.Gamma (lam + 1 / 2)) := by
    have h := eval_one_gegenbauerPoly_eq_gamma (show 0 < (lam + 1 / 2) / 2 by linarith) k
    rw [eval_one_gegenbauerPoly] at h
    rw [show (k : ℝ) + lam - 1 / 2 = (k : ℝ) + 2 * ((lam + 1 / 2) / 2) - 1 by ring, h]
    congr 1; · congr 1; ring
    · congr 2; ring
  rw [h1, h2]
  field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero,
    (Real.Gamma_pos_of_pos (by linarith : 0 < 2 * lam)).ne',
    (Real.Gamma_pos_of_pos (by linarith : 0 < lam + 1 / 2)).ne',
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k] :
      0 < lam + (k : ℝ) + 1 / 2)).ne']

/-- **Weighted Rodrigues differentiation formula** for Gegenbauer polynomials on `(-1, 1)` for
`0 < lam`: `(1 - x^2)^(λ - 1/2) * C_k^λ(x)` equals
`((-1)^k / (2^k k!)) * (Γ(λ + 1/2) Γ(k + 2λ) / (Γ(2λ) Γ(λ + k + 1/2)))`
times `iteratedDeriv k (fun t ↦ (1 - t^2)^(k + λ - 1/2)) x`. -/
theorem one_sub_sq_rpow_mul_gegenbauerPoly_eq_iteratedDeriv {lam : ℝ} (hlam : 0 < lam) (k : ℕ)
    {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (1 - x ^ 2) ^ (lam - 1 / 2) * (gegenbauerPoly ℝ lam k).eval x =
      ((-1 : ℝ) ^ k / ((2 : ℝ) ^ k * (k ! : ℝ))) *
        (Real.Gamma (lam + 1 / 2) * Real.Gamma ((k : ℝ) + 2 * lam) /
          (Real.Gamma (2 * lam) * Real.Gamma (lam + (k : ℝ) + 1 / 2))) *
        iteratedDeriv k (fun t : ℝ ↦ (1 - t ^ 2) ^ ((k : ℝ) + lam - 1 / 2)) x := by
  have hJ := jacobiWeight_mul_jacobiPoly_eq_iteratedDeriv (lam - 1 / 2) (lam - 1 / 2) k hx
  have hw : (1 - x ^ 2) ^ (lam - 1 / 2) = jacobiWeight (lam - 1 / 2) (lam - 1 / 2) x := by
    rw [jacobiWeight_def, show 1 - x ^ 2 = (1 - x) * (1 + x) by ring,
      Real.mul_rpow (sub_nonneg.mpr hx.2.le) (by linarith [hx.1])]
  have hfun_eq : (fun t : ℝ ↦ (1 - t) ^ (lam - 1 / 2 + k) * (1 + t) ^ (lam - 1 / 2 + k)) =ᶠ[𝓝 x]
      (fun t : ℝ ↦ (1 - t ^ 2) ^ ((k : ℝ) + lam - 1 / 2)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring,
      Real.mul_rpow (sub_nonneg.mpr ht.2.le) (by linarith [ht.1]),
      show (k : ℝ) + lam - 1 / 2 = lam - 1 / 2 + (k : ℝ) by ring]
  rw [gegenbauerPoly_eq_C_mul_jacobiPoly hlam k, eval_mul, eval_C,
    choose_ratio_gegenbauer_eq_gamma hlam k, hw, ← mul_assoc,
    mul_comm (jacobiWeight (lam - 1 / 2) (lam - 1 / 2) x), mul_assoc, hJ,
    hfun_eq.iteratedDeriv_eq k]; ring

/-- **Pointwise Rodrigues differentiation formula** for Gegenbauer polynomials on `(-1, 1)` for
`0 < lam`. -/
theorem gegenbauerPoly_eq_rodrigues {lam : ℝ} (hlam : 0 < lam) (k : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (gegenbauerPoly ℝ lam k).eval x =
      ((-1 : ℝ) ^ k / ((2 : ℝ) ^ k * (k ! : ℝ))) *
        (Real.Gamma (lam + 1 / 2) * Real.Gamma ((k : ℝ) + 2 * lam) /
          (Real.Gamma (2 * lam) * Real.Gamma (lam + (k : ℝ) + 1 / 2))) *
        (1 - x ^ 2) ^ (-(lam - 1 / 2)) *
        iteratedDeriv k (fun t : ℝ ↦ (1 - t ^ 2) ^ ((k : ℝ) + lam - 1 / 2)) x := by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have h := congrArg ((1 - x ^ 2) ^ (-(lam - 1 / 2)) * ·)
    (one_sub_sq_rpow_mul_gegenbauerPoly_eq_iteratedDeriv hlam k hx)
  rw [← mul_assoc, ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero, one_mul] at h
  rw [h]; ring

end Rodrigues

section RodriguesIBP

private lemma iteratedDeriv_one_sub_sq_eq_poly_mul {m : ℕ} {s : ℝ} :
    ∃ Q : ℝ[X], ∀ t ∈ Ioo (-1 : ℝ) 1,
      iteratedDeriv m (fun u : ℝ ↦ (1 - u ^ 2) ^ ((m : ℝ) + s)) t =
        Q.eval t * (1 - t ^ 2) ^ s := by
  induction m generalizing s with
  | zero => exact ⟨1, fun t _ ↦ by simp⟩
  | succ m ih =>
    obtain ⟨Q, hQ⟩ := ih (s := s + 1)
    refine ⟨C (-2 * (s + 1)) * X * Q + (1 - X ^ 2) * Q.derivative, fun t ht ↦ ?_⟩
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hev : iteratedDeriv m (fun u : ℝ ↦ (1 - u ^ 2) ^ (((m + 1 : ℕ) : ℝ) + s)) =ᶠ[𝓝 t]
        fun u : ℝ ↦ Q.eval u * (1 - u ^ 2) ^ (s + 1) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      simpa only [show ((m + 1 : ℕ) : ℝ) + s = (m : ℝ) + (s + 1) by push_cast; ring] using hQ u hu
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hbase : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * t) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).congr_deriv (by ring)
    have hrpow : HasDerivAt (fun u : ℝ ↦ (1 - u ^ 2) ^ (s + 1))
        ((s + 1) * (1 - t ^ 2) ^ s * (-2 * t)) t :=
      (hbase.rpow_const (p := s + 1) (Or.inl h1t.ne')).congr_deriv
        (by rw [add_sub_cancel_right]; ring)
    have hmul : HasDerivAt (fun u : ℝ ↦ Q.eval u * (1 - u ^ 2) ^ (s + 1))
        (Q.derivative.eval t * (1 - t ^ 2) ^ (s + 1) +
          Q.eval t * ((s + 1) * (1 - t ^ 2) ^ s * (-2 * t))) t := (Q.hasDerivAt t).mul hrpow
    rw [hmul.deriv, show (1 - t ^ 2) ^ (s + 1) = (1 - t ^ 2) * (1 - t ^ 2) ^ s by
      rw [Real.rpow_add_one h1t.ne']; ring]
    simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_C, eval_X]; ring

private lemma intervalIntegrable_poly_mul_iteratedDeriv_one_sub_sq {s : ℝ} (hs : -1 < s)
    (m : ℕ) (P : ℝ[X]) :
    IntervalIntegrable (fun t : ℝ ↦ P.eval t *
      iteratedDeriv m (fun u : ℝ ↦ (1 - u ^ 2) ^ ((m : ℝ) + s)) t) volume (-1) 1 := by
  obtain ⟨Q, hQ⟩ := iteratedDeriv_one_sub_sq_eq_poly_mul (m := m) (s := s)
  refine (intervalIntegrable_one_sub_sq_rpow_mul hs
    (P.continuous.mul Q.continuous).continuousOn).congr_ae ?_
  filter_upwards [ae_restrict_of_ae (show ∀ᵐ t ∂volume, t ≠ (1 : ℝ) by rw [ae_iff]; simp),
    ae_restrict_mem measurableSet_uIoc] with t ht1 ht
  rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
  simp only [Pi.mul_apply, hQ t ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩]; ring

private lemma integral_ibp_one_sub_sq_step {μ : ℝ} (hμ : 0 < μ) (m : ℕ) (P : ℝ[X]) :
    ∫ t in (-1 : ℝ)..1, P.eval t *
        iteratedDeriv (m + 1) (fun u : ℝ ↦ (1 - u ^ 2) ^ (((m + 1 : ℕ) : ℝ) + μ - 1)) t =
      -(∫ t in (-1 : ℝ)..1, P.derivative.eval t *
        iteratedDeriv m (fun u : ℝ ↦ (1 - u ^ 2) ^ (((m + 1 : ℕ) : ℝ) + μ - 1)) t) := by
  obtain ⟨Q, hQ⟩ := iteratedDeriv_one_sub_sq_eq_poly_mul (m := m) (s := μ)
  let F : ℝ → ℝ := fun t ↦ P.eval t * (Q.eval t * (1 - t ^ 2) ^ μ)
  have hcont : ContinuousOn F (Icc (-1 : ℝ) 1) :=
    (P.continuous.mul (Q.continuous.mul ((continuous_const.sub (continuous_pow 2)).rpow_const
      fun _ ↦ Or.inr hμ.le))).continuousOn
  have hderiv : ∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt F (P.derivative.eval t *
          iteratedDeriv m (fun u : ℝ ↦ (1 - u ^ 2) ^ (((m + 1 : ℕ) : ℝ) + μ - 1)) t +
        P.eval t *
          iteratedDeriv (m + 1) (fun u : ℝ ↦ (1 - u ^ 2) ^ (((m + 1 : ℕ) : ℝ) + μ - 1)) t) t := by
    intro t ht
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hQeq : (fun u : ℝ ↦ Q.eval u * (1 - u ^ 2) ^ μ) =ᶠ[𝓝 t]
        iteratedDeriv m (fun u : ℝ ↦ (1 - u ^ 2) ^ (((m + 1 : ℕ) : ℝ) + μ - 1)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      simpa only [show ((m + 1 : ℕ) : ℝ) + μ - 1 = (m : ℝ) + μ by push_cast; ring] using
        (hQ u hu).symm
    have hbase : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * t) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).congr_deriv (by ring)
    have hd_iter : HasDerivAt (fun u : ℝ ↦ Q.eval u * (1 - u ^ 2) ^ μ)
        (iteratedDeriv (m + 1) (fun u : ℝ ↦ (1 - u ^ 2) ^ (((m + 1 : ℕ) : ℝ) + μ - 1)) t) t := by
      rw [iteratedDeriv_succ, ← hQeq.deriv_eq]
      exact ((Q.hasDerivAt t).differentiableAt.mul
        (hbase.rpow_const (Or.inl h1t.ne')).differentiableAt).hasDerivAt
    exact ((P.hasDerivAt t).mul hd_iter).congr_deriv (by rw [hQeq.eq_of_nhds])
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ P.derivative.eval t *
      iteratedDeriv m (fun u : ℝ ↦ (1 - u ^ 2) ^ (((m + 1 : ℕ) : ℝ) + μ - 1)) t) volume (-1) 1 := by
    simpa only [show (m : ℝ) + μ = ((m + 1 : ℕ) : ℝ) + μ - 1 by push_cast; ring] using
      intervalIntegrable_poly_mul_iteratedDeriv_one_sub_sq (s := μ) (by linarith) m P.derivative
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ P.eval t *
      iteratedDeriv (m + 1) (fun u : ℝ ↦ (1 - u ^ 2) ^ (((m + 1 : ℕ) : ℝ) + μ - 1)) t)
      volume (-1) 1 := by
    simpa only [add_sub_assoc] using
      intervalIntegrable_poly_mul_iteratedDeriv_one_sub_sq (s := μ - 1) (by linarith) (m + 1) P
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    hcont hderiv (hint1.add hint2)
  rw [show F 1 = 0 by simp [F, Real.zero_rpow hμ.ne'],
    show F (-1) = 0 by simp [F, Real.zero_rpow hμ.ne'], sub_self,
    intervalIntegral.integral_add hint1 hint2] at hftc
  linarith

/-- **`l`-fold Rodrigues integration by parts** against `(1 - t^2)^(l + μ - 1)` on `[-1, 1]`:
for `0 < μ`, `l : ℕ`, and any real polynomial `P : ℝ[X]`,
`∫ t in -1..1, P(t) * d^l/dt^l [(1 - t^2)^(l + μ - 1)]` equals
`(-1)^l * ∫ t in -1..1, P^(l)(t) * (1 - t^2)^(l + μ - 1)`. -/
theorem integral_mul_iteratedDeriv_one_sub_sq {μ : ℝ} (hμ : 0 < μ) (l : ℕ) (P : ℝ[X]) :
    ∫ t in (-1 : ℝ)..1, P.eval t *
        iteratedDeriv l (fun u : ℝ ↦ (1 - u ^ 2) ^ ((l : ℝ) + μ - 1)) t =
      (-1 : ℝ) ^ l *
        ∫ t in (-1 : ℝ)..1, (Polynomial.derivative^[l] P).eval t *
          (1 - t ^ 2) ^ ((l : ℝ) + μ - 1) := by
  induction l generalizing μ P with
  | zero => simp
  | succ l ih =>
    rw [integral_ibp_one_sub_sq_step hμ l P]
    have hshift : ∫ t in (-1 : ℝ)..1, P.derivative.eval t *
          iteratedDeriv l (fun u : ℝ ↦ (1 - u ^ 2) ^ (((l + 1 : ℕ) : ℝ) + μ - 1)) t =
        (-1 : ℝ) ^ l * ∫ t in (-1 : ℝ)..1, (Polynomial.derivative^[l] P.derivative).eval t *
          (1 - t ^ 2) ^ (((l + 1 : ℕ) : ℝ) + μ - 1) := by
      simpa only [show (l : ℝ) + (μ + 1) - 1 = ((l + 1 : ℕ) : ℝ) + μ - 1 by push_cast; ring]
        using ih (μ := μ + 1) (by linarith) P.derivative
    rw [hshift, Function.iterate_succ_apply, pow_succ]; ring

private lemma integral_gegenbauerPoly_rodrigues_rewrite (α : ℝ) {β : ℝ} (hβ : 0 < β) (k l : ℕ) :
    ∫ t in (-1 : ℝ)..1, (gegenbauerPoly ℝ α k).eval t * (gegenbauerPoly ℝ β l).eval t *
        (1 - t ^ 2) ^ (β - 1 / 2) =
      (((-1 : ℝ) ^ l / ((2 : ℝ) ^ l * (l ! : ℝ))) *
        (Real.Gamma (β + 1 / 2) * Real.Gamma ((l : ℝ) + 2 * β) /
          (Real.Gamma (2 * β) * Real.Gamma (β + (l : ℝ) + 1 / 2)))) *
      ((-1 : ℝ) ^ l *
        ∫ t in (-1 : ℝ)..1, (Polynomial.derivative^[l] (gegenbauerPoly ℝ α k)).eval t *
          (1 - t ^ 2) ^ ((l : ℝ) + β - 1 / 2)) := by
  have hibp := integral_mul_iteratedDeriv_one_sub_sq (by linarith : 0 < β + 1 / 2) l
    (gegenbauerPoly ℝ α k)
  rw [show (l : ℝ) + (β + 1 / 2) - 1 = (l : ℝ) + β - 1 / 2 by ring] at hibp
  rw [← hibp, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [show ∀ᵐ t ∂volume, t ≠ (1 : ℝ) by rw [ae_iff]; simp] with t ht1 ht
  rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
  have hrod := one_sub_sq_rpow_mul_gegenbauerPoly_eq_iteratedDeriv hβ l
    ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
  linear_combination (gegenbauerPoly ℝ α k).eval t * hrod

/-- Vanishing of the mixed-parameter Gegenbauer integral
`∫ t in -1..1, C_k^α(t) * C_l^β(t) * (1 - t^2)^(β - 1/2)` when `k < l` and `0 < β`
(valid for every `α : ℝ`). -/
theorem integral_gegenbauerPoly_mul_gegenbauerPoly_weight_of_lt (α : ℝ) {β : ℝ}
    (hβ : 0 < β) {k l : ℕ} (hkl : k < l) :
    ∫ t in (-1 : ℝ)..1, (gegenbauerPoly ℝ α k).eval t * (gegenbauerPoly ℝ β l).eval t *
        (1 - t ^ 2) ^ (β - 1 / 2) = 0 := by
  rw [integral_gegenbauerPoly_rodrigues_rewrite α hβ k l,
    iterate_derivative_gegenbauerPoly_of_lt α hkl]; simp

/-- **Mixed-parameter Gegenbauer integral shift identity**: for `0 < α`, `0 < β`, and `l ≤ k`,
`∫ t in -1..1, C_k^α(t) * C_l^β(t) * (1 - t^2)^(β - 1/2)` equals
`(Γ(β + 1/2) Γ(l + 2β) / (l! Γ(2β) Γ(l + β + 1/2))) * (Γ(α + l) / Γ(α))` times
`∫ t in -1..1, C_{k-l}^{α+l}(t) * (1 - t^2)^(l + β - 1/2)`. -/
theorem integral_gegenbauerPoly_mul_gegenbauerPoly_weight {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {k l : ℕ} (hlk : l ≤ k) :
    ∫ t in (-1 : ℝ)..1, (gegenbauerPoly ℝ α k).eval t * (gegenbauerPoly ℝ β l).eval t *
        (1 - t ^ 2) ^ (β - 1 / 2) =
      (Real.Gamma (β + 1 / 2) * Real.Gamma ((l : ℝ) + 2 * β) /
          ((l ! : ℝ) * Real.Gamma (2 * β) * Real.Gamma ((l : ℝ) + β + 1 / 2))) *
        (Real.Gamma (α + l) / Real.Gamma α) *
        ∫ t in (-1 : ℝ)..1, (gegenbauerPoly ℝ (α + l) (k - l)).eval t *
          (1 - t ^ 2) ^ ((l : ℝ) + β - 1 / 2) := by
  rw [integral_gegenbauerPoly_rodrigues_rewrite α hβ k l]
  have hderiv_int : ∫ t in (-1 : ℝ)..1,
        (Polynomial.derivative^[l] (gegenbauerPoly ℝ α k)).eval t *
          (1 - t ^ 2) ^ ((l : ℝ) + β - 1 / 2) =
      (2 : ℝ) ^ l * (Real.Gamma (α + l) / Real.Gamma α) *
        ∫ t in (-1 : ℝ)..1, (gegenbauerPoly ℝ (α + l) (k - l)).eval t *
          (1 - t ^ 2) ^ ((l : ℝ) + β - 1 / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [eval_iterate_derivative_gegenbauerPoly_eq_gamma hα hlk t]; ring
  rw [hderiv_int, show β + (l : ℝ) + 1 / 2 = (l : ℝ) + β + 1 / 2 by ring]
  set I := ∫ t in (-1 : ℝ)..1, (gegenbauerPoly ℝ (α + l) (k - l)).eval t *
    (1 - t ^ 2) ^ ((l : ℝ) + β - 1 / 2)
  have h2l : (2 : ℝ) ^ l ≠ 0 := pow_ne_zero l two_ne_zero
  have hconst : ((-1 : ℝ) ^ l / ((2 : ℝ) ^ l * (l ! : ℝ))) *
      (Real.Gamma (β + 1 / 2) * Real.Gamma ((l : ℝ) + 2 * β) /
        (Real.Gamma (2 * β) * Real.Gamma ((l : ℝ) + β + 1 / 2))) *
      ((-1 : ℝ) ^ l * ((2 : ℝ) ^ l * (Real.Gamma (α + l) / Real.Gamma α))) =
      (Real.Gamma (β + 1 / 2) * Real.Gamma ((l : ℝ) + 2 * β) /
          ((l ! : ℝ) * Real.Gamma (2 * β) * Real.Gamma ((l : ℝ) + β + 1 / 2))) *
        (Real.Gamma (α + l) / Real.Gamma α) := by
    calc _ = ((-1 : ℝ) ^ l * (-1 : ℝ) ^ l) * ((2 : ℝ) ^ l / (2 : ℝ) ^ l) *
              ((Real.Gamma (β + 1 / 2) * Real.Gamma ((l : ℝ) + 2 * β) /
                ((l ! : ℝ) * Real.Gamma (2 * β) * Real.Gamma ((l : ℝ) + β + 1 / 2))) *
              (Real.Gamma (α + l) / Real.Gamma α)) := by
            field_simp [h2l, Nat.cast_ne_zero.mpr l.factorial_ne_zero,
              (Real.Gamma_pos_of_pos (by linarith : 0 < 2 * β)).ne',
              (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) l] :
                0 < (l : ℝ) + β + 1 / 2)).ne', (Real.Gamma_pos_of_pos hα).ne']
      _ = _ := by rw [neg_one_pow_mul_self l, div_self h2l, one_mul, one_mul]
  linear_combination I * hconst

/-- **Termwise integration of the Gegenbauer generating kernel** against
`C_l^β(t) * (1 - t^2)^(β - 1/2)` on `[-1, 1]` for `0 < α`, `0 < β`, `l : ℕ`, and `|r| < 1`. -/
theorem integral_gegenbauer_generating_mul_gegenbauerPoly {α β r : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (l : ℕ) (hr : |r| < 1) :
    ∫ t in (-1 : ℝ)..1, (1 - 2 * r * t + r ^ 2) ^ (-α) * (gegenbauerPoly ℝ β l).eval t *
        (1 - t ^ 2) ^ (β - 1 / 2) =
      ∑' k : ℕ, r ^ k * ∫ t in (-1 : ℝ)..1, (gegenbauerPoly ℝ α k).eval t *
        (gegenbauerPoly ℝ β l).eval t * (1 - t ^ 2) ^ (β - 1 / 2) := by
  let w : ℝ → ℝ := fun t ↦ (gegenbauerPoly ℝ β l).eval t * (1 - t ^ 2) ^ (β - 1 / 2)
  let F : ℕ → ℝ → ℝ := fun k t ↦ r ^ k * ((gegenbauerPoly ℝ α k).eval t * w t)
  have hF_int : ∀ k : ℕ, IntervalIntegrable (F k) volume (-1) 1 := fun k ↦
    (intervalIntegrable_one_sub_sq_rpow_mul (a := β - 1 / 2) (by linarith)
      (f := fun t ↦ r ^ k * ((gegenbauerPoly ℝ α k).eval t * (gegenbauerPoly ℝ β l).eval t))
      (continuous_const.mul ((gegenbauerPoly ℝ α k).continuous.mul
        (gegenbauerPoly ℝ β l).continuous)).continuousOn).congr fun t _ ↦ by dsimp only [F, w]; ring
  have hw_int : IntegrableOn (fun t ↦ ‖w t‖) (Ioc (-1 : ℝ) 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
      ((intervalIntegrable_one_sub_sq_rpow_mul (a := β - 1 / 2) (by linarith)
        (gegenbauerPoly ℝ β l).continuous.continuousOn).congr fun t _ ↦ by
          dsimp only [w]; ring)).norm
  have hpoint : ∫ t in (-1 : ℝ)..1, (1 - 2 * r * t + r ^ 2) ^ (-α) *
        (gegenbauerPoly ℝ β l).eval t * (1 - t ^ 2) ^ (β - 1 / 2) =
      ∫ t in (-1 : ℝ)..1, ∑' k : ℕ, F k t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have hgen : HasSum (fun k : ℕ ↦ F k t) ((1 - 2 * t * r + r ^ 2) ^ (-α) * w t) :=
      ((hasSum_gegenbauerPoly_mul_pow hα ht hr).mul_right (w t)).congr_fun
        fun k ↦ by dsimp only [F]; ring
    rw [hgen.tsum_eq, show 1 - 2 * t * r + r ^ 2 = 1 - 2 * r * t + r ^ 2 by ring]
    dsimp only [w]; ring
  rw [hpoint, intervalIntegral_weighted_tsum (by norm_num)
    (summable_eval_one_gegenbauerPoly_mul_pow α (abs_nonneg r) hr) hw_int hF_int fun k t ht ↦ by
      simp only [F, norm_mul, norm_pow, Real.norm_eq_abs]
      have h1 := abs_gegenbauerPoly_eval_le_eval_one hα k (Set.Ioc_subset_Icc_self ht)
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h1 (abs_nonneg (w t))) (by positivity : (0 : ℝ) ≤ |r| ^ k)
      linarith]
  refine tsum_congr fun k ↦ ?_
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [F, w]; ring

end RodriguesIBP

section MonomialAndTrigonometricIntegrals

private lemma coeff_monomial_gegenbauer_step {K : Type*} [Field K] [CharZero K] (α : K) (n : ℕ)
    (k : ℕ) (hk : 2 * k ≤ n + 2) :
    ((n : K) + 2) * ((-1 : K) ^ k * (ascPochhammer K (n + 2 - k)).eval α /
        ((k ! : K) * ((n + 2 - 2 * k)! : K))) =
      (if 2 * k ≤ n + 1 then
        ((n : K) + 1 + α) * ((-1 : K) ^ k * (ascPochhammer K (n + 1 - k)).eval α /
          ((k ! : K) * ((n + 1 - 2 * k)! : K)))
      else 0) -
      (if k = 0 then 0 else
        ((n : K) + 2 * α) * ((-1 : K) ^ (k - 1) * (ascPochhammer K (n - (k - 1))).eval α /
          (((k - 1)! : K) * ((n - 2 * (k - 1))! : K)))) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Nat.mul_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero, sub_zero, pow_zero, one_mul,
      Nat.factorial_zero, Nat.cast_one]
    have hpoch0 : (ascPochhammer K (n + 2)).eval α =
        (ascPochhammer K (n + 1)).eval α * (α + ((n + 1 : ℕ) : K)) :=
      ascPochhammer_succ_eval (n + 1) α
    have hfac0 : (((n + 2)! : ℕ) : K) = ((n : K) + 2) * ((n + 1)! : K) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    have hn1f : ((n + 1)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hn2 : ((n : K) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
    rw [hpoch0, hfac0, Nat.cast_add, Nat.cast_one]
    field_simp [hn1f, hn2]; ring
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
    have hjf : (j ! : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hj1ne : ((j : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have hpoch : (ascPochhammer K (n + 2 - (j + 1))).eval α =
        (ascPochhammer K (n - j)).eval α * (α + ((n - j : ℕ) : K)) := by
      rw [show n + 2 - (j + 1) = (n - j) + 1 by omega, ascPochhammer_succ_eval]
    have hj1f : (((j + 1)! : ℕ) : K) = ((j : K) + 1) * (j ! : K) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    by_cases hle : 2 * (j + 1) ≤ n + 1
    · simp only [hle, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel,
        show n - 2 * j = n + 2 - 2 * (j + 1) by omega, show n + 1 - (j + 1) = n - j by omega]
      have hfac : ((n + 2 - 2 * (j + 1))! : K) =
          (((n + 2 - 2 * (j + 1) : ℕ) : K)) * ((n + 1 - 2 * (j + 1))! : K) := by
        rw [show n + 2 - 2 * (j + 1) = (n + 1 - 2 * (j + 1)) + 1 by omega,
          Nat.factorial_succ, Nat.cast_mul]
      have hden_ne : ((n + 2 - 2 * (j + 1) : ℕ) : K) ≠ 0 := by
        exact_mod_cast (by omega : n + 2 - 2 * (j + 1) ≠ 0)
      have hcast2 : ((n + 2 - 2 * (j + 1) : ℕ) : K) = (n : K) - 2 * (j : K) := by
        rw [show n + 2 - 2 * (j + 1) = n - 2 * j by omega, Nat.cast_sub (by omega)]; push_cast; ring
      rw [hpoch, hfac, hj1f, pow_succ, Nat.cast_sub (by omega : j ≤ n)]
      rw [hcast2] at hden_ne ⊢
      field_simp [hjf, hj1ne, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _), hden_ne]; ring
    · simp only [hle, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel,
        show n - 2 * j = n + 2 - 2 * (j + 1) by omega, zero_sub]
      rw [hpoch, show n + 2 - 2 * (j + 1) = 0 by omega, Nat.factorial_zero, Nat.cast_one, mul_one,
        hj1f, pow_succ, show ((n - j : ℕ) : K) = (j : K) by exact_mod_cast (by omega : n - j = j),
        show (n : K) = 2 * (j : K) by exact_mod_cast (by omega : n = 2 * j)]
      field_simp [hjf, hj1ne]; ring

/-- **Explicit monomial expansion** of classical Gegenbauer polynomials over any characteristic-zero
field `K`: `C_n^α(X)` equals
`∑ j ∈ range (n / 2 + 1), C ((-1)^j * (α)_{n - j} / (j! * (n - 2j)!)) * (C 2 * X)^(n - 2j)`. -/
theorem gegenbauerPoly_eq_sum_monomial {K : Type*} [Field K] [CharZero K] (α : K) (n : ℕ) :
    gegenbauerPoly K α n =
      ∑ j ∈ range (n / 2 + 1),
        C ((-1 : K) ^ j * (ascPochhammer K (n - j)).eval α /
            ((j ! : K) * ((n - 2 * j)! : K))) *
          (C 2 * X) ^ (n - 2 * j) := by
  let c : ℕ → ℕ → K := fun m j ↦
    (-1 : K) ^ j * (ascPochhammer K (m - j)).eval α / ((j ! : K) * ((m - 2 * j)! : K))
  let S : ℕ → K[X] := fun m ↦ ∑ j ∈ range (m / 2 + 1), C (c m j) * (C 2 * X) ^ (m - 2 * j)
  change gegenbauerPoly K α n = S n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [S, c]
    | 1 => simp [S, c]; ring
    | m + 2 =>
      have hm2 : (C ((m : K) + 2) : K[X]) ≠ 0 := by
        rw [Ne, C_eq_zero]; exact_mod_cast Nat.succ_ne_zero (m + 1)
      have hrec := gegenbauerPoly_recurrence K α m
      rw [smul_eq_C_mul, ih (m + 1) (by omega), ih m (by omega)] at hrec
      apply mul_left_cancel₀ hm2; rw [hrec]
      have hLHS1 : C (2 * ((m : K) + 1 + α)) * X * S (m + 1) =
          ∑ k ∈ range ((m + 2) / 2 + 1),
            C (if 2 * k ≤ m + 1 then ((m : K) + 1 + α) * c (m + 1) k else 0) *
              (C 2 * X) ^ (m + 2 - 2 * k) := by
        dsimp only [S]; rw [mul_sum]
        have hterm : ∀ k ∈ range ((m + 1) / 2 + 1),
            C (2 * ((m : K) + 1 + α)) * X * (C (c (m + 1) k) * (C 2 * X) ^ (m + 1 - 2 * k)) =
              C (((m : K) + 1 + α) * c (m + 1) k) * (C 2 * X) ^ (m + 2 - 2 * k) := fun k hk ↦ by
          have := Finset.mem_range.mp hk
          rw [show m + 2 - 2 * k = (m + 1 - 2 * k) + 1 by omega, pow_succ, map_mul, map_mul]; ring
        rw [sum_congr rfl hterm]
        rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
        · rw [show (q + q + 1) / 2 = q by omega, show (q + q + 2) / 2 = q + 1 by omega]
          conv_rhs => rw [sum_range_succ]
          rw [ite_eq_right (by omega : ¬(2 * (q + 1) ≤ q + q + 1)), map_zero, zero_mul, add_zero]
          exact sum_congr rfl fun k hk ↦ by
            rw [ite_eq_left (by have := Finset.mem_range.mp hk; omega : 2 * k ≤ q + q + 1)]
        · rw [show (2 * q + 1 + 1) / 2 = q + 1 by omega, show (2 * q + 1 + 2) / 2 = q + 1 by omega]
          exact sum_congr rfl fun k hk ↦ by
            rw [ite_eq_left (by have := Finset.mem_range.mp hk; omega : 2 * k ≤ 2 * q + 1 + 1)]
      have hLHS2 : C ((m : K) + 2 * α) * S m =
          ∑ k ∈ range ((m + 2) / 2 + 1),
            C (if k = 0 then 0 else ((m : K) + 2 * α) * c m (k - 1)) *
              (C 2 * X) ^ (m + 2 - 2 * k) := by
        dsimp only [S]; rw [show (m + 2) / 2 + 1 = (m / 2 + 1) + 1 by omega, mul_sum]
        conv_rhs => rw [sum_range_succ']
        simp only [↓reduceIte, map_zero, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
        exact sum_congr rfl fun j _ ↦ by
          rw [show m + 2 - 2 * (j + 1) = m - 2 * j by omega, ← mul_assoc, ← map_mul]
      rw [hLHS1, hLHS2, ← sum_sub_distrib]; dsimp only [S]; rw [mul_sum]
      refine sum_congr rfl fun k hk ↦ ?_
      rw [← mul_assoc, ← map_mul, ← sub_mul, ← map_sub]; congr 2
      exact (coeff_monomial_gegenbauer_step α m k (by have := Finset.mem_range.mp hk; omega)).symm

/-- Odd Gegenbauer–sine integrals on `[0, π]` vanish for all real `α`, `μ` and `k : ℕ`:
`∫ θ in 0..π, C_{2k+1}^α(cos θ) * (sin θ)^(2μ - 1) = 0`. -/
theorem integral_gegenbauerPoly_cos_mul_sin_rpow_odd (α μ : ℝ) (k : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi,
      (gegenbauerPoly ℝ α (2 * k + 1)).eval (Real.cos θ) * (Real.sin θ) ^ (2 * μ - 1) = 0 := by
  let f : ℝ → ℝ := fun θ ↦
    (gegenbauerPoly ℝ α (2 * k + 1)).eval (Real.cos θ) * (Real.sin θ) ^ (2 * μ - 1)
  have hsym := intervalIntegral.integral_comp_sub_left f Real.pi (a := (0 : ℝ)) (b := Real.pi)
  rw [sub_self, sub_zero] at hsym
  have hneg : ∫ θ in (0 : ℝ)..Real.pi, f (Real.pi - θ) = -(∫ θ in (0 : ℝ)..Real.pi, f θ) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [f]
    rw [Real.cos_pi_sub, Real.sin_pi_sub, gegenbauerPoly_eval_neg, pow_succ, pow_mul,
      neg_one_sq, one_pow, one_mul]; ring
  linarith

private lemma integral_cos_pow_even_mul_sin_rpow {μ : ℝ} (hμ : 0 < μ) (m : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ (2 * μ - 1) =
      Real.Gamma ((m : ℝ) + 1 / 2) * Real.Gamma μ / Real.Gamma ((m : ℝ) + μ + 1 / 2) := by
  rw [integral_cos_mul_sin_rpow_eq_intervalIntegral (fun t ↦ t ^ (2 * m))]
  have hsplit : ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (μ - 1) * t ^ (2 * m) =
      2 * ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (μ - 1) * t ^ (2 * m) := by
    let g : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ (μ - 1) * t ^ (2 * m)
    have hneg := intervalIntegral.integral_comp_neg g (a := (-1 : ℝ)) (b := 0)
    rw [neg_neg, neg_zero] at hneg
    have hg_even : ∫ x in (-1 : ℝ)..0, g (-x) = ∫ x in (-1 : ℝ)..0, g x :=
      intervalIntegral.integral_congr fun x _ ↦ by
        dsimp only [g]; rw [neg_sq, pow_mul, neg_sq, ← pow_mul]
    have hfull := intervalIntegrable_one_sub_sq_rpow_mul (a := μ - 1) (by linarith)
      (continuous_pow (2 * m)).continuousOn
    have hsub1 : Set.uIcc (-1 : ℝ) 0 ⊆ Set.uIcc (-1 : ℝ) 1 := by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc_right zero_le_one
    have hsub2 : Set.uIcc (0 : ℝ) 1 ⊆ Set.uIcc (-1 : ℝ) 1 := by
      rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc_left (by norm_num)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hfull.mono_set hsub1) (hfull.mono_set hsub2)
    change ∫ t in (-1 : ℝ)..1, g t = 2 * ∫ t in (0 : ℝ)..1, g t; linarith
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0 : ℝ)) (b := 1) (f := fun t : ℝ ↦ t ^ 2) (f' := fun t : ℝ ↦ 2 * t)
    (g := fun u ↦ u ^ ((m : ℝ) + 1 / 2 - 1) * (1 - u) ^ (μ - 1)) (continuous_pow 2).continuousOn
    (fun t _ ↦ (hasDerivAt_pow 2 t).congr_deriv (by ring))
    (fun t ht ↦ by rw [min_eq_left zero_le_one] at ht; linarith [ht.1])
  rw [zero_pow two_ne_zero, one_pow,
    TauCeti.integral_rpow_mul_one_sub_rpow (by positivity : 0 < (m : ℝ) + 1 / 2) hμ,
    ProbabilityTheory.beta] at hsub
  dsimp only [Function.comp_apply] at hsub
  have hcongr : ∫ t in (0 : ℝ)..1, ((t ^ 2) ^ ((m : ℝ) + 1 / 2 - 1) * (1 - t ^ 2) ^ (μ - 1)) *
        (2 * t) = 2 * ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (μ - 1) * t ^ (2 * m) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ t ∂volume, t ≠ (0 : ℝ) by rw [ae_iff]; simp] with t _ ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht_pow : (t ^ 2) ^ ((m : ℝ) + 1 / 2 - 1) * t = t ^ (2 * m) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.1.le]
      conv_lhs => rhs; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht.1, show ((2 : ℕ) : ℝ) * ((m : ℝ) + 1 / 2 - 1) + 1 =
        ((2 * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    calc ((t ^ 2) ^ ((m : ℝ) + 1 / 2 - 1) * (1 - t ^ 2) ^ (μ - 1)) * (2 * t)
        = 2 * ((1 - t ^ 2) ^ (μ - 1) * ((t ^ 2) ^ ((m : ℝ) + 1 / 2 - 1) * t)) := by ring
      _ = 2 * ((1 - t ^ 2) ^ (μ - 1) * t ^ (2 * m)) := by rw [ht_pow]
  rw [hsplit, ← hcongr, hsub, show (m : ℝ) + 1 / 2 + μ = (m : ℝ) + μ + 1 / 2 by ring]

private lemma factorial_two_mul_eq (m : ℕ) :
    ((2 * m)! : ℝ) = (4 : ℝ) ^ m * (m ! : ℝ) * (ascPochhammer ℝ m).eval (1 / 2) := by
  have hp := gamma_add_nat_eq_ascPochhammer_mul (by norm_num : (0 : ℝ) < 1 / 2) m
  rw [Real.Gamma_one_half_eq, Real.Gamma_nat_add_half_eq_factorial m] at hp
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (by positivity : (4 : ℝ) ^ m ≠ 0),
    Nat.cast_ne_zero.mpr m.factorial_ne_zero] at hp; linarith

private lemma gegenbauer_even_sum_term (α : ℝ) {μ : ℝ} (hμ : 0 < μ) {k m : ℕ} (hmk : m ≤ k) :
    ((-1 : ℝ) ^ (k - m) * (ascPochhammer ℝ (k + m)).eval α /
        (((k - m)! : ℝ) * ((2 * m)! : ℝ)) * (2 : ℝ) ^ (2 * m)) *
      (Real.Gamma ((m : ℝ) + 1 / 2) * Real.Gamma μ / Real.Gamma ((m : ℝ) + μ + 1 / 2)) =
    ((Real.Gamma μ * Real.Gamma (1 / 2) / Real.Gamma (μ + 1 / 2)) *
      ((-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval α / (k ! : ℝ))) *
      ((m ! : ℝ)⁻¹ * (ascPochhammer ℝ m).eval (-(k : ℝ)) *
        (ascPochhammer ℝ m).eval (α + k) * ((ascPochhammer ℝ m).eval (μ + 1 / 2))⁻¹) := by
  have hpoch_half_ne := ascPochhammer_eval_ne_zero_of_pos (by norm_num : (0 : ℝ) < 1 / 2) m
  have hpoch_mu_ne := ascPochhammer_eval_ne_zero_of_pos (show 0 < μ + 1 / 2 by linarith) m
  have hGmu_ne : Real.Gamma (μ + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsplit_a : (ascPochhammer ℝ (k + m)).eval α =
      (ascPochhammer ℝ k).eval α * (ascPochhammer ℝ m).eval (α + k) := by
    have h1 : (X + (k : ℝ[X])) = (X + (k : ℕ[X])).map (algebraMap ℕ ℝ) := by simp
    rw [← ascPochhammer_mul, eval_mul, h1, ascPochhammer_eval_comp]; simp
  have hG_mu : Real.Gamma ((m : ℝ) + μ + 1 / 2) =
      (ascPochhammer ℝ m).eval (μ + 1 / 2) * Real.Gamma (μ + 1 / 2) := by
    simpa only [add_assoc] using
      gamma_add_nat_eq_ascPochhammer_mul (show 0 < μ + 1 / 2 by linarith) m
  have hneg_k : (ascPochhammer ℝ m).eval (-(k : ℝ)) =
      (-1 : ℝ) ^ m * ((k ! : ℝ) / ((k - m)! : ℝ)) := by
    rw [ascPochhammer_eval_neg_eq_descPochhammer ℝ (k : ℝ) m,
      descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_div hmk]
    exact congrArg ((-1 : ℝ) ^ m * ·) (Nat.cast_div (Nat.factorial_dvd_factorial (by omega))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  have hsign : (-1 : ℝ) ^ (k - m) = (-1 : ℝ) ^ k * (-1 : ℝ) ^ m := by
    calc (-1 : ℝ) ^ (k - m) = (-1 : ℝ) ^ (k - m) * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) := by
          rw [neg_one_pow_mul_self m, mul_one]
      _ = ((-1 : ℝ) ^ (k - m) * (-1 : ℝ) ^ m) * (-1 : ℝ) ^ m := by ring
      _ = (-1 : ℝ) ^ k * (-1 : ℝ) ^ m := by rw [← pow_add, Nat.sub_add_cancel hmk]
  have h2m : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by rw [pow_mul]; norm_num
  rw [hsplit_a, factorial_two_mul_eq m, h2m,
    gamma_add_nat_eq_ascPochhammer_mul (by norm_num : (0 : ℝ) < 1 / 2) m, hG_mu, hneg_k, hsign]
  field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero,
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - m)), Nat.cast_ne_zero.mpr k.factorial_ne_zero,
    (by positivity : (4 : ℝ) ^ m ≠ 0), hpoch_half_ne, hpoch_mu_ne, hGmu_ne]

/-- **Even Gegenbauer–sine integral** on `[0, π]`: for any `α : ℝ`, `0 < μ`, and `k : ℕ`,
`∫ θ in 0..π, C_{2k}^α(cos θ) * (sin θ)^(2μ - 1)` equals
`(Γ(μ) Γ(1/2) / Γ(μ + 1/2)) * ((α)_k * (α - μ + 1/2)_k / ((μ + 1/2)_k * k!))`. -/
theorem integral_gegenbauerPoly_cos_mul_sin_rpow_even (α : ℝ) {μ : ℝ} (hμ : 0 < μ) (k : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi,
      (gegenbauerPoly ℝ α (2 * k)).eval (Real.cos θ) * (Real.sin θ) ^ (2 * μ - 1) =
      (Real.Gamma μ * Real.Gamma (1 / 2) / Real.Gamma (μ + 1 / 2)) *
        ((ascPochhammer ℝ k).eval α * (ascPochhammer ℝ k).eval (α - μ + 1 / 2) /
          ((ascPochhammer ℝ k).eval (μ + 1 / 2) * (k ! : ℝ))) := by
  have hmon := gegenbauerPoly_eq_sum_monomial (K := ℝ) α (2 * k)
  rw [show (2 * k) / 2 = k by omega] at hmon
  have hintegrand : ∀ θ : ℝ,
      (gegenbauerPoly ℝ α (2 * k)).eval (Real.cos θ) * (Real.sin θ) ^ (2 * μ - 1) =
        ∑ j ∈ range (k + 1),
          ((-1 : ℝ) ^ j * (ascPochhammer ℝ (2 * k - j)).eval α /
              ((j ! : ℝ) * ((2 * k - 2 * j)! : ℝ)) * (2 : ℝ) ^ (2 * k - 2 * j)) *
            ((Real.cos θ) ^ (2 * (k - j)) * (Real.sin θ) ^ (2 * μ - 1)) := by
    intro θ; rw [hmon, eval_finsetSum, sum_mul]
    refine sum_congr rfl fun j hj ↦ ?_
    have := Finset.mem_range.mp hj
    simp only [eval_mul, eval_C, eval_pow, eval_X, mul_pow]
    rw [show 2 * k - 2 * j = 2 * (k - j) by omega]; ring
  simp_rw [hintegrand]
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ (intervalIntegrable_cos_mul_sin_rpow hμ
    (continuous_pow (2 * (k - j))).continuousOn).const_mul _]
  simp_rw [intervalIntegral.integral_const_mul, integral_cos_pow_even_mul_sin_rpow hμ]
  rw [← sum_range_reflect _ (k + 1)]
  have hsum_rw : ∑ m ∈ range (k + 1),
        ((-1 : ℝ) ^ (k + 1 - 1 - m) * (ascPochhammer ℝ (2 * k - (k + 1 - 1 - m))).eval α /
            (((k + 1 - 1 - m)! : ℝ) * ((2 * k - 2 * (k + 1 - 1 - m))! : ℝ)) *
            (2 : ℝ) ^ (2 * k - 2 * (k + 1 - 1 - m))) *
          (Real.Gamma (((k - (k + 1 - 1 - m) : ℕ) : ℝ) + 1 / 2) * Real.Gamma μ /
            Real.Gamma (((k - (k + 1 - 1 - m) : ℕ) : ℝ) + μ + 1 / 2)) =
      ((Real.Gamma μ * Real.Gamma (1 / 2) / Real.Gamma (μ + 1 / 2)) *
        ((-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval α / (k ! : ℝ))) *
      ∑ m ∈ range (k + 1),
        ((m ! : ℝ)⁻¹ * (ascPochhammer ℝ m).eval (-(k : ℝ)) *
          (ascPochhammer ℝ m).eval (α + k) * ((ascPochhammer ℝ m).eval (μ + 1 / 2))⁻¹) := by
    rw [mul_sum]
    refine sum_congr rfl fun m hm ↦ ?_
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [show k + 1 - 1 - m = k - m by omega, show 2 * k - (k - m) = k + m by omega,
      show 2 * k - 2 * (k - m) = 2 * m by omega, show k - (k - m) = m by omega]
    exact gegenbauer_even_sum_term α hμ hmk
  rw [hsum_rw]
  have hcv := ordinaryHypergeometric_neg_natCast_one (𝕂 := ℝ) k (α + k) (c := μ + 1 / 2)
    (fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hcv_sum : ∑ m ∈ range (k + 1),
        ((m ! : ℝ)⁻¹ * (ascPochhammer ℝ m).eval (-(k : ℝ)) *
          (ascPochhammer ℝ m).eval (α + k) * ((ascPochhammer ℝ m).eval (μ + 1 / 2))⁻¹) =
      (ascPochhammer ℝ k).eval (μ + 1 / 2 - (α + k)) / (ascPochhammer ℝ k).eval (μ + 1 / 2) := by
    rw [← hcv, ordinaryHypergeometric, ordinaryHypergeometric_sum_eq,
      tsum_eq_sum (s := range (k + 1))]
    · exact sum_congr rfl fun m _ ↦ by simp
    · intro n hn
      have h0 : (ascPochhammer ℝ n).eval (-(k : ℝ)) = 0 :=
        ascPochhammer_eval_neg_natCast_of_lt (by rw [Finset.mem_range, not_lt] at hn; omega)
      simp [h0]
  rw [hcv_sum]
  have hrev : (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (μ + 1 / 2 - (α + k)) =
      (ascPochhammer ℝ k).eval (α - μ + 1 / 2) := by
    have h1 := ascPochhammer_eval_neg_eq_descPochhammer ℝ (-(α - μ + 1 / 2)) k
    rw [neg_neg] at h1; rw [h1, descPochhammer_eval_eq_ascPochhammer]; congr 2; ring
  have hGmu_ne : Real.Gamma (μ + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hden1 := ascPochhammer_eval_ne_zero_of_pos (show 0 < μ + 1 / 2 by linarith) k
  calc Real.Gamma μ * Real.Gamma (1 / 2) / Real.Gamma (μ + 1 / 2) *
          ((-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval α / (k ! : ℝ)) *
          ((ascPochhammer ℝ k).eval (μ + 1 / 2 - (α + k)) / (ascPochhammer ℝ k).eval (μ + 1 / 2))
      = Real.Gamma μ * Real.Gamma (1 / 2) / Real.Gamma (μ + 1 / 2) *
          ((ascPochhammer ℝ k).eval α *
            ((-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (μ + 1 / 2 - (α + k))) /
            ((ascPochhammer ℝ k).eval (μ + 1 / 2) * (k ! : ℝ))) := by
        field_simp [hGmu_ne, Nat.cast_ne_zero.mpr k.factorial_ne_zero, hden1]
    _ = _ := by rw [hrev]

private lemma integral_sin_rpow_div_generating_eq_tsum {α μ t : ℝ} (hα : 0 < α)
    (hμ : 0 < μ) (ht : |t| < 1) :
    ∫ θ in (0 : ℝ)..Real.pi,
      (Real.sin θ) ^ (2 * μ - 1) / (1 - 2 * t * Real.cos θ + t ^ 2) ^ α =
      ∑' n : ℕ, t ^ n * ∫ θ in (0 : ℝ)..Real.pi,
        (gegenbauerPoly ℝ α n).eval (Real.cos θ) * (Real.sin θ) ^ (2 * μ - 1) := by
  let w : ℝ → ℝ := fun θ ↦ (Real.sin θ) ^ (2 * μ - 1)
  let F : ℕ → ℝ → ℝ := fun n θ ↦ t ^ n * ((gegenbauerPoly ℝ α n).eval (Real.cos θ) * w θ)
  have hw_int : IntegrableOn (fun θ ↦ ‖w θ‖) (Ioc (0 : ℝ) Real.pi) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp
      ((intervalIntegrable_cos_mul_sin_rpow hμ (g := fun _ ↦ (1 : ℝ)) continuousOn_const).congr
        fun θ _ ↦ by dsimp only [w]; ring)).norm
  have hF_int : ∀ n : ℕ, IntervalIntegrable (F n) volume 0 Real.pi := fun n ↦
    (intervalIntegrable_cos_mul_sin_rpow hμ (g := fun u ↦ t ^ n * (gegenbauerPoly ℝ α n).eval u)
      (continuous_const.mul (gegenbauerPoly ℝ α n).continuous).continuousOn).congr
      fun θ _ ↦ by dsimp only [F, w]; ring
  have hpoint : ∫ θ in (0 : ℝ)..Real.pi,
        (Real.sin θ) ^ (2 * μ - 1) / (1 - 2 * t * Real.cos θ + t ^ 2) ^ α =
      ∫ θ in (0 : ℝ)..Real.pi, ∑' n : ℕ, F n θ := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hcos_mem : Real.cos θ ∈ Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
    have hpos : 0 < 1 - 2 * Real.cos θ * t + t ^ 2 := one_sub_two_mul_add_sq_pos hcos_mem ht
    have hgen : HasSum (fun n : ℕ ↦ F n θ) ((1 - 2 * Real.cos θ * t + t ^ 2) ^ (-α) * w θ) :=
      ((hasSum_gegenbauerPoly_mul_pow hα hcos_mem ht).mul_right (w θ)).congr_fun
        fun n ↦ by dsimp only [F]; ring
    rw [hgen.tsum_eq, Real.rpow_neg hpos.le,
      show 1 - 2 * Real.cos θ * t + t ^ 2 = 1 - 2 * t * Real.cos θ + t ^ 2 by ring]
    dsimp only [w]; ring
  rw [hpoint, intervalIntegral_weighted_tsum Real.pi_pos.le
    (summable_eval_one_gegenbauerPoly_mul_pow α (abs_nonneg t) ht) hw_int hF_int fun n θ _ ↦ by
      simp only [F, norm_mul, norm_pow, Real.norm_eq_abs]
      have h1 := abs_gegenbauerPoly_eval_cos_le hα n θ
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h1 (abs_nonneg (w θ))) (by positivity : (0 : ℝ) ≤ |t| ^ n)
      linarith]
  refine tsum_congr fun n ↦ ?_
  rw [← intervalIntegral.integral_const_mul]

/-- **Trigonometric Gegenbauer generating integral as a Gauss hypergeometric function**:
for `0 < α`, `0 < μ`, and `|t| < 1`,
`∫ θ in 0..π, (sin θ)^(2μ - 1) / (1 - 2t cos θ + t^2)^α` equals
`(Γ(μ) Γ(1/2) / Γ(μ + 1/2)) * ₂F₁(α, α - μ + 1/2; μ + 1/2; t^2)`. -/
theorem integral_sin_rpow_div_generating_eq_ordinaryHypergeometric {α μ t : ℝ} (hα : 0 < α)
    (hμ : 0 < μ) (ht : |t| < 1) :
    ∫ θ in (0 : ℝ)..Real.pi,
      (Real.sin θ) ^ (2 * μ - 1) / (1 - 2 * t * Real.cos θ + t ^ 2) ^ α =
      (Real.Gamma μ * Real.Gamma (1 / 2) / Real.Gamma (μ + 1 / 2)) *
        ordinaryHypergeometric α (α - μ + 1 / 2) (μ + 1 / 2) (t ^ 2) := by
  rw [integral_sin_rpow_div_generating_eq_tsum hα hμ ht]
  have ht2 : ‖t ^ 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_pow, sq_lt_one_iff_abs_lt_one, abs_abs]; exact ht
  have hhyp := (hasSum_ordinaryHypergeometric α (α - μ + 1 / 2) (μ + 1 / 2) ht2).mul_left
    (Real.Gamma μ * Real.Gamma (1 / 2) / Real.Gamma (μ + 1 / 2))
  have heven_sum : HasSum (fun k : ℕ ↦ t ^ (2 * k) * ∫ θ in (0 : ℝ)..Real.pi,
      (gegenbauerPoly ℝ α (2 * k)).eval (Real.cos θ) * (Real.sin θ) ^ (2 * μ - 1))
      ((Real.Gamma μ * Real.Gamma (1 / 2) / Real.Gamma (μ + 1 / 2)) *
        ordinaryHypergeometric α (α - μ + 1 / 2) (μ + 1 / 2) (t ^ 2)) :=
    hhyp.congr_fun fun k ↦ by
      rw [integral_gegenbauerPoly_cos_mul_sin_rpow_even α hμ k, ordinaryHypergeometricCoefficient,
        pow_mul]; ring
  have hodd_sum : HasSum (fun k : ℕ ↦ t ^ (2 * k + 1) * ∫ θ in (0 : ℝ)..Real.pi,
      (gegenbauerPoly ℝ α (2 * k + 1)).eval (Real.cos θ) * (Real.sin θ) ^ (2 * μ - 1)) 0 := by
    simp only [integral_gegenbauerPoly_cos_mul_sin_rpow_odd α μ, mul_zero]; exact hasSum_zero
  rw [← tsum_even_add_odd heven_sum.summable hodd_sum.summable, heven_sum.tsum_eq,
    hodd_sum.tsum_eq, add_zero]

end MonomialAndTrigonometricIntegrals

section ConcreteWitnesses

/-- Concrete witness (`k = 0`) for `integral_gegenbauerPoly_cos_mul_sin_rpow_even` at
`α = 1`, `μ = 1/2`: `∫ θ in 0..π, 1 = π`. -/
theorem integral_gegenbauerPoly_cos_mul_sin_rpow_even_zero :
    ∫ θ in (0 : ℝ)..Real.pi,
      (gegenbauerPoly ℝ 1 0).eval (Real.cos θ) * (Real.sin θ) ^ (2 * (1 / 2 : ℝ) - 1) =
      Real.pi := by
  rw [integral_gegenbauerPoly_cos_mul_sin_rpow_even 1 (μ := 1 / 2) (by norm_num) 0]
  norm_num [Real.Gamma_one_half_eq, Real.Gamma_one, Real.mul_self_sqrt Real.pi_pos.le]

/-- Concrete witness (`k = 1`) for `integral_gegenbauerPoly_cos_mul_sin_rpow_even` at
`α = 1`, `μ = 1/2`: `∫ θ in 0..π, C_2^1(cos θ) = π`. -/
theorem integral_gegenbauerPoly_cos_mul_sin_rpow_even_one :
    ∫ θ in (0 : ℝ)..Real.pi,
      (gegenbauerPoly ℝ 1 2).eval (Real.cos θ) * (Real.sin θ) ^ (2 * (1 / 2 : ℝ) - 1) =
      Real.pi := by
  rw [integral_gegenbauerPoly_cos_mul_sin_rpow_even 1 (μ := 1 / 2) (by norm_num) 1]
  norm_num [Real.Gamma_one_half_eq, Real.Gamma_one, Real.mul_self_sqrt Real.pi_pos.le]

/-- Concrete witness (`lam = 1`, Chebyshev of the second kind) for `tsum_gegenbauerPoly_mul_pow`
at `x = 0`, `t = 1/2`: `∑' k, C_k^1(0) * (1/2)^k = 4/5`. -/
theorem tsum_gegenbauerPoly_one_mul_pow :
    ∑' k : ℕ, (gegenbauerPoly ℝ 1 k).eval 0 * (1 / 2 : ℝ) ^ k = 4 / 5 := by
  rw [tsum_gegenbauerPoly_mul_pow (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1) (by norm_num : |(1 / 2 : ℝ)| < 1)]
  norm_num

end ConcreteWitnesses

end Polynomial

end
