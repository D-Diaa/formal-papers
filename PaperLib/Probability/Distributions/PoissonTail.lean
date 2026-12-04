module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Distributions.Poisson.Tail

/-!
# Poisson Tail Bounds and Samuels' Inequality

This module develops two quantitative upper-tail inequalities for the Poisson distribution
`ProbabilityTheory.poissonMeasure` and the integer-shape regularized lower incomplete gamma
function `TauCeti.regularizedGamma`, together with sharpness witnesses:

1. **Median-side Poisson inequality**: for every `M : ℕ`,
   `TauCeti.regularizedGamma (M + 1) M < 1 / 2`, equivalently
   `1 / 2 < Real.exp (-M) * ∑ k ∈ Finset.range (M + 1), M ^ k / k!`,
   proved directly by comparing Euler's integrand `t ^ M * exp (-t)` across `t = M` on `[0, 2 * M]`.
2. **Samuels (1965) Poisson upper-tail inequality**: for every `M : ℕ` and `0 ≤ lam ≤ M`,
   `P(M + 1, lam) ≤ 1 - exp (-lam / (M + 1))`, exposed in partial-sum, `poissonMeasure`,
   `regularizedGamma`, `HasLaw`, and infinite tail-series forms.
3. **Sharpness**: for `M = 0` equality holds identically for all `lam ≥ 0`; for every `M ≥ 1`
   the upper condition `lam ≤ M` is essential, as the bound reverses for all sufficiently large
   `lam` and explicitly at `(M, lam) = (1, 10)`.

## Main declarations

* `ProbabilityTheory.two_mul_lowerIncompleteGamma_succ_lt_factorial`:
  `2 * TauCeti.lowerIncompleteGamma (M + 1) M < M!`.
* `ProbabilityTheory.regularizedGamma_succ_lt_one_half`:
  `TauCeti.regularizedGamma (M + 1) M < 1 / 2`.
* `ProbabilityTheory.one_half_lt_exp_neg_mul_sum_range`:
  `1 / 2 < Real.exp (-M) * ∑ k ∈ Finset.range (M + 1), M ^ k / k!`.
* `ProbabilityTheory.one_half_lt_poissonMeasure_real_Iic` and
  `ProbabilityTheory.poissonMeasure_real_Ici_lt_one_half`: median-side bounds for `poissonMeasure`.
* `ProbabilityTheory.exp_neg_div_succ_le_exp_neg_mul_sum_range`: endpoint inequality at `lam = M`.
* `ProbabilityTheory.exp_neg_div_succ_le_exp_neg_mul_sum_range_of_le`:
  Samuels lower-tail inequality for `0 ≤ lam ≤ M`.
* `ProbabilityTheory.regularizedGamma_le_one_sub_exp`:
  Samuels upper-tail inequality in `TauCeti.regularizedGamma` form.
* `ProbabilityTheory.poissonMeasure_real_Ici_le_one_sub_exp`,
  `ProbabilityTheory.poissonMeasure_real_Ici_le_one_sub_exp_nnreal`, and
  `ProbabilityTheory.measureReal_ge_le_one_sub_exp_of_hasLaw_poissonMeasure`:
  Samuels upper-tail inequality in `poissonMeasure` and `HasLaw` forms.
* `ProbabilityTheory.poissonTail_sum_le`:
  Samuels upper-tail inequality in infinite series form.
* `ProbabilityTheory.one_sub_exp_lt_poissonMeasure_real_Ici_witness`,
  `ProbabilityTheory.eventually_one_sub_exp_lt_poissonMeasure_real_Ici`, and
  `ProbabilityTheory.exists_gt_one_sub_exp_lt_poissonMeasure_real_Ici`:
  sharpness witnesses beyond `lam ≤ M`.

## References

* S. M. Samuels, *On the number of successes in independent trials*,
  Annals of Mathematical Statistics, 36(4), 1272–1278, 1965.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology

namespace ProbabilityTheory

/-! ### Median-side Poisson inequality -/

private lemma eulerIntegrand_sub_lt_add {M : ℕ} (hM : 1 ≤ M) {u : ℝ}
    (hu0 : 0 < u) (huM : u < M) :
    ((M : ℝ) - u) ^ M * Real.exp (-((M : ℝ) - u)) <
      ((M : ℝ) + u) ^ M * Real.exp (-((M : ℝ) + u)) := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  let phi : ℝ → ℝ := fun x ↦
    (M : ℝ) * Real.log ((M : ℝ) + x) - ((M : ℝ) + x) -
      ((M : ℝ) * Real.log ((M : ℝ) - x) - ((M : ℝ) - x))
  have hcont : ContinuousOn phi (Set.Icc 0 u) := by
    refine ContinuousOn.sub ?_ ?_
    · refine ((continuousOn_const.mul (ContinuousOn.log ?_ fun x hx ↦ ?_)).sub ?_)
      · exact continuousOn_const.add continuousOn_id
      · linarith [hx.1]
      · exact continuousOn_const.add continuousOn_id
    · refine ((continuousOn_const.mul (ContinuousOn.log ?_ fun x hx ↦ ?_)).sub ?_)
      · exact continuousOn_const.sub continuousOn_id
      · linarith [hx.2]
      · exact continuousOn_const.sub continuousOn_id
  have hderiv : ∀ x ∈ Set.Ioo 0 u,
      HasDerivAt phi (2 * x ^ 2 / ((M : ℝ) ^ 2 - x ^ 2)) x := by
    intro x hx
    have hpx : 0 < (M : ℝ) + x := by linarith [hx.1]
    have hmx : 0 < (M : ℝ) - x := by linarith [hx.2]
    have h1 : HasDerivAt (fun t ↦ (M : ℝ) * Real.log ((M : ℝ) + t) - ((M : ℝ) + t))
        ((M : ℝ) / ((M : ℝ) + x) - 1) x := by
      have hl := ((hasDerivAt_id' x).const_add (M : ℝ)).log hpx.ne'
      convert (hl.const_mul (M : ℝ)).sub ((hasDerivAt_id' x).const_add (M : ℝ)) using 1
      ring
    have h2 : HasDerivAt (fun t ↦ (M : ℝ) * Real.log ((M : ℝ) - t) - ((M : ℝ) - t))
        (-((M : ℝ) / ((M : ℝ) - x)) + 1) x := by
      have hl := ((hasDerivAt_id' x).const_sub (M : ℝ)).log hmx.ne'
      convert (hl.const_mul (M : ℝ)).sub ((hasDerivAt_id' x).const_sub (M : ℝ)) using 1
      ring
    refine (h1.sub h2).congr_deriv ?_
    have hsq : (M : ℝ) ^ 2 - x ^ 2 ≠ 0 := by nlinarith
    field_simp [hpx.ne', hmx.ne', hsq]
    ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope phi
    (fun x ↦ 2 * x ^ 2 / ((M : ℝ) ^ 2 - x ^ 2)) hu0 hcont hderiv
  have hphi0 : phi 0 = 0 := by simp [phi]
  have hc_pos : 0 < c := hc.1
  have hc_lt : c < M := hc.2.trans huM
  have hdenom : 0 < (M : ℝ) ^ 2 - c ^ 2 := by nlinarith
  have hderiv_pos : 0 < 2 * c ^ 2 / ((M : ℝ) ^ 2 - c ^ 2) := by positivity
  have hphi_pos : 0 < phi u := by
    have hmul : 0 < ((phi u - phi 0) / (u - 0)) := hslope.symm ▸ hderiv_pos
    rw [hphi0, sub_zero, sub_zero, div_pos_iff] at hmul
    rcases hmul with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · linarith
  have hlog_lt : (M : ℝ) * Real.log ((M : ℝ) - u) - ((M : ℝ) - u) <
      (M : ℝ) * Real.log ((M : ℝ) + u) - ((M : ℝ) + u) := sub_pos.mp hphi_pos
  have hexp_lt := Real.exp_lt_exp.mpr hlog_lt
  have hmu : 0 < (M : ℝ) - u := sub_pos.mpr huM
  have hpu : 0 < (M : ℝ) + u := by linarith
  have hL : Real.exp ((M : ℝ) * Real.log ((M : ℝ) - u) - ((M : ℝ) - u)) =
      ((M : ℝ) - u) ^ M * Real.exp (-((M : ℝ) - u)) := by
    rw [sub_eq_add_neg, Real.exp_add, mul_comm (M : ℝ), Real.exp_mul, Real.exp_log hmu,
      Real.rpow_natCast]
  have hR : Real.exp ((M : ℝ) * Real.log ((M : ℝ) + u) - ((M : ℝ) + u)) =
      ((M : ℝ) + u) ^ M * Real.exp (-((M : ℝ) + u)) := by
    rw [sub_eq_add_neg, Real.exp_add, mul_comm (M : ℝ), Real.exp_mul, Real.exp_log hpu,
      Real.rpow_natCast]
  rwa [hL, hR] at hexp_lt

/-- **Median-side incomplete-gamma integral bound**: for every `M : ℕ`,
`2 * TauCeti.lowerIncompleteGamma (M + 1) M < (M.factorial : ℝ)`. -/
theorem two_mul_lowerIncompleteGamma_succ_lt_factorial (M : ℕ) :
    2 * TauCeti.lowerIncompleteGamma ((M : ℝ) + 1) M < (M.factorial : ℝ) := by
  rcases eq_or_ne M 0 with rfl | hM0
  · simp [TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right]
  have hM : 1 ≤ M := Nat.pos_of_ne_zero hM0
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hI1 : TauCeti.lowerIncompleteGamma ((M : ℝ) + 1) M =
      ∫ t in (0 : ℝ)..M, t ^ M * Real.exp (-t) := by
    rw [TauCeti.lowerIncompleteGamma_eq_integral hM_pos.le]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [add_sub_cancel_right, Real.rpow_natCast]
  have hI2 : TauCeti.lowerIncompleteGamma ((M : ℝ) + 1) (2 * (M : ℝ)) =
      ∫ t in (0 : ℝ)..(2 * (M : ℝ)), t ^ M * Real.exp (-t) := by
    rw [TauCeti.lowerIncompleteGamma_eq_integral (by positivity)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [add_sub_cancel_right, Real.rpow_natCast]
  have hcont_base : Continuous (fun t : ℝ ↦ t ^ M * Real.exp (-t)) :=
    (continuous_pow M).mul (Real.continuous_exp.comp continuous_neg)
  have hsub : (∫ t in (0 : ℝ)..M, t ^ M * Real.exp (-t)) =
      ∫ u in (0 : ℝ)..M, ((M : ℝ) - u) ^ M * Real.exp (-((M : ℝ) - u)) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ t ^ M * Real.exp (-t)) (M : ℝ) (a := (0 : ℝ)) (b := (M : ℝ))
    simpa only [sub_self, sub_zero] using h.symm
  have hadd : (∫ t in (M : ℝ)..(2 * (M : ℝ)), t ^ M * Real.exp (-t)) =
      ∫ u in (0 : ℝ)..M, ((M : ℝ) + u) ^ M * Real.exp (-((M : ℝ) + u)) := by
    have h := intervalIntegral.integral_comp_add_left
      (fun t : ℝ ↦ t ^ M * Real.exp (-t)) (M : ℝ) (a := (0 : ℝ)) (b := (M : ℝ))
    simpa only [add_zero, two_mul] using h.symm
  have hlt_int : (∫ u in (0 : ℝ)..M, ((M : ℝ) - u) ^ M * Real.exp (-((M : ℝ) - u))) <
      ∫ u in (0 : ℝ)..M, ((M : ℝ) + u) ^ M * Real.exp (-((M : ℝ) + u)) := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hM_pos
      (hcont_base.comp (continuous_const.sub continuous_id)).continuousOn
      (hcont_base.comp (continuous_const.add continuous_id)).continuousOn ?_ ?_
    · intro u hu
      rcases eq_or_lt_of_le hu.2 with rfl | huM
      · simp only [sub_self, zero_pow hM0, zero_mul]
        positivity
      · exact (eulerIntegrand_sub_lt_add hM hu.1 huM).le
    · refine ⟨(M : ℝ) / 2, ⟨by positivity, by linarith⟩, ?_⟩
      exact eulerIntegrand_sub_lt_add hM (half_pos hM_pos) (half_lt_self hM_pos)
  have hadj : (∫ t in (0 : ℝ)..M, t ^ M * Real.exp (-t)) +
      (∫ t in (M : ℝ)..(2 * (M : ℝ)), t ^ M * Real.exp (-t)) =
      ∫ t in (0 : ℝ)..(2 * (M : ℝ)), t ^ M * Real.exp (-t) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont_base.intervalIntegrable 0 M)
      (hcont_base.intervalIntegrable M (2 * M))
  have hle_gamma := TauCeti.lowerIncompleteGamma_le_Gamma (by positivity : (0 : ℝ) < (M : ℝ) + 1)
    (2 * (M : ℝ))
  rw [Real.Gamma_nat_eq_factorial] at hle_gamma
  linarith

/-- **Median-side Poisson inequality (regularized gamma form)**: for every `M : ℕ`,
`TauCeti.regularizedGamma (M + 1) M < 1 / 2`. -/
theorem regularizedGamma_succ_lt_one_half (M : ℕ) :
    TauCeti.regularizedGamma ((M : ℝ) + 1) M < 1 / 2 := by
  rw [TauCeti.regularizedGamma_eq_div, Real.Gamma_nat_eq_factorial]
  have hfac : (0 : ℝ) < (M.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos M)
  rw [div_lt_div_iff₀ hfac zero_lt_two, one_mul, mul_comm]
  exact two_mul_lowerIncompleteGamma_succ_lt_factorial M

/-- **Median-side Poisson inequality (partial-sum form)**: for every `M : ℕ`,
`(1 / 2 : ℝ) < Real.exp (-M) * ∑ k ∈ Finset.range (M + 1), M ^ k / k!`. -/
theorem one_half_lt_exp_neg_mul_sum_range (M : ℕ) :
    (1 / 2 : ℝ) <
      Real.exp (-(M : ℝ)) * ∑ k ∈ Finset.range (M + 1), (M : ℝ) ^ k / (k.factorial : ℝ) := by
  have hreg := regularizedGamma_succ_lt_one_half M
  rw [← Nat.cast_succ,
    TauCeti.regularizedGamma_natCast (Nat.succ_ne_zero M) (Nat.cast_nonneg M)] at hreg
  linarith

/-- **Median-side Poisson inequality (lower cumulative measure form)**: for every `M : ℕ`,
`(1 / 2 : ℝ) < (poissonMeasure M).real (Set.Iic M)`. -/
theorem one_half_lt_poissonMeasure_real_Iic (M : ℕ) :
    (1 / 2 : ℝ) < (poissonMeasure M).real (Set.Iic M) := by
  rw [TauCeti.Probability.poissonMeasure_real_Iic, NNReal.coe_natCast]
  linarith [regularizedGamma_succ_lt_one_half M]

/-- **Median-side Poisson inequality (upper-tail measure form)**: for every `M : ℕ`,
`(poissonMeasure M).real (Set.Ici (M + 1)) < 1 / 2`. -/
theorem poissonMeasure_real_Ici_lt_one_half (M : ℕ) :
    (poissonMeasure M).real (Set.Ici (M + 1)) < 1 / 2 := by
  have hset : (Set.Ici (M + 1) : Set ℕ) = {k | M < k} := by
    ext k
    simp only [Set.mem_Ici, Set.mem_ofPred_eq]
    omega
  rw [hset, TauCeti.Probability.poissonMeasure_tail_eq_regularizedGamma]
  exact regularizedGamma_succ_lt_one_half M

/-! ### Samuels' (1965) Poisson upper-tail inequality -/

private lemma exp_neg_four_fifths_lt_one_half : Real.exp (-(4 / 5 : ℝ)) < 1 / 2 := by
  have hexp5 : (2 : ℝ) ^ 5 < (Real.exp (4 / 5 : ℝ)) ^ 5 := by
    have hgt : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow4 : (625 / 16 : ℝ) < Real.exp 4 := by
      have h := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 4 ≠ 0)
      norm_num at h
      exact h
    have hexp5' : (Real.exp (4 / 5 : ℝ)) ^ 5 = Real.exp (4 : ℝ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hexp5']
    linarith [show (2 : ℝ) ^ 5 < 625 / 16 by norm_num]
  have h2_lt : (2 : ℝ) < Real.exp (4 / 5 : ℝ) :=
    (pow_lt_pow_iff_left₀ zero_le_two (Real.exp_pos _).le (by norm_num : 5 ≠ 0)).mp hexp5
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  simpa using h2_lt

/-- **Endpoint case of Samuels' inequality** (`lam = M`): for every `M : ℕ`,
`Real.exp (-(M : ℝ) / (M + 1)) ≤`
`Real.exp (-(M : ℝ)) * ∑ k ∈ Finset.range (M + 1), (M : ℝ) ^ k / (k.factorial : ℝ)`. -/
theorem exp_neg_div_succ_le_exp_neg_mul_sum_range (M : ℕ) :
    Real.exp (-(M : ℝ) / (M + 1)) ≤
      Real.exp (-(M : ℝ)) * ∑ k ∈ Finset.range (M + 1), (M : ℝ) ^ k / (k.factorial : ℝ) := by
  match M with
  | 0 => simp
  | 1 =>
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      exact Real.exp_one_lt_d9.trans (by norm_num)
    have hhalf : Real.exp (1 / 2 : ℝ) < 2 :=
      (pow_lt_pow_iff_left₀ (Real.exp_pos _).le zero_le_two (by norm_num : 2 ≠ 0)).mp hsq
    have hexp_eq : Real.exp (-(1 / 2 : ℝ)) = Real.exp (1 / 2 : ℝ) * Real.exp (-1) := by
      rw [← Real.exp_add]
      ring_nf
    norm_num [Finset.sum_range_succ, Nat.factorial]
    rw [hexp_eq]
    nlinarith [Real.exp_pos (-1 : ℝ)]
  | 2 =>
    have hpow : (Real.exp (4 / 3 : ℝ)) ^ 3 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul, show (3 : ℕ) * (4 / 3 : ℝ) = (4 : ℕ) * 1 by norm_num,
        Real.exp_nat_mul]
    have hcube : (Real.exp (4 / 3 : ℝ)) ^ 3 < (5 : ℝ) ^ 3 := by
      rw [hpow]
      have h3 := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by norm_num : 4 ≠ 0)
      linarith [show (3 : ℝ) ^ 4 < (5 : ℝ) ^ 3 by norm_num]
    have hlt5 : Real.exp (4 / 3 : ℝ) < 5 :=
      (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num : 3 ≠ 0)).mp hcube
    have hexp_eq : Real.exp (-(2 / 3 : ℝ)) = Real.exp (4 / 3 : ℝ) * Real.exp (-2) := by
      rw [← Real.exp_add]
      ring_nf
    norm_num [Finset.sum_range_succ, Nat.factorial]
    rw [hexp_eq]
    nlinarith [Real.exp_pos (-2 : ℝ)]
  | 3 =>
    have hpow : (Real.exp (9 / 4 : ℝ)) ^ 4 = (Real.exp 1) ^ 9 := by
      rw [← Real.exp_nat_mul, show (4 : ℕ) * (9 / 4 : ℝ) = (9 : ℕ) * 1 by norm_num,
        Real.exp_nat_mul]
    have hpow4 : (Real.exp (9 / 4 : ℝ)) ^ 4 < (13 : ℝ) ^ 4 := by
      rw [hpow]
      have h3 := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by norm_num : 9 ≠ 0)
      linarith [show (3 : ℝ) ^ 9 < (13 : ℝ) ^ 4 by norm_num]
    have hlt13 : Real.exp (9 / 4 : ℝ) < 13 :=
      (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num : 4 ≠ 0)).mp hpow4
    have hexp_eq : Real.exp (-(3 / 4 : ℝ)) = Real.exp (9 / 4 : ℝ) * Real.exp (-3) := by
      rw [← Real.exp_add]
      ring_nf
    norm_num [Finset.sum_range_succ, Nat.factorial]
    rw [hexp_eq]
    nlinarith [Real.exp_pos (-3 : ℝ)]
  | M + 4 =>
    have hM4 : (4 : ℝ) ≤ ((M + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ M + 4)
    have harg : -(((M + 4 : ℕ) : ℝ)) / (((M + 4 : ℕ) : ℝ) + 1) ≤ -(4 / 5 : ℝ) := by
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
      linarith
    have hexp_le : Real.exp (-(((M + 4 : ℕ) : ℝ)) / (((M + 4 : ℕ) : ℝ) + 1)) ≤ 1 / 2 :=
      (Real.exp_le_exp.mpr harg).trans exp_neg_four_fifths_lt_one_half.le
    exact hexp_le.trans (one_half_lt_exp_neg_mul_sum_range (M + 4)).le

private lemma hasDerivAt_sum_range_pow_div_factorial (M : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∑ k ∈ Finset.range (M + 1), t ^ k / (k.factorial : ℝ))
      (∑ k ∈ Finset.range M, x ^ k / (k.factorial : ℝ)) x := by
  have hterm : ∀ k ∈ Finset.range (M + 1),
      HasDerivAt (fun t : ℝ ↦ t ^ k / (k.factorial : ℝ))
        (if k = 0 then 0 else x ^ (k - 1) / ((k - 1).factorial : ℝ)) x := fun k _ ↦ by
    cases k with
    | zero => simpa using hasDerivAt_const x (1 : ℝ)
    | succ j =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      refine ((hasDerivAt_pow (j + 1) x).div_const (((j + 1).factorial : ℝ))).congr_deriv ?_
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hj0 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      have hfac0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      push_cast
      field_simp [hj0, hfac0]
  have hsum := HasDerivAt.fun_sum fun k hk ↦ hterm k hk
  refine hsum.congr_deriv ?_
  rw [Finset.sum_range_succ']
  simp

private lemma hasDerivAt_exp_neg_mul_sum_range (M : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t) * ∑ k ∈ Finset.range (M + 1), t ^ k / (k.factorial : ℝ))
      (-(Real.exp (-x) * (x ^ M / (M.factorial : ℝ)))) x := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_id' x).neg.exp
  refine (hexp.mul (hasDerivAt_sum_range_pow_div_factorial M x)).congr_deriv ?_
  rw [Finset.sum_range_succ]
  ring

/-- **Samuels' (1965) Poisson lower-tail inequality**: for every `M : ℕ` and `lam : ℝ` with
`0 ≤ lam` and `lam ≤ M`,
`Real.exp (-lam / (M + 1)) ≤`
`Real.exp (-lam) * ∑ k ∈ Finset.range (M + 1), lam ^ k / (k.factorial : ℝ)`. -/
theorem exp_neg_div_succ_le_exp_neg_mul_sum_range_of_le {M : ℕ} {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlamM : lam ≤ M) :
    Real.exp (-lam / (M + 1)) ≤
      Real.exp (-lam) * ∑ k ∈ Finset.range (M + 1), lam ^ k / (k.factorial : ℝ) := by
  rcases eq_or_ne M 0 with rfl | hM0
  · norm_num at hlamM
    have hlam : lam = 0 := by linarith
    subst hlam
    simp
  have hM : 1 ≤ M := Nat.pos_of_ne_zero hM0
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  let f : ℝ → ℝ := fun x ↦
    Real.exp (-x) * (∑ k ∈ Finset.range (M + 1), x ^ k / (k.factorial : ℝ)) -
      Real.exp (-x / ((M : ℝ) + 1))
  let g : ℝ → ℝ := fun x ↦ x ^ M * Real.exp (-((M : ℝ) / ((M : ℝ) + 1)) * x)
  have hf_cont : Continuous f := by fun_prop
  have hf_deriv : ∀ x : ℝ, HasDerivAt f
      (Real.exp (-x / ((M : ℝ) + 1)) *
        (1 / ((M : ℝ) + 1) - g x / (M.factorial : ℝ))) x := fun x ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / ((M : ℝ) + 1)))
        (-(1 / ((M : ℝ) + 1)) * Real.exp (-x / ((M : ℝ) + 1))) x := by
      have harg : HasDerivAt (fun t : ℝ ↦ -t / ((M : ℝ) + 1)) (-(1 / ((M : ℝ) + 1))) x := by
        simpa [neg_div, one_div] using ((hasDerivAt_id' x).neg.div_const ((M : ℝ) + 1))
      simpa [mul_comm] using harg.exp
    refine ((hasDerivAt_exp_neg_mul_sum_range M x).sub h2).congr_deriv ?_
    have hexp_split : Real.exp (-x) =
        Real.exp (-x / ((M : ℝ) + 1)) * Real.exp (-((M : ℝ) / ((M : ℝ) + 1)) * x) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [hM1_pos.ne']
      ring
    dsimp only [g]
    rw [hexp_split]
    ring
  have hg_cont : Continuous g :=
    (continuous_pow M).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hg_deriv : ∀ x : ℝ, HasDerivAt g
      (((M : ℝ) * x ^ (M - 1) * (1 - x / ((M : ℝ) + 1))) *
        Real.exp (-((M : ℝ) / ((M : ℝ) + 1)) * x)) x := fun x ↦ by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ M) ((M : ℝ) * x ^ (M - 1)) x := by
      convert hasDerivAt_pow M x using 1
    have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-((M : ℝ) / ((M : ℝ) + 1)) * t))
        (-((M : ℝ) / ((M : ℝ) + 1)) * Real.exp (-((M : ℝ) / ((M : ℝ) + 1)) * x)) x := by
      have harg : HasDerivAt (fun t : ℝ ↦ -((M : ℝ) / ((M : ℝ) + 1)) * t)
          (-((M : ℝ) / ((M : ℝ) + 1))) x := by
        simpa using (hasDerivAt_id' x).const_mul (-((M : ℝ) / ((M : ℝ) + 1)))
      simpa [mul_comm] using harg.exp
    refine (hp.mul he).congr_deriv ?_
    have hpow : x ^ M = x * x ^ (M - 1) := by
      conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ']
    rw [hpow]
    ring
  have hg_mono : StrictMonoOn g (Set.Icc 0 (M : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (M : ℝ)) hg_cont.continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hg_deriv x).deriv]
    have hx_pos : 0 < x := hx.1
    have h1x : 0 < 1 - x / ((M : ℝ) + 1) := by
      rw [sub_pos, div_lt_one hM1_pos]
      linarith [hx.2]
    positivity
  have hf0 : f 0 = 0 := by
    simp [f, Finset.sum_range_succ']
  have hfM : 0 ≤ f (M : ℝ) := sub_nonneg.mpr (exp_neg_div_succ_le_exp_neg_mul_sum_range M)
  by_contra hneg
  push Not at hneg
  have hflam : f lam < 0 := sub_neg.mpr hneg
  obtain ⟨xstar, hxstar_mem, hxstar_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, left_mem_Icc.mpr hM_pos.le⟩ hf_cont.continuousOn
  have hxstar_lt_zero : f xstar < 0 := (hxstar_min ⟨hlam0, hlamM⟩).trans_lt hflam
  have hxstar_ne_zero : xstar ≠ 0 := fun h ↦ by
    rw [h, hf0] at hxstar_lt_zero
    exact lt_irrefl 0 hxstar_lt_zero
  have hxstar_ne_M : xstar ≠ M := fun h ↦ by rw [h] at hxstar_lt_zero; linarith
  have hxstar_pos : 0 < xstar := lt_of_le_of_ne hxstar_mem.1 hxstar_ne_zero.symm
  have hxstar_lt_M : xstar < M := lt_of_le_of_ne hxstar_mem.2 hxstar_ne_M
  have hloc : IsLocalMin f xstar :=
    (hxstar_min.isLocalMin (Icc_mem_nhds hxstar_pos hxstar_lt_M))
  have hderiv_zero : deriv f xstar = 0 := hloc.deriv_eq_zero
  rw [(hf_deriv xstar).deriv] at hderiv_zero
  have hcrit : 1 / ((M : ℝ) + 1) - g xstar / (M.factorial : ℝ) = 0 :=
    (mul_eq_zero.mp hderiv_zero).resolve_left (Real.exp_pos _).ne'
  have hf_anti : StrictAntiOn f (Set.Icc xstar (M : ℝ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc xstar (M : ℝ)) hf_cont.continuousOn fun y hy ↦ ?_
    rw [interior_Icc] at hy
    rw [(hf_deriv y).deriv]
    have hg_lt : g xstar < g y := hg_mono hxstar_mem ⟨hxstar_mem.1.trans hy.1.le, hy.2.le⟩ hy.1
    have hfac_pos : (0 : ℝ) < M.factorial := Nat.cast_pos.mpr (Nat.factorial_pos M)
    have hsub_neg : 1 / ((M : ℝ) + 1) - g y / (M.factorial : ℝ) < 0 := by
      have : g xstar / (M.factorial : ℝ) < g y / (M.factorial : ℝ) :=
        div_lt_div_of_pos_right hg_lt hfac_pos
      linarith
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) hsub_neg
  have hfM_lt : f (M : ℝ) < f xstar :=
    hf_anti (left_mem_Icc.mpr hxstar_lt_M.le) (right_mem_Icc.mpr hxstar_lt_M.le) hxstar_lt_M
  linarith

/-- **Samuels' (1965) Poisson upper-tail inequality (regularized gamma form)**:
for every `M : ℕ` and `lam : ℝ` with `0 ≤ lam` and `lam ≤ M`,
`TauCeti.regularizedGamma (M + 1) lam ≤ 1 - Real.exp (-lam / (M + 1))`. -/
theorem regularizedGamma_le_one_sub_exp {M : ℕ} {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlamM : lam ≤ M) :
    TauCeti.regularizedGamma (M + 1) lam ≤ 1 - Real.exp (-lam / (M + 1)) := by
  conv_lhs =>
    rw [← Nat.cast_succ, TauCeti.regularizedGamma_natCast (Nat.succ_ne_zero M) hlam0]
  linarith [exp_neg_div_succ_le_exp_neg_mul_sum_range_of_le hlam0 hlamM]

/-- **Samuels' (1965) Poisson upper-tail inequality (`poissonMeasure` form)**:
for every `M : ℕ` and `lam : ℝ` with `0 ≤ lam` and `lam ≤ M`,
`(poissonMeasure lam.toNNReal).real (Set.Ici (M + 1)) ≤ 1 - Real.exp (-lam / (M + 1))`. -/
theorem poissonMeasure_real_Ici_le_one_sub_exp {M : ℕ} {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlamM : lam ≤ M) :
    (poissonMeasure lam.toNNReal).real (Set.Ici (M + 1)) ≤ 1 - Real.exp (-lam / (M + 1)) := by
  have hset : (Set.Ici (M + 1) : Set ℕ) = {k | M < k} := by
    ext k
    simp only [Set.mem_Ici, Set.mem_ofPred_eq]
    omega
  rw [hset, TauCeti.Probability.poissonMeasure_tail_eq_regularizedGamma,
    Real.coe_toNNReal lam hlam0]
  exact regularizedGamma_le_one_sub_exp hlam0 hlamM

/-- **Samuels' (1965) Poisson upper-tail inequality (`ℝ≥0` rate form)**:
for every `M : ℕ` and `r : ℝ≥0` with `(r : ℝ) ≤ M`,
`(poissonMeasure r).real (Set.Ici (M + 1)) ≤ 1 - Real.exp (-(r : ℝ) / (M + 1))`. -/
theorem poissonMeasure_real_Ici_le_one_sub_exp_nnreal {M : ℕ} {r : ℝ≥0} (hrM : (r : ℝ) ≤ M) :
    (poissonMeasure r).real (Set.Ici (M + 1)) ≤ 1 - Real.exp (-(r : ℝ) / (M + 1)) := by
  simpa using poissonMeasure_real_Ici_le_one_sub_exp r.coe_nonneg hrM

/-- **Samuels' (1965) Poisson upper-tail inequality (random-variable form)**:
for a random variable `X` distributed as `poissonMeasure r` with `(r : ℝ) ≤ M`,
`P.real {ω | M + 1 ≤ X ω} ≤ 1 - Real.exp (-(r : ℝ) / (M + 1))`. -/
theorem measureReal_ge_le_one_sub_exp_of_hasLaw_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {r : ℝ≥0} {M : ℕ} (hX : HasLaw X (poissonMeasure r) P)
    (hrM : (r : ℝ) ≤ M) :
    P.real {ω | M + 1 ≤ X ω} ≤ 1 - Real.exp (-(r : ℝ) / (M + 1)) := by
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ M + 1 ≤ k) .of_discrete]
  exact poissonMeasure_real_Ici_le_one_sub_exp_nnreal hrM

/-- **Samuels' (1965) Poisson upper-tail inequality (exponential tail-series form)**:
for every `M : ℕ` and `lam : ℝ` with `0 ≤ lam` and `lam ≤ M`,
`∑' k : ℕ, lam ^ (k + (M + 1)) / ((k + (M + 1)).factorial : ℝ) ≤`
`Real.exp lam * (1 - Real.exp (-lam / (M + 1)))`. -/
theorem poissonTail_sum_le {M : ℕ} {lam : ℝ} (hlam0 : 0 ≤ lam) (hlamM : lam ≤ M) :
    ∑' k : ℕ, lam ^ (k + (M + 1)) / ((k + (M + 1)).factorial : ℝ) ≤
      Real.exp lam * (1 - Real.exp (-lam / (M + 1))) := by
  have hsum : HasSum (fun k : ℕ ↦ lam ^ k / (k.factorial : ℝ)) (Real.exp lam) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp lam
  have hsplit := hsum.summable.sum_add_tsum_nat_add (M + 1)
  rw [hsum.tsum_eq] at hsplit
  have htail : ∑' k : ℕ, lam ^ (k + (M + 1)) / ((k + (M + 1)).factorial : ℝ) =
      Real.exp lam - ∑ k ∈ Finset.range (M + 1), lam ^ k / (k.factorial : ℝ) := by
    linarith
  have hlower := mul_le_mul_of_nonneg_left
    (exp_neg_div_succ_le_exp_neg_mul_sum_range_of_le hlam0 hlamM) (Real.exp_pos lam).le
  have hcancel : Real.exp lam *
      (Real.exp (-lam) * ∑ k ∈ Finset.range (M + 1), lam ^ k / (k.factorial : ℝ)) =
      ∑ k ∈ Finset.range (M + 1), lam ^ k / (k.factorial : ℝ) := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [hcancel] at hlower
  linarith [show Real.exp lam * (1 - Real.exp (-lam / (M + 1))) =
    Real.exp lam - Real.exp lam * Real.exp (-lam / (M + 1)) by ring]

/-! ### Sharpness witnesses -/

/-- **Sharpness witness for Samuels' upper bound `lam ≤ M`**: at `M = 1` and `lam = 10`,
the Poisson upper tail strictly exceeds `1 - Real.exp (-10 / 2)`. -/
theorem one_sub_exp_lt_poissonMeasure_real_Ici_witness :
    1 - Real.exp (-10 / 2) < (poissonMeasure 10).real (Set.Ici 2) := by
  have hset : (Set.Ici (2 : ℕ) : Set ℕ) = {k | 1 < k} := by
    ext k
    simp only [Set.mem_Ici, Set.mem_ofPred_eq]
    omega
  rw [hset, TauCeti.Probability.poissonMeasure_tail_eq_regularizedGamma]
  norm_num
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    TauCeti.regularizedGamma_natCast (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  have hexp5 : (11 : ℝ) < Real.exp 5 := by
    have hpow := pow_lt_pow_left₀ hexp1 zero_le_two (by norm_num : 5 ≠ 0)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    linarith
  have hexp10 : Real.exp (-10 : ℝ) = (Real.exp 5)⁻¹ ^ 2 := by
    rw [inv_pow, ← Real.exp_nat_mul, ← Real.exp_neg]
    norm_num
  have hexp_neg5 : Real.exp (-5 : ℝ) = (Real.exp 5)⁻¹ := Real.exp_neg 5
  have hpos : 0 < Real.exp 5 := Real.exp_pos 5
  have hineq : 11 * (Real.exp 5)⁻¹ ^ 2 < (Real.exp 5)⁻¹ := by
    rw [sq, ← mul_assoc, mul_lt_iff_lt_one_left (inv_pos.mpr hpos), ← div_eq_mul_inv,
      div_lt_one hpos]
    exact hexp5
  rw [hexp10, hexp_neg5]
  linarith

/-- **Asymptotic sharpness of `lam ≤ M` for every `M ≥ 1`**: for every `M ≥ 1`, Samuels'
upper bound `1 - Real.exp (-lam / (M + 1))` eventually falls strictly below the Poisson upper tail
`(poissonMeasure lam).real (Set.Ici (M + 1))` as `lam → ∞`. -/
theorem eventually_one_sub_exp_lt_poissonMeasure_real_Ici {M : ℕ} (hM : 1 ≤ M) :
    ∀ᶠ lam : ℝ≥0 in Filter.atTop,
      1 - Real.exp (-(lam : ℝ) / (M + 1)) < (poissonMeasure lam).real (Set.Ici (M + 1)) := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hrate : (0 : ℝ) < (M : ℝ) / ((M : ℝ) + 1) := by positivity
  have hcoe : Tendsto (fun lam : ℝ≥0 ↦ (lam : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hterm : ∀ k : ℕ,
      Tendsto (fun lam : ℝ≥0 ↦ ((lam : ℝ) ^ k / (k.factorial : ℝ)) *
        Real.exp (-((M : ℝ) / ((M : ℝ) + 1)) * (lam : ℝ))) atTop (𝓝 0) := fun k ↦ by
    have hbase := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (hcoe.const_mul_atTop hrate)
    have hconst := hbase.const_mul (1 / ((k.factorial : ℝ) * ((M : ℝ) / ((M : ℝ) + 1)) ^ k))
    rw [mul_zero] at hconst
    refine hconst.congr fun lam ↦ ?_
    dsimp only [Function.comp_apply]
    rw [mul_pow]
    field_simp [hrate.ne', (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne']
  have hsum : Tendsto (fun lam : ℝ≥0 ↦
      ∑ k ∈ Finset.range (M + 1),
        ((lam : ℝ) ^ k / (k.factorial : ℝ)) * Real.exp (-((M : ℝ) / ((M : ℝ) + 1)) * (lam : ℝ)))
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range (M + 1)) fun k _ ↦ hterm k
  filter_upwards [hsum.eventually (gt_mem_nhds one_pos)] with lam hlam
  have hset : (Set.Ici (M + 1) : Set ℕ) = {k | M < k} := by
    ext k
    simp only [Set.mem_Ici, Set.mem_ofPred_eq]
    omega
  rw [hset, TauCeti.Probability.poissonMeasure_tail_eq_regularizedGamma, ← Nat.cast_succ,
    TauCeti.regularizedGamma_natCast (Nat.succ_ne_zero M) lam.coe_nonneg]
  push_cast
  have hexp_pos : 0 < Real.exp (-(lam : ℝ) / ((M : ℝ) + 1)) := Real.exp_pos _
  have hmul : Real.exp (-(lam : ℝ)) *
      ∑ k ∈ Finset.range (M + 1), (lam : ℝ) ^ k / (k.factorial : ℝ) =
      Real.exp (-(lam : ℝ) / ((M : ℝ) + 1)) *
        ∑ k ∈ Finset.range (M + 1), ((lam : ℝ) ^ k / (k.factorial : ℝ)) *
          Real.exp (-((M : ℝ) / ((M : ℝ) + 1)) * (lam : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp_add : Real.exp (-(lam : ℝ) / ((M : ℝ) + 1)) *
        Real.exp (-((M : ℝ) / ((M : ℝ) + 1)) * (lam : ℝ)) = Real.exp (-(lam : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [(by positivity : (M : ℝ) + 1 ≠ 0)]
      ring
    calc Real.exp (-(lam : ℝ)) * ((lam : ℝ) ^ k / (k.factorial : ℝ))
        = (Real.exp (-(lam : ℝ) / ((M : ℝ) + 1)) *
            Real.exp (-((M : ℝ) / ((M : ℝ) + 1)) * (lam : ℝ))) *
            ((lam : ℝ) ^ k / (k.factorial : ℝ)) := by rw [hexp_add]
      _ = Real.exp (-(lam : ℝ) / ((M : ℝ) + 1)) *
            (((lam : ℝ) ^ k / (k.factorial : ℝ)) *
              Real.exp (-((M : ℝ) / ((M : ℝ) + 1)) * (lam : ℝ))) := by ring
  rw [hmul]
  nlinarith

/-- **Existence of a sharpness counterexample for every `M ≥ 1`**: for every `M ≥ 1`, there
exists `lam : ℝ≥0` with `(M : ℝ) < lam` where the Poisson upper tail strictly exceeds
`1 - Real.exp (-(lam : ℝ) / (M + 1))`. -/
theorem exists_gt_one_sub_exp_lt_poissonMeasure_real_Ici {M : ℕ} (hM : 1 ≤ M) :
    ∃ lam : ℝ≥0, (M : ℝ) < lam ∧
      1 - Real.exp (-(lam : ℝ) / (M + 1)) < (poissonMeasure lam).real (Set.Ici (M + 1)) := by
  have hev := (eventually_one_sub_exp_lt_poissonMeasure_real_Ici hM).and
    (eventually_gt_atTop (M : ℝ≥0))
  obtain ⟨lam, hlt, hgt⟩ := hev.exists
  exact ⟨lam, by exact_mod_cast hgt, hlt⟩

end ProbabilityTheory

end
