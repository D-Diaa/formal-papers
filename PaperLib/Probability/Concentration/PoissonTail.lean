module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Cramér–Chernoff and Sub-Gaussian Tail Bounds for the Poisson Distribution

This module proves non-asymptotic Cramér–Chernoff, sub-Gaussian, and Bennett concentration
inequalities for the Poisson distribution `ProbabilityTheory.poissonMeasure` under standard Lean
axioms.

Given a Poisson rate `r > 0`, exponential tilting against the exact Poisson generating series
yields the sharp Cramér–Chernoff lower- and upper-tail bounds, from which elementary calculus and
Padé logarithm estimates deduce Canonne's rational exponent bounds `exp(-t^2 / (2r))` for lower
deviations `0 ≤ t ≤ r` and `exp(-t^2 / (2(r + t)))` for upper deviations `t ≥ 0`.

## Main results

* `PaperLib.ProbabilityTheory.poissonMeasure_real_sub_le_neg_le_exp_cramer`: Cramér–Chernoff lower
  tail `Po(r).real {k | k - r ≤ -t} ≤ exp(-t - (r - t) log(1 - t / r))` for `0 < r` and `0 ≤ t < r`.
* `PaperLib.ProbabilityTheory.poissonMeasure_real_sub_le_neg_le_exp_sq`: sub-Gaussian lower tail
  `Po(r).real {k | k - r ≤ -t} ≤ exp(-t^2 / (2r))` for `0 < r` and `0 ≤ t ≤ r`.
* `PaperLib.ProbabilityTheory.poissonMeasure_real_sub_ge_le_exp_cramer`: Cramér–Chernoff upper tail
  `Po(r).real {k | t ≤ k - r} ≤ exp(t - (r + t) log(1 + t / r))` for `0 < r` and `0 ≤ t`.
* `PaperLib.ProbabilityTheory.poissonMeasure_real_sub_ge_le_exp_sq`: Bennett-type upper tail
  `Po(r).real {k | t ≤ k - r} ≤ exp(-t^2 / (2(r + t)))` for `0 < r` and `0 ≤ t`.

## References

* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press, 2013, Section 2.2, ISBN 978-0-19-953525-5,
  `doi:10.1093/acprof:oso/9780199535255.001.0001`.
* C. L. Canonne, *A short note on Poisson tail bounds*, Columbia University technical note, 2019.
-/

public section

namespace PaperLib

namespace ProbabilityTheory

open scoped ENNReal NNReal
open MeasureTheory _root_.ProbabilityTheory

private lemma poissonMeasure_real_le_of_pow_tilt (r : ℝ≥0) {q c : ℝ} (hq : 0 ≤ q) (hc : 0 ≤ c)
    {S : Set ℕ} (hS : ∀ k ∈ S, 1 ≤ c * q ^ k) :
    (poissonMeasure r).real S ≤ c * Real.exp ((q - 1) * (r : ℝ)) := by
  have hhas :
      HasSum (fun k : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (Nat.factorial k : ℝ) * (c * q ^ k))
        (c * Real.exp ((q - 1) * (r : ℝ))) := by
    have hfun :
        (fun k : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (Nat.factorial k : ℝ) * (c * q ^ k)) =
          fun k : ℕ ↦ c * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (Nat.factorial k : ℝ) * q ^ k) :=
      funext fun _ ↦ by ring
    rw [hfun]
    exact (TauCeti.Probability.hasSum_pow_poissonMeasure r q).mul_left c
  have hlint :=
    TauCeti.Probability.lintegral_ofReal_poissonMeasure (fun k ↦ mul_nonneg hc (pow_nonneg hq k))
      r hhas
  have hpt : ∀ k : ℕ, S.indicator (1 : ℕ → ℝ≥0∞) k ≤ ENNReal.ofReal (c * q ^ k) := by
    intro k
    by_cases hk : k ∈ S
    · rw [Set.indicator_of_mem hk, Pi.one_apply, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hS k hk)
    · rw [Set.indicator_of_notMem hk]
      exact zero_le
  have hmeas_le :
      poissonMeasure r S ≤ ENNReal.ofReal (c * Real.exp ((q - 1) * (r : ℝ))) := by
    rw [← lintegral_indicator_one MeasurableSet.of_discrete, ← hlint]
    exact lintegral_mono hpt
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hc (Real.exp_nonneg _)))

private lemma cramer_lower_exponent_le_neg_sq_div_two {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    -u - (1 - u) * Real.log (1 - u) ≤ -u ^ 2 / 2 := by
  let f : ℝ → ℝ := fun x ↦ -x - (1 - x) * Real.log (1 - x) + x ^ 2 / 2
  have hcont : ContinuousOn f (Set.Ico 0 1) := by
    refine ContinuousOn.add (ContinuousOn.sub continuousOn_id.neg ?_)
      ((continuous_pow 2).continuousOn.div_const 2)
    refine ContinuousOn.mul (continuousOn_const.sub continuousOn_id) ?_
    exact Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id) fun x hx ↦
      sub_ne_zero.mpr (ne_of_gt hx.2)
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (Real.log (1 - x) + x) x := by
    intro x hx
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x) using 1
      · ext y; rfl
      · norm_num
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) ((1 - x)⁻¹ * (-1)) x :=
      (Real.hasDerivAt_log h1x.ne').comp x hsub
    have hprod := hsub.mul hlog
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) ((2 * x ^ (2 - 1)) / 2) x :=
      (hasDerivAt_pow 2 x).div_const 2
    have htot := ((hasDerivAt_id x).neg.sub hprod).add hsq
    convert htot using 1
    · ext y; simp [f, div_eq_mul_inv]
    · have hcancel : (1 - x) * ((1 - x)⁻¹ * (-1)) = -1 := by
        rw [← mul_assoc, mul_inv_cancel₀ h1x.ne', one_mul]
      rw [hcancel]
      ring
  have hdiff : DifferentiableOn ℝ f (interior (Set.Ico 0 1)) := by
    rw [interior_Ico]
    exact fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt
  have hnonpos : ∀ x ∈ interior (Set.Ico 0 1), deriv f x ≤ 0 := by
    rw [interior_Ico]
    intro x hx
    rw [(hderiv x hx).deriv]
    have hlog_le := Real.log_le_sub_one_of_pos (sub_pos.mpr hx.2)
    linarith
  have hanti := antitoneOn_of_deriv_nonpos (convex_Ico 0 1) hcont hdiff hnonpos
  have hfu : f u ≤ f 0 :=
    hanti (Set.left_mem_Ico.mpr zero_lt_one) ⟨hu0, hu1⟩ hu0
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at hfu
  dsimp only [f] at hfu
  linarith

/-- **Cramér–Chernoff lower-tail inequality for the Poisson distribution**:
for rate `r > 0` and deviation `0 ≤ t < r`,
`Po(r).real {k : ℕ | (k : ℝ) - r ≤ -t} ≤ exp(-t - (r - t) * log(1 - t / r))`. -/
theorem poissonMeasure_real_sub_le_neg_le_exp_cramer {r : ℝ≥0} (hr : 0 < r) {t : ℝ}
    (ht0 : 0 ≤ t) (htr : t < (r : ℝ)) :
    (poissonMeasure r).real {k : ℕ | (k : ℝ) - (r : ℝ) ≤ -t} ≤
      Real.exp (-t - ((r : ℝ) - t) * Real.log (1 - t / (r : ℝ))) := by
  have hr0 : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr
  let q : ℝ := 1 - t / (r : ℝ)
  have hq_pos : 0 < q := by
    dsimp only [q]
    rw [sub_pos, div_lt_one hr0]
    exact htr
  have hq_le_one : q ≤ 1 := by
    dsimp only [q]
    linarith [div_nonneg ht0 hr0.le]
  let c : ℝ := q ^ (-((r : ℝ) - t))
  have hbound := poissonMeasure_real_le_of_pow_tilt r hq_pos.le (Real.rpow_nonneg hq_pos.le _)
    (S := {k : ℕ | (k : ℝ) - (r : ℝ) ≤ -t}) fun k hk ↦ by
      have hk_le : (k : ℝ) ≤ (r : ℝ) - t := by
        simp only [Set.mem_ofPred_eq] at hk
        linarith
      have hpow_le : q ^ ((r : ℝ) - t) ≤ q ^ (k : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hq_pos hq_le_one hk_le
      rw [Real.rpow_natCast] at hpow_le
      calc (1 : ℝ) = q ^ (-((r : ℝ) - t)) * q ^ ((r : ℝ) - t) := by
            rw [← Real.rpow_add hq_pos, neg_add_cancel, Real.rpow_zero]
        _ ≤ c * q ^ k := mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hq_pos.le _)
  refine hbound.trans_eq ?_
  have hq_sub : (q - 1) * (r : ℝ) = -t := by
    dsimp only [q]
    field_simp [hr0.ne']
    ring
  rw [hq_sub, Real.rpow_def_of_pos hq_pos, ← Real.exp_add]
  congr 1
  ring

/-- **Sub-Gaussian lower-tail inequality for the Poisson distribution**:
for rate `r > 0` and deviation `0 ≤ t ≤ r`,
`Po(r).real {k : ℕ | (k : ℝ) - r ≤ -t} ≤ exp(-t^2 / (2 * r))`. -/
theorem poissonMeasure_real_sub_le_neg_le_exp_sq {r : ℝ≥0} (hr : 0 < r) {t : ℝ}
    (ht0 : 0 ≤ t) (htr : t ≤ (r : ℝ)) :
    (poissonMeasure r).real {k : ℕ | (k : ℝ) - (r : ℝ) ≤ -t} ≤
      Real.exp (-t ^ 2 / (2 * (r : ℝ))) := by
  have hr0 : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr
  rcases lt_or_eq_of_le htr with hlt | rfl
  · refine (poissonMeasure_real_sub_le_neg_le_exp_cramer hr ht0 hlt).trans (Real.exp_le_exp.mpr ?_)
    let u : ℝ := t / (r : ℝ)
    have hu0 : 0 ≤ u := div_nonneg ht0 hr0.le
    have hu1 : u < 1 := (div_lt_one hr0).mpr hlt
    have hcr := mul_le_mul_of_nonneg_left (cramer_lower_exponent_le_neg_sq_div_two hu0 hu1) hr0.le
    have hlhs : (r : ℝ) * (-u - (1 - u) * Real.log (1 - u)) =
        -t - ((r : ℝ) - t) * Real.log (1 - t / (r : ℝ)) := by
      dsimp only [u]
      field_simp [hr0.ne']
    have hrhs : (r : ℝ) * (-u ^ 2 / 2) = -t ^ 2 / (2 * (r : ℝ)) := by
      dsimp only [u]
      field_simp [hr0.ne']
    rwa [hlhs, hrhs] at hcr
  · have hset : {k : ℕ | (k : ℝ) - (r : ℝ) ≤ -(r : ℝ)} = ({0} : Set ℕ) := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hk
        have hk0 : (k : ℝ) ≤ 0 := by linarith
        exact Nat.eq_zero_of_le_zero (by exact_mod_cast hk0)
      · rintro rfl
        simp
    rw [hset, TauCeti.Probability.poissonMeasure_real_singleton_zero]
    refine Real.exp_le_exp.mpr ?_
    have hdiv : -(r : ℝ) ^ 2 / (2 * (r : ℝ)) = -(r : ℝ) / 2 := by
      field_simp [hr0.ne']
    rw [hdiv]
    linarith

/-- **Cramér–Chernoff upper-tail inequality for the Poisson distribution**:
for rate `r > 0` and deviation `t ≥ 0`,
`Po(r).real {k : ℕ | t ≤ (k : ℝ) - r} ≤ exp(t - (r + t) * log(1 + t / r))`. -/
theorem poissonMeasure_real_sub_ge_le_exp_cramer {r : ℝ≥0} (hr : 0 < r) {t : ℝ}
    (ht0 : 0 ≤ t) :
    (poissonMeasure r).real {k : ℕ | t ≤ (k : ℝ) - (r : ℝ)} ≤
      Real.exp (t - ((r : ℝ) + t) * Real.log (1 + t / (r : ℝ))) := by
  have hr0 : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr
  let q : ℝ := 1 + t / (r : ℝ)
  have hq_ge_one : 1 ≤ q := by
    dsimp only [q]
    linarith [div_nonneg ht0 hr0.le]
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq_ge_one
  let c : ℝ := q ^ (-((r : ℝ) + t))
  have hbound := poissonMeasure_real_le_of_pow_tilt r hq_pos.le (Real.rpow_nonneg hq_pos.le _)
    (S := {k : ℕ | t ≤ (k : ℝ) - (r : ℝ)}) fun k hk ↦ by
      have hk_ge : (r : ℝ) + t ≤ (k : ℝ) := by
        simp only [Set.mem_ofPred_eq] at hk
        linarith
      have hpow_le : q ^ ((r : ℝ) + t) ≤ q ^ (k : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hq_ge_one hk_ge
      rw [Real.rpow_natCast] at hpow_le
      calc (1 : ℝ) = q ^ (-((r : ℝ) + t)) * q ^ ((r : ℝ) + t) := by
            rw [← Real.rpow_add hq_pos, neg_add_cancel, Real.rpow_zero]
        _ ≤ c * q ^ k := mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hq_pos.le _)
  refine hbound.trans_eq ?_
  have hq_sub : (q - 1) * (r : ℝ) = t := by
    dsimp only [q]
    field_simp [hr0.ne']
    ring
  rw [hq_sub, Real.rpow_def_of_pos hq_pos, ← Real.exp_add]
  congr 1
  ring

/-- **Bennett-type upper-tail inequality for the Poisson distribution**:
for rate `r > 0` and deviation `t ≥ 0`,
`Po(r).real {k : ℕ | t ≤ (k : ℝ) - r} ≤ exp(-t^2 / (2 * (r + t)))`. -/
theorem poissonMeasure_real_sub_ge_le_exp_sq {r : ℝ≥0} (hr : 0 < r) {t : ℝ}
    (ht0 : 0 ≤ t) :
    (poissonMeasure r).real {k : ℕ | t ≤ (k : ℝ) - (r : ℝ)} ≤
      Real.exp (-t ^ 2 / (2 * ((r : ℝ) + t))) := by
  have hr0 : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr
  refine (poissonMeasure_real_sub_ge_le_exp_cramer hr ht0).trans (Real.exp_le_exp.mpr ?_)
  let u : ℝ := t / (r : ℝ)
  have hu0 : 0 ≤ u := div_nonneg ht0 hr0.le
  have hlog := Real.le_log_one_add_of_nonneg hu0
  have hmul : (1 + u) * (2 * u / (u + 2)) ≤ (1 + u) * Real.log (1 + u) :=
    mul_le_mul_of_nonneg_left hlog (by linarith)
  have hpad : u - (1 + u) * Real.log (1 + u) ≤ -u ^ 2 / (2 * (1 + u)) := by
    have hstep1 : u - (1 + u) * Real.log (1 + u) ≤ u - (1 + u) * (2 * u / (u + 2)) := by linarith
    have hid : u - (1 + u) * (2 * u / (u + 2)) = -u ^ 2 / (u + 2) := by
      have hu2 : u + 2 ≠ 0 := by linarith
      field_simp [hu2]
      ring
    have hstep2 : -u ^ 2 / (u + 2) ≤ -u ^ 2 / (2 * (1 + u)) := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg u) (by linarith) (by linarith)
    exact (hstep1.trans_eq hid).trans hstep2
  have hscaled := mul_le_mul_of_nonneg_left hpad hr0.le
  have hlhs : (r : ℝ) * (u - (1 + u) * Real.log (1 + u)) =
      t - ((r : ℝ) + t) * Real.log (1 + t / (r : ℝ)) := by
    dsimp only [u]
    field_simp [hr0.ne']
  have hrhs : (r : ℝ) * (-u ^ 2 / (2 * (1 + u))) = -t ^ 2 / (2 * ((r : ℝ) + t)) := by
    dsimp only [u]
    have hrt : (r : ℝ) + t ≠ 0 := by linarith
    have hu1 : 1 + t / (r : ℝ) ≠ 0 := by positivity
    field_simp [hr0.ne', hrt, hu1]
  rwa [hlhs, hrhs] at hscaled

private example :
    (poissonMeasure (4 : ℝ≥0)).real {k : ℕ | (k : ℝ) - 4 ≤ -2} ≤ Real.exp (-1 / 2) := by
  simpa [show -(2 : ℝ) ^ 2 / (2 * (4 : ℝ)) = -1 / 2 by norm_num] using
    poissonMeasure_real_sub_le_neg_le_exp_sq (r := 4) (t := 2) (by norm_num) (by norm_num)
      (by norm_num)

private example :
    (poissonMeasure (4 : ℝ≥0)).real {k : ℕ | (2 : ℝ) ≤ (k : ℝ) - 4} ≤ Real.exp (-1 / 3) := by
  simpa [show -(2 : ℝ) ^ 2 / (2 * ((4 : ℝ) + 2)) = -1 / 3 by norm_num] using
    poissonMeasure_real_sub_ge_le_exp_sq (r := 4) (t := 2) (by norm_num) (by norm_num)

end ProbabilityTheory

end PaperLib
