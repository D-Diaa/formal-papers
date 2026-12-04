module

public import PaperLib.NumberTheory.Probabilistic.SumOfDigits.Correlation
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Characteristic Functions and Variance Recurrence for Shifted Binary Digit Sums

This module develops the variance recurrence and analytic characteristic function for the shifted
binary sum-of-digits correlation measure `PaperLib.Nat.sumOfDigitsMeasure` on `ℤ`.

## Main definitions

* `PaperLib.Nat.sumOfDigitsVariance`: the variance $\mathrm{Var}_{\mu_t}(d \mapsto d)$ of the
  shifted binary sum-of-digits correlation measure $\mu_t$.
* `PaperLib.Nat.sumOfDigitsCharFun`: the analytic characteristic function $\varphi_t(z)$ on
  $\mathbb{C}$, defined recursively via the two-scale identities for $\gamma_t$.

## Main results

* `PaperLib.Nat.sumOfDigitsVariance_two_mul`,
  `PaperLib.Nat.sumOfDigitsVariance_two_mul_add_one`: the dyadic variance recurrences
  $\sigma^2(2t) = \sigma^2(t)$ and
  $\sigma^2(2t + 1) = \frac{1}{2}(\sigma^2(t) + \sigma^2(t + 1)) + 1$.
* `PaperLib.Nat.hasSum_sumOfDigitsDensity_mul_exp`,
  `PaperLib.Nat.charFun_map_intCast_sumOfDigitsMeasure`,
  `PaperLib.Nat.charFun_map_intCast_div_sumOfDigitsMeasure`: exact agreement between
  `PaperLib.Nat.sumOfDigitsCharFun` and `MeasureTheory.charFun` for the pushed-forward
  correlation measures on $\mathbb{R}$.
* `PaperLib.Nat.differentiableOn_sumOfDigitsCharFun`,
  `PaperLib.Nat.deriv_sumOfDigitsCharFun_zero`,
  `PaperLib.Nat.iteratedDeriv_two_sumOfDigitsCharFun_zero`: holomorphicity of $\varphi_t$ on
  the open disk $B(0, 1/2) \subset \mathbb{C}$, with $\varphi_t(0) = 1$, $\varphi_t'(0) = 0$,
  and $\varphi_t''(0) = -\sigma^2(t)$.

## References

* L. Spiegelhofer and M. Wallner, *The binary digits of $n + t$*, Ann. Sc. Norm. Super. Pisa
  Cl. Sci. (5) 24 (2023), 1–31, DOI: 10.2422/2036-2145.202105_069.
* Y. Hosten, É. Janvresse, and T. de la Rue, *A central limit theorem for the variation of the
  sum of digits*, Ann. Inst. H. Poincaré Probab. Statist. 60 (2024), no. 2, 1125–1149,
  DOI: 10.1214/22-aihp1346.

All results are proved under standard Lean axioms.
-/

public section

open MeasureTheory Filter Nat
open scoped Topology

namespace PaperLib.Nat

/-! ### Section 1: Variance recurrence -/

/-- The variance $\mathrm{Var}_{\mu_t}(d \mapsto d)$ of the shifted binary sum-of-digits
correlation measure `PaperLib.Nat.sumOfDigitsMeasure`. -/
noncomputable def sumOfDigitsVariance (t : ℕ) : ℝ :=
  ProbabilityTheory.variance (fun d : ℤ ↦ (d : ℝ)) (sumOfDigitsMeasure t).toMeasure

/-- Definitional unfolding of `PaperLib.Nat.sumOfDigitsVariance`. -/
lemma sumOfDigitsVariance_def (t : ℕ) :
    sumOfDigitsVariance t =
      ProbabilityTheory.variance (fun d : ℤ ↦ (d : ℝ)) (sumOfDigitsMeasure t).toMeasure := by
  rw [sumOfDigitsVariance]

/-- Since `PaperLib.Nat.sumOfDigitsMeasure` has vanishing mean, its variance equals its second
moment. -/
theorem sumOfDigitsVariance_eq_integral_sq (t : ℕ) :
    sumOfDigitsVariance t = ∫ d : ℤ, (d : ℝ) ^ 2 ∂(sumOfDigitsMeasure t).toMeasure := by
  rw [sumOfDigitsVariance_def,
    ProbabilityTheory.variance_of_integral_eq_zero
      (Measurable.aemeasurable measurable_from_top)
      (integral_intCast_sumOfDigitsMeasure t)]

/-- Series expansion of `PaperLib.Nat.sumOfDigitsVariance` in terms of
`PaperLib.Nat.sumOfDigitsDensity`. -/
theorem sumOfDigitsVariance_eq_tsum (t : ℕ) :
    sumOfDigitsVariance t = ∑' d : ℤ, sumOfDigitsDensity t d * (d : ℝ) ^ 2 := by
  rw [sumOfDigitsVariance_eq_integral_sq,
    PMF.integral_eq_tsum _ _ (integrable_sq_intCast_sumOfDigitsMeasure t)]
  simp only [smul_eq_mul, toReal_sumOfDigitsMeasure_apply]

/-- At shift $t = 0$, the correlation measure is a Dirac mass at $0$, so the variance vanishes. -/
@[simp]
theorem sumOfDigitsVariance_zero : sumOfDigitsVariance 0 = 0 := by
  rw [sumOfDigitsVariance_eq_tsum]
  have h0 : (fun d : ℤ ↦ sumOfDigitsDensity 0 d * (d : ℝ) ^ 2) = fun _ ↦ 0 := by
    ext d
    rw [sumOfDigitsDensity_zero]
    split_ifs with h <;> simp [h]
  rw [h0, tsum_zero]

/-- Exact variance at shift $t = 1$: $\sigma^2(1) = 2$. -/
@[simp]
theorem sumOfDigitsVariance_one : sumOfDigitsVariance 1 = 2 := by
  rw [sumOfDigitsVariance_def, variance_intCast_sumOfDigitsMeasure_one]

/-- Doubling invariance of the variance: $\sigma^2(2t) = \sigma^2(t)$. -/
theorem sumOfDigitsVariance_two_mul (t : ℕ) :
    sumOfDigitsVariance (2 * t) = sumOfDigitsVariance t := by
  rw [sumOfDigitsVariance_def, sumOfDigitsVariance_def, sumOfDigitsMeasure_two_mul]

/-- Power-of-two invariance of the variance: $\sigma^2(2^k t) = \sigma^2(t)$. -/
theorem sumOfDigitsVariance_two_pow_mul (k t : ℕ) :
    sumOfDigitsVariance (2 ^ k * t) = sumOfDigitsVariance t := by
  rw [sumOfDigitsVariance_def, sumOfDigitsVariance_def, sumOfDigitsMeasure_two_pow_mul]

/-- Nonnegativity of `PaperLib.Nat.sumOfDigitsVariance`. -/
theorem sumOfDigitsVariance_nonneg (t : ℕ) : 0 ≤ sumOfDigitsVariance t := by
  rw [sumOfDigitsVariance_def]
  exact ProbabilityTheory.variance_nonneg _ _

private lemma summable_sumOfDigitsDensity_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {t : ℕ} {f : ℤ → E} (hf : Integrable f (sumOfDigitsMeasure t).toMeasure) :
    Summable (fun d : ℤ ↦ sumOfDigitsDensity t d • f d) := by
  have hmeas :
      Measure.sum (fun d : ℤ ↦ sumOfDigitsMeasure t d • Measure.dirac d) =
        (sumOfDigitsMeasure t).toMeasure := by
    refine (Measure.sum_smul_dirac (sumOfDigitsMeasure t).toMeasure).symm.trans ?_ |>.symm
    congr 1 with d
    rw [PMF.toMeasure_apply_singleton _ d (measurableSet_singleton d)]
  rw [← hmeas,
    integrable_sum_dirac_iff (fun d ↦ (sumOfDigitsMeasure t).apply_ne_top d)] at hf
  have hnorm : Summable (fun d : ℤ ↦ ‖sumOfDigitsDensity t d • f d‖) := by
    refine hf.congr fun d ↦ ?_
    rw [toReal_sumOfDigitsMeasure_apply, norm_smul,
      Real.norm_of_nonneg (sumOfDigitsDensity_nonneg t d)]
  exact hnorm.of_norm

private lemma hasSum_intCast_mul_density (t : ℕ) :
    HasSum (fun d : ℤ ↦ sumOfDigitsDensity t d * (d : ℝ)) 0 := by
  have hs : Summable (fun d : ℤ ↦ sumOfDigitsDensity t d * (d : ℝ)) := by
    simpa only [smul_eq_mul] using
      summable_sumOfDigitsDensity_mul (integrable_intCast_sumOfDigitsMeasure t)
  have hsum : ∑' d : ℤ, sumOfDigitsDensity t d * (d : ℝ) = 0 := by
    have h := integral_intCast_sumOfDigitsMeasure t
    rw [PMF.integral_eq_tsum _ _ (integrable_intCast_sumOfDigitsMeasure t)] at h
    simpa only [smul_eq_mul, toReal_sumOfDigitsMeasure_apply] using h
  rw [← hsum]
  exact hs.hasSum

private lemma hasSum_sq_intCast_mul_density (t : ℕ) :
    HasSum (fun d : ℤ ↦ sumOfDigitsDensity t d * (d : ℝ) ^ 2) (sumOfDigitsVariance t) := by
  have hs : Summable (fun d : ℤ ↦ sumOfDigitsDensity t d * (d : ℝ) ^ 2) := by
    simpa only [smul_eq_mul] using
      summable_sumOfDigitsDensity_mul (integrable_sq_intCast_sumOfDigitsMeasure t)
  rw [sumOfDigitsVariance_eq_tsum]
  exact hs.hasSum

/-- Odd-shift recurrence for `PaperLib.Nat.sumOfDigitsVariance`:
$\sigma^2(2t + 1) = \frac{1}{2}(\sigma^2(t) + \sigma^2(t + 1)) + 1$. -/
theorem sumOfDigitsVariance_two_mul_add_one (t : ℕ) :
    sumOfDigitsVariance (2 * t + 1) =
      (sumOfDigitsVariance t + sumOfDigitsVariance (t + 1)) / 2 + 1 := by
  have h1_shift :
      HasSum (fun d' : ℤ ↦ sumOfDigitsDensity t d' * ((d' : ℝ) + 1) ^ 2)
        (sumOfDigitsVariance t + 1) := by
    have hcomb := ((hasSum_sq_intCast_mul_density t).add
      ((hasSum_intCast_mul_density t).mul_left 2)).add (hasSum_sumOfDigitsDensity t)
    rw [mul_zero, add_zero] at hcomb
    exact hcomb.congr_fun fun d' ↦ by ring
  have h2_shift :
      HasSum (fun d' : ℤ ↦ sumOfDigitsDensity (t + 1) d' * ((d' : ℝ) - 1) ^ 2)
        (sumOfDigitsVariance (t + 1) + 1) := by
    have hcomb := ((hasSum_sq_intCast_mul_density (t + 1)).sub
      ((hasSum_intCast_mul_density (t + 1)).mul_left 2)).add (hasSum_sumOfDigitsDensity (t + 1))
    rw [mul_zero, sub_zero] at hcomb
    exact hcomb.congr_fun fun d' ↦ by ring
  have h1 :
      HasSum (fun d : ℤ ↦ sumOfDigitsDensity t (d - 1) * (d : ℝ) ^ 2)
        (sumOfDigitsVariance t + 1) :=
    (Equiv.addRight (1 : ℤ)).hasSum_iff.mp <| h1_shift.congr_fun fun d' ↦ by
      change sumOfDigitsDensity t ((d' + 1) - 1) * ((d' + 1 : ℤ) : ℝ) ^ 2 =
        sumOfDigitsDensity t d' * ((d' : ℝ) + 1) ^ 2
      rw [add_sub_cancel_right]
      push_cast
      rfl
  have h2 :
      HasSum (fun d : ℤ ↦ sumOfDigitsDensity (t + 1) (d + 1) * (d : ℝ) ^ 2)
        (sumOfDigitsVariance (t + 1) + 1) :=
    (Equiv.addRight (-1 : ℤ)).hasSum_iff.mp <| h2_shift.congr_fun fun d' ↦ by
      change sumOfDigitsDensity (t + 1) ((d' + -1) + 1) * ((d' + -1 : ℤ) : ℝ) ^ 2 =
        sumOfDigitsDensity (t + 1) d' * ((d' : ℝ) - 1) ^ 2
      rw [show (d' + -1 : ℤ) + 1 = d' by omega]
      push_cast
      ring
  have htot := (h1.add h2).div_const 2
  have htot' :
      HasSum (fun d : ℤ ↦ sumOfDigitsDensity (2 * t + 1) d * (d : ℝ) ^ 2)
        ((sumOfDigitsVariance t + sumOfDigitsVariance (t + 1)) / 2 + 1) := by
    rw [show (sumOfDigitsVariance t + 1 + (sumOfDigitsVariance (t + 1) + 1)) / 2 =
      (sumOfDigitsVariance t + sumOfDigitsVariance (t + 1)) / 2 + 1 by ring] at htot
    refine htot.congr_fun fun d ↦ ?_
    rw [sumOfDigitsDensity_two_mul_add_one]
    ring
  rw [sumOfDigitsVariance_eq_tsum, htot'.tsum_eq]

/-! ### Section 2: Analytic characteristic function -/

/-- Analytic characteristic function $\varphi_t(z)$ of `PaperLib.Nat.sumOfDigitsMeasure` on
$\mathbb{C}$, defined by strong recursion on $t \in \mathbb{N}$ via the dyadic recurrences. -/
noncomputable def sumOfDigitsCharFun : ℕ → ℂ → ℂ
  | 0, _ => 1
  | 1, z => Complex.exp (z * Complex.I) / (2 - Complex.exp (-z * Complex.I))
  | t + 2, z =>
      if (t + 2) % 2 = 0 then
        sumOfDigitsCharFun ((t + 2) / 2) z
      else
        (Complex.exp (z * Complex.I) * sumOfDigitsCharFun ((t + 2) / 2) z +
          Complex.exp (-z * Complex.I) * sumOfDigitsCharFun ((t + 2) / 2 + 1) z) / 2
termination_by t _ => t
decreasing_by all_goals omega

/-- On the open disk $B(0, 1/2) \subset \mathbb{C}$, the denominator $2 - e^{-iz}$ never vanishes
since $|e^{-iz}| = e^{\mathrm{Im}(z)} \le e^{|z|} < e^{1/2} < 2$. -/
lemma two_sub_exp_neg_mul_I_ne_zero {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    2 - Complex.exp (-z * Complex.I) ≠ 0 := by
  have hre : (-z * Complex.I).re = z.im := by simp
  have hnorm_lt : ‖Complex.exp (-z * Complex.I)‖ < 2 := by
    rw [Complex.norm_exp, hre]
    have him : z.im < 1 / 2 :=
      lt_of_le_of_lt ((le_abs_self z.im).trans (Complex.abs_im_le_norm z)) hz
    have hexp_lt : Real.exp z.im < Real.exp (1 / 2) := Real.exp_lt_exp.mpr him
    have hhalf_sq : Real.exp (1 / 2) * Real.exp (1 / 2) < 4 := by
      rw [← Real.exp_add]
      norm_num
      linarith [Real.exp_one_lt_d9]
    have hhalf_lt : Real.exp (1 / 2) < 2 := by
      nlinarith [Real.exp_pos (1 / 2)]
    exact hexp_lt.trans hhalf_lt
  intro hzero
  have heq : Complex.exp (-z * Complex.I) = 2 := by
    linear_combination -hzero
  rw [heq] at hnorm_lt
  norm_num at hnorm_lt

/-- On the real axis, $|e^{-i\theta}| = 1 < 2$, so $2 - e^{-i\theta} \neq 0$. -/
lemma two_sub_exp_neg_ofReal_mul_I_ne_zero (θ : ℝ) :
    2 - Complex.exp (-(θ : ℂ) * Complex.I) ≠ 0 := by
  have hnorm : ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  intro hzero
  have heq : Complex.exp (-(θ : ℂ) * Complex.I) = 2 := by
    linear_combination -hzero
  rw [heq] at hnorm
  norm_num at hnorm

/-- Base value $\varphi_0(z) = 1$. -/
@[simp]
theorem sumOfDigitsCharFun_zero (z : ℂ) : sumOfDigitsCharFun 0 z = 1 := by
  rw [sumOfDigitsCharFun]

/-- Base value $\varphi_1(z) = e^{iz} / (2 - e^{-iz})$. -/
theorem sumOfDigitsCharFun_one (z : ℂ) :
    sumOfDigitsCharFun 1 z =
      Complex.exp (z * Complex.I) / (2 - Complex.exp (-z * Complex.I)) := by
  rw [sumOfDigitsCharFun]

/-- Doubling invariance $\varphi_{2t}(z) = \varphi_t(z)$. -/
theorem sumOfDigitsCharFun_two_mul (t : ℕ) (z : ℂ) :
    sumOfDigitsCharFun (2 * t) z = sumOfDigitsCharFun t z := by
  rcases t with _ | t
  · simp
  · change sumOfDigitsCharFun (2 * t + 2) z = sumOfDigitsCharFun (t + 1) z
    rw [sumOfDigitsCharFun]
    have hdiv : (2 * t + 2) / 2 = t + 1 := by omega
    split_ifs with h
    · rw [hdiv]
    · omega

/-- Power-of-two invariance $\varphi_{2^k t}(z) = \varphi_t(z)$. -/
theorem sumOfDigitsCharFun_two_pow_mul (k t : ℕ) (z : ℂ) :
    sumOfDigitsCharFun (2 ^ k * t) z = sumOfDigitsCharFun t z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, sumOfDigitsCharFun_two_mul, ih]

/-- Universal odd-shift recurrence for `PaperLib.Nat.sumOfDigitsCharFun` away from the poles
$2 - e^{-iz} = 0$:
$\varphi_{2t + 1}(z) = \frac{1}{2}(e^{iz}\varphi_t(z) + e^{-iz}\varphi_{t + 1}(z))$. -/
theorem sumOfDigitsCharFun_two_mul_add_one {z : ℂ} (hz : 2 - Complex.exp (-z * Complex.I) ≠ 0)
    (t : ℕ) :
    sumOfDigitsCharFun (2 * t + 1) z =
      (Complex.exp (z * Complex.I) * sumOfDigitsCharFun t z +
        Complex.exp (-z * Complex.I) * sumOfDigitsCharFun (t + 1) z) / 2 := by
  rcases t with _ | t
  · simp only [mul_zero, zero_add, sumOfDigitsCharFun_zero, sumOfDigitsCharFun_one]
    rw [neg_mul] at hz ⊢
    field_simp [hz]
    ring
  · change sumOfDigitsCharFun (2 * t + 1 + 2) z = _
    rw [sumOfDigitsCharFun]
    have hdiv : (2 * t + 1 + 2) / 2 = t + 1 := by omega
    split_ifs with h
    · omega
    · rw [hdiv]

/-! ### Section 3: Agreement with `MeasureTheory.charFun` -/

private lemma hasSum_sumOfDigitsDensity_one_mul_exp (θ : ℝ) :
    HasSum
      (fun d : ℤ ↦ (sumOfDigitsDensity 1 d : ℂ) * Complex.exp ((d : ℂ) * (θ : ℂ) * Complex.I))
      (sumOfDigitsCharFun 1 (θ : ℂ)) := by
  let r : ℂ := (1 / 2 : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)
  have hr_norm : ‖r‖ < 1 := by
    have hexp : ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    rw [norm_mul, hexp, mul_one]
    norm_num
  have hgeom : HasSum (fun n : ℕ ↦ r ^ n) (1 - r)⁻¹ :=
    hasSum_geometric_of_norm_lt_one hr_norm
  have hscaled := hgeom.mul_left ((1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hsum_eq :
      (1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * (1 - r)⁻¹ =
        sumOfDigitsCharFun 1 (θ : ℂ) := by
    rw [sumOfDigitsCharFun_one]
    have hne : 2 - Complex.exp (-(θ : ℂ) * Complex.I) ≠ 0 :=
      two_sub_exp_neg_ofReal_mul_I_ne_zero θ
    have h1r : 1 - r ≠ 0 := by
      intro h0
      apply hne
      have h2 : 2 * (1 - r) = 0 := by rw [h0, mul_zero]
      dsimp only [r] at h2
      linear_combination h2
    dsimp only [r] at h1r ⊢
    field_simp [hne, h1r]
  rw [hsum_eq] at hscaled
  let f : ℕ → ℤ := fun n ↦ 1 - (n : ℤ)
  have hf_inj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    omega
  refine (hf_inj.hasSum_iff (fun d hd ↦ ?_)).mp ?_
  · have hgt : ¬ d ≤ 1 := by
      intro hle
      apply hd
      refine ⟨(1 - d).toNat, ?_⟩
      dsimp only [f]
      omega
    rw [sumOfDigitsDensity_one]
    simp [hgt]
  · refine hscaled.congr_fun fun n ↦ ?_
    change (sumOfDigitsDensity 1 (1 - (n : ℤ)) : ℂ) *
        Complex.exp (((1 - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
      (1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * r ^ n
    have hdens : sumOfDigitsDensity 1 (1 - (n : ℤ)) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
      rw [sumOfDigitsDensity_one]
      split_ifs with hle
      · rw [show (1 - (n : ℤ)) - 2 = -((n + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
          pow_add, pow_one, mul_inv, one_div, inv_pow]
        ring
      · omega
    rw [hdens]
    push_cast
    dsimp only [r]
    rw [mul_pow, ← Complex.exp_nat_mul]
    have hexp_mul :
        Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((n : ℂ) * (-(θ : ℂ) * Complex.I)) =
          Complex.exp ((1 - (n : ℂ)) * (θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    calc
      (1 / 2 : ℂ) * (1 / 2 : ℂ) ^ n *
          Complex.exp ((1 - (n : ℂ)) * (θ : ℂ) * Complex.I)
        = (1 / 2 : ℂ) * (1 / 2 : ℂ) ^ n *
            (Complex.exp ((θ : ℂ) * Complex.I) *
              Complex.exp ((n : ℂ) * (-(θ : ℂ) * Complex.I))) := by rw [hexp_mul]
      _ = (1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
            ((1 / 2 : ℂ) ^ n * Complex.exp ((n : ℂ) * (-(θ : ℂ) * Complex.I))) := by ring

/-- Series identity linking `PaperLib.Nat.sumOfDigitsDensity` to
`PaperLib.Nat.sumOfDigitsCharFun` on the real line:
$\sum_{d \in \mathbb{Z}} \gamma_t(d) e^{i d \theta} = \varphi_t(\theta)$. -/
theorem hasSum_sumOfDigitsDensity_mul_exp (t : ℕ) (θ : ℝ) :
    HasSum
      (fun d : ℤ ↦ (sumOfDigitsDensity t d : ℂ) * Complex.exp ((d : ℂ) * (θ : ℂ) * Complex.I))
      (sumOfDigitsCharFun t (θ : ℂ)) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _ | _ | k
    · rw [sumOfDigitsCharFun_zero]
      refine (hasSum_ite_eq (0 : ℤ) (1 : ℂ)).congr_fun fun d ↦ ?_
      rw [sumOfDigitsDensity_zero]
      split_ifs with h <;> simp [h]
    · exact hasSum_sumOfDigitsDensity_one_mul_exp θ
    · rcases Nat.even_or_odd' (k + 2) with ⟨u, hu | hu⟩
      · rw [hu, sumOfDigitsCharFun_two_mul]
        simpa only [sumOfDigitsDensity_two_mul] using ih u (by omega)
      · rw [hu, sumOfDigitsCharFun_two_mul_add_one (two_sub_exp_neg_ofReal_mul_I_ne_zero θ) u]
        have h1_mul := (ih u (by omega)).mul_left (Complex.exp ((θ : ℂ) * Complex.I))
        have h2_mul := (ih (u + 1) (by omega)).mul_left (Complex.exp (-(θ : ℂ) * Complex.I))
        have h1 :
            HasSum
              (fun d : ℤ ↦
                (sumOfDigitsDensity u (d - 1) : ℂ) *
                  Complex.exp ((d : ℂ) * (θ : ℂ) * Complex.I))
              (Complex.exp ((θ : ℂ) * Complex.I) * sumOfDigitsCharFun u (θ : ℂ)) :=
          (Equiv.addRight (1 : ℤ)).hasSum_iff.mp <| h1_mul.congr_fun fun d' ↦ by
            change (sumOfDigitsDensity u ((d' + 1) - 1) : ℂ) *
                Complex.exp (((d' + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
              Complex.exp ((θ : ℂ) * Complex.I) *
                ((sumOfDigitsDensity u d' : ℂ) * Complex.exp ((d' : ℂ) * (θ : ℂ) * Complex.I))
            rw [add_sub_cancel_right]
            push_cast
            rw [show ((d' : ℂ) + 1) * (θ : ℂ) * Complex.I =
              (θ : ℂ) * Complex.I + (d' : ℂ) * (θ : ℂ) * Complex.I by ring, Complex.exp_add]
            ring
        have h2 :
            HasSum
              (fun d : ℤ ↦
                (sumOfDigitsDensity (u + 1) (d + 1) : ℂ) *
                  Complex.exp ((d : ℂ) * (θ : ℂ) * Complex.I))
              (Complex.exp (-(θ : ℂ) * Complex.I) * sumOfDigitsCharFun (u + 1) (θ : ℂ)) :=
          (Equiv.addRight (-1 : ℤ)).hasSum_iff.mp <| h2_mul.congr_fun fun d' ↦ by
            change (sumOfDigitsDensity (u + 1) ((d' + -1) + 1) : ℂ) *
                Complex.exp (((d' + -1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
              Complex.exp (-(θ : ℂ) * Complex.I) *
                ((sumOfDigitsDensity (u + 1) d' : ℂ) *
                  Complex.exp ((d' : ℂ) * (θ : ℂ) * Complex.I))
            rw [show (d' + -1 : ℤ) + 1 = d' by omega]
            push_cast
            rw [show ((d' : ℂ) + -1) * (θ : ℂ) * Complex.I =
              -(θ : ℂ) * Complex.I + (d' : ℂ) * (θ : ℂ) * Complex.I by ring, Complex.exp_add]
            ring
        refine ((h1.add h2).div_const 2).congr_fun fun d ↦ ?_
        rw [sumOfDigitsDensity_two_mul_add_one]
        push_cast
        ring

/-- Agreement between `MeasureTheory.charFun` of the pushed-forward correlation measure
`PaperLib.Nat.sumOfDigitsMeasure` on $\mathbb{R}$ and `PaperLib.Nat.sumOfDigitsCharFun`. -/
theorem charFun_map_intCast_sumOfDigitsMeasure (t : ℕ) (θ : ℝ) :
    MeasureTheory.charFun ((sumOfDigitsMeasure t).toMeasure.map (fun d : ℤ ↦ (d : ℝ))) θ =
      sumOfDigitsCharFun t (θ : ℂ) := by
  rw [MeasureTheory.charFun_apply_real]
  have hmeas_int : Measurable (fun d : ℤ ↦ (d : ℝ)) := measurable_from_top
  have hcont : Continuous (fun x : ℝ ↦ Complex.exp ((θ : ℂ) * (x : ℂ) * Complex.I)) := by
    fun_prop
  rw [MeasureTheory.integral_map hmeas_int.aemeasurable hcont.aestronglyMeasurable]
  have hint :
      Integrable (fun d : ℤ ↦ Complex.exp ((θ : ℂ) * ((d : ℝ) : ℂ) * Complex.I))
        (sumOfDigitsMeasure t).toMeasure := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable measurable_from_top) 1
      (Filter.Eventually.of_forall fun d ↦ ?_)
    rw [Complex.norm_exp]
    simp
  rw [PMF.integral_eq_tsum _ _ hint]
  simp only [Complex.real_smul, toReal_sumOfDigitsMeasure_apply]
  have hfun :
      (fun d : ℤ ↦ (sumOfDigitsDensity t d : ℂ) *
        Complex.exp ((θ : ℂ) * ((d : ℝ) : ℂ) * Complex.I)) =
      (fun d : ℤ ↦ (sumOfDigitsDensity t d : ℂ) *
        Complex.exp ((d : ℂ) * (θ : ℂ) * Complex.I)) := by
    ext d
    congr 2
    push_cast
    ring
  rw [hfun]
  exact (hasSum_sumOfDigitsDensity_mul_exp t θ).tsum_eq

/-- Agreement between `MeasureTheory.charFun` of the rescaled correlation measure
$d \mapsto d / s$ and `PaperLib.Nat.sumOfDigitsCharFun` evaluated at $\theta / s$. -/
theorem charFun_map_intCast_div_sumOfDigitsMeasure (t : ℕ) (s θ : ℝ) :
    MeasureTheory.charFun ((sumOfDigitsMeasure t).toMeasure.map (fun d : ℤ ↦ (d : ℝ) / s)) θ =
      sumOfDigitsCharFun t ((θ / s : ℝ) : ℂ) := by
  rw [← charFun_map_intCast_sumOfDigitsMeasure t (θ / s)]
  rw [MeasureTheory.charFun_apply_real, MeasureTheory.charFun_apply_real]
  have hmeas1 : Measurable (fun d : ℤ ↦ (d : ℝ) / s) := measurable_from_top
  have hmeas2 : Measurable (fun d : ℤ ↦ (d : ℝ)) := measurable_from_top
  have hcont1 : Continuous (fun x : ℝ ↦ Complex.exp ((θ : ℂ) * (x : ℂ) * Complex.I)) := by
    fun_prop
  have hcont2 :
      Continuous (fun x : ℝ ↦ Complex.exp (((θ / s : ℝ) : ℂ) * (x : ℂ) * Complex.I)) := by
    fun_prop
  rw [MeasureTheory.integral_map hmeas1.aemeasurable hcont1.aestronglyMeasurable,
    MeasureTheory.integral_map hmeas2.aemeasurable hcont2.aestronglyMeasurable]
  congr 1 with d
  congr 2
  push_cast
  ring

/-! ### Section 4: Holomorphicity and derivatives at `0` -/

/-- Holomorphicity of `PaperLib.Nat.sumOfDigitsCharFun` on the open disk
$B(0, 1/2) \subset \mathbb{C}$. -/
@[fun_prop]
theorem differentiableOn_sumOfDigitsCharFun (t : ℕ) :
    DifferentiableOn ℂ (sumOfDigitsCharFun t) (Metric.ball 0 (1 / 2)) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _ | _ | k
    · have h0 : sumOfDigitsCharFun 0 = fun _ ↦ 1 := by
        ext z; exact sumOfDigitsCharFun_zero z
      rw [h0]
      exact differentiableOn_const 1
    · have h1 :
          sumOfDigitsCharFun 1 =
            fun z ↦ Complex.exp (z * Complex.I) / (2 - Complex.exp (-z * Complex.I)) := by
        ext z; exact sumOfDigitsCharFun_one z
      rw [h1]
      refine DifferentiableOn.div ?_ ?_ (fun z hz ↦
        two_sub_exp_neg_mul_I_ne_zero (mem_ball_zero_iff.mp hz))
      · exact ((differentiableOn_id.mul_const Complex.I).cexp)
      · exact (differentiableOn_const 2).sub ((differentiableOn_id.neg.mul_const Complex.I).cexp)
    · rcases Nat.even_or_odd' (k + 2) with ⟨u, hu | hu⟩
      · rw [hu]
        have h2u : sumOfDigitsCharFun (2 * u) = sumOfDigitsCharFun u := by
          ext z; exact sumOfDigitsCharFun_two_mul u z
        rw [h2u]
        exact ih u (by omega)
      · rw [hu]
        have hdiff_rhs :
            DifferentiableOn ℂ
              (fun z ↦
                (Complex.exp (z * Complex.I) * sumOfDigitsCharFun u z +
                  Complex.exp (-z * Complex.I) * sumOfDigitsCharFun (u + 1) z) / 2)
              (Metric.ball 0 (1 / 2)) := by
          refine (((differentiableOn_id.mul_const Complex.I).cexp.mul (ih u (by omega))).add
            ((differentiableOn_id.neg.mul_const Complex.I).cexp.mul
              (ih (u + 1) (by omega)))).div_const 2
        refine hdiff_rhs.congr fun z hz ↦ ?_
        exact sumOfDigitsCharFun_two_mul_add_one
          (two_sub_exp_neg_mul_I_ne_zero (mem_ball_zero_iff.mp hz)) u

/-- Normalization at the origin: $\varphi_t(0) = 1$ for every $t \in \mathbb{N}$. -/
@[simp]
theorem sumOfDigitsCharFun_eval_zero (t : ℕ) : sumOfDigitsCharFun t 0 = 1 := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _ | _ | k
    · exact sumOfDigitsCharFun_zero 0
    · rw [sumOfDigitsCharFun_one]
      norm_num
    · rcases Nat.even_or_odd' (k + 2) with ⟨u, hu | hu⟩
      · rw [hu, sumOfDigitsCharFun_two_mul]
        exact ih u (by omega)
      · rw [hu, sumOfDigitsCharFun_two_mul_add_one (by norm_num) u,
          ih u (by omega), ih (u + 1) (by omega)]
        norm_num

private lemma hasDerivAt_exp_mul_I (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ Complex.exp (w * Complex.I))
      (Complex.I * Complex.exp (z * Complex.I)) z := by
  simpa [mul_comm] using ((hasDerivAt_id z).mul_const Complex.I).cexp

private lemma hasDerivAt_exp_neg_mul_I (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ Complex.exp (-w * Complex.I))
      (-Complex.I * Complex.exp (-z * Complex.I)) z := by
  have hlin : HasDerivAt (fun w : ℂ ↦ -w * Complex.I) (-Complex.I) z := by
    simpa using (hasDerivAt_id z).neg.mul_const Complex.I
  simpa [mul_comm] using hlin.cexp

private lemma hasDerivAt_sumOfDigitsCharFun_one (z : ℂ) (hz : ‖z‖ < 1 / 2) :
    HasDerivAt (sumOfDigitsCharFun 1)
      (2 * Complex.I * (Complex.exp (z * Complex.I) - 1) /
        (2 - Complex.exp (-z * Complex.I)) ^ 2) z := by
  have h1 : sumOfDigitsCharFun 1 =
      fun w ↦ Complex.exp (w * Complex.I) / (2 - Complex.exp (-w * Complex.I)) := by
    ext w; exact sumOfDigitsCharFun_one w
  rw [h1]
  have hden : HasDerivAt (fun w : ℂ ↦ 2 - Complex.exp (-w * Complex.I))
      (Complex.I * Complex.exp (-z * Complex.I)) z := by
    have h := (hasDerivAt_const z (2 : ℂ)).sub (hasDerivAt_exp_neg_mul_I z)
    convert h using 1
    ring
  have hdiv := (hasDerivAt_exp_mul_I z).div hden (two_sub_exp_neg_mul_I_ne_zero hz)
  have hexp_prod : Complex.exp (z * Complex.I) * Complex.exp (-z * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    simp
  convert hdiv using 1
  have hnum :
      Complex.I * Complex.exp (z * Complex.I) * (2 - Complex.exp (-z * Complex.I)) -
        Complex.exp (z * Complex.I) * (Complex.I * Complex.exp (-z * Complex.I)) =
      2 * Complex.I * (Complex.exp (z * Complex.I) - 1) := by
    linear_combination -2 * Complex.I * hexp_prod
  rw [hnum]

private lemma hasDerivAt_deriv_sumOfDigitsCharFun_one_zero :
    HasDerivAt (deriv (sumOfDigitsCharFun 1)) (-2 : ℂ) 0 := by
  have heq :
      deriv (sumOfDigitsCharFun 1) =ᶠ[𝓝 (0 : ℂ)]
        fun z ↦ 2 * Complex.I * (Complex.exp (z * Complex.I) - 1) /
          (2 - Complex.exp (-z * Complex.I)) ^ 2 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))] with z hz
    exact (hasDerivAt_sumOfDigitsCharFun_one z (mem_ball_zero_iff.mp hz)).deriv
  have hnum :
      HasDerivAt (fun z : ℂ ↦ 2 * Complex.I * (Complex.exp (z * Complex.I) - 1)) (-2 : ℂ) 0 := by
    have h := ((hasDerivAt_exp_mul_I 0).sub_const 1).const_mul (2 * Complex.I)
    refine h.congr_deriv ?_
    simp [mul_assoc]
  have hden :
      HasDerivAt (fun z : ℂ ↦ (2 - Complex.exp (-z * Complex.I)) ^ 2) (2 * Complex.I) 0 := by
    have hbase :
        HasDerivAt (fun z : ℂ ↦ 2 - Complex.exp (-z * Complex.I)) Complex.I 0 := by
      have h := (hasDerivAt_const (0 : ℂ) (2 : ℂ)).sub (hasDerivAt_exp_neg_mul_I 0)
      refine h.congr_deriv ?_
      simp
    have hpow := hbase.pow 2
    refine hpow.congr_deriv ?_
    norm_num
  have hdiv := hnum.div hden (by norm_num)
  refine (hdiv.congr_of_eventuallyEq heq).congr_deriv ?_
  norm_num

private lemma hasDerivAt_and_second_deriv_zero (t : ℕ) :
    HasDerivAt (sumOfDigitsCharFun t) 0 0 ∧
      HasDerivAt (deriv (sumOfDigitsCharFun t)) (-(sumOfDigitsVariance t : ℂ)) 0 := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _ | _ | k
    · have h0 : sumOfDigitsCharFun 0 = fun _ ↦ 1 := by
        ext z; exact sumOfDigitsCharFun_zero z
      have hd0 : deriv (sumOfDigitsCharFun 0) = fun _ ↦ 0 := by
        ext z; rw [h0, deriv_const]
      refine ⟨?_, ?_⟩
      · rw [h0]; exact hasDerivAt_const 0 1
      · rw [hd0, sumOfDigitsVariance_zero]
        simpa using hasDerivAt_const (0 : ℂ) (0 : ℂ)
    · refine ⟨?_, ?_⟩
      · have h := hasDerivAt_sumOfDigitsCharFun_one 0 (by norm_num)
        simpa using h
      · rw [sumOfDigitsVariance_one]
        simpa using hasDerivAt_deriv_sumOfDigitsCharFun_one_zero
    · rcases Nat.even_or_odd' (k + 2) with ⟨u, hu | hu⟩
      · rw [hu]
        have h2u : sumOfDigitsCharFun (2 * u) = sumOfDigitsCharFun u := by
          ext z; exact sumOfDigitsCharFun_two_mul u z
        rw [h2u, sumOfDigitsVariance_two_mul]
        exact ih u (by omega)
      · rw [hu]
        obtain ⟨h1u, h2u⟩ := ih u (by omega)
        obtain ⟨h1u1, h2u1⟩ := ih (u + 1) (by omega)
        have hball : Metric.ball (0 : ℂ) (1 / 2) ∈ 𝓝 (0 : ℂ) :=
          Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
        have hderiv_on_ball :
            ∀ z ∈ Metric.ball (0 : ℂ) (1 / 2),
              HasDerivAt (sumOfDigitsCharFun (2 * u + 1))
                (((Complex.I * Complex.exp (z * Complex.I) * sumOfDigitsCharFun u z +
                    Complex.exp (z * Complex.I) * deriv (sumOfDigitsCharFun u) z) +
                  (-Complex.I * Complex.exp (-z * Complex.I) * sumOfDigitsCharFun (u + 1) z +
                    Complex.exp (-z * Complex.I) * deriv (sumOfDigitsCharFun (u + 1)) z)) / 2)
                z := by
          intro z hz
          have hfu : HasDerivAt (sumOfDigitsCharFun u) (deriv (sumOfDigitsCharFun u) z) z :=
            ((differentiableOn_sumOfDigitsCharFun u).differentiableAt
              (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
          have hfu1 :
              HasDerivAt (sumOfDigitsCharFun (u + 1)) (deriv (sumOfDigitsCharFun (u + 1)) z) z :=
            ((differentiableOn_sumOfDigitsCharFun (u + 1)).differentiableAt
              (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
          have hrhs :
              HasDerivAt
                (fun w ↦
                  (Complex.exp (w * Complex.I) * sumOfDigitsCharFun u w +
                    Complex.exp (-w * Complex.I) * sumOfDigitsCharFun (u + 1) w) / 2)
                (((Complex.I * Complex.exp (z * Complex.I) * sumOfDigitsCharFun u z +
                    Complex.exp (z * Complex.I) * deriv (sumOfDigitsCharFun u) z) +
                  (-Complex.I * Complex.exp (-z * Complex.I) * sumOfDigitsCharFun (u + 1) z +
                    Complex.exp (-z * Complex.I) * deriv (sumOfDigitsCharFun (u + 1)) z)) / 2)
                z :=
            (((hasDerivAt_exp_mul_I z).mul hfu).add
              ((hasDerivAt_exp_neg_mul_I z).mul hfu1)).div_const 2
          have heq_z :
              sumOfDigitsCharFun (2 * u + 1) =ᶠ[𝓝 z]
                fun w ↦
                  (Complex.exp (w * Complex.I) * sumOfDigitsCharFun u w +
                    Complex.exp (-w * Complex.I) * sumOfDigitsCharFun (u + 1) w) / 2 := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
            exact sumOfDigitsCharFun_two_mul_add_one
              (two_sub_exp_neg_mul_I_ne_zero (mem_ball_zero_iff.mp hw)) u
          exact hrhs.congr_of_eventuallyEq heq_z
        have hfirst : HasDerivAt (sumOfDigitsCharFun (2 * u + 1)) 0 0 := by
          have h0 := hderiv_on_ball 0 (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
          refine h0.congr_deriv ?_
          rw [h1u.deriv, h1u1.deriv, sumOfDigitsCharFun_eval_zero, sumOfDigitsCharFun_eval_zero]
          simp
        have heq_d :
            deriv (sumOfDigitsCharFun (2 * u + 1)) =ᶠ[𝓝 (0 : ℂ)]
              fun z ↦
                ((Complex.I * Complex.exp (z * Complex.I) * sumOfDigitsCharFun u z +
                    Complex.exp (z * Complex.I) * deriv (sumOfDigitsCharFun u) z) +
                  (-Complex.I * Complex.exp (-z * Complex.I) * sumOfDigitsCharFun (u + 1) z +
                    Complex.exp (-z * Complex.I) * deriv (sumOfDigitsCharFun (u + 1)) z)) / 2 := by
          filter_upwards [hball] with z hz
          exact (hderiv_on_ball z hz).deriv
        have hterm1 :
            HasDerivAt (fun z ↦ Complex.I * Complex.exp (z * Complex.I) * sumOfDigitsCharFun u z)
              (-1 : ℂ) 0 := by
          have h := (((hasDerivAt_exp_mul_I 0).const_mul Complex.I).mul h1u)
          refine h.congr_deriv ?_
          rw [sumOfDigitsCharFun_eval_zero]
          simp
        have hterm2 :
            HasDerivAt (fun z ↦ Complex.exp (z * Complex.I) * deriv (sumOfDigitsCharFun u) z)
              (-(sumOfDigitsVariance u : ℂ)) 0 := by
          have h := (hasDerivAt_exp_mul_I 0).mul h2u
          refine h.congr_deriv ?_
          rw [h1u.deriv]
          simp
        have hterm3 :
            HasDerivAt
              (fun z ↦ -Complex.I * Complex.exp (-z * Complex.I) * sumOfDigitsCharFun (u + 1) z)
              (-1 : ℂ) 0 := by
          have h := (((hasDerivAt_exp_neg_mul_I 0).const_mul (-Complex.I)).mul h1u1)
          refine h.congr_deriv ?_
          rw [sumOfDigitsCharFun_eval_zero]
          simp
        have hterm4 :
            HasDerivAt
              (fun z ↦ Complex.exp (-z * Complex.I) * deriv (sumOfDigitsCharFun (u + 1)) z)
              (-(sumOfDigitsVariance (u + 1) : ℂ)) 0 := by
          have h := (hasDerivAt_exp_neg_mul_I 0).mul h2u1
          refine h.congr_deriv ?_
          rw [h1u1.deriv]
          simp
        have hsecond :
            HasDerivAt (deriv (sumOfDigitsCharFun (2 * u + 1)))
              (-(sumOfDigitsVariance (2 * u + 1) : ℂ)) 0 := by
          have hcomb := ((hterm1.add hterm2).add (hterm3.add hterm4)).div_const 2
          refine (hcomb.congr_of_eventuallyEq heq_d).congr_deriv ?_
          rw [sumOfDigitsVariance_two_mul_add_one]
          push_cast
          ring
        exact ⟨hfirst, hsecond⟩

/-- Vanishing first derivative at the origin: $\varphi_t'(0) = 0$ for every $t \in \mathbb{N}$. -/
theorem deriv_sumOfDigitsCharFun_zero (t : ℕ) : deriv (sumOfDigitsCharFun t) 0 = 0 :=
  (hasDerivAt_and_second_deriv_zero t).1.deriv

/-- Second derivative at the origin: $\varphi_t''(0) = -\sigma^2(t)$ for every
$t \in \mathbb{N}$. -/
theorem iteratedDeriv_two_sumOfDigitsCharFun_zero (t : ℕ) :
    iteratedDeriv 2 (sumOfDigitsCharFun t) 0 = -(sumOfDigitsVariance t : ℂ) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_and_second_deriv_zero t).2.deriv

end PaperLib.Nat

end
