module

public import PaperLib.Analysis.SpecialFunctions.LogCosine
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# One-Dimensional Gaussian Moments and Perturbed Laplace Saddle-Window Bounds

Building on the Gaussian integrability, moment, and tail bounds in
`PaperLib.Analysis.SpecialFunctions.LogCosine`, this module packages normalized even Gaussian
moments, truncated exponential polynomial approximations, and perturbed Gaussian window expansion
bounds over both `ℝ` and `ℂ` for saddle-point asymptotics of Mellin/theta moments and modular
Fourier coefficients.

## Main Definitions

* `Real.gaussianEvenMoment`: normalized even standard-Gaussian moments
  `gaussianEvenMoment k = (2 * k)! / (2 ^ k * k!)` (`= (2k - 1)!!` for `k ≥ 1`, `1` at `k = 0`),
  written without natural-number subtraction.
* `Real.gaussianAbsMoment`: absolute standard-Gaussian moments
  `∫ v : ℝ, |v| ^ m * exp (-(v ^ 2 / 2))`.
* `Real.gaussianTailConst`: quarter-variance Gaussian tail majorants
  `∫ v : ℝ, |v| ^ m * exp (-(v^2 / 4))`.
* `Polynomial.truncExpPoly`: truncated exponential composition polynomial
  `∑ m ∈ Finset.range (N + 1), C ((m! : 𝕜)⁻¹) * P ^ m`.

## Main Results

* `Real.integral_pow_two_mul_exp_neg_half_sq`:
  `∫ v : ℝ, v ^ (2 * k) * exp (-(v ^ 2 / 2)) = √(2 * π) * gaussianEvenMoment k`.
* `Real.abs_intervalIntegral_poly_eval_mul_exp_neg_half_sq_sub_le` and
  `Complex.norm_intervalIntegral_poly_eval_mul_exp_neg_half_sq_sub_le`:
  explicit error bounds comparing `∫ u in (-η)..η, P.eval u * exp (-(C * u ^ 2 / 2))` against the
  even-index Gaussian asymptotic sum `√(2 * π / C) * ∑ i ∈ range (K + 1),
  gaussianEvenMoment i * (P.coeff (2 * i) / C ^ i)` when `P.natDegree ≤ 2 * K + 1`.
* `Complex.norm_exp_add_sub_eval_truncExpPoly_le` and
  `Real.abs_exp_add_sub_eval_truncExpPoly_le`:
  quantitative remainder bounds for `exp (P.eval u + r) - (truncExpPoly N P).eval u` whenever
  `‖P.eval u‖ ≤ 1` and `‖r‖ ≤ 1`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Polynomial Nat

/-! ### 1. Standard Gaussian Even/Odd Moments and Quarter-Variance Tail Majorants -/

namespace Real

/-- Normalized even moment `(2 * k)! / (2 ^ k * k!)` of the standard Gaussian density
`(2π)^{-1/2} exp(-v^2 / 2)`, written uniformly without `ℕ` subtraction (`1, 1, 3, 15, ...`). -/
noncomputable def gaussianEvenMoment (k : ℕ) : ℝ :=
  ((2 * k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ))

/-- Definitional formula for `Real.gaussianEvenMoment`. -/
theorem gaussianEvenMoment_def (k : ℕ) :
    gaussianEvenMoment k = ((2 * k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ)) :=
  rfl

/-- At `k = 0`, `gaussianEvenMoment 0 = 1`. -/
@[simp]
theorem gaussianEvenMoment_zero : gaussianEvenMoment 0 = 1 := by
  simp [gaussianEvenMoment_def]

/-- Recurrence `gaussianEvenMoment (k + 1) = (2 * k + 1) * gaussianEvenMoment k`. -/
theorem gaussianEvenMoment_succ (k : ℕ) :
    gaussianEvenMoment (k + 1) = (2 * (k : ℝ) + 1) * gaussianEvenMoment k := by
  rw [gaussianEvenMoment_def, gaussianEvenMoment_def,
    show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
    Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2_ne : ((2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k two_ne_zero
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  push_cast
  field_simp [hk_ne, h2_ne, hk1_ne]
  ring

/-- Explicit values `gaussianEvenMoment 1 = 1`, `gaussianEvenMoment 2 = 3`,
`gaussianEvenMoment 3 = 15`. -/
theorem gaussianEvenMoment_one : gaussianEvenMoment 1 = 1 := by
  rw [gaussianEvenMoment_succ 0, gaussianEvenMoment_zero]; norm_num

/-- Explicit value `gaussianEvenMoment 2 = 3`. -/
theorem gaussianEvenMoment_two : gaussianEvenMoment 2 = 3 := by
  rw [gaussianEvenMoment_succ 1, gaussianEvenMoment_one]; norm_num

/-- Explicit value `gaussianEvenMoment 3 = 15`. -/
theorem gaussianEvenMoment_three : gaussianEvenMoment 3 = 15 := by
  rw [gaussianEvenMoment_succ 2, gaussianEvenMoment_two]; norm_num

/-- Positivity of `gaussianEvenMoment k` for every `k : ℕ`. -/
theorem gaussianEvenMoment_pos (k : ℕ) : 0 < gaussianEvenMoment k := by
  rw [gaussianEvenMoment_def]
  positivity

/-- Even standard-Gaussian moment formula in terms of `Real.gaussianEvenMoment`:
`∫ v : ℝ, v ^ (2 * k) * exp (-(v ^ 2 / 2)) = √(2 * π) * gaussianEvenMoment k`. -/
theorem integral_pow_two_mul_exp_neg_half_sq (k : ℕ) :
    (∫ v : ℝ, v ^ (2 * k) * Real.exp (-(v ^ 2 / 2))) =
      Real.sqrt (2 * Real.pi) * gaussianEvenMoment k := by
  rw [Real.integral_even_pow_mul_exp_neg_sq_div_two k, gaussianEvenMoment_def, mul_div_assoc]

/-- Absolute standard-Gaussian moment `∫ v : ℝ, |v| ^ m * exp (-(v ^ 2 / 2))`. -/
noncomputable def gaussianAbsMoment (m : ℕ) : ℝ :=
  ∫ v : ℝ, |v| ^ m * Real.exp (-(v ^ 2 / 2))

/-- Definitional formula for `Real.gaussianAbsMoment`. -/
theorem gaussianAbsMoment_def (m : ℕ) :
    gaussianAbsMoment m = ∫ v : ℝ, |v| ^ m * Real.exp (-(v ^ 2 / 2)) :=
  rfl

/-- Nonnegativity of `Real.gaussianAbsMoment m`. -/
theorem gaussianAbsMoment_nonneg (m : ℕ) : 0 ≤ gaussianAbsMoment m :=
  integral_nonneg fun v ↦ mul_nonneg (pow_nonneg (abs_nonneg v) m) (Real.exp_pos _).le

/-- Quarter-variance Gaussian tail majorant constant `∫ v : ℝ, |v| ^ m * exp (-(v ^ 2 / 4))`. -/
noncomputable def gaussianTailConst (m : ℕ) : ℝ :=
  ∫ v : ℝ, |v| ^ m * Real.exp (-(v ^ 2 / 4))

/-- Definitional formula for `Real.gaussianTailConst`. -/
theorem gaussianTailConst_def (m : ℕ) :
    gaussianTailConst m = ∫ v : ℝ, |v| ^ m * Real.exp (-(v ^ 2 / 4)) :=
  rfl

/-- Nonnegativity of `Real.gaussianTailConst m`. -/
theorem gaussianTailConst_nonneg (m : ℕ) : 0 ≤ gaussianTailConst m :=
  integral_nonneg fun v ↦ mul_nonneg (pow_nonneg (abs_nonneg v) m) (Real.exp_pos _).le

private lemma integral_compl_Icc_abs_pow_mul_exp_neg_half_sq_le (m : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ v in (Set.Icc (-R) R)ᶜ, |v| ^ m * Real.exp (-(v ^ 2 / 2))) ≤
      gaussianTailConst m * Real.exp (-(R ^ 2 / 4)) := by
  have hint_half : Integrable (fun v : ℝ ↦ |v| ^ m * Real.exp (-(v ^ 2 / 2))) :=
    (Real.integrable_abs_pow_mul_exp_neg_mul_sq m (by norm_num : (0 : ℝ) < 1 / 2)).congr
      (Eventually.of_forall fun v ↦ by ring_nf)
  have hsub : (Set.Icc (-R) R)ᶜ ≤ᵐ[volume] {v : ℝ | R ≤ |v|} :=
    Eventually.of_forall fun v hv ↦ le_of_not_gt fun hlt ↦
      hv ((abs_lt.mp hlt).imp le_of_lt le_of_lt)
  have hmono : (∫ v in (Set.Icc (-R) R)ᶜ, |v| ^ m * Real.exp (-(v ^ 2 / 2))) ≤
      ∫ v in {v : ℝ | R ≤ |v|}, |v| ^ m * Real.exp (-(v ^ 2 / 2)) :=
    setIntegral_mono_set hint_half.integrableOn
      (Eventually.of_forall fun v ↦ mul_nonneg (pow_nonneg (abs_nonneg v) m) (Real.exp_pos _).le)
      hsub
  refine hmono.trans ?_
  rw [gaussianTailConst_def, mul_comm]
  exact Real.integral_abs_pow_mul_exp_neg_sq_div_two_tail_le m hR

/-- Scaled interval bound: for `C > 0`, `η ≥ 0`, and `m : ℕ`,
`∫ u in (-η)..η, |u| ^ m * exp (-(C * u ^ 2 / 2)) ≤
gaussianAbsMoment m / (√C * (√C) ^ m)`. -/
theorem intervalIntegral_abs_pow_mul_exp_neg_half_sq_le {C η : ℝ} (hC : 0 < C) (hη : 0 ≤ η)
    (m : ℕ) :
    (∫ u in (-η)..η, |u| ^ m * Real.exp (-(C * u ^ 2 / 2))) ≤
      gaussianAbsMoment m / (Real.sqrt C * (Real.sqrt C) ^ m) := by
  have hsC : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
  have hcomp := intervalIntegral.integral_comp_mul_left
    (f := fun v : ℝ ↦ (|v| / Real.sqrt C) ^ m * Real.exp (-(v ^ 2 / 2)))
    (a := -η) (b := η) hsC.ne'
  rw [smul_eq_mul, mul_neg] at hcomp
  have hlhs : (∫ u in (-η)..η, |u| ^ m * Real.exp (-(C * u ^ 2 / 2))) =
      (Real.sqrt C)⁻¹ * ∫ v in (-(Real.sqrt C * η))..(Real.sqrt C * η),
        (|v| / Real.sqrt C) ^ m * Real.exp (-(v ^ 2 / 2)) := by
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [abs_mul, abs_of_pos hsC, mul_div_cancel_left₀ _ hsC.ne', mul_pow,
      Real.sq_sqrt hC.le]
  rw [hlhs, intervalIntegral.integral_of_le (by nlinarith)]
  have hpull : (∫ v in Ioc (-(Real.sqrt C * η)) (Real.sqrt C * η),
      (|v| / Real.sqrt C) ^ m * Real.exp (-(v ^ 2 / 2))) =
      ((Real.sqrt C) ^ m)⁻¹ * ∫ v in Ioc (-(Real.sqrt C * η)) (Real.sqrt C * η),
        |v| ^ m * Real.exp (-(v ^ 2 / 2)) := by
    have hrew : ∀ v : ℝ, (|v| / Real.sqrt C) ^ m * Real.exp (-(v ^ 2 / 2)) =
        ((Real.sqrt C) ^ m)⁻¹ * (|v| ^ m * Real.exp (-(v ^ 2 / 2))) := fun v ↦ by
      rw [div_pow]; ring
    simp_rw [hrew, integral_const_mul]
  rw [hpull, ← mul_assoc, ← mul_inv, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hint : Integrable (fun v : ℝ ↦ |v| ^ m * Real.exp (-(v ^ 2 / 2))) :=
    (Real.integrable_abs_pow_mul_exp_neg_mul_sq m (by norm_num : (0 : ℝ) < 1 / 2)).congr
      (Eventually.of_forall fun v ↦ by ring_nf)
  rw [gaussianAbsMoment_def]
  exact setIntegral_le_integral hint
    (Eventually.of_forall fun v ↦ mul_nonneg (pow_nonneg (abs_nonneg v) m) (Real.exp_pos _).le)

/-! ### 2. Perturbed Gaussian Window Expansion for Real and Complex Polynomials -/

private lemma intervalIntegral_odd_pow_mul_exp_neg_half_sq {C η : ℝ} (k : ℕ) :
    (∫ u in (-η)..η, u ^ (2 * k + 1) * Real.exp (-(C * u ^ 2 / 2))) = 0 := by
  let g : ℝ → ℝ := fun u ↦ u ^ (2 * k + 1) * Real.exp (-(C * u ^ 2 / 2))
  have hcomp : (∫ u in (-η)..η, g (-u)) = ∫ u in (-η)..η, g u := by
    rw [intervalIntegral.integral_comp_neg, neg_neg]
  have hodd : ∀ u : ℝ, g (-u) = -g u := fun u ↦ by
    dsimp [g]
    rw [Odd.neg_pow ⟨k, rfl⟩ u, even_two.neg_pow, neg_mul]
  simp_rw [hodd, intervalIntegral.integral_neg] at hcomp
  linarith

private lemma abs_intervalIntegral_even_pow_mul_exp_neg_half_sq_sub_le {C η : ℝ}
    (hC : 0 < C) (hη : 0 ≤ η) (i : ℕ) :
    |(∫ u in (-η)..η, u ^ (2 * i) * Real.exp (-(C * u ^ 2 / 2))) -
        Real.sqrt (2 * Real.pi / C) * (gaussianEvenMoment i / C ^ i)| ≤
      (gaussianTailConst (2 * i) / (Real.sqrt C * C ^ i)) *
        Real.exp (-(C * η ^ 2 / 4)) := by
  have hsC : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
  let R : ℝ := Real.sqrt C * η
  have hR : 0 ≤ R := mul_nonneg hsC.le hη
  have hcomp := intervalIntegral.integral_comp_mul_left
    (f := fun v : ℝ ↦ (v / Real.sqrt C) ^ (2 * i) * Real.exp (-(v ^ 2 / 2)))
    (a := -η) (b := η) hsC.ne'
  rw [smul_eq_mul, mul_neg] at hcomp
  have hlhs : (∫ u in (-η)..η, u ^ (2 * i) * Real.exp (-(C * u ^ 2 / 2))) =
      (1 / (Real.sqrt C * C ^ i)) *
        ∫ v in Set.Icc (-R) R, v ^ (2 * i) * Real.exp (-(v ^ 2 / 2)) := by
    have h1 : (∫ u in (-η)..η, u ^ (2 * i) * Real.exp (-(C * u ^ 2 / 2))) =
        (Real.sqrt C)⁻¹ * ∫ v in (-R)..R,
          (v / Real.sqrt C) ^ (2 * i) * Real.exp (-(v ^ 2 / 2)) := by
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [mul_div_cancel_left₀ _ hsC.ne', mul_pow, Real.sq_sqrt hC.le]
    rw [h1, intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    have hpull : (∫ v in Set.Icc (-R) R, (v / Real.sqrt C) ^ (2 * i) * Real.exp (-(v ^ 2 / 2))) =
        (C ^ i)⁻¹ * ∫ v in Set.Icc (-R) R, v ^ (2 * i) * Real.exp (-(v ^ 2 / 2)) := by
      have hrew : ∀ v : ℝ, (v / Real.sqrt C) ^ (2 * i) * Real.exp (-(v ^ 2 / 2)) =
          (C ^ i)⁻¹ * (v ^ (2 * i) * Real.exp (-(v ^ 2 / 2))) := fun v ↦ by
        rw [div_pow, pow_mul (Real.sqrt C) 2 i, Real.sq_sqrt hC.le]; ring
      simp_rw [hrew, integral_const_mul]
    rw [hpull]; ring
  have hrhs : Real.sqrt (2 * Real.pi / C) * (gaussianEvenMoment i / C ^ i) =
      (1 / (Real.sqrt C * C ^ i)) *
        ∫ v : ℝ, v ^ (2 * i) * Real.exp (-(v ^ 2 / 2)) := by
    rw [integral_pow_two_mul_exp_neg_half_sq i, Real.sqrt_div (by positivity)]
    field_simp [hsC.ne', hC.ne']
  have hint : Integrable (fun v : ℝ ↦ v ^ (2 * i) * Real.exp (-(v ^ 2 / 2))) :=
    Real.integrable_pow_mul_exp_neg_sq_div_two (2 * i)
  have hsplit := integral_add_compl isClosed_Icc.measurableSet (s := Set.Icc (-R) R) hint
  have hdiff : (∫ v in Set.Icc (-R) R, v ^ (2 * i) * Real.exp (-(v ^ 2 / 2))) -
      (∫ v : ℝ, v ^ (2 * i) * Real.exp (-(v ^ 2 / 2))) =
      -(∫ v in (Set.Icc (-R) R)ᶜ, |v| ^ (2 * i) * Real.exp (-(v ^ 2 / 2))) := by
    have habs_eq : (∫ v in (Set.Icc (-R) R)ᶜ, v ^ (2 * i) * Real.exp (-(v ^ 2 / 2))) =
        ∫ v in (Set.Icc (-R) R)ᶜ, |v| ^ (2 * i) * Real.exp (-(v ^ 2 / 2)) := by
      refine setIntegral_congr_fun isClosed_Icc.measurableSet.compl fun v _ ↦ ?_
      rw [pow_mul, pow_mul, sq_abs]
    linarith
  rw [hlhs, hrhs, ← mul_sub, hdiff, mul_neg, abs_neg,
    abs_of_nonneg (mul_nonneg (by positivity)
      (integral_nonneg fun v ↦ mul_nonneg (pow_nonneg (abs_nonneg v) _) (Real.exp_pos _).le))]
  have htail := integral_compl_Icc_abs_pow_mul_exp_neg_half_sq_le (2 * i) hR
  have hR_sq : R ^ 2 = C * η ^ 2 := by dsimp [R]; rw [mul_pow, Real.sq_sqrt hC.le]
  rw [hR_sq] at htail
  calc
    1 / (Real.sqrt C * C ^ i) *
        (∫ v in (Set.Icc (-R) R)ᶜ, |v| ^ (2 * i) * Real.exp (-(v ^ 2 / 2)))
      ≤ 1 / (Real.sqrt C * C ^ i) *
          (gaussianTailConst (2 * i) * Real.exp (-(C * η ^ 2 / 4))) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
    _ = (gaussianTailConst (2 * i) / (Real.sqrt C * C ^ i)) *
          Real.exp (-(C * η ^ 2 / 4)) := by ring

private lemma intervalIntegral_sum_range {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (f : ℕ → ℝ → E) (n : ℕ)
    (hf : ∀ r, IntervalIntegrable (f r) volume a b) :
    (∫ u in a..b, ∑ r ∈ Finset.range n, f r u) =
      ∑ r ∈ Finset.range n, ∫ u in a..b, f r u := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsum_int : IntervalIntegrable (fun u ↦ ∑ r ∈ Finset.range n, f r u) volume a b := by
      clear ih
      induction n with
      | zero => simp
      | succ m ihm =>
        simpa [Finset.sum_range_succ] using ihm.add (hf m)
    simp_rw [Finset.sum_range_succ]
    rw [intervalIntegral.integral_add hsum_int (hf n), ih]

/-- **Real Polynomial Gaussian Window Expansion**:
for any `P : ℝ[X]` with `P.natDegree ≤ 2 * K + 1` (or `P = 0`), `C > 0`, and `η ≥ 0`, the integral
`∫ u in (-η)..η, P.eval u * exp (-(C * u ^ 2 / 2))` differs from the even-moment sum
`√(2 * π / C) * ∑ i ∈ Finset.range (K + 1), gaussianEvenMoment i * (P.coeff (2 * i) / C ^ i)` by
at most `exp (-(C * η ^ 2 / 4)) * ∑ i ∈ Finset.range (K + 1),
|P.coeff (2 * i)| * gaussianTailConst (2 * i) / (√C * C ^ i)`. -/
theorem abs_intervalIntegral_poly_eval_mul_exp_neg_half_sq_sub_le {C η : ℝ} (hC : 0 < C)
    (hη : 0 ≤ η) (K : ℕ) (P : ℝ[X]) (hdeg : P.natDegree ≤ 2 * K + 1) :
    |(∫ u in (-η)..η, P.eval u * Real.exp (-(C * u ^ 2 / 2))) -
        Real.sqrt (2 * Real.pi / C) *
          ∑ i ∈ Finset.range (K + 1), gaussianEvenMoment i * (P.coeff (2 * i) / C ^ i)| ≤
      Real.exp (-(C * η ^ 2 / 4)) *
        ∑ i ∈ Finset.range (K + 1),
          |P.coeff (2 * i)| * gaussianTailConst (2 * i) / (Real.sqrt C * C ^ i) := by
  have heval : ∀ u : ℝ, P.eval u * Real.exp (-(C * u ^ 2 / 2)) =
      ∑ r ∈ Finset.range (2 * (K + 1)), P.coeff r * (u ^ r * Real.exp (-(C * u ^ 2 / 2))) := by
    intro u
    rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hdeg (by omega : 2 * K + 1 < 2 * (K + 1))),
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ mul_assoc _ _ _
  have hint_term : ∀ r : ℕ,
      IntervalIntegrable (fun u : ℝ ↦ P.coeff r * (u ^ r * Real.exp (-(C * u ^ 2 / 2))))
        volume (-η) η := fun r ↦ by
    have hcont : Continuous
        (fun u : ℝ ↦ P.coeff r * (u ^ r * Real.exp (-(C * u ^ 2 / 2)))) := by
      fun_prop
    exact hcont.intervalIntegrable (-η) η
  have hsum_int : (∫ u in (-η)..η, P.eval u * Real.exp (-(C * u ^ 2 / 2))) =
      ∑ i ∈ Finset.range (K + 1),
        P.coeff (2 * i) * ∫ u in (-η)..η, u ^ (2 * i) * Real.exp (-(C * u ^ 2 / 2)) := by
    simp_rw [heval]
    rw [intervalIntegral_sum_range _ _ hint_term]
    have hpair : ∀ m : ℕ,
        (∑ r ∈ Finset.range (2 * m),
          ∫ u in (-η)..η, P.coeff r * (u ^ r * Real.exp (-(C * u ^ 2 / 2)))) =
        ∑ i ∈ Finset.range m,
          P.coeff (2 * i) * ∫ u in (-η)..η, u ^ (2 * i) * Real.exp (-(C * u ^ 2 / 2)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, ihm, Finset.sum_range_succ,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral_odd_pow_mul_exp_neg_half_sq, mul_zero, add_zero]
    exact hpair (K + 1)
  rw [hsum_int, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hrew : P.coeff (2 * i) * (∫ u in (-η)..η, u ^ (2 * i) * Real.exp (-(C * u ^ 2 / 2))) -
      Real.sqrt (2 * Real.pi / C) * (gaussianEvenMoment i * (P.coeff (2 * i) / C ^ i)) =
      P.coeff (2 * i) *
        ((∫ u in (-η)..η, u ^ (2 * i) * Real.exp (-(C * u ^ 2 / 2))) -
          Real.sqrt (2 * Real.pi / C) * (gaussianEvenMoment i / C ^ i)) := by ring
  rw [hrew, abs_mul]
  calc
    |P.coeff (2 * i)| *
        |(∫ u in (-η)..η, u ^ (2 * i) * Real.exp (-(C * u ^ 2 / 2))) -
          Real.sqrt (2 * Real.pi / C) * (gaussianEvenMoment i / C ^ i)|
      ≤ |P.coeff (2 * i)| *
          ((gaussianTailConst (2 * i) / (Real.sqrt C * C ^ i)) *
            Real.exp (-(C * η ^ 2 / 4))) :=
        mul_le_mul_of_nonneg_left
          (abs_intervalIntegral_even_pow_mul_exp_neg_half_sq_sub_le hC hη i) (abs_nonneg _)
    _ = Real.exp (-(C * η ^ 2 / 4)) *
          (|P.coeff (2 * i)| * gaussianTailConst (2 * i) / (Real.sqrt C * C ^ i)) := by ring

end Real

/-! ### 3. Complex Polynomial Gaussian Window Expansion and Truncated Exponential Polynomials -/

namespace Polynomial

/-- Truncated formal exponential `∑ m ∈ range (N + 1), C ((m! : 𝕜)⁻¹) * P ^ m` of a polynomial
`P : 𝕜[X]`. -/
noncomputable def truncExpPoly {𝕜 : Type*} [Field 𝕜] (N : ℕ) (P : 𝕜[X]) : 𝕜[X] :=
  ∑ m ∈ Finset.range (N + 1), Polynomial.C ((m.factorial : 𝕜)⁻¹) * P ^ m

/-- Definitional formula for `Polynomial.truncExpPoly`. -/
theorem truncExpPoly_def {𝕜 : Type*} [Field 𝕜] (N : ℕ) (P : 𝕜[X]) :
    truncExpPoly N P = ∑ m ∈ Finset.range (N + 1), Polynomial.C ((m.factorial : 𝕜)⁻¹) * P ^ m :=
  rfl

/-- Pointwise evaluation formula for `Polynomial.truncExpPoly`. -/
theorem eval_truncExpPoly {𝕜 : Type*} [Field 𝕜] (N : ℕ) (P : 𝕜[X]) (x : 𝕜) :
    (truncExpPoly N P).eval x =
      ∑ m ∈ Finset.range (N + 1), (P.eval x) ^ m / (m.factorial : 𝕜) := by
  rw [truncExpPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, div_eq_inv_mul]

/-- Degree bound `(truncExpPoly N P).natDegree ≤ N * P.natDegree`. -/
theorem natDegree_truncExpPoly_le {𝕜 : Type*} [Field 𝕜] (N : ℕ) (P : 𝕜[X]) :
    (truncExpPoly N P).natDegree ≤ N * P.natDegree := by
  rw [truncExpPoly_def]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun m hm ↦ ?_⟩
  have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_right _ hmN))

end Polynomial

namespace Complex

/-- **Complex Polynomial Gaussian Window Expansion**:
for any `P : ℂ[X]` with `P.natDegree ≤ 2 * K + 1`, `C > 0`, and `η ≥ 0`, the complex interval
integral `∫ u in (-η)..η, P.eval (u : ℂ) * ((Real.exp (-(C * u ^ 2 / 2)) : ℝ) : ℂ)` differs from
`(Real.sqrt (2 * Real.pi / C) : ℂ) * ∑ i ∈ range (K + 1),
(Real.gaussianEvenMoment i : ℂ) * (P.coeff (2 * i) / (C : ℂ) ^ i)` by at most
`Real.exp (-(C * η ^ 2 / 4)) * ∑ i ∈ range (K + 1),
‖P.coeff (2 * i)‖ * Real.gaussianTailConst (2 * i) / (Real.sqrt C * C ^ i)`. -/
theorem norm_intervalIntegral_poly_eval_mul_exp_neg_half_sq_sub_le {C η : ℝ} (hC : 0 < C)
    (hη : 0 ≤ η) (K : ℕ) (P : ℂ[X]) (hdeg : P.natDegree ≤ 2 * K + 1) :
    ‖(∫ u in (-η)..η, P.eval (u : ℂ) * ((Real.exp (-(C * u ^ 2 / 2)) : ℝ) : ℂ)) -
        ((Real.sqrt (2 * Real.pi / C) : ℝ) : ℂ) *
          ∑ i ∈ Finset.range (K + 1),
            ((Real.gaussianEvenMoment i : ℝ) : ℂ) * (P.coeff (2 * i) / (C : ℂ) ^ i)‖ ≤
      Real.exp (-(C * η ^ 2 / 4)) *
        ∑ i ∈ Finset.range (K + 1),
          ‖P.coeff (2 * i)‖ * Real.gaussianTailConst (2 * i) / (Real.sqrt C * C ^ i) := by
  have heval : ∀ u : ℝ, P.eval (u : ℂ) * ((Real.exp (-(C * u ^ 2 / 2)) : ℝ) : ℂ) =
      ∑ r ∈ Finset.range (2 * (K + 1)),
        P.coeff r * (((u ^ r * Real.exp (-(C * u ^ 2 / 2)) : ℝ) : ℂ)) := by
    intro u
    rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hdeg (by omega : 2 * K + 1 < 2 * (K + 1))),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    push_cast; ring
  have hint_term : ∀ r : ℕ,
      IntervalIntegrable
        (fun u : ℝ ↦ P.coeff r * (((u ^ r * Real.exp (-(C * u ^ 2 / 2)) : ℝ) : ℂ)))
        volume (-η) η := fun r ↦ by
    have hcont : Continuous
        (fun u : ℝ ↦ P.coeff r * (((u ^ r * Real.exp (-(C * u ^ 2 / 2)) : ℝ) : ℂ))) := by
      fun_prop
    exact hcont.intervalIntegrable (-η) η
  have hsum_int :
      (∫ u in (-η)..η, P.eval (u : ℂ) * ((Real.exp (-(C * u ^ 2 / 2)) : ℝ) : ℂ)) =
        ∑ i ∈ Finset.range (K + 1),
          P.coeff (2 * i) *
            (((∫ u in (-η)..η, u ^ (2 * i) * Real.exp (-(C * u ^ 2 / 2)) : ℝ) : ℂ)) := by
    simp_rw [heval]
    rw [Real.intervalIntegral_sum_range _ _ hint_term]
    have hpair : ∀ m : ℕ,
        (∑ r ∈ Finset.range (2 * m),
          ∫ u in (-η)..η, P.coeff r * (((u ^ r * Real.exp (-(C * u ^ 2 / 2)) : ℝ) : ℂ))) =
        ∑ i ∈ Finset.range m,
          P.coeff (2 * i) *
            (((∫ u in (-η)..η, u ^ (2 * i) * Real.exp (-(C * u ^ 2 / 2)) : ℝ) : ℂ)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, ihm, Finset.sum_range_succ,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
          Real.intervalIntegral_odd_pow_mul_exp_neg_half_sq, Complex.ofReal_zero, mul_zero,
          add_zero]
    exact hpair (K + 1)
  rw [hsum_int, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hrew :
      P.coeff (2 * i) *
          (((∫ u in (-η)..η, u ^ (2 * i) * Real.exp (-(C * u ^ 2 / 2)) : ℝ) : ℂ)) -
        ((Real.sqrt (2 * Real.pi / C) : ℝ) : ℂ) *
          (((Real.gaussianEvenMoment i : ℝ) : ℂ) * (P.coeff (2 * i) / (C : ℂ) ^ i)) =
      P.coeff (2 * i) *
        ((((∫ u in (-η)..η, u ^ (2 * i) * Real.exp (-(C * u ^ 2 / 2))) -
            Real.sqrt (2 * Real.pi / C) * (Real.gaussianEvenMoment i / C ^ i) : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    ‖P.coeff (2 * i)‖ *
        |(∫ u in (-η)..η, u ^ (2 * i) * Real.exp (-(C * u ^ 2 / 2))) -
          Real.sqrt (2 * Real.pi / C) * (Real.gaussianEvenMoment i / C ^ i)|
      ≤ ‖P.coeff (2 * i)‖ *
          ((Real.gaussianTailConst (2 * i) / (Real.sqrt C * C ^ i)) *
            Real.exp (-(C * η ^ 2 / 4))) :=
        mul_le_mul_of_nonneg_left
          (Real.abs_intervalIntegral_even_pow_mul_exp_neg_half_sq_sub_le hC hη i)
          (norm_nonneg _)
    _ = Real.exp (-(C * η ^ 2 / 4)) *
          (‖P.coeff (2 * i)‖ * Real.gaussianTailConst (2 * i) / (Real.sqrt C * C ^ i)) := by ring

/-- Quantitative complex exponential polynomial truncation bound: whenever `‖P.eval z‖ ≤ 1` and
`‖r‖ ≤ 1`,
`‖exp (P.eval z + r) - (truncExpPoly N P).eval z‖ ≤
2 * Real.exp 1 * ‖r‖ + 2 * ‖P.eval z‖ ^ (N + 1) / ((N + 1).factorial : ℝ)`. -/
theorem norm_exp_add_sub_eval_truncExpPoly_le (N : ℕ) (P : ℂ[X]) (z r : ℂ)
    (hP : ‖P.eval z‖ ≤ 1) (hr : ‖r‖ ≤ 1) :
    ‖Complex.exp (P.eval z + r) - (Polynomial.truncExpPoly N P).eval z‖ ≤
      2 * Real.exp 1 * ‖r‖ + 2 * ‖P.eval z‖ ^ (N + 1) / ((N + 1).factorial : ℝ) := by
  let w : ℂ := P.eval z
  have hr_half : ‖r‖ / ((1 : ℕ).succ : ℝ) ≤ 1 / 2 := by
    change ‖r‖ / 2 ≤ 1 / 2; linarith
  have hexp_r : ‖Complex.exp r - 1‖ ≤ 2 * ‖r‖ := by
    have hb := Complex.exp_bound' (x := r) (n := 1) hr_half
    simpa [Finset.range_one] using hb.trans (by ring_nf; exact le_rfl)
  have hw_half : ‖w‖ / ((N + 1).succ : ℝ) ≤ 1 / 2 := by
    have hden : (2 : ℝ) ≤ ((N + 1).succ : ℝ) := by exact_mod_cast (by omega : 2 ≤ (N + 1).succ)
    calc
      ‖w‖ / ((N + 1).succ : ℝ) ≤ 1 / ((N + 1).succ : ℝ) :=
        div_le_div_of_nonneg_right hP (by positivity)
      _ ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hden
  have hexp_w : ‖Complex.exp w - ∑ m ∈ Finset.range (N + 1), w ^ m / (m.factorial : ℂ)‖ ≤
      2 * ‖w‖ ^ (N + 1) / ((N + 1).factorial : ℝ) := by
    have hb := Complex.exp_bound' (x := w) (n := N + 1) hw_half
    exact hb.trans (by ring_nf; exact le_rfl)
  have hnorm_exp_w : ‖Complex.exp w‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm w).trans hP)
  rw [Polynomial.eval_truncExpPoly]
  change ‖Complex.exp (w + r) - ∑ m ∈ Finset.range (N + 1), w ^ m / (m.factorial : ℂ)‖ ≤ _
  have hsplit : Complex.exp (w + r) - ∑ m ∈ Finset.range (N + 1), w ^ m / (m.factorial : ℂ) =
      Complex.exp w * (Complex.exp r - 1) +
        (Complex.exp w - ∑ m ∈ Finset.range (N + 1), w ^ m / (m.factorial : ℂ)) := by
    rw [Complex.exp_add]; ring
  rw [hsplit]
  calc
    ‖Complex.exp w * (Complex.exp r - 1) +
        (Complex.exp w - ∑ m ∈ Finset.range (N + 1), w ^ m / (m.factorial : ℂ))‖
      ≤ ‖Complex.exp w * (Complex.exp r - 1)‖ +
          ‖Complex.exp w - ∑ m ∈ Finset.range (N + 1), w ^ m / (m.factorial : ℂ)‖ :=
        norm_add_le _ _
    _ = ‖Complex.exp w‖ * ‖Complex.exp r - 1‖ +
          ‖Complex.exp w - ∑ m ∈ Finset.range (N + 1), w ^ m / (m.factorial : ℂ)‖ := by
        rw [norm_mul]
    _ ≤ Real.exp 1 * (2 * ‖r‖) + 2 * ‖w‖ ^ (N + 1) / ((N + 1).factorial : ℝ) :=
        add_le_add (mul_le_mul hnorm_exp_w hexp_r (norm_nonneg _) (Real.exp_pos 1).le) hexp_w
    _ = 2 * Real.exp 1 * ‖r‖ + 2 * ‖w‖ ^ (N + 1) / ((N + 1).factorial : ℝ) := by ring

end Complex

namespace Real

/-- Quantitative real exponential polynomial truncation bound: whenever `|P.eval u| ≤ 1` and
`|r| ≤ 1`,
`|exp (P.eval u + r) - (truncExpPoly N P).eval u| ≤
2 * exp 1 * |r| + 2 * |P.eval u| ^ (N + 1) / ((N + 1).factorial : ℝ)`. -/
theorem abs_exp_add_sub_eval_truncExpPoly_le (N : ℕ) (P : ℝ[X]) (u r : ℝ)
    (hP : |P.eval u| ≤ 1) (hr : |r| ≤ 1) :
    |Real.exp (P.eval u + r) - (Polynomial.truncExpPoly N P).eval u| ≤
      2 * Real.exp 1 * |r| + 2 * |P.eval u| ^ (N + 1) / ((N + 1).factorial : ℝ) := by
  let PC : ℂ[X] := P.map (algebraMap ℝ ℂ)
  have hev : PC.eval (u : ℂ) = ((P.eval u : ℝ) : ℂ) := by
    dsimp [PC]
    rw [Polynomial.eval_map, Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Complex.coe_algebraMap]
    push_cast; ring
  have htrunc : (Polynomial.truncExpPoly N PC).eval (u : ℂ) =
      (((Polynomial.truncExpPoly N P).eval u : ℝ) : ℂ) := by
    rw [Polynomial.eval_truncExpPoly, Polynomial.eval_truncExpPoly, hev, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    push_cast; rfl
  have hc := Complex.norm_exp_add_sub_eval_truncExpPoly_le N PC (u : ℂ) (r : ℂ)
    (by rw [hev, Complex.norm_real, Real.norm_eq_abs]; exact hP)
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hr)
  rw [hev, ← Complex.ofReal_add, ← Complex.ofReal_exp, htrunc, ← Complex.ofReal_sub] at hc
  simp only [Complex.norm_real, Real.norm_eq_abs] at hc
  exact hc

/-- Concrete non-vacuity witness for `LaplaceSaddle`: `gaussianEvenMoment 2 = 3` and
`∫ v : ℝ, v ^ 4 * exp (-(v ^ 2 / 2)) = 3 * √(2 * π) > 0`. -/
theorem gaussianEvenMoment_four_integral_pos :
    (∫ v : ℝ, v ^ 4 * Real.exp (-(v ^ 2 / 2))) = 3 * Real.sqrt (2 * Real.pi) ∧
      0 < ∫ v : ℝ, v ^ 4 * Real.exp (-(v ^ 2 / 2)) := by
  have h := integral_pow_two_mul_exp_neg_half_sq 2
  rw [show 2 * 2 = 4 by norm_num, gaussianEvenMoment_two, mul_comm] at h
  exact ⟨h, h.symm ▸ by positivity⟩

end Real
