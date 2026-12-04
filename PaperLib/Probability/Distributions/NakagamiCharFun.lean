module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics
public import PaperLib.Probability.Distributions.Rayleigh
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import TauCeti.Probability.Distributions.Nakagami.Basic

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import PaperLib.Probability.Distributions.RayleighIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Distributions.Nakagami.Moments

/-!
# Characteristic Function and Large-Shape Asymptotics of the Nakagami Distribution

This module develops the real trigonometric integrals, characteristic function, Kummer confluent
hypergeometric representation, and large-shape Laplace-method asymptotic expansion for the
Nakagami law `TauCeti.Probability.nakagamiMeasure m Ω`.

For valid parameters `0 < m` and `0 < Ω`, termwise dominated integration of the sine and cosine
Maclaurin series against the Nakagami moments yields closed-form formulas in terms of
`Real.kummerM` and `Complex.kummerM`:
- `∫ x, Real.cos (t * x) ∂nakagamiMeasure m Ω = Real.kummerM m (1 / 2) (-(Ω / m) * t ^ 2 / 4)`
  and, via Kummer's first transformation,
  `Real.exp (-(Ω / m) * t ^ 2 / 4) * Real.kummerM (1 / 2 - m) (1 / 2) ((Ω / m) * t ^ 2 / 4)`;
- `∫ x, Real.sin (t * x) ∂nakagamiMeasure m Ω = t * √(Ω / m) * (Γ(m + 1 / 2) / Γ(m)) *`
  `Real.kummerM (m + 1 / 2) (3 / 2) (-(Ω / m) * t ^ 2 / 4)`;
- `charFun (nakagamiMeasure m Ω) t` expressed explicitly via `Complex.kummerM`.

For large shape parameters `m = (α + 1) / 2` and spread `Ω = (α + 1) / (2 * A)` (so `m / Ω = A`),
shifting and scaling around the density mode `s₀ = √(α / (2 * A))`, applying the Binet–Stirling
formula `Real.log_Gamma_eq_binetMu`, and evaluating the third-order Gaussian Fourier correction
via `fourierIntegral_gaussian` yields a uniform `O(1 / α)` asymptotic expansion of the cosine
integral on bounded scaled frequencies `|t / √(2 * A)| ≤ M`.

## Main declarations

* `ProbabilityTheory.integrable_cos_mul_nakagamiMeasure`,
  `ProbabilityTheory.integrable_sin_mul_nakagamiMeasure`: integrability of `cos (t * ·)` and
  `sin (t * ·)` under `TauCeti.Probability.nakagamiMeasure m Ω` in all parameter regimes.
* `ProbabilityTheory.integral_cos_mul_nakagamiMeasure`,
  `ProbabilityTheory.integral_cos_mul_nakagamiMeasure_eq_exp_kummerM`,
  `ProbabilityTheory.integral_sin_mul_nakagamiMeasure`: closed-form confluent hypergeometric
  representations of the Nakagami cosine and sine integrals.
* `ProbabilityTheory.charFun_nakagamiMeasure`: characteristic function of `nakagamiMeasure m Ω`
  in terms of `Complex.kummerM`.
* `ProbabilityTheory.integral_cos_mul_nakagamiMeasure_asymptotic`: uniform Laplace-method
  large-shape asymptotic expansion of the Nakagami cosine integral with `O(1 / α)` relative error.
* `ProbabilityTheory.integral_cos_mul_nakagamiMeasure_zero`,
  `ProbabilityTheory.integral_sin_mul_nakagamiMeasure_zero`,
  `ProbabilityTheory.charFun_nakagamiMeasure_zero`,
  `ProbabilityTheory.integral_cos_mul_rayleighMeasure`,
  `ProbabilityTheory.integral_sin_mul_rayleighMeasure`,
  `ProbabilityTheory.integral_cos_mul_nakagamiMeasure_one_half`,
  `ProbabilityTheory.integral_cos_mul_nakagamiMeasure_nonpos_param`: zero-frequency, Rayleigh,
  half-normal, and boundary-sharpness specializations.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Nat Topology

namespace ProbabilityTheory

/-! ### 1. Trigonometric integrability -/

/-- The cosine oscillatory function `x ↦ Real.cos (t * x)` is integrable with respect to
`TauCeti.Probability.nakagamiMeasure m Ω` for all parameters `m, Ω, t : ℝ`. -/
theorem integrable_cos_mul_nakagamiMeasure (m Ω t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.cos (t * x)) (TauCeti.Probability.nakagamiMeasure m Ω) := by
  by_cases h : 0 < m ∧ 0 < Ω
  · let _ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure h.1 h.2
    refine Integrable.of_bound
      (by fun_prop : Continuous fun x : ℝ ↦ Real.cos (t * x)).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one (t * x)
  · rw [TauCeti.Probability.nakagamiMeasure_of_not_pos h]
    exact integrable_zero_measure

/-- The sine oscillatory function `x ↦ Real.sin (t * x)` is integrable with respect to
`TauCeti.Probability.nakagamiMeasure m Ω` for all parameters `m, Ω, t : ℝ`. -/
theorem integrable_sin_mul_nakagamiMeasure (m Ω t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.sin (t * x)) (TauCeti.Probability.nakagamiMeasure m Ω) := by
  by_cases h : 0 < m ∧ 0 < Ω
  · let _ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure h.1 h.2
    refine Integrable.of_bound
      (by fun_prop : Continuous fun x : ℝ ↦ Real.sin (t * x)).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact Real.abs_sin_le_one (t * x)
  · rw [TauCeti.Probability.nakagamiMeasure_of_not_pos h]
    exact integrable_zero_measure

/-! ### 2. Kummer confluent hypergeometric representations and characteristic function -/

private lemma four_pow_mul_factorial_mul_ascPochhammer_one_half (n : ℕ) :
    (4 : ℝ) ^ n * (n ! : ℝ) * (ascPochhammer ℝ n).eval (1 / 2) = ((2 * n)! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hfac : (2 * (n + 1))! = (2 * n + 2) * (2 * n + 1) * (2 * n)! := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      ring
    rw [pow_succ, Nat.factorial_succ, ascPochhammer_succ_eval, hfac]
    push_cast
    linear_combination 4 * ((n : ℝ) + 1) * (1 / 2 + (n : ℝ)) * ih

private lemma four_pow_mul_factorial_mul_ascPochhammer_three_half (n : ℕ) :
    (4 : ℝ) ^ n * (n ! : ℝ) * (ascPochhammer ℝ n).eval (3 / 2) = ((2 * n + 1)! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hfac : (2 * (n + 1) + 1)! = (2 * n + 3) * (2 * n + 2) * (2 * n + 1)! := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      ring
    rw [pow_succ, Nat.factorial_succ, ascPochhammer_succ_eval, hfac]
    push_cast
    linear_combination 4 * ((n : ℝ) + 1) * (3 / 2 + (n : ℝ)) * ih

private lemma ascPochhammer_eval_ofReal (a : ℝ) (n : ℕ) :
    (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (a : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ascPochhammer_succ_eval, ih]

private lemma real_kummerM_eq_tsum (a : ℝ) {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) (x : ℝ) :
    Real.kummerM a b x =
      ∑' n : ℕ, (ascPochhammer ℝ n).eval a /
        ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * x ^ n := by
  have hsum := Complex.hasSum_kummerM (a : ℂ) (b := (b : ℂ))
    (fun n ↦ by exact_mod_cast hb n) (x : ℂ)
  have h1 : (fun n : ℕ ↦ (ascPochhammer ℂ n).eval (a : ℂ) /
      ((ascPochhammer ℂ n).eval (b : ℂ) * (n ! : ℂ)) * (x : ℂ) ^ n) =
      fun n : ℕ ↦ (((ascPochhammer ℝ n).eval a /
        ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * x ^ n : ℝ) : ℂ) := by
    ext n; simp [ascPochhammer_eval_ofReal]
  rw [Real.kummerM_def, ← hsum.tsum_eq, h1, ← Complex.ofReal_tsum, Complex.ofReal_re]

private lemma summable_nakagami_series_dom {m Ω : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) (t : ℝ) :
    Summable fun k : ℕ ↦
      ∫ x, |t * x| ^ k / (k ! : ℝ) ∂TauCeti.Probability.nakagamiMeasure m Ω := by
  let _ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm hΩ
  have hint : Integrable (fun x : ℝ ↦ Real.exp (|t| * x))
      (TauCeti.Probability.nakagamiMeasure m Ω) :=
    TauCeti.Probability.integrable_exp_mul_id_nakagamiMeasure m Ω |t|
  have hsum_dom : ∀ x : ℝ, 0 < x →
      HasSum (fun k : ℕ ↦ |t * x| ^ k / (k ! : ℝ)) (Real.exp (|t| * x)) := by
    intro x hx
    rw [Real.exp_eq_exp_ℝ]
    refine (NormedSpace.expSeries_div_hasSum_exp (|t| * x)).congr_fun fun k ↦ ?_
    rw [abs_mul, abs_of_pos hx]
  have h_ae_sum : ∀ᵐ x ∂TauCeti.Probability.nakagamiMeasure m Ω,
      HasSum (fun k : ℕ ↦ |t * x| ^ k / (k ! : ℝ)) (Real.exp (|t| * x)) := by
    filter_upwards [TauCeti.Probability.ae_pos_nakagamiMeasure m Ω] with x hx
    exact hsum_dom x hx
  have h_int_k : ∀ k : ℕ,
      Integrable (fun x : ℝ ↦ |t * x| ^ k / (k ! : ℝ))
        (TauCeti.Probability.nakagamiMeasure m Ω) := by
    intro k
    refine ((TauCeti.Probability.integrable_pow_nakagamiMeasure m Ω k).const_mul
      (|t| ^ k / (k ! : ℝ))).congr ?_
    filter_upwards [TauCeti.Probability.ae_pos_nakagamiMeasure m Ω] with x hx
    rw [abs_mul, abs_of_pos hx, mul_pow]; ring
  have h := MeasureTheory.hasSum_integral_of_dominated_convergence
    (μ := TauCeti.Probability.nakagamiMeasure m Ω)
    (F := fun k x ↦ |t * x| ^ k / (k ! : ℝ))
    (f := fun x ↦ Real.exp (|t| * x))
    (bound := fun k x ↦ |t * x| ^ k / (k ! : ℝ))
    (fun k ↦ (h_int_k k).aestronglyMeasurable)
    (fun k ↦ Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (by positivity)])
    (by
      filter_upwards [TauCeti.Probability.ae_pos_nakagamiMeasure m Ω] with x hx
      exact (hsum_dom x hx).summable)
    (hint.congr (by
      filter_upwards [TauCeti.Probability.ae_pos_nakagamiMeasure m Ω] with x hx
      exact (hsum_dom x hx).tsum_eq.symm))
    h_ae_sum
  exact h.summable

/-- Closed-form Kummer representation of the Nakagami cosine integral for `0 < m` and `0 < Ω`:
`∫ x, Real.cos (t * x) ∂nakagamiMeasure m Ω = Real.kummerM m (1 / 2) (-(Ω / m) * t ^ 2 / 4)`. -/
theorem integral_cos_mul_nakagamiMeasure {m Ω : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) (t : ℝ) :
    ∫ x, Real.cos (t * x) ∂TauCeti.Probability.nakagamiMeasure m Ω =
      Real.kummerM m (1 / 2) (-(Ω / m) * t ^ 2 / 4) := by
  let μ := TauCeti.Probability.nakagamiMeasure m Ω
  let F : ℕ → ℝ → ℝ := fun n x ↦ (-1 : ℝ) ^ n * (t * x) ^ (2 * n) / ((2 * n)! : ℝ)
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := fun n ↦ by
    refine ((TauCeti.Probability.integrable_pow_nakagamiMeasure m Ω (2 * n)).const_mul
      ((-1 : ℝ) ^ n * t ^ (2 * n) / ((2 * n)! : ℝ))).congr (Eventually.of_forall fun x ↦ ?_)
    simp only [F, mul_pow]; ring
  have h_sum_norm : Summable fun n : ℕ ↦ ∫ x, ‖F n x‖ ∂μ := by
    have hsub : Summable fun n : ℕ ↦ ∫ x, |t * x| ^ (2 * n) / ((2 * n)! : ℝ) ∂μ :=
      (summable_nakagami_series_dom hm hΩ t).comp_injective (fun a b hab ↦ by omega)
    refine hsub.congr fun n ↦ integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [F, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, Nat.abs_cast]
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int h_sum_norm
  have hcos_eq : (fun x : ℝ ↦ Real.cos (t * x)) = fun x : ℝ ↦ ∑' n : ℕ, F n x := by
    ext x; exact (Real.hasSum_cos (t * x)).tsum_eq.symm
  rw [hcos_eq, ← htsum]
  have hterm : ∀ n : ℕ, ∫ x, F n x ∂μ =
      (ascPochhammer ℝ n).eval m / ((ascPochhammer ℝ n).eval (1 / 2 : ℝ) * (n ! : ℝ)) *
        (-(Ω / m) * t ^ 2 / 4) ^ n := by
    intro n
    have hfun : F n = fun x ↦ ((-1 : ℝ) ^ n * t ^ (2 * n) / ((2 * n)! : ℝ)) * x ^ (2 * n) := by
      ext x; simp only [F, mul_pow]; ring
    rw [hfun, integral_const_mul, TauCeti.Probability.integral_pow_nakagamiMeasure hm hΩ (2 * n)]
    have hm_ne : ∀ k : ℕ, m ≠ -(k : ℝ) := fun k h ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hGam : Real.Gamma (m + ((2 * n : ℕ) : ℝ) / 2) / Real.Gamma m =
        (ascPochhammer ℝ n).eval m := by
      rw [show ((2 * n : ℕ) : ℝ) / 2 = (n : ℝ) by push_cast; ring]
      exact Real.Gamma_add_nat_div_Gamma_eq m hm_ne
    have hpow_om : (Ω / m) ^ (((2 * n : ℕ) : ℝ) / 2) = (Ω / m) ^ n := by
      rw [show ((2 * n : ℕ) : ℝ) / 2 = (n : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hfac : ((2 * n)! : ℝ) = (4 : ℝ) ^ n * (n ! : ℝ) * (ascPochhammer ℝ n).eval (1 / 2) :=
      (four_pow_mul_factorial_mul_ascPochhammer_one_half n).symm
    have hfac_ne : ((2 * n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * n).factorial_ne_zero
    have hpoch_ne : (ascPochhammer ℝ n).eval (1 / 2) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hfac; exact hfac_ne hfac
    have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hpow_rhs : (-(Ω / m) * t ^ 2 / 4) ^ n =
        (-1 : ℝ) ^ n * (Ω / m) ^ n * t ^ (2 * n) / (4 : ℝ) ^ n := by
      rw [div_pow, show -(Ω / m) * t ^ 2 = (-1 : ℝ) * (Ω / m) * t ^ 2 by ring,
        mul_pow, mul_pow, ← pow_mul]
    rw [hpow_om, show (Ω / m) ^ n * Real.Gamma (m + ((2 * n : ℕ) : ℝ) / 2) / Real.Gamma m =
        (Ω / m) ^ n * (Real.Gamma (m + ((2 * n : ℕ) : ℝ) / 2) / Real.Gamma m) by ring,
      hGam, hfac, hpow_rhs]
    field_simp [hpoch_ne, hn_ne]
  simp_rw [hterm]
  exact (real_kummerM_eq_tsum m (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) _).symm

/-- Alternate Kummer-transformed form of the Nakagami cosine integral for `0 < m` and `0 < Ω`:
`∫ x, Real.cos (t * x) ∂nakagamiMeasure m Ω =`
`Real.exp (-(Ω / m) * t ^ 2 / 4) * Real.kummerM (1 / 2 - m) (1 / 2) ((Ω / m) * t ^ 2 / 4)`. -/
theorem integral_cos_mul_nakagamiMeasure_eq_exp_kummerM {m Ω : ℝ} (hm : 0 < m) (hΩ : 0 < Ω)
    (t : ℝ) :
    ∫ x, Real.cos (t * x) ∂TauCeti.Probability.nakagamiMeasure m Ω =
      Real.exp (-(Ω / m) * t ^ 2 / 4) *
        Real.kummerM (1 / 2 - m) (1 / 2) ((Ω / m) * t ^ 2 / 4) := by
  rw [integral_cos_mul_nakagamiMeasure hm hΩ t,
    Real.kummerM_kummer_transform m (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])]
  ring_nf

/-- Closed-form Kummer representation of the Nakagami sine integral for `0 < m` and `0 < Ω`:
`∫ x, Real.sin (t * x) ∂nakagamiMeasure m Ω =`
`t * √(Ω / m) * (Γ(m + 1 / 2) / Γ(m)) * Real.kummerM (m + 1 / 2) (3 / 2) (-(Ω / m) * t ^ 2 / 4)`. -/
theorem integral_sin_mul_nakagamiMeasure {m Ω : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) (t : ℝ) :
    ∫ x, Real.sin (t * x) ∂TauCeti.Probability.nakagamiMeasure m Ω =
      t * Real.sqrt (Ω / m) * (Real.Gamma (m + 1 / 2) / Real.Gamma m) *
        Real.kummerM (m + 1 / 2) (3 / 2) (-(Ω / m) * t ^ 2 / 4) := by
  let μ := TauCeti.Probability.nakagamiMeasure m Ω
  let F : ℕ → ℝ → ℝ := fun n x ↦ (-1 : ℝ) ^ n * (t * x) ^ (2 * n + 1) / ((2 * n + 1)! : ℝ)
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := fun n ↦ by
    refine ((TauCeti.Probability.integrable_pow_nakagamiMeasure m Ω (2 * n + 1)).const_mul
      ((-1 : ℝ) ^ n * t ^ (2 * n + 1) / ((2 * n + 1)! : ℝ))).congr
      (Eventually.of_forall fun x ↦ ?_)
    simp only [F, mul_pow]; ring
  have h_sum_norm : Summable fun n : ℕ ↦ ∫ x, ‖F n x‖ ∂μ := by
    have hsub : Summable fun n : ℕ ↦ ∫ x, |t * x| ^ (2 * n + 1) / ((2 * n + 1)! : ℝ) ∂μ :=
      (summable_nakagami_series_dom hm hΩ t).comp_injective (fun a b hab ↦ by omega)
    refine hsub.congr fun n ↦ integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [F, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, Nat.abs_cast]
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int h_sum_norm
  have hsin_eq : (fun x : ℝ ↦ Real.sin (t * x)) = fun x : ℝ ↦ ∑' n : ℕ, F n x := by
    ext x; exact (Real.hasSum_sin (t * x)).tsum_eq.symm
  rw [hsin_eq, ← htsum]
  have hterm : ∀ n : ℕ, ∫ x, F n x ∂μ =
      (t * Real.sqrt (Ω / m) * (Real.Gamma (m + 1 / 2) / Real.Gamma m)) *
        ((ascPochhammer ℝ n).eval (m + 1 / 2) /
          ((ascPochhammer ℝ n).eval (3 / 2 : ℝ) * (n ! : ℝ)) *
          (-(Ω / m) * t ^ 2 / 4) ^ n) := by
    intro n
    have hfun : F n =
        fun x ↦ ((-1 : ℝ) ^ n * t ^ (2 * n + 1) / ((2 * n + 1)! : ℝ)) * x ^ (2 * n + 1) := by
      ext x; simp only [F, mul_pow]; ring
    rw [hfun, integral_const_mul,
      TauCeti.Probability.integral_pow_nakagamiMeasure hm hΩ (2 * n + 1)]
    have hm1_ne : ∀ k : ℕ, m + 1 / 2 ≠ -(k : ℝ) := fun k h ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hGam : Real.Gamma (m + ((2 * n + 1 : ℕ) : ℝ) / 2) =
        (ascPochhammer ℝ n).eval (m + 1 / 2) * Real.Gamma (m + 1 / 2) := by
      have hdiv := Real.Gamma_add_nat_div_Gamma_eq (m + 1 / 2) hm1_ne (n := n)
      rw [div_eq_iff (Real.Gamma_pos_of_pos (by positivity)).ne'] at hdiv
      rwa [show m + ((2 * n + 1 : ℕ) : ℝ) / 2 = m + 1 / 2 + (n : ℝ) by push_cast; ring]
    have hpow_om : (Ω / m) ^ (((2 * n + 1 : ℕ) : ℝ) / 2) = Real.sqrt (Ω / m) * (Ω / m) ^ n := by
      rw [show ((2 * n + 1 : ℕ) : ℝ) / 2 = 1 / 2 + (n : ℝ) by push_cast; ring,
        Real.rpow_add (div_pos hΩ hm), ← Real.sqrt_eq_rpow, Real.rpow_natCast]
    have hfac : ((2 * n + 1)! : ℝ) = (4 : ℝ) ^ n * (n ! : ℝ) * (ascPochhammer ℝ n).eval (3 / 2) :=
      (four_pow_mul_factorial_mul_ascPochhammer_three_half n).symm
    have hfac_ne : ((2 * n + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * n + 1).factorial_ne_zero
    have hpoch_ne : (ascPochhammer ℝ n).eval (3 / 2) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hfac; exact hfac_ne hfac
    have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hGm_ne : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
    have hpow_rhs : (-(Ω / m) * t ^ 2 / 4) ^ n =
        (-1 : ℝ) ^ n * (Ω / m) ^ n * t ^ (2 * n) / (4 : ℝ) ^ n := by
      rw [div_pow, show -(Ω / m) * t ^ 2 = (-1 : ℝ) * (Ω / m) * t ^ 2 by ring,
        mul_pow, mul_pow, ← pow_mul]
    rw [hpow_om, hGam, hfac, hpow_rhs, show t ^ (2 * n + 1) = t * t ^ (2 * n) by ring]
    field_simp [hpoch_ne, hn_ne, hGm_ne]
  simp_rw [hterm, tsum_mul_left]
  rw [real_kummerM_eq_tsum (m + 1 / 2) (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])]

/-- Closed-form characteristic function of `TauCeti.Probability.nakagamiMeasure m Ω` for `0 < m`
and `0 < Ω`, expressed in terms of `Complex.kummerM`. -/
theorem charFun_nakagamiMeasure {m Ω : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) (t : ℝ) :
    charFun (TauCeti.Probability.nakagamiMeasure m Ω) t =
      Complex.kummerM (m : ℂ) (1 / 2) (-(((Ω / m) * t ^ 2 / 4 : ℝ) : ℂ)) +
        Complex.I *
          (((t * Real.sqrt (Ω / m) * (Real.Gamma (m + 1 / 2) / Real.Gamma m) : ℝ) : ℂ) *
            Complex.kummerM ((m + 1 / 2 : ℝ) : ℂ) (3 / 2)
              (-(((Ω / m) * t ^ 2 / 4 : ℝ) : ℂ))) := by
  let μ := TauCeti.Probability.nakagamiMeasure m Ω
  rw [MeasureTheory.charFun_apply_real]
  have hsplit : (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) =
      fun x : ℝ ↦ ((Real.cos (t * x) : ℝ) : ℂ) + Complex.I * ((Real.sin (t * x) : ℝ) : ℂ) := by
    ext x
    rw [show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have hcos_int : Integrable (fun x : ℝ ↦ ((Real.cos (t * x) : ℝ) : ℂ)) μ :=
    (integrable_cos_mul_nakagamiMeasure m Ω t).ofReal
  have hsin_int : Integrable (fun x : ℝ ↦ Complex.I * ((Real.sin (t * x) : ℝ) : ℂ)) μ :=
    (integrable_sin_mul_nakagamiMeasure m Ω t).ofReal.const_mul Complex.I
  have hcos_re : ∫ x, ((Real.cos (t * x) : ℝ) : ℂ) ∂μ = ((∫ x, Real.cos (t * x) ∂μ : ℝ) : ℂ) :=
    integral_ofReal
  have hsin_re : ∫ x, ((Real.sin (t * x) : ℝ) : ℂ) ∂μ = ((∫ x, Real.sin (t * x) ∂μ : ℝ) : ℂ) :=
    integral_ofReal
  rw [hsplit, integral_add hcos_int hsin_int, integral_const_mul, hcos_re, hsin_re,
    integral_cos_mul_nakagamiMeasure hm hΩ t, integral_sin_mul_nakagamiMeasure hm hΩ t]
  have hk1 : Complex.kummerM (m : ℂ) (1 / 2) (-(((Ω / m) * t ^ 2 / 4 : ℝ) : ℂ)) =
      ((Real.kummerM m (1 / 2) (-(Ω / m) * t ^ 2 / 4) : ℝ) : ℂ) := by
    have harg : -(((Ω / m) * t ^ 2 / 4 : ℝ) : ℂ) = ((-(Ω / m) * t ^ 2 / 4 : ℝ) : ℂ) := by
      push_cast; ring
    have hb : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [harg, hb, Real.complex_kummerM_ofReal]
  have hk2 : Complex.kummerM ((m + 1 / 2 : ℝ) : ℂ) (3 / 2) (-(((Ω / m) * t ^ 2 / 4 : ℝ) : ℂ)) =
      ((Real.kummerM (m + 1 / 2) (3 / 2) (-(Ω / m) * t ^ 2 / 4) : ℝ) : ℂ) := by
    have harg : -(((Ω / m) * t ^ 2 / 4 : ℝ) : ℂ) = ((-(Ω / m) * t ^ 2 / 4 : ℝ) : ℂ) := by
      push_cast; ring
    have hb : (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) := by norm_num
    rw [harg, hb, Real.complex_kummerM_ofReal]
  rw [hk1, hk2]
  push_cast
  rfl

/-! ### 3. Laplace-method large-shape asymptotic expansion -/

private lemma integrable_abs_pow_mul_exp_neg_mul_sq (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable fun v : ℝ ↦ |v| ^ n * Real.exp (-b * v ^ 2) := by
  let c : ℝ := 1 + (2 / b) ^ n * (n ! : ℝ)
  refine ((integrable_exp_neg_mul_sq (by positivity : 0 < b / 2)).const_mul c).mono'
    (by fun_prop : Continuous fun v : ℝ ↦ |v| ^ n * Real.exp (-b * v ^ 2)).aestronglyMeasurable
    (Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  let y : ℝ := (b / 2) * v ^ 2
  have hy : 0 ≤ y := by positivity
  have hsum : y ^ n / (n ! : ℝ) ≤ Real.exp y := by
    have hle : y ^ n / (n ! : ℝ) ≤ ∑ i ∈ Finset.range (n + 1), y ^ i / (i ! : ℝ) :=
      Finset.single_le_sum (f := fun i ↦ y ^ i / (i ! : ℝ)) (fun i _ ↦ by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_self n))
    exact hle.trans (Real.sum_le_exp_of_nonneg hy (n + 1))
  have hy_exp : y ^ n * Real.exp (-y) ≤ (n ! : ℝ) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos y)]
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < (n ! : ℝ))).mp hsum
    linarith [mul_comm (Real.exp y) (n ! : ℝ)]
  have hpow : |v| ^ n ≤ 1 + |v| ^ (2 * n) := by
    rcases le_total |v| 1 with hv | hv
    · linarith [pow_le_one₀ (abs_nonneg v) hv (n := n), pow_nonneg (abs_nonneg v) (2 * n)]
    · linarith [pow_le_pow_right₀ hv (by omega : n ≤ 2 * n)]
  have h2n : |v| ^ (2 * n) = (2 / b) ^ n * y ^ n := by
    rw [pow_mul, sq_abs]
    dsimp only [y]
    rw [mul_pow, ← mul_assoc, ← mul_pow, show (2 / b) * (b / 2) = 1 by field_simp [hb.ne'],
      one_pow, one_mul]
  have hbound : |v| ^ n * Real.exp (-y) ≤ c := by
    calc
      |v| ^ n * Real.exp (-y) ≤ (1 + |v| ^ (2 * n)) * Real.exp (-y) := by gcongr
      _ = Real.exp (-y) + (2 / b) ^ n * (y ^ n * Real.exp (-y)) := by rw [h2n]; ring
      _ ≤ 1 + (2 / b) ^ n * (n ! : ℝ) := by
        gcongr; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)
  calc
    |v| ^ n * Real.exp (-b * v ^ 2)
        = (|v| ^ n * Real.exp (-y)) * Real.exp (-(b / 2) * v ^ 2) := by
          dsimp only [y]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ c * Real.exp (-(b / 2) * v ^ 2) := by gcongr

private def gaussFourierMom (n : ℕ) (τ : ℝ) : ℂ :=
  ∫ v : ℝ, (v : ℂ) ^ n * Complex.exp (Complex.I * (τ : ℂ) * (v : ℂ)) * Real.exp (-v ^ 2)

private lemma gaussFourierMom_zero (τ : ℝ) :
    gaussFourierMom 0 τ = ((Real.sqrt Real.pi * Real.exp (-τ ^ 2 / 4) : ℝ) : ℂ) := by
  have hf := fourierIntegral_gaussian (b := (1 : ℂ)) (by norm_num : (0 : ℝ) < (1 : ℂ).re) (τ : ℂ)
  have heq : (fun v : ℝ ↦
      (v : ℂ) ^ 0 * Complex.exp (Complex.I * (τ : ℂ) * (v : ℂ)) * Real.exp (-v ^ 2)) =
      fun v : ℝ ↦ Complex.exp (Complex.I * (τ : ℂ) * (v : ℂ)) *
        Complex.exp (-(1 : ℂ) * (v : ℂ) ^ 2) := by
    ext v; simp [Complex.ofReal_exp]
  rw [gaussFourierMom, heq, hf]
  have hpi : ((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    rw [div_one, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]; push_cast; rfl
  rw [hpi, show -(τ : ℂ) ^ 2 / (4 * 1) = ((-τ ^ 2 / 4 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul]

private lemma hasDerivAt_gaussFourierMom (n : ℕ) (τ : ℝ) :
    HasDerivAt (gaussFourierMom n) (Complex.I * gaussFourierMom (n + 1) τ) τ := by
  let F : ℝ → ℝ → ℂ := fun u v ↦
    (v : ℂ) ^ n * Complex.exp (Complex.I * (u : ℂ) * (v : ℂ)) * Real.exp (-v ^ 2)
  let F' : ℝ → ℝ → ℂ := fun u v ↦
    Complex.I * ((v : ℂ) ^ (n + 1) *
      Complex.exp (Complex.I * (u : ℂ) * (v : ℂ)) * Real.exp (-v ^ 2))
  let bound : ℝ → ℝ := fun v ↦ |v| ^ (n + 1) * Real.exp (-v ^ 2)
  have hnorm_cexp : ∀ u v : ℝ, ‖Complex.exp (Complex.I * (u : ℂ) * (v : ℂ))‖ = 1 := fun u v ↦ by
    rw [show Complex.I * (u : ℂ) * (v : ℂ) = (((u * v : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hF_int : Integrable (F τ) volume := by
    refine (integrable_abs_pow_mul_exp_neg_mul_sq n one_pos).mono'
      (by fun_prop : Continuous fun v : ℝ ↦ F τ v).aestronglyMeasurable
      (Eventually.of_forall fun v ↦ ?_)
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.exp_pos _).le, hnorm_cexp, mul_one]; simp
  have hbound_int : Integrable bound volume := by
    simpa [bound] using integrable_abs_pow_mul_exp_neg_mul_sq (n + 1) one_pos
  have h_bound : ∀ᵐ v ∂volume, ∀ u ∈ (Set.univ : Set ℝ), ‖F' u v‖ ≤ bound v :=
    Eventually.of_forall fun v u _ ↦ by
      dsimp only [F', bound]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_pow, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le,
        hnorm_cexp, mul_one]
  have h_diff : ∀ᵐ v ∂volume, ∀ u ∈ (Set.univ : Set ℝ), HasDerivAt (F · v) (F' u v) u :=
    Eventually.of_forall fun v u _ ↦ by
      have harg : HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ) * (v : ℂ))
          (Complex.I * (v : ℂ)) u := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul Complex.I).mul_const (v : ℂ)
      refine ((harg.cexp.const_mul ((v : ℂ) ^ n)).mul_const
        ((Real.exp (-v ^ 2) : ℝ) : ℂ)).congr_deriv ?_
      dsimp only [F']; rw [pow_succ]; ring
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
    (Eventually.of_forall fun u ↦ (by fun_prop : Continuous fun v : ℝ ↦ F u v).aestronglyMeasurable)
    hF_int (by fun_prop : Continuous fun v : ℝ ↦ F' τ v).aestronglyMeasurable
    h_bound hbound_int h_diff).2
  have heval : ∫ v : ℝ, F' τ v = Complex.I * gaussFourierMom (n + 1) τ :=
    integral_const_mul Complex.I _
  rwa [heval] at hd

private lemma gaussFourierMom_three (τ : ℝ) :
    gaussFourierMom 3 τ =
      Complex.I *
        (((3 * τ / 4 - τ ^ 3 / 8) * Real.sqrt Real.pi * Real.exp (-τ ^ 2 / 4) : ℝ) : ℂ) := by
  have hd_exp : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2 / 4))
      (-(u / 2) * Real.exp (-u ^ 2 / 4)) u := fun u ↦ by
    have hp : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 4) (-(u / 2)) u := by
      convert (hasDerivAt_pow 2 u).neg.div_const 4 using 1; simp only [Nat.cast_ofNat]; ring
    convert hp.exp using 1; ring
  have hd0 : ∀ u : ℝ, HasDerivAt (gaussFourierMom 0)
      (((-(u / 2) * Real.sqrt Real.pi * Real.exp (-u ^ 2 / 4) : ℝ) : ℂ)) u := fun u ↦ by
    rw [show gaussFourierMom 0 = fun x ↦ ((Real.sqrt Real.pi * Real.exp (-x ^ 2 / 4) : ℝ) : ℂ)
      from funext gaussFourierMom_zero]
    refine (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u
      ((hd_exp u).const_mul (Real.sqrt Real.pi))).congr_deriv ?_
    simp only [Complex.ofRealCLM_apply]; push_cast; ring
  have h1_fn : gaussFourierMom 1 =
      fun u : ℝ ↦ Complex.I * (((u / 2 * Real.sqrt Real.pi * Real.exp (-u ^ 2 / 4) : ℝ) : ℂ)) := by
    ext u
    have heq := (hasDerivAt_gaussFourierMom 0 u).unique (hd0 u)
    calc
      gaussFourierMom 1 u = (-Complex.I) * (Complex.I * gaussFourierMom 1 u) := by
        rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
      _ = (-Complex.I) * (((-(u / 2) * Real.sqrt Real.pi * Real.exp (-u ^ 2 / 4) : ℝ) : ℂ)) := by
        rw [heq]
      _ = _ := by push_cast; ring
  have hd1 : ∀ u : ℝ, HasDerivAt (gaussFourierMom 1)
      (Complex.I * ((((1 / 2 - u ^ 2 / 4) * Real.sqrt Real.pi * Real.exp (-u ^ 2 / 4) : ℝ) : ℂ)))
      u := fun u ↦ by
    rw [h1_fn]
    have hl : HasDerivAt (fun x : ℝ ↦ x / 2 * Real.sqrt Real.pi) (1 / 2 * Real.sqrt Real.pi) u := by
      convert ((hasDerivAt_id u).div_const 2).mul_const (Real.sqrt Real.pi) using 1; simp
    refine ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u
      (hl.mul (hd_exp u))).const_mul Complex.I).congr_deriv ?_
    simp only [Complex.ofRealCLM_apply]; push_cast; ring
  have h2_fn : gaussFourierMom 2 =
      fun u : ℝ ↦ (((1 / 2 - u ^ 2 / 4) * Real.sqrt Real.pi * Real.exp (-u ^ 2 / 4) : ℝ) : ℂ) := by
    ext u
    have heq := (hasDerivAt_gaussFourierMom 1 u).unique (hd1 u)
    calc
      gaussFourierMom 2 u = (-Complex.I) * (Complex.I * gaussFourierMom 2 u) := by
        rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
      _ = (-Complex.I) * (Complex.I *
          ((((1 / 2 - u ^ 2 / 4) * Real.sqrt Real.pi * Real.exp (-u ^ 2 / 4) : ℝ) : ℂ))) := by
        rw [heq]
      _ = _ := by rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have hd2 : HasDerivAt (gaussFourierMom 2)
      ((((-(3 * τ / 4 - τ ^ 3 / 8) * Real.sqrt Real.pi * Real.exp (-τ ^ 2 / 4) : ℝ) : ℂ))) τ := by
    rw [h2_fn]
    have hp : HasDerivAt (fun x : ℝ ↦ (1 / 2 - x ^ 2 / 4) * Real.sqrt Real.pi)
        (-(τ / 2) * Real.sqrt Real.pi) τ := by
      have hsub : HasDerivAt (fun x : ℝ ↦ 1 / 2 - x ^ 2 / 4) (-(τ / 2)) τ := by
        convert ((hasDerivAt_pow 2 τ).div_const 4).const_sub (1 / 2) using 1
        simp only [Nat.cast_ofNat]; ring
      exact hsub.mul_const (Real.sqrt Real.pi)
    refine (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ (hp.mul (hd_exp τ))).congr_deriv ?_
    simp only [Complex.ofRealCLM_apply]; push_cast; ring
  have heq := (hasDerivAt_gaussFourierMom 2 τ).unique hd2
  calc
    gaussFourierMom 3 τ = (-Complex.I) * (Complex.I * gaussFourierMom 3 τ) := by
      rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    _ = (-Complex.I) *
        ((((-(3 * τ / 4 - τ ^ 3 / 8) * Real.sqrt Real.pi *
          Real.exp (-τ ^ 2 / 4) : ℝ) : ℂ))) := by rw [heq]
    _ = _ := by push_cast; ring

private lemma integral_exp_neg_sq_mul_cubic_cos (θ τ c : ℝ) :
    ∫ v : ℝ, Real.exp (-v ^ 2) * (1 + c * v ^ 3) * Real.cos (θ + τ * v) =
      Real.sqrt Real.pi * Real.exp (-τ ^ 2 / 4) *
        (Real.cos θ - c * (3 * τ / 4 - τ ^ 3 / 8) * Real.sin θ) := by
  let F₀ : ℝ → ℂ := fun v ↦
    (v : ℂ) ^ 0 * Complex.exp (Complex.I * (τ : ℂ) * (v : ℂ)) * Real.exp (-v ^ 2)
  let F₃ : ℝ → ℂ := fun v ↦
    (v : ℂ) ^ 3 * Complex.exp (Complex.I * (τ : ℂ) * (v : ℂ)) * Real.exp (-v ^ 2)
  have hnorm_cexp : ∀ v : ℝ, ‖Complex.exp (Complex.I * (τ : ℂ) * (v : ℂ))‖ = 1 := fun v ↦ by
    rw [show Complex.I * (τ : ℂ) * (v : ℂ) = (((τ * v : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hF₀_int : Integrable F₀ volume := by
    refine (integrable_abs_pow_mul_exp_neg_mul_sq 0 one_pos).mono'
      (by fun_prop : Continuous F₀).aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
    dsimp only [F₀]
    rw [norm_mul, norm_mul, pow_zero, norm_one, one_mul, hnorm_cexp, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]; simp
  have hF₃_int : Integrable F₃ volume := by
    refine (integrable_abs_pow_mul_exp_neg_mul_sq 3 one_pos).mono'
      (by fun_prop : Continuous F₃).aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
    dsimp only [F₃]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, hnorm_cexp, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; simp
  let G : ℝ → ℂ := fun v ↦ Complex.exp (Complex.I * (θ : ℂ)) * (F₀ v + (c : ℂ) * F₃ v)
  have hG_int : Integrable G volume := (hF₀_int.add (hF₃_int.const_mul (c : ℂ))).const_mul _
  have hG_eq : ∫ v : ℝ, G v =
      Complex.exp (Complex.I * (θ : ℂ)) *
        (gaussFourierMom 0 τ + (c : ℂ) * gaussFourierMom 3 τ) := by
    dsimp only [G, gaussFourierMom]
    rw [integral_const_mul, integral_add hF₀_int (hF₃_int.const_mul (c : ℂ)), integral_const_mul]
  have hre_int : ∫ v : ℝ, (G v).re = (∫ v : ℝ, G v).re := by
    simpa only [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hG_int
  have hG_re : ∀ v : ℝ, (G v).re = Real.exp (-v ^ 2) * (1 + c * v ^ 3) * Real.cos (θ + τ * v) := by
    intro v
    have hGv : G v =
        Complex.exp (((θ + τ * v : ℝ) : ℂ) * Complex.I) *
          (((Real.exp (-v ^ 2) * (1 + c * v ^ 3) : ℝ) : ℂ)) := by
      dsimp only [G, F₀, F₃]
      rw [show (((θ + τ * v : ℝ) : ℂ) * Complex.I) =
          Complex.I * (θ : ℂ) + Complex.I * (τ : ℂ) * (v : ℂ) by push_cast; ring,
        Complex.exp_add]
      push_cast; ring
    rw [hGv, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, sub_zero, mul_one]
    ring
  simp_rw [← hG_re]
  rw [hre_int, hG_eq, gaussFourierMom_zero, gaussFourierMom_three,
    show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero,
    zero_add]
  ring

private lemma log_one_add_sub_poly_bound {y : ℝ} (hy : |y| ≤ 1 / 4) :
    |Real.log (1 + y) - (y - y ^ 2 / 2 + y ^ 3 / 3)| ≤ (4 / 3 : ℝ) * y ^ 4 := by
  let r : ℝ → ℝ := fun u ↦ Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3)
  let s : Set ℝ := Icc (-|y|) |y|
  have hs_conv : Convex ℝ s := convex_Icc _ _
  have h0s : (0 : ℝ) ∈ s := ⟨neg_nonpos.mpr (abs_nonneg y), abs_nonneg y⟩
  have hys : y ∈ s := ⟨neg_abs_le y, le_abs_self y⟩
  have hderiv : ∀ u ∈ s, HasDerivAt r (-u ^ 3 / (1 + u)) u := by
    intro u hu
    have h1u : (3 / 4 : ℝ) ≤ 1 + u := by linarith [hu.1]
    have h1u_ne : 1 + u ≠ 0 := by linarith
    have hdlog : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 / (1 + u)) u := by
      simpa using ((hasDerivAt_id u).const_add 1).log h1u_ne
    have hdpoly : HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2 + x ^ 3 / 3) (1 - u + u ^ 2) u := by
      have hraw := ((hasDerivAt_id u).sub ((hasDerivAt_pow 2 u).div_const 2)).add
        ((hasDerivAt_pow 3 u).div_const 3)
      refine (hraw.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp)).congr_deriv ?_
      norm_num
    refine (hdlog.sub hdpoly).congr_deriv ?_
    field_simp [h1u_ne]; ring
  have hmvt := hs_conv.norm_image_sub_le_of_norm_deriv_le (C := (4 / 3 : ℝ) * |y| ^ 3)
    (fun u hu ↦ (hderiv u hu).differentiableAt)
    (fun u hu ↦ by
      rw [(hderiv u hu).deriv, Real.norm_eq_abs, abs_div, abs_neg, abs_pow,
        abs_of_pos (by linarith [hu.1] : 0 < 1 + u), div_eq_inv_mul]
      have h1 : (1 + u)⁻¹ ≤ (4 / 3 : ℝ) := by
        rw [inv_le_comm₀ (by linarith [hu.1]) (by norm_num)]
        linarith [hu.1]
      have h2 : |u| ^ 3 ≤ |y| ^ 3 := pow_le_pow_left₀ (abs_nonneg u) (abs_le.mpr hu) 3
      calc
        (1 + u)⁻¹ * |u| ^ 3 ≤ (4 / 3 : ℝ) * |y| ^ 3 :=
          mul_le_mul h1 h2 (by positivity) (by norm_num))
    h0s hys
  simpa [r, Real.norm_eq_abs, pow_succ, mul_assoc] using hmvt

private lemma log_one_add_ge_sub_half_sq {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ Real.log (1 + u) := by
  let g : ℝ → ℝ := fun x ↦ Real.log (1 + x) - (x - x ^ 2 / 2)
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt g (x ^ 2 / (1 + x)) x := fun x (hx : 0 ≤ x) ↦ by
    have h1x : 1 + x ≠ 0 := by linarith
    have hdlog : HasDerivAt (fun z ↦ Real.log (1 + z)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log h1x
    have hdpoly : HasDerivAt (fun z : ℝ ↦ z - z ^ 2 / 2) (1 - x) x := by
      have hraw := (hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)
      refine (hraw.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by simp)).congr_deriv ?_
      norm_num
    refine (hdlog.sub hdpoly).congr_deriv ?_
    field_simp [h1x]; ring
  have hmono : MonotoneOn g (Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        have hx' : 0 ≤ x := interior_subset hx
        rw [(hderiv x hx').deriv]
        exact div_nonneg (sq_nonneg x) (by linarith))
  have hle := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hu hu
  simp only [g, add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at hle
  linarith

private lemma stirling_nakagami_prefactor_bound {α : ℝ} (hα : 1 ≤ α) :
    |Real.sqrt Real.pi *
        (2 * (α / 2) ^ ((α + 1) / 2) * Real.exp (-α / 2) /
          (Real.sqrt α * Real.Gamma ((α + 1) / 2))) - 1| ≤
      1 / α := by
  have hα_pos : 0 < α := by linarith
  have hw_pos : 0 < (α + 1) / 2 := by positivity
  have hΓ_pos : 0 < Real.Gamma ((α + 1) / 2) := Real.Gamma_pos_of_pos hw_pos
  set P : ℝ := 2 * (α / 2) ^ ((α + 1) / 2) * Real.exp (-α / 2) /
    (Real.sqrt α * Real.Gamma ((α + 1) / 2))
  have hP_pos : 0 < P := by positivity
  have hprod_pos : 0 < Real.sqrt Real.pi * P := mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hP_pos
  have hlog_P : Real.log (Real.sqrt Real.pi * P) =
      1 / 2 - (α / 2) * Real.log (1 + 1 / α) - Real.binetMu ((α + 1) / 2) := by
    have hlog_sqrt_pi : Real.log (Real.sqrt Real.pi) = 1 / 2 * Real.log Real.pi := by
      rw [Real.sqrt_eq_rpow, Real.log_rpow Real.pi_pos]
    have hlog_sqrt_α : Real.log (Real.sqrt α) = 1 / 2 * Real.log α := by
      rw [Real.sqrt_eq_rpow, Real.log_rpow hα_pos]
    have hlog_div_w : Real.log ((α + 1) / 2) = Real.log (α / 2) + Real.log (1 + 1 / α) := by
      rw [show (α + 1) / 2 = (α / 2) * (1 + 1 / α) by field_simp [hα_pos.ne'],
        Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_mul (Real.sqrt_pos.mpr Real.pi_pos).ne' hP_pos.ne', hlog_sqrt_pi]
    dsimp only [P]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul two_ne_zero (by positivity),
      Real.log_mul (Real.sqrt_pos.mpr hα_pos).ne' hΓ_pos.ne',
      Real.log_rpow (by positivity), Real.log_exp, hlog_sqrt_α,
      Real.log_Gamma_eq_binetMu hw_pos, hlog_div_w,
      Real.log_mul two_ne_zero Real.pi_ne_zero, Real.log_div hα_pos.ne' two_ne_zero]
    ring
  have hlog_hi : Real.log (1 + 1 / α) ≤ 1 / α := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / α)]
  have hlog_lo : 1 / α - (1 / α) ^ 2 / 2 ≤ Real.log (1 + 1 / α) :=
    log_one_add_ge_sub_half_sq (by positivity)
  have hterm1_nn : 0 ≤ 1 / 2 - (α / 2) * Real.log (1 + 1 / α) := by
    have h1 : (α / 2) * Real.log (1 + 1 / α) ≤ (α / 2) * (1 / α) :=
      mul_le_mul_of_nonneg_left hlog_hi (by positivity)
    rw [show (α / 2) * (1 / α) = 1 / 2 by field_simp [hα_pos.ne']] at h1
    linarith
  have hterm1_le : 1 / 2 - (α / 2) * Real.log (1 + 1 / α) ≤ (1 / 4 : ℝ) * (1 / α) := by
    have h1 : (α / 2) * (1 / α - (1 / α) ^ 2 / 2) ≤ (α / 2) * Real.log (1 + 1 / α) :=
      mul_le_mul_of_nonneg_left hlog_lo (by positivity)
    rw [show (α / 2) * (1 / α - (1 / α) ^ 2 / 2) = 1 / 2 - (1 / 4 : ℝ) * (1 / α) by
      field_simp [hα_pos.ne']; ring] at h1
    linarith
  have hmu_pos : 0 < Real.binetMu ((α + 1) / 2) := Real.binetMu_pos hw_pos
  have hmu_lt : Real.binetMu ((α + 1) / 2) < (1 / 6 : ℝ) * (1 / α) := by
    have hlt := Real.binetMu_lt_inv_twelve_mul hw_pos
    have hle : 1 / (12 * ((α + 1) / 2)) ≤ (1 / 6 : ℝ) * (1 / α) := by
      rw [show (1 / 6 : ℝ) * (1 / α) = 1 / (6 * α) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact hlt.trans_le hle
  have hlog_abs : |Real.log (Real.sqrt Real.pi * P)| ≤ (5 / 12 : ℝ) * (1 / α) := by
    rw [hlog_P, abs_le]
    constructor <;> linarith
  have hlog_le_one : |Real.log (Real.sqrt Real.pi * P)| ≤ 1 := by
    refine hlog_abs.trans ?_
    have h1 : 1 / α ≤ 1 := div_le_one_of_le₀ hα hα_pos.le
    linarith
  have hexp := Real.abs_exp_sub_one_le hlog_le_one
  rw [Real.exp_log hprod_pos] at hexp
  refine hexp.trans ?_
  calc
    2 * |Real.log (Real.sqrt Real.pi * P)| ≤ 2 * ((5 / 12 : ℝ) * (1 / α)) := by gcongr
    _ = (5 / 6 : ℝ) * (1 / α) := by ring
    _ ≤ 1 / α := by nlinarith [show (0 : ℝ) < 1 / α by positivity]

private lemma integral_cos_mul_nakagamiMeasure_shift {α A : ℝ} (hα : 0 < α) (hA : 0 < A) (t : ℝ) :
    let s₀ := Real.sqrt (α / (2 * A))
    let τ := t / Real.sqrt (2 * A)
    let P := 2 * (α / 2) ^ ((α + 1) / 2) * Real.exp (-α / 2) /
      (Real.sqrt α * Real.Gamma ((α + 1) / 2))
    ∫ x, Real.cos (t * x) ∂TauCeti.Probability.nakagamiMeasure ((α + 1) / 2) ((α + 1) / (2 * A)) =
      P * ∫ v : ℝ,
        if -Real.sqrt α < v then
          Real.exp (α * (Real.log (1 + v / Real.sqrt α) - v / Real.sqrt α -
            (v / Real.sqrt α) ^ 2 / 2)) * Real.cos (s₀ * t + τ * v)
        else 0 := by
  intro s₀ τ P
  let m : ℝ := (α + 1) / 2
  let Ω : ℝ := (α + 1) / (2 * A)
  have hm : 0 < m := by positivity
  have hΩ : 0 < Ω := by positivity
  have hs₀ : 0 < s₀ := Real.sqrt_pos.mpr (by positivity)
  have hsqrtα : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hsqrt2A : 0 < Real.sqrt (2 * A) := Real.sqrt_pos.mpr (by positivity)
  have hc_pos : 0 < s₀ / Real.sqrt α := div_pos hs₀ hsqrtα
  have hdens : ∫ x, Real.cos (t * x) ∂TauCeti.Probability.nakagamiMeasure m Ω =
      ∫ x : ℝ, TauCeti.Probability.nakagamiPDFReal m Ω x * Real.cos (t * x) := by
    rw [TauCeti.Probability.nakagamiMeasure_eq_withDensity,
      integral_withDensity_eq_integral_toReal_smul
        (TauCeti.Probability.measurable_nakagamiPDF m Ω)
        (Eventually.of_forall fun x ↦ by
          rw [TauCeti.Probability.nakagamiPDF_eq_ofReal]; exact ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [TauCeti.Probability.toReal_nakagamiPDF, smul_eq_mul]
  let f : ℝ → ℝ := fun x ↦ TauCeti.Probability.nakagamiPDFReal m Ω x * Real.cos (t * x)
  have hshift : ∫ x : ℝ, f x = (s₀ / Real.sqrt α) * ∫ v : ℝ, f (s₀ + (s₀ / Real.sqrt α) * v) := by
    have h1 : ∫ x : ℝ, f x = ∫ y : ℝ, f (s₀ + y) :=
      (MeasureTheory.integral_add_left_eq_self f s₀).symm
    have h2 : ∫ v : ℝ, f (s₀ + (s₀ / Real.sqrt α) * v) =
        |(s₀ / Real.sqrt α)⁻¹| * ∫ y : ℝ, f (s₀ + y) := by
      simpa only [smul_eq_mul] using
        MeasureTheory.Measure.integral_comp_mul_left (fun y : ℝ ↦ f (s₀ + y)) (s₀ / Real.sqrt α)
    rw [h1, h2, abs_of_pos (inv_pos.mpr hc_pos), ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
  rw [hdens, hshift, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  have hx_eq : s₀ + (s₀ / Real.sqrt α) * v = s₀ * (1 + v / Real.sqrt α) := by ring
  have hpos_iff : 0 < s₀ + (s₀ / Real.sqrt α) * v ↔ -Real.sqrt α < v := by
    rw [hx_eq, mul_pos_iff_of_pos_left hs₀]
    constructor <;> intro hv
    · have h1 := mul_lt_mul_of_pos_right (by linarith : -1 < v / Real.sqrt α) hsqrtα
      rwa [div_mul_cancel₀ _ hsqrtα.ne', neg_one_mul] at h1
    · have h1 : -1 < v / Real.sqrt α := by
        rw [lt_div_iff₀ hsqrtα]; linarith
      linarith
  dsimp only [f]
  split_ifs with hv
  · have hx_pos : 0 < s₀ + (s₀ / Real.sqrt α) * v := hpos_iff.mpr hv
    rw [TauCeti.Probability.nakagamiPDFReal_of_pos hm hΩ hx_pos, hx_eq]
    have hmΩ : m / Ω = A := by
      dsimp only [m, Ω]; field_simp [hA.ne', show α + 1 ≠ 0 by linarith]
    have h2m1 : 2 * m - 1 = α := by dsimp only [m]; ring
    have h1y_pos : 0 < 1 + v / Real.sqrt α := by
      have h := hpos_iff.mpr hv; rw [hx_eq] at h; exact pos_of_mul_pos_right h hs₀.le
    have hx_rpow : (s₀ * (1 + v / Real.sqrt α)) ^ α =
        s₀ ^ α * Real.exp (α * Real.log (1 + v / Real.sqrt α)) := by
      rw [Real.mul_rpow hs₀.le h1y_pos.le, Real.rpow_def_of_pos h1y_pos, mul_comm (Real.log _)]
    have hs₀_sq : s₀ ^ 2 = α / (2 * A) := Real.sq_sqrt (by positivity)
    have hAs₀_sq : A * s₀ ^ 2 = α / 2 := by rw [hs₀_sq]; field_simp [hA.ne']
    have hs₀_pow : s₀ / Real.sqrt α * (A ^ ((α + 1) / 2) * s₀ ^ α) =
        (α / 2) ^ ((α + 1) / 2) / Real.sqrt α := by
      have hs1 : s₀ * s₀ ^ α = s₀ ^ (α + 1) := by
        calc
          s₀ * s₀ ^ α = s₀ ^ (1 : ℝ) * s₀ ^ α := by rw [Real.rpow_one]
          _ = s₀ ^ (1 + α) := (Real.rpow_add hs₀ 1 α).symm
          _ = s₀ ^ (α + 1) := by rw [add_comm]
      have hs2 : s₀ ^ (α + 1) = (s₀ ^ 2) ^ ((α + 1) / 2) := by
        rw [← Real.rpow_natCast s₀ 2, ← Real.rpow_mul hs₀.le]; congr 1; ring
      have hmul : A ^ ((α + 1) / 2) * s₀ ^ (α + 1) = (α / 2) ^ ((α + 1) / 2) := by
        rw [hs2, ← Real.mul_rpow hA.le (sq_nonneg s₀), hAs₀_sq]
      calc
        s₀ / Real.sqrt α * (A ^ ((α + 1) / 2) * s₀ ^ α)
            = (A ^ ((α + 1) / 2) * (s₀ * s₀ ^ α)) / Real.sqrt α := by ring
        _ = (α / 2) ^ ((α + 1) / 2) / Real.sqrt α := by rw [hs1, hmul]
    have hexp_split :
        Real.exp (-(m / Ω * (s₀ * (1 + v / Real.sqrt α)) ^ 2)) =
          Real.exp (-α / 2) * Real.exp (α * (-(v / Real.sqrt α) - (v / Real.sqrt α) ^ 2 / 2)) := by
      rw [hmΩ, ← Real.exp_add]; congr 1
      calc
        -(A * (s₀ * (1 + v / Real.sqrt α)) ^ 2)
            = -(A * s₀ ^ 2) * (1 + v / Real.sqrt α) ^ 2 := by ring
        _ = -α / 2 + α * (-(v / Real.sqrt α) - (v / Real.sqrt α) ^ 2 / 2) := by
          rw [hAs₀_sq]; ring
    have hcos_arg : t * (s₀ * (1 + v / Real.sqrt α)) = s₀ * t + τ * v := by
      have hs₀_ratio : s₀ / Real.sqrt α = 1 / Real.sqrt (2 * A) := by
        dsimp only [s₀]; rw [Real.sqrt_div hα.le]; field_simp [hsqrtα.ne', hsqrt2A.ne']
      calc
        t * (s₀ * (1 + v / Real.sqrt α)) = s₀ * t + t * (s₀ / Real.sqrt α) * v := by ring
        _ = s₀ * t + (t / Real.sqrt (2 * A)) * v := by rw [hs₀_ratio]; ring
    have hexp_h :
        Real.exp (α * Real.log (1 + v / Real.sqrt α)) *
            Real.exp (α * (-(v / Real.sqrt α) - (v / Real.sqrt α) ^ 2 / 2)) =
          Real.exp (α * (Real.log (1 + v / Real.sqrt α) - v / Real.sqrt α -
            (v / Real.sqrt α) ^ 2 / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_split' :
        Real.exp (-(A * (s₀ * (1 + v / Real.sqrt α)) ^ 2)) =
          Real.exp (-α / 2) * Real.exp (α * (-(v / Real.sqrt α) - (v / Real.sqrt α) ^ 2 / 2)) := by
      rwa [hmΩ] at hexp_split
    rw [hmΩ, h2m1, hx_rpow, hexp_split', hcos_arg]
    dsimp only [P, m]
    calc
      (s₀ / Real.sqrt α) *
          (2 * A ^ ((α + 1) / 2) / Real.Gamma ((α + 1) / 2) *
            (s₀ ^ α * Real.exp (α * Real.log (1 + v / Real.sqrt α))) *
            (Real.exp (-α / 2) *
              Real.exp (α * (-(v / Real.sqrt α) - (v / Real.sqrt α) ^ 2 / 2))) *
            Real.cos (s₀ * t + τ * v))
          = (2 * (s₀ / Real.sqrt α * (A ^ ((α + 1) / 2) * s₀ ^ α)) * Real.exp (-α / 2) /
              Real.Gamma ((α + 1) / 2)) *
              ((Real.exp (α * Real.log (1 + v / Real.sqrt α)) *
                Real.exp (α * (-(v / Real.sqrt α) - (v / Real.sqrt α) ^ 2 / 2))) *
                Real.cos (s₀ * t + τ * v)) := by ring
      _ = _ := by rw [hs₀_pow, hexp_h]; ring
  · have hx_le : s₀ + (s₀ / Real.sqrt α) * v ≤ 0 := not_lt.mp (mt hpos_iff.mp hv)
    rw [TauCeti.Probability.nakagamiPDFReal_of_nonpos hx_le, zero_mul, mul_zero, mul_zero]

private lemma exp_alpha_h_le {α v : ℝ} (hα : 0 < α) (hv : -Real.sqrt α < v) :
    Real.exp (α * (Real.log (1 + v / Real.sqrt α) - v / Real.sqrt α -
      (v / Real.sqrt α) ^ 2 / 2)) ≤ Real.exp (-v ^ 2 / 2) := by
  have hsqrtα : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have h1y : 0 < 1 + v / Real.sqrt α := by
    have h1 : -1 < v / Real.sqrt α := by rw [lt_div_iff₀ hsqrtα]; linarith
    linarith
  have hlog : Real.log (1 + v / Real.sqrt α) ≤ v / Real.sqrt α := by
    linarith [Real.log_le_sub_one_of_pos h1y]
  have hh : Real.log (1 + v / Real.sqrt α) - v / Real.sqrt α - (v / Real.sqrt α) ^ 2 / 2 ≤
      -(v / Real.sqrt α) ^ 2 / 2 := by linarith
  have hmul : α * (Real.log (1 + v / Real.sqrt α) - v / Real.sqrt α -
      (v / Real.sqrt α) ^ 2 / 2) ≤ -v ^ 2 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hh hα.le
    have hsq : α * (-(v / Real.sqrt α) ^ 2 / 2) = -v ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt hα.le]; field_simp [hα.ne']
    linarith
  exact Real.exp_le_exp.mpr hmul

private lemma exp_neg_rpow_one_third_div_four_le {α : ℝ} (hα : 0 < α) :
    Real.exp (-(α ^ (1 / 3 : ℝ) / 4)) ≤ 384 / α := by
  set x : ℝ := α ^ (1 / 3 : ℝ) / 4
  have hsum : x ^ 3 / (3 ! : ℝ) ≤ Real.exp x :=
    (Finset.single_le_sum (f := fun i ↦ x ^ i / (i ! : ℝ)) (fun i _ ↦ by positivity)
      (Finset.mem_range.mpr (by decide))).trans (Real.sum_le_exp_of_nonneg (by positivity) 4)
  have hx3 : x ^ 3 = α / 64 := by
    dsimp only [x]
    rw [div_pow, ← Real.rpow_natCast (α ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hα.le]; norm_num
  have hlower : α / 384 ≤ Real.exp x := by
    rw [hx3] at hsum; norm_num [Nat.factorial] at hsum ⊢; linarith
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos x) hα]; linarith

private lemma inner_exp_error_le {α v : ℝ} (hα : 64 ≤ α) (hv : |v| ≤ α ^ (1 / 6 : ℝ)) :
    -Real.sqrt α < v ∧
      |Real.exp (α * (Real.log (1 + v / Real.sqrt α) - v / Real.sqrt α -
        (v / Real.sqrt α) ^ 2 / 2)) -
          Real.exp (-v ^ 2) * (1 + v ^ 3 / (3 * Real.sqrt α))| ≤
        3 * Real.exp (-v ^ 2) * (v ^ 4 + v ^ 6) / α := by
  have hα_pos : 0 < α := by linarith
  set R : ℝ := α ^ (1 / 6 : ℝ)
  have hR : 2 ≤ R := by
    rw [show (2 : ℝ) = ((2 : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) by
      rw [← Real.rpow_natCast (2 : ℝ) 6, ← Real.rpow_mul zero_le_two]; norm_num]
    exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have hR2 : 4 ≤ R ^ 2 := by nlinarith
  have hR3 : R ^ 3 = Real.sqrt α := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast R 3]
    dsimp only [R]; rw [← Real.rpow_mul hα_pos.le]; congr 1; norm_num
  have hR6 : R ^ 6 = α := by
    rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hR3, Real.sq_sqrt hα_pos.le]
  have hv_gt : -Real.sqrt α < v := by
    have hlt : R < Real.sqrt α := by rw [← hR3]; nlinarith
    linarith [(abs_le.mp hv).1]
  refine ⟨hv_gt, ?_⟩
  let y : ℝ := v / Real.sqrt α
  have hy_abs : |y| ≤ 1 / 4 := by
    dsimp only [y]
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hα_pos), div_le_iff₀ (Real.sqrt_pos.mpr hα_pos),
      ← hR3]
    nlinarith [hv, hR2]
  set r : ℝ := Real.log (1 + y) - (y - y ^ 2 / 2 + y ^ 3 / 3)
  have hr_abs : |r| ≤ (4 / 3 : ℝ) * y ^ 4 := log_one_add_sub_poly_bound hy_abs
  have hr_α_eq : α * y ^ 4 = v ^ 4 / α := by
    dsimp only [y]
    rw [div_pow, show (Real.sqrt α) ^ 4 = (Real.sqrt α ^ 2) ^ 2 by ring, Real.sq_sqrt hα_pos.le]
    field_simp [hα_pos.ne']
  have hαr_abs : |α * r| ≤ 4 / 3 * (v ^ 4 / α) := by
    rw [abs_mul, abs_of_pos hα_pos]
    calc
      α * |r| ≤ α * ((4 / 3 : ℝ) * y ^ 4) := by gcongr
      _ = 4 / 3 * (α * y ^ 4) := by ring
      _ = 4 / 3 * (v ^ 4 / α) := by rw [hr_α_eq]
  have hv4_le : v ^ 4 / α ≤ 1 / 4 := by
    have hpow4 : v ^ 4 ≤ R ^ 4 := by
      have h1 : v ^ 2 ≤ R ^ 2 := by rw [← sq_abs v]; exact pow_le_pow_left₀ (abs_nonneg v) hv 2
      nlinarith [sq_nonneg v, sq_nonneg R]
    rw [div_le_iff₀ hα_pos, ← hR6]
    nlinarith [pow_nonneg (by linarith : 0 ≤ R) 2]
  have hu3_abs : |v ^ 3 / (3 * Real.sqrt α)| ≤ 1 / 3 := by
    rw [abs_div, abs_pow, abs_of_pos (by positivity : 0 < 3 * Real.sqrt α),
      div_le_iff₀ (by positivity)]
    have hpow3 : |v| ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ (abs_nonneg v) hv 3
    linarith [hR3]
  set u : ℝ := v ^ 3 / (3 * Real.sqrt α) + α * r
  have hu_abs : |u| ≤ 1 := by
    calc
      |u| ≤ |v ^ 3 / (3 * Real.sqrt α)| + |α * r| := abs_add_le _ _
      _ ≤ 1 / 3 + 4 / 3 * (v ^ 4 / α) := add_le_add hu3_abs hαr_abs
      _ ≤ 1 := by linarith
  have hexp_u := Real.abs_exp_sub_one_sub_id_le hu_abs
  have hu_sq : u ^ 2 ≤ 2 * (v ^ 6 / (9 * α)) + 2 * (4 / 3 * (v ^ 4 / α)) ^ 2 := by
    have hsq : u ^ 2 ≤ 2 * (v ^ 3 / (3 * Real.sqrt α)) ^ 2 + 2 * (α * r) ^ 2 := by
      dsimp only [u]; nlinarith [sq_nonneg (v ^ 3 / (3 * Real.sqrt α) - α * r)]
    have h1 : (v ^ 3 / (3 * Real.sqrt α)) ^ 2 = v ^ 6 / (9 * α) := by
      rw [div_pow, mul_pow, Real.sq_sqrt hα_pos.le]; ring
    have h2 : (α * r) ^ 2 ≤ (4 / 3 * (v ^ 4 / α)) ^ 2 := by
      rw [← sq_abs (α * r)]
      exact pow_le_pow_left₀ (abs_nonneg _) hαr_abs 2
    linarith
  have hu_sq_plus : u ^ 2 + |α * r| ≤ 3 * (v ^ 4 + v ^ 6) / α := by
    have h2r : (4 / 3 * (v ^ 4 / α)) ^ 2 ≤ (4 / 9 : ℝ) * (v ^ 4 / α) := by
      have hsq : (v ^ 4 / α) ^ 2 ≤ (1 / 4 : ℝ) * (v ^ 4 / α) := by
        have hnn : 0 ≤ v ^ 4 / α := by positivity
        nlinarith
      calc
        (4 / 3 * (v ^ 4 / α)) ^ 2 = (16 / 9 : ℝ) * (v ^ 4 / α) ^ 2 := by ring
        _ ≤ (16 / 9 : ℝ) * ((1 / 4 : ℝ) * (v ^ 4 / α)) := by gcongr
        _ = (4 / 9 : ℝ) * (v ^ 4 / α) := by ring
    calc
      u ^ 2 + |α * r|
          ≤ 2 * (v ^ 6 / (9 * α)) + 2 * ((4 / 9 : ℝ) * (v ^ 4 / α)) + 4 / 3 * (v ^ 4 / α) := by
            linarith
      _ = (20 / 9 : ℝ) * (v ^ 4 / α) + (2 / 9 : ℝ) * (v ^ 6 / α) := by ring
      _ ≤ 3 * (v ^ 4 + v ^ 6) / α := by
        have hv4_nn : 0 ≤ v ^ 4 / α := by positivity
        have hv6_nn : 0 ≤ v ^ 6 / α := by positivity
        linarith [show 3 * (v ^ 4 + v ^ 6) / α = 3 * (v ^ 4 / α) + 3 * (v ^ 6 / α) by ring]
  have hsplit_exp : α * (Real.log (1 + y) - y - y ^ 2 / 2) = -v ^ 2 + u := by
    have hsq_y : α * y ^ 2 = v ^ 2 := by
      dsimp only [y]; rw [div_pow, Real.sq_sqrt hα_pos.le]; field_simp [hα_pos.ne']
    have hcu_y : α * (y ^ 3 / 3) = v ^ 3 / (3 * Real.sqrt α) := by
      dsimp only [y]
      rw [div_pow, show (Real.sqrt α) ^ 3 = Real.sqrt α ^ 2 * Real.sqrt α by ring,
        Real.sq_sqrt hα_pos.le]
      field_simp [hα_pos.ne']
    dsimp only [u, r]
    linear_combination -hsq_y + hcu_y
  rw [hsplit_exp, Real.exp_add, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hdiff : |Real.exp u - (1 + v ^ 3 / (3 * Real.sqrt α))| ≤ u ^ 2 + |α * r| := by
    calc
      |Real.exp u - (1 + v ^ 3 / (3 * Real.sqrt α))|
          = |(Real.exp u - 1 - u) + α * r| := by congr 1; dsimp only [u]; ring
      _ ≤ |Real.exp u - 1 - u| + |α * r| := abs_add_le _ _
      _ ≤ u ^ 2 + |α * r| := add_le_add hexp_u le_rfl
  calc
    Real.exp (-v ^ 2) * |Real.exp u - (1 + v ^ 3 / (3 * Real.sqrt α))|
        ≤ Real.exp (-v ^ 2) * (u ^ 2 + |α * r|) :=
          mul_le_mul_of_nonneg_left hdiff (Real.exp_pos _).le
    _ ≤ Real.exp (-v ^ 2) * (3 * (v ^ 4 + v ^ 6) / α) :=
          mul_le_mul_of_nonneg_left hu_sq_plus (Real.exp_pos _).le
    _ = 3 * Real.exp (-v ^ 2) * (v ^ 4 + v ^ 6) / α := by ring

private lemma outer_tail_error_le {α s₀ t τ v : ℝ} (hα : 64 ≤ α) (hv : α ^ (1 / 6 : ℝ) < |v|) :
    |(if -Real.sqrt α < v then
        Real.exp (α * (Real.log (1 + v / Real.sqrt α) - v / Real.sqrt α -
          (v / Real.sqrt α) ^ 2 / 2)) * Real.cos (s₀ * t + τ * v)
      else 0) -
        Real.exp (-v ^ 2) * (1 + (1 / (3 * Real.sqrt α)) * v ^ 3) * Real.cos (s₀ * t + τ * v)| ≤
      4224 * Real.exp (-v ^ 2 / 4) / α := by
  have hα_pos : 0 < α := by linarith
  have hv_sq : α ^ (1 / 3 : ℝ) ≤ v ^ 2 := by
    have hR2 : (α ^ (1 / 6 : ℝ)) ^ 2 = α ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast (α ^ (1 / 6 : ℝ)) 2, ← Real.rpow_mul hα_pos.le]; congr 1; norm_num
    rw [← hR2, ← sq_abs v]
    exact pow_le_pow_left₀ (by positivity) hv.le 2
  have hexp_tail : Real.exp (-v ^ 2 / 2) ≤ (384 / α) * Real.exp (-v ^ 2 / 4) := by
    have hsplit : Real.exp (-v ^ 2 / 2) = Real.exp (-v ^ 2 / 4) * Real.exp (-v ^ 2 / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, mul_comm (384 / α)]
    exact mul_le_mul_of_nonneg_left
      ((Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_rpow_one_third_div_four_le hα_pos))
      (Real.exp_pos _).le
  have h1 : |if -Real.sqrt α < v then
      Real.exp (α * (Real.log (1 + v / Real.sqrt α) - v / Real.sqrt α -
        (v / Real.sqrt α) ^ 2 / 2)) * Real.cos (s₀ * t + τ * v) else 0| ≤
      (384 / α) * Real.exp (-v ^ 2 / 4) := by
    split_ifs with hgt
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact ((mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le).trans
        (by simpa using exp_alpha_h_le hα_pos hgt)).trans hexp_tail
    · rw [abs_zero]; positivity
  have h2 : |Real.exp (-v ^ 2) * (1 + (1 / (3 * Real.sqrt α)) * v ^ 3) *
      Real.cos (s₀ * t + τ * v)| ≤ (3840 / α) * Real.exp (-v ^ 2 / 4) := by
    have hv4_exp : v ^ 4 * Real.exp (-v ^ 2 / 2) ≤ 8 := by
      have hterm : (v ^ 2 / 2) ^ 2 / (2 ! : ℝ) ≤ Real.exp (v ^ 2 / 2) :=
        (Finset.single_le_sum (f := fun i ↦ (v ^ 2 / 2) ^ i / (i ! : ℝ)) (fun i _ ↦ by positivity)
          (Finset.mem_range.mpr (by decide))).trans (Real.sum_le_exp_of_nonneg (by positivity) 3)
      norm_num [Nat.factorial] at hterm
      rw [show -v ^ 2 / 2 = -(v ^ 2 / 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_iff₀ (Real.exp_pos _)]
      linarith
    have hv3_le : |v| ^ 3 ≤ 1 + v ^ 4 := by
      have h4eq : |v| ^ 4 = v ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      rcases le_total |v| 1 with hv1 | hv1
      · linarith [pow_le_one₀ (abs_nonneg v) hv1 (n := 3), pow_nonneg (sq_nonneg v) 2]
      · have hle : |v| ^ 3 ≤ |v| ^ 4 := pow_le_pow_right₀ hv1 (by decide)
        linarith [h4eq]
    have hpoly : (1 + |v| ^ 3) * Real.exp (-v ^ 2 / 2) ≤ 10 := by
      have hexp_le1 : Real.exp (-v ^ 2 / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [sq_nonneg v])
      calc
        (1 + |v| ^ 3) * Real.exp (-v ^ 2 / 2) ≤ (2 + v ^ 4) * Real.exp (-v ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (by linarith [hv3_le]) (Real.exp_pos _).le
        _ = 2 * Real.exp (-v ^ 2 / 2) + v ^ 4 * Real.exp (-v ^ 2 / 2) := by ring
        _ ≤ 2 * 1 + 8 := add_le_add (by linarith) hv4_exp
        _ = 10 := by norm_num
    have h3sqrt : 1 ≤ 3 * Real.sqrt α := by
      have h8 : (8 : ℝ) ≤ Real.sqrt α := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8), show (8 : ℝ) ^ 2 = 64 by norm_num]
        exact Real.sqrt_le_sqrt hα
      linarith
    have hlin : |1 + (1 / (3 * Real.sqrt α)) * v ^ 3| ≤ 1 + |v| ^ 3 :=
      (abs_add_le _ _).trans (by
        rw [abs_one, abs_mul, abs_of_pos (by positivity), abs_pow]
        have h1div : 1 / (3 * Real.sqrt α) ≤ 1 := div_le_one_of_le₀ h3sqrt (by positivity)
        have hmul : 1 / (3 * Real.sqrt α) * |v| ^ 3 ≤ 1 * |v| ^ 3 :=
          mul_le_mul_of_nonneg_right h1div (pow_nonneg (abs_nonneg v) 3)
        linarith)
    calc
      |Real.exp (-v ^ 2) * (1 + (1 / (3 * Real.sqrt α)) * v ^ 3) * Real.cos (s₀ * t + τ * v)|
          = Real.exp (-v ^ 2) * |1 + (1 / (3 * Real.sqrt α)) * v ^ 3| *
              |Real.cos (s₀ * t + τ * v)| := by
            rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.exp (-v ^ 2) * (1 + |v| ^ 3) * 1 := by gcongr; exact Real.abs_cos_le_one _
      _ = ((1 + |v| ^ 3) * Real.exp (-v ^ 2 / 2)) * Real.exp (-v ^ 2 / 2) := by
          rw [mul_one, show Real.exp (-v ^ 2) = Real.exp (-v ^ 2 / 2) * Real.exp (-v ^ 2 / 2) by
            rw [← Real.exp_add]; congr 1; ring]
          ring
      _ ≤ 10 * Real.exp (-v ^ 2 / 2) := by gcongr
      _ ≤ 10 * ((384 / α) * Real.exp (-v ^ 2 / 4)) := by gcongr
      _ = (3840 / α) * Real.exp (-v ^ 2 / 4) := by ring
  calc
    |(if -Real.sqrt α < v then
        Real.exp (α * (Real.log (1 + v / Real.sqrt α) - v / Real.sqrt α -
          (v / Real.sqrt α) ^ 2 / 2)) * Real.cos (s₀ * t + τ * v)
      else 0) -
        Real.exp (-v ^ 2) * (1 + (1 / (3 * Real.sqrt α)) * v ^ 3) * Real.cos (s₀ * t + τ * v)|
        ≤ |if -Real.sqrt α < v then
            Real.exp (α * (Real.log (1 + v / Real.sqrt α) - v / Real.sqrt α -
              (v / Real.sqrt α) ^ 2 / 2)) * Real.cos (s₀ * t + τ * v) else 0| +
          |Real.exp (-v ^ 2) * (1 + (1 / (3 * Real.sqrt α)) * v ^ 3) *
            Real.cos (s₀ * t + τ * v)| := abs_sub _ _
    _ ≤ (384 / α) * Real.exp (-v ^ 2 / 4) + (3840 / α) * Real.exp (-v ^ 2 / 4) :=
          add_le_add h1 h2
    _ = 4224 * Real.exp (-v ^ 2 / 4) / α := by ring

/-- Uniform Laplace-method large-shape asymptotic expansion of the Nakagami cosine integral:
for every `M ≥ 0`, there exist `α₀ > 0` and `C > 0` such that for all `α ≥ α₀`, `A > 0`, and
`t : ℝ` with `|t / √(2 * A)| ≤ M`, letting `s₀ := √(α / (2 * A))`,
`|∫ x, cos (t * x) ∂nakagamiMeasure ((α + 1) / 2) ((α + 1) / (2 * A)) -`
`exp (-(s₀ ^ 2 * t ^ 2) / (4 * α)) *`
`(cos (s₀ * t) + (1 / (12 * α)) * (s₀ * t) * (s₀ ^ 2 * t ^ 2 / (2 * α) - 3) * sin (s₀ * t))| ≤`
`(C / α) * exp (-(s₀ ^ 2 * t ^ 2) / (4 * α))`. -/
theorem integral_cos_mul_nakagamiMeasure_asymptotic {M : ℝ} (hM : 0 ≤ M) :
    ∃ α₀ > 0, ∃ C > 0, ∀ α ≥ α₀, ∀ A > 0, ∀ t : ℝ,
      |t / Real.sqrt (2 * A)| ≤ M →
      let s₀ := Real.sqrt (α / (2 * A))
      |∫ x, Real.cos (t * x) ∂TauCeti.Probability.nakagamiMeasure
          ((α + 1) / 2) ((α + 1) / (2 * A)) -
        Real.exp (-(s₀ ^ 2 * t ^ 2) / (4 * α)) *
          (Real.cos (s₀ * t) +
            (1 / (12 * α)) * (s₀ * t) * (s₀ ^ 2 * t ^ 2 / (2 * α) - 3) * Real.sin (s₀ * t))| ≤
        (C / α) * Real.exp (-(s₀ ^ 2 * t ^ 2) / (4 * α)) := by
  let C_in : ℝ := 3 * ∫ v : ℝ, Real.exp (-v ^ 2) * (v ^ 4 + v ^ 6)
  let C_tail : ℝ := 4224 * ∫ v : ℝ, Real.exp (-v ^ 2 / 4)
  have hC_in_pos : 0 ≤ C_in := mul_nonneg (by norm_num) (integral_nonneg fun v ↦ by positivity)
  have hC_tail_pos : 0 < C_tail := by
    have hint_g : ∫ v : ℝ, Real.exp (-v ^ 2 / 4) = 2 * Real.sqrt Real.pi := by
      have h := integral_gaussian (1 / 4 : ℝ)
      have harg : (fun v : ℝ ↦ Real.exp (-v ^ 2 / 4)) =
          fun v : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * v ^ 2) := funext fun v ↦ by ring_nf
      rw [harg, h, show Real.pi / (1 / 4 : ℝ) = 4 * Real.pi by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    dsimp only [C_tail]; rw [hint_g]; positivity
  let C_tot : ℝ := Real.sqrt 2 + (C_in + C_tail) / Real.sqrt Real.pi
  have hC_tot_pos : 0 < C_tot := by positivity
  refine ⟨64, by norm_num, C_tot * Real.exp (M ^ 2 / 4), by positivity, fun α hα A hA t ht ↦ ?_⟩
  intro s₀
  have hα_pos : 0 < α := by linarith
  have hsqrtα : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα_pos
  have hsqrtπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  set τ : ℝ := t / Real.sqrt (2 * A)
  set P : ℝ := 2 * (α / 2) ^ ((α + 1) / 2) * Real.exp (-α / 2) /
    (Real.sqrt α * Real.Gamma ((α + 1) / 2))
  let F_ex : ℝ → ℝ := fun v ↦
    if -Real.sqrt α < v then
      Real.exp (α * (Real.log (1 + v / Real.sqrt α) - v / Real.sqrt α -
        (v / Real.sqrt α) ^ 2 / 2)) * Real.cos (s₀ * t + τ * v)
    else 0
  let F_ap : ℝ → ℝ := fun v ↦
    Real.exp (-v ^ 2) * (1 + (1 / (3 * Real.sqrt α)) * v ^ 3) * Real.cos (s₀ * t + τ * v)
  have hshift := integral_cos_mul_nakagamiMeasure_shift hα_pos hA t
  change ∫ x, Real.cos (t * x) ∂TauCeti.Probability.nakagamiMeasure ((α + 1) / 2)
      ((α + 1) / (2 * A)) = P * ∫ v : ℝ, F_ex v at hshift
  have h_tau_sq : -(s₀ ^ 2 * t ^ 2) / (4 * α) = -τ ^ 2 / 4 := by
    dsimp only [s₀, τ]
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hα_pos.ne', hA.ne']
  have h_sin_coeff :
      -((1 / (3 * Real.sqrt α)) * (3 * τ / 4 - τ ^ 3 / 8)) =
        (1 / (12 * α)) * (s₀ * t) * (s₀ ^ 2 * t ^ 2 / (2 * α) - 3) := by
    have hτ_eq : τ = s₀ * t / Real.sqrt α := by
      dsimp only [s₀, τ]; rw [Real.sqrt_div hα_pos.le]
      field_simp [hsqrtα.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * A)).ne']
    rw [hτ_eq, div_pow, show (Real.sqrt α) ^ 3 = Real.sqrt α ^ 2 * Real.sqrt α by ring,
      Real.sq_sqrt hα_pos.le]
    field_simp [hα_pos.ne', hsqrtα.ne']
    rw [Real.sq_sqrt hα_pos.le]; ring
  have hmain_eq : (1 / Real.sqrt Real.pi) * ∫ v : ℝ, F_ap v =
      Real.exp (-(s₀ ^ 2 * t ^ 2) / (4 * α)) *
        (Real.cos (s₀ * t) +
          (1 / (12 * α)) * (s₀ * t) * (s₀ ^ 2 * t ^ 2 / (2 * α) - 3) * Real.sin (s₀ * t)) := by
    rw [show (fun v : ℝ ↦ F_ap v) = fun v ↦
        Real.exp (-v ^ 2) * (1 + (1 / (3 * Real.sqrt α)) * v ^ 3) * Real.cos (s₀ * t + τ * v)
      from rfl, integral_exp_neg_sq_mul_cubic_cos, h_tau_sq]
    have hrew : Real.cos (s₀ * t) - 1 / (3 * Real.sqrt α) * (3 * τ / 4 - τ ^ 3 / 8) *
        Real.sin (s₀ * t) =
        Real.cos (s₀ * t) + (1 / (12 * α)) * (s₀ * t) * (s₀ ^ 2 * t ^ 2 / (2 * α) - 3) *
          Real.sin (s₀ * t) := by
      linear_combination (Real.sin (s₀ * t)) * h_sin_coeff
    rw [hrew]; field_simp [hsqrtπ.ne']
  have hF_ex_meas : Measurable F_ex :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop) measurable_const
  have h_half_int : Integrable (fun v : ℝ ↦ Real.exp (-v ^ 2 / 2)) volume := by
    simpa only [show ∀ v : ℝ, -(1 / 2 : ℝ) * v ^ 2 = -v ^ 2 / 2 from fun _ ↦ by ring] using
      integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hF_ex_bd : ∀ v : ℝ, ‖F_ex v‖ ≤ Real.exp (-v ^ 2 / 2) := fun v ↦ by
    dsimp only [F_ex]
    split_ifs with hv
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le).trans
        (by simpa using exp_alpha_h_le hα_pos hv)
    · rw [norm_zero]; exact (Real.exp_pos _).le
  have hF_ex_int : Integrable F_ex volume :=
    h_half_int.mono' hF_ex_meas.aestronglyMeasurable (Eventually.of_forall hF_ex_bd)
  have h_quarter_int : Integrable (fun v : ℝ ↦ Real.exp (-v ^ 2 / 4)) volume := by
    simpa only [show ∀ v : ℝ, -(1 / 4 : ℝ) * v ^ 2 = -v ^ 2 / 4 from fun _ ↦ by ring] using
      integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
  have hF_ap_int : Integrable F_ap volume := by
    have hdom := (integrable_abs_pow_mul_exp_neg_mul_sq 0 one_pos).add
      ((integrable_abs_pow_mul_exp_neg_mul_sq 3 one_pos).const_mul (1 / (3 * Real.sqrt α)))
    refine hdom.mono' (by fun_prop : Continuous F_ap).aestronglyMeasurable
      (Eventually.of_forall fun v ↦ ?_)
    dsimp only [F_ap]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hlin : |1 + 1 / (3 * Real.sqrt α) * v ^ 3| ≤ 1 + 1 / (3 * Real.sqrt α) * |v| ^ 3 :=
      (abs_add_le _ _).trans (by rw [abs_one, abs_mul, abs_of_pos (by positivity), abs_pow])
    calc
      Real.exp (-v ^ 2) * |1 + 1 / (3 * Real.sqrt α) * v ^ 3| * |Real.cos (s₀ * t + τ * v)|
          ≤ Real.exp (-v ^ 2) * (1 + 1 / (3 * Real.sqrt α) * |v| ^ 3) * 1 := by
            gcongr; exact Real.abs_cos_le_one _
      _ = |v| ^ 0 * Real.exp (-1 * v ^ 2) +
            1 / (3 * Real.sqrt α) * (|v| ^ 3 * Real.exp (-1 * v ^ 2)) := by simp; ring
  have h_in_int : Integrable (fun v : ℝ ↦ Real.exp (-v ^ 2) * (v ^ 4 + v ^ 6)) volume := by
    refine ((integrable_abs_pow_mul_exp_neg_mul_sq 4 one_pos).add
      (integrable_abs_pow_mul_exp_neg_mul_sq 6 one_pos)).congr (Eventually.of_forall fun v ↦ ?_)
    have h4 : |v| ^ 4 = v ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    have h6 : |v| ^ 6 = v ^ 6 := by
      rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, sq_abs, ← pow_mul]
    simp only [Pi.add_apply, h4, h6, neg_one_mul]; ring
  let err_dom : ℝ → ℝ := fun v ↦
    (3 * (Real.exp (-v ^ 2) * (v ^ 4 + v ^ 6)) + 4224 * Real.exp (-v ^ 2 / 4)) / α
  have herr_int : Integrable err_dom volume :=
    ((h_in_int.const_mul 3).add (h_quarter_int.const_mul 4224)).div_const α
  have herr_bd : ∀ v : ℝ, ‖F_ex v - F_ap v‖ ≤ err_dom v := fun v ↦ by
    rw [Real.norm_eq_abs]
    by_cases hv : |v| ≤ α ^ (1 / 6 : ℝ)
    · obtain ⟨hv_gt, hin⟩ := inner_exp_error_le hα hv
      have hF_ex_val : F_ex v =
          Real.exp (α * (Real.log (1 + v / Real.sqrt α) - v / Real.sqrt α -
            (v / Real.sqrt α) ^ 2 / 2)) * Real.cos (s₀ * t + τ * v) :=
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hv_gt))
      rw [hF_ex_val]
      dsimp only [F_ap]
      rw [← sub_mul, abs_mul]
      have h2 : 3 * Real.exp (-v ^ 2) * (v ^ 4 + v ^ 6) / α ≤ err_dom v := by
        dsimp only [err_dom]
        rw [add_div, mul_assoc 3 (Real.exp (-v ^ 2)) (v ^ 4 + v ^ 6)]
        exact le_add_of_nonneg_right (by positivity)
      have h1_eq : Real.exp (-v ^ 2) * (1 + 1 / (3 * Real.sqrt α) * v ^ 3) =
          Real.exp (-v ^ 2) * (1 + v ^ 3 / (3 * Real.sqrt α)) := by ring
      calc
        |Real.exp (α * (Real.log (1 + v / Real.sqrt α) - v / Real.sqrt α -
              (v / Real.sqrt α) ^ 2 / 2)) -
              Real.exp (-v ^ 2) * (1 + 1 / (3 * Real.sqrt α) * v ^ 3)| *
              |Real.cos (s₀ * t + τ * v)|
            ≤ |Real.exp (α * (Real.log (1 + v / Real.sqrt α) - v / Real.sqrt α -
                (v / Real.sqrt α) ^ 2 / 2)) -
                Real.exp (-v ^ 2) * (1 + 1 / (3 * Real.sqrt α) * v ^ 3)| :=
              mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one (s₀ * t + τ * v))
        _ = |Real.exp (α * (Real.log (1 + v / Real.sqrt α) - v / Real.sqrt α -
                (v / Real.sqrt α) ^ 2 / 2)) -
                Real.exp (-v ^ 2) * (1 + v ^ 3 / (3 * Real.sqrt α))| := by rw [h1_eq]
        _ ≤ 3 * Real.exp (-v ^ 2) * (v ^ 4 + v ^ 6) / α := hin
        _ ≤ err_dom v := h2
    · exact (outer_tail_error_le hα (lt_of_not_ge hv)).trans (by
        dsimp only [err_dom]; rw [add_div]; exact le_add_of_nonneg_left (by positivity))
  have herr_int_le : |(∫ v : ℝ, F_ex v) - ∫ v : ℝ, F_ap v| ≤ (C_in + C_tail) / α := by
    have herr_eval : ∫ v : ℝ, err_dom v = (C_in + C_tail) / α := by
      dsimp only [err_dom, C_in, C_tail]
      rw [integral_div, integral_add (h_in_int.const_mul 3) (h_quarter_int.const_mul 4224),
        integral_const_mul, integral_const_mul]
    rw [← integral_sub hF_ex_int hF_ap_int, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono (hF_ex_int.sub hF_ap_int).norm herr_int herr_bd).trans_eq herr_eval)
  have hF_ex_norm : |∫ v : ℝ, F_ex v| ≤ Real.sqrt (2 * Real.pi) := by
    have hgauss : ∫ v : ℝ, Real.exp (-v ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
      simpa only [neg_mul, one_div, show ∀ v : ℝ, -((2 : ℝ)⁻¹ * v ^ 2) = -v ^ 2 / 2 from
        fun _ ↦ by ring, div_inv_eq_mul, mul_comm Real.pi 2] using integral_gaussian (1 / 2 : ℝ)
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm F_ex).trans
      ((integral_mono hF_ex_int.norm h_half_int hF_ex_bd).trans_eq hgauss)
  have hstirl := stirling_nakagami_prefactor_bound (by linarith : 1 ≤ α)
  have hterm1_bd : |(Real.sqrt Real.pi * P - 1) * ((1 / Real.sqrt Real.pi) * ∫ v : ℝ, F_ex v)| ≤
      Real.sqrt 2 / α := by
    rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hsqrtπ)]
    have hratio : (1 / Real.sqrt Real.pi) * |∫ v : ℝ, F_ex v| ≤ Real.sqrt 2 := by
      calc
        (1 / Real.sqrt Real.pi) * |∫ v : ℝ, F_ex v|
            ≤ (1 / Real.sqrt Real.pi) * Real.sqrt (2 * Real.pi) := by gcongr
        _ = Real.sqrt 2 := by rw [Real.sqrt_mul zero_le_two]; field_simp [hsqrtπ.ne']
    exact (mul_le_mul hstirl hratio (by positivity) (by positivity)).trans_eq (by ring)
  have hterm2_bd : |(1 / Real.sqrt Real.pi) * ((∫ v : ℝ, F_ex v) - ∫ v : ℝ, F_ap v)| ≤
      ((C_in + C_tail) / Real.sqrt Real.pi) / α := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hsqrtπ)]
    calc
      (1 / Real.sqrt Real.pi) * |(∫ v : ℝ, F_ex v) - ∫ v : ℝ, F_ap v|
          ≤ (1 / Real.sqrt Real.pi) * ((C_in + C_tail) / α) := by gcongr
      _ = ((C_in + C_tail) / Real.sqrt Real.pi) / α := by ring
  have hdecomp : P * (∫ v : ℝ, F_ex v) - (1 / Real.sqrt Real.pi) * ∫ v : ℝ, F_ap v =
      (Real.sqrt Real.pi * P - 1) * ((1 / Real.sqrt Real.pi) * ∫ v : ℝ, F_ex v) +
        (1 / Real.sqrt Real.pi) * ((∫ v : ℝ, F_ex v) - ∫ v : ℝ, F_ap v) := by
    field_simp [hsqrtπ.ne']; ring
  have htot :
      |∫ x, Real.cos (t * x) ∂TauCeti.Probability.nakagamiMeasure
          ((α + 1) / 2) ((α + 1) / (2 * A)) -
        Real.exp (-(s₀ ^ 2 * t ^ 2) / (4 * α)) *
          (Real.cos (s₀ * t) +
            (1 / (12 * α)) * (s₀ * t) * (s₀ ^ 2 * t ^ 2 / (2 * α) - 3) * Real.sin (s₀ * t))| ≤
        C_tot / α := by
    rw [hshift, ← hmain_eq]
    have hdiff_eq : P * (∫ v : ℝ, F_ex v) - 1 / Real.sqrt Real.pi * (∫ v : ℝ, F_ap v) =
        (Real.sqrt Real.pi * P - 1) * ((1 / Real.sqrt Real.pi) * ∫ v : ℝ, F_ex v) +
          (1 / Real.sqrt Real.pi) * ((∫ v : ℝ, F_ex v) - ∫ v : ℝ, F_ap v) := hdecomp
    rw [hdiff_eq]
    exact (abs_add_le _ _).trans
      ((add_le_add hterm1_bd hterm2_bd).trans_eq (by dsimp only [C_tot]; ring))
  have hexp_abs : 1 ≤ Real.exp (M ^ 2 / 4) * Real.exp (-(s₀ ^ 2 * t ^ 2) / (4 * α)) := by
    rw [h_tau_sq, ← Real.exp_add, Real.one_le_exp_iff]
    have hsq : τ ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs τ, ← sq_abs M, abs_of_nonneg hM]; exact pow_le_pow_left₀ (abs_nonneg τ) ht 2
    linarith
  calc
    |∫ x, Real.cos (t * x) ∂TauCeti.Probability.nakagamiMeasure
          ((α + 1) / 2) ((α + 1) / (2 * A)) -
        Real.exp (-(s₀ ^ 2 * t ^ 2) / (4 * α)) *
          (Real.cos (s₀ * t) +
            (1 / (12 * α)) * (s₀ * t) * (s₀ ^ 2 * t ^ 2 / (2 * α) - 3) * Real.sin (s₀ * t))|
        ≤ (C_tot / α) * 1 := by linarith
    _ ≤ (C_tot / α) * (Real.exp (M ^ 2 / 4) * Real.exp (-(s₀ ^ 2 * t ^ 2) / (4 * α))) :=
        mul_le_mul_of_nonneg_left hexp_abs (by positivity)
    _ = (C_tot * Real.exp (M ^ 2 / 4) / α) * Real.exp (-(s₀ ^ 2 * t ^ 2) / (4 * α)) := by ring

/-! ### 4. Concrete specializations and boundary sharpness -/

/-- Zero-frequency evaluation of the Nakagami cosine integral for `0 < m` and `0 < Ω`. -/
theorem integral_cos_mul_nakagamiMeasure_zero {m Ω : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) :
    ∫ x, Real.cos (0 * x) ∂TauCeti.Probability.nakagamiMeasure m Ω = 1 := by
  rw [integral_cos_mul_nakagamiMeasure hm hΩ 0]
  simp

/-- Zero-frequency evaluation of the Nakagami sine integral for all parameters `m, Ω : ℝ`. -/
theorem integral_sin_mul_nakagamiMeasure_zero (m Ω : ℝ) :
    ∫ x, Real.sin (0 * x) ∂TauCeti.Probability.nakagamiMeasure m Ω = 0 := by
  simp

/-- Zero-frequency evaluation of the Nakagami characteristic function for `0 < m` and `0 < Ω`. -/
theorem charFun_nakagamiMeasure_zero {m Ω : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) :
    charFun (TauCeti.Probability.nakagamiMeasure m Ω) 0 = 1 := by
  rw [charFun_nakagamiMeasure hm hΩ 0]
  simp

/-- Specialization of the Nakagami cosine integral to the Rayleigh distribution `rayleighMeasure σ`
(`m = 1`, `Ω = 2 * σ ^ 2`) for `0 < σ`. -/
theorem integral_cos_mul_rayleighMeasure {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    ∫ x, Real.cos (t * x) ∂rayleighMeasure σ = Real.kummerM 1 (1 / 2) (-(σ * t) ^ 2 / 2) := by
  rw [rayleighMeasure_eq_nakagamiMeasure hσ,
    integral_cos_mul_nakagamiMeasure one_pos (by positivity) t]
  congr 1
  ring

/-- Closed-form elementary evaluation of the Rayleigh sine integral for `0 < σ`:
`∫ x, Real.sin (t * x) ∂rayleighMeasure σ = t * σ * √(π / 2) * Real.exp (-(σ * t) ^ 2 / 2)`. -/
theorem integral_sin_mul_rayleighMeasure {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    ∫ x, Real.sin (t * x) ∂rayleighMeasure σ =
      t * σ * Real.sqrt (Real.pi / 2) * Real.exp (-(σ * t) ^ 2 / 2) := by
  rw [rayleighMeasure_eq_nakagamiMeasure hσ,
    integral_sin_mul_nakagamiMeasure one_pos (by positivity) t]
  have hΓ : Real.Gamma (1 + 1 / 2) / Real.Gamma 1 = Real.sqrt Real.pi / 2 := by
    rw [Real.Gamma_one, div_one, add_comm (1 : ℝ) (1 / 2),
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hsqrt : Real.sqrt (2 * σ ^ 2 / 1) = Real.sqrt 2 * σ := by
    rw [div_one, Real.sqrt_mul zero_le_two, Real.sqrt_sq hσ.le]
  have harg : -(2 * σ ^ 2 / 1) * t ^ 2 / 4 = -(σ * t) ^ 2 / 2 := by ring
  have hk : Real.kummerM (1 + 1 / 2 : ℝ) (3 / 2) (-(σ * t) ^ 2 / 2) =
      Real.exp (-(σ * t) ^ 2 / 2) := by
    rw [show (1 + 1 / 2 : ℝ) = 3 / 2 by norm_num]
    exact Real.kummerM_self (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) _
  rw [hΓ, hsqrt, harg, hk]
  have hpi : Real.sqrt 2 * (Real.sqrt Real.pi / 2) = Real.sqrt (Real.pi / 2) := by
    rw [Real.sqrt_div Real.pi_pos.le]
    have h2 : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt zero_le_two).symm
    conv_lhs => rhs; rhs; rw [h2]
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
  calc
    t * (Real.sqrt 2 * σ) * (Real.sqrt Real.pi / 2) * Real.exp (-(σ * t) ^ 2 / 2)
        = t * σ * (Real.sqrt 2 * (Real.sqrt Real.pi / 2)) * Real.exp (-(σ * t) ^ 2 / 2) := by ring
    _ = t * σ * Real.sqrt (Real.pi / 2) * Real.exp (-(σ * t) ^ 2 / 2) := by rw [hpi]

/-- Specialization of the Nakagami cosine integral to the half-normal case `m = 1 / 2`,
`Ω = σ ^ 2` (`0 < σ`), recovering the Gaussian characteristic function `exp (-(σ * t) ^ 2 / 2)`. -/
theorem integral_cos_mul_nakagamiMeasure_one_half {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    ∫ x, Real.cos (t * x) ∂TauCeti.Probability.nakagamiMeasure (1 / 2) (σ ^ 2) =
      Real.exp (-(σ * t) ^ 2 / 2) := by
  rw [integral_cos_mul_nakagamiMeasure (by norm_num) (sq_pos_of_pos hσ) t,
    show -(σ ^ 2 / (1 / 2 : ℝ)) * t ^ 2 / 4 = -(σ * t) ^ 2 / 2 by ring]
  exact Real.kummerM_self (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) _

/-- Boundary sharpness witness: at the invalid shape `m = 0` (`nakagamiMeasure 0 1 = 0`), the
cosine integral vanishes identically and separates from the probability-range formula. -/
theorem integral_cos_mul_nakagamiMeasure_nonpos_param (t : ℝ) :
    (∫ x, Real.cos (t * x) ∂TauCeti.Probability.nakagamiMeasure 0 1 = 0) ∧
      (∫ x, Real.cos (0 * x) ∂TauCeti.Probability.nakagamiMeasure 0 1 ≠
        Real.kummerM 0 (1 / 2) (-(1 / 0 : ℝ) * 0 ^ 2 / 4)) := by
  simp [TauCeti.Probability.nakagamiMeasure_of_not_pos]

end ProbabilityTheory
