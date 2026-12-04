/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Probabilistic.Core.TuranKubiliusInequality
public import PaperLib.NumberTheory.Probabilistic.ErdosKacHalaszMoments.ErdosKacMoments

import PaperLib.NumberTheory.Probabilistic.TuranKubiliusHalaszDelan.TuranKubiliusMoments
import PaperLib.NumberTheory.SelbergDelange.Cofactor
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Analysis.SpecialFunctions.Exp.ImaginaryTaylor
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Erdős–Kac Central Limit Theorem and Delange–Wintner Mean Values

This module establishes, unconditionally under standard Lean axioms, two classical pillars of
probabilistic and multiplicative analytic number theory:

1. **Method-of-moments weak convergence and the Erdős–Kac CLT**: convergence of all polynomial
   moments to standard Gaussian moments implies weak convergence to `gaussianReal 0 1` via Lévy's
   continuity theorem and imaginary-exponential Taylor bounds, yielding the Erdős–Kac central limit
   theorem (both as weak convergence of empirical measures and as pointwise CDF / natural-density
   limits) for bounded strongly additive functions and for `ω(n)`;
2. **Wintner convolution and Delange–Selberg–Wintner Euler product mean values**: continuous-`x`
   Wintner convolution limits over `ℂ` and `ℝ`, the Delange–Selberg–Wintner Euler product theorem
   for `1`-bounded multiplicative functions, the Erdős–Wintner characteristic-function limit for
   strongly additive functions, and the asymptotic density `6 / π ^ 2` of squarefree integers.

## Main results

- `PaperLib.NumberTheory.Probabilistic.tendsto_gaussian_of_tendsto_moments`: weak convergence of
  probability measures on `ℝ` to `gaussianReal 0 1` from convergence of all integer moments.
- `PaperLib.NumberTheory.Probabilistic.erdosKac_truncatedAdditive_tendstoInDistribution`: weak
  convergence of the Granville–Soundararajan truncated additive model to `gaussianReal 0 1`.
- `PaperLib.NumberTheory.Probabilistic.erdosKac_stronglyAdditive_centralLimit`,
  `PaperLib.NumberTheory.Probabilistic.erdosKac_stronglyAdditive_centralLimit_cdf`,
  `PaperLib.NumberTheory.Probabilistic.erdosKac_stronglyAdditive_centralLimit_cdf_div_x`: the
  Erdős–Kac central limit theorem for bounded strongly additive functions with diverging variance.
- `PaperLib.NumberTheory.Probabilistic.erdosKac_omega_centralLimit_normalLaw`,
  `PaperLib.NumberTheory.Probabilistic.erdosKac_omega_centralLimit_cdf`,
  `PaperLib.NumberTheory.Probabilistic.erdosKac_omega_centralLimit_cdf_div_x`: the classical
  Erdős–Kac central limit theorem for `ω(n)` in weak convergence, CDF, and counting forms.
- `PaperLib.NumberTheory.Probabilistic.wintner_convolution_meanValue_atTop`,
  `PaperLib.NumberTheory.Probabilistic.wintner_convolution_meanValue_real_atTop`: continuous
  Wintner convolution mean-value theorems over `ℂ` and `ℝ`.
- `PaperLib.NumberTheory.Probabilistic.delangeSelberg_meanBoundedMultiplicative`: the
  Delange–Selberg–Wintner Euler product theorem for `1`-bounded multiplicative functions.
- `PaperLib.NumberTheory.Probabilistic.erdosWintner_stronglyAdditive_charFun_meanValue`: the
  Erdős–Wintner characteristic-function limit for strongly additive functions.
- `PaperLib.NumberTheory.Probabilistic.squarefreeIndicator_meanValue`: asymptotic density
  `6 / π ^ 2` of squarefree positive integers.

## References

* P. Erdős and M. Kac, *The Gaussian law of errors in the theory of additive number theoretic
  functions*, Amer. J. Math. 62 (1940), 738--742.
* A. Granville and K. Soundararajan, *Sieving and the Erdős–Kac theorem*, in Equidistribution in
  Number Theory, An Introduction, NATO Sci. Ser. II Math. Phys. Chem. 237, Springer (2007),
  15--27.
* P. Erdős and A. Wintner, *Additive arithmetical functions and statistical independence*, Amer.
  J. Math. 61 (1939), 713--721.
* H. Delange, *Sur les fonctions arithmétiques multiplicatives*, Ann. Sci. Éc. Norm. Supér. (3)
  78 (1961), 273--304.
* [P. Billingsley, *Convergence of Probability Measures*][billingsley1999], 2nd ed., Wiley, 1999.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, Cambridge Studies in
  Advanced Mathematics 46, Cambridge University Press, 1995.

## Tags

Erdos-Kac theorem, method of moments, Wintner convolution, Delange-Selberg theorem, Euler product,
additive arithmetic functions, probabilistic number theory
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open _root_.NumberTheory.ChakravalaErdosKac (centeredPrimeIndicator
  centeredPrimeIndicator_apply erdosKac_truncatedAdditive_allGaussianMoments_eq_integral
  erdosKac_truncatedAdditive_allGaussianMoments_of_cutoff granvilleCutoff
  integrable_uniformNatProbMeasure integral_uniformNatProbMeasure cdf_uniformNatProbMeasure
  charFun_uniformNatProbMeasure primeModelVariance primeModelVariance_apply
  primeModelVariance_nonneg primeSumVariance primeSumVariance_apply
  primeSumVariance_sub_primeModelVariance_le truncatedCenteredModel truncatedCenteredModel_apply
  uniformNatProbMeasure)
open _root_.NumberTheory.TuranKubilius (IsStronglyAdditiveArithFn
  turan_omega_second_moment_bound)
open _root_.NumberTheory.KneserKubiliusChamper (delangeHalasz_meanValue_boundedMultiplicative)
open scoped Nat Topology ArithmeticFunction.omega ArithmeticFunction.Moebius
  ArithmeticFunction.zeta

namespace PaperLib.NumberTheory.Probabilistic

/-! ### Private Asymptotic and Moment Helpers -/

private lemma tendsto_log_log_real :
    Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

private lemma tendsto_log_log_log_real :
    Tendsto (fun x : ℝ ↦ Real.log (Real.log (Real.log x))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_log_real

private lemma tendsto_rpow_inv_of_le_log3 {ψ : ℝ → ℝ} (hψ0 : ∀ᶠ x in atTop, 0 < ψ x)
    (hψle : ∀ᶠ x in atTop, ψ x ≤ Real.log (Real.log (Real.log x))) :
    Tendsto (fun x : ℝ ↦ x ^ (1 / ψ x)) atTop atTop := by
  refine (Real.tendsto_exp_atTop.comp (tendsto_atTop_mono' atTop ?_
    ((Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).atTop_div_const zero_lt_two))).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx0 ↦ Real.exp_log (Real.rpow_pos_of_pos hx0 _))
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_log_log_real.eventually_gt_atTop (1 : ℝ),
    hψ0, hψle] with x hx1 _ hψp hle
  have hL : 0 < Real.log x := Real.log_pos hx1
  have hsub := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL)
  rw [Real.log_sqrt hL.le] at hsub
  have hLLL : ψ x ≤ 2 * Real.sqrt (Real.log x) :=
    hle.trans ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
  change Real.sqrt (Real.log x) / 2 ≤ Real.log (x ^ (1 / ψ x))
  rw [Real.log_rpow (by linarith), one_div_mul_eq_div,
    show Real.sqrt (Real.log x) / 2 = Real.log x / (2 * Real.sqrt (Real.log x)) by
      rw [div_eq_div_iff two_ne_zero (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hL).ne')]
      nlinarith [Real.mul_self_sqrt hL.le]]
  exact div_le_div_of_nonneg_left hL.le hψp hLLL

private lemma tendsto_rpow_inv_pow_div_atTop {ψ : ℝ → ℝ} (hψ : Tendsto ψ atTop atTop) (k : ℕ) :
    Tendsto (fun x : ℝ ↦ (x ^ (1 / ψ x)) ^ k / x) atTop (𝓝 0) := by
  refine squeeze_zero' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦
      div_nonneg (pow_nonneg (Real.rpow_nonneg hx.le _) k) hx.le) ?_
    (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop :
      Tendsto (fun x : ℝ ↦ (1 : ℝ) / Real.sqrt x) atTop (𝓝 0))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hψ.eventually_ge_atTop (max (2 * (k : ℝ)) 1)]
    with x hx1 hψk
  have hx0 : 0 < x := by linarith
  have hψ0 : 0 < ψ x := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hψk)
  have hpow : (x ^ (1 / ψ x)) ^ k ≤ Real.sqrt x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, Real.sqrt_eq_rpow]
    refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
    rw [one_div, mul_comm, ← div_eq_mul_inv, div_le_div_iff₀ hψ0 two_pos]
    linarith [(le_max_left _ _).trans hψk]
  refine (div_le_div_of_nonneg_right hpow hx0.le).trans_eq ?_
  rw [div_eq_div_iff hx0.ne' (Real.sqrt_pos.mpr hx0).ne']
  nlinarith [Real.mul_self_sqrt hx0.le]

private lemma integral_pow_gaussianReal_zero_one (k : ℕ) :
    ∫ t : ℝ, t ^ k ∂(ProbabilityTheory.gaussianReal 0 1) =
      if Even k then ((k - 1 : ℕ)‼ : ℝ) else 0 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨m, rfl⟩ h), show m + m = 2 * m by omega]
    simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 m
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩))]
    simpa [ProbabilityTheory.centralMoment] using
      TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 m

private lemma abs_mertensSecondSum_sub_log_log_le {x : ℝ} (hx : 2 ≤ x) :
    |EulerProduct.mertensSecondSum x - Real.log (Real.log x)| ≤
      30 + |EulerProduct.meisselMertensConstant| := by
  have hm := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hx
  have hlogx : 0.5 ≤ Real.log x := by
    linarith [Real.log_le_log (by norm_num) hx, Real.log_two_gt_d9]
  have h15 : 15 / Real.log x ≤ 30 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have htri := abs_add_le (EulerProduct.mertensSecondSum x - Real.log (Real.log x) -
    EulerProduct.meisselMertensConstant) EulerProduct.meisselMertensConstant
  rw [sub_add_cancel] at htri
  linarith

private lemma mertensSecondSum_div_log_log_tendsto_one :
    Tendsto (fun x : ℝ ↦ EulerProduct.mertensSecondSum x / Real.log (Real.log x))
      atTop (𝓝 1) := by
  have hdiff : Tendsto (fun x : ℝ ↦
      (EulerProduct.mertensSecondSum x - Real.log (Real.log x)) / Real.log (Real.log x))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_log_log_real :
      Tendsto (fun x : ℝ ↦ (30 + |EulerProduct.meisselMertensConstant|) / Real.log (Real.log x))
        atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop (2 : ℝ),
      tendsto_log_log_real.eventually_gt_atTop (0 : ℝ)] with x hx2 hLL0
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hLL0]
    exact div_le_div_of_nonneg_right (abs_mertensSecondSum_sub_log_log_le hx2) hLL0.le
  refine ((hdiff.add (tendsto_const_nhds (x := (1 : ℝ)))).congr'
    (tendsto_log_log_real.eventually_gt_atTop (0 : ℝ) |>.mono fun _ hLL0 ↦
      by dsimp; rw [div_add_one hLL0.ne', sub_add_cancel])).trans_eq (by rw [zero_add])

/-! ### Weak Convergence via Moments and the Erdős–Kac Central Limit Theorem -/

private lemma doubleFactorial_mul_pow_two_mul_factorial (m : ℕ) :
    ((2 * m - 1 : ℕ)‼ : ℝ) * ((2 : ℝ) ^ m * (m ! : ℝ)) = ((2 * m)! : ℝ) := by
  rcases m with _ | m
  · norm_num
  · exact_mod_cast
      (show (2 * (m + 1) - 1)‼ * (2 ^ (m + 1) * (m + 1)!) = (2 * (m + 1))! by
        rw [← Nat.doubleFactorial_two_mul, mul_comm,
          show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
          Nat.factorial_eq_mul_doubleFactorial, show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
          show 2 * m + 1 = 2 * (m + 1) - 1 by omega])

private lemma sum_range_two_mul_gaussian_moments (t : ℝ) (M : ℕ) :
    ∑ k ∈ range (2 * M), (Complex.I * t) ^ k *
        Complex.ofReal (∫ x : ℝ, x ^ k ∂(gaussianReal 0 1)) / (k ! : ℂ) =
      ∑ m ∈ range M, (-(t : ℂ) ^ 2 / 2) ^ m / (m ! : ℂ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, sum_range_succ, sum_range_succ,
      sum_range_succ, ih]
    simp_rw [integral_pow_gaussianReal_zero_one]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨M, two_mul M⟩ h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr ⟨M, rfl⟩)),
      Complex.ofReal_zero, mul_zero, zero_div, add_zero]
    congr 1
    have hdf : Complex.ofReal ((2 * M - 1 : ℕ)‼ : ℝ) * ((2 : ℂ) ^ M * (M ! : ℂ)) =
        ((2 * M)! : ℂ) := by exact_mod_cast doubleFactorial_mul_pow_two_mul_factorial M
    rw [show (Complex.I * t) ^ (2 * M) = (-(t : ℂ) ^ 2) ^ M by
        rw [pow_mul, mul_pow, Complex.I_sq, neg_one_mul],
      div_pow, div_div, div_eq_div_iff
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (mul_ne_zero (pow_ne_zero _ two_ne_zero) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))),
      ← hdf]
    ring

private lemma charFun_sub_taylor_sum_le (ν : ProbabilityMeasure ℝ)
    (hInt : ∀ k, Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ)) (t : ℝ) (M : ℕ) :
    ‖charFun (ν : Measure ℝ) t - ∑ k ∈ range (2 * M), (Complex.I * t) ^ k *
        Complex.ofReal (∫ x : ℝ, x ^ k ∂(ν : Measure ℝ)) / (k ! : ℂ)‖ ≤
      (t ^ (2 * M) / ((2 * M)! : ℝ)) * ∫ x : ℝ, x ^ (2 * M) ∂(ν : Measure ℝ) := by
  classical
  have htx (x : ℝ) : Complex.I * ((t : ℂ) * (x : ℂ)) = ((t * x : ℝ) : ℂ) * Complex.I := by
    rw [Complex.ofReal_mul]; ring
  have hint_exp : Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * (t * x))) (ν : Measure ℝ) :=
    Integrable.of_bound ((Complex.continuous_exp.comp
      (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable)
      1 (Eventually.of_forall fun x ↦ by rw [htx x, Complex.norm_exp_ofReal_mul_I])
  have hint_term (k : ℕ) :
      Integrable (fun x : ℝ ↦ (Complex.I * (t * x)) ^ k / (k ! : ℂ)) (ν : Measure ℝ) := by
    rw [show (fun x : ℝ ↦ (Complex.I * (t * x)) ^ k / (k ! : ℂ)) =
      fun x : ℝ ↦ ((Complex.I * t) ^ k / (k ! : ℂ)) * ((x ^ k : ℝ) : ℂ) by ext x; push_cast; ring]
    exact (hInt k).ofReal.const_mul _
  have hcf : charFun (ν : Measure ℝ) t - ∑ k ∈ range (2 * M), (Complex.I * t) ^ k *
        Complex.ofReal (∫ x : ℝ, x ^ k ∂(ν : Measure ℝ)) / (k ! : ℂ) =
      ∫ x : ℝ, (Complex.exp (Complex.I * (t * x)) -
        ∑ k ∈ range (2 * M), (Complex.I * (t * x)) ^ k / (k ! : ℂ)) ∂(ν : Measure ℝ) := by
    rw [integral_sub hint_exp (integrable_finsetSum _ fun k _ ↦ hint_term k),
      integral_finsetSum _ fun k _ ↦ hint_term k]
    refine congrArg₂ (· - ·) ?_ (sum_congr rfl fun k _ ↦ ?_)
    · rw [charFun_apply_real]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ congrArg Complex.exp (by ring))
    · rw [show (fun x : ℝ ↦ (Complex.I * (t * x)) ^ k / (k ! : ℂ)) =
          fun x : ℝ ↦ ((Complex.I * t) ^ k / (k ! : ℂ)) * Complex.ofRealCLM (x ^ k) by
            ext x; simp only [Complex.ofRealCLM_apply, Complex.ofReal_pow]; ring,
        integral_const_mul, Complex.ofRealCLM.integral_comp_comm (hInt k),
        Complex.ofRealCLM_apply]
      ring
  rw [hcf]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ((hInt (2 * M)).const_mul _)
    (Eventually.of_forall fun x ↦ ?_)).trans_eq (integral_const_mul _ _))
  simp_rw [htx x]
  refine (TauCeti.norm_exp_ofReal_mul_I_sub_sum_le (2 * M) (t * x)).trans_eq ?_
  rw [abs_mul, mul_pow, pow_mul |x|, sq_abs, ← pow_mul x, pow_mul |t|, sq_abs, ← pow_mul t]
  ring

/-- Weak convergence of probability measures on `ℝ` to `gaussianReal 0 1` from convergence of all
integer moments (via Taylor remainder bounds on the characteristic function). -/
theorem tendsto_gaussian_of_tendsto_moments {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (ν : ι → ProbabilityMeasure ℝ) (hInt : ∀ i k, Integrable (fun x : ℝ ↦ x ^ k) (ν i : Measure ℝ))
    (hmom : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x : ℝ, x ^ k ∂(ν i : Measure ℝ)) l
      (𝓝 (∫ x : ℝ, x ^ k ∂(gaussianReal 0 1)))) :
    Tendsto ν l (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  classical
  -- Step 1: Reduce along sequences to pointwise characteristic-function convergence via Lévy.
  rw [tendsto_iff_seq_tendsto]
  intro s hs
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t ↦ ?_
  rw [ProbabilityMeasure.coe_mk, charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul,
    NNReal.coe_one, Complex.ofReal_one, one_mul, zero_sub,
    show -((t : ℂ) ^ 2 / 2) = -(t : ℂ) ^ 2 / 2 by ring, Metric.tendsto_atTop]
  intro ε hε
  -- Step 2: Fix a truncation order `2 * M` with small exponential-series and remainder tails.
  have hseries : Tendsto (fun M ↦ ∑ m ∈ range M, (-(t : ℂ) ^ 2 / 2) ^ m / (m ! : ℂ))
      atTop (𝓝 (Complex.exp (-(t : ℂ) ^ 2 / 2))) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (-(t : ℂ) ^ 2 / 2)).tendsto_sum_nat
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hseries (ε / 4) (by linarith)
  obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp
    (FloorSemiring.tendsto_pow_div_factorial_atTop (t ^ 2 / 2 : ℝ)) (ε / 8) (by linarith)
  let M : ℕ := max M₁ M₂
  have hM_ser := hM₁ M (le_max_left _ _)
  have hM_fac : (t ^ 2 / 2) ^ M / (M ! : ℝ) < ε / 8 := by
    simpa [Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ (t ^ 2 / 2) ^ M / (M ! : ℝ))] using
      hM₂ M (le_max_right _ _)
  -- Step 3: Match the first `2 * M` moments along `s` and bound the Taylor remainder.
  have hsum_lim : Tendsto (fun n ↦ ∑ k ∈ range (2 * M), (Complex.I * t) ^ k *
        Complex.ofReal (∫ x : ℝ, x ^ k ∂(ν (s n) : Measure ℝ)) / (k ! : ℂ)) atTop
      (𝓝 (∑ k ∈ range (2 * M), (Complex.I * t) ^ k *
        Complex.ofReal (∫ x : ℝ, x ^ k ∂(gaussianReal 0 1)) / (k ! : ℂ))) :=
    tendsto_finsetSum _ fun k _ ↦ ((tendsto_const_nhds (x := (Complex.I * t) ^ k)).mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp ((hmom k).comp hs))).div_const (k ! : ℂ)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hsum_lim (ε / 4) (by linarith)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp ((hmom (2 * M)).comp hs) 1 one_pos
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hmom_bd : ∫ x : ℝ, x ^ (2 * M) ∂(ν (s n) : Measure ℝ) ≤ ((2 * M - 1 : ℕ)‼ : ℝ) + 1 := by
    have h1 := hN₂ n ((le_max_right _ _).trans hn)
    dsimp only [Function.comp_apply] at h1
    rw [integral_pow_gaussianReal_zero_one, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨M, two_mul M⟩ h),
      Real.dist_eq, abs_lt] at h1
    linarith
  have h1_le_df : (1 : ℝ) ≤ ((2 * M - 1 : ℕ)‼ : ℝ) :=
    Nat.one_le_cast.mpr (Nat.succ_le_of_lt (Nat.doubleFactorial_pos _))
  have hdf_eq : t ^ (2 * M) / ((2 * M)! : ℝ) * ((2 * M - 1 : ℕ)‼ : ℝ) =
      (t ^ 2 / 2) ^ M / (M ! : ℝ) := by
    rw [div_pow, ← doubleFactorial_mul_pow_two_mul_factorial M, pow_mul t 2 M]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
  have hrem_bd : ‖charFun (ν (s n) : Measure ℝ) t - ∑ k ∈ range (2 * M), (Complex.I * t) ^ k *
        Complex.ofReal (∫ x : ℝ, x ^ k ∂(ν (s n) : Measure ℝ)) / (k ! : ℂ)‖ < ε / 4 := by
    have hcoeff_nn : 0 ≤ t ^ (2 * M) / ((2 * M)! : ℝ) := by
      rw [pow_mul]; exact div_nonneg (pow_nonneg (sq_nonneg t) M) (Nat.cast_nonneg _)
    refine ((charFun_sub_taylor_sum_le (ν (s n)) (hInt (s n)) t M).trans (mul_le_mul_of_nonneg_left
      (show ∫ x : ℝ, x ^ (2 * M) ∂(ν (s n) : Measure ℝ) ≤ 2 * ((2 * M - 1 : ℕ)‼ : ℝ) by linarith)
      hcoeff_nn)).trans_lt ?_
    rw [mul_left_comm (t ^ (2 * M) / ((2 * M)! : ℝ)) 2 _, hdf_eq]
    linarith
  have h1 := hN₁ n ((le_max_left _ _).trans hn)
  rw [sum_range_two_mul_gaussian_moments] at h1
  rw [← dist_eq_norm] at hrem_bd
  exact (dist_triangle4 (charFun (ν (s n) : Measure ℝ) t) _
    (∑ m ∈ range M, (-(t : ℂ) ^ 2 / 2) ^ m / (m ! : ℂ))
    (Complex.exp (-(t : ℂ) ^ 2 / 2))).trans_lt (by linarith)

/-- Weak convergence of the Granville–Soundararajan truncated additive model to `N(0, 1)`. -/
theorem erdosKac_truncatedAdditive_tendstoInDistribution
    {c : ℕ → ℝ} (hc : ∀ p : ℕ, p.Prime → |c p| ≤ 1)
    (hV : Tendsto (fun x : ℝ ↦ primeModelVariance c (granvilleCutoff x)) atTop atTop) :
    Tendsto (fun x : ℝ ↦ uniformNatProbMeasure (fun n ↦
        truncatedCenteredModel c (granvilleCutoff x) n /
          Real.sqrt (primeModelVariance c (granvilleCutoff x))) ⌊x⌋₊)
      atTop (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  refine tendsto_gaussian_of_tendsto_moments _ (fun _ _ ↦ integrable_uniformNatProbMeasure _ _ _)
    fun k ↦ ?_
  exact (erdosKac_truncatedAdditive_allGaussianMoments_eq_integral hc hV k).congr'
    ((eventually_ge_atTop (1 : ℝ)).mono fun x hx1 ↦
      (integral_uniformNatProbMeasure (Nat.le_floor (by exact_mod_cast hx1)) _).symm)

private lemma charFun_uniformNatProbMeasure_sub_le (f g : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    ‖charFun (uniformNatProbMeasure f N : Measure ℝ) t -
        charFun (uniformNatProbMeasure g N : Measure ℝ) t‖ ≤
      |t| * ((N : ℝ)⁻¹ * ∑ n ∈ Icc 1 N, |f n - g n|) := by
  rw [charFun_uniformNatProbMeasure hN, charFun_uniformNatProbMeasure hN, ← mul_sub,
    ← sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  have hterm : ∀ n ∈ Icc 1 N, ‖Complex.exp ((t : ℂ) * (f n : ℂ) * Complex.I) -
      Complex.exp ((t : ℂ) * (g n : ℂ) * Complex.I)‖ ≤ |t| * |f n - g n| := fun n _ ↦ by
    rw [show Complex.exp ((t : ℂ) * (f n : ℂ) * Complex.I) -
          Complex.exp ((t : ℂ) * (g n : ℂ) * Complex.I) =
        Complex.exp (((t * g n : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (Complex.I * ((t * (f n - g n) : ℝ) : ℂ)) - 1) by
        rw [mul_sub, mul_one, ← Complex.exp_add]
        exact congrArg₂ (· - ·) (congrArg Complex.exp (by push_cast; ring))
          (congrArg Complex.exp (by push_cast; ring)),
      norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (by rw [Real.norm_eq_abs, abs_mul])
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum hterm))
    (inv_nonneg.mpr (Nat.cast_nonneg N))).trans_eq (by rw [← mul_sum]; ring)

private lemma tendsto_uniformNatProbMeasure_of_l1_tendsto_zero {ν : ProbabilityMeasure ℝ}
    {X Y : ℝ → ℕ → ℝ} (hY : Tendsto (fun x : ℝ ↦ uniformNatProbMeasure (Y x) ⌊x⌋₊) atTop (𝓝 ν))
    (hL1 : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ)⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, |X x n - Y x n|) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ ↦ uniformNatProbMeasure (X x) ⌊x⌋₊) atTop (𝓝 ν) := by
  rw [tendsto_iff_seq_tendsto]
  intro s hs
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t ↦ ?_
  have hdiff_cf : Tendsto (fun k ↦ charFun (uniformNatProbMeasure (X (s k)) ⌊s k⌋₊ : Measure ℝ) t -
      charFun (uniformNatProbMeasure (Y (s k)) ⌊s k⌋₊ : Measure ℝ) t) atTop (𝓝 0) :=
    squeeze_zero_norm' ((hs.eventually (eventually_ge_atTop (1 : ℝ))).mono fun k hk1 ↦
      charFun_uniformNatProbMeasure_sub_le _ _ (Nat.le_floor (by exact_mod_cast hk1)) t)
      (by simpa using (tendsto_const_nhds (x := |t|)).mul (hL1.comp hs))
  simpa using hdiff_cf.add (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp (hY.comp hs) t)

private lemma tendsto_cdf_gaussian_of_tendsto {ι : Type*} {l : Filter ι}
    {ν : ι → ProbabilityMeasure ℝ}
    (hν : Tendsto ν l (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ))) (a : ℝ) :
    Tendsto (fun i ↦ ProbabilityTheory.cdf (ν i : Measure ℝ) a) l
      (𝓝 (ProbabilityTheory.cdf (gaussianReal 0 1) a)) := by
  have : NullSingletonClass (gaussianReal (0 : ℝ) 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hν
    (Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)).continuousAt

private lemma card_filter_dvd_Icc_le (N p : ℕ) (hp : 1 ≤ p) :
    (((Icc 1 N).filter (p ∣ ·)).card : ℝ) ≤ (N : ℝ) / (p : ℝ) := by
  have hflt : (Icc 1 N).filter (p ∣ ·) = (Ioc 0 N).filter (p ∣ ·) := by
    ext n; simp only [mem_filter, mem_Icc, mem_Ioc]; omega
  rw [hflt, Nat.Ioc_filter_dvd_card_eq_div]
  exact (le_div_iff₀ (Nat.cast_pos.mpr hp)).mpr (by exact_mod_cast Nat.div_mul_le_self N p)

private lemma abs_mul_le_half_sq_add_one (a t : ℝ) : |a * t| ≤ |a| * ((t ^ 2 + 1) / 2) := by
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (|t| - 1), sq_abs t]) (abs_nonneg _)

private lemma avg_add_half_sum_le {N : ℕ} (hN : 1 ≤ N) (X Y : ℕ → ℝ) (a b : ℝ)
    (hpt : ∀ n ∈ Icc 1 N, |X n - Y n| ≤ a + b * (((Y n) ^ 2 + 1) / 2)) :
    (N : ℝ)⁻¹ * ∑ n ∈ Icc 1 N, |X n - Y n| ≤
      a + b * ((N : ℝ)⁻¹ * ∑ n ∈ Icc 1 N, ((Y n) ^ 2 + 1) / 2) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hpt) (inv_nonneg.mpr hN0.le)).trans_eq ?_
  rw [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_add,
    ← mul_assoc, inv_mul_cancel₀ hN0.ne', one_mul, ← mul_sum]
  ring

private lemma stronglyAdditive_sub_truncatedCenteredModel_l1_le {f : ℕ → ℝ}
    (hf : IsStronglyAdditiveArithFn f) (hc : ∀ p : ℕ, p.Prime → |f p| ≤ 1)
    {x y denom gap : ℝ} (hN : 1 ≤ ⌊x⌋₊) (hyx : y ≤ x) (hd_pos : 0 < denom)
    (hgap : EulerProduct.mertensSecondSum x - EulerProduct.mertensSecondSum y ≤ gap) :
    (⌊x⌋₊ : ℝ)⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊,
        |(f n - ∑ p ∈ Nat.primesLE ⌊x⌋₊, f p / (p : ℝ)) / denom -
          truncatedCenteredModel f y n / denom| ≤
      2 * gap / denom := by
  set N := ⌊x⌋₊
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsub_P : Nat.primesLE ⌊y⌋₊ ⊆ Nat.primesLE N := fun p hp ↦ Nat.mem_primesLE.mpr
    ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.floor_mono hyx), (Nat.mem_primesLE.mp hp).2⟩
  set D := Nat.primesLE N \ Nat.primesLE ⌊y⌋₊
  have hpt : ∀ n ∈ Icc 1 N,
      |(f n - ∑ p ∈ Nat.primesLE N, f p / (p : ℝ)) / denom -
        truncatedCenteredModel f y n / denom| ≤
      (∑ p ∈ D, ((if p ∣ n then (1 : ℝ) else 0) + (p : ℝ)⁻¹)) / denom := fun n hn ↦ by
    have h1 := (mem_Icc.mp hn).1
    have h2 := (mem_Icc.mp hn).2
    have hfn : f n = ∑ p ∈ Nat.primesLE N, if p ∣ n then f p else 0 := by
      rw [IsStronglyAdditiveArithFn.sum_primeFactors hf (by omega),
        ← sum_filter, show n.primeFactors = (Nat.primesLE N).filter (· ∣ n) by
          ext p; simp only [mem_filter, Nat.mem_primeFactors, Nat.mem_primesLE]
          exact ⟨fun h ↦ ⟨⟨(Nat.le_of_dvd (by omega) h.2.1).trans h2, h.1⟩, h.2.1⟩,
            fun h ↦ ⟨h.1.2, h.2, by omega⟩⟩]
    have hsub_num : (f n - ∑ p ∈ Nat.primesLE N, f p / (p : ℝ)) -
        truncatedCenteredModel f y n = ∑ p ∈ D, f p * centeredPrimeIndicator p n := by
      rw [show f n - ∑ p ∈ Nat.primesLE N, f p / (p : ℝ) =
          ∑ p ∈ Nat.primesLE N, f p * centeredPrimeIndicator p n by
        rw [hfn, ← sum_sub_distrib]
        exact sum_congr rfl fun p _ ↦ by
          rw [centeredPrimeIndicator_apply]; split_ifs <;> [ring; simp [div_eq_mul_inv]],
        truncatedCenteredModel_apply, sum_sdiff_eq_sub hsub_P]
    rw [← sub_div, hsub_num, abs_div, abs_of_pos hd_pos]
    refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp ↦ ?_))
      hd_pos.le
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right
      (hc p (Nat.mem_primesLE.mp (sdiff_subset hp)).2) (abs_nonneg _)).trans ?_
    rw [one_mul, centeredPrimeIndicator_apply]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (by split_ifs <;> positivity),
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p))])
  have hswap : (N : ℝ)⁻¹ * ∑ n ∈ Icc 1 N,
        (∑ p ∈ D, ((if p ∣ n then (1 : ℝ) else 0) + (p : ℝ)⁻¹)) / denom ≤
      2 * (∑ p ∈ D, (p : ℝ)⁻¹) / denom := by
    rw [← sum_div, sum_comm, mul_div_assoc', div_le_div_iff_of_pos_right hd_pos, mul_sum]
    refine (sum_le_sum fun p hp ↦ ?_).trans_eq (mul_sum D _ 2).symm
    rw [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← sum_filter,
      sum_const, nsmul_eq_mul, mul_one, mul_add, ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
    have h1 : (N : ℝ)⁻¹ * (((Icc 1 N).filter (p ∣ ·)).card : ℝ) ≤ (p : ℝ)⁻¹ :=
      (mul_le_mul_of_nonneg_left (card_filter_dvd_Icc_le N p
        (Nat.mem_primesLE.mp (sdiff_subset hp)).2.one_le) (inv_nonneg.mpr hN_pos.le)).trans_eq
        (by rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul])
    linarith
  have hD_le : ∑ p ∈ D, (p : ℝ)⁻¹ ≤ gap := by
    rw [show ∑ p ∈ D, (p : ℝ)⁻¹ =
        EulerProduct.mertensSecondSum x - EulerProduct.mertensSecondSum y by
      dsimp only [D, N] at hsub_P ⊢
      rw [EulerProduct.mertensSecondSum_eq, EulerProduct.mertensSecondSum_eq,
        sum_sdiff_eq_sub hsub_P]
      simp only [one_div]]
    exact hgap
  exact (mul_le_mul_of_nonneg_left (sum_le_sum hpt) (inv_nonneg.mpr hN_pos.le)).trans
    (hswap.trans (div_le_div_of_nonneg_right (by linarith) hd_pos.le))

/-- Erdős–Kac Central Limit Theorem for any bounded strongly additive function `f` with
diverging variance `primeSumVariance f x → ∞` (`x → ∞`). -/
theorem erdosKac_stronglyAdditive_centralLimit {f : ℕ → ℝ}
    (hf : NumberTheory.TuranKubilius.IsStronglyAdditiveArithFn f)
    (hc : ∀ p : ℕ, p.Prime → |f p| ≤ 1)
    (hdiv : Tendsto (fun x : ℝ ↦ primeSumVariance f x) atTop atTop) :
    Tendsto (fun x : ℝ ↦ uniformNatProbMeasure (fun n ↦
        (f n - ∑ p ∈ Nat.primesLE ⌊x⌋₊, f p / (p : ℝ)) /
          Real.sqrt (primeSumVariance f x)) ⌊x⌋₊)
      atTop (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  -- Step 1: Set the slowly growing cutoff `ψ(x) = min (log log log x, √(B x))` and `y = x^(1/ψ)`.
  let B := primeSumVariance f
  let ψ : ℝ → ℝ := fun x ↦ min (Real.log (Real.log (Real.log x))) (Real.sqrt (B x))
  let y : ℝ → ℝ := fun x ↦ x ^ (1 / ψ x)
  let Mv : ℝ → ℝ := fun x ↦ primeModelVariance f (y x)
  have hsqrt_div : Tendsto (fun x : ℝ ↦ Real.sqrt (B x)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hdiv
  have hψ_top : Tendsto ψ atTop atTop := tendsto_atTop.mpr fun b ↦ by
    filter_upwards [tendsto_log_log_log_real.eventually_ge_atTop b,
      hsqrt_div.eventually_ge_atTop b] with x h1 h2
    exact le_min h1 h2
  have hy_top : Tendsto y atTop atTop := tendsto_rpow_inv_of_le_log3
    (hψ_top.eventually_gt_atTop 0) (Eventually.of_forall fun _ ↦ min_le_left _ _)
  -- Step 2: Compare `B(x)` with `Mv(x) = V_f(y(x))` via Mertens's second theorem.
  let C_mm : ℝ := 30 + |EulerProduct.meisselMertensConstant|
  have hmert_gap : ∀ᶠ x in atTop, y x ≤ x ∧
      EulerProduct.mertensSecondSum x - EulerProduct.mertensSecondSum (y x) ≤
        Real.log (ψ x) + C_mm := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), hy_top.eventually_ge_atTop (3 : ℝ),
      hψ_top.eventually_ge_atTop (1 : ℝ)] with x hx1 _ hψ1
    have hyx : y x ≤ x := (Real.rpow_le_rpow_of_exponent_le hx1.le
      (div_le_self zero_le_one hψ1)).trans_eq (Real.rpow_one x)
    have h1_y : 1 ≤ Real.log (y x) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have h1_x : 1 ≤ Real.log x := h1_y.trans (Real.log_le_log (by linarith) hyx)
    have hm1 := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
      (by linarith : (2 : ℝ) ≤ x)
    have hm2 := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
      (by linarith : (2 : ℝ) ≤ y x)
    have h15x : 15 / Real.log x ≤ 15 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have h15y : 15 / Real.log (y x) ≤ 15 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hll : Real.log (Real.log x) - Real.log (Real.log (y x)) = Real.log (ψ x) := by
      rw [show Real.log (y x) = Real.log x / ψ x by
          dsimp only [y]; rw [Real.log_rpow (by linarith)]; ring,
        Real.log_div (Real.log_pos hx1).ne' (by linarith), sub_sub_cancel]
    have ha1 := (abs_sub_le_iff.mp hm1).1
    have hb2 := (abs_sub_le_iff.mp hm2).2
    refine ⟨hyx, ?_⟩
    dsimp only [C_mm]
    linarith [abs_nonneg EulerProduct.meisselMertensConstant]
  have hV_div_B : Tendsto (fun x : ℝ ↦ Mv x / B x) atTop (𝓝 1) := by
    have hlim_bd : Tendsto (fun x : ℝ ↦ (Real.sqrt (B x) + (C_mm + 1)) / B x) atTop (𝓝 0) := by
      have hadd := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsqrt_div).add
        (tendsto_const_nhds.div_atTop hdiv : Tendsto (fun x ↦ (C_mm + 1) / B x) atTop (𝓝 0))
      rw [add_zero] at hadd
      refine hadd.congr' (hdiv.eventually_gt_atTop 0 |>.mono fun x hx ↦ ?_)
      have hsx : Real.sqrt (B x) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
      have hBx : B x ≠ 0 := hx.ne'
      field_simp [hsx, hBx]
      nlinarith [Real.mul_self_sqrt hx.le]
    have hdiff_zero : Tendsto (fun x : ℝ ↦ (B x - Mv x) / B x) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hlim_bd
      filter_upwards [hmert_gap, hdiv.eventually_gt_atTop 0, hψ_top.eventually_gt_atTop 0] with
          x hxvar hB0 hψ0
      have hsub_P : Nat.primesLE ⌊y x⌋₊ ⊆ Nat.primesLE ⌊x⌋₊ := fun p hp ↦ Nat.mem_primesLE.mpr
        ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.floor_mono hxvar.1), (Nat.mem_primesLE.mp hp).2⟩
      have hB_nn : 0 ≤ B x - B (y x) := by
        dsimp only [B]
        rw [primeSumVariance_apply, primeSumVariance_apply, ← sum_sdiff_eq_sub hsub_P]
        exact sum_nonneg fun _ _ ↦ by positivity
      have hB_le : B x - B (y x) ≤ Real.log (ψ x) + C_mm := by
        dsimp only [B]
        rw [primeSumVariance_apply, primeSumVariance_apply, ← sum_sdiff_eq_sub hsub_P]
        have hstep : ∑ p ∈ Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊y x⌋₊, (f p) ^ 2 / (p : ℝ) ≤
            ∑ p ∈ Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊y x⌋₊, 1 / (p : ℝ) :=
          sum_le_sum fun p hp ↦ div_le_div_of_nonneg_right (by
            rw [← sq_abs]
            exact pow_le_one₀ (abs_nonneg _)
              (hc p (Nat.mem_primesLE.mp (sdiff_subset hp)).2)) (Nat.cast_nonneg _)
        refine hstep.trans ?_
        rw [sum_sdiff_eq_sub hsub_P, ← EulerProduct.mertensSecondSum_eq,
          ← EulerProduct.mertensSecondSum_eq]
        exact hxvar.2
      have hvm := primeSumVariance_sub_primeModelVariance_le hc (y x)
      have hlog_le : Real.log (ψ x) ≤ Real.sqrt (B x) :=
        ((Real.log_le_sub_one_of_pos hψ0).trans (by linarith)).trans (min_le_right _ _)
      have hbd : |B x - Mv x| ≤ Real.sqrt (B x) + (C_mm + 1) := by
        rw [abs_of_nonneg (by linarith [hB_nn, hvm.1])]
        linarith [hB_le, hvm.2]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hB0]
      exact div_le_div_of_nonneg_right hbd hB0.le
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiff_zero).congr'
      (hdiv.eventually_gt_atTop 0 |>.mono fun x _ ↦ by
        have hBx : B x ≠ 0 := by positivity
        field_simp [hBx]
        ring)
  have hV_top : Tendsto Mv atTop atTop := (hV_div_B.pos_mul_atTop zero_lt_one hdiv).congr'
    (hdiv.eventually_gt_atTop 0 |>.mono fun x hB0 ↦ div_mul_cancel₀ _ hB0.ne')
  -- Step 3: Establish weak convergence of the truncated model `T_x(n) = X_f(y(x); n) / √Mv(x)`.
  have hT_dist : Tendsto (fun x : ℝ ↦ uniformNatProbMeasure (fun n ↦
        truncatedCenteredModel f (y x) n / Real.sqrt (Mv x)) ⌊x⌋₊)
      atTop (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
    refine tendsto_gaussian_of_tendsto_moments _ (fun _ _ ↦ integrable_uniformNatProbMeasure _ _ _)
      fun k ↦ ?_
    rw [integral_pow_gaussianReal_zero_one]
    exact (erdosKac_truncatedAdditive_allGaussianMoments_of_cutoff hc
      (tendsto_rpow_inv_pow_div_atTop hψ_top) hV_top k).congr' ((eventually_ge_atTop (1 : ℝ)).mono
        fun x hx1 ↦ (integral_uniformNatProbMeasure (Nat.le_floor (by exact_mod_cast hx1)) _).symm)
  -- Step 4: Control the `L¹` discrepancy against `T_x` and conclude by characteristic-function
  -- perturbation.
  refine tendsto_uniformNatProbMeasure_of_l1_tendsto_zero hT_dist ?_
  let errL1 : ℝ → ℝ := fun x ↦ 2 * (Real.log (ψ x) + C_mm) / Real.sqrt (B x) +
    |1 - Real.sqrt (Mv x / B x)| * ((⌊x⌋₊ : ℝ)⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊,
      ((truncatedCenteredModel f (y x) n / Real.sqrt (Mv x)) ^ 2 + 1) / 2)
  have herr_lim : Tendsto errL1 atTop (𝓝 0) := by
    have h1 : Tendsto (fun x ↦ 2 * (Real.log (ψ x) + C_mm) / Real.sqrt (B x)) atTop (𝓝 0) := by
      have hr : Tendsto (fun x ↦ (Real.log (ψ x) + C_mm) / ψ x) atTop (𝓝 0) := by
        simpa [add_div] using (((Real.isLittleO_log_id_atTop).comp_tendsto
          hψ_top).tendsto_div_nhds_zero).add (tendsto_const_nhds.div_atTop hψ_top)
      refine squeeze_zero_norm' ?_ (by simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hr)
      filter_upwards [hdiv.eventually_gt_atTop 0, hψ_top.eventually_ge_atTop 1] with x hB0 hψ1
      have hC_nn : 0 ≤ C_mm := by dsimp only [C_mm]; positivity
      have hlog_nn : 0 ≤ Real.log (ψ x) := Real.log_nonneg hψ1
      have hs_pos : 0 < Real.sqrt (B x) := Real.sqrt_pos.mpr hB0
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_two,
        abs_of_nonneg (by linarith), abs_of_pos hs_pos]
      exact (div_le_div_of_nonneg_left (by linarith) (by linarith)
        (min_le_right _ _)).trans_eq (by ring)
    have h2 : Tendsto (fun x ↦ |1 - Real.sqrt (Mv x / B x)|) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (Real.continuous_sqrt.continuousAt.tendsto.comp hV_div_B)).abs
    have h3 : Tendsto (fun x ↦ (⌊x⌋₊ : ℝ)⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊,
        ((truncatedCenteredModel f (y x) n / Real.sqrt (Mv x)) ^ 2 + 1) / 2) atTop (𝓝 1) := by
      have hm2 := erdosKac_truncatedAdditive_allGaussianMoments_of_cutoff hc
        (tendsto_rpow_inv_pow_div_atTop hψ_top) hV_top 2
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨1, rfl⟩ h)] at hm2
      refine ((hm2.add (tendsto_const_nhds (x := (1 : ℝ)))).div_const 2).congr'
        ((eventually_ge_atTop (1 : ℝ)).mono fun x hx1 ↦ ?_) |>.trans_eq (by norm_num)
      have hN : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx1)
      have hN_ne : (⌊x⌋₊ : ℝ) ≠ 0 := by positivity
      dsimp only [Mv, y]
      rw [← sum_div, sum_add_distrib, sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      field_simp [hN_ne]
    simpa only [add_zero, zero_mul] using h1.add (h2.mul h3)
  refine squeeze_zero_norm' ?_ herr_lim
  filter_upwards [eventually_ge_atTop (1 : ℝ), hy_top.eventually_ge_atTop (1 : ℝ),
    hdiv.eventually_gt_atTop 0, hV_top.eventually_gt_atTop 0, hmert_gap] with
      x hx1 _ hB0 hV0 hxvar
  set N := ⌊x⌋₊
  have hN : 1 ≤ N := Nat.le_floor (by exact_mod_cast hx1)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsB_pos : 0 < Real.sqrt (B x) := Real.sqrt_pos.mpr hB0
  have hsV_pos : 0 < Real.sqrt (Mv x) := Real.sqrt_pos.mpr hV0
  let F : ℕ → ℝ := fun n ↦ (f n - ∑ p ∈ Nat.primesLE N, f p / (p : ℝ)) / Real.sqrt (B x)
  let M : ℕ → ℝ := fun n ↦ truncatedCenteredModel f (y x) n / Real.sqrt (B x)
  let T : ℕ → ℝ := fun n ↦ truncatedCenteredModel f (y x) n / Real.sqrt (Mv x)
  have hFM : (N : ℝ)⁻¹ * ∑ n ∈ Icc 1 N, |F n - M n| ≤
      2 * (Real.log (ψ x) + C_mm) / Real.sqrt (B x) :=
    stronglyAdditive_sub_truncatedCenteredModel_l1_le hf hc hN hxvar.1 hsB_pos hxvar.2
  have hMT : (N : ℝ)⁻¹ * ∑ n ∈ Icc 1 N, |M n - T n| ≤ |1 - Real.sqrt (Mv x / B x)| *
      ((N : ℝ)⁻¹ * ∑ n ∈ Icc 1 N, ((T n) ^ 2 + 1) / 2) := by
    have hpt_MT : ∀ n ∈ Icc 1 N,
        |M n - T n| ≤ |1 - Real.sqrt (Mv x / B x)| * (((T n) ^ 2 + 1) / 2) := fun n _ ↦ by
      rw [show M n - T n = (Real.sqrt (Mv x / B x) - 1) * T n by
        dsimp only [M, T, Mv]; rw [Real.sqrt_div (primeModelVariance_nonneg _ _)]
        have hsV' : Real.sqrt (primeModelVariance f (y x)) ≠ 0 := hsV_pos.ne'
        field_simp [hsB_pos.ne', hsV'], abs_sub_comm (1 : ℝ)]
      exact abs_mul_le_half_sq_add_one _ (T n)
    exact (mul_le_mul_of_nonneg_left (sum_le_sum hpt_MT) (inv_nonneg.mpr hN_pos.le)).trans_eq
      (by rw [← mul_sum]; ring)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have htri : (N : ℝ)⁻¹ * ∑ n ∈ Icc 1 N, |F n - T n| ≤
      (N : ℝ)⁻¹ * ∑ n ∈ Icc 1 N, |F n - M n| + (N : ℝ)⁻¹ * ∑ n ∈ Icc 1 N, |M n - T n| := by
    rw [← mul_add, ← sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ ↦ abs_sub_le _ _ _)
      (inv_nonneg.mpr hN_pos.le)
  exact htri.trans (add_le_add hFM hMT)

/-- Pointwise CDF convergence in `erdosKac_stronglyAdditive_centralLimit`. -/
theorem erdosKac_stronglyAdditive_centralLimit_cdf {f : ℕ → ℝ}
    (hf : NumberTheory.TuranKubilius.IsStronglyAdditiveArithFn f)
    (hc : ∀ p : ℕ, p.Prime → |f p| ≤ 1)
    (hdiv : Tendsto (fun x : ℝ ↦ primeSumVariance f x) atTop atTop) (a : ℝ) :
    Tendsto (fun x : ℝ ↦ ProbabilityTheory.cdf (uniformNatProbMeasure (fun n ↦
        (f n - ∑ p ∈ Nat.primesLE ⌊x⌋₊, f p / (p : ℝ)) / Real.sqrt (primeSumVariance f x)) ⌊x⌋₊ :
          Measure ℝ) a) atTop (𝓝 (ProbabilityTheory.cdf (gaussianReal 0 1) a)) :=
  tendsto_cdf_gaussian_of_tendsto (erdosKac_stronglyAdditive_centralLimit hf hc hdiv) a

private lemma cdf_div_x_of_tendsto_cdf {f : ℝ → ℕ → ℝ} {a : ℝ}
    (hcdf : Tendsto (fun x : ℝ ↦ ProbabilityTheory.cdf (uniformNatProbMeasure (f x) ⌊x⌋₊ :
      Measure ℝ) a) atTop (𝓝 (ProbabilityTheory.cdf (gaussianReal 0 1) a))) :
    Tendsto (fun x : ℝ ↦ (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ f x n ≤ a)).card : ℝ) / x)
      atTop (𝓝 (ProbabilityTheory.cdf (gaussianReal 0 1) a)) := by
  have h := hcdf.mul (tendsto_nat_floor_div_atTop (R := ℝ))
  rw [mul_one] at h
  refine h.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun x hx1 ↦ ?_)
  have hN : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx1)
  dsimp only
  rw [cdf_uniformNatProbMeasure hN a, div_mul_div_cancel₀ (by positivity)]

/-- Elementary counting form of `erdosKac_stronglyAdditive_centralLimit_cdf`. -/
theorem erdosKac_stronglyAdditive_centralLimit_cdf_div_x {f : ℕ → ℝ}
    (hf : NumberTheory.TuranKubilius.IsStronglyAdditiveArithFn f)
    (hc : ∀ p : ℕ, p.Prime → |f p| ≤ 1)
    (hdiv : Tendsto (fun x : ℝ ↦ primeSumVariance f x) atTop atTop) (a : ℝ) :
    Tendsto (fun x : ℝ ↦ (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        (f n - ∑ p ∈ Nat.primesLE ⌊x⌋₊, f p / (p : ℝ)) / Real.sqrt (primeSumVariance f x) ≤
          a)).card : ℝ) / x) atTop (𝓝 (ProbabilityTheory.cdf (gaussianReal 0 1) a)) :=
  cdf_div_x_of_tendsto_cdf (erdosKac_stronglyAdditive_centralLimit_cdf hf hc hdiv a)

/-! #### Erdős–Kac Central Limit Theorem for `ω(n)` -/

/-- The Erdős–Kac Central Limit Theorem (`x → ∞`) in `ProbabilityMeasure ℝ` for `ω(n)`. -/
theorem erdosKac_omega_centralLimit_normalLaw :
    Tendsto (fun x : ℝ ↦ uniformNatProbMeasure (fun n ↦
        ((ω n : ℝ) - Real.log (Real.log x)) / Real.sqrt (Real.log (Real.log x))) ⌊x⌋₊)
      atTop (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  -- Step 1: Specialize `erdosKac_stronglyAdditive_centralLimit` to `f = ω`.
  let f : ℕ → ℝ := fun n ↦ (ω n : ℝ)
  have hf : NumberTheory.TuranKubilius.IsStronglyAdditiveArithFn f :=
    NumberTheory.TuranKubilius.isStronglyAdditiveArithFn_cardDistinctFactors.comp_addMonoidHom
      (Nat.castAddMonoidHom ℝ)
  have hfp {p : ℕ} (hp : p.Prime) : f p = 1 := by
    simp [f, ArithmeticFunction.cardDistinctFactors_apply_prime hp]
  have hc : ∀ p : ℕ, p.Prime → |f p| ≤ 1 := fun _ hp ↦ by simp [hfp hp]
  have hS_eq (x : ℝ) : primeSumVariance f x = EulerProduct.mertensSecondSum x := by
    rw [primeSumVariance_apply, EulerProduct.mertensSecondSum_eq]
    exact sum_congr rfl fun p hp ↦ by simp [hfp (Nat.mem_primesLE.mp hp).2]
  have hsum_eq (x : ℝ) :
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, f p / (p : ℝ) = EulerProduct.mertensSecondSum x := by
    rw [EulerProduct.mertensSecondSum_eq]
    exact sum_congr rfl fun p hp ↦ by simp [hfp (Nat.mem_primesLE.mp hp).2]
  have hdiv : Tendsto (fun x : ℝ ↦ primeSumVariance f x) atTop atTop :=
    (mertensSecondSum_div_log_log_tendsto_one.pos_mul_atTop zero_lt_one
      tendsto_log_log_real).congr' (tendsto_log_log_real.eventually_gt_atTop 0 |>.mono
        fun _ hL ↦ by dsimp only; rw [hS_eq, div_mul_cancel₀ _ hL.ne'])
  -- Step 2: Set up the `L¹` majorant using Turán–Kubilius second-moment and Mertens bounds.
  obtain ⟨C₂, hC₂0, hC₂⟩ := NumberTheory.TuranKubilius.turan_omega_second_moment_bound
  let C_mm : ℝ := 30 + |EulerProduct.meisselMertensConstant|
  let L : ℝ → ℝ := fun x ↦ Real.log (Real.log x)
  let S := EulerProduct.mertensSecondSum
  have hbound_lim : Tendsto (fun x ↦ C_mm / Real.sqrt (L x) + |Real.sqrt (S x / L x) - 1| *
      (2 * C₂ * (L x + 1) / S x + 2 * C_mm ^ 2 / S x + 1)) atTop (𝓝 0) := by
    have hL1 : Tendsto (fun x : ℝ ↦ (L x + 1) / L x) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop
        tendsto_log_log_real)).congr' (tendsto_log_log_real.eventually_gt_atTop 0 |>.mono
        fun _ hL ↦ one_add_div hL.ne')
    have hL_S : Tendsto (fun x : ℝ ↦ (L x + 1) / S x) atTop (𝓝 1) := by
      simpa using (hL1.div mertensSecondSum_div_log_log_tendsto_one one_ne_zero).congr'
        (tendsto_log_log_real.eventually_gt_atTop 0 |>.mono fun x hL ↦ by
          dsimp only [Pi.div_apply]; exact div_div_div_cancel_right₀ hL.ne' (L x + 1) _)
    have hS_top : Tendsto S atTop atTop := hdiv.congr hS_eq
    have h3 : Tendsto (fun x : ℝ ↦ 2 * C₂ * (L x + 1) / S x + 2 * C_mm ^ 2 / S x + 1)
        atTop (𝓝 (2 * C₂ + 1)) := by
      have hterm1 : Tendsto (fun x : ℝ ↦ 2 * C₂ * (L x + 1) / S x) atTop (𝓝 (2 * C₂)) := by
        simpa [mul_div_assoc] using (tendsto_const_nhds (x := 2 * C₂)).mul hL_S
      have hterm2 : Tendsto (fun x : ℝ ↦ 2 * C_mm ^ 2 / S x) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := 2 * C_mm ^ 2)).div_atTop hS_top
      simpa using (hterm1.add hterm2).add (tendsto_const_nhds (x := (1 : ℝ)))
    have hsqrt_lim : Tendsto (fun x : ℝ ↦ Real.sqrt (S x / L x)) atTop (𝓝 1) :=
      (Real.continuous_sqrt.continuousAt.tendsto.comp
        mertensSecondSum_div_log_log_tendsto_one).mono_right (le_of_eq (congrArg 𝓝 Real.sqrt_one))
    simpa only [add_zero, zero_mul, sub_self, abs_zero, Function.comp_apply, L] using
      (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_log_log_real)).add
        ((hsqrt_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs.mul h3)
  -- Step 3: Transfer weak convergence from `S(x)`-centering to `log (log x)`-centering.
  refine tendsto_uniformNatProbMeasure_of_l1_tendsto_zero
    (erdosKac_stronglyAdditive_centralLimit hf hc hdiv) (squeeze_zero_norm' ?_ hbound_lim)
  filter_upwards [eventually_ge_atTop (3 : ℝ), tendsto_log_log_real.eventually_gt_atTop 0,
    hdiv.eventually_gt_atTop 0] with x hx3 hLL0 _
  have hN : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ x))
  have hN_pos : (0 : ℝ) < ⌊x⌋₊ := Nat.cast_pos.mpr hN
  have hfl_le : x / (⌊x⌋₊ : ℝ) ≤ 2 := by rw [div_le_iff₀ hN_pos]; linarith [Nat.lt_floor_add_one x]
  have hS_pos : 0 < S x := by dsimp only [S]; rwa [← hS_eq]
  have hsL_pos : 0 < Real.sqrt (L x) := Real.sqrt_pos.mpr hLL0
  have hm_diff := abs_mertensSecondSum_sub_log_log_le (by linarith : (2 : ℝ) ≤ x)
  let X : ℕ → ℝ := fun n ↦ ((ω n : ℝ) - L x) / Real.sqrt (L x)
  let Y : ℕ → ℝ :=
    fun n ↦ (f n - ∑ p ∈ Nat.primesLE ⌊x⌋₊, f p / p) / Real.sqrt (primeSumVariance f x)
  have hY_rew (n : ℕ) : Y n = ((ω n : ℝ) - S x) / Real.sqrt (S x) := by
    dsimp only [Y, S]; rw [hS_eq, hsum_eq]
  have hXY (n : ℕ) (_ : n ∈ Icc 1 ⌊x⌋₊) : |X n - Y n| ≤
      C_mm / Real.sqrt (L x) + |Real.sqrt (S x / L x) - 1| * (((Y n) ^ 2 + 1) / 2) := by
    rw [show X n - Y n = (S x - L x) / Real.sqrt (L x) + (Real.sqrt (S x / L x) - 1) * Y n by
      rw [hY_rew, Real.sqrt_div hS_pos.le]; dsimp only [X]
      field_simp [hsL_pos.ne', (Real.sqrt_pos.mpr hS_pos).ne']; ring]
    exact (abs_add_le _ _).trans (add_le_add (by
      rw [abs_div, abs_of_pos hsL_pos]; exact div_le_div_of_nonneg_right hm_diff hsL_pos.le)
      (abs_mul_le_half_sq_add_one _ (Y n)))
  have hsum_sq : ∑ n ∈ Icc 1 ⌊x⌋₊, (Y n) ^ 2 ≤
      (2 * (x * (C₂ * (L x + 1))) + (⌊x⌋₊ : ℝ) * (2 * C_mm ^ 2)) / S x := by
    have hsum_tk : ∑ n ∈ Icc 1 ⌊x⌋₊, ((ω n : ℝ) - L x) ^ 2 ≤ x * (C₂ * (L x + 1)) :=
      (inv_mul_le_iff₀ (by linarith)).mp (hC₂ x hx3)
    have hpt : ∑ n ∈ Icc 1 ⌊x⌋₊, (Y n) ^ 2 ≤
        (∑ n ∈ Icc 1 ⌊x⌋₊, (2 * ((ω n : ℝ) - L x) ^ 2 + 2 * C_mm ^ 2)) / S x := by
      rw [sum_div]
      refine sum_le_sum fun n _ ↦ ?_
      rw [hY_rew, div_pow, Real.sq_sqrt hS_pos.le]
      refine div_le_div_of_nonneg_right ?_ hS_pos.le
      have hC_sq : (S x - L x) ^ 2 ≤ C_mm ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hm_diff 2
      nlinarith [sq_nonneg (((ω n : ℝ) - L x) + (S x - L x))]
    refine hpt.trans (div_le_div_of_nonneg_right ?_ hS_pos.le)
    rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hsum_tk zero_le_two) le_rfl
  have havg_sq : (⌊x⌋₊ : ℝ)⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, (Y n) ^ 2 ≤
      2 * (2 * C₂ * (L x + 1) / S x + 2 * C_mm ^ 2 / S x) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_sq (inv_nonneg.mpr hN_pos.le)
    rw [mul_div_assoc', mul_add, add_div, show (⌊x⌋₊ : ℝ)⁻¹ * (2 * (x * (C₂ * (L x + 1)))) / S x =
        (x / (⌊x⌋₊ : ℝ)) * (2 * C₂ * (L x + 1) / S x) by ring,
      show (⌊x⌋₊ : ℝ)⁻¹ * ((⌊x⌋₊ : ℝ) * (2 * C_mm ^ 2)) / S x = 2 * C_mm ^ 2 / S x by
        rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]] at h1
    have hnn1 : 0 ≤ 2 * C₂ * (L x + 1) / S x :=
      div_nonneg (mul_nonneg (mul_nonneg zero_le_two hC₂0.le) (by linarith)) hS_pos.le
    linarith [mul_le_mul_of_nonneg_right hfl_le hnn1, show 0 ≤ 2 * C_mm ^ 2 / S x by positivity]
  have hY2_avg : (⌊x⌋₊ : ℝ)⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, ((Y n) ^ 2 + 1) / 2 ≤
      2 * C₂ * (L x + 1) / S x + 2 * C_mm ^ 2 / S x + 1 := by
    rw [show (⌊x⌋₊ : ℝ)⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, ((Y n) ^ 2 + 1) / 2 =
      ((⌊x⌋₊ : ℝ)⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, (Y n) ^ 2) / 2 + 1 / 2 by
        rw [← sum_div, sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
          mul_one]; field_simp [hN_pos.ne']]
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (avg_add_half_sum_le hN X Y _ _ hXY).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hY2_avg (abs_nonneg _)))

/-- Pointwise CDF convergence in `erdosKac_omega_centralLimit_normalLaw`. -/
theorem erdosKac_omega_centralLimit_cdf (a : ℝ) :
    Tendsto (fun x : ℝ ↦ ProbabilityTheory.cdf (uniformNatProbMeasure (fun n ↦
        ((ω n : ℝ) - Real.log (Real.log x)) / Real.sqrt (Real.log (Real.log x))) ⌊x⌋₊ :
          Measure ℝ) a) atTop (𝓝 (ProbabilityTheory.cdf (gaussianReal 0 1) a)) :=
  tendsto_cdf_gaussian_of_tendsto erdosKac_omega_centralLimit_normalLaw a

/-- Classical Erdős–Kac Theorem: `|{n ≤ x : (ω(n)-log log x)/√(log log x) ≤ a}| / x → Φ(a)`. -/
theorem erdosKac_omega_centralLimit_cdf_div_x (a : ℝ) :
    Tendsto (fun x : ℝ ↦ (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        ((ω n : ℝ) - Real.log (Real.log x)) / Real.sqrt (Real.log (Real.log x)) ≤ a)).card : ℝ) / x)
      atTop (𝓝 (ProbabilityTheory.cdf (gaussianReal 0 1) a)) :=
  cdf_div_x_of_tendsto_cdf (erdosKac_omega_centralLimit_cdf a)

/-! ### Wintner Convolution, Delange–Selberg–Wintner Euler Product, and Squarefree Density -/

private lemma tendsto_inv_real_sum_of_tendsto_inv_nat {f : ℕ → ℂ} {L : ℂ}
    (hf : Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Icc 1 N, f n) atTop (𝓝 L)) :
    Tendsto (fun x : ℝ ↦ (x : ℂ)⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, f n) atTop (𝓝 L) := by
  have hrat : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℂ) / (x : ℂ)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_nat_floor_div_atTop (R := ℝ))
  simpa using (hrat.mul (hf.comp tendsto_nat_floor_atTop)).congr'
    ((eventually_ge_atTop (1 : ℝ)).mono fun x hx1 ↦ by
      have hN : (⌊x⌋₊ : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.le_floor (by exact_mod_cast hx1)))
      dsimp only [Function.comp_def]
      rw [div_eq_mul_inv, mul_comm _ (x : ℂ)⁻¹, mul_assoc (x : ℂ)⁻¹, ← mul_assoc (⌊x⌋₊ : ℂ),
        mul_inv_cancel₀ hN, one_mul])

/-- Continuous-parameter Wintner convolution mean-value theorem (`x → ∞`) over `ℂ`. -/
theorem wintner_convolution_meanValue_atTop
    {f g : ArithmeticFunction ℂ} (hf : f = (ζ : ArithmeticFunction ℂ) * g)
    (hsum : Summable (fun n : ℕ ↦ ‖g n‖ / (n : ℝ))) :
    Tendsto (fun x : ℝ ↦ (x : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n)
      atTop (𝓝 (∑' d : ℕ, g d / (d : ℂ))) :=
  tendsto_inv_real_sum_of_tendsto_inv_nat (ArithmeticFunction.wintner_convolution_meanValue hf hsum)

/-- Continuous-parameter Wintner convolution mean-value theorem (`x → ∞`) over `ℝ`. -/
theorem wintner_convolution_meanValue_real_atTop
    {f g : ArithmeticFunction ℝ} (hf : f = (ζ : ArithmeticFunction ℝ) * g)
    (hsum : Summable (fun n : ℕ ↦ |g n| / (n : ℝ))) :
    Tendsto (fun x : ℝ ↦ x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n)
      atTop (𝓝 (∑' d : ℕ, g d / (d : ℝ))) := by
  let fC : ArithmeticFunction ℂ := ⟨fun n ↦ (f n : ℂ), by simp⟩
  let gC : ArithmeticFunction ℂ := ⟨fun n ↦ (g n : ℂ), by simp⟩
  have hfC : fC = (ζ : ArithmeticFunction ℂ) * gC := by
    ext n
    change (f n : ℂ) = ((ζ : ArithmeticFunction ℂ) * gC) n
    rw [ArithmeticFunction.coe_zeta_mul_apply, hf, ArithmeticFunction.coe_zeta_mul_apply,
      Complex.ofReal_sum]
    rfl
  have hc := Complex.continuous_re.continuousAt.tendsto.comp (wintner_convolution_meanValue_atTop
    hfC (hsum.congr fun n ↦ by simp [gC, Complex.norm_real, Real.norm_eq_abs]))
  have hts : (∑' d : ℕ, gC d / (d : ℂ)).re = ∑' d : ℕ, g d / (d : ℝ) := by
    rw [show (fun d ↦ gC d / (d : ℂ)) = fun d ↦ ((g d / (d : ℝ) : ℝ) : ℂ) by ext d; simp [gC],
      ← Complex.ofReal_tsum, Complex.ofReal_re]
  refine (hc.mono_right (le_of_eq (congrArg 𝓝 hts))).congr fun x ↦ ?_
  dsimp only [Function.comp_apply]
  rw [show ((x : ℂ)⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, fC n) = ((x⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, f n : ℝ) : ℂ) by
    push_cast; simp [fC], Complex.ofReal_re]

private lemma summable_prime_pow_div_of_norm_le_one {F : ℕ → ℂ} (hF : ∀ n, ‖F n‖ ≤ 1)
    {p : ℕ} (hp : p.Prime) : Summable (fun k : ℕ ↦ F (p ^ k) / (p : ℂ) ^ k) := by
  have hnr : ((p : ℕ) : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (by positivity) hnr) fun k ↦ ?_
  rw [norm_div, norm_pow, Complex.norm_natCast, inv_pow]
  exact (div_le_div_of_nonneg_right (hF _) (by positivity)).trans_eq (one_div _)

private lemma localEulerFactor_eq_moebius_mul_tsum {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative) (hf_bd : ∀ n, ‖f n‖ ≤ 1)
    (hsum_g : Summable (fun n : ℕ ↦
      ‖((ArithmeticFunction.moebius : ArithmeticFunction ℂ) * f) n‖ / (n : ℝ)))
    (p : Nat.Primes) :
    (1 - (p : ℂ)⁻¹) * ∑' k : ℕ, f ((p : ℕ) ^ k) / (p : ℂ) ^ k = ∑' k : ℕ,
      ((ArithmeticFunction.moebius : ArithmeticFunction ℂ) * f) ((p : ℕ) ^ k) / (p : ℂ) ^ k := by
  let g : ArithmeticFunction ℂ := (ArithmeticFunction.moebius : ArithmeticFunction ℂ) * f
  have hp : (p : ℕ).Prime := p.2
  have hsum_f : Summable (fun k : ℕ ↦ f ((p : ℕ) ^ k) / (p : ℂ) ^ k) :=
    summable_prime_pow_div_of_norm_le_one hf_bd hp
  have hsum_g_loc : Summable (fun k : ℕ ↦ g ((p : ℕ) ^ k) / (p : ℂ) ^ k) := Summable.of_norm
    ((hsum_g.comp_injective (Nat.pow_right_injective hp.two_le)).congr fun k ↦ by
      simp only [Function.comp_apply, g, norm_div, norm_pow, Complex.norm_natCast, Nat.cast_pow])
  let S : ℕ → ℂ := fun n ↦ ∑ k ∈ range n, f ((p : ℕ) ^ k) / (p : ℂ) ^ k
  have hS_succ (n : ℕ) : S (n + 1) = S n + f ((p : ℕ) ^ n) / (p : ℂ) ^ n := sum_range_succ _ _
  have hpart (M : ℕ) :
      ∑ k ∈ range (M + 1), g ((p : ℕ) ^ k) / (p : ℂ) ^ k = S (M + 1) - (p : ℂ)⁻¹ * S M := by
    induction M with
    | zero => simp [S, g, hf.map_one]
    | succ M ih =>
      rw [sum_range_succ, ih, hS_succ (M + 1), hS_succ M,
        ArithmeticFunction.moebius_mul_apply_prime_pow_succ hp M, pow_succ' (p : ℂ) M]
      field_simp [Nat.cast_ne_zero.mpr hp.ne_zero]
      ring
  have heq := tendsto_nhds_unique (((hsum_f.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)).sub
    (tendsto_const_nhds.mul hsum_f.tendsto_sum_tsum_nat)).congr fun M ↦ (hpart M).symm)
    (hsum_g_loc.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1))
  rwa [← one_sub_mul] at heq

/-- Delange–Selberg–Wintner Euler product theorem for `1`-bounded multiplicative functions
with `∑_p ‖1 - f(p)‖ / p < ∞` (`x → ∞`). -/
theorem delangeSelberg_meanBoundedMultiplicative
    {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative) (hf_bd : ∀ n, ‖f n‖ ≤ 1)
    (hprime : Summable (fun p : ℕ ↦ if p.Prime then ‖1 - f p‖ / (p : ℝ) else 0)) :
    Summable (fun n : ℕ ↦
        ‖((ArithmeticFunction.moebius : ArithmeticFunction ℂ) * f) n‖ / (n : ℝ)) ∧
      HasProd (fun p : Nat.Primes ↦
          (1 - (p : ℂ)⁻¹) * ∑' k : ℕ, f ((p : ℕ) ^ k) / (p : ℂ) ^ k)
        (∑' d : ℕ, ((ArithmeticFunction.moebius : ArithmeticFunction ℂ) * f) d / (d : ℂ)) ∧
      Tendsto (fun x : ℝ ↦ (x : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n)
        atTop (𝓝 (∏' p : Nat.Primes,
          (1 - (p : ℂ)⁻¹) * ∑' k : ℕ, f ((p : ℕ) ^ k) / (p : ℂ) ^ k)) := by
  let g : ArithmeticFunction ℂ := (ArithmeticFunction.moebius : ArithmeticFunction ℂ) * f
  obtain ⟨hsum_g, hmeanN⟩ := delangeHalasz_meanValue_boundedMultiplicative hf hf_bd hprime
  have hg_mult : g.IsMultiplicative := ArithmeticFunction.isMultiplicative_moebius_mul hf
  have hprod : HasProd (fun p : Nat.Primes ↦
      (1 - (p : ℂ)⁻¹) * ∑' k : ℕ, f ((p : ℕ) ^ k) / (p : ℂ) ^ k) (∑' d : ℕ, g d / (d : ℂ)) :=
    (EulerProduct.eulerProduct_hasProd (by simp [hg_mult.map_one]) (fun {m n} hmn ↦ by
        change g (m * n) / ((m * n : ℕ) : ℂ) = (g m / (m : ℂ)) * (g n / (n : ℂ))
        rw [hg_mult.map_mul_of_coprime hmn, Nat.cast_mul, div_mul_div_comm])
      (hsum_g.congr fun n ↦ by simp only [g, norm_div, Complex.norm_natCast])
      (by simp)).congr_fun fun p ↦ by
        simp only [Nat.cast_pow]
        exact localEulerFactor_eq_moebius_mul_tsum hf hf_bd hsum_g p
  have hmean := tendsto_inv_real_sum_of_tendsto_inv_nat hmeanN
  rw [← hprod.tprod_eq] at hmean
  exact ⟨hsum_g, hprod, hmean⟩

/-- Erdős–Wintner characteristic-function mean-value theorem for real-valued strongly additive
functions with `∑_p |f(p)| / p < ∞` (`x → ∞`). -/
theorem erdosWintner_stronglyAdditive_charFun_meanValue
    {f : ℕ → ℝ} (hf : NumberTheory.TuranKubilius.IsStronglyAdditiveArithFn f)
    (hsum : Summable (fun p : ℕ ↦ if p.Prime then |f p| / (p : ℝ) else 0)) (t : ℝ) :
    Tendsto (fun x : ℝ ↦
        (x : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Complex.exp (Complex.I * t * f n))
      atTop (𝓝 (∏' p : Nat.Primes,
        (1 - (p : ℂ)⁻¹ + (p : ℂ)⁻¹ * Complex.exp (Complex.I * t * f p)))) := by
  -- Step 1: Package `F(n) = exp (i t f(n))` as a `1`-bounded multiplicative arithmetic function.
  let F : ArithmeticFunction ℂ :=
    ⟨fun n ↦ if n = 0 then 0 else Complex.exp (Complex.I * t * f n), by simp⟩
  have hF_mult : F.IsMultiplicative := ⟨by simp [F, hf.map_one], fun {m n} hcop ↦ by
    rcases eq_or_ne m 0 with rfl | hm; · simp [F]
    rcases eq_or_ne n 0 with rfl | hn; · simp [F]
    dsimp [F]
    simp only [hm, hn, mul_ne_zero hm hn, ↓reduceIte, hf.map_mul_of_coprime hm hn hcop]
    push_cast
    rw [mul_add, Complex.exp_add]⟩
  have hF_bd : ∀ n, ‖F n‖ ≤ 1 := fun n ↦ by
    dsimp [F]
    split_ifs
    · norm_num
    · rw [show Complex.I * (t : ℂ) * (f n : ℂ) = ((t * f n : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hF_prime : Summable (fun p : ℕ ↦ if p.Prime then ‖1 - F p‖ / (p : ℝ) else 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun p ↦ by
      split_ifs with hp; swap; · simp
      have h1 : ‖1 - F p‖ ≤ |t| * |f p| := by
        dsimp [F]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp.ne_zero), norm_sub_rev,
          show Complex.I * (t : ℂ) * (f p : ℂ) = Complex.I * ((t * f p : ℝ) : ℂ) by
            push_cast; ring]
        exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (by rw [Real.norm_eq_abs, abs_mul])
      exact (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)).trans_eq (by ring))
      (hsum.mul_left |t|)
  -- Step 2: Apply Delange–Selberg–Wintner and sum each geometric prime-power factor.
  have hdel := (delangeSelberg_meanBoundedMultiplicative hF_mult hF_bd hF_prime).2.2
  have hfac (p : Nat.Primes) : (1 - (p : ℂ)⁻¹) * ∑' k : ℕ, F ((p : ℕ) ^ k) / (p : ℂ) ^ k =
      1 - (p : ℂ)⁻¹ + (p : ℂ)⁻¹ * Complex.exp (Complex.I * t * f p) := by
    have hp : (p : ℕ).Prime := p.2
    have hnorm : ‖((p : ℂ)⁻¹)‖ < 1 := by
      simpa [norm_inv, Complex.norm_natCast] using
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt) : ((p : ℕ) : ℝ)⁻¹ < 1)
    have hp1 : (p : ℂ)⁻¹ ≠ 1 := fun h ↦ by
      have h1 := congrArg (‖·‖) h
      rw [norm_one] at h1
      linarith [hnorm]
    have hsum_F : Summable (fun k : ℕ ↦ F ((p : ℕ) ^ k) / (p : ℂ) ^ k) :=
      summable_prime_pow_div_of_norm_le_one hF_bd hp
    have hFp : F p = Complex.exp (Complex.I * t * f p) := by
      dsimp [F]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp.ne_zero)]
    have hFpow (k : ℕ) : F ((p : ℕ) ^ (k + 1)) = F p := by
      simp [F, hp.ne_zero, hf.map_prime_pow hp (Nat.succ_pos k)]
    rw [hsum_F.tsum_eq_zero_add, pow_zero, pow_zero, div_one, hF_mult.map_one, show ∑' k : ℕ,
      F ((p : ℕ) ^ (k + 1)) / (p : ℂ) ^ (k + 1) = F p * ((p : ℂ)⁻¹ * (1 - (p : ℂ)⁻¹)⁻¹) by
        simp_rw [hFpow, div_eq_mul_inv, ← inv_pow, pow_succ, mul_left_comm (F p)]
        rw [tsum_mul_right, tsum_geometric_of_norm_lt_one hnorm]
        ring, hFp]
    field_simp [sub_ne_zero.mpr hp1.symm]
  simp_rw [hfac] at hdel
  refine hdel.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun x _ ↦ congrArg _ (sum_congr rfl
    fun _ hn ↦ by
      dsimp [F]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hn).1)]))

/-- Squarefree indicator asymptotic density `(x : ℝ)⁻¹ * ∑_{n ≤ x} 1_{Squarefree n} → 6 / π ^ 2`. -/
theorem squarefreeIndicator_meanValue :
    Tendsto (fun x : ℝ ↦
        x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (if Squarefree n then (1 : ℝ) else 0))
      atTop (𝓝 (6 / Real.pi ^ 2)) := by
  let sqf : ArithmeticFunction ℂ := ⟨fun n ↦ if Squarefree n then (1 : ℂ) else 0, by simp⟩
  have hsq_mult : sqf.IsMultiplicative := ⟨by simp [sqf], fun {m n} hcop ↦ by
    rcases eq_or_ne m 0 with rfl | hm; · simp [sqf]
    rcases eq_or_ne n 0 with rfl | hn; · simp [sqf]
    dsimp [sqf]
    by_cases sm : Squarefree m <;> by_cases sn : Squarefree n <;>
      simp [sm, sn, Nat.squarefree_mul hcop]⟩
  have hsq_prime : Summable (fun p : ℕ ↦ if p.Prime then ‖1 - sqf p‖ / (p : ℝ) else 0) :=
    (summable_zero : Summable (fun _ : ℕ ↦ (0 : ℝ))).congr fun p ↦ by
      split_ifs with hp
      · simp [sqf, (Nat.prime_iff.mp hp).squarefree]
      · rfl
  have hdel := (delangeSelberg_meanBoundedMultiplicative hsq_mult
    (fun n ↦ by dsimp [sqf]; split_ifs <;> norm_num) hsq_prime).2.2
  have hfac (p : Nat.Primes) :
      (1 - (p : ℂ)⁻¹) * ∑' k : ℕ, sqf ((p : ℕ) ^ k) / (p : ℂ) ^ k = 1 - 1 / (p : ℂ) ^ 2 := by
    have hp : (p : ℕ).Prime := p.2
    have hnot (j : ℕ) : ¬ Squarefree ((p : ℕ) ^ (j + 2)) := fun h ↦
      hp.ne_one (Nat.isUnit_iff.mp (h p (by rw [← pow_two]; exact pow_dvd_pow (p : ℕ) (by omega))))
    have hts : ∑' k : ℕ, sqf ((p : ℕ) ^ k) / (p : ℂ) ^ k = 1 + (p : ℂ)⁻¹ := by
      rw [tsum_eq_sum (s := {0, 1}), sum_pair (by decide : (0 : ℕ) ≠ 1)]
      · simp [sqf, (Nat.prime_iff.mp hp).squarefree, one_div]
      · intro k hk
        simp only [mem_insert, mem_singleton, not_or] at hk
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ k)
        simp [sqf, hnot j]
    rw [hts]
    ring
  simp_rw [hfac, EulerProduct.hasProd_primes_one_sub_inv_sq.tprod_eq] at hdel
  have hlim : (6 / (Real.pi : ℂ) ^ 2).re = 6 / Real.pi ^ 2 := by norm_cast
  refine ((Complex.continuous_re.continuousAt.tendsto.comp hdel).mono_right
    (le_of_eq (congrArg 𝓝 hlim))).congr fun x ↦ ?_
  dsimp only [Function.comp_apply]
  rw [show ((x : ℂ)⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, sqf n) = ((x⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊,
      if Squarefree n then (1 : ℝ) else 0 : ℝ) : ℂ) by
    push_cast; exact congrArg _ (sum_congr rfl fun _ _ ↦ by dsimp [sqf]; split_ifs <;> simp),
    Complex.ofReal_re]

end PaperLib.NumberTheory.Probabilistic
