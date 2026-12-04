module

public import PaperLib.NumberTheory.ArithmeticFunction.ErdosKac.Basic
public import PaperLib.Probability.Moments.CarlemanWeakConvergence
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.NumberTheory.ArithmeticFunction.ErdosKac.CentralMoments
import PaperLib.NumberTheory.SelbergDelange.PrimePowerSums
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Erdős--Kac Central Limit Theorem and Turán Expectation/Variance Bounds

This module proves the Erdős--Kac central limit theorem for the distinct prime-factor counting
function $\omega(n)$ and unconditional Turán expectation and variance bounds for $\omega(n)$ and
$\Omega(n)$ under standard Lean axioms.

## Main definitions

- `PaperLib.ProbabilityTheory.standardGaussianMeasure`:
  the standard Gaussian law $\mathcal{N}(0, 1)$ as a `ProbabilityMeasure ℝ`.
- `PaperLib.ArithmeticFunction.empiricalProbabilityMeasure`,
  `PaperLib.ArithmeticFunction.standardizedCardDistinctFactors`,
  `PaperLib.ArithmeticFunction.standardizedCardDistinctFactorsMeasure`,
  `PaperLib.ArithmeticFunction.selfCenteredCardDistinctFactors`,
  `PaperLib.ArithmeticFunction.selfCenteredCardDistinctFactorsMeasure`:
  standardized distinct prime-factor counts $(\omega(n) - \log \log N) / \sqrt{\log \log N}$ and
  $(\omega(n) - \log \log n) / \sqrt{\log \log n}$ together with their empirical probability
  measures on $\{1, \dots, N\}$.

## Main results

- `PaperLib.ProbabilityTheory.isMomentDeterminate_standardGaussianMeasure`:
  Carleman moment determinacy of $\mathcal{N}(0, 1)$ via odd/even Gaussian moment formulas.
- `PaperLib.ArithmeticFunction.tendstoInDistribution_standardizedCardDistinctFactors`,
  `PaperLib.ArithmeticFunction.tendstoInDistribution_selfCenteredCardDistinctFactors`,
  `PaperLib.ArithmeticFunction.tendsto_erdosKac_cdf`:
  weak convergence of the standardized and self-centered empirical measures of $\omega(n)$ to
  $\mathcal{N}(0, 1)$ (via Carleman moment determinacy, Billingsley's method of moments, and
  bounded-Lipschitz Slutsky equivalence on $[N / \log N, N]$) and pointwise convergence of the
  empirical cumulative distribution functions to the standard Gaussian cumulative distribution
  function.
- `PaperLib.ArithmeticFunction.isBigO_expectation_cardDistinctFactors`,
  `PaperLib.ArithmeticFunction.isBigO_expectation_cardFactors`,
  `PaperLib.ArithmeticFunction.isBigO_variance_cardDistinctFactors`,
  `PaperLib.ArithmeticFunction.isBigO_variance_cardFactors`:
  unconditional $O(\log \log N)$ expectation and variance bounds for $\omega(n)$ and $\Omega(n)$
  derived from the Turán--Kubilius inequality.

## References

- P. Erdős and M. Kac, *The Gaussian law of errors in the theory of additive number theoretic
  functions*, Amer. J. Math. 62 (1940), 738--742, doi:10.2307/2371483.
- A. Rényi and P. Turán, *On a theorem of Erdős--Kac*, Acta Arith. 4 (1958), 71--84,
  doi:10.4064/aa-4-1-71-84.
- P. D. T. A. Elliott, *Probabilistic Number Theory I & II*, Grundlehren der mathematischen
  Wissenschaften, vols. 239--240, Springer, 1979--1980, doi:10.1007/978-1-4612-9989-9.
- A. Granville and K. Soundararajan, *Sieving and the Erdős--Kac theorem*, in Equidistribution
  in Number Theory, An Introduction, NATO Sci. Ser. II Math. Phys. Chem., vol. 237, Springer,
  2007, pp. 15--27, doi:10.1007/978-1-4020-5404-4_2.
- A. J. Harper, *Two new proofs of the Erdős--Kac theorem, with bound on the rate of convergence,
  by Stein's method for distributional approximations*, Math. Proc. Cambridge Philos. Soc. 147
  (2009), no. 1, 95--114, doi:10.1017/s0305004109002412.
- G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, Graduate Studies in
  Mathematics, vol. 163, American Mathematical Society, 2015, doi:10.1090/gsm/163.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Nat NNReal Real

section
open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### Part 1: Standard Gaussian Measure and Carleman Moment Determinacy -/

/-- The standard Gaussian probability measure $\mathcal{N}(0, 1)$ on $\mathbb{R}$. -/
noncomputable def standardGaussianMeasure : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 1, instIsProbabilityMeasureGaussianReal 0 1⟩

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.standardGaussianMeasure`. -/
lemma standardGaussianMeasure_def :
    standardGaussianMeasure = ⟨gaussianReal 0 1, instIsProbabilityMeasureGaussianReal 0 1⟩ := by
  rfl

@[simp, grind =]
lemma coe_standardGaussianMeasure :
    (standardGaussianMeasure : Measure ℝ) = gaussianReal 0 1 := by rfl

/-- Every polynomial monomial `x ↦ x ^ k` is integrable under `standardGaussianMeasure`. -/
theorem integrable_pow_standardGaussianMeasure (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (standardGaussianMeasure : Measure ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have h := (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) k).integrable_norm_rpow
      (by positivity) ENNReal.coe_ne_top
    exact h.mono' (continuous_id.pow k).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simp)

/-- Even raw moments of `standardGaussianMeasure`: `∫ x ^ (2 * m) = (2 * m - 1)‼`. -/
theorem integral_pow_two_mul_standardGaussianMeasure (m : ℕ) :
    ∫ x : ℝ, x ^ (2 * m) ∂(standardGaussianMeasure : Measure ℝ) = ((2 * m - 1 : ℕ)‼ : ℝ) := by
  simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 m

/-- Odd raw moments of `standardGaussianMeasure` vanish: `∫ x ^ (2 * m + 1) = 0`. -/
theorem integral_pow_two_mul_add_one_standardGaussianMeasure (m : ℕ) :
    ∫ x : ℝ, x ^ (2 * m + 1) ∂(standardGaussianMeasure : Measure ℝ) = 0 := by
  have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 m
  simpa [centralMoment] using h

/-- Closed-form raw moments of `standardGaussianMeasure` of arbitrary order `k : ℕ`. -/
theorem integral_pow_standardGaussianMeasure (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂(standardGaussianMeasure : Measure ℝ) =
      if Even k then ((k - 1 : ℕ)‼ : ℝ) else 0 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [ite_eq_left ⟨m, rfl⟩, show m + m = 2 * m by omega]
    exact integral_pow_two_mul_standardGaussianMeasure m
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩)]
    exact integral_pow_two_mul_add_one_standardGaussianMeasure m

private lemma doubleFactorial_two_mul_sub_one_le_pow (n : ℕ) :
    (2 * n - 1 : ℕ)‼ ≤ (2 * n) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : (2 * (n + 1) - 1 : ℕ)‼ = (2 * n + 1) * (2 * n - 1 : ℕ)‼ := by
      rcases n with _ | n
      · simp
      · rw [show 2 * (n + 1 + 1) - 1 = 2 * (n + 1) + 1 by omega,
          show 2 * (n + 1) + 1 = (2 * (n + 1) - 1) + 2 by omega, Nat.doubleFactorial_add_two]
    rw [hstep, pow_succ']
    exact Nat.mul_le_mul (by omega) (ih.trans (Nat.pow_le_pow_left (by omega) n))

/-- **Moment determinacy of $\mathcal{N}(0, 1)$**: `standardGaussianMeasure` is uniquely determined
by its sequence of moments via Carleman's criterion. -/
theorem isMomentDeterminate_standardGaussianMeasure :
    IsMomentDeterminate standardGaussianMeasure := by
  refine isMomentDeterminate_of_carleman integrable_pow_standardGaussianMeasure ?_
  refine satisfiesCarlemanSeries_of_le_two_mul_pow
    (m := fun k ↦ ∫ x : ℝ, x ^ k ∂(standardGaussianMeasure : Measure ℝ)) zero_lt_one fun n hn ↦ ?_
  rw [integral_pow_two_mul_standardGaussianMeasure]
  refine ⟨Nat.cast_nonneg _, ?_⟩
  have h1 : (2 * n - 1 : ℕ)‼ ≤ (2 * n) ^ (2 * n) :=
    (doubleFactorial_two_mul_sub_one_le_pow n).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  simpa [one_mul] using (Nat.cast_le (α := ℝ).mpr h1)

end PaperLib.ProbabilityTheory

end

open ArithmeticFunction ProbabilityTheory

namespace PaperLib.ArithmeticFunction

/-! ### Part 2: Empirical Uniform Measures and Standardized Prime-Factor Counts -/

private lemma integrable_uniformIccMeasure (N : ℕ) (g : ℕ → ℝ) :
    Integrable g (PaperLib.Nat.uniformIccMeasure N) := by
  rw [PaperLib.Nat.uniformIccMeasure_def]
  change Integrable g (∑ a ∈ PaperLib.Nat.posIcc N,
    (((PaperLib.Nat.posIcc N).card : ℝ≥0∞)⁻¹) • Measure.dirac a)
  exact integrable_finsetSum_measure.2 fun _ _ ↦
    (integrable_dirac' (measurable_of_countable g).stronglyMeasurable
      eNorm_lt_top).smul_measure
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (PaperLib.Nat.nonempty_posIcc N).card_ne_zero))

/-- Pushing forward `PaperLib.Nat.uniformIccMeasure N` along any `f : ℕ → ℝ` yields a probability
measure. -/
lemma isProbabilityMeasure_map_uniformIccMeasure (f : ℕ → ℝ) (N : ℕ) :
    IsProbabilityMeasure ((PaperLib.Nat.uniformIccMeasure N).map f) :=
  ⟨by rw [Measure.map_apply (measurable_of_countable f) MeasurableSet.univ]; simp⟩

/-- Empirical probability measure of `f : ℕ → ℝ` under uniform sampling on `{1, ..., max N 1}`
(which equals `{1, ..., N}` for all `1 ≤ N` and `{1}` at `N = 0`). -/
noncomputable def empiricalProbabilityMeasure (f : ℕ → ℝ) (N : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(PaperLib.Nat.uniformIccMeasure N).map f, isProbabilityMeasure_map_uniformIccMeasure f N⟩

/-- Definitional unfolding of `PaperLib.ArithmeticFunction.empiricalProbabilityMeasure`. -/
lemma empiricalProbabilityMeasure_def (f : ℕ → ℝ) (N : ℕ) :
    empiricalProbabilityMeasure f N =
      ⟨(PaperLib.Nat.uniformIccMeasure N).map f,
        isProbabilityMeasure_map_uniformIccMeasure f N⟩ := by rfl

/-- Every measurable function `h : ℝ → ℝ` is integrable against the finite-support measure
`empiricalProbabilityMeasure f N`. -/
lemma integrable_empiricalProbabilityMeasure {f : ℕ → ℝ} (N : ℕ) {h : ℝ → ℝ}
    (hh : Measurable h) : Integrable h (empiricalProbabilityMeasure f N : Measure ℝ) := by
  rw [empiricalProbabilityMeasure_def]
  exact (integrable_map_measure hh.aestronglyMeasurable
    (measurable_of_countable f).aemeasurable).mpr
    (integrable_uniformIccMeasure N (h ∘ f))

/-- Integral of a measurable function `h : ℝ → ℝ` against `empiricalProbabilityMeasure f N` for
`1 ≤ N`. -/
lemma integral_empiricalProbabilityMeasure {f : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N) {h : ℝ → ℝ}
    (hh : Measurable h) :
    ∫ x : ℝ, h x ∂(empiricalProbabilityMeasure f N : Measure ℝ) =
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, h (f n) := by
  rw [empiricalProbabilityMeasure_def]
  change ∫ x : ℝ, h x ∂((PaperLib.Nat.uniformIccMeasure N).map f) = _
  rw [integral_map (measurable_of_countable f).aemeasurable hh.aestronglyMeasurable]
  exact PaperLib.Nat.integral_uniformIccMeasure hN (fun n ↦ h (f n))

/-- Measure of a measurable set `s` under `empiricalProbabilityMeasure f N` for `1 ≤ N`. -/
lemma empiricalProbabilityMeasure_apply {f : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N) {s : Set ℝ}
    (hs : MeasurableSet s) [DecidablePred (fun n ↦ f n ∈ s)] :
    ((empiricalProbabilityMeasure f N : Measure ℝ) s).toReal =
      (((Finset.Icc 1 N).filter (fun n ↦ f n ∈ s)).card : ℝ) / (N : ℝ) := by
  classical
  rw [empiricalProbabilityMeasure_def]
  change ((PaperLib.Nat.uniformIccMeasure N).map f s).toReal = _
  rw [Measure.map_apply (measurable_of_countable f) hs, ← measureReal_def,
    PaperLib.Nat.measureReal_uniformIccMeasure hN]
  congr 2
  exact congrArg Finset.card (Finset.filter_congr fun _ _ ↦ Iff.rfl)

/-- Standardized distinct prime-factor count `(ω(n) - log (log N)) / sqrt (log (log N))`. -/
noncomputable def standardizedCardDistinctFactors (N n : ℕ) : ℝ :=
  ((cardDistinctFactors n : ℝ) - Real.log (Real.log (N : ℝ))) /
    Real.sqrt (Real.log (Real.log (N : ℝ)))

/-- Definitional unfolding of `PaperLib.ArithmeticFunction.standardizedCardDistinctFactors`. -/
lemma standardizedCardDistinctFactors_def (N n : ℕ) :
    standardizedCardDistinctFactors N n =
      ((cardDistinctFactors n : ℝ) - Real.log (Real.log (N : ℝ))) /
        Real.sqrt (Real.log (Real.log (N : ℝ))) := by rfl

@[grind =]
lemma standardizedCardDistinctFactors_apply (N n : ℕ) :
    standardizedCardDistinctFactors N n =
      ((cardDistinctFactors n : ℝ) - Real.log (Real.log (N : ℝ))) /
        Real.sqrt (Real.log (Real.log (N : ℝ))) := by rfl

/-- Empirical probability distribution of `(ω(n) - log (log N)) / sqrt (log (log N))` for
`n` uniform in `{1, ..., max N 1}` (agreeing with `{1, ..., N}` for `1 ≤ N`). -/
noncomputable def standardizedCardDistinctFactorsMeasure (N : ℕ) : ProbabilityMeasure ℝ :=
  empiricalProbabilityMeasure (standardizedCardDistinctFactors N) N

/-- Definitional unfolding of
`PaperLib.ArithmeticFunction.standardizedCardDistinctFactorsMeasure`. -/
lemma standardizedCardDistinctFactorsMeasure_def (N : ℕ) :
    standardizedCardDistinctFactorsMeasure N =
      empiricalProbabilityMeasure (standardizedCardDistinctFactors N) N := by rfl

/-- Every monomial `x ↦ x ^ k` is integrable under `standardizedCardDistinctFactorsMeasure N`. -/
theorem integrable_pow_standardizedCardDistinctFactorsMeasure (N k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (standardizedCardDistinctFactorsMeasure N : Measure ℝ) := by
  rw [standardizedCardDistinctFactorsMeasure_def]
  exact integrable_empiricalProbabilityMeasure N (continuous_id.pow k).measurable

/-- Moment identity for `standardizedCardDistinctFactorsMeasure N` (`1 ≤ N`). -/
theorem integral_pow_standardizedCardDistinctFactorsMeasure {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂(standardizedCardDistinctFactorsMeasure N : Measure ℝ) =
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (standardizedCardDistinctFactors N n) ^ k := by
  rw [standardizedCardDistinctFactorsMeasure_def]
  exact integral_empiricalProbabilityMeasure hN (continuous_id.pow k).measurable

/-- Self-centered standardized distinct prime-factor count
`(ω(n) - log (log n)) / sqrt (log (log n))`. -/
noncomputable def selfCenteredCardDistinctFactors (n : ℕ) : ℝ :=
  ((cardDistinctFactors n : ℝ) - Real.log (Real.log (n : ℝ))) /
    Real.sqrt (Real.log (Real.log (n : ℝ)))

/-- Definitional unfolding of `PaperLib.ArithmeticFunction.selfCenteredCardDistinctFactors`. -/
lemma selfCenteredCardDistinctFactors_def (n : ℕ) :
    selfCenteredCardDistinctFactors n =
      ((cardDistinctFactors n : ℝ) - Real.log (Real.log (n : ℝ))) /
        Real.sqrt (Real.log (Real.log (n : ℝ))) := by rfl

@[grind =]
lemma selfCenteredCardDistinctFactors_apply (n : ℕ) :
    selfCenteredCardDistinctFactors n =
      ((cardDistinctFactors n : ℝ) - Real.log (Real.log (n : ℝ))) /
        Real.sqrt (Real.log (Real.log (n : ℝ))) := by rfl

/-- Empirical probability distribution of `(ω(n) - log (log n)) / sqrt (log (log n))` for
`n` uniform in `{1, ..., max N 1}` (agreeing with `{1, ..., N}` for `1 ≤ N`). -/
noncomputable def selfCenteredCardDistinctFactorsMeasure (N : ℕ) : ProbabilityMeasure ℝ :=
  empiricalProbabilityMeasure selfCenteredCardDistinctFactors N

/-- Definitional unfolding of `PaperLib.ArithmeticFunction.selfCenteredCardDistinctFactorsMeasure`.
-/
lemma selfCenteredCardDistinctFactorsMeasure_def (N : ℕ) :
    selfCenteredCardDistinctFactorsMeasure N =
      empiricalProbabilityMeasure selfCenteredCardDistinctFactors N := by rfl

/-! ### Part 3: Erdős--Kac Central Limit Theorem (Weak and CDF Convergence) -/

private lemma log_log_pos_of_three_le {N : ℕ} (hN : 3 ≤ N) :
    0 < Real.log (Real.log (N : ℝ)) := by
  have hexp : Real.exp 1 < (N : ℝ) := by
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Real.exp_one_lt_d9]
  have hlog : 1 < Real.log (N : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp
  exact Real.log_pos hlog

private lemma one_le_log_log_of_twentyseven_le {N : ℕ} (hN : 27 ≤ N) :
    1 ≤ Real.log (Real.log (N : ℝ)) := by
  have hexp3 : Real.exp 3 < (N : ℝ) := by
    have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h3 : (Real.exp 1) ^ 3 < 3 ^ 3 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by omega)
    have h27 : (27 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [(by norm_num : (3 : ℝ) ^ 3 = 27)]
  have hlog3 : 3 < Real.log (N : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 3) hexp3
  have hexp1 : Real.exp 1 < Real.log (N : ℝ) := by linarith [Real.exp_one_lt_d9]
  simpa [Real.log_exp] using (Real.log_lt_log (Real.exp_pos 1) hexp1).le

private lemma tendsto_log_log_natCast :
    Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma tendsto_inv_sqrt_log_log :
    Tendsto (fun N : ℕ ↦ 1 / Real.sqrt (Real.log (Real.log (N : ℝ)))) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_log_log_natCast)

/-- All raw moments of `standardizedCardDistinctFactorsMeasure N` converge as `N → ∞` to the
corresponding moments of `ProbabilityTheory.standardGaussianMeasure`. -/
theorem tendsto_integral_pow_standardizedCardDistinctFactorsMeasure (k : ℕ) :
    Tendsto (fun N : ℕ ↦
        ∫ x : ℝ, x ^ k ∂(standardizedCardDistinctFactorsMeasure N : Measure ℝ))
      atTop
      (𝓝 (∫ x : ℝ, x ^ k ∂(ProbabilityTheory.standardGaussianMeasure : Measure ℝ))) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by omega,
      ProbabilityTheory.integral_pow_two_mul_standardGaussianMeasure]
    rcases eq_or_ne m 0 with rfl | _
    · simp only [mul_zero]
      have h0 : ∀ N : ℕ, 1 ≤ N →
          ∫ x : ℝ, x ^ 0 ∂(standardizedCardDistinctFactorsMeasure N : Measure ℝ) = 1 := by
        intro N hN
        rw [integral_pow_standardizedCardDistinctFactorsMeasure hN 0]
        simp only [pow_zero, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
          mul_one]
        exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
      rw [show ((0 - 1 : ℕ)‼ : ℝ) = 1 by norm_num]
      exact tendsto_const_nhds.congr'
        (by filter_upwards [eventually_ge_atTop 1] with N hN; exact (h0 N hN).symm)
    · have heven : Even (2 * m) := ⟨m, by ring⟩
      obtain ⟨C, hC⟩ := (isBigO_centralMoment_cardDistinctFactors_even heven).bound
      rw [← tendsto_sub_nhds_zero_iff]
      refine squeeze_zero_norm' ?_
        (by simpa only [mul_zero] using tendsto_inv_sqrt_log_log.const_mul C)
      filter_upwards [hC, eventually_ge_atTop 3] with N hCN hN3
      have hL₀_pos : 0 < Real.log (Real.log (N : ℝ)) := log_log_pos_of_three_le hN3
      set L₀ : ℝ := Real.log (Real.log (N : ℝ))
      have hpow_eq : (Real.sqrt L₀) ^ (2 * m) = L₀ ^ (((2 * m : ℕ) : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL₀_pos.le]
        congr 1; push_cast; ring
      have hLpow_pos : 0 < L₀ ^ (((2 * m : ℕ) : ℝ) / 2) := Real.rpow_pos_of_pos hL₀_pos _
      rw [integral_pow_standardizedCardDistinctFactorsMeasure (by omega) (2 * m)]
      have hint_eq : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          (standardizedCardDistinctFactors N n) ^ (2 * m) - ((2 * m - 1 : ℕ)‼ : ℝ) =
          ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ((cardDistinctFactors n : ℝ) - L₀) ^ (2 * m) -
            (((2 * m).factorial : ℝ) /
              ((2 : ℝ) ^ (2 * m / 2) * ((2 * m / 2).factorial : ℝ))) *
              L₀ ^ (((2 * m : ℕ) : ℝ) / 2)) / L₀ ^ (((2 * m : ℕ) : ℝ) / 2) := by
        simp_rw [standardizedCardDistinctFactors_apply, div_pow, ← Finset.sum_div]
        rw [hpow_eq, show 2 * m / 2 = m by omega, doubleFactorial_two_mul_sub_one_cast m]
        set D : ℝ := L₀ ^ (((2 * m : ℕ) : ℝ) / 2)
        have hD : D ≠ 0 := hLpow_pos.ne'
        change (N : ℝ)⁻¹ *
            ((∑ n ∈ Finset.Icc 1 N, ((cardDistinctFactors n : ℝ) - L₀) ^ (2 * m)) / D) -
          ((2 * m).factorial : ℝ) / ((2 : ℝ) ^ m * (m.factorial : ℝ)) =
          ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ((cardDistinctFactors n : ℝ) - L₀) ^ (2 * m) -
            ((2 * m).factorial : ℝ) / ((2 : ℝ) ^ m * (m.factorial : ℝ)) * D) / D
        field_simp [hD]
      rw [Real.norm_eq_abs, hint_eq, abs_div, abs_of_pos hLpow_pos,
        div_le_iff₀ hLpow_pos]
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hLpow_pos.le (by positivity))] at hCN
      refine hCN.trans_eq ?_
      push_cast
      ring
  · rw [ProbabilityTheory.integral_pow_two_mul_add_one_standardGaussianMeasure]
    have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    obtain ⟨C, hC⟩ := (isBigO_centralMoment_cardDistinctFactors_odd hodd).bound
    refine squeeze_zero_norm' ?_
      (by simpa only [mul_zero] using tendsto_inv_sqrt_log_log.const_mul C)
    filter_upwards [hC, eventually_ge_atTop 3] with N hCN hN3
    have hL₀_pos : 0 < Real.log (Real.log (N : ℝ)) := log_log_pos_of_three_le hN3
    set L₀ : ℝ := Real.log (Real.log (N : ℝ))
    have hpow_eq : (Real.sqrt L₀) ^ (2 * m + 1) = L₀ ^ (((2 * m + 1 : ℕ) : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL₀_pos.le]
      congr 1; push_cast; ring
    have hLpow_pos : 0 < L₀ ^ (((2 * m + 1 : ℕ) : ℝ) / 2) := Real.rpow_pos_of_pos hL₀_pos _
    rw [integral_pow_standardizedCardDistinctFactorsMeasure (by omega) (2 * m + 1)]
    have hint_eq : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        (standardizedCardDistinctFactors N n) ^ (2 * m + 1) =
        ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ((cardDistinctFactors n : ℝ) - L₀) ^ (2 * m + 1)) /
          L₀ ^ (((2 * m + 1 : ℕ) : ℝ) / 2) := by
      simp_rw [standardizedCardDistinctFactors_apply, div_pow, ← Finset.sum_div]
      rw [hpow_eq]
      ring
    rw [Real.norm_eq_abs, hint_eq, abs_div, abs_of_pos hLpow_pos, div_le_iff₀ hLpow_pos]
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hLpow_pos.le (by positivity))] at hCN
    refine hCN.trans_eq ?_
    push_cast
    ring

/-- **Erdős--Kac Central Limit Theorem (Weak Convergence)**: the empirical distribution of
`(ω(n) - log (log N)) / sqrt (log (log N))` for `n` uniform in `{1, ..., N}` converges weakly in
`ProbabilityMeasure ℝ` as `N → ∞` to `ProbabilityTheory.standardGaussianMeasure`. -/
theorem tendstoInDistribution_standardizedCardDistinctFactors :
    Tendsto standardizedCardDistinctFactorsMeasure atTop
      (𝓝 ProbabilityTheory.standardGaussianMeasure) :=
  ProbabilityTheory.tendsto_of_tendsto_integral_pow_of_isMomentDeterminate
    ProbabilityTheory.isMomentDeterminate_standardGaussianMeasure
    (fun k ↦ Eventually.of_forall fun N ↦
      integrable_pow_standardizedCardDistinctFactorsMeasure N k)
    tendsto_integral_pow_standardizedCardDistinctFactorsMeasure

private lemma two_pow_cardDistinctFactors_le {n : ℕ} (hn : 1 ≤ n) :
    2 ^ cardDistinctFactors n ≤ n := by
  rw [cardDistinctFactors_eq_card_primeFactors]
  calc 2 ^ n.primeFactors.card
      = ∏ _p ∈ n.primeFactors, 2 := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ n.primeFactors, p :=
        Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

private lemma cardDistinctFactors_le_two_mul_log {n N : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    (cardDistinctFactors n : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have hpow : (2 : ℝ) ^ cardDistinctFactors n ≤ (N : ℝ) := by
    exact_mod_cast (two_pow_cardDistinctFactors_le hn1).trans hnN
  have hlog : (cardDistinctFactors n : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith

private lemma log_le_half_self {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2 := by
  have h1 : Real.log (x / 2) ≤ x / 2 - 1 := Real.log_le_sub_one_of_pos (half_pos hx)
  rw [Real.log_div hx.ne' two_ne_zero] at h1
  linarith [Real.log_two_lt_d9]

private lemma tendsto_log_div_self :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop Real.tendsto_sqrt_atTop)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (Real.log_nonneg hx) (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hlog : Real.log x ≤ 2 * Real.sqrt x := by
      have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
        Real.log_le_sub_one_of_pos hsqrt_pos
      rw [Real.log_sqrt hx_pos.le] at h1
      linarith
    calc Real.log x / x
        ≤ (2 * Real.sqrt x) / x := div_le_div_of_nonneg_right hlog hx_pos.le
      _ = 2 / Real.sqrt x := by
          rw [div_eq_div_iff hx_pos.ne' hsqrt_pos.ne']
          nlinarith [Real.mul_self_sqrt hx_pos.le]

private lemma two_le_log_log_of_threshold {N : ℕ} (hN : 19683 ≤ N) :
    2 ≤ Real.log (Real.log (N : ℝ)) := by
  have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hexp2 : Real.exp 2 < 9 := by
    have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : (Real.exp 1) ^ 2 < 3 ^ 2 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by omega)
    linarith [(by norm_num : (3 : ℝ) ^ 2 = 9)]
  have hexp9 : Real.exp 9 < (N : ℝ) := by
    have h2 : Real.exp 9 = (Real.exp 1) ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : (Real.exp 1) ^ 9 < 3 ^ 9 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by omega)
    have h19683 : (19683 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [(by norm_num : (3 : ℝ) ^ 9 = 19683)]
  have hlog9 : 9 < Real.log (N : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 9) hexp9
  have hexp2' : Real.exp 2 < Real.log (N : ℝ) := by linarith
  simpa [Real.log_exp] using (Real.log_lt_log (Real.exp_pos 2) hexp2').le

private lemma abs_selfCentered_sub_standardized_le {N n : ℕ} (hN : 19683 ≤ N)
    (hlow : (N : ℝ) / Real.log (N : ℝ) ≤ (n : ℝ)) (hnN : n ≤ N) :
    |selfCenteredCardDistinctFactors n - standardizedCardDistinctFactors N n| ≤
      2 * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) +
        6 / Real.sqrt (Real.log (Real.log (N : ℝ)) / 2) := by
  set L_N : ℝ := Real.log (Real.log (N : ℝ))
  set L_n : ℝ := Real.log (Real.log (n : ℝ))
  have hL_N_ge2 : 2 ≤ L_N := two_le_log_log_of_threshold hN
  have hN_pos : (0 : ℝ) < N := by positivity
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hL_N_le : L_N ≤ Real.log (N : ℝ) / 2 := log_le_half_self hlogN_pos
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (div_pos hN_pos hlogN_pos) hlow
  have hn1 : 1 ≤ n := by
    by_contra hlt; have : n = 0 := by omega
    subst this; simp at hn_pos
  have hlogn_ge : Real.log (N : ℝ) / 2 ≤ Real.log (n : ℝ) := by
    have h1 : Real.log ((N : ℝ) / Real.log (N : ℝ)) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (div_pos hN_pos hlogN_pos) hlow
    rw [Real.log_div hN_pos.ne' hlogN_pos.ne'] at h1
    linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlogn_le : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hn_pos (by exact_mod_cast hnN)
  have hL_n_le : L_n ≤ L_N := Real.log_le_log hlogn_pos hlogn_le
  have hdiff_L : L_N - L_n ≤ 2 * L_N / Real.log (N : ℝ) := by
    have hdiv_pos : 0 < Real.log (N : ℝ) / Real.log (n : ℝ) := div_pos hlogN_pos hlogn_pos
    have h1 : L_N - L_n ≤ Real.log (N : ℝ) / Real.log (n : ℝ) - 1 := by
      have := Real.log_le_sub_one_of_pos hdiv_pos
      rwa [Real.log_div hlogN_pos.ne' hlogn_pos.ne'] at this
    have h2 : Real.log (N : ℝ) / Real.log (n : ℝ) - 1 =
        (Real.log (N : ℝ) - Real.log (n : ℝ)) / Real.log (n : ℝ) := by
      field_simp [hlogn_pos.ne']
    have hsub_log : Real.log (N : ℝ) - Real.log (n : ℝ) ≤ L_N := by
      have h1' : Real.log ((N : ℝ) / Real.log (N : ℝ)) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (div_pos hN_pos hlogN_pos) hlow
      rw [Real.log_div hN_pos.ne' hlogN_pos.ne'] at h1'
      linarith
    have h3 : (Real.log (N : ℝ) - Real.log (n : ℝ)) / Real.log (n : ℝ) ≤
        L_N / (Real.log (N : ℝ) / 2) :=
      div_le_div₀ (by linarith) hsub_log (half_pos hlogN_pos) hlogn_ge
    have h4 : L_N / (Real.log (N : ℝ) / 2) = 2 * L_N / Real.log (N : ℝ) := by ring
    linarith
  have hdiff_le1 : L_N - L_n ≤ 1 := by
    have : 2 * L_N / Real.log (N : ℝ) ≤ 1 := (div_le_one hlogN_pos).mpr (by linarith)
    linarith
  have hL_n_ge_half : L_N / 2 ≤ L_n := by linarith [hL_N_ge2, hdiff_le1]
  have hL_n_ge1 : 1 ≤ L_n := by linarith [hL_N_ge2, hdiff_le1]
  have hsqrt_L_N_pos : 0 < Real.sqrt L_N := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_L_n_pos : 0 < Real.sqrt L_n := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_half_pos : 0 < Real.sqrt (L_N / 2) := Real.sqrt_pos.mpr (by linarith)
  have hdecomp : selfCenteredCardDistinctFactors n - standardizedCardDistinctFactors N n =
      (L_N - L_n) / Real.sqrt L_n +
        ((cardDistinctFactors n : ℝ) - L_N) * (1 / Real.sqrt L_n - 1 / Real.sqrt L_N) := by
    simp only [selfCenteredCardDistinctFactors_apply, standardizedCardDistinctFactors_apply]
    change ((cardDistinctFactors n : ℝ) - L_n) / Real.sqrt L_n -
      ((cardDistinctFactors n : ℝ) - L_N) / Real.sqrt L_N = _
    field_simp [hsqrt_L_n_pos.ne', hsqrt_L_N_pos.ne']
    ring
  have hterm1 : |(L_N - L_n) / Real.sqrt L_n| ≤ 2 * L_N / Real.log (N : ℝ) := by
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hL_n_le) hsqrt_L_n_pos.le)]
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt L_n := Real.one_le_sqrt.mpr hL_n_ge1
    have hdiv1 : (L_N - L_n) / Real.sqrt L_n ≤ (L_N - L_n) / 1 :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hL_n_le) zero_lt_one hsqrt_ge1
    linarith [show (L_N - L_n) / 1 = L_N - L_n by ring]
  have hterm2 : |((cardDistinctFactors n : ℝ) - L_N) * (1 / Real.sqrt L_n - 1 / Real.sqrt L_N)| ≤
      6 / Real.sqrt (L_N / 2) := by
    rw [abs_mul]
    have hω_bd : |(cardDistinctFactors n : ℝ) - L_N| ≤ 3 * Real.log (N : ℝ) := by
      have hω_le := cardDistinctFactors_le_two_mul_log hn1 hnN
      rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (cardDistinctFactors n)]
    have hinv_eq : 1 / Real.sqrt L_n - 1 / Real.sqrt L_N =
        (L_N - L_n) / (Real.sqrt L_n * Real.sqrt L_N * (Real.sqrt L_N + Real.sqrt L_n)) := by
      have hsq : (Real.sqrt L_N - Real.sqrt L_n) * (Real.sqrt L_N + Real.sqrt L_n) = L_N - L_n := by
        nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ L_N),
          Real.mul_self_sqrt (by linarith : 0 ≤ L_n)]
      have hsum_pos : 0 < Real.sqrt L_N + Real.sqrt L_n := by positivity
      field_simp [hsqrt_L_n_pos.ne', hsqrt_L_N_pos.ne', hsum_pos.ne']
      linarith
    have hinv_nn : 0 ≤ 1 / Real.sqrt L_n - 1 / Real.sqrt L_N := by
      rw [hinv_eq]; exact div_nonneg (sub_nonneg.mpr hL_n_le) (by positivity)
    have hdenom : Real.sqrt (L_N / 2) * L_N ≤
        Real.sqrt L_n * Real.sqrt L_N * (Real.sqrt L_N + Real.sqrt L_n) := by
      have h1 : Real.sqrt (L_N / 2) ≤ Real.sqrt L_n := Real.sqrt_le_sqrt hL_n_ge_half
      have h2 : Real.sqrt L_N ≤ Real.sqrt L_N + Real.sqrt L_n :=
        le_add_of_nonneg_right hsqrt_L_n_pos.le
      calc Real.sqrt (L_N / 2) * L_N
          = Real.sqrt (L_N / 2) * (Real.sqrt L_N * Real.sqrt L_N) := by
            rw [Real.mul_self_sqrt (by linarith)]
        _ = Real.sqrt (L_N / 2) * Real.sqrt L_N * Real.sqrt L_N := by ring
        _ ≤ Real.sqrt L_n * Real.sqrt L_N * (Real.sqrt L_N + Real.sqrt L_n) := by gcongr
    have hinv_bd : |1 / Real.sqrt L_n - 1 / Real.sqrt L_N| ≤
        (2 * L_N / Real.log (N : ℝ)) / (Real.sqrt (L_N / 2) * L_N) := by
      rw [abs_of_nonneg hinv_nn, hinv_eq]
      exact div_le_div₀ (by positivity) hdiff_L (by positivity) hdenom
    have hmul_bd := mul_le_mul hω_bd hinv_bd (abs_nonneg _) (by positivity)
    refine hmul_bd.trans_eq ?_
    rw [show (3 * Real.log (N : ℝ)) * (2 * L_N / Real.log (N : ℝ) / (Real.sqrt (L_N / 2) * L_N)) =
      (6 * L_N) / (Real.sqrt (L_N / 2) * L_N) by field_simp [hlogN_pos.ne']; ring]
    field_simp [(by linarith : L_N ≠ 0), hsqrt_half_pos.ne']
  rw [hdecomp]
  exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)

/-- **Self-Centered Erdős--Kac Central Limit Theorem**: centering and scaling by `log (log n)`
for each `n` yields the same `ProbabilityTheory.standardGaussianMeasure` weak limit as `N → ∞`. -/
theorem tendstoInDistribution_selfCenteredCardDistinctFactors :
    Tendsto selfCenteredCardDistinctFactorsMeasure atTop
      (𝓝 ProbabilityTheory.standardGaussianMeasure) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  intro f ⟨C, hC⟩ ⟨L, hL⟩
  have hstd : Tendsto (fun N ↦
      ∫ x : ℝ, f x ∂(standardizedCardDistinctFactorsMeasure N : Measure ℝ))
      atTop (𝓝 (∫ x : ℝ, f x ∂(ProbabilityTheory.standardGaussianMeasure : Measure ℝ))) :=
    (tendsto_iff_forall_lipschitz_integral_tendsto.mp
      tendstoInDistribution_standardizedCardDistinctFactors) f ⟨C, hC⟩ ⟨L, hL⟩
  have hC0 : 0 ≤ C := (dist_self (f 0)).symm.trans_le (hC 0 0)
  let δ : ℕ → ℝ := fun N ↦
    2 * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) +
      6 / Real.sqrt (Real.log (Real.log (N : ℝ)) / 2)
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ 2 * (Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)))
        atTop (𝓝 (2 * 0)) :=
      tendsto_const_nhds.mul
        (tendsto_log_div_self.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    have h2 : Tendsto (fun N : ℕ ↦ 6 / Real.sqrt (Real.log (Real.log (N : ℝ)) / 2))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp (tendsto_log_log_natCast.atTop_div_const zero_lt_two))
    simpa [δ, mul_div_assoc] using h1.add h2
  have hinvlog_tend : Tendsto (fun N : ℕ ↦ C / Real.log (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hdiff_tend : Tendsto (fun N : ℕ ↦
      ∫ x : ℝ, f x ∂(selfCenteredCardDistinctFactorsMeasure N : Measure ℝ) -
      ∫ x : ℝ, f x ∂(standardizedCardDistinctFactorsMeasure N : Measure ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hinvlog_tend.add (hδ_tend.const_mul (L : ℝ)))
    filter_upwards [eventually_ge_atTop 19683] with N hN_thresh
    have hN1 : 1 ≤ N := by omega
    have hN_pos : (0 : ℝ) < N := by positivity
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hf_meas : Measurable f := hL.continuous.measurable
    rw [selfCenteredCardDistinctFactorsMeasure_def, standardizedCardDistinctFactorsMeasure_def,
      integral_empiricalProbabilityMeasure hN1 hf_meas,
      integral_empiricalProbabilityMeasure hN1 hf_meas, ← mul_sub, ← Finset.sum_sub_distrib,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
    let S := Finset.Icc 1 N
    let S_lo := S.filter (fun n : ℕ ↦ (n : ℝ) < (N : ℝ) / Real.log (N : ℝ))
    let S_hi := S.filter (fun n : ℕ ↦ ¬ (n : ℝ) < (N : ℝ) / Real.log (N : ℝ))
    have hS_lo_card : (S_lo.card : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) := by
      have hsub : S_lo ⊆ Finset.Icc 1 ⌊(N : ℝ) / Real.log (N : ℝ)⌋₊ := fun n hn ↦ by
        rcases Finset.mem_filter.mp hn with ⟨hnS, hlt⟩
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnS).1, Nat.le_floor hlt.le⟩
      have hcard := (Finset.card_le_card hsub).trans_eq (by rw [Nat.card_Icc, Nat.add_sub_cancel])
      exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by positivity))
    have hsplit : ∑ n ∈ S,
        |f (selfCenteredCardDistinctFactors n) - f (standardizedCardDistinctFactors N n)| =
        (∑ n ∈ S_lo,
          |f (selfCenteredCardDistinctFactors n) - f (standardizedCardDistinctFactors N n)|) +
        (∑ n ∈ S_hi,
          |f (selfCenteredCardDistinctFactors n) - f (standardizedCardDistinctFactors N n)|) :=
      (Finset.sum_filter_add_sum_filter_not S
        (fun n : ℕ ↦ (n : ℝ) < (N : ℝ) / Real.log (N : ℝ)) _).symm
    have hlo_sum : (∑ n ∈ S_lo,
        |f (selfCenteredCardDistinctFactors n) - f (standardizedCardDistinctFactors N n)|) ≤
        ((N : ℝ) / Real.log (N : ℝ)) * C :=
      ((Finset.sum_le_sum fun n _ ↦ (Real.dist_eq _ _).symm.trans_le (hC _ _)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])).trans
        (mul_le_mul_of_nonneg_right hS_lo_card hC0)
    have hhi_sum : (∑ n ∈ S_hi,
        |f (selfCenteredCardDistinctFactors n) - f (standardizedCardDistinctFactors N n)|) ≤
        (N : ℝ) * ((L : ℝ) * δ N) := by
      have hS_hi_card : (S_hi.card : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (Finset.card_filter_le S _).trans_eq
          (by rw [Nat.card_Icc, Nat.add_sub_cancel])
      have hδ_nn : 0 ≤ δ N := by
        have := two_le_log_log_of_threshold hN_thresh
        dsimp [δ]; positivity
      refine ((Finset.sum_le_sum fun n hn ↦ ?_).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])).trans
        (mul_le_mul_of_nonneg_right hS_hi_card (mul_nonneg L.coe_nonneg hδ_nn))
      rcases Finset.mem_filter.mp hn with ⟨hnS, hn_not⟩
      have hlip : dist (f (selfCenteredCardDistinctFactors n))
          (f (standardizedCardDistinctFactors N n)) ≤
          (L : ℝ) * dist (selfCenteredCardDistinctFactors n)
            (standardizedCardDistinctFactors N n) := by
        have hed := hL (selfCenteredCardDistinctFactors n) (standardizedCardDistinctFactors N n)
        rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul L.coe_nonneg] at hed
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed
      rw [Real.dist_eq, Real.dist_eq] at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_left
        (abs_selfCentered_sub_standardized_le hN_thresh (not_lt.mp hn_not)
          (Finset.mem_Icc.mp hnS).2)
        L.coe_nonneg)
    calc (N : ℝ)⁻¹ * |∑ n ∈ S,
          (f (selfCenteredCardDistinctFactors n) - f (standardizedCardDistinctFactors N n))|
        ≤ (N : ℝ)⁻¹ * ∑ n ∈ S,
            |f (selfCenteredCardDistinctFactors n) - f (standardizedCardDistinctFactors N n)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN_pos.le)
      _ ≤ (N : ℝ)⁻¹ * (((N : ℝ) / Real.log (N : ℝ)) * C + (N : ℝ) * ((L : ℝ) * δ N)) := by
          rw [hsplit]; gcongr
      _ = C / Real.log (N : ℝ) + (L : ℝ) * δ N := by
          field_simp [hN_pos.ne', hlogN_pos.ne']
  simpa using hstd.add hdiff_tend

/-- **Erdős--Kac Central Limit Theorem (CDF Form)**: for every `x : ℝ`, the proportion of
`n ∈ {1, ..., N}` with `ω(n) - log (log N) ≤ x * sqrt (log (log N))` converges as `N → ∞` to the
standard normal cumulative distribution function `Φ(x)`. -/
theorem tendsto_erdosKac_cdf (x : ℝ) :
    Tendsto (fun N : ℕ ↦
        (((Finset.Icc 1 N).filter (fun n ↦
          (cardDistinctFactors n : ℝ) - Real.log (Real.log (N : ℝ)) ≤
            x * Real.sqrt (Real.log (Real.log (N : ℝ))))).card : ℝ) / (N : ℝ))
      atTop (𝓝 ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * ∫ t in Set.Iic x, Real.exp (-t ^ 2 / 2))) := by
  have hnull :
      (ProbabilityTheory.standardGaussianMeasure : Measure ℝ) (frontier (Set.Iic x)) = 0 := by
    rw [ProbabilityTheory.coe_standardGaussianMeasure, frontier_Iic]
    exact @measure_singleton _ _ _ (ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero) x
  have hmeas_tend := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    tendstoInDistribution_standardizedCardDistinctFactors hnull
  have hreal_tend : Tendsto (fun N ↦
      ((standardizedCardDistinctFactorsMeasure N : Measure ℝ) (Set.Iic x)).toReal)
      atTop (𝓝 ((ProbabilityTheory.standardGaussianMeasure : Measure ℝ) (Set.Iic x)).toReal) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hmeas_tend
  have hgauss_eq : ((ProbabilityTheory.standardGaussianMeasure : Measure ℝ) (Set.Iic x)).toReal =
      (2 * Real.pi) ^ (-(1 : ℝ) / 2) * ∫ t in Set.Iic x, Real.exp (-t ^ 2 / 2) := by
    rw [ProbabilityTheory.coe_standardGaussianMeasure,
      ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Iic x)]
    have hpdf : ∀ t : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 t =
        (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-t ^ 2 / 2) := fun t ↦ by
      rw [ProbabilityTheory.gaussianPDFReal]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), neg_div]
    simp_rw [hpdf, MeasureTheory.integral_const_mul]
    exact ENNReal.toReal_ofReal (mul_nonneg (by positivity)
      (MeasureTheory.integral_nonneg fun _ ↦ (Real.exp_pos _).le))
  rw [hgauss_eq] at hreal_tend
  refine hreal_tend.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with N hN3
  classical
  have hsqrt_pos : 0 < Real.sqrt (Real.log (Real.log (N : ℝ))) :=
    Real.sqrt_pos.mpr (log_log_pos_of_three_le hN3)
  rw [standardizedCardDistinctFactorsMeasure_def,
    empiricalProbabilityMeasure_apply (by omega : 1 ≤ N) measurableSet_Iic]
  have hfilt : (Finset.Icc 1 N).filter (fun n ↦ standardizedCardDistinctFactors N n ∈ Set.Iic x) =
      (Finset.Icc 1 N).filter (fun n ↦
        (cardDistinctFactors n : ℝ) - Real.log (Real.log (N : ℝ)) ≤
          x * Real.sqrt (Real.log (Real.log (N : ℝ)))) :=
    Finset.filter_congr fun n _ ↦ by
      simp only [Set.mem_Iic, standardizedCardDistinctFactors_apply, div_le_iff₀ hsqrt_pos]
  rw [hfilt]

/-! ### Part 4: Turán's Expectation and Variance Bounds for `ω(n)` and `Ω(n)` -/

private lemma sq_le_sixteen_mul_pow (k : ℕ) :
    (k : ℝ) ^ 2 ≤ 16 * (8 / 5 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases lt_or_ge k 4 with hk | hk
    · interval_cases k <;> norm_num
    · have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
      have h1 : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (8 / 5 : ℝ) * (k : ℝ) ^ 2 := by
        rw [Nat.cast_add, Nat.cast_one]; nlinarith
      calc ((k + 1 : ℕ) : ℝ) ^ 2
          ≤ (8 / 5 : ℝ) * (k : ℝ) ^ 2 := h1
        _ ≤ (8 / 5 : ℝ) * (16 * (8 / 5 : ℝ) ^ k) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = 16 * (8 / 5 : ℝ) ^ (k + 1) := by rw [pow_succ']; ring

private lemma sum_primesLE_sum_sq_div_pow_le (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, ∑ k ∈ Finset.Icc 2 (Nat.log p N), (k : ℝ) ^ 2 / (p : ℝ) ^ k ≤ 640 := by
  have hinner : ∀ p ∈ Nat.primesLE N,
      ∑ k ∈ Finset.Icc 2 (Nat.log p N), (k : ℝ) ^ 2 / (p : ℝ) ^ k ≤ 320 * ((p : ℝ) ^ 2)⁻¹ := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.mem_primesLE.mp hp).2.two_le
    have hp_pos : (0 : ℝ) < p := by positivity
    have hterm : ∀ k ∈ Finset.Icc 2 (Nat.log p N),
        (k : ℝ) ^ 2 / (p : ℝ) ^ k ≤ (64 * ((p : ℝ) ^ 2)⁻¹) * (4 / 5 : ℝ) ^ k := fun k hk ↦ by
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hpow_p : (p : ℝ) ^ 2 * (2 : ℝ) ^ (k - 2) ≤ (p : ℝ) ^ k := by
        have h1 : (2 : ℝ) ^ (k - 2) ≤ (p : ℝ) ^ (k - 2) :=
          pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp2) (k - 2)
        calc (p : ℝ) ^ 2 * (2 : ℝ) ^ (k - 2)
            ≤ (p : ℝ) ^ 2 * (p : ℝ) ^ (k - 2) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ = (p : ℝ) ^ k := by rw [← pow_add, show 2 + (k - 2) = k by omega]
      have hnum := sq_le_sixteen_mul_pow k
      calc (k : ℝ) ^ 2 / (p : ℝ) ^ k
          ≤ (16 * (8 / 5 : ℝ) ^ k) / ((p : ℝ) ^ 2 * (2 : ℝ) ^ (k - 2)) :=
            div_le_div₀ (by positivity) hnum (by positivity) hpow_p
        _ = (64 * ((p : ℝ) ^ 2)⁻¹) * (4 / 5 : ℝ) ^ k := by
            have h2k : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 2) * 4 := by
              rw [show k = (k - 2) + 2 by omega, pow_add]; norm_num
            have h85 : (8 / 5 : ℝ) ^ k = (4 / 5 : ℝ) ^ k * (2 : ℝ) ^ k := by
              rw [← mul_pow]; norm_num
            rw [h85, h2k]
            field_simp [hp_pos.ne']
            ring
    have hsub : Finset.Icc 2 (Nat.log p N) ⊆ Finset.range (Nat.log p N + 1) := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
    have hgeom : ∑ k ∈ Finset.range (Nat.log p N + 1), (4 / 5 : ℝ) ^ k ≤ 5 := by
      rw [geom_sum_eq (by norm_num : (4 / 5 : ℝ) ≠ 1),
        show ((4 / 5 : ℝ) ^ (Nat.log p N + 1) - 1) / (4 / 5 - 1) =
          5 - 5 * (4 / 5 : ℝ) ^ (Nat.log p N + 1) by ring]
      linarith [show (0 : ℝ) ≤ (4 / 5 : ℝ) ^ (Nat.log p N + 1) by positivity]
    calc ∑ k ∈ Finset.Icc 2 (Nat.log p N), (k : ℝ) ^ 2 / (p : ℝ) ^ k
        ≤ ∑ k ∈ Finset.Icc 2 (Nat.log p N), (64 * ((p : ℝ) ^ 2)⁻¹) * (4 / 5 : ℝ) ^ k :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ k ∈ Finset.range (Nat.log p N + 1), (64 * ((p : ℝ) ^ 2)⁻¹) * (4 / 5 : ℝ) ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = (64 * ((p : ℝ) ^ 2)⁻¹) * ∑ k ∈ Finset.range (Nat.log p N + 1), (4 / 5 : ℝ) ^ k :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (64 * ((p : ℝ) ^ 2)⁻¹) * 5 := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 320 * ((p : ℝ) ^ 2)⁻¹ := by ring
  calc ∑ p ∈ Nat.primesLE N, ∑ k ∈ Finset.Icc 2 (Nat.log p N), (k : ℝ) ^ 2 / (p : ℝ) ^ k
      ≤ ∑ p ∈ Nat.primesLE N, 320 * ((p : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum hinner
    _ = 320 * ∑ p ∈ Nat.primesLE N, ((p : ℝ) ^ 2)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ 320 * 2 := mul_le_mul_of_nonneg_left (sum_primesLE_inv_sq_le_two N) (by norm_num)
    _ = 640 := by ring

private lemma sum_higher_primePowers_div_le (N : ℕ) (g : ℕ → ℝ)
    (hg_le : ∀ p k : ℕ, p.Prime → 2 ≤ k → g (p ^ k) ≤ (k : ℝ) ^ 2) :
    ∑ q ∈ (Nat.primePowersLE N).filter (fun q ↦ ¬ q.Prime), g q / (q : ℝ) ≤ 640 := by
  let S := (Nat.primePowersLE N).filter (fun q ↦ ¬ q.Prime)
  let T := (Nat.primesLE N).sigma fun p ↦ Finset.Icc 2 (Nat.log p N)
  let emb : ℕ → Σ _ : ℕ, ℕ := fun q ↦ ⟨q.minFac, q.factorization q.minFac⟩
  have hmaps : ∀ q ∈ S, emb q ∈ T := fun q hq ↦ by
    rcases Finset.mem_filter.mp hq with ⟨hqN, hnotp⟩
    rcases Nat.mem_primePowersLE.mp hqN with ⟨hle, hpp⟩
    have hp := Nat.minFac_prime hpp.ne_one
    have heq := hpp.minFac_pow_factorization_eq
    have hkne := Nat.factorization_minFac_ne_zero hpp.one_lt
    have hk2 : 2 ≤ q.factorization q.minFac := by
      by_contra hlt
      rw [show q.factorization q.minFac = 1 by omega, pow_one] at heq
      exact hnotp (heq ▸ hp)
    exact Finset.mem_sigma.mpr
      ⟨Nat.mem_primesLE.mpr ⟨(Nat.minFac_le hpp.pos).trans hle, hp⟩,
        Finset.mem_Icc.mpr ⟨hk2, Nat.le_log_of_pow_le hp.one_lt (heq.le.trans hle)⟩⟩
  have hinj : ∀ q₁ ∈ S, ∀ q₂ ∈ S, emb q₁ = emb q₂ → q₁ = q₂ := fun q₁ hq₁ q₂ hq₂ heq ↦ by
    have h1 : q₁.minFac = q₂.minFac := congrArg Sigma.fst heq
    have h2 : q₁.factorization q₁.minFac = q₂.factorization q₂.minFac :=
      eq_of_heq (by simpa [emb] using congrArg Sigma.snd heq)
    rw [← (Nat.mem_primePowersLE.mp (Finset.mem_filter.mp hq₁).1).2.minFac_pow_factorization_eq,
      ← (Nat.mem_primePowersLE.mp (Finset.mem_filter.mp hq₂).1).2.minFac_pow_factorization_eq,
      h2, h1]
  have himg : ∑ q ∈ S, g q / (q : ℝ) ≤
      ∑ x ∈ T, (x.2 : ℝ) ^ 2 / (x.1 : ℝ) ^ x.2 := by
    have hcongr : ∑ q ∈ S, g q / (q : ℝ) =
        ∑ q ∈ S, g ((emb q).1 ^ (emb q).2) / ((emb q).1 : ℝ) ^ (emb q).2 :=
      Finset.sum_congr rfl fun q hq ↦ by
        have hpp := (Nat.mem_primePowersLE.mp (Finset.mem_filter.mp hq).1).2
        dsimp [emb]
        rw [← Nat.cast_pow, hpp.minFac_pow_factorization_eq]
    rw [hcongr]
    refine (Finset.sum_le_sum fun q hq ↦ ?_).trans
      ((Finset.sum_image (f := fun x : Σ _ : ℕ, ℕ ↦ (x.2 : ℝ) ^ 2 / (x.1 : ℝ) ^ x.2)
        hinj).symm.trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          fun _ _ _ ↦ by positivity))
    rcases Finset.mem_sigma.mp (hmaps q hq) with ⟨hp, hk⟩
    exact div_le_div_of_nonneg_right
      (hg_le q.minFac (q.factorization q.minFac)
        (Nat.mem_primesLE.mp hp).2 (Finset.mem_Icc.mp hk).1)
      (by positivity)
  refine himg.trans ?_
  simpa [T, Finset.sum_sigma'] using sum_primesLE_sum_sq_div_pow_le N

private lemma primePowerExpectation_and_variance_le (f : ArithmeticFunction ℝ)
    (hf0 : ∀ n : ℕ, 0 ≤ f n) (hfp : ∀ p : ℕ, p.Prime → f p = 1)
    (hfpk : ∀ (p k : ℕ), p.Prime → 2 ≤ k → f (p ^ k) ≤ (k : ℝ)) (N : ℕ) :
    0 ≤ primePowerExpectation f (N : ℝ) ∧
      primePowerExpectation f (N : ℝ) ≤ (∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹) + 640 ∧
    0 ≤ primePowerVariance f (N : ℝ) ∧
      primePowerVariance f (N : ℝ) ≤ (∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹) + 640 := by
  let P := Nat.primesLE N
  let Q₂ := (Nat.primePowersLE N).filter (fun q ↦ ¬ q.Prime)
  have hdisj : Disjoint P Q₂ := Finset.disjoint_left.mpr fun _ hp hq ↦
    (Finset.mem_filter.mp hq).2 (Nat.mem_primesLE.mp hp).2
  have hunion : P ∪ Q₂ = Nat.primePowersLE N := by
    ext q
    simp only [P, Q₂, Finset.mem_union, Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primePowersLE]
    exact ⟨fun h ↦ h.elim (fun ⟨hle, hp⟩ ↦ ⟨hle, hp.isPrimePow⟩) (fun h ↦ h.1),
      fun ⟨hle, hpp⟩ ↦ if hp : q.Prime then Or.inl ⟨hle, hp⟩ else Or.inr ⟨⟨hle, hpp⟩, hp⟩⟩
  have hP_sum : ∑ p ∈ P, f p / (p : ℝ) = ∑ p ∈ P, (p : ℝ)⁻¹ :=
    Finset.sum_congr rfl fun p hp ↦ by
      rw [hfp p (Nat.mem_primesLE.mp hp).2, one_div]
  have hP_var : ∑ p ∈ P, ‖f p‖ ^ 2 / (p : ℝ) = ∑ p ∈ P, (p : ℝ)⁻¹ :=
    Finset.sum_congr rfl fun p hp ↦ by
      rw [hfp p (Nat.mem_primesLE.mp hp).2, norm_one, one_pow, one_div]
  have hQ_exp : ∑ q ∈ Q₂, f q / (q : ℝ) ≤ 640 :=
    sum_higher_primePowers_div_le N f fun p k hp hk ↦
      (hfpk p k hp hk).trans (by
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
        nlinarith)
  have hQ_var : ∑ q ∈ Q₂, ‖f q‖ ^ 2 / (q : ℝ) ≤ 640 :=
    sum_higher_primePowers_div_le N (fun q ↦ ‖f q‖ ^ 2)
      fun p k hp hk ↦ by
        rw [Real.norm_of_nonneg (hf0 (p ^ k))]
        exact pow_le_pow_left₀ (hf0 (p ^ k)) (hfpk p k hp hk) 2
  refine ⟨Finset.sum_nonneg fun q _ ↦ div_nonneg (hf0 q) (Nat.cast_nonneg q), ?_,
    primePowerVariance_nonneg f (N : ℝ), ?_⟩
  · rw [primePowerExpectation_def, Nat.floor_natCast, ← hunion, Finset.sum_union hdisj, hP_sum]
    linarith
  · rw [primePowerVariance_def, Nat.floor_natCast, ← hunion, Finset.sum_union hdisj, hP_var]
    linarith

private lemma sum_sub_avg_sq_le (s : Finset ℕ) (hs : s.Nonempty) (g : ℕ → ℝ) (μ₀ : ℝ) :
    ∑ n ∈ s, (g n - (s.card : ℝ)⁻¹ * ∑ m ∈ s, g m) ^ 2 ≤
      ∑ n ∈ s, (g n - μ₀) ^ 2 := by
  set μ_bar : ℝ := (s.card : ℝ)⁻¹ * ∑ m ∈ s, g m
  have hsc : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  have hsum_zero : ∑ n ∈ s, (g n - μ_bar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    dsimp [μ_bar]
    simp only [mul_comm _ ((s.card : ℝ)⁻¹), ← mul_assoc, inv_mul_cancel₀ hsc, one_mul, sub_self]
  have hdecomp : ∑ n ∈ s, (g n - μ₀) ^ 2 =
      (∑ n ∈ s, (g n - μ_bar) ^ 2) + (s.card : ℝ) * (μ_bar - μ₀) ^ 2 := by
    have hpt : ∀ n ∈ s, (g n - μ₀) ^ 2 =
        (g n - μ_bar) ^ 2 + 2 * (μ_bar - μ₀) * (g n - μ_bar) + (μ_bar - μ₀) ^ 2 :=
      fun n _ ↦ by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum_zero, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hnn : 0 ≤ (s.card : ℝ) * (μ_bar - μ₀) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  linarith

private lemma isBigO_expectation_and_variance_of_primePower_bounds
    (f : ArithmeticFunction ℝ) (hf : f.IsAdditive) (hf0 : ∀ n, 0 ≤ f n)
    (hbd : ∀ N : ℕ, 0 ≤ primePowerExpectation f (N : ℝ) ∧
      primePowerExpectation f (N : ℝ) ≤ (∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹) + 640 ∧
      0 ≤ primePowerVariance f (N : ℝ) ∧
      primePowerVariance f (N : ℝ) ≤ (∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹) + 640) :
    (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n) =O[atTop]
      (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) ∧
    (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
      (f n - (N : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 N, f m) ^ 2) =O[atTop]
      (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) := by
  obtain ⟨B, _, hB⟩ := exists_abs_sum_primesLE_inv_sub_log_log_le
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 3 le_rfl)
  have hsum_inv_le : ∀ N : ℕ, 27 ≤ N →
      (∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹) ≤ (1 + B) * Real.log (Real.log (N : ℝ)) := by
    intro N hN
    have hLL : 1 ≤ Real.log (Real.log (N : ℝ)) := one_le_log_log_of_twentyseven_le hN
    have hM := (abs_sub_le_iff.mp (hB (N : ℝ) (by exact_mod_cast (by omega : 3 ≤ N)))).1
    rw [Nat.floor_natCast] at hM
    nlinarith
  constructor
  · refine Asymptotics.IsBigO.of_bound (1 + B + 640 + 12 * (1 + B + 640)) ?_
    filter_upwards [eventually_ge_atTop 27] with N hN
    have hLL : 1 ≤ Real.log (Real.log (N : ℝ)) := one_le_log_log_of_twentyseven_le hN
    have hN_pos : (0 : ℝ) < N := by positivity
    obtain ⟨_, _, _, hV_le⟩ := hbd N
    have hV_LL : primePowerVariance f (N : ℝ) ≤ (1 + B + 640) * Real.log (Real.log (N : ℝ)) := by
      have := hsum_inv_le N hN; nlinarith
    have hE_LL : primePowerExpectation f (N : ℝ) ≤ (1 + B + 640) * Real.log (Real.log (N : ℝ)) := by
      have := (hbd N).2.1
      have := hsum_inv_le N hN
      nlinarith
    have htk := hf.sum_norm_sub_primePowerExpectation_sq_le N
    simp only [Real.norm_eq_abs, sq_abs] at htk
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 N)
      (fun _ ↦ (1 : ℝ)) (fun n ↦ f n - primePowerExpectation f (N : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_one] at hcs
    have hdiff_sq : ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n -
        primePowerExpectation f (N : ℝ)) ^ 2 ≤ 118 * primePowerVariance f (N : ℝ) := by
      have havg_eq : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n - primePowerExpectation f (N : ℝ) =
          (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (f n - primePowerExpectation f (N : ℝ)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
          nsmul_eq_mul]
        field_simp [hN_pos.ne']
      rw [havg_eq, mul_pow]
      calc ((N : ℝ)⁻¹) ^ 2 * (∑ n ∈ Finset.Icc 1 N, (f n - primePowerExpectation f (N : ℝ))) ^ 2
          ≤ ((N : ℝ)⁻¹) ^ 2 *
              ((N : ℝ) * ∑ n ∈ Finset.Icc 1 N, (f n - primePowerExpectation f (N : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ ≤ ((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) * (118 * (N : ℝ) * primePowerVariance f (N : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htk hN_pos.le) (sq_nonneg _)
        _ = 118 * primePowerVariance f (N : ℝ) := by field_simp [hN_pos.ne']
    have hdiff_abs : |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n -
        primePowerExpectation f (N : ℝ)| ≤ 12 * (1 + B + 640) * Real.log (Real.log (N : ℝ)) := by
      have hsq_le : |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n -
          primePowerExpectation f (N : ℝ)| ^ 2 ≤
          (12 * (1 + B + 640) * Real.log (Real.log (N : ℝ))) ^ 2 := by
        rw [sq_abs]
        have hT1 : 1 ≤ (1 + B + 640) * Real.log (Real.log (N : ℝ)) := by nlinarith [hB0, hLL]
        calc ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n - primePowerExpectation f (N : ℝ)) ^ 2
            ≤ 118 * primePowerVariance f (N : ℝ) := hdiff_sq
          _ ≤ 118 * ((1 + B + 640) * Real.log (Real.log (N : ℝ))) :=
              mul_le_mul_of_nonneg_left hV_LL (by norm_num)
          _ ≤ 144 * ((1 + B + 640) * Real.log (Real.log (N : ℝ))) ^ 2 := by
              have h1 : (1 + B + 640) * Real.log (Real.log (N : ℝ)) ≤
                  ((1 + B + 640) * Real.log (Real.log (N : ℝ))) ^ 2 := by
                nlinarith [hT1]
              nlinarith
          _ = (12 * (1 + B + 640) * Real.log (Real.log (N : ℝ))) ^ 2 := by ring
      exact (abs_le_of_sq_le_sq' hsq_le (by positivity)).2
    have havg_nn : 0 ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n :=
      mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun n _ ↦ hf0 n)
    rw [Real.norm_of_nonneg havg_nn, Real.norm_of_nonneg (by linarith)]
    linarith [(abs_le.mp hdiff_abs).2]
  · refine Asymptotics.IsBigO.of_bound (118 * (1 + B + 640)) ?_
    filter_upwards [eventually_ge_atTop 27] with N hN
    have hLL : 1 ≤ Real.log (Real.log (N : ℝ)) := one_le_log_log_of_twentyseven_le hN
    have hN_pos : (0 : ℝ) < N := by positivity
    obtain ⟨_, _, _, hV_le⟩ := hbd N
    have hV_LL : primePowerVariance f (N : ℝ) ≤ (1 + B + 640) * Real.log (Real.log (N : ℝ)) := by
      have := hsum_inv_le N hN; nlinarith
    have hne : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    have hmin := sum_sub_avg_sq_le (Finset.Icc 1 N) hne f (primePowerExpectation f (N : ℝ))
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hmin
    have htk := hf.sum_norm_sub_primePowerExpectation_sq_le N
    simp only [Real.norm_eq_abs, sq_abs] at htk
    have hvar_nn : 0 ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        (f n - (N : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 N, f m) ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [Real.norm_of_nonneg hvar_nn, Real.norm_of_nonneg (by linarith)]
    calc (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (f n - (N : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 N, f m) ^ 2
        ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (f n - primePowerExpectation f (N : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hmin (inv_nonneg.mpr hN_pos.le)
      _ ≤ (N : ℝ)⁻¹ * (118 * (N : ℝ) * primePowerVariance f (N : ℝ)) :=
          mul_le_mul_of_nonneg_left htk (inv_nonneg.mpr hN_pos.le)
      _ = 118 * primePowerVariance f (N : ℝ) := by field_simp [hN_pos.ne']
      _ ≤ 118 * ((1 + B + 640) * Real.log (Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hV_LL (by norm_num)
      _ = 118 * (1 + B + 640) * Real.log (Real.log (N : ℝ)) := by ring

private lemma isAdditive_natCast {f : ArithmeticFunction ℕ} (hf : f.IsAdditive) :
    (f : ArithmeticFunction ℝ).IsAdditive :=
  isAdditive_iff.mpr ⟨by simp [hf.map_one], fun {m n} hm hn hmn ↦ by
    change ((f (m * n) : ℕ) : ℝ) = ((f m : ℕ) : ℝ) + ((f n : ℕ) : ℝ)
    rw [hf.map_mul_of_coprime hm hn hmn, Nat.cast_add]⟩

private lemma isAdditive_cardFactors_nat :
    (cardFactors : ArithmeticFunction ℕ).IsAdditive :=
  isAdditive_iff.mpr ⟨by simp, fun {m n} hm hn _ ↦ cardFactors_mul hm hn⟩

private lemma cardDistinctFactors_prime_pow_real {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ((cardDistinctFactors : ArithmeticFunction ℝ) (p ^ k)) = 1 := by
  simp [cardDistinctFactors_eq_card_primeFactors, Nat.primeFactors_pow p (by omega : k ≠ 0),
    hp.primeFactors]

private lemma cardFactors_prime_pow_real {p k : ℕ} (hp : p.Prime) :
    ((cardFactors : ArithmeticFunction ℝ) (p ^ k)) = (k : ℝ) := by
  simp [cardFactors_apply_prime_pow hp]

/-- **Turán Expectation Bound for $\omega(n)$**: the empirical mean `N⁻¹ ∑_{n ≤ N} ω(n)` is
`O(log (log N))`. -/
theorem isBigO_expectation_cardDistinctFactors :
    (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (cardDistinctFactors n : ℝ)) =O[atTop]
      (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) :=
  (isBigO_expectation_and_variance_of_primePower_bounds (cardDistinctFactors : ArithmeticFunction ℝ)
    (isAdditive_natCast isAdditive_cardDistinctFactors) (fun n ↦ Nat.cast_nonneg _)
    (primePowerExpectation_and_variance_le _ (fun n ↦ Nat.cast_nonneg _)
      (fun p hp ↦ by simpa using cardDistinctFactors_prime_pow_real hp le_rfl)
      (fun p k hp hk ↦ by
        rw [cardDistinctFactors_prime_pow_real hp (by omega)]
        exact_mod_cast (by omega : 1 ≤ k)))).1

/-- **Turán Expectation Bound for $\Omega(n)$**: the empirical mean `N⁻¹ ∑_{n ≤ N} Ω(n)` is
`O(log (log N))`. -/
theorem isBigO_expectation_cardFactors :
    (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (cardFactors n : ℝ)) =O[atTop]
      (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) :=
  (isBigO_expectation_and_variance_of_primePower_bounds (cardFactors : ArithmeticFunction ℝ)
    (isAdditive_natCast isAdditive_cardFactors_nat) (fun n ↦ Nat.cast_nonneg _)
    (primePowerExpectation_and_variance_le _ (fun n ↦ Nat.cast_nonneg _)
      (fun p hp ↦ by simpa using cardFactors_prime_pow_real (k := 1) hp)
      (fun p k hp _ ↦ by rw [cardFactors_prime_pow_real hp]))).1

/-- **Turán Variance Bound for $\omega(n)$**: the empirical variance of `ω(n)` on `{1, ..., N}` is
`O(log (log N))`. -/
theorem isBigO_variance_cardDistinctFactors :
    (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
      ((cardDistinctFactors n : ℝ) -
        (N : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 N, (cardDistinctFactors m : ℝ)) ^ 2) =O[atTop]
      (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) :=
  (isBigO_expectation_and_variance_of_primePower_bounds (cardDistinctFactors : ArithmeticFunction ℝ)
    (isAdditive_natCast isAdditive_cardDistinctFactors) (fun n ↦ Nat.cast_nonneg _)
    (primePowerExpectation_and_variance_le _ (fun n ↦ Nat.cast_nonneg _)
      (fun p hp ↦ by simpa using cardDistinctFactors_prime_pow_real hp le_rfl)
      (fun p k hp hk ↦ by
        rw [cardDistinctFactors_prime_pow_real hp (by omega)]
        exact_mod_cast (by omega : 1 ≤ k)))).2

/-- **Turán Variance Bound for $\Omega(n)$**: the empirical variance of `Ω(n)` on `{1, ..., N}` is
`O(log (log N))`. -/
theorem isBigO_variance_cardFactors :
    (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
      ((cardFactors n : ℝ) -
        (N : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 N, (cardFactors m : ℝ)) ^ 2) =O[atTop]
      (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) :=
  (isBigO_expectation_and_variance_of_primePower_bounds (cardFactors : ArithmeticFunction ℝ)
    (isAdditive_natCast isAdditive_cardFactors_nat) (fun n ↦ Nat.cast_nonneg _)
    (primePowerExpectation_and_variance_le _ (fun n ↦ Nat.cast_nonneg _)
      (fun p hp ↦ by simpa using cardFactors_prime_pow_real (k := 1) hp)
      (fun p k hp _ ↦ by rw [cardFactors_prime_pow_real hp]))).2

end PaperLib.ArithmeticFunction
