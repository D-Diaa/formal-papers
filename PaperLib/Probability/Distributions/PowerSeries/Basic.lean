module

public import PaperLib.Combinatorics.Analytic.Pringsheim
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.GeneratingFunction

import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Power Series Distributions, Generating Functions, and Moment Identities

Given a formal power series $\omega(X) = \sum_{k=0}^\infty a_k X^k \in \mathbb{R}[\![X]\!]$ with
nonnegative coefficients and positive radius of convergence $R(\omega) \in (0, \infty]$,
normalizing the monomial weights $a_k y^k$ at $y \in (0, R(\omega))$ defines Noack's (1950)
**power series distribution** $\mu_{\omega, y}$ on $\mathbb{N}$ with point masses
$a_k y^k / \omega(y)$.

This module develops real-analytic evaluation and termwise differentiation of $\omega$ on
$(-R(\omega), R(\omega))$, constructs `powerSeriesMeasure ω y` on `ℕ`, proves the generating
function identity `pgf id (powerSeriesMeasure ω y) z = ω.evalAt (y * z) / ω.evalAt y` for
`|z| * y < R(ω)`, establishes finite exponential moments, proves the expectation and variance
formulas `psdMean ω y` and `psdVariance ω y` together with
`y * deriv (psdMean ω) y = psdVariance ω y`, characterizes strict variance positivity via
`IsNondegeneratePSDSeries ω` (contrasted with `monomial m c`), and identifies the Bernoulli,
geometric, and Poisson benchmark laws.

## Main declarations

* `PaperLib.ProbabilityTheory.psdPosRadiusSet`: `{y : ℝ | 0 < y ∧ ENNReal.ofReal y < ω.radius}`.
* Analyticity and positivity of `ω.evalAt`: `hasFPowerSeriesOnBall_evalAt`, `analyticOnNhd_evalAt`,
  `iteratedDeriv_evalAt`, `deriv_evalAt`, `summable_coeff_mul_pow_of_mem_psdPosRadiusSet`,
  `hasSum_coeff_mul_pow_evalAt_of_mem_psdPosRadiusSet`, `evalAt_pos_of_mem_psdPosRadiusSet`.
* `PaperLib.ProbabilityTheory.powerSeriesMeasure`: discrete measure on `ℕ` with singleton masses
  `coeff k ω * y ^ k / ω.evalAt y` (`powerSeriesMeasure_singleton`,
  `powerSeriesMeasure_real_singleton`, `isProbabilityMeasure_powerSeriesMeasure`,
  `powerSeriesMeasure_zero_of_constantCoeff_pos`, `isProbabilityMeasure_powerSeriesMeasure_zero`).
* Generating function and moments: `integrable_pow_powerSeriesMeasure`, `pgf_powerSeriesMeasure`,
  `exists_pos_integrable_exp_powerSeriesMeasure`, `psdMean`, `psdVariance`,
  `deriv_pgf_powerSeriesMeasure_one`, `integral_natCast_powerSeriesMeasure`,
  `iteratedDeriv_two_add_deriv_sub_sq_pgf_powerSeriesMeasure_one`,
  `variance_natCast_powerSeriesMeasure`, `hasDerivAt_psdMean`, `deriv_psdMean`, `mul_deriv_psdMean`.
* Nondegeneracy and benchmarks: `IsNondegeneratePSDSeries`,
  `psdVariance_pos_of_isNondegeneratePSDSeries`, `psdVariance_monomial`,
  `powerSeriesMeasure_one_add_X`, `powerSeriesMeasure_mk_one`, `powerSeriesMeasure_exp`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat PowerSeries Topology

namespace PaperLib.ProbabilityTheory

/-! ### Positive Convergence Interval and Analyticity of Generating Series -/

/-- The open positive convergence interval `{y : ℝ | 0 < y ∧ ENNReal.ofReal y < ω.radius}` of a real
formal power series `ω : ℝ⟦X⟧`. -/
def psdPosRadiusSet (ω : ℝ⟦X⟧) : Set ℝ :=
  {y : ℝ | 0 < y ∧ ENNReal.ofReal y < ω.radius}

/-- Unfolding definition of `psdPosRadiusSet`. -/
theorem psdPosRadiusSet_def (ω : ℝ⟦X⟧) :
    psdPosRadiusSet ω = {y : ℝ | 0 < y ∧ ENNReal.ofReal y < ω.radius} :=
  (rfl)

/-- Membership characterization of `psdPosRadiusSet ω`. -/
@[simp, grind =]
theorem mem_psdPosRadiusSet_iff {ω : ℝ⟦X⟧} {y : ℝ} :
    y ∈ psdPosRadiusSet ω ↔ 0 < y ∧ ENNReal.ofReal y < ω.radius :=
  Iff.rfl

private lemma exists_onOpenDisc_of_lt_radius {ω : ℝ⟦X⟧} {z : ℝ}
    (hz : ENNReal.ofReal |z| < ω.radius) :
    ∃ r : ℝ, ‖z‖ < r ∧ ω.OnOpenDisc r := by
  obtain ⟨r, hzr, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hz
  have hzr' : |z| < (r : ℝ) := by
    have h0 : 0 ≤ |z| := abs_nonneg z
    rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0] at hzr
  have hr_enorm : ‖(r : ℝ)‖ₑ < ω.radius := by
    simpa [eNorm_eq_nnNorm] using hrR
  exact ⟨r, by simpa [Real.norm_eq_abs] using hzr',
    (PowerSeries.isRestricted_of_lt_radius hr_enorm).onOpenDisc⟩

private lemma enorm_lt_of_ofReal_abs_lt {z : ℝ} {R : ℝ≥0∞} (hz : ENNReal.ofReal |z| < R) :
    ‖z‖ₑ < R := by
  rwa [← ofReal_norm, Real.norm_eq_abs]

/-- Inside the open convergence interval `ENNReal.ofReal |z| < ω.radius`, the monomial terms of
`ω : ℝ⟦X⟧` are absolutely summable. -/
theorem summable_norm_coeff_mul_pow_of_lt_radius {ω : ℝ⟦X⟧} {z : ℝ}
    (hz : ENNReal.ofReal |z| < ω.radius) :
    Summable fun k : ℕ ↦ ‖PowerSeries.coeff k ω * z ^ k‖ := by
  obtain ⟨r, hzr, hdisc⟩ := exists_onOpenDisc_of_lt_radius hz
  exact hdisc.summable_norm_coeff_mul_pow' hzr

/-- Inside the open convergence interval `ENNReal.ofReal |z| < ω.radius`, the monomial terms
`coeff k ω * z ^ k` are summable. -/
theorem summable_coeff_mul_pow_of_lt_radius {ω : ℝ⟦X⟧} {z : ℝ}
    (hz : ENNReal.ofReal |z| < ω.radius) :
    Summable fun k : ℕ ↦ PowerSeries.coeff k ω * z ^ k :=
  (summable_norm_coeff_mul_pow_of_lt_radius hz).of_norm

/-- Inside the open convergence interval `ENNReal.ofReal |z| < ω.radius`, the power series
`∑ coeff k ω * z ^ k` sums to `ω.evalAt z`. -/
theorem hasSum_coeff_mul_pow_evalAt_of_lt_radius {ω : ℝ⟦X⟧} {z : ℝ}
    (hz : ENNReal.ofReal |z| < ω.radius) :
    HasSum (fun k : ℕ ↦ PowerSeries.coeff k ω * z ^ k) (ω.evalAt z) := by
  obtain ⟨r, hzr, hdisc⟩ := exists_onOpenDisc_of_lt_radius hz
  simpa only [smul_eq_mul] using hdisc.hasSum_evalAt hzr

/-- Whenever `0 < ω.radius`, the real evaluation `ω.evalAt` has the formal power series expansion
`FormalMultilinearSeries.ofScalars ℝ (coeff · ω)` on the open ball of radius `ω.radius` at `0`. -/
theorem hasFPowerSeriesOnBall_evalAt {ω : ℝ⟦X⟧} (hR : 0 < ω.radius) :
    HasFPowerSeriesOnBall ω.evalAt
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ PowerSeries.coeff n ω) 0 ω.radius := by
  let p := FormalMultilinearSeries.ofScalars ℝ fun n ↦ PowerSeries.coeff n ω
  have hp_rad : ω.radius = p.radius := PowerSeries.radius_eq_radius_ofScalars ℝ ω
  have hp_pos : 0 < p.radius := hp_rad ▸ hR
  have hfun : ω.evalAt = p.sum := by
    funext x
    exact PowerSeries.evalAt_eq_ofScalarsSum ω x
  rw [hfun, hp_rad]
  exact p.hasFPowerSeriesOnBall hp_pos

/-- For every `ω : ℝ⟦X⟧`, `ω.evalAt` is real-analytic on
`{z : ℝ | ENNReal.ofReal |z| < ω.radius}`. -/
theorem analyticOnNhd_evalAt (ω : ℝ⟦X⟧) :
    AnalyticOnNhd ℝ ω.evalAt {z : ℝ | ENNReal.ofReal |z| < ω.radius} := by
  intro z hz
  have hR : 0 < ω.radius := zero_le.trans_lt hz
  refine (hasFPowerSeriesOnBall_evalAt hR).analyticOnNhd z ?_
  rw [Metric.mem_eball, edist_zero_right]
  exact enorm_lt_of_ofReal_abs_lt hz

/-- At every `z : ℝ` with `ENNReal.ofReal |z| < ω.radius`, `ω.evalAt` is real-analytic at `z`. -/
theorem analyticAt_evalAt {ω : ℝ⟦X⟧} {z : ℝ} (hz : ENNReal.ofReal |z| < ω.radius) :
    AnalyticAt ℝ ω.evalAt z :=
  analyticOnNhd_evalAt ω z hz

private lemma onOpenDisc_iterate_derivative {ω : ℝ⟦X⟧} {r : ℝ} (h : ω.OnOpenDisc r) :
    ∀ n : ℕ, ((PowerSeries.derivative)^[n] ω).OnOpenDisc r
  | 0 => h
  | n + 1 => by
      rw [Function.iterate_succ_apply']
      exact (onOpenDisc_iterate_derivative h n).derivative

/-- Inside `{z : ℝ | ENNReal.ofReal |z| < ω.radius}`, the `n`-th iterated derivative of `ω.evalAt`
equals the evaluation of the `n`-th formal derivative `(PowerSeries.derivative^[n] ω).evalAt z`. -/
theorem iteratedDeriv_evalAt {ω : ℝ⟦X⟧} {z : ℝ} (hz : ENNReal.ofReal |z| < ω.radius) (n : ℕ) :
    iteratedDeriv n ω.evalAt z = ((PowerSeries.derivative)^[n] ω).evalAt z := by
  have hR : 0 < ω.radius := zero_le.trans_lt hz
  have hball : ‖z‖ₑ < ω.radius := enorm_lt_of_ofReal_abs_lt hz
  rw [(hasFPowerSeriesOnBall_evalAt hR).iteratedDeriv_eq_tsum_descFactorial_mul_pow hball n]
  obtain ⟨r, hzr, hdisc⟩ := exists_onOpenDisc_of_lt_radius hz
  have hsum_deriv :
      HasSum (fun m : ℕ ↦ PowerSeries.coeff m ((PowerSeries.derivative)^[n] ω) * z ^ m)
        (((PowerSeries.derivative)^[n] ω).evalAt z) := by
    simpa only [smul_eq_mul] using (onOpenDisc_iterate_derivative hdisc n).hasSum_evalAt hzr
  have hinj : Function.Injective (fun m : ℕ ↦ m + n) := add_left_injective n
  have hsum_reindexed :
      HasSum (fun k : ℕ ↦ (k.descFactorial n : ℝ) * PowerSeries.coeff k ω * z ^ (k - n))
        (((PowerSeries.derivative)^[n] ω).evalAt z) := by
    refine (hinj.hasSum_iff ?_).mp (hsum_deriv.congr_fun fun m ↦ ?_)
    · intro k hk
      have hkn : k < n := not_le.mp fun hle ↦ hk ⟨k - n, Nat.sub_add_cancel hle⟩
      simp [Nat.descFactorial_eq_zero_iff_lt.mpr hkn]
    · simp [PowerSeries.coeff_iterate_derivative_eq_descFactorial]
  exact hsum_reindexed.tsum_eq

/-- Inside `{z : ℝ | ENNReal.ofReal |z| < ω.radius}`, the derivative of `ω.evalAt` agrees with the
evaluation of the formal derivative `(PowerSeries.derivative ω).evalAt z`. -/
theorem deriv_evalAt {ω : ℝ⟦X⟧} {z : ℝ} (hz : ENNReal.ofReal |z| < ω.radius) :
    deriv ω.evalAt z = (PowerSeries.derivative ω).evalAt z := by
  simpa only [iteratedDeriv_one, Function.iterate_one] using iteratedDeriv_evalAt hz 1

/-- At every `y ∈ psdPosRadiusSet ω`, the monomial terms `coeff k ω * y ^ k` are summable. -/
theorem summable_coeff_mul_pow_of_mem_psdPosRadiusSet {ω : ℝ⟦X⟧} {y : ℝ}
    (hy : y ∈ psdPosRadiusSet ω) :
    Summable fun k : ℕ ↦ PowerSeries.coeff k ω * y ^ k :=
  summable_coeff_mul_pow_of_lt_radius ((abs_of_pos hy.1).symm ▸ hy.2)

/-- At every `y ∈ psdPosRadiusSet ω`, the series `∑ coeff k ω * y ^ k` sums to `ω.evalAt y`. -/
theorem hasSum_coeff_mul_pow_evalAt_of_mem_psdPosRadiusSet {ω : ℝ⟦X⟧} {y : ℝ}
    (hy : y ∈ psdPosRadiusSet ω) :
    HasSum (fun k : ℕ ↦ PowerSeries.coeff k ω * y ^ k) (ω.evalAt y) :=
  hasSum_coeff_mul_pow_evalAt_of_lt_radius ((abs_of_pos hy.1).symm ▸ hy.2)

private lemma analyticAt_evalAt_of_mem_psdPosRadiusSet {ω : ℝ⟦X⟧} {y : ℝ}
    (hy : y ∈ psdPosRadiusSet ω) : AnalyticAt ℝ ω.evalAt y :=
  analyticAt_evalAt ((abs_of_pos hy.1).symm ▸ hy.2)

/-- For a nonzero formal power series `ω : ℝ⟦X⟧` with nonnegative coefficients, `ω.evalAt y` is
strictly positive at every `y ∈ psdPosRadiusSet ω`. -/
theorem evalAt_pos_of_mem_psdPosRadiusSet {ω : ℝ⟦X⟧} [PowerSeries.HasNonnegCoeffs ω]
    (hω : ω ≠ 0) {y : ℝ} (hy : y ∈ psdPosRadiusSet ω) :
    0 < ω.evalAt y := by
  have hex : ∃ m : ℕ, PowerSeries.coeff m ω ≠ 0 := by
    by_contra! hzero
    exact hω (PowerSeries.ext fun m ↦ by simp [hzero m])
  obtain ⟨m, hm⟩ := hex
  have hm_pos : 0 < PowerSeries.coeff m ω :=
    lt_of_le_of_ne (PowerSeries.coeff_nonneg ω m) hm.symm
  have hterm_pos : 0 < PowerSeries.coeff m ω * y ^ m :=
    mul_pos hm_pos (pow_pos hy.1 m)
  have hsum := hasSum_coeff_mul_pow_evalAt_of_mem_psdPosRadiusSet hy
  exact lt_of_lt_of_le hterm_pos <|
    (hsum.summable.le_tsum m fun k _ ↦
      mul_nonneg (PowerSeries.coeff_nonneg ω k) (pow_nonneg hy.1.le k)).trans_eq hsum.tsum_eq

/-! ### Canonical Power Series Distribution Measure on `ℕ` -/

/-- Noack's **power series distribution** generated by `ω : ℝ⟦X⟧` at parameter `y : ℝ`: when
`0 ≤ y`, all coefficients of `ω` are nonnegative, `fun k ↦ coeff k ω * y ^ k` is summable, and
`0 < ω.evalAt y`, this is the discrete measure on `ℕ` assigning mass
`coeff k ω * y ^ k / ω.evalAt y` to `{k}`; otherwise it is the zero measure `0`. -/
noncomputable def powerSeriesMeasure (ω : ℝ⟦X⟧) (y : ℝ) : Measure ℕ :=
  @ite (Measure ℕ)
    (0 ≤ y ∧ (∀ k : ℕ, 0 ≤ PowerSeries.coeff k ω) ∧
      Summable (fun k : ℕ ↦ PowerSeries.coeff k ω * y ^ k) ∧ 0 < ω.evalAt y)
    (Classical.propDecidable _)
    (Measure.sum fun k : ℕ ↦
      ENNReal.ofReal (PowerSeries.coeff k ω * y ^ k / ω.evalAt y) • Measure.dirac k)
    0

/-- Unfolding definition of `powerSeriesMeasure`. -/
theorem powerSeriesMeasure_def (ω : ℝ⟦X⟧) (y : ℝ) :
    powerSeriesMeasure ω y =
      @ite (Measure ℕ)
        (0 ≤ y ∧ (∀ k : ℕ, 0 ≤ PowerSeries.coeff k ω) ∧
          Summable (fun k : ℕ ↦ PowerSeries.coeff k ω * y ^ k) ∧ 0 < ω.evalAt y)
        (Classical.propDecidable _)
        (Measure.sum fun k : ℕ ↦
          ENNReal.ofReal (PowerSeries.coeff k ω * y ^ k / ω.evalAt y) • Measure.dirac k)
        0 :=
  (rfl)

/-- Under the summability and positivity validity conditions, `powerSeriesMeasure ω y` expands as
the weighted sum of Dirac masses on `ℕ`. -/
theorem powerSeriesMeasure_eq_sum {ω : ℝ⟦X⟧} [PowerSeries.HasNonnegCoeffs ω] {y : ℝ}
    (hy0 : 0 ≤ y) (hsum : Summable fun k : ℕ ↦ PowerSeries.coeff k ω * y ^ k)
    (hpos : 0 < ω.evalAt y) :
    powerSeriesMeasure ω y =
      Measure.sum fun k : ℕ ↦
        ENNReal.ofReal (PowerSeries.coeff k ω * y ^ k / ω.evalAt y) • Measure.dirac k := by
  rw [powerSeriesMeasure_def]
  exact ite_eq_left ⟨hy0, PowerSeries.coeff_nonneg ω, hsum, hpos⟩

/-- Singleton mass of `powerSeriesMeasure ω y` in `ℝ≥0∞` under the general summability and
positivity conditions. -/
theorem powerSeriesMeasure_singleton_of_summable {ω : ℝ⟦X⟧} [PowerSeries.HasNonnegCoeffs ω]
    {y : ℝ} (hy0 : 0 ≤ y) (hsum : Summable fun k : ℕ ↦ PowerSeries.coeff k ω * y ^ k)
    (hpos : 0 < ω.evalAt y) (k : ℕ) :
    powerSeriesMeasure ω y {k} =
      ENNReal.ofReal (PowerSeries.coeff k ω * y ^ k / ω.evalAt y) := by
  rw [powerSeriesMeasure_eq_sum hy0 hsum hpos, Measure.sum_smul_dirac_singleton]

/-- Real singleton mass `(powerSeriesMeasure ω y).real {k}` under the general summability and
positivity conditions. -/
theorem powerSeriesMeasure_real_singleton_of_summable {ω : ℝ⟦X⟧} [PowerSeries.HasNonnegCoeffs ω]
    {y : ℝ} (hy0 : 0 ≤ y) (hsum : Summable fun k : ℕ ↦ PowerSeries.coeff k ω * y ^ k)
    (hpos : 0 < ω.evalAt y) (k : ℕ) :
    (powerSeriesMeasure ω y).real {k} = PowerSeries.coeff k ω * y ^ k / ω.evalAt y := by
  rw [measureReal_def, powerSeriesMeasure_singleton_of_summable hy0 hsum hpos k,
    ENNReal.toReal_ofReal
      (div_nonneg (mul_nonneg (PowerSeries.coeff_nonneg ω k) (pow_nonneg hy0 k)) hpos.le)]

/-- Under the summability and positivity validity conditions, `powerSeriesMeasure ω y` is a
probability measure on `ℕ`. -/
theorem isProbabilityMeasure_powerSeriesMeasure_of_summable {ω : ℝ⟦X⟧}
    [PowerSeries.HasNonnegCoeffs ω] {y : ℝ} (hy0 : 0 ≤ y)
    (hsum : Summable fun k : ℕ ↦ PowerSeries.coeff k ω * y ^ k) (hpos : 0 < ω.evalAt y) :
    IsProbabilityMeasure (powerSeriesMeasure ω y) := by
  rw [powerSeriesMeasure_eq_sum hy0 hsum hpos]
  have heval : HasSum (fun k : ℕ ↦ PowerSeries.coeff k ω * y ^ k) (ω.evalAt y) := by
    rw [PowerSeries.evalAt_def]
    simpa only [smul_eq_mul] using hsum.hasSum
  have hone : HasSum (fun k : ℕ ↦ PowerSeries.coeff k ω * y ^ k / ω.evalAt y) 1 := by
    simpa [div_self hpos.ne'] using heval.div_const (ω.evalAt y)
  exact hone.isProbabilityMeasure_sum_dirac fun k ↦
    div_nonneg (mul_nonneg (PowerSeries.coeff_nonneg ω k) (pow_nonneg hy0 k)) hpos.le

/-- Weighted Dirac-sum representation of `powerSeriesMeasure ω y` for `ω ≠ 0` and
`y ∈ psdPosRadiusSet ω`. -/
theorem powerSeriesMeasure_eq_sum_of_mem_psdPosRadiusSet {ω : ℝ⟦X⟧}
    [PowerSeries.HasNonnegCoeffs ω] (hω : ω ≠ 0) {y : ℝ} (hy : y ∈ psdPosRadiusSet ω) :
    powerSeriesMeasure ω y =
      Measure.sum fun k : ℕ ↦
        ENNReal.ofReal (PowerSeries.coeff k ω * y ^ k / ω.evalAt y) • Measure.dirac k :=
  powerSeriesMeasure_eq_sum hy.1.le (summable_coeff_mul_pow_of_mem_psdPosRadiusSet hy)
    (evalAt_pos_of_mem_psdPosRadiusSet hω hy)

/-- Singleton mass of `powerSeriesMeasure ω y` in `ℝ≥0∞` on `psdPosRadiusSet ω`. -/
@[simp, grind =]
theorem powerSeriesMeasure_singleton {ω : ℝ⟦X⟧} [PowerSeries.HasNonnegCoeffs ω] (hω : ω ≠ 0)
    {y : ℝ} (hy : y ∈ psdPosRadiusSet ω) (k : ℕ) :
    powerSeriesMeasure ω y {k} =
      ENNReal.ofReal (PowerSeries.coeff k ω * y ^ k / ω.evalAt y) :=
  powerSeriesMeasure_singleton_of_summable hy.1.le
    (summable_coeff_mul_pow_of_mem_psdPosRadiusSet hy)
    (evalAt_pos_of_mem_psdPosRadiusSet hω hy) k

/-- Real singleton mass `(powerSeriesMeasure ω y).real {k}` on `psdPosRadiusSet ω`. -/
@[simp, grind =]
theorem powerSeriesMeasure_real_singleton {ω : ℝ⟦X⟧} [PowerSeries.HasNonnegCoeffs ω] (hω : ω ≠ 0)
    {y : ℝ} (hy : y ∈ psdPosRadiusSet ω) (k : ℕ) :
    (powerSeriesMeasure ω y).real {k} = PowerSeries.coeff k ω * y ^ k / ω.evalAt y :=
  powerSeriesMeasure_real_singleton_of_summable hy.1.le
    (summable_coeff_mul_pow_of_mem_psdPosRadiusSet hy)
    (evalAt_pos_of_mem_psdPosRadiusSet hω hy) k

/-- For a nonzero nonnegative-coefficient series `ω` and `y ∈ psdPosRadiusSet ω`,
`powerSeriesMeasure ω y` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_powerSeriesMeasure {ω : ℝ⟦X⟧} [PowerSeries.HasNonnegCoeffs ω]
    (hω : ω ≠ 0) {y : ℝ} (hy : y ∈ psdPosRadiusSet ω) :
    IsProbabilityMeasure (powerSeriesMeasure ω y) :=
  isProbabilityMeasure_powerSeriesMeasure_of_summable hy.1.le
    (summable_coeff_mul_pow_of_mem_psdPosRadiusSet hy)
    (evalAt_pos_of_mem_psdPosRadiusSet hω hy)

/-- At `y = 0`, when `0 < constantCoeff ω`, `powerSeriesMeasure ω 0` is the Dirac mass at `0`. -/
theorem powerSeriesMeasure_zero_of_constantCoeff_pos {ω : ℝ⟦X⟧} [PowerSeries.HasNonnegCoeffs ω]
    (h0 : 0 < PowerSeries.constantCoeff ω) :
    powerSeriesMeasure ω 0 = Measure.dirac 0 := by
  have hsum : Summable fun k : ℕ ↦ PowerSeries.coeff k ω * (0 : ℝ) ^ k :=
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      have hk0 : k ≠ 0 := by simpa using hk
      simp [zero_pow hk0]
  have heval : ω.evalAt (0 : ℝ) = PowerSeries.constantCoeff ω := by
    simp
  have hpos : 0 < ω.evalAt (0 : ℝ) := heval ▸ h0
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [powerSeriesMeasure_singleton_of_summable le_rfl hsum hpos k, Measure.dirac_apply' _
    (measurableSet_singleton k), heval]
  rcases eq_or_ne k 0 with rfl | hk
  · simp [div_self h0.ne']
  · have hnot : (0 : ℕ) ∉ ({k} : Set ℕ) := by simpa using hk.symm
    simp [zero_pow hk, Set.indicator_of_notMem hnot]

/-- At `y = 0`, when `0 < constantCoeff ω`, `powerSeriesMeasure ω 0` is a probability measure. -/
theorem isProbabilityMeasure_powerSeriesMeasure_zero {ω : ℝ⟦X⟧} [PowerSeries.HasNonnegCoeffs ω]
    (h0 : 0 < PowerSeries.constantCoeff ω) :
    IsProbabilityMeasure (powerSeriesMeasure ω 0) := by
  rw [powerSeriesMeasure_zero_of_constantCoeff_pos h0]
  infer_instance

/-! ### Probability Generating Function and Exponential Moments -/

/-- Whenever `ENNReal.ofReal (|z| * y) < ω.radius` and `y ∈ psdPosRadiusSet ω`, the monomial map
`k ↦ z ^ k` is integrable under `powerSeriesMeasure ω y`. -/
theorem integrable_pow_powerSeriesMeasure {ω : ℝ⟦X⟧} [PowerSeries.HasNonnegCoeffs ω]
    (hω : ω ≠ 0) {y z : ℝ} (hy : y ∈ psdPosRadiusSet ω)
    (hz : ENNReal.ofReal (|z| * y) < ω.radius) :
    Integrable (fun k : ℕ ↦ z ^ k) (powerSeriesMeasure ω y) := by
  have hpos : 0 < ω.evalAt y := evalAt_pos_of_mem_psdPosRadiusSet hω hy
  rw [powerSeriesMeasure_eq_sum_of_mem_psdPosRadiusSet hω hy,
    integrable_sum_dirac_iff (by simp)]
  have hzy : ENNReal.ofReal (abs (|z| * y)) < ω.radius := by
    rwa [abs_of_nonneg (mul_nonneg (abs_nonneg z) hy.1.le)]
  have hsum := (summable_coeff_mul_pow_of_lt_radius hzy).div_const (ω.evalAt y)
  refine hsum.congr fun k ↦ ?_
  have hnn : 0 ≤ PowerSeries.coeff k ω * y ^ k / ω.evalAt y :=
    div_nonneg (mul_nonneg (PowerSeries.coeff_nonneg ω k) (pow_nonneg hy.1.le k)) hpos.le
  rw [ENNReal.toReal_ofReal hnn, norm_pow, Real.norm_eq_abs, mul_pow]
  ring

/-- **Probability generating function of a power series distribution**: for `ω ≠ 0` with
nonnegative coefficients, `y ∈ psdPosRadiusSet ω`, and `ENNReal.ofReal (|z| * y) < ω.radius`,
`pgf id (powerSeriesMeasure ω y) z = ω.evalAt (y * z) / ω.evalAt y`. -/
theorem pgf_powerSeriesMeasure {ω : ℝ⟦X⟧} [PowerSeries.HasNonnegCoeffs ω] (hω : ω ≠ 0)
    {y z : ℝ} (hy : y ∈ psdPosRadiusSet ω) (hz : ENNReal.ofReal (|z| * y) < ω.radius) :
    TauCeti.Probability.pgf id (powerSeriesMeasure ω y) z =
      ω.evalAt (y * z) / ω.evalAt y := by
  have hint : Integrable (fun k : ℕ ↦ z ^ k) (powerSeriesMeasure ω y) :=
    integrable_pow_powerSeriesMeasure hω hy hz
  have hpgf := TauCeti.Probability.hasSum_pgf_of_integrable (powerSeriesMeasure ω y) hint
  have hyz : ENNReal.ofReal |y * z| < ω.radius := by
    rwa [abs_mul, abs_of_pos hy.1, mul_comm]
  have heval := (hasSum_coeff_mul_pow_evalAt_of_lt_radius hyz).div_const (ω.evalAt y)
  refine hpgf.unique (heval.congr_fun fun k ↦ ?_)
  rw [powerSeriesMeasure_real_singleton hω hy k, mul_pow]
  ring

/-- For `|z| ≤ 1` and `y ∈ psdPosRadiusSet ω`, the probability generating function of
`powerSeriesMeasure ω y` equals `ω.evalAt (y * z) / ω.evalAt y`. -/
theorem pgf_powerSeriesMeasure_of_abs_le_one {ω : ℝ⟦X⟧} [PowerSeries.HasNonnegCoeffs ω]
    (hω : ω ≠ 0) {y z : ℝ} (hy : y ∈ psdPosRadiusSet ω) (hz : |z| ≤ 1) :
    TauCeti.Probability.pgf id (powerSeriesMeasure ω y) z =
      ω.evalAt (y * z) / ω.evalAt y := by
  refine pgf_powerSeriesMeasure hω hy <| lt_of_le_of_lt ?_ hy.2
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hy.1.le hz)

/-- Every power series distribution on `psdPosRadiusSet ω` possesses a strictly positive
exponential moment `∫ k, exp (t * k) ∂powerSeriesMeasure ω y < ∞` for some `t > 0`. -/
theorem exists_pos_integrable_exp_powerSeriesMeasure {ω : ℝ⟦X⟧} [PowerSeries.HasNonnegCoeffs ω]
    (hω : ω ≠ 0) {y : ℝ} (hy : y ∈ psdPosRadiusSet ω) :
    ∃ t > 0, Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ))) (powerSeriesMeasure ω y) := by
  obtain ⟨r, hyr, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hy.2
  have hyr' : y < (r : ℝ) := by
    rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hy.1.le] at hyr
  let u : ℝ := (y + (r : ℝ)) / 2
  have hyu : y < u := by dsimp [u]; linarith
  have hur : u < (r : ℝ) := by dsimp [u]; linarith
  have hu_pos : 0 < u := hy.1.trans hyu
  let t : ℝ := Real.log (u / y)
  have ht_pos : 0 < t := Real.log_pos ((one_lt_div hy.1).mpr hyu)
  have hexp_mul : |Real.exp t| * y = u := by
    rw [abs_of_pos (Real.exp_pos t), Real.exp_log (div_pos hu_pos hy.1), div_mul_cancel₀ _ hy.1.ne']
  have hlt_rad : ENNReal.ofReal (|Real.exp t| * y) < ω.radius := by
    rw [hexp_mul]
    exact (ENNReal.ofReal_le_ofReal hur.le).trans_lt (by simpa using hrR)
  refine ⟨t, ht_pos, ?_⟩
  refine (integrable_pow_powerSeriesMeasure hω hy hlt_rad).congr (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [← Real.exp_nat_mul, mul_comm]

/-! ### Mean, Variance, and Differential Variance Identity -/

/-- The analytic mean function `m_ω(y) = y * ω'(y) / ω(y)` of a formal power series `ω : ℝ⟦X⟧`. -/
noncomputable def psdMean (ω : ℝ⟦X⟧) (y : ℝ) : ℝ :=
  y * deriv ω.evalAt y / ω.evalAt y

/-- Unfolding definition of `psdMean`. -/
theorem psdMean_def (ω : ℝ⟦X⟧) (y : ℝ) :
    psdMean ω y = y * deriv ω.evalAt y / ω.evalAt y :=
  (rfl)

/-- The analytic variance function
`v_ω(y) = y ^ 2 * ω''(y) / ω(y) + y * ω'(y) / ω(y) - (y * ω'(y) / ω(y)) ^ 2` of `ω : ℝ⟦X⟧`. -/
noncomputable def psdVariance (ω : ℝ⟦X⟧) (y : ℝ) : ℝ :=
  y ^ 2 * iteratedDeriv 2 ω.evalAt y / ω.evalAt y +
    y * deriv ω.evalAt y / ω.evalAt y -
    (y * deriv ω.evalAt y / ω.evalAt y) ^ 2

/-- Unfolding definition of `psdVariance`. -/
theorem psdVariance_def (ω : ℝ⟦X⟧) (y : ℝ) :
    psdVariance ω y =
      y ^ 2 * iteratedDeriv 2 ω.evalAt y / ω.evalAt y +
        y * deriv ω.evalAt y / ω.evalAt y -
        (y * deriv ω.evalAt y / ω.evalAt y) ^ 2 :=
  (rfl)

private lemma pgf_powerSeriesMeasure_eventuallyEq_nhds_one {ω : ℝ⟦X⟧}
    [PowerSeries.HasNonnegCoeffs ω] (hω : ω ≠ 0) {y : ℝ} (hy : y ∈ psdPosRadiusSet ω) :
    TauCeti.Probability.pgf id (powerSeriesMeasure ω y) =ᶠ[𝓝 1]
      fun z ↦ ω.evalAt (y * z) / ω.evalAt y := by
  obtain ⟨r, hyr, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hy.2
  have hyr' : y < (r : ℝ) := by
    rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hy.1.le] at hyr
  have h1 : (1 : ℝ) ∈ Set.Ioo (-((r : ℝ) / y)) ((r : ℝ) / y) :=
    ⟨by linarith [div_pos (hy.1.trans hyr') hy.1], (one_lt_div hy.1).mpr hyr'⟩
  filter_upwards [isOpen_Ioo.mem_nhds h1] with z hz
  have habs : |z| * y < (r : ℝ) := by
    rw [← lt_div_iff₀ hy.1]
    exact abs_lt.mpr hz
  refine pgf_powerSeriesMeasure hω hy <| (ENNReal.ofReal_le_ofReal habs.le).trans_lt ?_
  simpa using hrR

/-- Every natural power `(k : ℝ) ^ n` is integrable under `powerSeriesMeasure ω y` for
`y ∈ psdPosRadiusSet ω`. -/
theorem integrable_natCast_pow_powerSeriesMeasure {ω : ℝ⟦X⟧} [PowerSeries.HasNonnegCoeffs ω]
    (hω : ω ≠ 0) {y : ℝ} (hy : y ∈ psdPosRadiusSet ω) (n : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ n) (powerSeriesMeasure ω y) := by
  have hprob : IsProbabilityMeasure (powerSeriesMeasure ω y) :=
    isProbabilityMeasure_powerSeriesMeasure hω hy
  obtain ⟨t, ht_pos, hExp⟩ := exists_pos_integrable_exp_powerSeriesMeasure hω hy
  have hExpNeg : Integrable (fun k : ℕ ↦ Real.exp (-t * (k : ℝ))) (powerSeriesMeasure ω y) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun k ↦ ?_)
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht_pos.le) (Nat.cast_nonneg k))
  exact integrable_pow_of_integrable_exp_mul ht_pos.ne' hExp hExpNeg n

/-- The canonical count variable `k ↦ (k : ℝ)` belongs to `ℒ²(powerSeriesMeasure ω y)` for
`y ∈ psdPosRadiusSet ω`. -/
theorem memLp_natCast_powerSeriesMeasure {ω : ℝ⟦X⟧} [PowerSeries.HasNonnegCoeffs ω]
    (hω : ω ≠ 0) {y : ℝ} (hy : y ∈ psdPosRadiusSet ω) :
    MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (powerSeriesMeasure ω y) :=
  (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    (integrable_natCast_pow_powerSeriesMeasure hω hy 2)

/-- The derivative at `1` of the probability generating function of `powerSeriesMeasure ω y` equals
`psdMean ω y`. -/
theorem deriv_pgf_powerSeriesMeasure_one {ω : ℝ⟦X⟧} [PowerSeries.HasNonnegCoeffs ω]
    (hω : ω ≠ 0) {y : ℝ} (hy : y ∈ psdPosRadiusSet ω) :
    deriv (TauCeti.Probability.pgf id (powerSeriesMeasure ω y)) 1 = psdMean ω y := by
  rw [(pgf_powerSeriesMeasure_eventuallyEq_nhds_one hω hy).deriv_eq]
  have han : AnalyticAt ℝ ω.evalAt y := analyticAt_evalAt_of_mem_psdPosRadiusSet hy
  have hd_eval : HasDerivAt ω.evalAt (deriv ω.evalAt y) (y * 1) := by
    simpa only [mul_one] using han.differentiableAt.hasDerivAt
  have hmul : HasDerivAt (fun z : ℝ ↦ y * z) y 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).const_mul y
  have hquot : HasDerivAt (fun z : ℝ ↦ ω.evalAt (y * z) / ω.evalAt y)
      (deriv ω.evalAt y * y / ω.evalAt y) 1 :=
    (hd_eval.comp (1 : ℝ) hmul).div_const (ω.evalAt y)
  rw [hquot.deriv, psdMean_def, mul_comm]

/-- The expectation `∫ k, (k : ℝ) ∂powerSeriesMeasure ω y` equals `psdMean ω y`. -/
theorem integral_natCast_powerSeriesMeasure {ω : ℝ⟦X⟧} [PowerSeries.HasNonnegCoeffs ω]
    (hω : ω ≠ 0) {y : ℝ} (hy : y ∈ psdPosRadiusSet ω) :
    (∫ k : ℕ, (k : ℝ) ∂powerSeriesMeasure ω y) = psdMean ω y := by
  obtain ⟨t, ht_pos, hExp⟩ := exists_pos_integrable_exp_powerSeriesMeasure hω hy
  have h1 := TauCeti.Probability.iteratedDeriv_pgf_one ht_pos hExp 1
  simp only [iteratedDeriv_one, Nat.descFactorial_one] at h1
  rw [← h1, deriv_pgf_powerSeriesMeasure_one hω hy]

/-- The second derivative at `1` of the probability generating function of `powerSeriesMeasure ω y`
equals `y ^ 2 * iteratedDeriv 2 ω.evalAt y / ω.evalAt y`. -/
theorem iteratedDeriv_two_pgf_powerSeriesMeasure_one {ω : ℝ⟦X⟧} [PowerSeries.HasNonnegCoeffs ω]
    (hω : ω ≠ 0) {y : ℝ} (hy : y ∈ psdPosRadiusSet ω) :
    iteratedDeriv 2 (TauCeti.Probability.pgf id (powerSeriesMeasure ω y)) 1 =
      y ^ 2 * iteratedDeriv 2 ω.evalAt y / ω.evalAt y := by
  rw [(pgf_powerSeriesMeasure_eventuallyEq_nhds_one hω hy).iteratedDeriv_eq 2,
    iteratedDeriv_succ, iteratedDeriv_one]
  obtain ⟨r, hyr, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hy.2
  have hyr' : y < (r : ℝ) := by
    rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hy.1.le] at hyr
  have h1 : (1 : ℝ) ∈ Set.Ioo (-((r : ℝ) / y)) ((r : ℝ) / y) :=
    ⟨by linarith [div_pos (hy.1.trans hyr') hy.1], (one_lt_div hy.1).mpr hyr'⟩
  have hderiv_eq :
      deriv (fun z : ℝ ↦ ω.evalAt (y * z) / ω.evalAt y) =ᶠ[𝓝 1]
        fun z : ℝ ↦ y * deriv ω.evalAt (y * z) / ω.evalAt y := by
    filter_upwards [isOpen_Ioo.mem_nhds h1] with z hz
    have hyz : ENNReal.ofReal |y * z| < ω.radius := by
      have habs : |y * z| < (r : ℝ) := by
        rw [abs_mul, abs_of_pos hy.1, mul_comm, ← lt_div_iff₀ hy.1]
        exact abs_lt.mpr hz
      exact (ENNReal.ofReal_le_ofReal habs.le).trans_lt (by simpa using hrR)
    have hmul : HasDerivAt (fun w : ℝ ↦ y * w) y z := by
      simpa using (hasDerivAt_id z).const_mul y
    have hcomp : HasDerivAt (fun w : ℝ ↦ ω.evalAt (y * w) / ω.evalAt y)
        (deriv ω.evalAt (y * z) * y / ω.evalAt y) z :=
      ((analyticAt_evalAt hyz).differentiableAt.hasDerivAt.comp z hmul).div_const (ω.evalAt y)
    rw [hcomp.deriv, mul_comm]
  rw [hderiv_eq.deriv_eq]
  have han_y : AnalyticAt ℝ ω.evalAt y := analyticAt_evalAt_of_mem_psdPosRadiusSet hy
  have hd_deriv : HasDerivAt (deriv ω.evalAt) (iteratedDeriv 2 ω.evalAt y) (y * 1) := by
    have hd2_eq : deriv (deriv ω.evalAt) y = iteratedDeriv 2 ω.evalAt y := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    simpa only [mul_one, hd2_eq] using han_y.deriv.differentiableAt.hasDerivAt
  have hmul1 : HasDerivAt (fun z : ℝ ↦ y * z) y 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).const_mul y
  have hfull : HasDerivAt (fun z : ℝ ↦ y * deriv ω.evalAt (y * z) / ω.evalAt y)
      (y * (iteratedDeriv 2 ω.evalAt y * y) / ω.evalAt y) 1 :=
    ((hd_deriv.comp (1 : ℝ) hmul1).const_mul y).div_const (ω.evalAt y)
  rw [hfull.deriv]
  ring

/-- The factorial-moment combination `G''(1) + G'(1) - G'(1) ^ 2` of the probability generating
function of `powerSeriesMeasure ω y` equals `psdVariance ω y`. -/
theorem iteratedDeriv_two_add_deriv_sub_sq_pgf_powerSeriesMeasure_one {ω : ℝ⟦X⟧}
    [PowerSeries.HasNonnegCoeffs ω] (hω : ω ≠ 0) {y : ℝ} (hy : y ∈ psdPosRadiusSet ω) :
    iteratedDeriv 2 (TauCeti.Probability.pgf id (powerSeriesMeasure ω y)) 1 +
        deriv (TauCeti.Probability.pgf id (powerSeriesMeasure ω y)) 1 -
        (deriv (TauCeti.Probability.pgf id (powerSeriesMeasure ω y)) 1) ^ 2 =
      psdVariance ω y := by
  rw [iteratedDeriv_two_pgf_powerSeriesMeasure_one hω hy,
    deriv_pgf_powerSeriesMeasure_one hω hy, psdMean_def, psdVariance_def]

/-- The variance `variance (fun k : ℕ ↦ (k : ℝ)) (powerSeriesMeasure ω y)` equals
`psdVariance ω y`. -/
theorem variance_natCast_powerSeriesMeasure {ω : ℝ⟦X⟧} [PowerSeries.HasNonnegCoeffs ω]
    (hω : ω ≠ 0) {y : ℝ} (hy : y ∈ psdPosRadiusSet ω) :
    variance (fun k : ℕ ↦ (k : ℝ)) (powerSeriesMeasure ω y) = psdVariance ω y := by
  have hprob : IsProbabilityMeasure (powerSeriesMeasure ω y) :=
    isProbabilityMeasure_powerSeriesMeasure hω hy
  have hmem : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (powerSeriesMeasure ω y) :=
    memLp_natCast_powerSeriesMeasure hω hy
  obtain ⟨t, ht_pos, hExp⟩ := exists_pos_integrable_exp_powerSeriesMeasure hω hy
  have hdesc2 := TauCeti.Probability.iteratedDeriv_pgf_one ht_pos hExp 2
  have hdesc_int :=
    TauCeti.Probability.integrable_descFactorial_of_integrable_exp_mul_natCast ht_pos hExp 2
  have h1_int := integrable_natCast_pow_powerSeriesMeasure hω hy 1
  have hsq_eq :
      (fun k : ℕ ↦ (k : ℝ) ^ 2) =
        fun k : ℕ ↦ (k.descFactorial 2 : ℝ) + (k : ℝ) := by
    funext k
    rcases k with _ | k
    · simp
    · simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero,
        Nat.add_sub_cancel, mul_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
  have hint1 : Integrable (fun k : ℕ ↦ (k : ℝ)) (powerSeriesMeasure ω y) := by
    simpa using h1_int
  rw [variance_eq_sub hmem]
  simp only [Pi.pow_apply]
  rw [hsq_eq, integral_add hdesc_int hint1, ← hdesc2, integral_natCast_powerSeriesMeasure hω hy,
    ← deriv_pgf_powerSeriesMeasure_one hω hy,
    iteratedDeriv_two_add_deriv_sub_sq_pgf_powerSeriesMeasure_one hω hy]

/-- For `ω ≠ 0` with nonnegative coefficients, `psdMean ω` is real-analytic at every
`y ∈ psdPosRadiusSet ω`. -/
theorem analyticAt_psdMean {ω : ℝ⟦X⟧} [PowerSeries.HasNonnegCoeffs ω] (hω : ω ≠ 0) {y : ℝ}
    (hy : y ∈ psdPosRadiusSet ω) :
    AnalyticAt ℝ (psdMean ω) y := by
  have han : AnalyticAt ℝ ω.evalAt y := analyticAt_evalAt_of_mem_psdPosRadiusSet hy
  exact (analyticAt_id.mul han.deriv).div han (evalAt_pos_of_mem_psdPosRadiusSet hω hy).ne'

/-- For `ω ≠ 0` with nonnegative coefficients, `psdVariance ω` is real-analytic at every
`y ∈ psdPosRadiusSet ω`. -/
theorem analyticAt_psdVariance {ω : ℝ⟦X⟧} [PowerSeries.HasNonnegCoeffs ω] (hω : ω ≠ 0) {y : ℝ}
    (hy : y ∈ psdPosRadiusSet ω) :
    AnalyticAt ℝ (psdVariance ω) y := by
  have han : AnalyticAt ℝ ω.evalAt y := analyticAt_evalAt_of_mem_psdPosRadiusSet hy
  have hpos : ω.evalAt y ≠ 0 := (evalAt_pos_of_mem_psdPosRadiusSet hω hy).ne'
  have han2 : AnalyticAt ℝ (iteratedDeriv 2 ω.evalAt) y := by
    have heq : iteratedDeriv 2 ω.evalAt = deriv (𝕜 := ℝ) (deriv (𝕜 := ℝ) ω.evalAt) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact heq ▸ han.deriv.deriv
  have ht1 : AnalyticAt ℝ (fun z : ℝ ↦ z ^ 2 * iteratedDeriv 2 ω.evalAt z / ω.evalAt z) y :=
    ((analyticAt_id.pow 2).mul han2).div han hpos
  have ht2 : AnalyticAt ℝ (psdMean ω) y := analyticAt_psdMean hω hy
  exact (ht1.add ht2).sub (ht2.pow 2)

/-- **Variance–derivative identity** (`HasDerivAt` form): at every `y ∈ psdPosRadiusSet ω`,
`psdMean ω` has derivative `psdVariance ω y / y`. -/
theorem hasDerivAt_psdMean {ω : ℝ⟦X⟧} [PowerSeries.HasNonnegCoeffs ω] (hω : ω ≠ 0) {y : ℝ}
    (hy : y ∈ psdPosRadiusSet ω) :
    HasDerivAt (psdMean ω) (psdVariance ω y / y) y := by
  have han : AnalyticAt ℝ ω.evalAt y := analyticAt_evalAt_of_mem_psdPosRadiusSet hy
  have hpos : ω.evalAt y ≠ 0 := (evalAt_pos_of_mem_psdPosRadiusSet hω hy).ne'
  have hd0 : HasDerivAt ω.evalAt (deriv ω.evalAt y) y := han.differentiableAt.hasDerivAt
  have hd1 : HasDerivAt (deriv ω.evalAt) (iteratedDeriv 2 ω.evalAt y) y := by
    have hd2_eq : deriv (deriv ω.evalAt) y = iteratedDeriv 2 ω.evalAt y := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hd2_eq ▸ han.deriv.differentiableAt.hasDerivAt
  have hnum : HasDerivAt (fun z : ℝ ↦ z * deriv ω.evalAt z)
      (1 * deriv ω.evalAt y + y * iteratedDeriv 2 ω.evalAt y) y :=
    (hasDerivAt_id y).mul hd1
  have hquot := hnum.div hd0 hpos
  refine hquot.congr_deriv ?_
  have hy0 : y ≠ 0 := hy.1.ne'
  rw [psdVariance_def]
  field_simp
  ring

/-- Derivative of `psdMean ω` on `psdPosRadiusSet ω`:
`deriv (psdMean ω) y = psdVariance ω y / y`. -/
theorem deriv_psdMean {ω : ℝ⟦X⟧} [PowerSeries.HasNonnegCoeffs ω] (hω : ω ≠ 0) {y : ℝ}
    (hy : y ∈ psdPosRadiusSet ω) :
    deriv (psdMean ω) y = psdVariance ω y / y :=
  (hasDerivAt_psdMean hω hy).deriv

/-- Differential identity `y * deriv (psdMean ω) y = psdVariance ω y` (`Dξ = y dx/dy`) on
`psdPosRadiusSet ω`. -/
theorem mul_deriv_psdMean {ω : ℝ⟦X⟧} [PowerSeries.HasNonnegCoeffs ω] (hω : ω ≠ 0) {y : ℝ}
    (hy : y ∈ psdPosRadiusSet ω) :
    y * deriv (psdMean ω) y = psdVariance ω y := by
  rw [deriv_psdMean hω hy, mul_div_cancel₀ _ hy.1.ne']

/-! ### Nondegeneracy Characterization and Monomial Sharpness -/

/-- A formal power series `ω : ℝ⟦X⟧` is a **nondegenerate PSD generating series** when all its
coefficients are nonnegative, its radius of convergence is strictly positive, and it has at least
two distinct indices with strictly positive coefficients. -/
def IsNondegeneratePSDSeries (ω : ℝ⟦X⟧) : Prop :=
  PowerSeries.HasNonnegCoeffs ω ∧ 0 < ω.radius ∧
    ∃ i j : ℕ, i ≠ j ∧ 0 < PowerSeries.coeff i ω ∧ 0 < PowerSeries.coeff j ω

/-- Unfolding definition of `IsNondegeneratePSDSeries`. -/
theorem isNondegeneratePSDSeries_def (ω : ℝ⟦X⟧) :
    IsNondegeneratePSDSeries ω ↔
      PowerSeries.HasNonnegCoeffs ω ∧ 0 < ω.radius ∧
        ∃ i j : ℕ, i ≠ j ∧ 0 < PowerSeries.coeff i ω ∧ 0 < PowerSeries.coeff j ω :=
  Iff.rfl

/-- Pointwise coefficient characterization of `IsNondegeneratePSDSeries ω`. -/
@[grind =]
theorem isNondegeneratePSDSeries_iff {ω : ℝ⟦X⟧} :
    IsNondegeneratePSDSeries ω ↔
      (∀ k : ℕ, 0 ≤ PowerSeries.coeff k ω) ∧ 0 < ω.radius ∧
        ∃ i j : ℕ, i ≠ j ∧ 0 < PowerSeries.coeff i ω ∧ 0 < PowerSeries.coeff j ω := by
  rw [isNondegeneratePSDSeries_def, PowerSeries.hasNonnegCoeffs_iff]

/-- Extract `PowerSeries.HasNonnegCoeffs ω` from `IsNondegeneratePSDSeries ω`. -/
theorem IsNondegeneratePSDSeries.hasNonnegCoeffs {ω : ℝ⟦X⟧} (hω : IsNondegeneratePSDSeries ω) :
    PowerSeries.HasNonnegCoeffs ω :=
  hω.1

/-- Extract `0 < ω.radius` from `IsNondegeneratePSDSeries ω`. -/
theorem IsNondegeneratePSDSeries.radius_pos {ω : ℝ⟦X⟧} (hω : IsNondegeneratePSDSeries ω) :
    0 < ω.radius :=
  hω.2.1

/-- Every nondegenerate PSD generating series is nonzero. -/
theorem IsNondegeneratePSDSeries.ne_zero {ω : ℝ⟦X⟧} (hω : IsNondegeneratePSDSeries ω) :
    ω ≠ 0 := by
  obtain ⟨i, _, _, hi, _⟩ := hω.2.2
  intro h0
  simp [h0] at hi

/-- Helper constructor: any nonnegative-coefficient series with positive radius, positive constant
term, and positive linear coefficient is nondegenerate. -/
theorem isNondegeneratePSDSeries_of_constantCoeff_pos_of_coeff_one_pos {ω : ℝ⟦X⟧}
    [PowerSeries.HasNonnegCoeffs ω] (hR : 0 < ω.radius) (h0 : 0 < PowerSeries.constantCoeff ω)
    (h1 : 0 < PowerSeries.coeff 1 ω) :
    IsNondegeneratePSDSeries ω :=
  ⟨‹_›, hR, 0, 1, zero_ne_one, by simpa using h0, h1⟩

/-- **Strict positivity of PSD variance**: if `IsNondegeneratePSDSeries ω` and
`y ∈ psdPosRadiusSet ω`, then `0 < psdVariance ω y`. -/
theorem psdVariance_pos_of_isNondegeneratePSDSeries {ω : ℝ⟦X⟧} (hω : IsNondegeneratePSDSeries ω)
    {y : ℝ} (hy : y ∈ psdPosRadiusSet ω) :
    0 < psdVariance ω y := by
  have _ : PowerSeries.HasNonnegCoeffs ω := hω.hasNonnegCoeffs
  have hne : ω ≠ 0 := hω.ne_zero
  rw [← variance_natCast_powerSeriesMeasure hne hy]
  refine lt_of_le_of_ne (variance_nonneg _ _) ?_
  intro hvar_zero
  have hprob : IsProbabilityMeasure (powerSeriesMeasure ω y) :=
    isProbabilityMeasure_powerSeriesMeasure hne hy
  have hmem : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (powerSeriesMeasure ω y) :=
    memLp_natCast_powerSeriesMeasure hne hy
  have hae := ae_eq_integral_of_variance_eq_zero hmem hvar_zero.symm
  rw [ae_iff] at hae
  obtain ⟨i, j, hij, hi, hj⟩ := hω.2.2
  have hpos_eval : 0 < ω.evalAt y := evalAt_pos_of_mem_psdPosRadiusSet hne hy
  have hmass_ne_zero : ∀ k : ℕ, 0 < PowerSeries.coeff k ω →
      powerSeriesMeasure ω y {k} ≠ 0 := fun k hk ↦ by
    rw [powerSeriesMeasure_singleton hne hy k, ENNReal.ofReal_ne_zero_iff]
    exact div_pos (mul_pos hk (pow_pos hy.1 k)) hpos_eval
  have heq_mean : ∀ k : ℕ, 0 < PowerSeries.coeff k ω →
      (k : ℝ) = ∫ n : ℕ, (n : ℝ) ∂powerSeriesMeasure ω y := by
    intro k hk
    by_contra hk_ne
    refine hmass_ne_zero k hk <| measure_mono_null ?_ hae
    intro n hn
    rcases Set.mem_singleton_iff.mp hn with rfl
    exact hk_ne
  have hij_cast : (i : ℝ) = (j : ℝ) := (heq_mean i hi).trans (heq_mean j hj).symm
  exact hij (Nat.cast_injective hij_cast)

/-- A single monomial `PowerSeries.monomial m c` is never nondegenerate. -/
theorem not_isNondegeneratePSDSeries_monomial (m : ℕ) (c : ℝ) :
    ¬IsNondegeneratePSDSeries (PowerSeries.monomial m c) := by
  rintro ⟨_, _, i, j, hij, hi, hj⟩
  rw [PowerSeries.coeff_monomial] at hi hj
  split_ifs at hi with him
  · split_ifs at hj with hjm
    · exact hij (him.trans hjm.symm)
    · exact lt_irrefl 0 hj
  · exact lt_irrefl 0 hi

/-- For `0 < c` and `0 < y`, the power series distribution of the pure monomial
`PowerSeries.monomial m c` is the degenerate point mass `Measure.dirac m`. -/
theorem powerSeriesMeasure_monomial (m : ℕ) {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    powerSeriesMeasure (PowerSeries.monomial m c) y = Measure.dirac m := by
  have _ : PowerSeries.HasNonnegCoeffs (PowerSeries.monomial m c) :=
    PowerSeries.hasNonnegCoeffs_monomial m hc.le
  have hne : (PowerSeries.monomial m c : ℝ⟦X⟧) ≠ 0 := by
    intro h0
    have := congrArg (PowerSeries.coeff m) h0
    simp [hc.ne'] at this
  have hrad : (PowerSeries.monomial m c : ℝ⟦X⟧).radius = ⊤ := by
    rw [show (PowerSeries.monomial m c : ℝ⟦X⟧) = ((Polynomial.monomial m c : Polynomial ℝ) : ℝ⟦X⟧)
      by simp, PowerSeries.radius_coe]
  have hmem : y ∈ psdPosRadiusSet (PowerSeries.monomial m c) :=
    ⟨hy, hrad ▸ ENNReal.ofReal_lt_top⟩
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [powerSeriesMeasure_singleton hne hmem k, PowerSeries.evalAt_monomial, smul_eq_mul,
    PowerSeries.coeff_monomial, Measure.dirac_apply' _ (measurableSet_singleton k)]
  rcases eq_or_ne k m with rfl | hkm
  · have hcy : c * y ^ k ≠ 0 := mul_ne_zero hc.ne' (pow_ne_zero k hy.ne')
    simp [div_self hcy]
  · simp [hkm, Set.indicator_of_notMem (show m ∉ ({k} : Set ℕ) by simpa using hkm.symm)]

/-- **Sharpness counterexample**: for every pure monomial `PowerSeries.monomial m c` (`0 < c`), the
variance function `psdVariance (PowerSeries.monomial m c) y` vanishes identically. -/
theorem psdVariance_monomial (m : ℕ) {c : ℝ} (hc : 0 < c) (y : ℝ) :
    psdVariance (PowerSeries.monomial m c) y = 0 := by
  have heval : (PowerSeries.monomial m c : ℝ⟦X⟧).evalAt = fun z : ℝ ↦ c * z ^ m := by
    funext z
    simp [PowerSeries.evalAt_monomial]
  rw [psdVariance_def, heval]
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  · rcases m with _ | _ | m
    · have h0 : (fun z : ℝ ↦ c * z ^ 0) = fun _ : ℝ ↦ c := by funext z; simp
      have hd2 : iteratedDeriv 2 (fun _ : ℝ ↦ c) y = 0 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_const', deriv_const]
      rw [h0, hd2, deriv_const]
      simp
    · have h1 : (fun z : ℝ ↦ c * z ^ 1) = fun z : ℝ ↦ c * z := by funext z; ring
      have hd1 : deriv (fun z : ℝ ↦ c * z) = fun _ : ℝ ↦ c := by
        funext z
        simp
      have hd2 : iteratedDeriv 2 (fun z : ℝ ↦ c * z) y = 0 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_const]
      rw [h1, hd2, hd1]
      have hcy : c * y ≠ 0 := mul_ne_zero hc.ne' hy0
      field_simp
      ring
    · have hd1 : deriv (fun z : ℝ ↦ c * z ^ (m + 2)) =
          fun z : ℝ ↦ c * ((m + 2 : ℕ) : ℝ) * z ^ (m + 1) := by
        funext z
        have h := ((hasDerivAt_pow (m + 2) z).const_mul c).deriv
        simp [h, mul_assoc]
      have hd2 : iteratedDeriv 2 (fun z : ℝ ↦ c * z ^ (m + 2)) y =
          c * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * y ^ m := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
        simp [mul_assoc]
      rw [hd2, hd1]
      have hcy : c * y ^ (m + 2) ≠ 0 := mul_ne_zero hc.ne' (pow_ne_zero _ hy0)
      push_cast
      field_simp [pow_succ]
      ring

/-! ### Classical Benchmark Identifications: Bernoulli, Geometric, and Poisson -/

/-- Radius of convergence of the Bernoulli generating polynomial `1 + X : ℝ⟦X⟧`. -/
@[simp]
theorem radius_one_add_X : (1 + PowerSeries.X : ℝ⟦X⟧).radius = ⊤ := by
  rw [show (1 + PowerSeries.X : ℝ⟦X⟧) = ((1 + Polynomial.X : Polynomial ℝ) : ℝ⟦X⟧) by simp,
    PowerSeries.radius_coe]

/-- Positive convergence interval of `1 + X : ℝ⟦X⟧`. -/
@[simp]
theorem psdPosRadiusSet_one_add_X : psdPosRadiusSet (1 + PowerSeries.X) = Set.Ioi 0 := by
  ext y
  simp

/-- Evaluation of `1 + X : ℝ⟦X⟧` at `z : ℝ`. -/
@[simp]
theorem evalAt_one_add_X (z : ℝ) : (1 + PowerSeries.X : ℝ⟦X⟧).evalAt z = 1 + z := by
  have hcoe : ((1 + Polynomial.X : Polynomial ℝ) : ℝ⟦X⟧) = 1 + PowerSeries.X := by simp
  rw [← hcoe, PowerSeries.evalAt_coe]
  simp

/-- **Bernoulli realization**: for `0 < y`, `powerSeriesMeasure (1 + X) y` is the Bernoulli measure
`bernoulliMeasure 1 0 ⟨y / (1 + y), ...⟩` on `ℕ`. -/
theorem powerSeriesMeasure_one_add_X {y : ℝ} (hy : 0 < y) :
    powerSeriesMeasure (1 + PowerSeries.X) y =
      bernoulliMeasure 1 0
        ⟨y / (1 + y), div_nonneg hy.le (by linarith),
          div_le_one_of_le₀ (by linarith) (by linarith)⟩ := by
  have hne : (1 + PowerSeries.X : ℝ⟦X⟧) ≠ 0 := by
    intro h0
    have := congrArg PowerSeries.constantCoeff h0
    simp at this
  have hmem : y ∈ psdPosRadiusSet (1 + PowerSeries.X) := by simp [hy]
  set p : unitInterval :=
    ⟨y / (1 + y), div_nonneg hy.le (by linarith),
      div_le_one_of_le₀ (by linarith) (by linarith)⟩
  have hcoe : ∀ q : unitInterval, (unitInterval.toNNReal q : ℝ≥0∞) = ENNReal.ofReal (q : ℝ) :=
    fun q ↦ (ENNReal.ofReal_eq_coe_nnreal q.2.1).symm
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [powerSeriesMeasure_singleton hne hmem k, evalAt_one_add_X]
  rcases k with _ | _ | k
  · rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton 0)
      (by simp) (by simp), hcoe]
    simp only [map_add, PowerSeries.coeff_zero_eq_constantCoeff, map_one,
      PowerSeries.constantCoeff_X, add_zero, pow_zero, mul_one, unitInterval.coe_symm_eq, p]
    congr 1
    have h1y : 1 + y ≠ 0 := by linarith
    field_simp
    ring
  · rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton 1)
      (by simp) (by simp), hcoe]
    simp [p, PowerSeries.coeff_one]
  · rw [bernoulliMeasure_apply_of_notMem_of_notMem p (measurableSet_singleton (k + 2))
      (by simp) (by simp)]
    simp [PowerSeries.coeff_one, PowerSeries.coeff_X]

/-- The geometric generating series `PowerSeries.mk 1 : ℝ⟦X⟧` has nonnegative coefficients. -/
theorem hasNonnegCoeffs_mk_one : PowerSeries.HasNonnegCoeffs (PowerSeries.mk 1 : ℝ⟦X⟧) := by
  rw [PowerSeries.hasNonnegCoeffs_mk_iff]
  exact fun _ ↦ zero_le_one

/-- Radius of convergence of the geometric generating series `PowerSeries.mk 1 : ℝ⟦X⟧`. -/
@[simp]
theorem radius_mk_one : (PowerSeries.mk 1 : ℝ⟦X⟧).radius = 1 := by
  have hmk : (PowerSeries.mk 1 : ℝ⟦X⟧) = PowerSeries.mk fun n ↦ (1 : ℝ) ^ n := by
    ext n
    simp
  rw [hmk, PowerSeries.radius_mk_pow]
  simp

/-- Positive convergence interval of `PowerSeries.mk 1 : ℝ⟦X⟧`. -/
@[simp]
theorem psdPosRadiusSet_mk_one : psdPosRadiusSet (PowerSeries.mk 1) = Set.Ioo 0 1 := by
  ext y
  simp only [mem_psdPosRadiusSet_iff, radius_mk_one, ENNReal.ofReal_lt_one, Set.mem_Ioo]

/-- Evaluation of `PowerSeries.mk 1 : ℝ⟦X⟧` on the open unit interval `|z| < 1`. -/
theorem evalAt_mk_one {z : ℝ} (hz : |z| < 1) :
    (PowerSeries.mk 1 : ℝ⟦X⟧).evalAt z = (1 - z)⁻¹ := by
  rw [PowerSeries.evalAt_def]
  simpa using (hasSum_geometric_of_abs_lt_one hz).tsum_eq

/-- **Geometric realization**: for `y ∈ Set.Ioo 0 1`, `powerSeriesMeasure (PowerSeries.mk 1) y` is
the geometric measure `geometricMeasure ⟨1 - y, ...⟩` on `ℕ`. -/
theorem powerSeriesMeasure_mk_one {y : ℝ} (hy : y ∈ Set.Ioo 0 1) :
    powerSeriesMeasure (PowerSeries.mk 1) y =
      geometricMeasure ⟨1 - y, sub_nonneg.mpr hy.2.le, sub_le_self 1 hy.1.le⟩ := by
  have _ : PowerSeries.HasNonnegCoeffs (PowerSeries.mk 1 : ℝ⟦X⟧) := hasNonnegCoeffs_mk_one
  have hne : (PowerSeries.mk 1 : ℝ⟦X⟧) ≠ 0 := by
    intro h0
    have := congrArg (PowerSeries.coeff 0) h0
    simp at this
  have hmem : y ∈ psdPosRadiusSet (PowerSeries.mk 1) := by simpa using hy
  set p : unitInterval := ⟨1 - y, sub_nonneg.mpr hy.2.le, sub_le_self 1 hy.1.le⟩
  have hp0 : p ≠ 0 := by
    intro hp
    have : (1 : ℝ) - y = 0 := congrArg Subtype.val hp
    linarith [hy.2]
  have habs : |y| < 1 := by
    rw [abs_of_pos hy.1]
    exact hy.2
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [powerSeriesMeasure_singleton hne hmem k, geometricMeasure_singleton hp0 k,
    evalAt_mk_one habs, PowerSeries.coeff_mk]
  simp only [Pi.one_apply, one_mul, div_inv_eq_mul, p]
  congr 1
  ring

/-- Evaluation of the formal exponential series `PowerSeries.exp ℝ` agrees everywhere on `ℝ` with
`Real.exp`. -/
@[simp]
theorem evalAt_exp_real (z : ℝ) : (PowerSeries.exp ℝ).evalAt z = Real.exp z := by
  rw [PowerSeries.evalAt_def, Real.exp_eq_exp_ℝ]
  have hsum := NormedSpace.expSeries_div_hasSum_exp z
  refine (hsum.congr_fun fun n ↦ ?_).tsum_eq
  rw [PowerSeries.coeff_exp]
  simp [div_eq_inv_mul]

/-- The formal exponential series `PowerSeries.exp ℝ` has infinite radius of convergence. -/
@[simp]
theorem radius_exp_real : (PowerSeries.exp ℝ).radius = ⊤ := by
  rw [PowerSeries.radius_eq_radius_ofScalars ℝ (PowerSeries.exp ℝ)]
  refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦ ?_
  have hsum := (NormedSpace.expSeries_div_hasSum_exp (r : ℝ)).summable
  refine hsum.congr fun n ↦ ?_
  have hcoeff : PowerSeries.coeff n (PowerSeries.exp ℝ) = (n ! : ℝ)⁻¹ := by
    rw [PowerSeries.coeff_exp]
    simp
  have hpos : 0 ≤ ((n ! : ℝ)⁻¹ : ℝ) := by positivity
  rw [FormalMultilinearSeries.ofScalars_norm, hcoeff, Real.norm_eq_abs, abs_of_nonneg hpos,
    div_eq_inv_mul]

/-- Positive convergence interval of `PowerSeries.exp ℝ`. -/
@[simp]
theorem psdPosRadiusSet_exp_real : psdPosRadiusSet (PowerSeries.exp ℝ) = Set.Ioi 0 := by
  ext y
  simp

/-- **Poisson realization**: for `0 < y`, `powerSeriesMeasure (PowerSeries.exp ℝ) y` is the Poisson
measure `poissonMeasure ⟨y, hy.le⟩` on `ℕ`. -/
theorem powerSeriesMeasure_exp {y : ℝ} (hy : 0 < y) :
    powerSeriesMeasure (PowerSeries.exp ℝ) y = poissonMeasure ⟨y, hy.le⟩ := by
  have hne : (PowerSeries.exp ℝ) ≠ 0 := by
    intro h0
    have := congrArg PowerSeries.constantCoeff h0
    simp at this
  have hmem : y ∈ psdPosRadiusSet (PowerSeries.exp ℝ) := by simp [hy]
  set r : ℝ≥0 := ⟨y, hy.le⟩
  have hr : (r : ℝ) = y := rfl
  refine Measure.ext_of_singleton fun k ↦ ?_
  have hcoeff : PowerSeries.coeff k (PowerSeries.exp ℝ) = (k ! : ℝ)⁻¹ := by
    rw [PowerSeries.coeff_exp]
    simp
  rw [powerSeriesMeasure_singleton hne hmem k, poissonMeasure_singleton r k,
    evalAt_exp_real, hcoeff, hr, Real.exp_neg]
  congr 1
  ring

end PaperLib.ProbabilityTheory
