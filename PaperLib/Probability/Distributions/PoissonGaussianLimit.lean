module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.RingTheory.Polynomial.Pochhammer

import PaperLib.Probability.CentralLimitTheorem.MomentConvergence
import PaperLib.Probability.Distributions.PoissonFactorialLimit
import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.TightNormed
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.FactorialMoments
import TauCeti.Probability.Moments.Determinacy

/-!
# Method of Moments, Poisson Central-Moment Polynomials, and Multivariate Poisson--Gaussian Limits

This module develops general Layer 3 probability infrastructure connecting moment convergence,
Poisson central moments, and multivariate Poisson and Gaussian weak limits:

1. **Univariate and multivariate method of moments for exponentially-determined and Gaussian
   limits**: convergence of all integer moments to those of a probability measure with a finite
   exponential moment implies convergence in distribution on `ℝ` via Prokhorov tightness,
   Billingsley moment convergence along subsequences, and analytic moment determinacy; combined
   with Cramér--Wold / Lévy characteristic-function convergence on `EuclideanSpace ℝ (Fin ℓ)`,
   joint-moment convergence to the product standard Gaussian law implies `TendstoInDistribution`
   on `Fin ℓ → ℝ`.
2. **Poisson central-moment polynomials and Stirling-type expansion**: every shifted power
   `(x - λ)^k` expands in descending Pochhammer polynomials `(x)_{k-j}` with polynomial
   coefficients in `λ` of degree `≤ j`; using the Poisson Stein identity
   `E[Λ f(Λ)] = λ E[f(Λ + 1)]`, the `k`-th central moment `poissonCentralMoment k λ` is a
   polynomial in `λ` of degree `⌊k / 2⌋` with leading term `((2 m)! / (2^m m!)) λ^m` for `k = 2m`,
   yielding `poissonCentralMoment k λ / λ^(k / 2) → E[N^k]` as `λ → ∞`.
3. **Multivariate Poisson-to-Gaussian factorial-moment CLT**: if joint falling-factorial moments
   of `Q n : Ω n → (Fin ℓ → ℝ)` satisfy
   `E[∏_i (Q n i)_{k i}] = (∏_i (λ i n)^(k i)) (1 + ε k n)` with
   `(∏_i (λ i n)^(k i / 2)) |ε j n| → 0` for all `j ≤ k` and `λ i n → ∞`, then the standardized
   vectors `((Q n i - λ i n) / √(λ i n))` converge in all joint moments and in distribution to
   i.i.d. standard Gaussians `Measure.pi fun _ : Fin ℓ ↦ gaussianReal 0 1`.
4. **Multivariate independent-Poisson convergence in distribution and Poisson characterization**:
   joint falling-factorial moment convergence of integer-valued random vectors to `∏_i (λ i)^(r i)`
   upgrades joint PMF convergence to `TendstoInDistribution` on `Fin ℓ → ℝ` toward the product of
   real-cast Poisson measures `Measure.pi fun i ↦ (poissonMeasure (λ i)).map Nat.cast`, and a
   nonnegative integer-valued random variable has law `poissonMeasure λ` if and only if all of its
   falling-factorial moments are integrable and equal `λ ^ r`.
5. **Non-vacuity witnesses**: explicit applications to independent Poisson measures
   `Measure.pi fun i ↦ poissonMeasure (λ i n)` in arbitrary dimension `ℓ` and on `Fin 2 → ℝ`.

## Main declarations

- `ProbabilityTheory.tendstoInDistribution_of_forall_tendsto_integral_pow`,
  `ProbabilityTheory.integral_pow_gaussianReal_zero_one_even`,
  `ProbabilityTheory.integral_pow_gaussianReal_zero_one_odd`,
  `ProbabilityTheory.tendstoInDistribution_pi_gaussianReal_of_tendsto_joint_moments`.
- `ProbabilityTheory.exists_poly_sub_pow_eq_sum_descPochhammer`,
  `ProbabilityTheory.poissonCentralMoment`,
  `ProbabilityTheory.poissonCentralMoment_def`,
  `ProbabilityTheory.poissonCentralMoment_zero`,
  `ProbabilityTheory.poissonCentralMoment_one`,
  `ProbabilityTheory.poissonCentralMoment_two`,
  `ProbabilityTheory.poissonCentralMoment_succ`,
  `ProbabilityTheory.poissonCentralMoment_even_poly`,
  `ProbabilityTheory.poissonCentralMoment_odd_poly`,
  `ProbabilityTheory.tendsto_poissonCentralMoment_div_rpow`.
- `ProbabilityTheory.tendsto_joint_moments_of_tendsto_joint_factorialMoment`,
  `ProbabilityTheory.tendstoInDistribution_pi_gaussianReal_of_tendsto_joint_factorialMoment`.
- `ProbabilityTheory.tendstoInDistribution_pi_poissonMeasure_of_tendsto_joint_factorialMoment`,
  `ProbabilityTheory.hasLaw_poissonMeasure_iff_forall_factorialMoment`.
- `ProbabilityTheory.tendstoInDistribution_pi_gaussianReal_of_pi_poissonMeasure`,
  `ProbabilityTheory.exists_tendstoInDistribution_pi_gaussianReal_of_pi_poissonMeasure_witness`,
  `ProbabilityTheory.tendstoInDistribution_pi_poissonMeasure_const_witness`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Nat ProbabilityTheory RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Univariate and multivariate method of moments -/

private lemma integrable_exp_abs_of_forall_even_integral_eq
    {ρ ν : Measure ℝ} {a : ℝ} (ha : 0 < a)
    (hν_exp : Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) ν)
    (hρ_int : ∀ m : ℕ, Integrable (fun x : ℝ ↦ x ^ m) ρ)
    (hν_int : ∀ m : ℕ, Integrable (fun x : ℝ ↦ x ^ m) ν)
    (heq : ∀ m : ℕ, ∫ x, x ^ m ∂ρ = ∫ x, x ^ m ∂ν) :
    Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) ρ := by
  let term (n : ℕ) (x : ℝ) : ℝ := ((a * x) ^ n + (-(a * x)) ^ n) / (n ! : ℝ)
  have hterm_nonneg (n : ℕ) (x : ℝ) : 0 ≤ term n x := by
    dsimp only [term]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega, Even.neg_pow ⟨k, by omega⟩, pow_mul]
      have hsq : 0 ≤ ((a * x) ^ 2) ^ k := pow_nonneg (sq_nonneg _) k
      have hfac : (0 : ℝ) < ((2 * k)! : ℝ) := by positivity
      exact div_nonneg (by linarith) hfac.le
    · rw [Odd.neg_pow ⟨k, rfl⟩, add_neg_cancel, zero_div]
  have hhasSum (x : ℝ) : HasSum (fun n ↦ term n x) (Real.exp (a * x) + Real.exp (-(a * x))) := by
    have h1 := NormedSpace.expSeries_div_hasSum_exp (a * x)
    have h2 := NormedSpace.expSeries_div_hasSum_exp (-(a * x))
    rw [← Real.exp_eq_exp_ℝ] at h1 h2
    simpa only [term, add_div] using h1.add h2
  have hterm_meas (n : ℕ) : Measurable (fun x : ℝ ↦ ENNReal.ofReal (term n x)) := by
    dsimp only [term]; fun_prop
  have hterm_lintegral (n : ℕ) :
      ∫⁻ x, ENNReal.ofReal (term n x) ∂ρ = ∫⁻ x, ENNReal.ofReal (term n x) ∂ν := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hfn (x : ℝ) : term (k + k) x = (2 * a ^ (2 * k) / ((2 * k)! : ℝ)) * x ^ (2 * k) := by
        dsimp only [term]
        rw [show k + k = 2 * k by omega, Even.neg_pow ⟨k, by omega⟩, mul_pow]; ring
      simp_rw [hfn]
      have hρ' : Integrable (fun x : ℝ ↦ (2 * a ^ (2 * k) / ((2 * k)! : ℝ)) * x ^ (2 * k)) ρ :=
        (hρ_int (2 * k)).const_mul _
      have hν' : Integrable (fun x : ℝ ↦ (2 * a ^ (2 * k) / ((2 * k)! : ℝ)) * x ^ (2 * k)) ν :=
        (hν_int (2 * k)).const_mul _
      have hnn : ∀ x : ℝ, 0 ≤ (2 * a ^ (2 * k) / ((2 * k)! : ℝ)) * x ^ (2 * k) := fun x ↦
        mul_nonneg (by positivity) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) k)
      rw [← ofReal_integral_eq_lintegral_ofReal hρ' (ae_of_all _ hnn),
        ← ofReal_integral_eq_lintegral_ofReal hν' (ae_of_all _ hnn),
        integral_const_mul, integral_const_mul, heq (2 * k)]
    · have hfn (x : ℝ) : term (2 * k + 1) x = 0 := by
        dsimp only [term]; rw [Odd.neg_pow ⟨k, rfl⟩, add_neg_cancel, zero_div]
      simp_rw [hfn, ENNReal.ofReal_zero, lintegral_zero]
  have hsum_eq (μ : Measure ℝ) :
      ∫⁻ x, ENNReal.ofReal (Real.exp (a * x) + Real.exp (-(a * x))) ∂μ =
        ∑' n, ∫⁻ x, ENNReal.ofReal (term n x) ∂μ := by
    rw [← lintegral_tsum fun n ↦ (hterm_meas n).aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hterm_nonneg n x) (hhasSum x).summable,
      (hhasSum x).tsum_eq]
  have hle_exp (x : ℝ) : Real.exp (a * |x|) ≤ Real.exp (a * x) + Real.exp (-(a * x)) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-(a * x))]
    · rw [abs_of_nonpos hx, mul_neg]; linarith [Real.exp_pos (a * x)]
  have hle_two (x : ℝ) : Real.exp (a * x) + Real.exp (-(a * x)) ≤ 2 * Real.exp (a * |x|) := by
    have h1 : Real.exp (a * x) ≤ Real.exp (a * |x|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self x) ha.le)
    have h2 : Real.exp (-(a * x)) ≤ Real.exp (a * |x|) := by
      rw [← mul_neg]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_abs x) ha.le)
    linarith
  have hlt : ∫⁻ x, ENNReal.ofReal (Real.exp (a * |x|)) ∂ρ < ∞ := by
    calc ∫⁻ x, ENNReal.ofReal (Real.exp (a * |x|)) ∂ρ
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (a * x) + Real.exp (-(a * x))) ∂ρ :=
          lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hle_exp x)
      _ = ∑' n, ∫⁻ x, ENNReal.ofReal (term n x) ∂ρ := hsum_eq ρ
      _ = ∑' n, ∫⁻ x, ENNReal.ofReal (term n x) ∂ν := tsum_congr hterm_lintegral
      _ = ∫⁻ x, ENNReal.ofReal (Real.exp (a * x) + Real.exp (-(a * x))) ∂ν := (hsum_eq ν).symm
      _ ≤ ∫⁻ x, ENNReal.ofReal (2 * Real.exp (a * |x|)) ∂ν :=
          lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hle_two x)
      _ < ∞ := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hν_exp.const_mul 2)
            (ae_of_all _ fun x ↦ by positivity)]
          exact ENNReal.ofReal_lt_top
  refine ⟨by fun_prop, ?_⟩
  rw [HasFiniteIntegral]
  simpa only [Real.eNorm_eq_ofReal (Real.exp_nonneg _)] using hlt

private lemma integrable_pow_of_exists_integrable_exp {ν : Measure ℝ}
    {a : ℝ} (ha : 0 < a) (hν : Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) ν) (m : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ m) ν := by
  have hle (x : ℝ) : ‖x ^ m‖ ≤ ((m ! : ℝ) / a ^ m) * Real.exp (a * |x|) := by
    rw [Real.norm_eq_abs, abs_pow]
    have hpow : (a * |x|) ^ m / (m ! : ℝ) ≤ Real.exp (a * |x|) :=
      Real.pow_div_factorial_le_exp (a * |x|) (by positivity) m
    rw [mul_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (m ! : ℝ))] at hpow
    have hpos : (0 : ℝ) < a ^ m := pow_pos ha m
    calc |x| ^ m = (a ^ m * |x| ^ m) / a ^ m := by field_simp [hpos.ne']
      _ ≤ (Real.exp (a * |x|) * (m ! : ℝ)) / a ^ m := div_le_div_of_nonneg_right hpow hpos.le
      _ = ((m ! : ℝ) / a ^ m) * Real.exp (a * |x|) := by ring
  exact (hν.const_mul ((m ! : ℝ) / a ^ m)).mono' (by fun_prop) (ae_of_all _ hle)

private lemma isTightMeasureSet_range_of_eventually_integral_sq_le
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : (n : ℕ) → Ω n → ℝ} (hX : ∀ n, AEMeasurable (X n) (μ n))
    {C : ℝ}
    (hsq : ∀ᶠ n in atTop, Integrable (fun ω ↦ X n ω ^ 2) (μ n) ∧ ∫ ω, X n ω ^ 2 ∂μ n ≤ C) :
    IsTightMeasureSet (Set.range fun n ↦ (μ n).map (X n)) := by
  have _ : ∀ n, IsProbabilityMeasure ((μ n).map (X n)) :=
    fun n ↦ (Measure.isProbabilityMeasure_map_iff (hX n)).mpr inferInstance
  refine isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt ?_
  have hbound : ∀ᶠ r : ℝ in atTop,
      limsup (fun n ↦ ((μ n).map (X n)) {x | r < ‖x‖}) atTop ≤ ENNReal.ofReal (C / r ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hsq] with n ⟨hn_int, hn_le⟩
    have hset : MeasurableSet {x : ℝ | r < ‖x‖} :=
      (isOpen_lt continuous_const continuous_norm).measurableSet
    rw [Measure.map_apply_of_aemeasurable (hX n) hset]
    have hsub : X n ⁻¹' {x : ℝ | r < ‖x‖} ⊆ {ω | r ^ 2 ≤ X n ω ^ 2} := fun ω hω ↦ by
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
      nlinarith [sq_abs (X n ω), abs_nonneg (X n ω)]
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg (X n ω))
      hn_int (r ^ 2)
    have hle_real : ((μ n).real {ω | r ^ 2 ≤ X n ω ^ 2}) ≤ C / r ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hr), mul_comm]
      exact hmarkov.trans hn_le
    calc μ n (X n ⁻¹' {x : ℝ | r < ‖x‖})
      _ ≤ μ n {ω | r ^ 2 ≤ X n ω ^ 2} := measure_mono hsub
      _ = ENNReal.ofReal ((μ n).real {ω | r ^ 2 ≤ X n ω ^ 2}) :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (C / r ^ 2) := ENNReal.ofReal_le_ofReal hle_real
  have htend : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (C / r ^ 2)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine (ENNReal.continuous_ofReal.tendsto 0).comp ?_
    exact tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_id)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
    (Eventually.of_forall fun _ ↦ bot_le) hbound

/-- **Univariate method of moments for exponentially-determined limits**: if `(X n)` are real
random variables on varying probability spaces `(Ω n, μ n)` whose integer moments of every order
are eventually finite and converge to those of a probability measure `ν` admitting a finite
exponential moment `∫ exp (a * |x|) ∂ν < ∞` (`a > 0`), then `X n` converges in distribution to
`ν`. -/
theorem tendstoInDistribution_of_forall_tendsto_integral_pow
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : (n : ℕ) → Ω n → ℝ} (hX : ∀ n, AEMeasurable (X n) (μ n))
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_exp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) ν)
    (hint : ∀ m : ℕ, ∀ᶠ n in atTop, Integrable (fun ω ↦ X n ω ^ m) (μ n))
    (hmom : ∀ m : ℕ, Tendsto (fun n ↦ ∫ ω, X n ω ^ m ∂μ n) atTop (𝓝 (∫ x, x ^ m ∂ν))) :
    TendstoInDistribution X atTop id μ ν := by
  obtain ⟨a, ha, hνa⟩ := hν_exp
  have hν_int : ∀ m : ℕ, Integrable (fun x : ℝ ↦ x ^ m) ν :=
    integrable_pow_of_exists_integrable_exp ha hνa
  have hsq : ∃ C : ℝ, ∀ᶠ n in atTop,
      Integrable (fun ω ↦ X n ω ^ 2) (μ n) ∧ ∫ ω, X n ω ^ 2 ∂μ n ≤ C := by
    refine ⟨∫ x, x ^ 2 ∂ν + 1, ?_⟩
    filter_upwards [hint 2, (hmom 2).eventually (Iio_mem_nhds (lt_add_one _))] with n h1 h2
    exact ⟨h1, h2.le⟩
  obtain ⟨C, hsq⟩ := hsq
  have hTight := isTightMeasureSet_range_of_eventually_integral_sq_le hX hsq
  refine tendstoInDistribution_of_isTightMeasureSet_of_subseq hX aemeasurable_id hTight
    fun ψ ρ hψ_mono hψ_lim ↦ ?_
  rw [Measure.map_id]
  have hdist_sub :
      TendstoInDistribution (fun k ↦ X (ψ k)) atTop (id : ℝ → ℝ) (fun k ↦ μ (ψ k))
        (ρ : Measure ℝ) :=
    { forall_aemeasurable := fun k ↦ hX (ψ k)
      aemeasurable_limit := aemeasurable_id
      tendsto := by
        have hmap : ((ρ : Measure ℝ).map id).toProbabilityMeasure = ρ :=
          ProbabilityMeasure.toMeasure_injective Measure.map_id
        change Tendsto (fun k ↦ ((μ (ψ k)).map (X (ψ k))).toProbabilityMeasure) atTop
          (𝓝 ((ρ : Measure ℝ).map id).toProbabilityMeasure)
        rw [hmap]
        exact hψ_lim }
  have hρ_mom : ∀ m : ℕ,
      Integrable (fun x : ℝ ↦ x ^ m) (ρ : Measure ℝ) ∧
        ∫ x, x ^ m ∂(ρ : Measure ℝ) = ∫ x, x ^ m ∂ν := fun m ↦ by
    let q : ℕ := 2 * (m + 1)
    have hmq : (m : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : m < q)
    have hLq : ∃ M : ℝ, ∀ᶠ k in atTop,
        Integrable (fun ω ↦ |X (ψ k) ω| ^ (q : ℝ)) (μ (ψ k)) ∧
          ∫ ω, |X (ψ k) ω| ^ (q : ℝ) ∂μ (ψ k) ≤ M := by
      refine ⟨∫ x, x ^ q ∂ν + 1, ?_⟩
      have hev_n : ∀ᶠ n in atTop,
          Integrable (fun ω ↦ X n ω ^ q) (μ n) ∧ ∫ ω, X n ω ^ q ∂μ n < ∫ x, x ^ q ∂ν + 1 :=
        (hint q).and ((hmom q).eventually (Iio_mem_nhds (lt_add_one _)))
      filter_upwards [hψ_mono.tendsto_atTop.eventually hev_n] with k ⟨hk_int, hk_lt⟩
      have habs (ω : Ω (ψ k)) : |X (ψ k) ω| ^ (q : ℝ) = X (ψ k) ω ^ q := by
        rw [Real.rpow_natCast, show q = 2 * (m + 1) from rfl, pow_mul, sq_abs, ← pow_mul]
      simp_rw [habs]
      exact ⟨hk_int, hk_lt.le⟩
    obtain ⟨hρ_int, hlim_sub⟩ :=
      tendsto_integral_pow_of_tendstoInDistribution hmq hdist_sub hLq
    exact ⟨hρ_int, tendsto_nhds_unique hlim_sub ((hmom m).comp hψ_mono.tendsto_atTop)⟩
  have hρ_exp : Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) (ρ : Measure ℝ) :=
    integrable_exp_abs_of_forall_even_integral_eq ha hνa
      (fun m ↦ (hρ_mom m).1) hν_int (fun m ↦ (hρ_mom m).2)
  exact TauCeti.Measure.ext_of_forall_integral_pow_eq_of_exists_integrable_exp
    ⟨a, ha, hρ_exp⟩ ⟨a, ha, hνa⟩ (fun m ↦ (hρ_mom m).2)

/-- Even moments of the standard normal distribution `N(0, 1)`:
`∫ x, x ^ (2 * k) ∂(gaussianReal 0 1) = (2 * k)! / (2 ^ k * k!)`. -/
theorem integral_pow_gaussianReal_zero_one_even (k : ℕ) :
    ∫ x, x ^ (2 * k) ∂(gaussianReal 0 1) =
      ((2 * k)! : ℝ) / ((2 : ℝ) ^ k * (k ! : ℝ)) := by
  have htau := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 k
  simp only [sub_zero, NNReal.coe_one, one_pow, one_mul] at htau
  rw [htau]
  have hfac : (2 * k)! = 2 ^ k * k ! * (2 * k - 1)‼ := by
    cases k with
    | zero => simp
    | succ m =>
      have h1 := Nat.factorial_eq_mul_doubleFactorial (2 * m + 1)
      have h2 := Nat.doubleFactorial_two_mul (m + 1)
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega] at h2 ⊢
      rw [show (2 * m + 1) + 1 - 1 = 2 * m + 1 by omega, h1, h2]
  have hden : (2 : ℝ) ^ k * (k ! : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hden]
  exact_mod_cast (mul_comm _ _).trans hfac.symm

/-- Odd moments of the standard normal distribution `N(0, 1)` vanish:
`∫ x, x ^ (2 * k + 1) ∂(gaussianReal 0 1) = 0`. -/
theorem integral_pow_gaussianReal_zero_one_odd (k : ℕ) :
    ∫ x, x ^ (2 * k + 1) ∂(gaussianReal 0 1) = 0 := by
  simpa only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal,
    sub_zero] using TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 k

private lemma integrable_exp_mul_abs_gaussianReal (c : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (c * |x|)) (gaussianReal 0 1) := by
  have hdom := (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) c).add
    (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-c))
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Pi.add_apply]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-c * x)]
  · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]; linarith [Real.exp_pos (c * x)]

/-- **Multivariate method of moments for the standard Gaussian product law**: if `X n : Ω n →
(Fin ℓ → ℝ)` are random vectors on varying probability spaces whose joint moments of every
multi-index `k : Fin ℓ → ℕ` are eventually finite and converge to those of `ℓ` independent
standard Gaussians, then `X n` converges in distribution to
`Measure.pi fun _ : Fin ℓ ↦ gaussianReal 0 1`. -/
theorem tendstoInDistribution_pi_gaussianReal_of_tendsto_joint_moments
    {ℓ : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : (n : ℕ) → Ω n → (Fin ℓ → ℝ)} (hX : ∀ n, AEMeasurable (X n) (μ n))
    (hint : ∀ k : Fin ℓ → ℕ, ∀ᶠ n in atTop,
      Integrable (fun ω ↦ ∏ i : Fin ℓ, X n ω i ^ k i) (μ n))
    (hmom : ∀ k : Fin ℓ → ℕ,
      Tendsto (fun n ↦ ∫ ω, (∏ i : Fin ℓ, X n ω i ^ k i) ∂μ n) atTop
        (𝓝 (∏ i : Fin ℓ, ∫ x, x ^ k i ∂(gaussianReal 0 1)))) :
    TendstoInDistribution X atTop id μ (Measure.pi fun _ : Fin ℓ ↦ gaussianReal 0 1) := by
  let γ : Measure (Fin ℓ → ℝ) := Measure.pi fun _ : Fin ℓ ↦ gaussianReal 0 1
  let e : (Fin ℓ → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin ℓ) := (EuclideanSpace.equiv (Fin ℓ) ℝ).symm
  have hproj (t : Fin ℓ → ℝ) :
      TendstoInDistribution (fun n ω ↦ ∑ i : Fin ℓ, t i * X n ω i) atTop
        (fun x : Fin ℓ → ℝ ↦ ∑ i : Fin ℓ, t i * x i) μ γ := by
    let lin : (Fin ℓ → ℝ) → ℝ := fun x ↦ ∑ i : Fin ℓ, t i * x i
    have hlin_cont : Continuous lin := by dsimp only [lin]; fun_prop
    have hlin_meas : Measurable lin := hlin_cont.measurable
    let ν : Measure ℝ := γ.map lin
    have _ : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff hlin_meas.aemeasurable).mpr inferInstance
    have hν_exp : ∃ a : ℝ, 0 < a ∧ Integrable (fun y : ℝ ↦ Real.exp (a * |y|)) ν := by
      refine ⟨1, zero_lt_one, ?_⟩
      rw [integrable_map_measure (by fun_prop) hlin_meas.aemeasurable]
      have hprod_int : Integrable (fun x : Fin ℓ → ℝ ↦ ∏ i : Fin ℓ, Real.exp (|t i| * |x i|)) γ :=
        Integrable.fintype_prod fun i ↦ integrable_exp_mul_abs_gaussianReal |t i|
      refine hprod_int.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      rw [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul,
        ← Real.exp_sum]
      refine Real.exp_le_exp.mpr ?_
      calc |∑ i : Fin ℓ, t i * x i|
        _ ≤ ∑ i : Fin ℓ, |t i * x i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin ℓ, |t i| * |x i| := Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    have hexpand (x : Fin ℓ → ℝ) (m : ℕ) :
        lin x ^ m = ∑ k ∈ Finset.piAntidiag Finset.univ m,
          ((Nat.multinomial Finset.univ k : ℝ) * ∏ i : Fin ℓ, t i ^ k i) *
            ∏ i : Fin ℓ, x i ^ k i := by
      dsimp only [lin]
      rw [Finset.sum_pow_eq_sum_piAntidiag]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib, mul_assoc]
    have hint_lin (m : ℕ) : ∀ᶠ n in atTop, Integrable (fun ω ↦ lin (X n ω) ^ m) (μ n) := by
      have hall := (Filter.eventually_all_finset
        (Finset.piAntidiag (Finset.univ : Finset (Fin ℓ)) m)).mpr fun k _ ↦ hint k
      filter_upwards [hall] with n hn
      simp_rw [hexpand (X n _)]
      exact integrable_finsetSum _ fun k hk ↦ (hn k hk).const_mul _
    have hmom_lin (m : ℕ) :
        Tendsto (fun n ↦ ∫ ω, lin (X n ω) ^ m ∂μ n) atTop (𝓝 (∫ y, y ^ m ∂ν)) := by
      have hν_eq : ∫ y, y ^ m ∂ν = ∑ k ∈ Finset.piAntidiag Finset.univ m,
          ((Nat.multinomial Finset.univ k : ℝ) * ∏ i : Fin ℓ, t i ^ k i) *
            ∏ i : Fin ℓ, ∫ x, x ^ k i ∂(gaussianReal 0 1) := by
        rw [integral_map hlin_meas.aemeasurable (by fun_prop)]
        simp_rw [hexpand]
        have hterm_int (k : Fin ℓ → ℕ) :
            Integrable (fun x : Fin ℓ → ℝ ↦
              ((Nat.multinomial Finset.univ k : ℝ) * ∏ i : Fin ℓ, t i ^ k i) *
                ∏ i : Fin ℓ, x i ^ k i) γ :=
          (Integrable.fintype_prod fun i ↦
            integrable_pow_of_exists_integrable_exp zero_lt_one
              (integrable_exp_mul_abs_gaussianReal 1) (k i)).const_mul _
        rw [integral_finsetSum _ fun k _ ↦ hterm_int k]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_const_mul,
          integral_fintype_prod_eq_prod (f := fun i (x : ℝ) ↦ x ^ k i)]
      rw [hν_eq]
      have hlim := tendsto_finsetSum (Finset.piAntidiag (Finset.univ : Finset (Fin ℓ)) m)
        fun k _ ↦ (hmom k).const_mul ((Nat.multinomial Finset.univ k : ℝ) * ∏ i : Fin ℓ, t i ^ k i)
      have hall := (Filter.eventually_all_finset
        (Finset.piAntidiag (Finset.univ : Finset (Fin ℓ)) m)).mpr fun k _ ↦ hint k
      refine hlim.congr' (hall.mono fun n hn ↦ ?_)
      dsimp only
      simp_rw [hexpand (X n _)]
      rw [integral_finsetSum _ fun k hk ↦ (hn k hk).const_mul _]
      exact (Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _).symm
    have hdist := tendstoInDistribution_of_forall_tendsto_integral_pow
      (fun n ↦ hlin_meas.comp_aemeasurable (hX n)) hν_exp hint_lin hmom_lin
    exact {
      forall_aemeasurable := hdist.forall_aemeasurable
      aemeasurable_limit := hlin_meas.aemeasurable
      tendsto := by
        have hlim : (ν.map id).toProbabilityMeasure = (γ.map lin).toProbabilityMeasure :=
          ProbabilityMeasure.toMeasure_injective (by simp [ν])
        have ht := hdist.tendsto
        change Tendsto (fun n ↦ ((μ n).map (lin ∘ X n)).toProbabilityMeasure) atTop
          (𝓝 (ν.map id).toProbabilityMeasure) at ht
        rw [hlim] at ht
        exact ht }
  have he_dist : TendstoInDistribution (fun n ω ↦ e (X n ω)) atTop e μ γ := by
    refine TendstoInDistribution.of_tendsto_charFun
      (fun n ↦ e.continuous.measurable.comp_aemeasurable (hX n))
      e.continuous.measurable.aemeasurable fun v ↦ ?_
    let t : Fin ℓ → ℝ := fun i ↦ v i
    have hinner (x : Fin ℓ → ℝ) : ⟪e x, v⟫ = ∑ i : Fin ℓ, t i * x i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, t, e]
      exact Finset.sum_congr rfl fun i _ ↦ rfl
    rw [charFun_map_eq_charFun_map_inner_one e.continuous.measurable.aemeasurable]
    have hlim_t := (hproj t).tendsto_charFun 1
    have hlim_eq : charFun (γ.map fun x ↦ ∑ i : Fin ℓ, t i * x i) 1 =
        charFun (γ.map fun x ↦ ⟪e x, v⟫) 1 := by
      have hfn : (fun x : Fin ℓ → ℝ ↦ ∑ i : Fin ℓ, t i * x i) = fun x ↦ ⟪e x, v⟫ :=
        funext fun x ↦ (hinner x).symm
      rw [hfn]
    rw [← hlim_eq]
    refine hlim_t.congr fun n ↦ ?_
    rw [show (fun ω ↦ e (X n ω)) = e ∘ X n from rfl,
      charFun_map_eq_charFun_map_inner_one (e.continuous.measurable.comp_aemeasurable (hX n))]
    have hfn : (fun ω ↦ ∑ i : Fin ℓ, t i * X n ω i) = fun ω ↦ ⟪(e ∘ X n) ω, v⟫ :=
      funext fun ω ↦ (hinner (X n ω)).symm
    rw [hfn]
  have hcomp := he_dist.continuous_comp e.symm.continuous
  exact hcomp.congr (fun n ↦ ae_of_all _ fun ω ↦ e.symm_apply_apply (X n ω))
    (ae_of_all _ fun x ↦ e.symm_apply_apply x)

/-! ### Poisson central-moment polynomials and Stirling expansion -/

/-- Expansion of `(x - λ) ^ k` in descending Pochhammer polynomials `(x)_{k - j}` with polynomial
coefficients `q j` in `λ` satisfying `natDegree (q j) ≤ j`. -/
theorem exists_poly_sub_pow_eq_sum_descPochhammer (k : ℕ) :
    ∃ q : Fin (k + 1) → Polynomial ℝ, (∀ j, (q j).natDegree ≤ j) ∧
      ∀ x lam : ℝ, (x - lam) ^ k =
        ∑ j : Fin (k + 1), (descPochhammer ℝ (k - j)).eval x * (q j).eval lam := by
  induction k with
  | zero =>
    refine ⟨fun _ ↦ 1, fun j ↦ by simp, fun x lam ↦ by simp⟩
  | succ k ih =>
    obtain ⟨q, hdeg, heq⟩ := ih
    let q' : Fin (k + 2) → Polynomial ℝ := fun j ↦
      (if hj : (j : ℕ) ≤ k then q ⟨j, Nat.lt_succ_of_le hj⟩ else 0) +
      (if hj : 0 < (j : ℕ) then
        (Polynomial.C ((k - ((j : ℕ) - 1) : ℕ) : ℝ) - Polynomial.X) *
          q ⟨(j : ℕ) - 1, by omega⟩
      else 0)
    refine ⟨q', fun j ↦ ?_, fun x lam ↦ ?_⟩
    · dsimp only [q']
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · split_ifs with hj
        · exact hdeg ⟨j, Nat.lt_succ_of_le hj⟩
        · simp
      · split_ifs with hj
        · refine (Polynomial.natDegree_mul_le).trans ?_
          have h1 : (Polynomial.C ((k - ((j : ℕ) - 1) : ℕ) : ℝ) - Polynomial.X).natDegree ≤ 1 :=
            (Polynomial.natDegree_sub_le _ _).trans (by simp)
          have h2 : (q ⟨(j : ℕ) - 1, by omega⟩).natDegree ≤ (j : ℕ) - 1 :=
            hdeg ⟨(j : ℕ) - 1, by omega⟩
          omega
        · simp
    · rw [pow_succ', heq x lam, Finset.mul_sum]
      have hstep (j : Fin (k + 1)) :
          (x - lam) * ((descPochhammer ℝ (k - j)).eval x * (q j).eval lam) =
            (descPochhammer ℝ (k + 1 - j)).eval x * (q j).eval lam +
            (descPochhammer ℝ (k - j)).eval x *
              ((((k - j : ℕ) : ℝ) - lam) * (q j).eval lam) := by
        have hsub : k + 1 - (j : ℕ) = (k - (j : ℕ)) + 1 := by omega
        rw [hsub, descPochhammer_succ_right, Polynomial.eval_mul,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast]
        ring
      simp_rw [hstep, Finset.sum_add_distrib]
      have hsum1 : ∑ j : Fin (k + 1),
            (descPochhammer ℝ (k + 1 - j)).eval x * (q j).eval lam =
          ∑ j : Fin (k + 2), (descPochhammer ℝ (k + 1 - j)).eval x *
            (if hj : (j : ℕ) ≤ k then q ⟨j, Nat.lt_succ_of_le hj⟩ else 0).eval lam := by
        symm
        rw [Fin.sum_univ_castSucc]
        have hlast : (if hj : (Fin.last (k + 1) : ℕ) ≤ k then
            q ⟨Fin.last (k + 1), Nat.lt_succ_of_le hj⟩ else 0) = 0 := by simp
        rw [hlast, Polynomial.eval_zero, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : (j : ℕ) ≤ k := Nat.le_of_lt_succ j.isLt
        simp only [Fin.val_castSucc, hj, ↓reduceDIte, Fin.eta]
      have hsum2 : ∑ j : Fin (k + 1),
            (descPochhammer ℝ (k - j)).eval x *
              ((((k - j : ℕ) : ℝ) - lam) * (q j).eval lam) =
          ∑ j : Fin (k + 2), (descPochhammer ℝ (k + 1 - j)).eval x *
            (if hj : 0 < (j : ℕ) then
              (Polynomial.C ((k - ((j : ℕ) - 1) : ℕ) : ℝ) - Polynomial.X) *
                q ⟨(j : ℕ) - 1, by omega⟩
            else 0).eval lam := by
        symm
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, Polynomial.eval_zero, mul_zero,
          zero_add]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta,
          Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
          show k + 1 - ((j : ℕ) + 1) = k - (j : ℕ) by omega]
      rw [hsum1, hsum2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [q']
      rw [Polynomial.eval_add, mul_add]

/-- The `k`-th central moment `E[(Λ - λ) ^ k]` of `Λ ∼ poissonMeasure lam`. -/
noncomputable def poissonCentralMoment (k : ℕ) (lam : ℝ≥0) : ℝ :=
  ∫ x : ℕ, ((x : ℝ) - (lam : ℝ)) ^ k ∂poissonMeasure lam

/-- Unfolding identity for `poissonCentralMoment`. -/
theorem poissonCentralMoment_def (k : ℕ) (lam : ℝ≥0) :
    poissonCentralMoment k lam = ∫ x : ℕ, ((x : ℝ) - (lam : ℝ)) ^ k ∂poissonMeasure lam := rfl

@[simp]
theorem poissonCentralMoment_zero (lam : ℝ≥0) : poissonCentralMoment 0 lam = 1 := by
  simp [poissonCentralMoment_def]

private lemma integrable_sub_pow_poissonMeasure (lam : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℕ ↦ ((x : ℝ) - (lam : ℝ)) ^ k) (poissonMeasure lam) := by
  have hpow (m : ℕ) : Integrable (fun x : ℕ ↦ (x : ℝ) ^ m) (poissonMeasure lam) := by
    simpa only [Real.rpow_natCast] using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure lam (Nat.cast_nonneg m)
  have hexp (x : ℕ) : ((x : ℝ) - (lam : ℝ)) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-(lam : ℝ)) ^ (k - j)) * (x : ℝ) ^ j := by
    rw [sub_eq_add_neg, add_pow]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hexp]
  exact integrable_finsetSum _ fun j _ ↦ (hpow j).const_mul _

private lemma integrable_natCast_mul_sub_pow_poissonMeasure (lam : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℕ ↦ (x : ℝ) * ((x : ℝ) - (lam : ℝ)) ^ k) (poissonMeasure lam) := by
  have hsplit (x : ℕ) : (x : ℝ) * ((x : ℝ) - (lam : ℝ)) ^ k =
      ((x : ℝ) - (lam : ℝ)) ^ (k + 1) + (lam : ℝ) * ((x : ℝ) - (lam : ℝ)) ^ k := by
    rw [pow_succ]; ring
  simp_rw [hsplit]
  exact (integrable_sub_pow_poissonMeasure lam (k + 1)).add
    ((integrable_sub_pow_poissonMeasure lam k).const_mul _)

private lemma integral_natCast_mul_poissonMeasure_eq {lam : ℝ≥0} {f : ℕ → ℝ}
    (hf1 : Integrable (fun n : ℕ ↦ (n : ℝ) * f n) (poissonMeasure lam)) :
    ∫ n : ℕ, (n : ℝ) * f n ∂poissonMeasure lam =
      (lam : ℝ) * ∫ n : ℕ, f (n + 1) ∂poissonMeasure lam := by
  have hsum1 : Summable (fun n : ℕ ↦
      Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / (n ! : ℝ) * ((n : ℝ) * f n)) := by
    simpa only [smul_eq_mul] using (hasSum_integral_poissonMeasure hf1).summable
  rw [integral_poissonMeasure, integral_poissonMeasure]
  simp only [smul_eq_mul]
  rw [hsum1.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hnf : (n ! : ℝ) ≠ 0 := by positivity
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
  field_simp [hn1, hnf]

/-- **Stein central-moment recurrence** for the Poisson distribution:
`μ_{m + 1}(λ) = λ ∑_{j = 0}^{m - 1} C(m, j) μ_j(λ)`. -/
theorem poissonCentralMoment_succ (m : ℕ) (lam : ℝ≥0) :
    poissonCentralMoment (m + 1) lam =
      (lam : ℝ) * ∑ j ∈ Finset.range m, (m.choose j : ℝ) * poissonCentralMoment j lam := by
  have hsplit (x : ℕ) : ((x : ℝ) - (lam : ℝ)) ^ (m + 1) =
      (x : ℝ) * ((x : ℝ) - (lam : ℝ)) ^ m - (lam : ℝ) * ((x : ℝ) - (lam : ℝ)) ^ m := by
    rw [pow_succ]; ring
  have hshift (x : ℕ) : (((x + 1 : ℕ) : ℝ) - (lam : ℝ)) ^ m =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * ((x : ℝ) - (lam : ℝ)) ^ j := by
    rw [Nat.cast_add, Nat.cast_one,
      show (x : ℝ) + 1 - (lam : ℝ) = ((x : ℝ) - (lam : ℝ)) + 1 by ring, add_pow]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  rw [poissonCentralMoment_def]
  simp_rw [hsplit]
  rw [integral_sub (integrable_natCast_mul_sub_pow_poissonMeasure lam m)
      ((integrable_sub_pow_poissonMeasure lam m).const_mul _),
    integral_const_mul,
    integral_natCast_mul_poissonMeasure_eq
      (integrable_natCast_mul_sub_pow_poissonMeasure lam m),
    ← mul_sub]
  congr 1
  simp_rw [hshift]
  rw [integral_finsetSum _ fun j _ ↦ (integrable_sub_pow_poissonMeasure lam j).const_mul _,
    Finset.sum_range_succ, Nat.choose_self, Nat.cast_one]
  simp_rw [integral_const_mul]
  rw [one_mul, add_sub_cancel_right]
  rfl

@[simp]
theorem poissonCentralMoment_one (lam : ℝ≥0) : poissonCentralMoment 1 lam = 0 := by
  simp [poissonCentralMoment_succ 0 lam]

@[simp]
theorem poissonCentralMoment_two (lam : ℝ≥0) : poissonCentralMoment 2 lam = lam := by
  simp [poissonCentralMoment_succ 1 lam]

private noncomputable def poissonCentralMomentPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | m + 1 => Polynomial.X *
      ∑ j : Fin m, Polynomial.C (m.choose j : ℝ) * poissonCentralMomentPoly j

private lemma poissonCentralMoment_eq_eval_poly :
    ∀ (m : ℕ) (lam : ℝ≥0), poissonCentralMoment m lam = (poissonCentralMomentPoly m).eval (lam : ℝ)
  | 0, lam => by simp [poissonCentralMomentPoly]
  | m + 1, lam => by
    rw [poissonCentralMoment_succ, poissonCentralMomentPoly, Polynomial.eval_mul,
      Polynomial.eval_X, ← Polynomial.coe_evalRingHom, map_sum, ← Fin.sum_univ_eq_sum_range]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      poissonCentralMoment_eq_eval_poly j lam]

private lemma poissonCentralMomentPoly_degree_and_coeff (m : ℕ) :
    (poissonCentralMomentPoly m).natDegree ≤ m / 2 ∧
      (∀ k : ℕ, m = 2 * k →
        (poissonCentralMomentPoly m).coeff k =
          ((2 * k)! : ℝ) / ((2 : ℝ) ^ k * (k ! : ℝ))) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero =>
      refine ⟨by simp [poissonCentralMomentPoly], fun k hk ↦ ?_⟩
      obtain rfl : k = 0 := by omega
      simp [poissonCentralMomentPoly]
    | succ m =>
      have hdeg_term (j : Fin m) :
          (Polynomial.C (m.choose j : ℝ) * poissonCentralMomentPoly j).natDegree ≤ (m - 1) / 2 := by
        refine (Polynomial.natDegree_mul_le).trans ?_
        have hdj := (ih j.1 (Nat.lt_succ_of_lt j.2)).1
        have hdiv : (j : ℕ) / 2 ≤ (m - 1) / 2 := Nat.div_le_div_right (by omega)
        simp only [Polynomial.natDegree_C, zero_add]
        exact hdj.trans hdiv
      have hdeg_sum : (∑ j : Fin m,
            Polynomial.C (m.choose j : ℝ) * poissonCentralMomentPoly j).natDegree ≤ (m - 1) / 2 :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ hdeg_term j
      have hdeg_succ : (poissonCentralMomentPoly (m + 1)).natDegree ≤ (m + 1) / 2 := by
        rw [poissonCentralMomentPoly]
        cases m with
        | zero => simp
        | succ m' =>
          refine (Polynomial.natDegree_mul_le).trans ?_
          rw [Polynomial.natDegree_X]
          exact (Nat.add_le_add_left hdeg_sum 1).trans (by omega)
      refine ⟨hdeg_succ, fun k hk ↦ ?_⟩
      cases k with
      | zero => omega
      | succ k =>
        have hm_eq : m = 2 * k + 1 := by omega
        rw [poissonCentralMomentPoly, Polynomial.coeff_X_mul,
          show (∑ j : Fin m, Polynomial.C (m.choose j : ℝ) * poissonCentralMomentPoly j).coeff k =
            ∑ j : Fin m, (Polynomial.C (m.choose j : ℝ) * poissonCentralMomentPoly j).coeff k from
            map_sum (Polynomial.lcoeff ℝ k) _ _]
        let jlast : Fin m := ⟨2 * k, by omega⟩
        rw [Finset.sum_eq_single jlast]
        · rw [Polynomial.coeff_C_mul, show (jlast : ℕ) = 2 * k from rfl,
            (ih (2 * k) (by omega)).2 k rfl, hm_eq]
          have hch : ((2 * k + 1).choose (2 * k) : ℝ) = (2 * k + 1 : ℝ) := by
            rw [Nat.choose_succ_self_right]; push_cast; ring
          rw [hch]
          have hfac : ((2 * (k + 1))! : ℝ) =
              (2 * (k + 1) : ℝ) * (2 * k + 1 : ℝ) * ((2 * k)! : ℝ) := by
            rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
            push_cast; ring
          have hk1 : ((k + 1)! : ℝ) = (k + 1 : ℝ) * (k ! : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          rw [hfac, hk1, pow_succ]
          have hden1 : (2 : ℝ) ^ k ≠ 0 := by positivity
          have hden2 : (k ! : ℝ) ≠ 0 := by positivity
          have hden3 : (k + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hden1, hden2, hden3]
        · intro j _ hne
          rw [Polynomial.coeff_C_mul]
          have hj_lt : (j : ℕ) < 2 * k := by
            have := j.isLt
            have hne' : (j : ℕ) ≠ 2 * k := fun h ↦ hne (Fin.ext h)
            omega
          have hdj : (poissonCentralMomentPoly j).natDegree < k :=
            lt_of_le_of_lt (ih j.1 (Nat.lt_succ_of_lt j.2)).1 (by omega)
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdj, mul_zero]
        · intro h; exact absurd (Finset.mem_univ jlast) h

private lemma natDegree_sub_coeff_mul_X_pow_lt {p : Polynomial ℝ} {d : ℕ}
    (hdeg : p.natDegree ≤ d) (hd : 1 ≤ d) :
    (p - Polynomial.C (p.coeff d) * Polynomial.X ^ d).natDegree < d := by
  let r : Polynomial ℝ := p - Polynomial.C (p.coeff d) * Polynomial.X ^ d
  by_cases hr0 : r = 0
  · change r.natDegree < d
    rw [hr0, Polynomial.natDegree_zero]
    omega
  · refine lt_of_not_ge fun hge ↦ ?_
    have hlead := Polynomial.leadingCoeff_ne_zero.mpr hr0
    rw [Polynomial.leadingCoeff] at hlead
    have hzero : r.coeff r.natDegree = 0 := by
      dsimp only [r]
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow]
      rcases eq_or_lt_of_le hge with heq | hlt
      · rw [← heq, ite_eq_left rfl, sub_self]
      · rw [ite_eq_right hlt.ne',
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hlt), sub_zero]
    exact hlead hzero

/-- Polynomial structure of even Poisson central moments: for `k ≥ 1`,
`poissonCentralMoment (2 * k) lam = ((2 * k)! / (2 ^ k * k!)) * lam ^ k + p.eval lam`
for a polynomial `p` of degree `< k`. -/
theorem poissonCentralMoment_even_poly {k : ℕ} (hk : 1 ≤ k) :
    ∃ p : Polynomial ℝ, p.natDegree < k ∧
      ∀ lam : ℝ≥0, poissonCentralMoment (2 * k) lam =
        (((2 * k)! : ℝ) / ((2 : ℝ) ^ k * (k ! : ℝ))) * (lam : ℝ) ^ k + p.eval (lam : ℝ) := by
  let P : Polynomial ℝ := poissonCentralMomentPoly (2 * k)
  have hP := poissonCentralMomentPoly_degree_and_coeff (2 * k)
  have hdegP : P.natDegree ≤ k := by simpa [P] using hP.1
  have hcoeffP : P.coeff k = ((2 * k)! : ℝ) / ((2 : ℝ) ^ k * (k ! : ℝ)) := hP.2 k rfl
  refine ⟨P - Polynomial.C (P.coeff k) * Polynomial.X ^ k,
    natDegree_sub_coeff_mul_X_pow_lt hdegP hk, fun lam ↦ ?_⟩
  rw [poissonCentralMoment_eq_eval_poly (2 * k) lam, ← hcoeffP]
  simp [P]

/-- Polynomial structure of odd Poisson central moments: `poissonCentralMoment (2 * k + 1) lam` is
a polynomial in `lam` of degree `≤ k`. -/
theorem poissonCentralMoment_odd_poly (k : ℕ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ k ∧
      ∀ lam : ℝ≥0, poissonCentralMoment (2 * k + 1) lam = p.eval (lam : ℝ) := by
  refine ⟨poissonCentralMomentPoly (2 * k + 1), ?_, fun lam ↦
    poissonCentralMoment_eq_eval_poly (2 * k + 1) lam⟩
  have h := (poissonCentralMomentPoly_degree_and_coeff (2 * k + 1)).1
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rwa [hdiv] at h

private lemma tendsto_poly_eval_div_rpow_zero (p : Polynomial ℝ) {α : ℝ}
    (hα : (p.natDegree : ℝ) < α) :
    Tendsto (fun x : ℝ ↦ p.eval x / x ^ α) atTop (𝓝 0) := by
  have hsum : ∀ x : ℝ, p.eval x / x ^ α =
      ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (x ^ (i : ℝ) / x ^ α) := fun x ↦ by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.rpow_natCast]; ring
  simp_rw [hsum]
  rw [show (0 : ℝ) = ∑ _i ∈ Finset.range (p.natDegree + 1), (0 : ℝ) by simp]
  refine tendsto_finsetSum _ fun i hi ↦ ?_
  have hi_le : (i : ℝ) ≤ (p.natDegree : ℝ) :=
    Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hpos : 0 < α - (i : ℝ) := by linarith
  have hpow : Tendsto (fun x : ℝ ↦ x ^ (i : ℝ) / x ^ α) atTop (𝓝 0) := by
    refine (tendsto_rpow_neg_atTop hpos).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [neg_sub, ← Real.rpow_sub hx]
  simpa only [mul_zero] using hpow.const_mul (p.coeff i)

/-- **Univariate Poisson central-moment CLT**: for every `k : ℕ`,
`poissonCentralMoment k lam / (lam : ℝ) ^ ((k : ℝ) / 2)` converges as `lam → ∞` to the `k`-th
moment of the standard Gaussian `gaussianReal 0 1`. -/
theorem tendsto_poissonCentralMoment_div_rpow (k : ℕ) :
    Tendsto (fun lam : ℝ≥0 ↦ poissonCentralMoment k lam / (lam : ℝ) ^ ((k : ℝ) / 2))
      atTop (𝓝 (∫ x, x ^ k ∂(gaussianReal 0 1))) := by
  have hcoe : Tendsto (fun lam : ℝ≥0 ↦ (lam : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨⟨max b 0, le_max_right _ _⟩, fun lam hlam ↦
      (le_max_left b 0).trans (NNReal.coe_le_coe.mpr hlam)⟩
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul]
    cases m with
    | zero => simp
    | succ m =>
      obtain ⟨p, hp_deg, hp_eq⟩ := poissonCentralMoment_even_poly (k := m + 1) (by omega)
      rw [integral_pow_gaussianReal_zero_one_even (m + 1)]
      let c : ℝ := ((2 * (m + 1))! : ℝ) / ((2 : ℝ) ^ (m + 1) * ((m + 1)! : ℝ))
      have hrem : Tendsto (fun lam : ℝ≥0 ↦ p.eval (lam : ℝ) / (lam : ℝ) ^ ((m + 1 : ℕ) : ℝ))
          atTop (𝓝 0) :=
        (tendsto_poly_eval_div_rpow_zero p (by exact_mod_cast hp_deg)).comp hcoe
      have hlim : Tendsto (fun lam : ℝ≥0 ↦ c + p.eval (lam : ℝ) / (lam : ℝ) ^ ((m + 1 : ℕ) : ℝ))
          atTop (𝓝 c) := by
        simpa only [add_zero] using tendsto_const_nhds.add hrem
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with lam hlam
      have hpos : (0 : ℝ) < (lam : ℝ) := NNReal.coe_pos.mpr hlam
      have hexp : ((2 * (m + 1) : ℕ) : ℝ) / 2 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hp_eq lam, hexp, Real.rpow_natCast, add_div,
        mul_div_cancel_right₀ _ (pow_ne_zero _ hpos.ne')]
  · obtain ⟨p, hp_deg, hp_eq⟩ := poissonCentralMoment_odd_poly m
    rw [integral_pow_gaussianReal_zero_one_odd m]
    have hlt : (p.natDegree : ℝ) < ((2 * m + 1 : ℕ) : ℝ) / 2 := by
      have h1 : (p.natDegree : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hp_deg
      push_cast; linarith
    have hlim := (tendsto_poly_eval_div_rpow_zero p hlt).comp hcoe
    exact hlim.congr fun lam ↦ by dsimp only [Function.comp_def]; rw [hp_eq lam]

private lemma poissonCentralMoment_eq_sum_poly_mul_pow (k : ℕ)
    {q : Fin (k + 1) → Polynomial ℝ}
    (hq : ∀ x lam : ℝ, (x - lam) ^ k =
      ∑ j : Fin (k + 1), (descPochhammer ℝ (k - j)).eval x * (q j).eval lam)
    (lam : ℝ≥0) :
    poissonCentralMoment k lam =
      ∑ j : Fin (k + 1), (q j).eval (lam : ℝ) * (lam : ℝ) ^ (k - (j : ℕ)) := by
  rw [poissonCentralMoment_def]
  have hpt (x : ℕ) : ((x : ℝ) - (lam : ℝ)) ^ k =
      ∑ j : Fin (k + 1), (q j).eval (lam : ℝ) * (descPochhammer ℝ (k - j)).eval (x : ℝ) := by
    rw [hq (x : ℝ) (lam : ℝ)]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hdesc_int (r : ℕ) :
      Integrable (fun x : ℕ ↦ (descPochhammer ℝ r).eval (x : ℝ)) (poissonMeasure lam) := by
    have h := (TauCeti.Probability.integrable_descFactorial_mixedPoissonMeasure_iff
      (ρ := Measure.dirac lam) r).mpr (integrable_dirac (by simp))
    simp only [TauCeti.Probability.mixedPoissonMeasure_dirac] at h
    exact h.congr (ae_of_all _ fun x ↦ (descPochhammer_eval_eq_descFactorial ℝ x r).symm)
  have hdesc_val (r : ℕ) :
      ∫ x : ℕ, (descPochhammer ℝ r).eval (x : ℝ) ∂poissonMeasure lam =
        (lam : ℝ) ^ r := by
    have h := TauCeti.Probability.integral_descFactorial_mixedPoissonMeasure (Measure.dirac lam) r
    simp only [TauCeti.Probability.mixedPoissonMeasure_dirac, integral_dirac] at h
    rw [← h]
    exact integral_congr_ae (ae_of_all _ fun x ↦ descPochhammer_eval_eq_descFactorial ℝ x r)
  simp_rw [hpt]
  rw [integral_finsetSum (Finset.univ : Finset (Fin (k + 1)))
    fun j _ ↦ (hdesc_int (k - (j : ℕ))).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, hdesc_val]

private lemma tendsto_poly_eval_div_pow_nat (p : Polynomial ℝ) {d : ℕ} (hd : p.natDegree ≤ d) :
    Tendsto (fun x : ℝ ↦ p.eval x / x ^ d) atTop (𝓝 (p.coeff d)) := by
  cases d with
  | zero =>
    have hp0 : p = Polynomial.C (p.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hd)
    refine tendsto_const_nhds.congr fun x ↦ ?_
    rw [pow_zero, div_one]
    conv_rhs => rw [hp0]
    simp
  | succ d =>
    let r : Polynomial ℝ := p - Polynomial.C (p.coeff (d + 1)) * Polynomial.X ^ (d + 1)
    have hr_lt : (r.natDegree : ℝ) < ((d + 1 : ℕ) : ℝ) :=
      Nat.cast_lt.mpr (natDegree_sub_coeff_mul_X_pow_lt hd (Nat.succ_pos d))
    have hlim : Tendsto (fun x : ℝ ↦ p.coeff (d + 1) + r.eval x / x ^ ((d + 1 : ℕ) : ℝ))
        atTop (𝓝 (p.coeff (d + 1))) := by
      simpa only [add_zero] using tendsto_const_nhds.add (tendsto_poly_eval_div_rpow_zero r hr_lt)
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.rpow_natCast]
    have hpeq : p.eval x = p.coeff (d + 1) * x ^ (d + 1) + r.eval x := by dsimp only [r]; simp
    rw [hpeq, add_div, mul_div_cancel_right₀ _ (pow_ne_zero _ hx.ne')]

/-! ### Multivariate Poisson-to-Gaussian factorial-moment CLT -/

/-- **Multivariate Poisson-to-Gaussian CLT (convergence of all joint moments)**: if
`lam : Fin ℓ → ℕ → ℝ` satisfies `lam i n → ∞` for each `i` and the joint falling-factorial
moments of `Q n : Ω n → (Fin ℓ → ℝ)` satisfy
`∫ ω, ∏ i, (descPochhammer ℝ (k i)).eval (Q n ω i) ∂μ n = (∏ i, (lam i n) ^ k i) * (1 + ε k n)`
with `(∏ i, (lam i n) ^ ((k i : ℝ) / 2)) * |ε j n| → 0` for all `j ≤ k`, then for every
multi-index `k : Fin ℓ → ℕ`, the standardized coordinates
`Z n ω i := (Q n ω i - lam i n) / √(lam i n)` have eventually integrable `k`-th joint moment
converging to `∏ i, ∫ x, x ^ k i ∂(gaussianReal 0 1)`. -/
theorem tendsto_joint_moments_of_tendsto_joint_factorialMoment
    {ℓ : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)}
    {lam : Fin ℓ → ℕ → ℝ} (hlam : ∀ i : Fin ℓ, Tendsto (lam i) atTop atTop)
    {Q : (n : ℕ) → Ω n → (Fin ℓ → ℝ)}
    {ε : (Fin ℓ → ℕ) → ℕ → ℝ}
    (hint : ∀ k : Fin ℓ → ℕ, ∀ᶠ n in atTop,
      Integrable (fun ω ↦ ∏ i : Fin ℓ, (descPochhammer ℝ (k i)).eval (Q n ω i)) (μ n))
    (hfac : ∀ k : Fin ℓ → ℕ, ∀ᶠ n in atTop,
      ∫ ω, (∏ i : Fin ℓ, (descPochhammer ℝ (k i)).eval (Q n ω i)) ∂μ n =
        (∏ i : Fin ℓ, (lam i n) ^ k i) * (1 + ε k n))
    (hε : ∀ k : Fin ℓ → ℕ, ∀ j ≤ k,
      Tendsto (fun n ↦ (∏ i : Fin ℓ, (lam i n) ^ ((k i : ℝ) / 2)) * |ε j n|) atTop (𝓝 0))
    (k : Fin ℓ → ℕ) :
    (∀ᶠ n in atTop,
      Integrable (fun ω ↦ ∏ i : Fin ℓ, ((Q n ω i - lam i n) / Real.sqrt (lam i n)) ^ k i)
        (μ n)) ∧
    Tendsto (fun n ↦ ∫ ω,
        (∏ i : Fin ℓ, ((Q n ω i - lam i n) / Real.sqrt (lam i n)) ^ k i) ∂μ n)
      atTop (𝓝 (∏ i : Fin ℓ, ∫ x, x ^ k i ∂(gaussianReal 0 1))) := by
  choose q hq_deg hq_eq using fun i : Fin ℓ ↦ exists_poly_sub_pow_eq_sum_descPochhammer (k i)
  let J := (i : Fin ℓ) → Fin (k i + 1)
  let idx (j : J) : Fin ℓ → ℕ := fun i ↦ k i - (j i : ℕ)
  have hexp (n : ℕ) (ω : Ω n) :
      ∏ i : Fin ℓ, (Q n ω i - lam i n) ^ k i =
        ∑ j : J, (∏ i : Fin ℓ, (q i (j i)).eval (lam i n)) *
          ∏ i : Fin ℓ, (descPochhammer ℝ (idx j i)).eval (Q n ω i) := by
    have hprod : ∏ i : Fin ℓ, (Q n ω i - lam i n) ^ k i =
        ∏ i : Fin ℓ, ∑ r : Fin (k i + 1),
          (q i r).eval (lam i n) * (descPochhammer ℝ (k i - r)).eval (Q n ω i) :=
      Finset.prod_congr rfl fun i _ ↦ by
        rw [hq_eq i (Q n ω i) (lam i n)]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hprod, Fintype.prod_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.prod_mul_distrib
  have hall_int : ∀ᶠ n in atTop, ∀ j : J,
      Integrable (fun ω ↦ ∏ i : Fin ℓ, (descPochhammer ℝ (idx j i)).eval (Q n ω i)) (μ n) :=
    eventually_all.mpr fun j ↦ hint (idx j)
  have hall_fac : ∀ᶠ n in atTop, ∀ j : J,
      ∫ ω, (∏ i : Fin ℓ, (descPochhammer ℝ (idx j i)).eval (Q n ω i)) ∂μ n =
        (∏ i : Fin ℓ, (lam i n) ^ idx j i) * (1 + ε (idx j) n) :=
    eventually_all.mpr fun j ↦ hfac (idx j)
  have hall_pos : ∀ᶠ n in atTop, ∀ i : Fin ℓ, 0 < lam i n :=
    eventually_all.mpr fun i ↦ (hlam i).eventually (eventually_gt_atTop 0)
  have hZ_eq (n : ℕ) (ω : Ω n) :
      ∏ i : Fin ℓ, ((Q n ω i - lam i n) / Real.sqrt (lam i n)) ^ k i =
        (∏ i : Fin ℓ, Real.sqrt (lam i n) ^ k i)⁻¹ *
          ∏ i : Fin ℓ, (Q n ω i - lam i n) ^ k i := by
    simp_rw [div_pow, Finset.prod_div_distrib, div_eq_inv_mul]
  refine ⟨hall_int.mono fun n hn ↦ ?_, ?_⟩
  · simp_rw [hZ_eq n, hexp n]
    exact (integrable_finsetSum _ fun j _ ↦ (hn j).const_mul _).const_mul _
  · let lamNN (i : Fin ℓ) (n : ℕ) : ℝ≥0 := ⟨max (lam i n) 0, le_max_right _ _⟩
    have hlamNN (i : Fin ℓ) : Tendsto (lamNN i) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ by
        obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp (hlam i) (b : ℝ)
        exact ⟨N, fun n hn ↦ NNReal.coe_le_coe.mp ((hN n hn).trans (le_max_left _ _))⟩
    have hmain : Tendsto (fun n ↦
        ∏ i : Fin ℓ, poissonCentralMoment (k i) (lamNN i n) /
          (lamNN i n : ℝ) ^ ((k i : ℝ) / 2))
        atTop (𝓝 (∏ i : Fin ℓ, ∫ x, x ^ k i ∂(gaussianReal 0 1))) :=
      tendsto_finsetProd Finset.univ fun i _ ↦
        (tendsto_poissonCentralMoment_div_rpow (k i)).comp (hlamNN i)
    have herr_term (j : J) :
        Tendsto (fun n ↦
          ((∏ i : Fin ℓ, (q i (j i)).eval (lam i n) * (lam i n) ^ idx j i) /
            (∏ i : Fin ℓ, Real.sqrt (lam i n) ^ k i)) * ε (idx j) n)
          atTop (𝓝 0) := by
      have hcoeff : Tendsto (fun n ↦
          ∏ i : Fin ℓ, (q i (j i)).eval (lam i n) / (lam i n) ^ (j i : ℕ))
          atTop (𝓝 (∏ i : Fin ℓ, (q i (j i)).coeff (j i : ℕ))) :=
        tendsto_finsetProd Finset.univ fun i _ ↦
          (tendsto_poly_eval_div_pow_nat (q i (j i)) (hq_deg i (j i))).comp (hlam i)
      have hε_zero : Tendsto (fun n ↦
          (∏ i : Fin ℓ, (lam i n) ^ ((k i : ℝ) / 2)) * ε (idx j) n) atTop (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun n ↦
            (∏ i : Fin ℓ, (lam i n) ^ ((k i : ℝ) / 2)) * |ε (idx j) n|) ?_
          (hε k (idx j) fun i ↦ Nat.sub_le (k i) (j i : ℕ))
        filter_upwards [hall_pos] with n hn
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
          (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hn i).le _)]
      have hmul := hcoeff.mul hε_zero
      rw [mul_zero] at hmul
      refine hmul.congr' (hall_pos.mono fun n hn ↦ ?_)
      dsimp only
      rw [← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi_pos : 0 < lam i n := hn i
      have hsqrt : Real.sqrt (lam i n) ^ k i = (lam i n) ^ ((k i : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hi_pos.le]
        congr 1; ring
      have hpow_split : (lam i n) ^ idx j i * (lam i n) ^ (j i : ℕ) =
          (lam i n) ^ ((k i : ℝ) / 2) * (lam i n) ^ ((k i : ℝ) / 2) := by
        rw [← pow_add, show idx j i + (j i : ℕ) = k i by dsimp only [idx]; omega,
          ← Real.rpow_add hi_pos, add_halves, Real.rpow_natCast]
      rw [hsqrt]
      have hd1 : (lam i n) ^ (j i : ℕ) ≠ 0 := pow_ne_zero _ hi_pos.ne'
      have hd2 : (lam i n) ^ ((k i : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hi_pos _).ne'
      field_simp [hd1, hd2]
      linear_combination (q i (j i)).eval (lam i n) * hpow_split.symm
    have htotal : Tendsto (fun n ↦
        (∏ i : Fin ℓ, poissonCentralMoment (k i) (lamNN i n) /
            (lamNN i n : ℝ) ^ ((k i : ℝ) / 2)) +
          ∑ j : J, ((∏ i : Fin ℓ, (q i (j i)).eval (lam i n) * (lam i n) ^ idx j i) /
            (∏ i : Fin ℓ, Real.sqrt (lam i n) ^ k i)) * ε (idx j) n)
        atTop (𝓝 (∏ i : Fin ℓ, ∫ x, x ^ k i ∂(gaussianReal 0 1))) := by
      have hsum_err := tendsto_finsetSum Finset.univ fun j _ ↦ herr_term j
      simpa only [Finset.sum_const_zero, add_zero] using hmain.add hsum_err
    refine htotal.congr' ?_
    filter_upwards [hall_int, hall_fac, hall_pos] with n hn_int hn_fac hn_pos
    simp_rw [hZ_eq n, hexp n]
    rw [integral_const_mul,
      integral_finsetSum _ fun j _ ↦ (hn_int j).const_mul _]
    have hsum_eval : ∑ j : J, ∫ ω, ((∏ i : Fin ℓ, (q i (j i)).eval (lam i n)) *
          ∏ i : Fin ℓ, (descPochhammer ℝ (idx j i)).eval (Q n ω i)) ∂μ n =
        (∑ j : J, ∏ i : Fin ℓ, (q i (j i)).eval (lam i n) * (lam i n) ^ idx j i) +
        (∑ j : J, (∏ i : Fin ℓ, (q i (j i)).eval (lam i n) * (lam i n) ^ idx j i) *
          ε (idx j) n) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, hn_fac j, ← mul_assoc, ← Finset.prod_mul_distrib]
      ring
    rw [hsum_eval, mul_add]
    have hmain_eq : (∏ i : Fin ℓ, Real.sqrt (lam i n) ^ k i)⁻¹ *
          (∑ j : J, ∏ i : Fin ℓ, (q i (j i)).eval (lam i n) * (lam i n) ^ idx j i) =
        ∏ i : Fin ℓ, poissonCentralMoment (k i) (lamNN i n) /
          (lamNN i n : ℝ) ^ ((k i : ℝ) / 2) := by
      have hprod_sum : (∑ j : J, ∏ i : Fin ℓ, (q i (j i)).eval (lam i n) * (lam i n) ^ idx j i) =
          ∏ i : Fin ℓ, ∑ r : Fin (k i + 1),
            (q i r).eval (lam i n) * (lam i n) ^ (k i - (r : ℕ)) :=
        (Fintype.prod_sum fun i (r : Fin (k i + 1)) ↦
          (q i r).eval (lam i n) * (lam i n) ^ (k i - (r : ℕ))).symm
      rw [hprod_sum, inv_mul_eq_div, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hcoe_eq : (lamNN i n : ℝ) = lam i n := max_eq_left (hn_pos i).le
      have hsqrt : Real.sqrt (lam i n) ^ k i = (lamNN i n : ℝ) ^ ((k i : ℝ) / 2) := by
        rw [hcoe_eq, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (hn_pos i).le]
        congr 1; ring
      rw [hsqrt, poissonCentralMoment_eq_sum_poly_mul_pow (k i) (hq_eq i) (lamNN i n), hcoe_eq]
    rw [hmain_eq]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [div_eq_inv_mul, mul_assoc]

/-- **Multivariate Poisson-to-Gaussian factorial-moment CLT**: under the hypotheses of
`tendsto_joint_moments_of_tendsto_joint_factorialMoment` together with `AEMeasurable (Q n) (μ n)`,
the standardized random vectors `fun ω i ↦ (Q n ω i - lam i n) / √(lam i n)` converge in
distribution to `Measure.pi fun _ : Fin ℓ ↦ gaussianReal 0 1`. -/
theorem tendstoInDistribution_pi_gaussianReal_of_tendsto_joint_factorialMoment
    {ℓ : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {lam : Fin ℓ → ℕ → ℝ} (hlam : ∀ i : Fin ℓ, Tendsto (lam i) atTop atTop)
    {Q : (n : ℕ) → Ω n → (Fin ℓ → ℝ)} (hQ : ∀ n, AEMeasurable (Q n) (μ n))
    {ε : (Fin ℓ → ℕ) → ℕ → ℝ}
    (hint : ∀ k : Fin ℓ → ℕ, ∀ᶠ n in atTop,
      Integrable (fun ω ↦ ∏ i : Fin ℓ, (descPochhammer ℝ (k i)).eval (Q n ω i)) (μ n))
    (hfac : ∀ k : Fin ℓ → ℕ, ∀ᶠ n in atTop,
      ∫ ω, (∏ i : Fin ℓ, (descPochhammer ℝ (k i)).eval (Q n ω i)) ∂μ n =
        (∏ i : Fin ℓ, (lam i n) ^ k i) * (1 + ε k n))
    (hε : ∀ k : Fin ℓ → ℕ, ∀ j ≤ k,
      Tendsto (fun n ↦ (∏ i : Fin ℓ, (lam i n) ^ ((k i : ℝ) / 2)) * |ε j n|) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω i ↦ (Q n ω i - lam i n) / Real.sqrt (lam i n)) atTop id μ
      (Measure.pi fun _ : Fin ℓ ↦ gaussianReal 0 1) := by
  have hZ_meas (n : ℕ) :
      AEMeasurable (fun ω i ↦ (Q n ω i - lam i n) / Real.sqrt (lam i n)) (μ n) := by
    have hcont : Continuous (fun x : Fin ℓ → ℝ ↦ fun i ↦ (x i - lam i n) / Real.sqrt (lam i n)) :=
      continuous_pi fun i ↦ ((continuous_apply i).sub continuous_const).div_const _
    exact hcont.measurable.comp_aemeasurable (hQ n)
  have hmom := fun k ↦
    tendsto_joint_moments_of_tendsto_joint_factorialMoment hlam hint hfac hε k
  exact tendstoInDistribution_pi_gaussianReal_of_tendsto_joint_moments
    hZ_meas (fun k ↦ (hmom k).1) (fun k ↦ (hmom k).2)

/-! ### Multivariate independent-Poisson convergence in distribution -/

private lemma tendstoInDistribution_countable_discrete_of_forall_tendsto_singleton
    {ι α : Type*} [Countable α] [TopologicalSpace α] [DiscreteTopology α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [OpensMeasurableSpace α]
    {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)] {l : Filter ι}
    {μ : (n : ι) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Q : (n : ι) → Ω n → α} (hQ : ∀ n, AEMeasurable (Q n) (μ n))
    {ν : Measure α} [IsProbabilityMeasure ν]
    (hpmf : ∀ q : α, Tendsto (fun n ↦ (μ n).real {ω | Q n ω = q}) l (𝓝 (ν.real {q}))) :
    TendstoInDistribution Q l id μ ν := by
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hQ aemeasurable_id]
  intro f
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let M : ℝ := ‖f‖ + 1
  have hM : 0 < M := by positivity
  have hf_le (x : α) : |f x| ≤ M := by
    have h1 := BoundedContinuousFunction.norm_coe_le_norm f x
    rw [Real.norm_eq_abs] at h1
    linarith
  have hhas : HasSum (fun q : α ↦ ν.real {q}) 1 := by
    have h1 : ∑' q : α, ν {q} = 1 := by
      rw [← measure_iUnion (fun x y hxy ↦ Set.disjoint_singleton.mpr hxy)
        (fun _ ↦ measurableSet_singleton _), Set.iUnion_of_singleton, measure_univ]
    have hne : ∀ q : α, ν {q} ≠ ∞ := fun q ↦ measure_ne_top ν _
    have hsum := ENNReal.summable_toReal (by rw [h1]; exact ENNReal.one_ne_top)
    have htsum : ∑' q : α, ν.real {q} = 1 := by
      change ∑' q : α, (ν {q}).toReal = 1
      rw [← ENNReal.tsum_toReal_eq hne, h1, ENNReal.toReal_one]
    exact htsum ▸ hsum.hasSum
  obtain ⟨S, hS⟩ := ((Metric.tendsto_nhds.mp hhas) (δ / (4 * M)) (by positivity)).exists
  have hν_compl : ν.real (S : Set α)ᶜ < δ / (4 * M) := by
    have hadd := measureReal_add_measureReal_compl (μ := ν) (Finset.measurableSet S)
    rw [probReal_univ, ← sum_measureReal_singleton] at hadd
    rw [Real.dist_eq, abs_lt] at hS
    linarith
  have hsum_tend : Tendsto (fun n ↦ ∑ q ∈ S, (μ n).real {ω | Q n ω = q} * f q) l
      (𝓝 (∑ q ∈ S, ν.real {q} * f q)) :=
    tendsto_finsetSum S fun q _ ↦ (hpmf q).mul_const (f q)
  have hmass_tend : Tendsto (fun n ↦ ∑ q ∈ S, (μ n).real {ω | Q n ω = q}) l
      (𝓝 (∑ q ∈ S, ν.real {q})) :=
    tendsto_finsetSum S fun q _ ↦ hpmf q
  have hmass_gt : 1 - δ / (4 * M) < ∑ q ∈ S, ν.real {q} := by
    rw [Real.dist_eq, abs_lt] at hS; linarith
  filter_upwards [
    (Metric.tendsto_nhds.mp hsum_tend) (δ / 2) (by positivity),
    hmass_tend.eventually (Ioi_mem_nhds hmass_gt)] with n hn_sum hn_mass
  have hmap_real (s : Set α) (hs : MeasurableSet s) :
      ((μ n).map (Q n)).real s = (μ n).real (Q n ⁻¹' s) :=
    MeasureTheory.map_measureReal_apply_of_aemeasurable (hQ n) hs
  have hint_decomp (ρ : Measure α) [IsProbabilityMeasure ρ] :
      ∫ x, f x ∂ρ = (∑ q ∈ S, ρ.real {q} * f q) + ∫ x in (S : Set α)ᶜ, f x ∂ρ := by
    rw [← integral_add_compl (Finset.measurableSet S) (f.integrable ρ)]
    congr 1
    rw [setIntegral_finset S (f.integrable ρ).integrableOn]
    exact Finset.sum_congr rfl fun _ _ ↦ smul_eq_mul _ _
  have htail_le (ρ : Measure α) [IsProbabilityMeasure ρ] :
      |∫ x in (S : Set α)ᶜ, f x ∂ρ| ≤ M * ρ.real (S : Set α)ᶜ := by
    calc |∫ x in (S : Set α)ᶜ, f x ∂ρ|
      _ = ‖∫ x in (S : Set α)ᶜ, f x ∂ρ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in (S : Set α)ᶜ, ‖f x‖ ∂ρ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in (S : Set α)ᶜ, M ∂ρ :=
          integral_mono ((f.integrable ρ).integrableOn.norm) integrableOn_const fun x ↦ by
            rw [Real.norm_eq_abs]; exact hf_le x
      _ = M * ρ.real (S : Set α)ᶜ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hμ_int : ∫ ω, f (Q n ω) ∂μ n = ∫ x, f x ∂(μ n).map (Q n) :=
    (integral_map (hQ n) f.continuous.aestronglyMeasurable).symm
  have _ : IsProbabilityMeasure ((μ n).map (Q n)) :=
    (Measure.isProbabilityMeasure_map_iff (hQ n)).mpr inferInstance
  have hμ_compl : ((μ n).map (Q n)).real (S : Set α)ᶜ < δ / (4 * M) := by
    have hadd := measureReal_add_measureReal_compl (μ := (μ n).map (Q n)) (Finset.measurableSet S)
    rw [probReal_univ, ← sum_measureReal_singleton] at hadd
    have hS_eq : ∑ q ∈ S, ((μ n).map (Q n)).real {q} =
        ∑ q ∈ S, (μ n).real {ω | Q n ω = q} :=
      Finset.sum_congr rfl fun q _ ↦ by
        simpa only [Set.preimage_singleton] using hmap_real {q} (measurableSet_singleton q)
    linarith
  have hS_sum_eq : ∑ q ∈ S, ((μ n).map (Q n)).real {q} * f q =
      ∑ q ∈ S, (μ n).real {ω | Q n ω = q} * f q :=
    Finset.sum_congr rfl fun q _ ↦ by
      rw [hmap_real {q} (measurableSet_singleton q), Set.preimage_singleton]
  rw [hμ_int, hint_decomp ((μ n).map (Q n)), hS_sum_eq,
    show (∫ x, f (id x) ∂ν) = (∑ q ∈ S, ν.real {q} * f q) + ∫ x in (S : Set α)ᶜ, f x ∂ν by
      simpa only [id_eq] using hint_decomp ν]
  rw [Real.dist_eq] at hn_sum ⊢
  have h1 : |∫ x in (S : Set α)ᶜ, f x ∂(μ n).map (Q n)| < δ / 4 := by
    calc |∫ x in (S : Set α)ᶜ, f x ∂(μ n).map (Q n)|
      _ ≤ M * ((μ n).map (Q n)).real (S : Set α)ᶜ := htail_le ((μ n).map (Q n))
      _ < M * (δ / (4 * M)) := mul_lt_mul_of_pos_left hμ_compl hM
      _ = δ / 4 := by field_simp [hM.ne']
  have h2 : |∫ x in (S : Set α)ᶜ, f x ∂ν| < δ / 4 := by
    calc |∫ x in (S : Set α)ᶜ, f x ∂ν|
      _ ≤ M * ν.real (S : Set α)ᶜ := htail_le ν
      _ < M * (δ / (4 * M)) := mul_lt_mul_of_pos_left hν_compl hM
      _ = δ / 4 := by field_simp [hM.ne']
  have hsub_le : |(∫ x in (S : Set α)ᶜ, f x ∂(μ n).map (Q n)) - ∫ x in (S : Set α)ᶜ, f x ∂ν| ≤
      |∫ x in (S : Set α)ᶜ, f x ∂(μ n).map (Q n)| + |∫ x in (S : Set α)ᶜ, f x ∂ν| := by
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg])
  have htri : |((∑ q ∈ S, (μ n).real {ω | Q n ω = q} * f q) +
        ∫ x in (S : Set α)ᶜ, f x ∂(μ n).map (Q n)) -
      ((∑ q ∈ S, ν.real {q} * f q) + ∫ x in (S : Set α)ᶜ, f x ∂ν)| ≤
      |(∑ q ∈ S, (μ n).real {ω | Q n ω = q} * f q) - (∑ q ∈ S, ν.real {q} * f q)| +
      |∫ x in (S : Set α)ᶜ, f x ∂(μ n).map (Q n)| + |∫ x in (S : Set α)ᶜ, f x ∂ν| := by
    calc _ = |((∑ q ∈ S, (μ n).real {ω | Q n ω = q} * f q) - (∑ q ∈ S, ν.real {q} * f q)) +
            ((∫ x in (S : Set α)ᶜ, f x ∂(μ n).map (Q n)) - ∫ x in (S : Set α)ᶜ, f x ∂ν)| := by
          congr 1; ring
      _ ≤ |(∑ q ∈ S, (μ n).real {ω | Q n ω = q} * f q) - (∑ q ∈ S, ν.real {q} * f q)| +
            |(∫ x in (S : Set α)ᶜ, f x ∂(μ n).map (Q n)) - ∫ x in (S : Set α)ᶜ, f x ∂ν| :=
          abs_add_le _ _
      _ ≤ _ := by linarith
  linarith

/-- **Multivariate independent-Poisson convergence in distribution on `Fin ℓ → ℝ`**: if integer
random vectors `Q n : Ω n → (Fin ℓ → ℕ)` on varying probability spaces have joint falling-factorial
moments converging along any filter `l` to `∏ i, (lam i : ℝ) ^ r i`, then the real-cast vectors
`fun n ω i ↦ (Q n ω i : ℝ)` converge in distribution to the product law
`Measure.pi fun i : Fin ℓ ↦ (poissonMeasure (lam i)).map Nat.cast`. -/
theorem tendstoInDistribution_pi_poissonMeasure_of_tendsto_joint_factorialMoment
    {ι : Type*} {l : Filter ι} {ℓ : ℕ}
    {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ι) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Q : (n : ι) → Ω n → (Fin ℓ → ℕ)} (hQ : ∀ n, AEMeasurable (Q n) (μ n))
    {lam : Fin ℓ → ℝ≥0}
    (hint : ∀ r : Fin ℓ → ℕ, ∀ᶠ n in l,
      Integrable (fun ω ↦ ∏ i : Fin ℓ, (descPochhammer ℝ (r i)).eval (Q n ω i : ℝ)) (μ n))
    (hfac : ∀ r : Fin ℓ → ℕ,
      Tendsto (fun n ↦ ∫ ω,
          (∏ i : Fin ℓ, (descPochhammer ℝ (r i)).eval (Q n ω i : ℝ)) ∂μ n)
        l (𝓝 (∏ i : Fin ℓ, (lam i : ℝ) ^ r i))) :
    TendstoInDistribution (fun n ω i ↦ (Q n ω i : ℝ)) l id μ
      (Measure.pi fun i : Fin ℓ ↦ (poissonMeasure (lam i)).map Nat.cast) := by
  let ν : Measure (Fin ℓ → ℕ) := Measure.pi fun i : Fin ℓ ↦ poissonMeasure (lam i)
  have hQ_coord (n : ι) (i : Fin ℓ) : AEMeasurable (fun ω ↦ Q n ω i) (μ n) :=
    (measurable_pi_apply i).comp_aemeasurable (hQ n)
  have hpmf (q : Fin ℓ → ℕ) :
      Tendsto (fun n ↦ (μ n).real {ω | Q n ω = q}) l (𝓝 (ν.real {q})) := by
    have hset (n : ι) : {ω : Ω n | Q n ω = q} = {ω | ∀ i ∈ Finset.univ, Q n ω i = q i} := by
      ext ω; simp [funext_iff]
    have hν_eq : ν.real {q} = ∏ i : Fin ℓ, (poissonMeasure (lam i)).real {q i} := by
      have hsing : ({q} : Set (Fin ℓ → ℕ)) = Set.univ.pi fun i ↦ {q i} := by
        ext x; simp [funext_iff]
      rw [Measure.real, hsing, Measure.pi_pi, ENNReal.toReal_prod]
      rfl
    simp_rw [hset, hν_eq]
    exact tendsto_probReal_forall_eq_of_tendsto_joint_factorialMoment Finset.univ
      (fun n i _ ↦ hQ_coord n i) (fun r _ ↦ hint r) (fun r _ ↦ hfac r) q
  have hnat : TendstoInDistribution Q l id μ ν :=
    tendstoInDistribution_countable_discrete_of_forall_tendsto_singleton hQ hpmf
  let castPi : (Fin ℓ → ℕ) → (Fin ℓ → ℝ) := fun x i ↦ (x i : ℝ)
  have hcomp := hnat.continuous_comp (continuous_of_discreteTopology (f := castPi))
  have hpi_map : ν.map castPi = Measure.pi fun i : Fin ℓ ↦ (poissonMeasure (lam i)).map Nat.cast :=
    Measure.pi_map_pi (fun _ : Fin ℓ ↦ measurable_from_top.aemeasurable)
  exact {
    forall_aemeasurable := hcomp.forall_aemeasurable
    aemeasurable_limit := aemeasurable_id
    tendsto := by
      have hlim : (ν.map castPi).toProbabilityMeasure =
          ((Measure.pi fun i : Fin ℓ ↦ (poissonMeasure (lam i)).map Nat.cast).map id
            ).toProbabilityMeasure :=
        ProbabilityMeasure.toMeasure_injective (by simp [hpi_map])
      have ht := hcomp.tendsto
      change Tendsto (fun n ↦ ((μ n).map (castPi ∘ Q n)).toProbabilityMeasure) l
        (𝓝 (ν.map castPi).toProbabilityMeasure) at ht
      rw [hlim] at ht
      exact ht }

/-- **Falling-factorial moment characterization of Poisson laws**: a nonnegative integer-valued
random variable `Z : Ω → ℕ` on a probability space `(Ω, P)` has law `poissonMeasure lam` if and
only if, for every `r : ℕ`, the falling factorial `(descPochhammer ℝ r).eval (Z ω : ℝ)` is
`P`-integrable with expectation `(lam : ℝ) ^ r`. -/
theorem hasLaw_poissonMeasure_iff_forall_factorialMoment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℕ} (hZ : AEMeasurable Z P) (lam : ℝ≥0) :
    HasLaw Z (poissonMeasure lam) P ↔
      ∀ r : ℕ,
        Integrable (fun ω ↦ (descPochhammer ℝ r).eval (Z ω : ℝ)) P ∧
        ∫ ω, (descPochhammer ℝ r).eval (Z ω : ℝ) ∂P = (lam : ℝ) ^ r := by
  constructor
  · intro hLaw r
    have hf_eq (k : ℕ) : (descPochhammer ℝ r).eval (k : ℝ) = (k.descFactorial r : ℝ) :=
      descPochhammer_eval_eq_descFactorial ℝ k r
    have hf_int : Integrable (fun k : ℕ ↦ (descPochhammer ℝ r).eval (k : ℝ))
        (poissonMeasure lam) := by
      refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      simp_rw [hf_eq, Real.eNorm_eq_ofReal (Nat.cast_nonneg _)]
      rw [TauCeti.Probability.lintegral_ofReal_poissonMeasure (fun k ↦ Nat.cast_nonneg _) lam
        (TauCeti.Probability.hasSum_descFactorial_poissonMeasure lam r)]
      exact ENNReal.ofReal_lt_top
    have hf_integral :
        ∫ k : ℕ, (descPochhammer ℝ r).eval (k : ℝ) ∂poissonMeasure lam = (lam : ℝ) ^ r := by
      simp_rw [hf_eq]
      rw [integral_poissonMeasure]
      simp_rw [smul_eq_mul]
      exact (TauCeti.Probability.hasSum_descFactorial_poissonMeasure lam r).tsum_eq
    refine ⟨?_, ?_⟩
    · exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hZ).mp
        (hLaw.map_eq.symm ▸ hf_int)
    · rw [← integral_map (f := fun k : ℕ ↦ (descPochhammer ℝ r).eval (k : ℝ)) hZ
          Measurable.of_discrete.aestronglyMeasurable, hLaw.map_eq, hf_integral]
  · intro hfac
    refine ⟨hZ, Measure.ext_of_singleton fun q ↦ ?_⟩
    have hpmf : Tendsto (fun _ : ℕ ↦ P.real {ω | Z ω = q}) atTop
        (𝓝 ((poissonMeasure lam).real {q})) :=
      tendsto_probReal_eq_poissonMeasure_of_tendsto_factorialMoment
        (P := fun _ : ℕ ↦ P) (Z := fun _ ↦ Z) (fun _ ↦ hZ)
        (fun r ↦ Eventually.of_forall fun _ ↦ (hfac r).1)
        (fun r ↦ by
          simpa only [factorialMoment_def, (hfac r).2] using
            (tendsto_const_nhds (x := (lam : ℝ) ^ r) (f := (atTop : Filter ℕ))))
        q
    have hreal : P.real {ω | Z ω = q} = (poissonMeasure lam).real {q} :=
      tendsto_nhds_unique tendsto_const_nhds hpmf
    rw [Measure.map_apply_of_aemeasurable hZ (measurableSet_singleton q), Set.preimage_singleton,
      ← ENNReal.ofReal_toReal (measure_ne_top P _),
      ← ENNReal.ofReal_toReal (measure_ne_top (poissonMeasure lam) _)]
    exact congrArg ENNReal.ofReal hreal

/-! ### Non-vacuity witnesses -/

/-- **Non-vacuity witness for the multivariate Poisson-to-Gaussian CLT**: independent Poisson
variables with diverging rates `lam : Fin ℓ → ℕ → ℝ≥0` satisfy the exact factorial-moment
hypotheses with `ε = 0`, so their standardized vectors converge in all joint moments and in
distribution to `Measure.pi fun _ : Fin ℓ ↦ gaussianReal 0 1`. -/
theorem tendstoInDistribution_pi_gaussianReal_of_pi_poissonMeasure
    {ℓ : ℕ} (lam : Fin ℓ → ℕ → ℝ≥0)
    (hlam : ∀ i : Fin ℓ, Tendsto (fun n ↦ (lam i n : ℝ)) atTop atTop) :
    TendstoInDistribution
      (fun n (x : Fin ℓ → ℕ) i ↦ ((x i : ℝ) - (lam i n : ℝ)) / Real.sqrt (lam i n : ℝ))
      atTop id (fun n ↦ Measure.pi fun i : Fin ℓ ↦ poissonMeasure (lam i n))
      (Measure.pi fun _ : Fin ℓ ↦ gaussianReal 0 1) := by
  have hQ_meas : Measurable (fun (x : Fin ℓ → ℕ) i ↦ (x i : ℝ)) :=
    (continuous_of_discreteTopology (f := fun (x : Fin ℓ → ℕ) i ↦ (x i : ℝ))).measurable
  refine tendstoInDistribution_pi_gaussianReal_of_tendsto_joint_factorialMoment
    (Q := fun _ (x : Fin ℓ → ℕ) i ↦ (x i : ℝ)) (ε := fun _ _ ↦ 0)
    hlam (fun _ ↦ hQ_meas.aemeasurable) ?_ ?_ ?_
  · intro k
    refine Eventually.of_forall fun n ↦ ?_
    refine (TauCeti.Probability.integrable_prod_descFactorial_pi_poissonMeasure
      (fun i ↦ lam i n) k).congr (ae_of_all _ fun x ↦ ?_)
    exact Finset.prod_congr rfl fun i _ ↦
      (descPochhammer_eval_eq_descFactorial ℝ (x i) (k i)).symm
  · intro k
    refine Eventually.of_forall fun n ↦ ?_
    have hpt : (fun x : Fin ℓ → ℕ ↦
          ∏ i : Fin ℓ, (descPochhammer ℝ (k i)).eval (x i : ℝ)) =
        (fun x : Fin ℓ → ℕ ↦ ∏ i : Fin ℓ, ((x i).descFactorial (k i) : ℝ)) :=
      funext fun x ↦ Finset.prod_congr rfl fun i _ ↦
        descPochhammer_eval_eq_descFactorial ℝ (x i) (k i)
    rw [hpt, TauCeti.Probability.integral_prod_descFactorial_pi_poissonMeasure, add_zero, mul_one]
  · intro k j _
    simpa only [abs_zero, mul_zero] using tendsto_const_nhds

/-- Concrete two-dimensional active witness on the nontrivial carrier `Fin 2 → ℝ`: independent
Poisson counts with rates `(n + 1, 2 (n + 1))` standardize in distribution to two independent
standard Gaussians. -/
theorem exists_tendstoInDistribution_pi_gaussianReal_of_pi_poissonMeasure_witness :
    Nontrivial (Fin 2 → ℝ) ∧
      let lam : Fin 2 → ℕ → ℝ≥0 := fun i n ↦ (((i.1 + 1) * (n + 1) : ℕ) : ℝ≥0)
      TendstoInDistribution
        (fun n (x : Fin 2 → ℕ) i ↦ ((x i : ℝ) - (lam i n : ℝ)) / Real.sqrt (lam i n : ℝ))
        atTop id (fun n ↦ Measure.pi fun i : Fin 2 ↦ poissonMeasure (lam i n))
        (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) := by
  refine ⟨inferInstance, ?_⟩
  refine tendstoInDistribution_pi_gaussianReal_of_pi_poissonMeasure _ fun i ↦ ?_
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hpos : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) := by positivity
  refine (h1.const_mul_atTop hpos).congr fun n ↦ ?_
  push_cast
  ring

/-- Active witness for `tendstoInDistribution_pi_poissonMeasure_of_tendsto_joint_factorialMoment`
on `Fin 2 → ℝ` with distinct positive rates `(1, 2)`. -/
theorem tendstoInDistribution_pi_poissonMeasure_const_witness :
    let lam : Fin 2 → ℝ≥0 := ![1, 2]
    TendstoInDistribution (fun (_ : ℕ) (x : Fin 2 → ℕ) i ↦ (x i : ℝ)) atTop id
      (fun _ ↦ Measure.pi fun i : Fin 2 ↦ poissonMeasure (lam i))
      (Measure.pi fun i : Fin 2 ↦ (poissonMeasure (lam i)).map Nat.cast) := by
  intro lam
  refine tendstoInDistribution_pi_poissonMeasure_of_tendsto_joint_factorialMoment
    (Q := fun _ (x : Fin 2 → ℕ) ↦ x) (fun _ ↦ aemeasurable_id) ?_ ?_
  · intro r
    refine Eventually.of_forall fun _ ↦ ?_
    refine (TauCeti.Probability.integrable_prod_descFactorial_pi_poissonMeasure lam r).congr
      (ae_of_all _ fun x ↦ Finset.prod_congr rfl fun i _ ↦
        (descPochhammer_eval_eq_descFactorial ℝ (x i) (r i)).symm)
  · intro r
    refine tendsto_const_nhds.congr fun _ ↦ ?_
    have hpt : (fun x : Fin 2 → ℕ ↦
          ∏ i : Fin 2, (descPochhammer ℝ (r i)).eval (x i : ℝ)) =
        (fun x : Fin 2 → ℕ ↦ ∏ i : Fin 2, ((x i).descFactorial (r i) : ℝ)) :=
      funext fun x ↦ Finset.prod_congr rfl fun i _ ↦
        descPochhammer_eval_eq_descFactorial ℝ (x i) (r i)
    rw [hpt, TauCeti.Probability.integral_prod_descFactorial_pi_poissonMeasure]

end ProbabilityTheory
