module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Coulson Logarithmic Arctangent Integral and Positivity Comparison

This module establishes the classical Coulson logarithmic integral identity
$\int_0^\infty \frac{\log(1 + a^2 x^2)}{x^2}\,dx = \pi |a|$ for $a \in \mathbb{R}$, extends it to
finite multiset products $\prod_{\mu \in s} (1 + \mu^2 x^2)$ and general positive functions
satisfying $f(x)^2 = \prod_{\mu \in s} (1 + \mu^2 x^2)$, and proves strict monotonicity criteria for
comparing Coulson-type integrals via coefficientwise positivity.

## Main declarations

* `Real.integrableOn_log_one_add_sq_mul_sq_div_sq`,
  `Real.integral_Ioi_log_one_add_sq_mul_sq_div_sq`:
  integrability and evaluation $\int_0^\infty \frac{\log(1 + a^2 x^2)}{x^2}\,dx = \pi |a|$.
* `Real.integrableOn_log_prod_one_add_sq_mul_sq_div_sq`,
  `Real.integral_Ioi_log_prod_one_add_sq_mul_sq_div_sq`:
  multiset product integrability and evaluation
  $\int_0^\infty \frac{\log\prod_{\mu \in s}(1 + \mu^2 x^2)}{x^2}\,dx = \pi \sum_{\mu \in s} |\mu|$.
* `Real.integrableOn_log_div_sq_of_sq_eq_prod`,
  `Real.two_div_pi_mul_integral_Ioi_log_div_sq_eq_sum_abs`:
  general even-square Coulson bridge yielding
  $\frac{2}{\pi} \int_0^\infty \frac{\log f(x)}{x^2}\,dx = \sum_{\mu \in s} |\mu|$ for positive
  functions $f$ on $(0, \infty)$ with $f(x)^2 = \prod_{\mu \in s}(1 + \mu^2 x^2)$.
* `Real.integral_Ioi_log_div_sq_lt_of_lt`, `Real.sum_range_mul_pow_two_mul_lt`,
  `Real.two_div_pi_mul_integral_Ioi_log_sum_div_sq_lt`:
  strict comparison of Coulson-type integrals on $(0, \infty)$ and specialization to
  $\mathbb{N}$-indexed even-degree polynomial coefficient families.
* `Real.integral_Ioi_log_one_add_sq_div_sq`, `Real.integral_Ioi_log_prod_zero_singleton`,
  `Real.two_div_pi_mul_integral_Ioi_log_one_add_sq_pair`,
  `Real.two_div_pi_mul_integral_Ioi_log_one_add_sq_lt_four`:
  non-trivial evaluation and strict-inequality witnesses.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Real

/-! ### Single-term Coulson logarithmic arctangent integral -/

private noncomputable def coulsonAntideriv (b x : ℝ) : ℝ :=
  -log (1 + b ^ 2 * x ^ 2) / x + 2 * b * arctan (b * x)

private lemma coulsonAntideriv_zero (b : ℝ) : coulsonAntideriv b 0 = 0 := by
  simp [coulsonAntideriv]

private lemma hasDerivAt_coulsonAntideriv {b x : ℝ} (hx : 0 < x) :
    HasDerivAt (coulsonAntideriv b) (log (1 + b ^ 2 * x ^ 2) / x ^ 2) x := by
  have harg : HasDerivAt (fun t : ℝ ↦ 1 + b ^ 2 * t ^ 2) (2 * b ^ 2 * x) x := by
    refine ((hasDerivAt_pow 2 x).const_mul (b ^ 2)).const_add 1 |>.congr_deriv ?_
    ring
  have hlog : HasDerivAt (fun t : ℝ ↦ -log (1 + b ^ 2 * t ^ 2))
      (-(2 * b ^ 2 * x / (1 + b ^ 2 * x ^ 2))) x :=
    (harg.log (by positivity)).neg
  have hdiv : HasDerivAt (fun t : ℝ ↦ -log (1 + b ^ 2 * t ^ 2) / t)
      ((-(2 * b ^ 2 * x / (1 + b ^ 2 * x ^ 2)) * x -
        (-log (1 + b ^ 2 * x ^ 2)) * 1) / x ^ 2) x :=
    hlog.div (hasDerivAt_id x) hx.ne'
  have harctan : HasDerivAt (fun t : ℝ ↦ 2 * b * arctan (b * t))
      (2 * b * (1 / (1 + (b * x) ^ 2) * b)) x :=
    ((hasDerivAt_arctan (b * x)).comp x ((hasDerivAt_id x).const_mul b |>.congr_deriv (by
      simp))).const_mul (2 * b)
  refine (hdiv.add harctan).congr_deriv ?_
  have hden1 : 1 + b ^ 2 * x ^ 2 ≠ 0 := by positivity
  have hden2 : 1 + (b * x) ^ 2 ≠ 0 := by positivity
  field_simp [hx.ne', hden1, hden2]
  ring

private lemma tendsto_coulsonAntideriv_nhdsGT_zero (b : ℝ) :
    Tendsto (coulsonAntideriv b) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ -log (1 + b ^ 2 * x ^ 2) / x) (𝓝[>] 0) (𝓝 0) := by
    have hlin : Tendsto (fun x : ℝ ↦ b ^ 2 * x) (𝓝[>] 0) (𝓝 0) := by
      simpa only [id_eq, mul_zero] using
        (continuousAt_id (x := (0 : ℝ)).const_mul (b ^ 2)).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlin
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hlog_nn : 0 ≤ log (1 + b ^ 2 * x ^ 2) :=
      log_nonneg (by linarith [mul_nonneg (sq_nonneg b) (sq_nonneg x)])
    have hlog_le : log (1 + b ^ 2 * x ^ 2) ≤ b ^ 2 * x ^ 2 := by
      have h := log_le_sub_one_of_pos (by positivity : 0 < 1 + b ^ 2 * x ^ 2)
      linarith
    rw [Real.norm_eq_abs, neg_div, abs_neg, abs_of_nonneg (div_nonneg hlog_nn hx.le)]
    calc log (1 + b ^ 2 * x ^ 2) / x
        ≤ (b ^ 2 * x ^ 2) / x := div_le_div_of_nonneg_right hlog_le hx.le
      _ = b ^ 2 * x := by field_simp [hx.ne']
  have h2 : Tendsto (fun x : ℝ ↦ 2 * b * arctan (b * x)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ ↦ 2 * b * arctan (b * x)) 0 := by fun_prop
    simpa only [mul_zero, arctan_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  change Tendsto (fun x : ℝ ↦ -log (1 + b ^ 2 * x ^ 2) / x + 2 * b * arctan (b * x))
    (𝓝[>] 0) (𝓝 0)
  simpa only [add_zero] using h1.add h2

private lemma continuousWithinAt_coulsonAntideriv_Ici_zero (b : ℝ) :
    ContinuousWithinAt (coulsonAntideriv b) (Ici 0) 0 := by
  rw [← continuousWithinAt_Ioi_iff_Ici]
  change Tendsto (coulsonAntideriv b) (𝓝[>] 0) (𝓝 (coulsonAntideriv b 0))
  rw [coulsonAntideriv_zero]
  exact tendsto_coulsonAntideriv_nhdsGT_zero b

private lemma tendsto_coulsonAntideriv_atTop {b : ℝ} (hb : 0 < b) :
    Tendsto (coulsonAntideriv b) atTop (𝓝 (π * b)) := by
  have h1 : Tendsto (fun x : ℝ ↦ -log (1 + b ^ 2 * x ^ 2) / x) atTop (𝓝 0) := by
    have hdom : Tendsto (fun x : ℝ ↦ 4 * √(√(x⁻¹ ^ 4 + b ^ 2 * x⁻¹ ^ 2))) atTop (𝓝 0) := by
      have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      have harg : Tendsto (fun x : ℝ ↦ x⁻¹ ^ 4 + b ^ 2 * x⁻¹ ^ 2) atTop (𝓝 0) := by
        simpa using (hinv.pow 4).add ((tendsto_const_nhds (x := b ^ 2)).mul (hinv.pow 2))
      have hcont : Continuous fun y : ℝ ↦ 4 * √(√y) := by fun_prop
      simpa [Function.comp_def] using (hcont.continuousAt.tendsto).comp harg
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hu : 0 < 1 + b ^ 2 * x ^ 2 := by positivity
    have hs1 : 0 < √(1 + b ^ 2 * x ^ 2) := sqrt_pos.mpr hu
    have hs2 : 0 < √(√(1 + b ^ 2 * x ^ 2)) := sqrt_pos.mpr hs1
    have hlog_nn : 0 ≤ log (1 + b ^ 2 * x ^ 2) :=
      log_nonneg (by linarith [mul_nonneg (sq_nonneg b) (sq_nonneg x)])
    have hpow4 : (√(√(1 + b ^ 2 * x ^ 2))) ^ 4 = 1 + b ^ 2 * x ^ 2 := by
      calc (√(√(1 + b ^ 2 * x ^ 2))) ^ 4
          = ((√(√(1 + b ^ 2 * x ^ 2))) ^ 2) ^ 2 := by ring
        _ = (√(1 + b ^ 2 * x ^ 2)) ^ 2 := by rw [sq_sqrt hs1.le]
        _ = 1 + b ^ 2 * x ^ 2 := sq_sqrt hu.le
    have hlog_le : log (1 + b ^ 2 * x ^ 2) ≤ 4 * √(√(1 + b ^ 2 * x ^ 2)) := by
      calc log (1 + b ^ 2 * x ^ 2)
          = log ((√(√(1 + b ^ 2 * x ^ 2))) ^ 4) := by rw [hpow4]
        _ = 4 * log (√(√(1 + b ^ 2 * x ^ 2))) := by rw [log_pow]; push_cast; ring
        _ ≤ 4 * (√(√(1 + b ^ 2 * x ^ 2)) - 1) := by gcongr; exact log_le_sub_one_of_pos hs2
        _ ≤ 4 * √(√(1 + b ^ 2 * x ^ 2)) := by linarith
    have hscale : √(√(1 + b ^ 2 * x ^ 2)) / x = √(√(x⁻¹ ^ 4 + b ^ 2 * x⁻¹ ^ 2)) := by
      have hx2 : 0 ≤ x⁻¹ ^ 2 := sq_nonneg _
      have hx4 : 0 ≤ x⁻¹ ^ 4 := pow_nonneg (inv_nonneg.mpr hx.le) 4
      calc √(√(1 + b ^ 2 * x ^ 2)) / x
          = √(x⁻¹ ^ 2) * √(√(1 + b ^ 2 * x ^ 2)) := by
            rw [sqrt_sq (inv_nonneg.mpr hx.le), div_eq_inv_mul]
        _ = √(x⁻¹ ^ 2 * √(1 + b ^ 2 * x ^ 2)) := (sqrt_mul hx2 _).symm
        _ = √(√(x⁻¹ ^ 4 * (1 + b ^ 2 * x ^ 2))) := by
            congr 1; rw [← sqrt_sq hx2, show (x⁻¹ ^ 2) ^ 2 = x⁻¹ ^ 4 by ring, ← sqrt_mul hx4]
        _ = √(√(x⁻¹ ^ 4 + b ^ 2 * x⁻¹ ^ 2)) := by
            congr 2; field_simp [hx.ne']
    rw [Real.norm_eq_abs, neg_div, abs_neg, abs_of_nonneg (div_nonneg hlog_nn hx.le), ← hscale]
    calc log (1 + b ^ 2 * x ^ 2) / x
        ≤ (4 * √(√(1 + b ^ 2 * x ^ 2))) / x := div_le_div_of_nonneg_right hlog_le hx.le
      _ = 4 * (√(√(1 + b ^ 2 * x ^ 2)) / x) := by ring
  have h2 : Tendsto (fun x : ℝ ↦ 2 * b * arctan (b * x)) atTop (𝓝 (π * b)) := by
    have harctan : Tendsto (fun x : ℝ ↦ arctan (b * x)) atTop (𝓝 (π / 2)) :=
      (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.const_mul_atTop hb)
    simpa [show 2 * b * (π / 2) = π * b by ring] using harctan.const_mul (2 * b)
  change Tendsto (fun x : ℝ ↦ -log (1 + b ^ 2 * x ^ 2) / x + 2 * b * arctan (b * x))
    atTop (𝓝 (π * b))
  simpa only [zero_add] using h1.add h2

/-- Integrability of the single-term Coulson integrand `x ↦ log (1 + a ^ 2 * x ^ 2) / x ^ 2`
on `(0, ∞)` for every `a : ℝ`. -/
theorem integrableOn_log_one_add_sq_mul_sq_div_sq (a : ℝ) :
    IntegrableOn (fun x : ℝ ↦ log (1 + a ^ 2 * x ^ 2) / x ^ 2) (Ioi 0) := by
  by_cases ha : a = 0
  · subst ha
    simp
  · have hb : 0 < |a| := abs_pos.mpr ha
    have hderiv : ∀ x ∈ Ioi (0 : ℝ),
        HasDerivAt (coulsonAntideriv |a|) (log (1 + a ^ 2 * x ^ 2) / x ^ 2) x := by
      intro x hx
      simpa only [sq_abs] using hasDerivAt_coulsonAntideriv (b := |a|) hx
    have hnonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ log (1 + a ^ 2 * x ^ 2) / x ^ 2 := by
      intro x hx
      exact div_nonneg (log_nonneg (by linarith [mul_nonneg (sq_nonneg a) (sq_nonneg x)]))
        (sq_nonneg x)
    exact integrableOn_Ioi_deriv_of_nonneg (continuousWithinAt_coulsonAntideriv_Ici_zero |a|)
      hderiv hnonneg (tendsto_coulsonAntideriv_atTop hb)

/-- The single-term Coulson logarithmic integral:
`∫ x in Ioi 0, log (1 + a ^ 2 * x ^ 2) / x ^ 2 = π * |a|` for every `a : ℝ`. -/
theorem integral_Ioi_log_one_add_sq_mul_sq_div_sq (a : ℝ) :
    ∫ x in Ioi (0 : ℝ), log (1 + a ^ 2 * x ^ 2) / x ^ 2 = π * |a| := by
  by_cases ha : a = 0
  · subst ha
    simp
  · have hb : 0 < |a| := abs_pos.mpr ha
    have hderiv : ∀ x ∈ Ioi (0 : ℝ),
        HasDerivAt (coulsonAntideriv |a|) (log (1 + a ^ 2 * x ^ 2) / x ^ 2) x := by
      intro x hx
      simpa only [sq_abs] using hasDerivAt_coulsonAntideriv (b := |a|) hx
    have hnonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ log (1 + a ^ 2 * x ^ 2) / x ^ 2 := by
      intro x hx
      exact div_nonneg (log_nonneg (by linarith [mul_nonneg (sq_nonneg a) (sq_nonneg x)]))
        (sq_nonneg x)
    rw [integral_Ioi_of_hasDerivAt_of_nonneg (continuousWithinAt_coulsonAntideriv_Ici_zero |a|)
      hderiv hnonneg (tendsto_coulsonAntideriv_atTop hb), coulsonAntideriv_zero, sub_zero]

/-! ### Multiset product Coulson integral -/

private lemma multiset_prod_one_add_sq_pos (s : Multiset ℝ) (x : ℝ) :
    0 < (s.map fun μ ↦ 1 + μ ^ 2 * x ^ 2).prod := by
  refine Multiset.prod_pos fun y hy ↦ ?_
  rcases Multiset.mem_map.mp hy with ⟨μ, _, rfl⟩
  positivity

/-- Integrability on `(0, ∞)` of `x ↦ log (∏ μ ∈ s, (1 + μ ^ 2 * x ^ 2)) / x ^ 2` for any
finite multiset `s : Multiset ℝ`. -/
theorem integrableOn_log_prod_one_add_sq_mul_sq_div_sq (s : Multiset ℝ) :
    IntegrableOn (fun x : ℝ ↦ log ((s.map fun μ ↦ 1 + μ ^ 2 * x ^ 2).prod) / x ^ 2) (Ioi 0) := by
  induction s using Multiset.induction_on with
  | empty =>
    simp
  | @cons μ s ih =>
    have heq : (fun x : ℝ ↦ log (((μ ::ₘ s).map fun ν ↦ 1 + ν ^ 2 * x ^ 2).prod) / x ^ 2) =
        fun x : ℝ ↦ log (1 + μ ^ 2 * x ^ 2) / x ^ 2 +
          log ((s.map fun ν ↦ 1 + ν ^ 2 * x ^ 2).prod) / x ^ 2 := by
      funext x
      rw [Multiset.map_cons, Multiset.prod_cons,
        log_mul (by positivity) (multiset_prod_one_add_sq_pos s x).ne', add_div]
    rw [heq]
    exact (integrableOn_log_one_add_sq_mul_sq_div_sq μ).add ih

/-- The multiset-product Coulson logarithmic integral:
`∫ x in Ioi 0, log (∏ μ ∈ s, (1 + μ ^ 2 * x ^ 2)) / x ^ 2 = π * (s.map abs).sum`. -/
theorem integral_Ioi_log_prod_one_add_sq_mul_sq_div_sq (s : Multiset ℝ) :
    ∫ x in Ioi (0 : ℝ), log ((s.map fun μ ↦ 1 + μ ^ 2 * x ^ 2).prod) / x ^ 2 =
      π * (s.map abs).sum := by
  induction s using Multiset.induction_on with
  | empty =>
    simp
  | @cons μ s ih =>
    have heq : (fun x : ℝ ↦ log (((μ ::ₘ s).map fun ν ↦ 1 + ν ^ 2 * x ^ 2).prod) / x ^ 2) =
        fun x : ℝ ↦ log (1 + μ ^ 2 * x ^ 2) / x ^ 2 +
          log ((s.map fun ν ↦ 1 + ν ^ 2 * x ^ 2).prod) / x ^ 2 := by
      funext x
      rw [Multiset.map_cons, Multiset.prod_cons,
        log_mul (by positivity) (multiset_prod_one_add_sq_pos s x).ne', add_div]
    rw [heq, integral_add (integrableOn_log_one_add_sq_mul_sq_div_sq μ)
      (integrableOn_log_prod_one_add_sq_mul_sq_div_sq s),
      integral_Ioi_log_one_add_sq_mul_sq_div_sq μ, ih, Multiset.map_cons, Multiset.sum_cons,
      mul_add]

/-! ### General even-square Coulson bridge -/

private lemma log_div_sq_eq_half_prod {s : Multiset ℝ} {f : ℝ → ℝ}
    (hf_pos : ∀ x ∈ Ioi (0 : ℝ), 0 < f x)
    (hf_sq : ∀ x ∈ Ioi (0 : ℝ), f x ^ 2 = (s.map fun μ ↦ 1 + μ ^ 2 * x ^ 2).prod) :
    EqOn (fun x : ℝ ↦ log (f x) / x ^ 2)
      (fun x : ℝ ↦ (1 / 2 : ℝ) * (log ((s.map fun μ ↦ 1 + μ ^ 2 * x ^ 2).prod) / x ^ 2))
      (Ioi 0) := by
  intro x hx
  dsimp only
  have hfne : f x ≠ 0 := (hf_pos x hx).ne'
  have hlog : log ((s.map fun μ ↦ 1 + μ ^ 2 * x ^ 2).prod) = 2 * log (f x) := by
    rw [← hf_sq x hx, sq, log_mul hfne hfne, two_mul]
  rw [hlog]
  ring

/-- Integrability on `(0, ∞)` of `x ↦ log (f x) / x ^ 2` whenever `f` is positive on `(0, ∞)`
and `f x ^ 2 = ∏ μ ∈ s, (1 + μ ^ 2 * x ^ 2)` on `(0, ∞)`. -/
theorem integrableOn_log_div_sq_of_sq_eq_prod {s : Multiset ℝ} {f : ℝ → ℝ}
    (hf_pos : ∀ x ∈ Ioi (0 : ℝ), 0 < f x)
    (hf_sq : ∀ x ∈ Ioi (0 : ℝ), f x ^ 2 = (s.map fun μ ↦ 1 + μ ^ 2 * x ^ 2).prod) :
    IntegrableOn (fun x : ℝ ↦ log (f x) / x ^ 2) (Ioi 0) := by
  have hint := (integrableOn_log_prod_one_add_sq_mul_sq_div_sq s).const_mul (1 / 2 : ℝ)
  exact IntegrableOn.congr_fun hint
    (fun x hx ↦ (log_div_sq_eq_half_prod hf_pos hf_sq hx).symm) measurableSet_Ioi

/-- Even-square Coulson bridge: if `f` is positive on `(0, ∞)` and satisfies
`f x ^ 2 = ∏ μ ∈ s, (1 + μ ^ 2 * x ^ 2)` on `(0, ∞)`, then
`(2 / π) * ∫ x in Ioi 0, log (f x) / x ^ 2 = (s.map abs).sum`. -/
theorem two_div_pi_mul_integral_Ioi_log_div_sq_eq_sum_abs {s : Multiset ℝ} {f : ℝ → ℝ}
    (hf_pos : ∀ x ∈ Ioi (0 : ℝ), 0 < f x)
    (hf_sq : ∀ x ∈ Ioi (0 : ℝ), f x ^ 2 = (s.map fun μ ↦ 1 + μ ^ 2 * x ^ 2).prod) :
    (2 / π) * ∫ x in Ioi (0 : ℝ), log (f x) / x ^ 2 = (s.map abs).sum := by
  have hcongr : ∫ x in Ioi (0 : ℝ), log (f x) / x ^ 2 =
      ∫ x in Ioi (0 : ℝ), (1 / 2 : ℝ) * (log ((s.map fun μ ↦ 1 + μ ^ 2 * x ^ 2).prod) / x ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioi (log_div_sq_eq_half_prod hf_pos hf_sq)
  rw [hcongr, integral_const_mul, integral_Ioi_log_prod_one_add_sq_mul_sq_div_sq s]
  field_simp [pi_ne_zero]

/-! ### Strict monotonicity and positivity comparison -/

/-- Strict comparison for Coulson-type logarithmic integrals on `(0, ∞)`: if both integrands are
integrable on `(0, ∞)` and `0 < f x < g x` for all `x ∈ Ioi 0`, then
`∫ x in Ioi 0, log (f x) / x ^ 2 < ∫ x in Ioi 0, log (g x) / x ^ 2`. -/
theorem integral_Ioi_log_div_sq_lt_of_lt {f g : ℝ → ℝ}
    (hf_int : IntegrableOn (fun x : ℝ ↦ log (f x) / x ^ 2) (Ioi 0))
    (hg_int : IntegrableOn (fun x : ℝ ↦ log (g x) / x ^ 2) (Ioi 0))
    (hf_pos : ∀ x ∈ Ioi (0 : ℝ), 0 < f x) (hfg : ∀ x ∈ Ioi (0 : ℝ), f x < g x) :
    ∫ x in Ioi (0 : ℝ), log (f x) / x ^ 2 < ∫ x in Ioi (0 : ℝ), log (g x) / x ^ 2 := by
  rw [← sub_pos, ← integral_sub hg_int hf_int]
  have hpos_pt : ∀ x ∈ Ioi (0 : ℝ), 0 < log (g x) / x ^ 2 - log (f x) / x ^ 2 := by
    intro x (hx : 0 < x)
    exact sub_pos.mpr
      (div_lt_div_of_pos_right (log_lt_log (hf_pos x hx) (hfg x hx)) (sq_pos_of_pos hx))
  have hae : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun x : ℝ ↦ log (g x) / x ^ 2 - log (f x) / x ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (hpos_pt x hx).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hae (hg_int.sub hf_int)]
  have hsub : Ioi (0 : ℝ) ⊆
      Function.support (fun x : ℝ ↦ log (g x) / x ^ 2 - log (f x) / x ^ 2) ∩ Ioi 0 :=
    fun x hx ↦ ⟨(hpos_pt x hx).ne', hx⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  simp

/-- Strict pointwise comparison for `ℕ`-indexed even-degree polynomial sums on `(0, ∞)` under
coefficientwise dominance `a t ≤ b t` and strict dominance `a t₀ < b t₀` at some index
`t₀ ∈ Finset.Icc 1 N`. -/
theorem sum_range_mul_pow_two_mul_lt {N : ℕ} {a b : ℕ → ℝ}
    (hle : ∀ t ∈ Finset.range (N + 1), a t ≤ b t)
    (hlt : ∃ t ∈ Finset.Icc 1 N, a t < b t) {x : ℝ} (hx : 0 < x) :
    (∑ t ∈ Finset.range (N + 1), a t * x ^ (2 * t)) <
      ∑ t ∈ Finset.range (N + 1), b t * x ^ (2 * t) := by
  rcases hlt with ⟨t₀, ht₀, hlt₀⟩
  have ht₀_mem : t₀ ∈ Finset.range (N + 1) := by
    rw [Finset.mem_Icc] at ht₀
    rw [Finset.mem_range]
    omega
  refine Finset.sum_lt_sum (fun t ht ↦ ?_) ⟨t₀, ht₀_mem, ?_⟩
  · exact mul_le_mul_of_nonneg_right (hle t ht) (pow_nonneg hx.le _)
  · exact mul_lt_mul_of_pos_right hlt₀ (pow_pos hx _)

/-- Strict inequality of Coulson-type integrals `(2 / π) * ∫ x in Ioi 0, log (∑ ...) / x ^ 2`
between two integrable `ℕ`-indexed even-degree polynomial families with `a 0 = 1`, `0 ≤ a t`,
`a t ≤ b t`, and strict inequality `a t₀ < b t₀` at some `t₀ ∈ Finset.Icc 1 N`. -/
theorem two_div_pi_mul_integral_Ioi_log_sum_div_sq_lt {N : ℕ} {a b : ℕ → ℝ}
    (ha0 : a 0 = 1) (ha_nonneg : ∀ t ∈ Finset.range (N + 1), 0 ≤ a t)
    (hle : ∀ t ∈ Finset.range (N + 1), a t ≤ b t)
    (hlt : ∃ t ∈ Finset.Icc 1 N, a t < b t)
    (ha_int : IntegrableOn
      (fun x : ℝ ↦ log (∑ t ∈ Finset.range (N + 1), a t * x ^ (2 * t)) / x ^ 2) (Ioi 0))
    (hb_int : IntegrableOn
      (fun x : ℝ ↦ log (∑ t ∈ Finset.range (N + 1), b t * x ^ (2 * t)) / x ^ 2) (Ioi 0)) :
    (2 / π) * ∫ x in Ioi (0 : ℝ),
        log (∑ t ∈ Finset.range (N + 1), a t * x ^ (2 * t)) / x ^ 2 <
      (2 / π) * ∫ x in Ioi (0 : ℝ),
        log (∑ t ∈ Finset.range (N + 1), b t * x ^ (2 * t)) / x ^ 2 := by
  refine mul_lt_mul_of_pos_left (integral_Ioi_log_div_sq_lt_of_lt ha_int hb_int ?_ ?_)
    (div_pos two_pos pi_pos)
  · intro x _
    have h0 : (0 : ℕ) ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ N)
    have h1 : (1 : ℝ) ≤ ∑ t ∈ Finset.range (N + 1), a t * x ^ (2 * t) := by
      have hterm := Finset.single_le_sum (f := fun t ↦ a t * x ^ (2 * t))
        (fun t ht ↦ mul_nonneg (ha_nonneg t ht) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) t))
        h0
      simpa [ha0] using hterm
    linarith
  · intro x hx
    exact sum_range_mul_pow_two_mul_lt hle hlt hx

/-! ### Non-trivial evaluation and comparison witnesses -/

/-- Single-term Coulson witness at `a = 1`: `∫ x in Ioi 0, log (1 + x ^ 2) / x ^ 2 = π`. -/
theorem integral_Ioi_log_one_add_sq_div_sq :
    ∫ x in Ioi (0 : ℝ), log (1 + x ^ 2) / x ^ 2 = π := by
  simpa using integral_Ioi_log_one_add_sq_mul_sq_div_sq 1

/-- Degenerate multiset witness at `s = {0}`: the Coulson integral vanishes. -/
theorem integral_Ioi_log_prod_zero_singleton :
    ∫ x in Ioi (0 : ℝ), log ((({(0 : ℝ)} : Multiset ℝ).map fun μ ↦ 1 + μ ^ 2 * x ^ 2).prod) /
      x ^ 2 = 0 := by
  simp

/-- Even-square Coulson witness for `f x = 1 + x ^ 2` and `s = {1, -1}`:
`(2 / π) * ∫ x in Ioi 0, log (1 + x ^ 2) / x ^ 2 = 2`. -/
theorem two_div_pi_mul_integral_Ioi_log_one_add_sq_pair :
    (2 / π) * ∫ x in Ioi (0 : ℝ), log (1 + x ^ 2) / x ^ 2 = 2 := by
  have h := two_div_pi_mul_integral_Ioi_log_div_sq_eq_sum_abs
    (s := ({1, -1} : Multiset ℝ)) (f := fun x : ℝ ↦ 1 + x ^ 2)
    (fun x _ ↦ by positivity)
    (fun x _ ↦ by simp; ring)
  rw [h]
  norm_num

/-- Strict comparison witness between `1 + x ^ 2` and `1 + 4 * x ^ 2` via `ℕ`-indexed
even-degree polynomial families (`2 < 4`). -/
theorem two_div_pi_mul_integral_Ioi_log_one_add_sq_lt_four :
    (2 / π) * ∫ x in Ioi (0 : ℝ), log (1 + x ^ 2) / x ^ 2 <
      (2 / π) * ∫ x in Ioi (0 : ℝ), log (1 + 4 * x ^ 2) / x ^ 2 := by
  let a : ℕ → ℝ := fun t ↦ if t = 0 then 1 else if t = 1 then 1 else 0
  let b : ℕ → ℝ := fun t ↦ if t = 0 then 1 else if t = 1 then 4 else 0
  have hsum_a : ∀ x : ℝ, (∑ t ∈ Finset.range 2, a t * x ^ (2 * t)) = 1 + x ^ 2 := by
    intro x; simp [Finset.sum_range_succ, a]
  have hsum_b : ∀ x : ℝ, (∑ t ∈ Finset.range 2, b t * x ^ (2 * t)) = 1 + 4 * x ^ 2 := by
    intro x; simp [Finset.sum_range_succ, b]
  have ha_int : IntegrableOn
      (fun x : ℝ ↦ log (∑ t ∈ Finset.range 2, a t * x ^ (2 * t)) / x ^ 2) (Ioi 0) := by
    simpa [hsum_a] using integrableOn_log_one_add_sq_mul_sq_div_sq 1
  have hb_int : IntegrableOn
      (fun x : ℝ ↦ log (∑ t ∈ Finset.range 2, b t * x ^ (2 * t)) / x ^ 2) (Ioi 0) := by
    simpa [hsum_b, show (2 : ℝ) ^ 2 = 4 by norm_num] using
      integrableOn_log_one_add_sq_mul_sq_div_sq 2
  have hlt := two_div_pi_mul_integral_Ioi_log_sum_div_sq_lt (N := 1) (a := a) (b := b)
    (by simp [a])
    (fun t _ ↦ by dsimp [a]; split_ifs <;> norm_num)
    (fun t _ ↦ by dsimp [a, b]; split_ifs <;> norm_num)
    ⟨1, by simp, by norm_num [a, b]⟩
    ha_int hb_int
  simpa [hsum_a, hsum_b] using hlt

end Real
