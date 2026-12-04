module

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma

/-!
# Complex and Logarithmic Upper Incomplete Gamma Functions

This module develops the real and complex logarithmic upper incomplete Gamma functions
`PaperLib.Real.logIncompleteGamma` and `PaperLib.Complex.logIncompleteGamma` ($\Gamma_\ell(s, a) =
\int_{\max(a, 0)}^\infty \mathrm{e}^{-y} (\log y)^\ell y^{s - 1}\,\mathrm{d}y$) on top of
`Real.upperIncompleteGamma` and `Real.scaledUpperGamma`, with order $\ell = 0$ recovering the
complex upper incomplete Gamma function $\Gamma_0(s, a) = \Gamma(s, a)$.

## Main declarations

* `PaperLib.Real.logIncompleteGamma`, `PaperLib.Complex.logIncompleteGamma`:
  core definitions with untagged `_def` and `_eq_integral` ($a \ge 0$) lemmas.
* `PaperLib.Real.logIncompleteGamma_zero`,
  `PaperLib.Complex.ofReal_upperIncompleteGamma_eq_logIncompleteGamma_zero`,
  `PaperLib.Complex.ofReal_logIncompleteGamma`,
  `PaperLib.Complex.re_logIncompleteGamma_zero_ofReal`,
  `PaperLib.Complex.re_logIncompleteGamma_ofReal`,
  `PaperLib.Complex.conj_logIncompleteGamma`:
  order-zero specialization, real-complex cast compatibility, and Schwarz reflection.
* `PaperLib.Real.integrableOn_logIncompleteGamma_integrand`,
  `PaperLib.Complex.integrableOn_logIncompleteGamma_integrand`,
  `PaperLib.Complex.integrableOn_logIncompleteGamma_zero_integrand`,
  `PaperLib.Complex.integrableOn_logIncompleteGamma_zero_integrand_of_re_pos`,
  `PaperLib.Complex.not_integrableOn_logIncompleteGamma_zero_integrand_Ioi_zero`,
  `PaperLib.Complex.logIncompleteGamma_zero_of_nonpos`,
  `PaperLib.Complex.logIncompleteGamma_zero_zero_right`,
  `PaperLib.Complex.logIncompleteGamma_zero_eq_zero_of_re_nonpos`:
  integrability on $(a, \infty)$ for $a > 0$, origin convergence for $\mathrm{Re}(s) > 0$, and
  boundary divergence guards for $\mathrm{Re}(s) \le 0$.
* `PaperLib.Complex.hasDerivAt_logIncompleteGamma`, `PaperLib.Complex.deriv_logIncompleteGamma`,
  `PaperLib.Complex.differentiable_logIncompleteGamma`,
  `PaperLib.Complex.iteratedDeriv_logIncompleteGamma_zero`,
  `PaperLib.Real.hasDerivAt_logIncompleteGamma`,
  `PaperLib.Real.iteratedDeriv_upperIncompleteGamma`:
  entire holomorphy in the shape parameter $s$ for $a > 0$ and identification of $\Gamma_\ell(s, a)$
  with the $\ell$-th derivative $\partial_s^\ell \Gamma_0(s, a)$.
* `PaperLib.Complex.logIncompleteGamma_zero_add_one`,
  `PaperLib.Complex.logIncompleteGamma_succ_add_one`,
  `PaperLib.Real.logIncompleteGamma_succ_add_one`:
  shape-shift integration-by-parts recurrences in $s$ for $a > 0$.
* `PaperLib.Complex.integrableOn_Ioi_one_exp_neg_mul_logPow_cpow`,
  `PaperLib.Complex.integral_Ioi_one_exp_neg_mul_logPow_cpow`,
  `PaperLib.Complex.integral_Ioi_one_exp_neg_mul_cpow`,
  `PaperLib.Complex.integral_Ioi_one_exp_neg_mul_log_mul_cpow`,
  `PaperLib.Real.integrableOn_Ioi_one_exp_neg_mul_logPow_rpow`,
  `PaperLib.Real.integral_Ioi_one_exp_neg_mul_logPow_rpow`,
  `PaperLib.Real.integral_Ioi_one_exp_neg_mul_log_mul_rpow`:
  scaled Laplace-tail integrals over $(1, \infty)$ and logarithmic binomial expansions ($c > 0$).
* `PaperLib.Complex.isEquivalent_logIncompleteGamma_atTop`,
  `PaperLib.Real.isEquivalent_logIncompleteGamma_atTop`,
  `PaperLib.Real.isEquivalent_upperIncompleteGamma_atTop`:
  large-cutoff asymptotics $\Gamma_\ell(s, a) \sim a^{s - 1} (\log a)^\ell \mathrm{e}^{-a}$ and
  $\Gamma(s, a) \sim a^{s - 1} \mathrm{e}^{-a}$ as $a \to \infty$ (NIST DLMF 8.11.2).
* `PaperLib.Complex.norm_logIncompleteGamma_le_mul_exp_neg_half`,
  `PaperLib.Complex.exists_norm_logIncompleteGamma_le_exp_neg_half`,
  `PaperLib.Complex.logIncompleteGamma_zero_one_left`,
  `PaperLib.Complex.logIncompleteGamma_zero_one_zero`,
  `PaperLib.Complex.logIncompleteGamma_zero_one_one`,
  `PaperLib.Real.logIncompleteGamma_nonneg_of_one_le`,
  `PaperLib.Real.logIncompleteGamma_pos_of_one_le`,
  `PaperLib.Real.logIncompleteGamma_pos`,
  `PaperLib.Real.logIncompleteGamma_one_one_one`,
  `PaperLib.Complex.logIncompleteGamma_one_one_one`:
  explicit exponential tail bounds for $a \ge 1$ and concrete evaluation and positivity witnesses.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped Topology

/-! ### Core real definition and basic properties -/

namespace PaperLib.Real

open _root_.Real

/-- The real logarithmic upper incomplete Gamma function
`Γ_ℓ(s, a) = ∫ y in Set.Ioi (max a 0), Real.exp (-y) * (Real.log y) ^ ℓ * y ^ (s - 1)`.
For `ℓ = 0` this coincides with `Real.upperIncompleteGamma s a`. -/
def logIncompleteGamma (ℓ : ℕ) (s a : ℝ) : ℝ :=
  ∫ y in Ioi (max a 0), Real.exp (-y) * (Real.log y) ^ ℓ * y ^ (s - 1)

/-- Unfolding lemma for `Real.logIncompleteGamma`. -/
theorem logIncompleteGamma_def (ℓ : ℕ) (s a : ℝ) :
    logIncompleteGamma ℓ s a =
      ∫ y in Ioi (max a 0), Real.exp (-y) * (Real.log y) ^ ℓ * y ^ (s - 1) := by
  rfl

/-- For `0 ≤ a` and arbitrary `ℓ : ℕ` and `s : ℝ`, `Real.logIncompleteGamma ℓ s a` is the tail
integral over `Set.Ioi a`. -/
theorem logIncompleteGamma_eq_integral {ℓ : ℕ} {s a : ℝ} (ha : 0 ≤ a) :
    logIncompleteGamma ℓ s a =
      ∫ y in Ioi a, Real.exp (-y) * (Real.log y) ^ ℓ * y ^ (s - 1) := by
  rw [logIncompleteGamma_def, max_eq_left ha]

@[simp, grind =]
theorem logIncompleteGamma_zero (s a : ℝ) :
    logIncompleteGamma 0 s a = upperIncompleteGamma s a := by
  rw [logIncompleteGamma_def, upperIncompleteGamma_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [pow_zero, mul_one, mul_comm]

private lemma continuousOn_logIncompleteGamma_integrand (ℓ : ℕ) (s : ℝ) :
    ContinuousOn (fun y : ℝ ↦ Real.exp (-y) * (Real.log y) ^ ℓ * y ^ (s - 1)) (Ioi 0) := by
  intro y hy
  exact ((((continuous_exp.comp continuous_neg).continuousAt.mul
    ((continuousAt_log hy.ne').pow ℓ)).mul
    (continuousAt_rpow_const y (s - 1) (Or.inl hy.ne')))).continuousWithinAt

private lemma log_pow_le_rpow_of_one_le (ℓ : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    (Real.log y) ^ ℓ ≤ y ^ (ℓ : ℝ) := by
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg hy
  have hlogy : Real.log y ≤ y := by linarith [Real.log_le_sub_one_of_pos hy0]
  rw [rpow_natCast]
  exact pow_le_pow_left₀ hlog0 hlogy ℓ

/-- For every `ℓ : ℕ`, `s : ℝ`, and `0 < a`, the integrand
`y ↦ Real.exp (-y) * (Real.log y) ^ ℓ * y ^ (s - 1)` is integrable on `(a, ∞)`. -/
theorem integrableOn_logIncompleteGamma_integrand (ℓ : ℕ) (s : ℝ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-y) * (Real.log y) ^ ℓ * y ^ (s - 1)) (Ioi a) := by
  have htail : IntegrableOn
      (fun y : ℝ ↦ Real.exp (-y) * (Real.log y) ^ ℓ * y ^ (s - 1)) (Ioi 1) := by
    refine (integrableOn_rpow_mul_exp_neg_Ioi (s := s + (ℓ : ℝ)) zero_lt_one).mono'
      (((continuousOn_logIncompleteGamma_integrand ℓ s).mono
        (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : (1 : ℝ) < y)
    have hy0 : 0 < y := zero_lt_one.trans hy
    have hlog0 : 0 ≤ (Real.log y) ^ ℓ := pow_nonneg (Real.log_nonneg hy.le) ℓ
    rw [Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg (exp_nonneg _) hlog0) (rpow_nonneg hy0.le _))]
    calc
      Real.exp (-y) * (Real.log y) ^ ℓ * y ^ (s - 1)
        ≤ Real.exp (-y) * y ^ (ℓ : ℝ) * y ^ (s - 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (log_pow_le_rpow_of_one_le ℓ hy.le) (exp_nonneg _))
            (rpow_nonneg hy0.le _)
      _ = y ^ (s + (ℓ : ℝ) - 1) * Real.exp (-y) := by
          rw [mul_assoc, ← rpow_add hy0, show (ℓ : ℝ) + (s - 1) = s + (ℓ : ℝ) - 1 by ring,
            mul_comm]
  have hcomp : IntegrableOn
      (fun y : ℝ ↦ Real.exp (-y) * (Real.log y) ^ ℓ * y ^ (s - 1)) (Icc a 1) :=
    ((continuousOn_logIncompleteGamma_integrand ℓ s).mono
      fun y (hy : y ∈ Icc a 1) ↦ ha.trans_le hy.1).integrableOn_Icc
  refine (hcomp.union htail).mono_set fun y (hy : a < y) ↦ ?_
  exact (le_or_gt y 1).elim (fun h ↦ Or.inl ⟨hy.le, h⟩) Or.inr

end PaperLib.Real

/-! ### Complex logarithmic upper incomplete Gamma function -/

namespace PaperLib.Complex

open _root_.Complex

/-- The complex logarithmic upper incomplete Gamma function
`Γ_ℓ(s, a) = ∫ y in Set.Ioi (max a 0), (Real.exp (-y) : ℂ) * (Real.log y : ℂ) ^ ℓ * y ^ (s - 1)`.
At `ℓ = 0`, `logIncompleteGamma 0 s a` is the complex upper incomplete Gamma function `Γ(s, a)`,
and for `0 < a`, `s ↦ logIncompleteGamma ℓ s a` is entire and equals the `ℓ`-th complex
derivative of `s ↦ logIncompleteGamma 0 s a`. -/
def logIncompleteGamma (ℓ : ℕ) (s : ℂ) (a : ℝ) : ℂ :=
  ∫ y in Ioi (max a 0), (Real.exp (-y) : ℂ) * (Real.log y : ℂ) ^ ℓ * (y : ℂ) ^ (s - 1)

/-- Unfolding lemma for `Complex.logIncompleteGamma`. -/
theorem logIncompleteGamma_def (ℓ : ℕ) (s : ℂ) (a : ℝ) :
    logIncompleteGamma ℓ s a =
      ∫ y in Ioi (max a 0),
        (Real.exp (-y) : ℂ) * (Real.log y : ℂ) ^ ℓ * (y : ℂ) ^ (s - 1) := by
  rfl

/-- For `0 ≤ a`, arbitrary `ℓ : ℕ`, and arbitrary `s : ℂ`, `Complex.logIncompleteGamma ℓ s a` is
the tail integral over `Set.Ioi a`. -/
theorem logIncompleteGamma_eq_integral {ℓ : ℕ} {s : ℂ} {a : ℝ} (ha : 0 ≤ a) :
    logIncompleteGamma ℓ s a =
      ∫ y in Ioi a, (Real.exp (-y) : ℂ) * (Real.log y : ℂ) ^ ℓ * (y : ℂ) ^ (s - 1) := by
  rw [logIncompleteGamma_def, max_eq_left ha]

/-- For `0 ≤ a` and arbitrary `s : ℂ`, `Complex.logIncompleteGamma 0 s a` is the tail integral
`∫ y in Set.Ioi a, (Real.exp (-y) : ℂ) * (y : ℂ) ^ (s - 1)`. -/
theorem logIncompleteGamma_zero_eq_integral {s : ℂ} {a : ℝ} (ha : 0 ≤ a) :
    logIncompleteGamma 0 s a = ∫ y in Ioi a, (Real.exp (-y) : ℂ) * (y : ℂ) ^ (s - 1) := by
  simp [logIncompleteGamma_eq_integral ha]

/-! ### Compatibility between real and complex definitions and Schwarz reflection -/

private lemma ofReal_cpow_eq_exp {y : ℝ} (hy : 0 < y) (w : ℂ) :
    (y : ℂ) ^ w = Complex.exp ((Real.log y : ℂ) * w) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 hy.ne'), ← ofReal_log hy.le]

private lemma ofReal_mul_cpow {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (w : ℂ) :
    ((x * y : ℝ) : ℂ) ^ w = (x : ℂ) ^ w * (y : ℂ) ^ w := by
  have hxy : 0 < x * y := mul_pos hx hy
  rw [ofReal_cpow_eq_exp hxy, ofReal_cpow_eq_exp hx, ofReal_cpow_eq_exp hy,
    Real.log_mul hx.ne' hy.ne', ofReal_add, add_mul, Complex.exp_add]

@[simp, grind =]
theorem ofReal_logIncompleteGamma (ℓ : ℕ) (s a : ℝ) :
    (Real.logIncompleteGamma ℓ s a : ℂ) = logIncompleteGamma ℓ s a := by
  rw [Real.logIncompleteGamma_def, logIncompleteGamma_def, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  have hy0 : 0 < y := lt_of_le_of_lt (le_max_right a 0) hy
  rw [ofReal_mul, ofReal_mul, ofReal_pow, ofReal_cpow hy0.le, ofReal_sub, ofReal_one]

/-- Casting `Real.upperIncompleteGamma s a` to `ℂ` yields `Complex.logIncompleteGamma 0 s a`. -/
@[simp, grind =]
theorem ofReal_upperIncompleteGamma_eq_logIncompleteGamma_zero (s a : ℝ) :
    (Real.upperIncompleteGamma s a : ℂ) = logIncompleteGamma 0 s a := by
  rw [← Real.logIncompleteGamma_zero, ofReal_logIncompleteGamma]

@[simp, grind =]
theorem re_logIncompleteGamma_ofReal (ℓ : ℕ) (s a : ℝ) :
    (logIncompleteGamma ℓ s a).re = Real.logIncompleteGamma ℓ s a := by
  rw [← ofReal_logIncompleteGamma, ofReal_re]

/-- The real part of `Complex.logIncompleteGamma 0 (s : ℂ) a` equals
`Real.upperIncompleteGamma s a`. -/
theorem re_logIncompleteGamma_zero_ofReal (s a : ℝ) :
    (logIncompleteGamma 0 s a).re = Real.upperIncompleteGamma s a := by
  rw [re_logIncompleteGamma_ofReal, Real.logIncompleteGamma_zero]

/-- Schwarz reflection for `Complex.logIncompleteGamma`: for every `ℓ : ℕ`, `s : ℂ`, and `a : ℝ`,
`conj (Γ_ℓ(s, a)) = Γ_ℓ(conj s, a)`. -/
theorem conj_logIncompleteGamma (ℓ : ℕ) (s : ℂ) (a : ℝ) :
    starRingEnd ℂ (logIncompleteGamma ℓ s a) = logIncompleteGamma ℓ (starRingEnd ℂ s) a := by
  rw [logIncompleteGamma_def, logIncompleteGamma_def, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  have hy0 : 0 < y := lt_of_le_of_lt (le_max_right a 0) hy
  rw [map_mul, map_mul, map_pow, conj_ofReal, conj_ofReal, ofReal_cpow_eq_exp hy0,
    ofReal_cpow_eq_exp hy0, ← exp_conj, map_mul, conj_ofReal, map_sub, map_one]

/-! ### Integrability and origin behavior -/

private lemma continuousOn_logIncompleteGamma_integrand (ℓ : ℕ) (s : ℂ) :
    ContinuousOn
      (fun y : ℝ ↦ (Real.exp (-y) : ℂ) * (Real.log y : ℂ) ^ ℓ * (y : ℂ) ^ (s - 1))
      (Ioi 0) := by
  have hcont : ContinuousOn
      (fun y : ℝ ↦ (Real.exp (-y) : ℂ) * (Real.log y : ℂ) ^ ℓ *
        Complex.exp ((Real.log y : ℂ) * (s - 1))) (Ioi 0) := by
    intro y hy
    have hlog : ContinuousAt (fun t : ℝ ↦ (Real.log t : ℂ)) y :=
      continuous_ofReal.continuousAt.comp (Real.continuousAt_log hy.ne')
    exact (((continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousAt.mul
      (hlog.pow ℓ)).mul
      (Complex.continuous_exp.continuousAt.comp (hlog.mul continuousAt_const))).continuousWithinAt
  exact hcont.congr fun y hy ↦ by rw [ofReal_cpow_eq_exp hy]

private lemma norm_logIncompleteGamma_integrand (ℓ : ℕ) (s : ℂ) {y : ℝ} (hy : 0 < y) :
    ‖(Real.exp (-y) : ℂ) * (Real.log y : ℂ) ^ ℓ * (y : ℂ) ^ (s - 1)‖ =
      ‖Real.exp (-y) * (Real.log y) ^ ℓ * y ^ (s.re - 1)‖ := by
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    norm_cpow_eq_rpow_re_of_pos hy, sub_re, one_re, norm_mul, norm_mul, norm_pow,
    Real.norm_of_nonneg (Real.rpow_nonneg hy.le _)]

/-- For every `ℓ : ℕ`, `s : ℂ`, and `0 < a`, the integrand
`y ↦ (Real.exp (-y) : ℂ) * (Real.log y : ℂ) ^ ℓ * (y : ℂ) ^ (s - 1)` is integrable on `(a, ∞)`. -/
theorem integrableOn_logIncompleteGamma_integrand (ℓ : ℕ) (s : ℂ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn
      (fun y : ℝ ↦ (Real.exp (-y) : ℂ) * (Real.log y : ℂ) ^ ℓ * (y : ℂ) ^ (s - 1))
      (Ioi a) := by
  refine (Real.integrableOn_logIncompleteGamma_integrand ℓ s.re ha).norm.mono'
    (((continuousOn_logIncompleteGamma_integrand ℓ s).mono
      (Ioi_subset_Ioi ha.le)).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact (norm_logIncompleteGamma_integrand ℓ s (ha.trans hy)).le

/-- For every `s : ℂ` and `0 < a`, `y ↦ (Real.exp (-y) : ℂ) * (y : ℂ) ^ (s - 1)` is integrable on
`(a, ∞)`. -/
theorem integrableOn_logIncompleteGamma_zero_integrand (s : ℂ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y : ℝ ↦ (Real.exp (-y) : ℂ) * (y : ℂ) ^ (s - 1)) (Ioi a) := by
  simpa only [pow_zero, mul_one] using integrableOn_logIncompleteGamma_integrand 0 s ha

/-- For `0 < s.re` and `0 ≤ a`, `y ↦ (Real.exp (-y) : ℂ) * (y : ℂ) ^ (s - 1)` is integrable on
`(a, ∞)`. -/
theorem integrableOn_logIncompleteGamma_zero_integrand_of_re_pos {s : ℂ} (hs : 0 < s.re)
    {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun y : ℝ ↦ (Real.exp (-y) : ℂ) * (y : ℂ) ^ (s - 1)) (Ioi a) :=
  (GammaIntegral_convergent hs).mono_set (Ioi_subset_Ioi ha)

/-- Converse integrability guard: when `s.re ≤ 0`, `y ↦ (Real.exp (-y) : ℂ) * (y : ℂ) ^ (s - 1)`
is not integrable on `(0, ∞)`. -/
theorem not_integrableOn_logIncompleteGamma_zero_integrand_Ioi_zero {s : ℂ} (hs : s.re ≤ 0) :
    ¬ IntegrableOn (fun y : ℝ ↦ (Real.exp (-y) : ℂ) * (y : ℂ) ^ (s - 1)) (Ioi 0) := by
  intro h
  refine Real.not_integrableOn_rpow_mul_exp_neg_Ioi_zero hs ?_
  refine IntegrableOn.congr_fun h.norm ?_ measurableSet_Ioi
  intro y hy
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
    norm_cpow_eq_rpow_re_of_pos hy, sub_re, one_re, mul_comm]

/-- For `0 < s.re` and `a ≤ 0`, `Complex.logIncompleteGamma 0 s a = Complex.Gamma s`. -/
@[simp, grind =]
theorem logIncompleteGamma_zero_of_nonpos {s : ℂ} {a : ℝ} (hs : 0 < s.re) (ha : a ≤ 0) :
    logIncompleteGamma 0 s a = Gamma s := by
  rw [logIncompleteGamma_def, max_eq_right ha, Gamma_eq_integral hs]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [pow_zero, mul_one, mul_comm]

/-- For `0 < s.re`, `Complex.logIncompleteGamma 0 s 0 = Complex.Gamma s`. -/
@[grind =]
theorem logIncompleteGamma_zero_zero_right {s : ℂ} (hs : 0 < s.re) :
    logIncompleteGamma 0 s 0 = Gamma s :=
  logIncompleteGamma_zero_of_nonpos hs le_rfl

/-- When `s.re ≤ 0` and `a ≤ 0`, `Complex.logIncompleteGamma 0 s a = 0` by divergence at `0`. -/
theorem logIncompleteGamma_zero_eq_zero_of_re_nonpos {s : ℂ} {a : ℝ} (hs : s.re ≤ 0)
    (ha : a ≤ 0) :
    logIncompleteGamma 0 s a = 0 := by
  rw [logIncompleteGamma_def, max_eq_right ha]
  have heq : (fun y : ℝ ↦ (Real.exp (-y) : ℂ) * (Real.log y : ℂ) ^ 0 * (y : ℂ) ^ (s - 1)) =
      fun y : ℝ ↦ (Real.exp (-y) : ℂ) * (y : ℂ) ^ (s - 1) := by
    ext y; simp
  rw [heq]
  exact integral_undef (not_integrableOn_logIncompleteGamma_zero_integrand_Ioi_zero hs)

/-! ### Holomorphy in `s` and iterated complex derivatives (`0 < a`) -/

private lemma rpow_le_add_of_Icc {y α β t : ℝ} (hy : 0 < y) (hα : α ≤ t) (hβ : t ≤ β) :
    y ^ t ≤ y ^ α + y ^ β := by
  rcases le_or_gt 1 y with hy1 | hy1
  · exact le_add_of_nonneg_of_le (Real.rpow_nonneg hy.le α)
      (Real.rpow_le_rpow_of_exponent_le hy1 hβ)
  · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge hy hy1.le hα)
      (Real.rpow_nonneg hy.le β)

private lemma hasDerivAt_integrand_left (ℓ : ℕ) {y : ℝ} (hy : 0 < y) (z : ℂ) :
    HasDerivAt
      (fun w : ℂ ↦ (Real.exp (-y) : ℂ) * (Real.log y : ℂ) ^ ℓ * (y : ℂ) ^ (w - 1))
      ((Real.exp (-y) : ℂ) * (Real.log y : ℂ) ^ (ℓ + 1) * (y : ℂ) ^ (z - 1)) z := by
  have hlin : HasDerivAt (fun w : ℂ ↦ (Real.log y : ℂ) * (w - 1)) (Real.log y : ℂ) z := by
    convert (((hasDerivAt_id' z).sub_const (1 : ℂ)).const_mul (Real.log y : ℂ)) using 1
    ring
  have hexp : HasDerivAt (fun w : ℂ ↦ (y : ℂ) ^ (w - 1))
      ((y : ℂ) ^ (z - 1) * (Real.log y : ℂ)) z := by
    have h := hlin.cexp
    simp_rw [← ofReal_cpow_eq_exp hy] at h
    exact h
  convert hexp.const_mul ((Real.exp (-y) : ℂ) * (Real.log y : ℂ) ^ ℓ) using 1
  rw [pow_succ]
  ring

/-- Differentiation under the integral sign with respect to `s`: for every `ℓ : ℕ`, `s : ℂ`, and
`0 < a`, `z ↦ Complex.logIncompleteGamma ℓ z a` has complex derivative
`Complex.logIncompleteGamma (ℓ + 1) s a` at `s`. -/
theorem hasDerivAt_logIncompleteGamma (ℓ : ℕ) (s : ℂ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun z ↦ logIncompleteGamma ℓ z a) (logIncompleteGamma (ℓ + 1) s a) s := by
  let F : ℂ → ℝ → ℂ :=
    fun z y ↦ (Real.exp (-y) : ℂ) * (Real.log y : ℂ) ^ ℓ * (y : ℂ) ^ (z - 1)
  let F' : ℂ → ℝ → ℂ :=
    fun z y ↦ (Real.exp (-y) : ℂ) * (Real.log y : ℂ) ^ (ℓ + 1) * (y : ℂ) ^ (z - 1)
  let bound : ℝ → ℝ := fun y ↦
    ‖Real.exp (-y) * (Real.log y) ^ (ℓ + 1) * y ^ ((s.re - 1) - 1)‖ +
      ‖Real.exp (-y) * (Real.log y) ^ (ℓ + 1) * y ^ ((s.re + 1) - 1)‖
  have hU : Metric.ball s 1 ∈ 𝓝 s := Metric.ball_mem_nhds s zero_lt_one
  have hF_meas : ∀ᶠ z in 𝓝 s, AEStronglyMeasurable (F z) (volume.restrict (Ioi a)) :=
    Eventually.of_forall fun z ↦
      (integrableOn_logIncompleteGamma_integrand ℓ z ha).aestronglyMeasurable
  have hF_int : Integrable (F s) (volume.restrict (Ioi a)) :=
    integrableOn_logIncompleteGamma_integrand ℓ s ha
  have hF'_meas : AEStronglyMeasurable (F' s) (volume.restrict (Ioi a)) :=
    (integrableOn_logIncompleteGamma_integrand (ℓ + 1) s ha).aestronglyMeasurable
  have hbound_int : Integrable bound (volume.restrict (Ioi a)) :=
    (Real.integrableOn_logIncompleteGamma_integrand (ℓ + 1) (s.re - 1) ha).norm.add
      (Real.integrableOn_logIncompleteGamma_integrand (ℓ + 1) (s.re + 1) ha).norm
  have h_bound : ∀ᵐ y ∂volume.restrict (Ioi a), ∀ z ∈ Metric.ball s 1, ‖F' z y‖ ≤ bound y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy z hz
    have hy0 : 0 < y := ha.trans hy
    have hz_dist : |z.re - s.re| ≤ 1 := by
      rw [← sub_re]
      have hzb : ‖z - s‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
      exact (Complex.abs_re_le_norm (z - s)).trans hzb.le
    rw [abs_le] at hz_dist
    have hrpow : y ^ (z.re - 1) ≤ y ^ ((s.re - 1) - 1) + y ^ ((s.re + 1) - 1) :=
      rpow_le_add_of_Icc hy0 (by linarith) (by linarith)
    have hc_nonneg : 0 ≤ ‖Real.exp (-y) * (Real.log y) ^ (ℓ + 1)‖ := norm_nonneg _
    calc
      ‖F' z y‖ = ‖Real.exp (-y) * (Real.log y) ^ (ℓ + 1)‖ * y ^ (z.re - 1) := by
        rw [norm_logIncompleteGamma_integrand (ℓ + 1) z hy0, norm_mul,
          Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _)]
      _ ≤ ‖Real.exp (-y) * (Real.log y) ^ (ℓ + 1)‖ *
            (y ^ ((s.re - 1) - 1) + y ^ ((s.re + 1) - 1)) :=
          mul_le_mul_of_nonneg_left hrpow hc_nonneg
      _ = bound y := by
        dsimp only [bound]
        have hb1 : ‖Real.exp (-y) * (Real.log y) ^ (ℓ + 1) * y ^ ((s.re - 1) - 1)‖ =
            ‖Real.exp (-y) * (Real.log y) ^ (ℓ + 1)‖ * y ^ ((s.re - 1) - 1) := by
          rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _)]
        have hb2 : ‖Real.exp (-y) * (Real.log y) ^ (ℓ + 1) * y ^ ((s.re + 1) - 1)‖ =
            ‖Real.exp (-y) * (Real.log y) ^ (ℓ + 1)‖ * y ^ ((s.re + 1) - 1) := by
          rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _)]
        rw [hb1, hb2, mul_add]
  have h_diff : ∀ᵐ y ∂volume.restrict (Ioi a),
      ∀ z ∈ Metric.ball s 1, HasDerivAt (F · y) (F' z y) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy z _
    exact hasDerivAt_integrand_left ℓ (ha.trans hy) z
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU hF_meas hF_int hF'_meas
    h_bound hbound_int h_diff).2
  simpa only [F, F', logIncompleteGamma_eq_integral ha.le] using hmain

/-- Complex derivative formula `∂_s Γ_ℓ(s, a) = Γ_{ℓ + 1}(s, a)` for `0 < a`. -/
theorem deriv_logIncompleteGamma (ℓ : ℕ) (s : ℂ) {a : ℝ} (ha : 0 < a) :
    deriv (fun z ↦ logIncompleteGamma ℓ z a) s = logIncompleteGamma (ℓ + 1) s a :=
  (hasDerivAt_logIncompleteGamma ℓ s ha).deriv

/-- For every `ℓ : ℕ` and `0 < a`, `s ↦ Complex.logIncompleteGamma ℓ s a` is entire on `ℂ`. -/
theorem differentiable_logIncompleteGamma (ℓ : ℕ) {a : ℝ} (ha : 0 < a) :
    Differentiable ℂ (fun z ↦ logIncompleteGamma ℓ z a) :=
  fun z ↦ (hasDerivAt_logIncompleteGamma ℓ z ha).differentiableAt

/-- For every `ℓ : ℕ`, `s : ℂ`, and `0 < a`, the `ℓ`-th complex derivative of
`z ↦ Complex.logIncompleteGamma 0 z a` at `s` equals `Complex.logIncompleteGamma ℓ s a`. -/
theorem iteratedDeriv_logIncompleteGamma_zero (ℓ : ℕ) (s : ℂ) {a : ℝ} (ha : 0 < a) :
    iteratedDeriv ℓ (fun z ↦ logIncompleteGamma 0 z a) s = logIncompleteGamma ℓ s a := by
  induction ℓ generalizing s with
  | zero => simp
  | succ ℓ ih =>
    rw [iteratedDeriv_succ, funext (fun z ↦ ih z)]
    exact (hasDerivAt_logIncompleteGamma ℓ s ha).deriv

end PaperLib.Complex

namespace PaperLib.Real

open _root_.Real

/-- Real derivative with respect to `s`: for every `ℓ : ℕ`, `s : ℝ`, and `0 < a`,
`t ↦ Real.logIncompleteGamma ℓ t a` has derivative `Real.logIncompleteGamma (ℓ + 1) s a` at `s`. -/
theorem hasDerivAt_logIncompleteGamma (ℓ : ℕ) (s : ℝ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun t ↦ logIncompleteGamma ℓ t a) (logIncompleteGamma (ℓ + 1) s a) s := by
  have hc : HasDerivAt (fun t : ℝ ↦ Complex.logIncompleteGamma ℓ (t : ℂ) a)
      (Complex.logIncompleteGamma (ℓ + 1) (s : ℂ) a) s :=
    (Complex.hasDerivAt_logIncompleteGamma ℓ (s : ℂ) ha).comp_ofReal
  have hre : HasDerivAt
      (fun t : ℝ ↦ Complex.reCLM (Complex.logIncompleteGamma ℓ (t : ℂ) a))
      (Complex.reCLM (Complex.logIncompleteGamma (ℓ + 1) (s : ℂ) a)) s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hc
  simpa only [Complex.reCLM_apply, Complex.re_logIncompleteGamma_ofReal] using hre

/-- For every `s : ℝ` and `0 < a`, `t ↦ Real.upperIncompleteGamma t a` has derivative
`Real.logIncompleteGamma 1 s a` at `s`. -/
private theorem hasDerivAt_upperIncompleteGamma_left (s : ℝ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun t ↦ upperIncompleteGamma t a) (logIncompleteGamma 1 s a) s := by
  simpa only [logIncompleteGamma_zero] using hasDerivAt_logIncompleteGamma 0 s ha

/-- For every `ℓ : ℕ`, `s : ℝ`, and `0 < a`, the `ℓ`-th derivative of
`t ↦ Real.upperIncompleteGamma t a` at `s` equals `Real.logIncompleteGamma ℓ s a`. -/
theorem iteratedDeriv_upperIncompleteGamma (ℓ : ℕ) (s : ℝ) {a : ℝ} (ha : 0 < a) :
    iteratedDeriv ℓ (fun t ↦ upperIncompleteGamma t a) s = logIncompleteGamma ℓ s a := by
  induction ℓ generalizing s with
  | zero => simp [logIncompleteGamma_zero]
  | succ ℓ ih =>
    rw [iteratedDeriv_succ, funext (fun t ↦ ih t)]
    exact (hasDerivAt_logIncompleteGamma ℓ s ha).deriv

end PaperLib.Real

/-! ### Complex and logarithmic shape-shift recurrences -/

namespace PaperLib.Complex

open _root_.Complex

/-- Complex shape-shift recurrence: for every `s : ℂ` and `0 < a`,
`Γ_0(s + 1, a) = s * Γ_0(s, a) + a ^ s * exp (-a)`. -/
theorem logIncompleteGamma_zero_add_one (s : ℂ) {a : ℝ} (ha : 0 < a) :
    logIncompleteGamma 0 (s + 1) a =
      s * logIncompleteGamma 0 s a + (a : ℂ) ^ s * (Real.exp (-a) : ℂ) := by
  have hint1 : IntegrableOn (fun y : ℝ ↦ (Real.exp (-y) : ℂ) * (y : ℂ) ^ s) (Ioi a) := by
    simpa only [add_sub_cancel_right] using
      integrableOn_logIncompleteGamma_zero_integrand (s + 1) ha
  have hint0 : IntegrableOn (fun y : ℝ ↦ (Real.exp (-y) : ℂ) * (y : ℂ) ^ (s - 1)) (Ioi a) :=
    integrableOn_logIncompleteGamma_zero_integrand s ha
  have hderiv : ∀ y ∈ Ici a, HasDerivAt (fun u : ℝ ↦ -((u : ℂ) ^ s * (Real.exp (-u) : ℂ)))
      ((Real.exp (-y) : ℂ) * (y : ℂ) ^ s -
        s * ((Real.exp (-y) : ℂ) * (y : ℂ) ^ (s - 1))) y := by
    intro y hy
    have hy0 : 0 < y := ha.trans_le hy
    have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ s) (s * (y : ℂ) ^ (s - 1)) y := by
      have hlogC : HasDerivAt (fun u : ℝ ↦ (Real.log u : ℂ)) ((y⁻¹ : ℝ) : ℂ) y :=
        (Real.hasDerivAt_log hy0.ne').ofReal_comp
      have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp ((Real.log u : ℂ) * s))
          (Complex.exp ((Real.log y : ℂ) * s) * (((y⁻¹ : ℝ) : ℂ) * s)) y :=
        (hlogC.mul_const s).cexp
      have hev : (fun u : ℝ ↦ (u : ℂ) ^ s) =ᶠ[𝓝 y]
          (fun u : ℝ ↦ Complex.exp ((Real.log u : ℂ) * s)) := by
        filter_upwards [eventually_gt_nhds hy0] with u hu
        exact ofReal_cpow_eq_exp hu s
      refine (hexp.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [← ofReal_cpow_eq_exp hy0 s, ofReal_inv, cpow_sub _ _ (ofReal_ne_zero.2 hy0.ne'),
        cpow_one, div_eq_mul_inv]
      ring
    have h2 : HasDerivAt (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) (-(Real.exp (-y) : ℂ)) y := by
      have h := ((hasDerivAt_neg y).exp).ofReal_comp
      exact h.congr_deriv (by push_cast; ring)
    convert (h1.mul h2).neg using 1
    ring
  have htend : Tendsto (fun u : ℝ ↦ -((u : ℂ) ^ s * (Real.exp (-u) : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s.re 1 zero_lt_one
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [norm_neg, norm_mul, norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _), neg_one_mul]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.sub (hint0.const_mul s)) htend
  rw [integral_sub hint1 (hint0.const_mul s), integral_const_mul, zero_sub, neg_neg] at hftc
  rw [logIncompleteGamma_zero_eq_integral ha.le, logIncompleteGamma_zero_eq_integral ha.le]
  have hshift : ∫ y in Ioi a, (Real.exp (-y) : ℂ) * (y : ℂ) ^ (s + 1 - 1) =
      ∫ y in Ioi a, (Real.exp (-y) : ℂ) * (y : ℂ) ^ s := by
    simp only [add_sub_cancel_right]
  rw [hshift, ← sub_eq_iff_eq_add', hftc]

/-- Logarithmic shape-shift recurrence: for every `ℓ : ℕ`, `s : ℂ`, and `0 < a`,
`Γ_{ℓ + 1}(s + 1, a) = s * Γ_{ℓ + 1}(s, a) + (ℓ + 1) * Γ_ℓ(s, a)`
`+ a ^ s * (log a) ^ (ℓ + 1) * exp (-a)`. -/
theorem logIncompleteGamma_succ_add_one (ℓ : ℕ) (s : ℂ) {a : ℝ} (ha : 0 < a) :
    logIncompleteGamma (ℓ + 1) (s + 1) a =
      s * logIncompleteGamma (ℓ + 1) s a + (ℓ + 1 : ℂ) * logIncompleteGamma ℓ s a +
        (a : ℂ) ^ s * (Real.log a : ℂ) ^ (ℓ + 1) * (Real.exp (-a) : ℂ) := by
  have hapow : ∀ w : ℂ,
      HasDerivAt (fun z : ℂ ↦ (a : ℂ) ^ z) ((a : ℂ) ^ w * (Real.log a : ℂ)) w := by
    intro w
    have hlin : HasDerivAt (fun z : ℂ ↦ (Real.log a : ℂ) * z) (Real.log a : ℂ) w := by
      convert ((hasDerivAt_id' w).const_mul (Real.log a : ℂ)) using 1
      ring
    have h := hlin.cexp
    simp_rw [← ofReal_cpow_eq_exp ha] at h
    exact h
  induction ℓ generalizing s with
  | zero =>
    have hlhs : HasDerivAt (fun z : ℂ ↦ logIncompleteGamma 0 (z + 1) a)
        (logIncompleteGamma 1 (s + 1) a) s := by
      have hcomp := (hasDerivAt_logIncompleteGamma 0 (s + 1) ha).comp s
        ((hasDerivAt_id' s).add_const (1 : ℂ))
      simpa only [Function.comp_def, mul_one] using hcomp
    have hrhs : HasDerivAt
        (fun z : ℂ ↦ z * logIncompleteGamma 0 z a + (a : ℂ) ^ z * (Real.exp (-a) : ℂ))
        ((1 * logIncompleteGamma 0 s a + s * logIncompleteGamma 1 s a) +
          ((a : ℂ) ^ s * (Real.log a : ℂ)) * (Real.exp (-a) : ℂ)) s :=
      ((hasDerivAt_id' s).mul (hasDerivAt_logIncompleteGamma 0 s ha)).add
        ((hapow s).mul_const (Real.exp (-a) : ℂ))
    have heq := hlhs.unique (hrhs.congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ logIncompleteGamma_zero_add_one z ha))
    rw [heq]
    push_cast
    ring
  | succ ℓ ih =>
    have hlhs : HasDerivAt (fun z : ℂ ↦ logIncompleteGamma (ℓ + 1) (z + 1) a)
        (logIncompleteGamma (ℓ + 2) (s + 1) a) s := by
      have hcomp := (hasDerivAt_logIncompleteGamma (ℓ + 1) (s + 1) ha).comp s
        ((hasDerivAt_id' s).add_const (1 : ℂ))
      simpa only [Function.comp_def, mul_one] using hcomp
    have hrhs : HasDerivAt
        (fun z : ℂ ↦
          z * logIncompleteGamma (ℓ + 1) z a + (ℓ + 1 : ℂ) * logIncompleteGamma ℓ z a +
            (a : ℂ) ^ z * (Real.log a : ℂ) ^ (ℓ + 1) * (Real.exp (-a) : ℂ))
        (((1 * logIncompleteGamma (ℓ + 1) s a + s * logIncompleteGamma (ℓ + 2) s a) +
            (ℓ + 1 : ℂ) * logIncompleteGamma (ℓ + 1) s a) +
          (((a : ℂ) ^ s * (Real.log a : ℂ)) * (Real.log a : ℂ) ^ (ℓ + 1)) *
            (Real.exp (-a) : ℂ)) s :=
      (((hasDerivAt_id' s).mul (hasDerivAt_logIncompleteGamma (ℓ + 1) s ha)).add
        ((hasDerivAt_logIncompleteGamma ℓ s ha).const_mul (ℓ + 1 : ℂ))).add
        (((hapow s).mul_const ((Real.log a : ℂ) ^ (ℓ + 1))).mul_const (Real.exp (-a) : ℂ))
    have heq := hlhs.unique (hrhs.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ih z))
    rw [heq, pow_succ (Real.log a : ℂ) (ℓ + 1)]
    push_cast
    ring

end PaperLib.Complex

namespace PaperLib.Real

open _root_.Real

/-- Real logarithmic shape-shift recurrence: for every `ℓ : ℕ`, `s : ℝ`, and `0 < a`,
`Γ_{ℓ + 1}(s + 1, a) = s * Γ_{ℓ + 1}(s, a) + (ℓ + 1) * Γ_ℓ(s, a)`
`+ a ^ s * (log a) ^ (ℓ + 1) * exp (-a)`. -/
theorem logIncompleteGamma_succ_add_one (ℓ : ℕ) (s : ℝ) {a : ℝ} (ha : 0 < a) :
    logIncompleteGamma (ℓ + 1) (s + 1) a =
      s * logIncompleteGamma (ℓ + 1) s a + (ℓ + 1 : ℝ) * logIncompleteGamma ℓ s a +
        a ^ s * (Real.log a) ^ (ℓ + 1) * Real.exp (-a) := by
  have h := Complex.logIncompleteGamma_succ_add_one ℓ (s : ℂ) ha
  have hcast : ((logIncompleteGamma (ℓ + 1) (s + 1) a : ℝ) : ℂ) =
      ((s * logIncompleteGamma (ℓ + 1) s a + (ℓ + 1 : ℝ) * logIncompleteGamma ℓ s a +
        a ^ s * (Real.log a) ^ (ℓ + 1) * Real.exp (-a) : ℝ) : ℂ) := by
    push_cast
    rw [Complex.ofReal_cpow ha.le]
    simpa using h
  exact Complex.ofReal_injective hcast

end PaperLib.Real

/-! ### Scaled Laplace-tail integral identities (`0 < c`) -/

namespace PaperLib.Complex

open _root_.Complex

private lemma scaled_logPow_integrand_eq (ℓ : ℕ) (s : ℂ) {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    (Real.exp (-(c * y)) : ℂ) * (Real.log y : ℂ) ^ ℓ * (y : ℂ) ^ (s - 1) =
      (c : ℂ) ^ (1 - s) * ∑ j ∈ Finset.range (ℓ + 1),
        (ℓ.choose j : ℂ) * (-(Real.log c : ℂ)) ^ (ℓ - j) *
          ((Real.exp (-(c * y)) : ℂ) * (Real.log (c * y) : ℂ) ^ j *
            ((c * y : ℝ) : ℂ) ^ (s - 1)) := by
  have hcy : 0 < c * y := mul_pos hc hy
  have hlog : (Real.log y : ℂ) = (Real.log (c * y) : ℂ) + (-(Real.log c : ℂ)) := by
    have hdiv : y = c * y / c := (mul_div_cancel_left₀ y hc.ne').symm
    conv_lhs => rw [hdiv, Real.log_div hcy.ne' hc.ne']
    push_cast
    ring
  have hpow : (Real.log y : ℂ) ^ ℓ =
      ∑ j ∈ Finset.range (ℓ + 1),
        (Real.log (c * y) : ℂ) ^ j * (-(Real.log c : ℂ)) ^ (ℓ - j) * (ℓ.choose j : ℂ) := by
    rw [hlog, add_pow]
  have hcpow : (c : ℂ) ^ (1 - s) * ((c * y : ℝ) : ℂ) ^ (s - 1) = (y : ℂ) ^ (s - 1) := by
    rw [ofReal_mul_cpow hc hy, ← mul_assoc, ← cpow_add _ _ (ofReal_ne_zero.2 hc.ne'),
      show (1 - s) + (s - 1) = 0 by ring, cpow_zero, one_mul]
  rw [hpow, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc
    (Real.exp (-(c * y)) : ℂ) *
        ((Real.log (c * y) : ℂ) ^ j * (-(Real.log c : ℂ)) ^ (ℓ - j) * (ℓ.choose j : ℂ)) *
        (y : ℂ) ^ (s - 1)
      = (ℓ.choose j : ℂ) * (-(Real.log c : ℂ)) ^ (ℓ - j) *
          (Real.exp (-(c * y)) : ℂ) * (Real.log (c * y) : ℂ) ^ j *
          ((c : ℂ) ^ (1 - s) * ((c * y : ℝ) : ℂ) ^ (s - 1)) := by
        rw [hcpow]
        ring
    _ = (c : ℂ) ^ (1 - s) *
          ((ℓ.choose j : ℂ) * (-(Real.log c : ℂ)) ^ (ℓ - j) *
            ((Real.exp (-(c * y)) : ℂ) * (Real.log (c * y) : ℂ) ^ j *
              ((c * y : ℝ) : ℂ) ^ (s - 1))) := by
        ring

/-- For every `ℓ : ℕ`, `s : ℂ`, and `0 < c`, the scaled logarithmic Laplace-tail integrand
`y ↦ (Real.exp (-(c * y)) : ℂ) * (Real.log y : ℂ) ^ ℓ * (y : ℂ) ^ (s - 1)` is integrable on
`(1, ∞)`. -/
theorem integrableOn_Ioi_one_exp_neg_mul_logPow_cpow (ℓ : ℕ) (s : ℂ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn
      (fun y : ℝ ↦ (Real.exp (-(c * y)) : ℂ) * (Real.log y : ℂ) ^ ℓ * (y : ℂ) ^ (s - 1))
      (Ioi 1) := by
  have hsum : IntegrableOn
      (fun y : ℝ ↦ (c : ℂ) ^ (1 - s) * ∑ j ∈ Finset.range (ℓ + 1),
        (ℓ.choose j : ℂ) * (-(Real.log c : ℂ)) ^ (ℓ - j) *
          ((Real.exp (-(c * y)) : ℂ) * (Real.log (c * y) : ℂ) ^ j *
            ((c * y : ℝ) : ℂ) ^ (s - 1)))
      (Ioi 1) := by
    refine Integrable.const_mul ?_ ((c : ℂ) ^ (1 - s))
    refine integrable_finsetSum _ fun j _ ↦ ?_
    refine Integrable.const_mul ?_ _
    exact (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * (Real.log u : ℂ) ^ j * (u : ℂ) ^ (s - 1)) 1 hc).2
      (by simpa only [mul_one] using integrableOn_logIncompleteGamma_integrand j s hc)
  exact hsum.congr_fun
    (fun y hy ↦ (scaled_logPow_integrand_eq ℓ s hc (zero_lt_one.trans hy)).symm)
    measurableSet_Ioi

/-- Binomial expansion of the scaled logarithmic Laplace-tail integral over `(1, ∞)`: for every
`ℓ : ℕ`, `s : ℂ`, and `0 < c`,
`∫ y in Set.Ioi 1, exp (-(c * y)) * (log y) ^ ℓ * y ^ (s - 1) =`
`c ^ (-s) * ∑ j ∈ Finset.range (ℓ + 1), (ℓ.choose j) * (-log c) ^ (ℓ - j) * Γ_j(s, c)`. -/
theorem integral_Ioi_one_exp_neg_mul_logPow_cpow (ℓ : ℕ) (s : ℂ) {c : ℝ} (hc : 0 < c) :
    ∫ y in Ioi (1 : ℝ), (Real.exp (-(c * y)) : ℂ) * (Real.log y : ℂ) ^ ℓ * (y : ℂ) ^ (s - 1) =
      (c : ℂ) ^ (-s) * ∑ j ∈ Finset.range (ℓ + 1),
        (ℓ.choose j : ℂ) * (-(Real.log c : ℂ)) ^ (ℓ - j) * logIncompleteGamma j s c := by
  have hcongr : ∫ y in Ioi (1 : ℝ),
        (Real.exp (-(c * y)) : ℂ) * (Real.log y : ℂ) ^ ℓ * (y : ℂ) ^ (s - 1) =
      ∫ y in Ioi (1 : ℝ), (c : ℂ) ^ (1 - s) * ∑ j ∈ Finset.range (ℓ + 1),
        (ℓ.choose j : ℂ) * (-(Real.log c : ℂ)) ^ (ℓ - j) *
          ((Real.exp (-(c * y)) : ℂ) * (Real.log (c * y) : ℂ) ^ j *
            ((c * y : ℝ) : ℂ) ^ (s - 1)) :=
    setIntegral_congr_fun measurableSet_Ioi fun y hy ↦
      scaled_logPow_integrand_eq ℓ s hc (zero_lt_one.trans hy)
  rw [hcongr, integral_const_mul]
  have hterm_int : ∀ j ∈ Finset.range (ℓ + 1), IntegrableOn
      (fun y : ℝ ↦ (ℓ.choose j : ℂ) * (-(Real.log c : ℂ)) ^ (ℓ - j) *
        ((Real.exp (-(c * y)) : ℂ) * (Real.log (c * y) : ℂ) ^ j *
          ((c * y : ℝ) : ℂ) ^ (s - 1))) (Ioi 1) := by
    intro j _
    refine Integrable.const_mul ?_ _
    exact (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * (Real.log u : ℂ) ^ j * (u : ℂ) ^ (s - 1)) 1 hc).2
      (by simpa only [mul_one] using integrableOn_logIncompleteGamma_integrand j s hc)
  rw [integral_finsetSum (Finset.range (ℓ + 1)) hterm_int]
  have hsum_eval : ∑ j ∈ Finset.range (ℓ + 1),
        ∫ y in Ioi (1 : ℝ), (ℓ.choose j : ℂ) * (-(Real.log c : ℂ)) ^ (ℓ - j) *
          ((Real.exp (-(c * y)) : ℂ) * (Real.log (c * y) : ℂ) ^ j *
            ((c * y : ℝ) : ℂ) ^ (s - 1)) =
      (c : ℂ)⁻¹ * ∑ j ∈ Finset.range (ℓ + 1),
        (ℓ.choose j : ℂ) * (-(Real.log c : ℂ)) ^ (ℓ - j) * logIncompleteGamma j s c := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul,
      integral_comp_mul_left_Ioi
        (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * (Real.log u : ℂ) ^ j * (u : ℂ) ^ (s - 1)) 1 hc,
      mul_one, ← logIncompleteGamma_eq_integral hc.le, Complex.real_smul, ofReal_inv]
    ring
  rw [hsum_eval, ← mul_assoc]
  congr 1
  rw [← cpow_neg_one (c : ℂ), ← cpow_add _ _ (ofReal_ne_zero.2 hc.ne')]
  congr 1
  ring

/-- Scaled Laplace-tail integral over `(1, ∞)`: for every `s : ℂ` and `0 < c`,
`∫ y in Set.Ioi 1, exp (-(c * y)) * y ^ (s - 1) = c ^ (-s) * Γ_0(s, c)`. -/
theorem integral_Ioi_one_exp_neg_mul_cpow (s : ℂ) {c : ℝ} (hc : 0 < c) :
    ∫ y in Ioi (1 : ℝ), (Real.exp (-(c * y)) : ℂ) * (y : ℂ) ^ (s - 1) =
      (c : ℂ) ^ (-s) * logIncompleteGamma 0 s c := by
  simpa only [pow_zero, mul_one, zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one,
    tsub_self, one_mul] using
    integral_Ioi_one_exp_neg_mul_logPow_cpow 0 s hc

/-- Scaled first-order logarithmic Laplace-tail integral over `(1, ∞)`: for every `s : ℂ` and
`0 < c`,
`∫ y in Set.Ioi 1, exp (-(c * y)) * log y * y ^ (s - 1) =`
`c ^ (-s) * (Γ_1(s, c) - log c * Γ_0(s, c))`. -/
theorem integral_Ioi_one_exp_neg_mul_log_mul_cpow (s : ℂ) {c : ℝ} (hc : 0 < c) :
    ∫ y in Ioi (1 : ℝ), (Real.exp (-(c * y)) : ℂ) * (Real.log y : ℂ) * (y : ℂ) ^ (s - 1) =
      (c : ℂ) ^ (-s) *
        (logIncompleteGamma 1 s c - (Real.log c : ℂ) * logIncompleteGamma 0 s c) := by
  have h := integral_Ioi_one_exp_neg_mul_logPow_cpow 1 s hc
  simp only [pow_one, Finset.sum_range_succ, Nat.choose_zero_right,
    Nat.choose_self, Nat.cast_one, tsub_zero, tsub_self, pow_zero, one_mul] at h
  rw [h]
  ring

end PaperLib.Complex

namespace PaperLib.Real

open _root_.Real

/-- For every `ℓ : ℕ`, `s : ℝ`, and `0 < c`, the real scaled logarithmic Laplace-tail integrand
`y ↦ Real.exp (-(c * y)) * (Real.log y) ^ ℓ * y ^ (s - 1)` is integrable on `(1, ∞)`. -/
theorem integrableOn_Ioi_one_exp_neg_mul_logPow_rpow (ℓ : ℕ) (s : ℝ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-(c * y)) * (Real.log y) ^ ℓ * y ^ (s - 1)) (Ioi 1) := by
  have h := (Complex.integrableOn_Ioi_one_exp_neg_mul_logPow_cpow ℓ (s : ℂ) hc).re
  refine IntegrableOn.congr_fun h ?_ measurableSet_Ioi
  intro y hy
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hcast : ((Real.exp (-(c * y)) * (Real.log y) ^ ℓ * y ^ (s - 1) : ℝ) : ℂ) =
      (Real.exp (-(c * y)) : ℂ) * (Real.log y : ℂ) ^ ℓ * (y : ℂ) ^ ((s : ℂ) - 1) := by
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_cpow hy0.le,
      Complex.ofReal_sub, Complex.ofReal_one]
  dsimp only
  rw [← hcast]
  exact RCLike.ofReal_re _

/-- Real binomial expansion of the scaled logarithmic Laplace-tail integral over `(1, ∞)` for
`0 < c`. -/
theorem integral_Ioi_one_exp_neg_mul_logPow_rpow (ℓ : ℕ) (s : ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ y in Ioi (1 : ℝ), Real.exp (-(c * y)) * (Real.log y) ^ ℓ * y ^ (s - 1) =
      c ^ (-s) * ∑ j ∈ Finset.range (ℓ + 1),
        (ℓ.choose j : ℝ) * (-Real.log c) ^ (ℓ - j) * logIncompleteGamma j s c := by
  have h := Complex.integral_Ioi_one_exp_neg_mul_logPow_cpow ℓ (s : ℂ) hc
  have hlhs : ((∫ y in Ioi (1 : ℝ),
        Real.exp (-(c * y)) * (Real.log y) ^ ℓ * y ^ (s - 1) : ℝ) : ℂ) =
      ∫ y in Ioi (1 : ℝ),
        (Real.exp (-(c * y)) : ℂ) * (Real.log y : ℂ) ^ ℓ * (y : ℂ) ^ ((s : ℂ) - 1) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hy0 : 0 < y := zero_lt_one.trans hy
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_cpow hy0.le,
      Complex.ofReal_sub, Complex.ofReal_one]
  refine Complex.ofReal_injective ?_
  rw [hlhs, h]
  push_cast
  rw [Complex.ofReal_cpow hc.le, Complex.ofReal_neg]
  simp_rw [Complex.ofReal_logIncompleteGamma]

/-- Real scaled first-order logarithmic Laplace-tail integral over `(1, ∞)` for `0 < c`:
`∫ y in Set.Ioi 1, exp (-(c * y)) * log y * y ^ (s - 1) =`
`c ^ (-s) * (Γ_1(s, c) - log c * Γ(s, c))`. -/
theorem integral_Ioi_one_exp_neg_mul_log_mul_rpow (s : ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ y in Ioi (1 : ℝ), Real.exp (-(c * y)) * Real.log y * y ^ (s - 1) =
      c ^ (-s) * (logIncompleteGamma 1 s c - Real.log c * upperIncompleteGamma s c) := by
  have h := integral_Ioi_one_exp_neg_mul_logPow_rpow 1 s hc
  simp only [pow_one, Finset.sum_range_succ, Nat.choose_zero_right,
    Nat.choose_self, Nat.cast_one, tsub_zero, tsub_self, pow_zero, one_mul,
    logIncompleteGamma_zero] at h
  rw [h]
  ring

end PaperLib.Real

/-! ### Large-cutoff asymptotics as `a → ∞` -/

namespace PaperLib.Complex

open _root_.Complex

private lemma indicator_Ioi_zero_comp_add_left (g : ℝ → ℂ) (a : ℝ) :
    (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ g (a + t)) =
      fun t : ℝ ↦ (Ioi a).indicator g (t + a) := by
  ext t
  by_cases ht : (0 : ℝ) < t
  · have hta : a < t + a := by linarith
    rw [indicator_of_mem (mem_Ioi.2 ht), indicator_of_mem (mem_Ioi.2 hta), add_comm]
  · have hta : ¬ a < t + a := by linarith
    rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht),
      indicator_of_notMem (show t + a ∉ Ioi a from hta)]

private lemma integral_Ioi_zero_comp_add_left (g : ℝ → ℂ) (a : ℝ) :
    ∫ t in Ioi (0 : ℝ), g (a + t) = ∫ y in Ioi a, g y := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    indicator_Ioi_zero_comp_add_left]
  exact integral_add_right_eq_self ((Ioi a).indicator g) a

private lemma shifted_logIncompleteGamma_eq (ℓ : ℕ) (s : ℂ) {a : ℝ} (ha : Real.exp 1 ≤ a) :
    logIncompleteGamma ℓ s a =
      (∫ t in Ioi (0 : ℝ),
        (Real.exp (-t) : ℂ) *
          (1 + (Real.log (1 + t / a) : ℂ) / (Real.log a : ℂ)) ^ ℓ *
          ((1 + t / a : ℝ) : ℂ) ^ (s - 1)) *
        ((a : ℂ) ^ (s - 1) * (Real.log a : ℂ) ^ ℓ * (Real.exp (-a) : ℂ)) := by
  have ha1 : 1 < a :=
    lt_of_lt_of_le (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]) ha
  have ha0 : 0 < a := zero_lt_one.trans ha1
  have hloga : 1 ≤ Real.log a := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) ha
  have hloga_ne : (Real.log a : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (zero_lt_one.trans_le hloga).ne'
  rw [logIncompleteGamma_eq_integral ha0.le, ← integral_Ioi_zero_comp_add_left,
    ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have h1ta : 0 < 1 + t / a := by positivity
  have hat_eq : a + t = a * (1 + t / a) := by field_simp [ha0.ne']
  have hexp : (Real.exp (-(a + t)) : ℂ) = (Real.exp (-a) : ℂ) * (Real.exp (-t) : ℂ) := by
    rw [show -(a + t) = -a + -t by ring, Real.exp_add, ofReal_mul]
  have hlog : (Real.log (a + t) : ℂ) ^ ℓ =
      (Real.log a : ℂ) ^ ℓ * (1 + (Real.log (1 + t / a) : ℂ) / (Real.log a : ℂ)) ^ ℓ := by
    rw [← mul_pow]
    congr 1
    rw [hat_eq, Real.log_mul ha0.ne' h1ta.ne', ofReal_add, mul_add, mul_one,
      mul_div_cancel₀ _ hloga_ne]
  have hcpow : ((a + t : ℝ) : ℂ) ^ (s - 1) =
      (a : ℂ) ^ (s - 1) * ((1 + t / a : ℝ) : ℂ) ^ (s - 1) := by
    rw [hat_eq, ofReal_mul_cpow ha0 h1ta]
  rw [hexp, hlog, hcpow]
  ring

private lemma tendsto_shifted_factor_one (ℓ : ℕ) (s : ℂ) :
    Tendsto
      (fun a : ℝ ↦ ∫ t in Ioi (0 : ℝ),
        (Real.exp (-t) : ℂ) *
          (1 + (Real.log (1 + t / a) : ℂ) / (Real.log a : ℂ)) ^ ℓ *
          ((1 + t / a : ℝ) : ℂ) ^ (s - 1))
      atTop (𝓝 1) := by
  let F : ℝ → ℝ → ℂ := fun a t ↦
    (Real.exp (-t) : ℂ) *
      (1 + (Real.log (1 + t / a) : ℂ) / (Real.log a : ℂ)) ^ ℓ *
      ((1 + t / a : ℝ) : ℂ) ^ (s - 1)
  let m : ℝ := max (s.re - 1) 0
  let bound : ℝ → ℝ := fun t ↦ (1 + t) ^ (m + (ℓ : ℝ)) * t ^ 0 * Real.exp (-(1 * t))
  have hF_meas : ∀ᶠ a : ℝ in atTop, AEStronglyMeasurable (F a) (volume.restrict (Ioi 0)) := by
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with a ha
    have ha0 : 0 < a := lt_of_lt_of_le (Real.exp_pos 1) ha
    have hcont : ContinuousOn
        (fun t : ℝ ↦ (Real.exp (-t) : ℂ) *
          (1 + (Real.log (1 + t / a) : ℂ) / (Real.log a : ℂ)) ^ ℓ *
          Complex.exp ((Real.log (1 + t / a) : ℂ) * (s - 1))) (Ioi 0) := by
      intro t (ht : 0 < t)
      have h1ta : (1 + t / a) ≠ 0 := (by positivity : 0 < 1 + t / a).ne'
      have haff : ContinuousAt (fun u : ℝ ↦ 1 + u / a) t :=
        (continuous_const.add (continuous_id.div_const a)).continuousAt
      have hlog : ContinuousAt (fun u : ℝ ↦ (Real.log (1 + u / a) : ℂ)) t :=
        continuous_ofReal.continuousAt.comp (haff.log h1ta)
      exact ((((continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousAt.mul
        ((continuousAt_const.add (hlog.div_const (Real.log a : ℂ))).pow ℓ)).mul
        (Complex.continuous_exp.continuousAt.comp
          (hlog.mul continuousAt_const)))).continuousWithinAt
    exact (hcont.congr fun t (ht : 0 < t) ↦ by
      dsimp only [F]
      rw [ofReal_cpow_eq_exp (by positivity : 0 < 1 + t / a)]).aestronglyMeasurable
      measurableSet_Ioi
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) :=
    Real.integrableOn_one_add_rpow_mul_pow_exp_neg 0 (m + (ℓ : ℝ)) zero_lt_one
  have h_bound : ∀ᶠ a : ℝ in atTop, ∀ᵐ t ∂volume.restrict (Ioi 0), ‖F a t‖ ≤ bound t := by
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with a ha
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have ha1 : 1 ≤ a := (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)] :
      1 ≤ Real.exp 1).trans ha
    have ha0 : 0 < a := zero_lt_one.trans_le ha1
    have hloga : 1 ≤ Real.log a := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) ha
    have hta_le : t / a ≤ t := div_le_self ht.le ha1
    have h1ta_ge : 1 ≤ 1 + t / a := le_add_of_nonneg_right (by positivity)
    have h1ta_pos : 0 < 1 + t / a := zero_lt_one.trans_le h1ta_ge
    have hlog_nonneg : 0 ≤ Real.log (1 + t / a) := Real.log_nonneg h1ta_ge
    have hlog_le : Real.log (1 + t / a) ≤ t := by
      have hsub := Real.log_le_sub_one_of_pos h1ta_pos
      linarith
    have hdiv_nonneg : 0 ≤ Real.log (1 + t / a) / Real.log a :=
      div_nonneg hlog_nonneg (zero_le_one.trans hloga)
    have hdiv_le : Real.log (1 + t / a) / Real.log a ≤ t :=
      (div_le_iff₀ (zero_lt_one.trans_le hloga)).2
        (hlog_le.trans (le_mul_of_one_le_right ht.le hloga))
    have hlog_factor : ‖(1 + (Real.log (1 + t / a) : ℂ) / (Real.log a : ℂ)) ^ ℓ‖ ≤
        (1 + t) ^ (ℓ : ℝ) := by
      have hcast : (1 + (Real.log (1 + t / a) : ℂ) / (Real.log a : ℂ)) =
          ((1 + Real.log (1 + t / a) / Real.log a : ℝ) : ℂ) := by push_cast; rfl
      rw [norm_pow, hcast, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity) (by linarith) ℓ
    have hcpow_factor : ‖((1 + t / a : ℝ) : ℂ) ^ (s - 1)‖ ≤ (1 + t) ^ m := by
      rw [norm_cpow_eq_rpow_re_of_pos h1ta_pos, sub_re, one_re]
      calc
        (1 + t / a) ^ (s.re - 1) ≤ (1 + t / a) ^ m :=
          Real.rpow_le_rpow_of_exponent_le h1ta_ge (le_max_left _ _)
        _ ≤ (1 + t) ^ m :=
          Real.rpow_le_rpow h1ta_pos.le (by linarith) (le_max_right _ _)
    calc
      ‖F a t‖ = Real.exp (-t) *
          ‖(1 + (Real.log (1 + t / a) : ℂ) / (Real.log a : ℂ)) ^ ℓ‖ *
          ‖((1 + t / a : ℝ) : ℂ) ^ (s - 1)‖ := by
        dsimp only [F]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      _ ≤ Real.exp (-t) * (1 + t) ^ (ℓ : ℝ) * (1 + t) ^ m := by
        gcongr
      _ = bound t := by
        dsimp only [bound]
        rw [pow_zero, mul_one, one_mul, Real.rpow_add (by positivity : 0 < 1 + t)]
        ring
  have h_lim : ∀ᵐ t ∂volume.restrict (Ioi 0),
      Tendsto (fun a : ℝ ↦ F a t) atTop (𝓝 (Real.exp (-t) : ℂ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hta0 : Tendsto (fun a : ℝ ↦ t / a) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h1ta1 : Tendsto (fun a : ℝ ↦ 1 + t / a) atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add hta0
    have hlog0 : Tendsto (fun a : ℝ ↦ Real.log (1 + t / a)) atTop (𝓝 0) := by
      have h := (Real.continuousAt_log one_ne_zero).tendsto.comp h1ta1
      simpa only [Function.comp_def, Real.log_one] using h
    have hquot0 : Tendsto (fun a : ℝ ↦ Real.log (1 + t / a) / Real.log a) atTop (𝓝 0) :=
      hlog0.div_atTop Real.tendsto_log_atTop
    have hfactor1 : Tendsto
        (fun a : ℝ ↦ (1 + (Real.log (1 + t / a) : ℂ) / (Real.log a : ℂ)) ^ ℓ)
        atTop (𝓝 1) := by
      have hqC : Tendsto
          (fun a : ℝ ↦ (1 + (Real.log (1 + t / a) : ℂ) / (Real.log a : ℂ)))
          atTop (𝓝 1) := by
        have h := continuous_ofReal.continuousAt.tendsto.comp
          ((tendsto_const_nhds (x := (1 : ℝ))).add hquot0)
        simpa only [Function.comp_def, add_zero, ofReal_one, ofReal_add, ofReal_div] using h
      simpa only [one_pow] using hqC.pow ℓ
    have hfactor2 : Tendsto (fun a : ℝ ↦ ((1 + t / a : ℝ) : ℂ) ^ (s - 1)) atTop (𝓝 1) := by
      have hexp : Tendsto
          (fun a : ℝ ↦ Complex.exp ((Real.log (1 + t / a) : ℂ) * (s - 1)))
          atTop (𝓝 1) := by
        have hlin : Tendsto (fun a : ℝ ↦ (Real.log (1 + t / a) : ℂ) * (s - 1)) atTop (𝓝 0) := by
          have hc := (continuous_ofReal.continuousAt.tendsto.comp hlog0).mul_const (s - 1)
          simpa only [Function.comp_def, ofReal_zero, zero_mul] using hc
        have he := Complex.continuous_exp.continuousAt.tendsto.comp hlin
        simpa only [Function.comp_def, Complex.exp_zero] using he
      refine hexp.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      exact (ofReal_cpow_eq_exp (by positivity : 0 < 1 + t / a) (s - 1)).symm
    have hprod := ((tendsto_const_nhds (x := (Real.exp (-t) : ℂ))).mul hfactor1).mul hfactor2
    simpa only [F, mul_one] using hprod
  have hdct := tendsto_integral_filter_of_dominated_convergence bound hF_meas h_bound hbound_int
    h_lim
  have hint_one : ∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) = 1 := by
    have hreal : ∫ t in Ioi (0 : ℝ), Real.exp (-t) = 1 := by
      have h1 := Real.upperIncompleteGamma_one_zero
      rw [Real.upperIncompleteGamma_eq_integral le_rfl] at h1
      simpa only [sub_self, Real.rpow_zero, one_mul] using h1
    rw [integral_complex_ofReal, hreal, ofReal_one]
  simpa only [F, hint_one] using hdct

/-- Asymptotic equivalence of `Complex.logIncompleteGamma` at `+∞`: for every `ℓ : ℕ` and `s : ℂ`,
`Γ_ℓ(s, a) ~ a ^ (s - 1) * (log a) ^ ℓ * exp (-a)` as `a → ∞`. -/
theorem isEquivalent_logIncompleteGamma_atTop (ℓ : ℕ) (s : ℂ) :
    (fun a : ℝ ↦ logIncompleteGamma ℓ s a) ~[atTop]
      (fun a : ℝ ↦ (a : ℂ) ^ (s - 1) * (Real.log a : ℂ) ^ ℓ * (Real.exp (-a) : ℂ)) := by
  rw [isEquivalent_iff_exists_eq_mul]
  refine ⟨fun a : ℝ ↦ ∫ t in Ioi (0 : ℝ),
      (Real.exp (-t) : ℂ) *
        (1 + (Real.log (1 + t / a) : ℂ) / (Real.log a : ℂ)) ^ ℓ *
        ((1 + t / a : ℝ) : ℂ) ^ (s - 1),
    tendsto_shifted_factor_one ℓ s, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with a ha
  exact shifted_logIncompleteGamma_eq ℓ s ha

end PaperLib.Complex

namespace PaperLib.Real

open _root_.Real

/-- Asymptotic equivalence of `Real.logIncompleteGamma` at `+∞`: for every `ℓ : ℕ` and `s : ℝ`,
`Γ_ℓ(s, a) ~ a ^ (s - 1) * (log a) ^ ℓ * exp (-a)` as `a → ∞`. -/
theorem isEquivalent_logIncompleteGamma_atTop (ℓ : ℕ) (s : ℝ) :
    (fun a : ℝ ↦ logIncompleteGamma ℓ s a) ~[atTop]
      (fun a : ℝ ↦ a ^ (s - 1) * (Real.log a) ^ ℓ * Real.exp (-a)) := by
  have hC := (Complex.isEquivalent_logIncompleteGamma_atTop ℓ (s : ℂ)).isLittleO
  refine IsLittleO.isEquivalent ?_
  rw [isLittleO_iff] at hC ⊢
  intro ε hε
  filter_upwards [hC hε, eventually_gt_atTop (0 : ℝ)] with a ha ha0
  have hsub : ((logIncompleteGamma ℓ s a -
        a ^ (s - 1) * (Real.log a) ^ ℓ * Real.exp (-a) : ℝ) : ℂ) =
      Complex.logIncompleteGamma ℓ (s : ℂ) a -
        (a : ℂ) ^ ((s : ℂ) - 1) * (Real.log a : ℂ) ^ ℓ * (Real.exp (-a) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_logIncompleteGamma, Complex.ofReal_mul,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_cpow ha0.le,
      Complex.ofReal_sub, Complex.ofReal_one]
  have hrhs : ((a ^ (s - 1) * (Real.log a) ^ ℓ * Real.exp (-a) : ℝ) : ℂ) =
      (a : ℂ) ^ ((s : ℂ) - 1) * (Real.log a : ℂ) ^ ℓ * (Real.exp (-a) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_cpow ha0.le,
      Complex.ofReal_sub, Complex.ofReal_one]
  dsimp only [Pi.sub_apply] at ha ⊢
  rw [← hsub, ← hrhs, Complex.norm_real, Complex.norm_real] at ha
  exact ha

/-- Asymptotic equivalence of `Real.upperIncompleteGamma` at `+∞` (NIST DLMF 8.11.2): for every
`s : ℝ`, `Γ(s, a) ~ a ^ (s - 1) * exp (-a)` as `a → ∞`. -/
theorem isEquivalent_upperIncompleteGamma_atTop (s : ℝ) :
    (fun a : ℝ ↦ upperIncompleteGamma s a) ~[atTop]
      (fun a : ℝ ↦ a ^ (s - 1) * Real.exp (-a)) := by
  simpa only [logIncompleteGamma_zero, pow_zero, mul_one] using
    isEquivalent_logIncompleteGamma_atTop 0 s

end PaperLib.Real

/-! ### Explicit exponential tail bounds (`1 ≤ a`) and concrete evaluation witnesses -/

namespace PaperLib.Complex

open _root_.Complex

/-- Explicit quantitative tail bound for `Complex.logIncompleteGamma`: for every `ℓ : ℕ`, `s : ℂ`,
and `1 ≤ a`, `‖Complex.logIncompleteGamma ℓ s a‖` is bounded by
`Real.scaledUpperGamma (s.re + ℓ) (1 / 2) * Real.exp (-a / 2)`. -/
theorem norm_logIncompleteGamma_le_mul_exp_neg_half (ℓ : ℕ) (s : ℂ) {a : ℝ} (ha : 1 ≤ a) :
    ‖logIncompleteGamma ℓ s a‖ ≤
      Real.scaledUpperGamma (s.re + (ℓ : ℝ)) (1 / 2) * Real.exp (-a / 2) := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  rw [logIncompleteGamma_eq_integral ha0.le]
  have hint_norm : IntegrableOn
      (fun y : ℝ ↦ ‖(Real.exp (-y) : ℂ) * (Real.log y : ℂ) ^ ℓ * (y : ℂ) ^ (s - 1)‖) (Ioi a) :=
    (integrableOn_logIncompleteGamma_integrand ℓ s ha0).norm
  have hint_half_one : IntegrableOn
      (fun y : ℝ ↦ y ^ (s.re + (ℓ : ℝ) - 1) * Real.exp (-((1 / 2 : ℝ) * y))) (Ioi 1) :=
    Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (by positivity : (0 : ℝ) < 1 / 2) zero_lt_one
  have hint_half_a : IntegrableOn
      (fun y : ℝ ↦ Real.exp (-a / 2) *
        (y ^ (s.re + (ℓ : ℝ) - 1) * Real.exp (-((1 / 2 : ℝ) * y)))) (Ioi a) :=
    (hint_half_one.mono_set (Ioi_subset_Ioi ha)).const_mul (Real.exp (-a / 2))
  calc
    ‖∫ y in Ioi a, (Real.exp (-y) : ℂ) * (Real.log y : ℂ) ^ ℓ * (y : ℂ) ^ (s - 1)‖
      ≤ ∫ y in Ioi a, ‖(Real.exp (-y) : ℂ) * (Real.log y : ℂ) ^ ℓ * (y : ℂ) ^ (s - 1)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y in Ioi a, Real.exp (-a / 2) *
          (y ^ (s.re + (ℓ : ℝ) - 1) * Real.exp (-((1 / 2 : ℝ) * y))) := by
        refine setIntegral_mono_on hint_norm hint_half_a measurableSet_Ioi fun y (hy : a < y) ↦ ?_
        have hy1 : 1 ≤ y := ha.trans hy.le
        have hy0 : 0 < y := zero_lt_one.trans_le hy1
        have hlog0 : 0 ≤ (Real.log y) ^ ℓ := pow_nonneg (Real.log_nonneg hy1) ℓ
        rw [norm_logIncompleteGamma_integrand ℓ s hy0,
          Real.norm_of_nonneg
            (mul_nonneg (mul_nonneg (Real.exp_nonneg _) hlog0) (Real.rpow_nonneg hy0.le _))]
        have hexp_split : Real.exp (-y) ≤ Real.exp (-a / 2) * Real.exp (-((1 / 2 : ℝ) * y)) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith)
        calc
          Real.exp (-y) * (Real.log y) ^ ℓ * y ^ (s.re - 1)
            ≤ (Real.exp (-a / 2) * Real.exp (-((1 / 2 : ℝ) * y))) *
                y ^ (ℓ : ℝ) * y ^ (s.re - 1) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hexp_split (Real.log_pow_le_rpow_of_one_le ℓ hy1) hlog0
                  (by positivity))
                (Real.rpow_nonneg hy0.le _)
          _ = Real.exp (-a / 2) *
                (y ^ (s.re + (ℓ : ℝ) - 1) * Real.exp (-((1 / 2 : ℝ) * y))) := by
              rw [mul_assoc, mul_assoc, ← Real.rpow_add hy0,
                show (ℓ : ℝ) + (s.re - 1) = s.re + (ℓ : ℝ) - 1 by ring]
              ring
    _ = Real.exp (-a / 2) *
          ∫ y in Ioi a, y ^ (s.re + (ℓ : ℝ) - 1) * Real.exp (-((1 / 2 : ℝ) * y)) :=
        integral_const_mul _ _
    _ ≤ Real.exp (-a / 2) *
          ∫ y in Ioi (1 : ℝ), y ^ (s.re + (ℓ : ℝ) - 1) * Real.exp (-((1 / 2 : ℝ) * y)) := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_half_one ?_ ?_)
          (Real.exp_nonneg _)
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
          exact mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans hy).le _) (Real.exp_nonneg _)
        · exact Eventually.of_forall (Ioi_subset_Ioi ha)
    _ = Real.scaledUpperGamma (s.re + (ℓ : ℝ)) (1 / 2) * Real.exp (-a / 2) := by
        rw [Real.integral_Ioi_one_rpow_mul_exp_neg_mul (s.re + (ℓ : ℝ))
          (by positivity : (0 : ℝ) < 1 / 2), mul_comm]

/-- Exponential tail bound for `Complex.logIncompleteGamma`: for every `ℓ : ℕ` and `s : ℂ`, there
exists `C > 0` such that `‖Complex.logIncompleteGamma ℓ s a‖ ≤ C * Real.exp (-a / 2)` for all
`a ≥ 1`. -/
theorem exists_norm_logIncompleteGamma_le_exp_neg_half (ℓ : ℕ) (s : ℂ) :
    ∃ C > 0, ∀ a ≥ 1, ‖logIncompleteGamma ℓ s a‖ ≤ C * Real.exp (-a / 2) :=
  ⟨Real.scaledUpperGamma (s.re + (ℓ : ℝ)) (1 / 2),
    Real.scaledUpperGamma_pos (s.re + (ℓ : ℝ)) (by positivity),
    fun _ ha ↦ norm_logIncompleteGamma_le_mul_exp_neg_half ℓ s ha⟩

/-- For `0 ≤ a`, `Complex.logIncompleteGamma 0 1 a = Complex.exp (-a)`. -/
@[simp, grind =]
theorem logIncompleteGamma_zero_one_left {a : ℝ} (ha : 0 ≤ a) :
    logIncompleteGamma 0 1 a = Complex.exp (-a) := by
  have h := ofReal_upperIncompleteGamma_eq_logIncompleteGamma_zero 1 a
  rw [ofReal_one, Real.upperIncompleteGamma_one_left ha, ofReal_exp, ofReal_neg] at h
  exact h.symm

/-- Concrete evaluation `Complex.logIncompleteGamma 0 1 0 = 1`. -/
theorem logIncompleteGamma_zero_one_zero : logIncompleteGamma 0 1 0 = 1 := by
  rw [logIncompleteGamma_zero_one_left le_rfl, ofReal_zero, neg_zero, Complex.exp_zero]

/-- Concrete evaluation `Complex.logIncompleteGamma 0 1 1 = Complex.exp (-1)`. -/
theorem logIncompleteGamma_zero_one_one : logIncompleteGamma 0 1 1 = Complex.exp (-1) := by
  simp [logIncompleteGamma_zero_one_left zero_le_one]

/-- Concrete evaluation `Complex.logIncompleteGamma 1 1 1 = Complex.logIncompleteGamma 0 0 1`
(the exponential integral `E₁(1)`). -/
theorem logIncompleteGamma_one_one_one :
    logIncompleteGamma 1 1 1 = logIncompleteGamma 0 0 1 := by
  have h := logIncompleteGamma_succ_add_one 0 0 zero_lt_one
  simpa [Real.log_one] using h

end PaperLib.Complex

namespace PaperLib.Real

open _root_.Real

/-- For `1 ≤ a` and every `ℓ : ℕ` and `s : ℝ`, `Real.logIncompleteGamma ℓ s a` is strictly
positive. -/
theorem logIncompleteGamma_pos_of_one_le (ℓ : ℕ) (s : ℝ) {a : ℝ} (ha : 1 ≤ a) :
    0 < logIncompleteGamma ℓ s a := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  rw [logIncompleteGamma_eq_integral ha0.le]
  have hf : ∀ y ∈ Ioi a, 0 < Real.exp (-y) * (Real.log y) ^ ℓ * y ^ (s - 1) := by
    intro y hy
    have hy1 : 1 < y := lt_of_le_of_lt ha hy
    exact mul_pos (mul_pos (exp_pos _) (pow_pos (Real.log_pos hy1) ℓ))
      (rpow_pos_of_pos (zero_lt_one.trans hy1) _)
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
    (integrableOn_logIncompleteGamma_integrand ℓ s ha0)).2 ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using (hf y hy).le
  · have hsup :
        Function.support (fun y : ℝ ↦ Real.exp (-y) * (Real.log y) ^ ℓ * y ^ (s - 1)) ∩ Ioi a =
          Ioi a :=
      Set.ext fun y ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨(hf y h).ne', h⟩⟩
    rw [hsup, Real.volume_Ioi]
    exact ENNReal.zero_lt_top

/-- For `1 < a` and every `ℓ : ℕ` and `s : ℝ`, `Real.logIncompleteGamma ℓ s a` is strictly
positive. -/
theorem logIncompleteGamma_pos (ℓ : ℕ) (s : ℝ) {a : ℝ} (ha : 1 < a) :
    0 < logIncompleteGamma ℓ s a :=
  logIncompleteGamma_pos_of_one_le ℓ s ha.le

/-- For `1 ≤ a` and every `ℓ : ℕ` and `s : ℝ`, `0 ≤ Real.logIncompleteGamma ℓ s a`. -/
theorem logIncompleteGamma_nonneg_of_one_le (ℓ : ℕ) (s : ℝ) {a : ℝ} (ha : 1 ≤ a) :
    0 ≤ logIncompleteGamma ℓ s a :=
  (logIncompleteGamma_pos_of_one_le ℓ s ha).le

/-- Concrete evaluation `Real.logIncompleteGamma 1 1 1 = Real.upperIncompleteGamma 0 1`. -/
theorem logIncompleteGamma_one_one_one :
    logIncompleteGamma 1 1 1 = upperIncompleteGamma 0 1 := by
  have h := logIncompleteGamma_succ_add_one 0 0 zero_lt_one
  simpa [Real.log_one] using h

end PaperLib.Real

end
