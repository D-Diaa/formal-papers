module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Quantile

import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Standard Normal Survival Function, Mill's Ratio Bounds, and Survival Inverse

This module defines the standard normal upper-tail survival function
`ProbabilityTheory.stdGaussianSurv` and its inverse `ProbabilityTheory.stdGaussianSurvInv` on top
of Mathlib's `ProbabilityTheory.gaussianReal`, `ProbabilityTheory.gaussianPDFReal`, and
`ProbabilityTheory.cdf`, together with `TauCeti`'s Gaussian CDF, quantile, and error-function
theories.

## Main declarations

* `ProbabilityTheory.stdGaussianSurv`, `ProbabilityTheory.stdGaussianSurv_def`: the standard
  normal survival function $\bar{\Phi}(t) = 1 - \Phi(t)$.
* `ProbabilityTheory.stdGaussianSurv_eq_cdf_neg`, `ProbabilityTheory.stdGaussianSurv_eq_erfc`,
  `ProbabilityTheory.stdGaussianSurv_eq_measureReal_Ioi`, `ProbabilityTheory.stdGaussianSurv_zero`,
  `ProbabilityTheory.stdGaussianSurv_pos`, `ProbabilityTheory.stdGaussianSurv_lt_one`,
  `ProbabilityTheory.strictAnti_stdGaussianSurv`, `ProbabilityTheory.antitone_stdGaussianSurv`,
  `ProbabilityTheory.hasDerivAt_stdGaussianSurv`,
  `ProbabilityTheory.tendsto_stdGaussianSurv_atTop`,
  `ProbabilityTheory.tendsto_stdGaussianSurv_atBot`: representations, bounds, strict
  monotonicity, derivative, and endpoint limits of $\bar{\Phi}$.
* `ProbabilityTheory.stdGaussianSurv_le_half_exp`, `ProbabilityTheory.stdGaussianSurv_le_pdf_div`,
  `ProbabilityTheory.mul_pdf_div_one_add_sq_le_stdGaussianSurv`,
  `ProbabilityTheory.stdGaussianSurv_ge_exp_div`, `ProbabilityTheory.stdGaussianSurv_div_le`,
  `ProbabilityTheory.stdGaussianSurv_div_le_of_le`,
  `ProbabilityTheory.tendsto_stdGaussianSurv_div_atTop`: Chernoff and Mill's ratio upper and
  lower tail bounds, survival-ratio estimates, and asymptotic decay of tail ratios.
* `ProbabilityTheory.stdGaussianSurvInv`, `ProbabilityTheory.stdGaussianSurvInv_def`,
  `ProbabilityTheory.stdGaussianSurv_stdGaussianSurvInv`,
  `ProbabilityTheory.stdGaussianSurvInv_stdGaussianSurv`,
  `ProbabilityTheory.strictAntiOn_stdGaussianSurvInv`,
  `ProbabilityTheory.stdGaussianSurvInv_lt_iff`, `ProbabilityTheory.lt_stdGaussianSurvInv_iff`,
  `ProbabilityTheory.stdGaussianSurvInv_le_iff`, `ProbabilityTheory.le_stdGaussianSurvInv_iff`,
  `ProbabilityTheory.stdGaussianSurvInv_pos_iff`: the standard normal survival inverse
  $\bar{\Phi}^{-1}(u) = \sqrt{2}\,\mathrm{erfInv}(1 - 2u)$ on $(0, 1)$, its inverse identities,
  strict antitonicity, order-reversal equivalences, and positivity characterization.
-/

public section

noncomputable section

open MeasureTheory Filter ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Standard normal survival function -/

/-- The standard normal survival function $\bar{\Phi}(t) = 1 - \Phi(t)$, where $\Phi$ is the
cumulative distribution function of `gaussianReal 0 1`. -/
def stdGaussianSurv (t : ℝ) : ℝ :=
  1 - cdf (gaussianReal 0 1) t

/-- Defining formula for `ProbabilityTheory.stdGaussianSurv`. -/
theorem stdGaussianSurv_def (t : ℝ) :
    stdGaussianSurv t = 1 - cdf (gaussianReal 0 1) t := by
  rfl

/-- Symmetry of the standard normal survival function: $\bar{\Phi}(t) = \Phi(-t)$. -/
theorem stdGaussianSurv_eq_cdf_neg (t : ℝ) :
    stdGaussianSurv t = cdf (gaussianReal 0 1) (-t) := by
  rw [stdGaussianSurv_def, cdf_gaussianReal_zero_one_neg]

/-- Representation of the standard normal survival function via the complementary error function:
$\bar{\Phi}(t) = \frac{1}{2}\,\mathrm{erfc}(t / \sqrt{2})$. -/
theorem stdGaussianSurv_eq_erfc (t : ℝ) :
    stdGaussianSurv t = TauCeti.Real.erfc (t / Real.sqrt 2) / 2 := by
  rw [stdGaussianSurv_def, cdf_gaussianReal_zero_one, TauCeti.Real.erfc_def]
  ring

/-- The standard normal survival function at $t$ equals the real measure assigned to $(t, \infty)$
by `gaussianReal 0 1`. -/
theorem stdGaussianSurv_eq_measureReal_Ioi (t : ℝ) :
    stdGaussianSurv t = (gaussianReal 0 1).real (Set.Ioi t) := by
  rw [stdGaussianSurv_eq_cdf_neg, measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero t]
  simp only [zero_sub, NNReal.coe_one, Real.sqrt_one, div_one]

/-- Improper-integral representation of the standard normal survival function:
$\bar{\Phi}(t) = \int_t^\infty \phi(x)\,\mathrm{d}x$. -/
theorem stdGaussianSurv_eq_integral_Ioi (t : ℝ) :
    stdGaussianSurv t = ∫ x in Set.Ioi t, gaussianPDFReal 0 1 x := by
  rw [stdGaussianSurv_eq_cdf_neg, integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero t]
  simp only [zero_sub, NNReal.coe_one, Real.sqrt_one, div_one]

/-- Value of the standard normal survival function at the origin: $\bar{\Phi}(0) = 1 / 2$. -/
@[simp]
theorem stdGaussianSurv_zero : stdGaussianSurv 0 = 1 / 2 := by
  rw [stdGaussianSurv_def, cdf_gaussianReal_self 0 one_ne_zero]
  norm_num

/-- Reflection identity for the standard normal survival function:
$\bar{\Phi}(-t) = 1 - \bar{\Phi}(t)$. -/
theorem stdGaussianSurv_neg (t : ℝ) : stdGaussianSurv (-t) = 1 - stdGaussianSurv t := by
  rw [stdGaussianSurv_eq_cdf_neg, neg_neg, stdGaussianSurv_def]
  ring

/-- The standard normal survival function is strictly positive everywhere on $\mathbb{R}$. -/
theorem stdGaussianSurv_pos (t : ℝ) : 0 < stdGaussianSurv t := by
  rw [stdGaussianSurv_eq_cdf_neg]
  exact cdf_gaussianReal_pos 0 one_ne_zero (-t)

/-- The standard normal survival function is nonnegative everywhere on $\mathbb{R}$. -/
theorem stdGaussianSurv_nonneg (t : ℝ) : 0 ≤ stdGaussianSurv t :=
  (stdGaussianSurv_pos t).le

/-- The standard normal survival function is nowhere zero on $\mathbb{R}$. -/
theorem stdGaussianSurv_ne_zero (t : ℝ) : stdGaussianSurv t ≠ 0 :=
  (stdGaussianSurv_pos t).ne'

/-- The standard normal survival function is strictly less than $1$ everywhere on $\mathbb{R}$. -/
theorem stdGaussianSurv_lt_one (t : ℝ) : stdGaussianSurv t < 1 := by
  rw [stdGaussianSurv_eq_cdf_neg]
  exact cdf_gaussianReal_lt_one 0 one_ne_zero (-t)

/-- Every value of `ProbabilityTheory.stdGaussianSurv` lies in the open unit interval $(0, 1)$. -/
theorem stdGaussianSurv_mem_Ioo (t : ℝ) : stdGaussianSurv t ∈ Set.Ioo 0 1 :=
  ⟨stdGaussianSurv_pos t, stdGaussianSurv_lt_one t⟩

/-- The standard normal survival function is strictly decreasing on $\mathbb{R}$. -/
theorem strictAnti_stdGaussianSurv : StrictAnti stdGaussianSurv := fun _ _ hst ↦ by
  rw [stdGaussianSurv_def, stdGaussianSurv_def]
  exact sub_lt_sub_left (strictMono_cdf_gaussianReal 0 one_ne_zero hst) 1

/-- The standard normal survival function is antitone on $\mathbb{R}$. -/
theorem antitone_stdGaussianSurv : Antitone stdGaussianSurv :=
  strictAnti_stdGaussianSurv.antitone

/-- The standard normal survival function is differentiable at every $t \in \mathbb{R}$ with
derivative $-\phi(t)$. -/
theorem hasDerivAt_stdGaussianSurv (t : ℝ) :
    HasDerivAt stdGaussianSurv (-gaussianPDFReal 0 1 t) t := by
  have hfun : stdGaussianSurv = fun x ↦ 1 - cdf (gaussianReal 0 1) x := funext stdGaussianSurv_def
  rw [hfun]
  exact (hasDerivAt_cdf_gaussianReal 0 one_ne_zero t).const_sub 1

/-- The standard normal survival function is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_stdGaussianSurv : Continuous stdGaussianSurv :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_stdGaussianSurv t).continuousAt

/-- The standard normal survival function tends to $0$ as $t \to +\infty$. -/
theorem tendsto_stdGaussianSurv_atTop : Tendsto stdGaussianSurv atTop (𝓝 0) := by
  have h : Tendsto (fun t ↦ 1 - cdf (gaussianReal 0 1) t) atTop (𝓝 (1 - 1)) :=
    tendsto_const_nhds.sub (tendsto_cdf_atTop (gaussianReal 0 1))
  rw [sub_self] at h
  exact h.congr fun t ↦ (stdGaussianSurv_def t).symm

/-- The standard normal survival function tends to $1$ as $t \to -\infty$. -/
theorem tendsto_stdGaussianSurv_atBot : Tendsto stdGaussianSurv atBot (𝓝 1) := by
  have h : Tendsto (fun t ↦ 1 - cdf (gaussianReal 0 1) t) atBot (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_cdf_atBot (gaussianReal 0 1))
  rw [sub_zero] at h
  exact h.congr fun t ↦ (stdGaussianSurv_def t).symm

/-! ### Chernoff and Mill's ratio upper and lower bounds -/

private lemma gaussianPDFReal_zero_one_eq (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  rw [gaussianPDFReal_zero_one, neg_div]

private lemma gaussianPDFReal_zero_one_le (x : ℝ) :
    gaussianPDFReal 0 1 x ≤ (Real.sqrt (2 * π))⁻¹ := by
  rw [gaussianPDFReal_zero_one_eq]
  have hexp : Real.exp (-x ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  have hsp : 0 ≤ (Real.sqrt (2 * π))⁻¹ := by positivity
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hsp

private lemma tendsto_gaussianPDFReal_zero_one_div_atTop :
    Tendsto (fun t : ℝ ↦ gaussianPDFReal 0 1 t / t) atTop (𝓝 0) := by
  have hmaj : Tendsto (fun t : ℝ ↦ (Real.sqrt (2 * π))⁻¹ / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' ?_ ?_ hmaj
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact div_nonneg (gaussianPDFReal_nonneg 0 1 t) ht.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact div_le_div_of_nonneg_right (gaussianPDFReal_zero_one_le t) ht.le

/-- **Chernoff upper bound for the standard normal survival function**: for every $t \ge 0$,
$\bar{\Phi}(t) \le \frac{1}{2}\,e^{-t^2 / 2}$. -/
theorem stdGaussianSurv_le_half_exp {t : ℝ} (ht : 0 ≤ t) :
    stdGaussianSurv t ≤ (1 / 2) * Real.exp (-t ^ 2 / 2) := by
  have hshift : ∫ u in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 (t + u) =
      ∫ x in Set.Ioi t, gaussianPDFReal 0 1 x := by
    have hind : (fun u : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator (fun y ↦ gaussianPDFReal 0 1 (t + y)) u) =
        fun u : ℝ ↦ (Set.Ioi t).indicator (gaussianPDFReal 0 1) (t + u) := by
      ext u
      simp [Set.indicator, Set.mem_Ioi]
    rw [← integral_indicator measurableSet_Ioi, hind, ← integral_indicator measurableSet_Ioi]
    exact MeasureTheory.integral_add_left_eq_self
      (fun u ↦ (Set.Ioi t).indicator (gaussianPDFReal 0 1) u) t
  have hpoint : ∀ u ∈ Set.Ioi (0 : ℝ),
      gaussianPDFReal 0 1 (t + u) ≤ Real.exp (-t ^ 2 / 2) * gaussianPDFReal 0 1 u := by
    intro u hu
    rw [Set.mem_Ioi] at hu
    rw [gaussianPDFReal_zero_one_eq, gaussianPDFReal_zero_one_eq]
    have hmul_eq : Real.exp (-t ^ 2 / 2) * ((Real.sqrt (2 * π))⁻¹ * Real.exp (-u ^ 2 / 2)) =
        (Real.sqrt (2 * π))⁻¹ * (Real.exp (-t ^ 2 / 2) * Real.exp (-u ^ 2 / 2)) := by
      ring
    rw [hmul_eq, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have htu : 0 ≤ t * u := mul_nonneg ht hu.le
    linarith [show -(t + u) ^ 2 / 2 = -t ^ 2 / 2 + -u ^ 2 / 2 - t * u by ring]
  have hint1 : IntegrableOn (fun u ↦ gaussianPDFReal 0 1 (t + u)) (Set.Ioi (0 : ℝ)) := by
    have h := (integrable_gaussianPDFReal 0 1).comp_add_left t
    exact h.integrableOn
  have hint2 : IntegrableOn (fun u ↦ Real.exp (-t ^ 2 / 2) * gaussianPDFReal 0 1 u)
      (Set.Ioi (0 : ℝ)) :=
    ((integrable_gaussianPDFReal 0 1).const_mul (Real.exp (-t ^ 2 / 2))).integrableOn
  have hint_le : ∫ u in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 (t + u) ≤
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2 / 2) * gaussianPDFReal 0 1 u :=
    setIntegral_mono_on hint1 hint2 measurableSet_Ioi hpoint
  rw [stdGaussianSurv_eq_integral_Ioi, ← hshift]
  calc
    ∫ u in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 (t + u)
        ≤ ∫ u in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2 / 2) * gaussianPDFReal 0 1 u := hint_le
    _ = Real.exp (-t ^ 2 / 2) * ∫ u in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 u :=
      integral_const_mul _ _
    _ = Real.exp (-t ^ 2 / 2) * stdGaussianSurv 0 := by
      rw [← stdGaussianSurv_eq_integral_Ioi 0]
    _ = (1 / 2) * Real.exp (-t ^ 2 / 2) := by
      rw [stdGaussianSurv_zero, mul_comm]

/-- **Gordon upper bound for the standard normal survival function**: for every $t > 0$,
$\bar{\Phi}(t) \le \phi(t) / t$. -/
theorem stdGaussianSurv_le_pdf_div {t : ℝ} (ht : 0 < t) :
    stdGaussianSurv t ≤ gaussianPDFReal 0 1 t / t := by
  let g : ℝ → ℝ := fun x ↦ gaussianPDFReal 0 1 x / x - stdGaussianSurv x
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g (-gaussianPDFReal 0 1 x / x ^ 2) x := by
    intro x hx
    rw [Set.mem_Ioi] at hx
    have hquot : HasDerivAt (fun y ↦ gaussianPDFReal 0 1 y / y)
        ((-x * gaussianPDFReal 0 1 x * x - gaussianPDFReal 0 1 x * 1) / x ^ 2) x := by
      simpa only [sub_zero, NNReal.coe_one, div_one] using
        (hasDerivAt_gaussianPDFReal 0 1 x).fun_div (hasDerivAt_id' x) hx.ne'
    refine (hquot.sub (hasDerivAt_stdGaussianSurv x)).congr_deriv ?_
    have hx_ne : x ≠ 0 := hx.ne'
    field_simp
    ring
  have hmono : StrictMonoOn (fun x ↦ -g x) (Set.Ioi (0 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) ?_ ?_
    · intro x hx
      exact (hderiv x hx).fun_neg.continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(hderiv x hx).fun_neg.deriv, neg_div, neg_neg]
      rw [Set.mem_Ioi] at hx
      have hφ : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
      positivity
  have htend : Tendsto g atTop (𝓝 0) := by
    have h := tendsto_gaussianPDFReal_zero_one_div_atTop.sub tendsto_stdGaussianSurv_atTop
    simpa only [sub_zero] using h
  have hgt1_le : 0 ≤ g (t + 1) := by
    have hneg_tend : Tendsto (fun x ↦ -g x) atTop (𝓝 0) := by
      simpa only [neg_zero] using htend.neg
    have ht1_mem : t + 1 ∈ Set.Ioi (0 : ℝ) := by
      rw [Set.mem_Ioi]
      linarith
    have hle_neg : -g (t + 1) ≤ 0 :=
      ge_of_tendsto hneg_tend <| eventually_atTop.2 ⟨t + 1, fun y hy ↦
        hmono.monotoneOn ht1_mem (by rw [Set.mem_Ioi]; linarith) hy⟩
    linarith
  have hlt : -g t < -g (t + 1) :=
    hmono ht (by rw [Set.mem_Ioi]; linarith) (lt_add_one t)
  have hgt : 0 ≤ g t := by linarith
  exact sub_nonneg.mp hgt

/-- **Rational lower bound for the standard normal survival function**: for every
$t \in \mathbb{R}$, $\frac{t}{t^2 + 1}\,\phi(t) \le \bar{\Phi}(t)$. -/
theorem mul_pdf_div_one_add_sq_le_stdGaussianSurv (t : ℝ) :
    t / (t ^ 2 + 1) * gaussianPDFReal 0 1 t ≤ stdGaussianSurv t := by
  let h : ℝ → ℝ := fun x ↦ stdGaussianSurv x - x / (x ^ 2 + 1) * gaussianPDFReal 0 1 x
  have hderiv : ∀ x : ℝ,
      HasDerivAt h (-2 / (x ^ 2 + 1) ^ 2 * gaussianPDFReal 0 1 x) x := by
    intro x
    have hden_pos : x ^ 2 + 1 ≠ 0 := by positivity
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 + 1) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (1 : ℝ)
    have hrat : HasDerivAt (fun y : ℝ ↦ y / (y ^ 2 + 1))
        ((1 * (x ^ 2 + 1) - x * (2 * x)) / (x ^ 2 + 1) ^ 2) x :=
      (hasDerivAt_id' x).fun_div hsq hden_pos
    have hprod := hrat.fun_mul (hasDerivAt_gaussianPDFReal 0 1 x)
    refine ((hasDerivAt_stdGaussianSurv x).sub hprod).congr_deriv ?_
    simp only [sub_zero, NNReal.coe_one, div_one]
    field_simp
    ring
  have hmono : StrictMono (fun x ↦ -h x) := by
    refine strictMono_of_hasDerivAt_pos (fun x ↦ (hderiv x).fun_neg) fun x ↦ ?_
    have hφ : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
    have hneg_eq : -(-2 / (x ^ 2 + 1) ^ 2 * gaussianPDFReal 0 1 x) =
        2 / (x ^ 2 + 1) ^ 2 * gaussianPDFReal 0 1 x := by ring
    rw [hneg_eq]
    positivity
  have hprod_tend :
      Tendsto (fun x : ℝ ↦ x / (x ^ 2 + 1) * gaussianPDFReal 0 1 x) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ tendsto_gaussianPDFReal_zero_one_div_atTop
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact mul_nonneg (div_nonneg hx.le (by positivity)) (gaussianPDFReal_nonneg 0 1 x)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hrat_le : x / (x ^ 2 + 1) ≤ 1 / x := by
        rw [div_le_div_iff₀ (by positivity) hx]
        linarith
      rw [mul_comm, div_eq_mul_one_div (gaussianPDFReal 0 1 x) x]
      exact mul_le_mul_of_nonneg_left hrat_le (gaussianPDFReal_nonneg 0 1 x)
  have htend : Tendsto h atTop (𝓝 0) := by
    simpa only [sub_zero] using tendsto_stdGaussianSurv_atTop.sub hprod_tend
  have hneg_tend : Tendsto (fun x ↦ -h x) atTop (𝓝 0) := by
    simpa only [neg_zero] using htend.neg
  have hle_zero : -h t ≤ 0 :=
    ge_of_tendsto hneg_tend <| eventually_atTop.2 ⟨t, fun y hy ↦ hmono.monotone hy⟩
  exact sub_nonneg.mp (by linarith)

/-- **Exponential-inverse lower bound for the standard normal survival function**: for every
$t \ge 1$, $\frac{e^{-t^2 / 2}}{2\sqrt{2\pi}\,t} \le \bar{\Phi}(t)$. -/
theorem stdGaussianSurv_ge_exp_div {t : ℝ} (ht : 1 ≤ t) :
    Real.exp (-t ^ 2 / 2) / (2 * Real.sqrt (2 * π) * t) ≤ stdGaussianSurv t := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hsq : t ^ 2 + 1 ≤ 2 * t ^ 2 := by nlinarith
  have hrat : 1 / (2 * t) ≤ t / (t ^ 2 + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hcalc : Real.exp (-t ^ 2 / 2) / (2 * Real.sqrt (2 * π) * t) =
      1 / (2 * t) * gaussianPDFReal 0 1 t := by
    rw [gaussianPDFReal_zero_one_eq]
    have hsp : Real.sqrt (2 * π) ≠ 0 := by positivity
    have ht_ne : t ≠ 0 := ht_pos.ne'
    field_simp
  rw [hcalc]
  exact (mul_le_mul_of_nonneg_right hrat (gaussianPDFReal_nonneg 0 1 t)).trans
    (mul_pdf_div_one_add_sq_le_stdGaussianSurv t)

/-- **Survival-ratio upper bound**: for $0 < s$ and $0 < t$,
$\bar{\Phi}(t) / \bar{\Phi}(s) \le \frac{s^2 + 1}{s t}\,e^{-(t^2 - s^2) / 2}$. -/
theorem stdGaussianSurv_div_le {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    stdGaussianSurv t / stdGaussianSurv s ≤
      (s ^ 2 + 1) / (s * t) * Real.exp (-(t ^ 2 - s ^ 2) / 2) := by
  have hnum : stdGaussianSurv t ≤ gaussianPDFReal 0 1 t / t := stdGaussianSurv_le_pdf_div ht
  have hden_lb : s / (s ^ 2 + 1) * gaussianPDFReal 0 1 s ≤ stdGaussianSurv s :=
    mul_pdf_div_one_add_sq_le_stdGaussianSurv s
  have hden_pos : 0 < s / (s ^ 2 + 1) * gaussianPDFReal 0 1 s := by
    have hφs : 0 < gaussianPDFReal 0 1 s := gaussianPDFReal_pos 0 1 s one_ne_zero
    positivity
  have hdiv : stdGaussianSurv t / stdGaussianSurv s ≤
      (gaussianPDFReal 0 1 t / t) / (s / (s ^ 2 + 1) * gaussianPDFReal 0 1 s) :=
    div_le_div₀ (div_nonneg (gaussianPDFReal_nonneg 0 1 t) ht.le) hnum hden_pos hden_lb
  refine hdiv.trans_eq ?_
  rw [gaussianPDFReal_zero_one_eq t, gaussianPDFReal_zero_one_eq s]
  have hsp : Real.sqrt (2 * π) ≠ 0 := by positivity
  have hs_ne : s ≠ 0 := hs.ne'
  have ht_ne : t ≠ 0 := ht.ne'
  have hs2 : s ^ 2 + 1 ≠ 0 := by positivity
  have hexp_s : Real.exp (-s ^ 2 / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hexp_ratio : Real.exp (-t ^ 2 / 2) / Real.exp (-s ^ 2 / 2) =
      Real.exp (-(t ^ 2 - s ^ 2) / 2) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [← hexp_ratio]
  field_simp

/-- **Survival-ratio upper bound**: for $0 < s \le t$,
$\bar{\Phi}(t) / \bar{\Phi}(s) \le \frac{s^2 + 1}{s t}\,e^{-(t^2 - s^2) / 2}$. -/
theorem stdGaussianSurv_div_le_of_le {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    stdGaussianSurv t / stdGaussianSurv s ≤
      (s ^ 2 + 1) / (s * t) * Real.exp (-(t ^ 2 - s ^ 2) / 2) :=
  stdGaussianSurv_div_le hs (lt_of_lt_of_le hs hst)

/-- **Asymptotic survival-ratio decay**: if $\tau_i \to +\infty$ and $\tau_i - b_i \to +\infty$
along a filter $l$, then $\bar{\Phi}(\tau_i) / \bar{\Phi}(b_i) \to 0$ along $l$. -/
theorem tendsto_stdGaussianSurv_div_atTop {ι : Type*} {l : Filter ι} {τ b : ι → ℝ}
    (hτ : Tendsto τ l atTop) (hdiff : Tendsto (fun i ↦ τ i - b i) l atTop) :
    Tendsto (fun i ↦ stdGaussianSurv (τ i) / stdGaussianSurv (b i)) l (𝓝 0) := by
  have hterm1 : Tendsto (fun i ↦ stdGaussianSurv (τ i) / stdGaussianSurv 1) l (𝓝 0) := by
    simpa only [Function.comp_apply, zero_div] using
      (tendsto_stdGaussianSurv_atTop.comp hτ).div_const (stdGaussianSurv 1)
  have hterm2 : Tendsto (fun i ↦ 2 * Real.exp (-(τ i - b i))) l (𝓝 0) := by
    have hexp : Tendsto (fun i ↦ Real.exp (-(τ i - b i))) l (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiff)
    simpa only [Function.comp_apply, mul_zero] using hexp.const_mul 2
  have hsum : Tendsto
      (fun i ↦ stdGaussianSurv (τ i) / stdGaussianSurv 1 + 2 * Real.exp (-(τ i - b i)))
      l (𝓝 0) := by
    simpa only [add_zero] using hterm1.add hterm2
  refine squeeze_zero' ?_ ?_ hsum
  · exact Eventually.of_forall fun i ↦
      div_nonneg (stdGaussianSurv_nonneg (τ i)) (stdGaussianSurv_nonneg (b i))
  · filter_upwards [hτ.eventually (eventually_ge_atTop (1 : ℝ)),
      hdiff.eventually (eventually_ge_atTop (1 : ℝ))] with i hτi hdi
    have hexp_nonneg : 0 ≤ 2 * Real.exp (-(τ i - b i)) := by positivity
    have hterm1_nonneg : 0 ≤ stdGaussianSurv (τ i) / stdGaussianSurv 1 :=
      div_nonneg (stdGaussianSurv_nonneg (τ i)) (stdGaussianSurv_nonneg 1)
    rcases le_or_gt (b i) 1 with hbi | hbi
    · have hden : stdGaussianSurv 1 ≤ stdGaussianSurv (b i) := antitone_stdGaussianSurv hbi
      have hle : stdGaussianSurv (τ i) / stdGaussianSurv (b i) ≤
          stdGaussianSurv (τ i) / stdGaussianSurv 1 :=
        div_le_div_of_nonneg_left (stdGaussianSurv_nonneg (τ i)) (stdGaussianSurv_pos 1) hden
      linarith
    · have hbs_pos : 0 < b i := lt_trans zero_lt_one hbi
      have hle_τ : b i ≤ τ i := by linarith
      have hratio := stdGaussianSurv_div_le_of_le hbs_pos hle_τ
      have hpref : ((b i) ^ 2 + 1) / (b i * τ i) ≤ 2 := by
        rw [div_le_iff₀ (mul_pos hbs_pos (lt_of_lt_of_le hbs_pos hle_τ))]
        nlinarith [hbi.le, hle_τ]
      have hexp_le : Real.exp (-((τ i) ^ 2 - (b i) ^ 2) / 2) ≤ Real.exp (-(τ i - b i)) := by
        refine Real.exp_le_exp.mpr ?_
        have hsum_ge : 2 ≤ τ i + b i := by linarith
        have hdiff_nonneg : 0 ≤ τ i - b i := by linarith
        nlinarith [show (τ i) ^ 2 - (b i) ^ 2 = (τ i - b i) * (τ i + b i) by ring]
      have hmul_le : ((b i) ^ 2 + 1) / (b i * τ i) * Real.exp (-((τ i) ^ 2 - (b i) ^ 2) / 2) ≤
          2 * Real.exp (-(τ i - b i)) :=
        mul_le_mul hpref hexp_le (Real.exp_pos _).le zero_le_two
      linarith

/-! ### Standard normal survival inverse -/

/-- The standard normal survival inverse $\bar{\Phi}^{-1}(u) = \sqrt{2}\,\mathrm{erfInv}(1 - 2u)$.
On $(0, 1)$ this inverts `ProbabilityTheory.stdGaussianSurv`; outside $(0, 1)$ it inherits the
totalization `0` of `Real.erfInv`. -/
def stdGaussianSurvInv (u : ℝ) : ℝ :=
  Real.sqrt 2 * Real.erfInv (1 - 2 * u)

/-- Defining formula for `ProbabilityTheory.stdGaussianSurvInv`. -/
theorem stdGaussianSurvInv_def (u : ℝ) :
    stdGaussianSurvInv u = Real.sqrt 2 * Real.erfInv (1 - 2 * u) := by
  rfl

/-- `ProbabilityTheory.stdGaussianSurv` is a left inverse of
`ProbabilityTheory.stdGaussianSurvInv` on $(0, 1)$. -/
@[simp]
theorem stdGaussianSurv_stdGaussianSurvInv {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    stdGaussianSurv (stdGaussianSurvInv u) = u := by
  have hy : 1 - 2 * u ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  rw [stdGaussianSurvInv_def, stdGaussianSurv_eq_erfc, TauCeti.Real.erfc_def,
    mul_div_cancel_left₀ _ hs2, Real.erf_erfInv hy]
  ring

/-- `ProbabilityTheory.stdGaussianSurvInv` is a left inverse of `ProbabilityTheory.stdGaussianSurv`
on all of $\mathbb{R}$. -/
@[simp]
theorem stdGaussianSurvInv_stdGaussianSurv (t : ℝ) :
    stdGaussianSurvInv (stdGaussianSurv t) = t := by
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  rw [stdGaussianSurvInv_def, stdGaussianSurv_eq_erfc, TauCeti.Real.erfc_def,
    show 1 - 2 * ((1 - TauCeti.Real.erf (t / Real.sqrt 2)) / 2) =
      TauCeti.Real.erf (t / Real.sqrt 2) by ring,
    Real.erfInv_erf, mul_div_cancel₀ _ hs2]

/-- On $(0, 1)$, the standard normal survival inverse equals the standard Gaussian quantile at
$1 - u$. -/
theorem stdGaussianSurvInv_eq_quantile {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    stdGaussianSurvInv u = (gaussianReal 0 1).quantile (1 - u) := by
  have hu' : 1 - u ∈ Set.Ioo 0 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  rw [stdGaussianSurvInv_def, quantile_gaussianReal_zero_one hu']
  ring_nf

/-- Value of the standard normal survival inverse at $1 / 2$: $\bar{\Phi}^{-1}(1 / 2) = 0$. -/
theorem stdGaussianSurvInv_half : stdGaussianSurvInv (1 / 2) = 0 := by
  rw [stdGaussianSurvInv_def]
  norm_num

/-- Antisymmetry of the standard normal survival inverse around $1 / 2$:
$\bar{\Phi}^{-1}(1 - u) = -\bar{\Phi}^{-1}(u)$. -/
theorem stdGaussianSurvInv_one_sub (u : ℝ) :
    stdGaussianSurvInv (1 - u) = -stdGaussianSurvInv u := by
  rw [stdGaussianSurvInv_def, stdGaussianSurvInv_def,
    show 1 - 2 * (1 - u) = -(1 - 2 * u) by ring, Real.erfInv_neg]
  ring

/-- The standard normal survival inverse is strictly decreasing on $(0, 1)$. -/
theorem strictAntiOn_stdGaussianSurvInv : StrictAntiOn stdGaussianSurvInv (Set.Ioo 0 1) := by
  intro a ha b hb hab
  have ha' : 1 - 2 * a ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hb' : 1 - 2 * b ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  rw [stdGaussianSurvInv_def, stdGaussianSurvInv_def]
  exact mul_lt_mul_of_pos_left (Real.strictMonoOn_erfInv hb' ha' (by linarith))
    (Real.sqrt_pos.mpr zero_lt_two)

/-- Order-reversal equivalence for `stdGaussianSurvInv u < t` when $u \in (0, 1)$. -/
theorem stdGaussianSurvInv_lt_iff {u : ℝ} (hu : u ∈ Set.Ioo 0 1) {t : ℝ} :
    stdGaussianSurvInv u < t ↔ stdGaussianSurv t < u := by
  conv_rhs => rw [← stdGaussianSurv_stdGaussianSurvInv hu]
  exact strictAnti_stdGaussianSurv.lt_iff_gt.symm

/-- Order-reversal equivalence for `t < stdGaussianSurvInv u` when $u \in (0, 1)$. -/
theorem lt_stdGaussianSurvInv_iff {u : ℝ} (hu : u ∈ Set.Ioo 0 1) {t : ℝ} :
    t < stdGaussianSurvInv u ↔ u < stdGaussianSurv t := by
  conv_rhs => rw [← stdGaussianSurv_stdGaussianSurvInv hu]
  exact strictAnti_stdGaussianSurv.lt_iff_gt.symm

/-- Order-reversal equivalence for `stdGaussianSurvInv u ≤ t` when $u \in (0, 1)$. -/
theorem stdGaussianSurvInv_le_iff {u : ℝ} (hu : u ∈ Set.Ioo 0 1) {t : ℝ} :
    stdGaussianSurvInv u ≤ t ↔ stdGaussianSurv t ≤ u := by
  conv_rhs => rw [← stdGaussianSurv_stdGaussianSurvInv hu]
  exact strictAnti_stdGaussianSurv.le_iff_ge.symm

/-- Order-reversal equivalence for `t ≤ stdGaussianSurvInv u` when $u \in (0, 1)$. -/
theorem le_stdGaussianSurvInv_iff {u : ℝ} (hu : u ∈ Set.Ioo 0 1) {t : ℝ} :
    t ≤ stdGaussianSurvInv u ↔ u ≤ stdGaussianSurv t := by
  conv_rhs => rw [← stdGaussianSurv_stdGaussianSurvInv hu]
  exact strictAnti_stdGaussianSurv.le_iff_ge.symm

/-- The standard normal survival inverse is strictly positive if and only if $u \in (0, 1 / 2)$. -/
theorem stdGaussianSurvInv_pos_iff {u : ℝ} :
    0 < stdGaussianSurvInv u ↔ u ∈ Set.Ioo 0 (1 / 2) := by
  rw [stdGaussianSurvInv_def, mul_pos_iff_of_pos_left (Real.sqrt_pos.mpr zero_lt_two),
    Real.erfInv_pos_iff]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

end ProbabilityTheory

end
