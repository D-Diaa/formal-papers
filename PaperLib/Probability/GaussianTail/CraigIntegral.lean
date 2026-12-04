module

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Craig's Integral Representation for the Gaussian Tail Function

This module formalizes Craig's finite-interval trigonometric integral representation for the
standard Gaussian upper tail function `ProbabilityTheory.gaussianQ` on $[0, \infty)$,
$$
  Q(x) = \frac{1}{\pi} \int_0^{\pi / 2} \exp\!\left(-\frac{x^2}{2 \sin^2 \theta}\right)
    \mathrm{d}\theta \qquad (x \ge 0),
$$
together with the Laplace transform of `ProbabilityTheory.expMeasure` at nonnegative arguments and
the resulting moment-generating-function averaging identities for expectations of
$Q(\sqrt{a Y})$ and $Q(\sqrt{a Y})\,Q(\sqrt{b Y})$ under an exponential law $Y \sim \mathrm{Exp}(r)$
($r > 0$).

## Main declarations

- `ProbabilityTheory.craigIntegrand`, `ProbabilityTheory.craigIntegrand_def`,
  `ProbabilityTheory.craigIntegrand_zero`: the angular integrand
  $\exp\bigl(-x^2 / (2 \sin^2 \theta)\bigr)$ of Craig's representation and its evaluation at
  $x = 0$.
- `ProbabilityTheory.gaussianQ_eq_craigIntegral`: Craig's identity
  $Q(x) = \pi^{-1} \int_0^{\pi / 2} \exp\bigl(-x^2 / (2 \sin^2 \theta)\bigr)\,\mathrm{d}\theta$
  for all $x \ge 0$, proved under standard Lean axioms by parametric differentiation under the
  integral sign, explicit angular antidifferentiation via $u = x \cot \theta$, and comparison at
  $+\infty$.
- `ProbabilityTheory.mgf_neg_expMeasure`: Laplace transform
  $\int y \mapsto e^{-s y}\,\mathrm{d}(\mathrm{expMeasure}\;r) = r / (r + s)$ for $r > 0$ and
  $s \ge 0$.
- `ProbabilityTheory.integral_gaussianQ_sqrt_expMeasure`: exact expectation formula
  $\int Q(\sqrt{a y})\,\mathrm{d}(\mathrm{expMeasure}\;r) =
  \frac{1}{2}\bigl(1 - \sqrt{a / (2 r + a)}\bigr)$
  for $r > 0$ and $a \ge 0$.
- `ProbabilityTheory.integral_gaussianQ_sqrt_mul_expMeasure`: exact double-integral expectation
  formula for $\int Q(\sqrt{a y})\,Q(\sqrt{b y})\,\mathrm{d}(\mathrm{expMeasure}\;r)$ when $r > 0$
  and $a, b \ge 0$.

## Source correspondence

- John W. Craig, *A new, simple and exact result for calculating the probability of error for
  two-dimensional signal constellations*, IEEE Military Communications Conference (MILCOM), 1991,
  pp. 571–575.
- Andrea Goldsmith, *Wireless Communications*, Cambridge University Press, 2005, Chapter 6.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Craig's angular integrand -/

/-- The angular integrand $\exp\bigl(-x^2 / (2 \sin^2 \theta)\bigr)$ appearing in Craig's
finite-interval integral representation of `ProbabilityTheory.gaussianQ`. -/
def craigIntegrand (x θ : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2))

/-- Pointwise formula for `ProbabilityTheory.craigIntegrand`. -/
@[simp, grind =]
theorem craigIntegrand_def (x θ : ℝ) :
    craigIntegrand x θ = Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) := by
  rfl

/-- At $x = 0$, Craig's integrand equals $1$ for every angle $\theta \in \mathbb{R}$. -/
theorem craigIntegrand_zero (θ : ℝ) :
    craigIntegrand 0 θ = 1 := by
  simp [craigIntegrand_def]

/-! ### Analytic lemmas for Craig's integral -/

private lemma sin_pos_of_mem_Ioc_pi_div_two {θ : ℝ} (hθ : θ ∈ Ioc 0 (Real.pi / 2)) :
    0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])

private lemma craigIntegrand_nonneg (x θ : ℝ) :
    0 ≤ Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) :=
  (Real.exp_pos _).le

private lemma craigIntegrand_le_exp_neg_sq_div_two (x : ℝ) {θ : ℝ}
    (hθ : θ ∈ Ioc 0 (Real.pi / 2)) :
    Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) ≤ Real.exp (-x ^ 2 / 2) := by
  have hsin_pos : 0 < Real.sin θ := sin_pos_of_mem_Ioc_pi_div_two hθ
  have hsin_le : Real.sin θ ≤ 1 := Real.sin_le_one θ
  have hsin_sq_pos : 0 < Real.sin θ ^ 2 := sq_pos_of_pos hsin_pos
  have hsin_sq_le : Real.sin θ ^ 2 ≤ 1 := by nlinarith
  apply Real.exp_le_exp.mpr
  have hle : x ^ 2 / 2 ≤ x ^ 2 / (2 * Real.sin θ ^ 2) := by
    rw [div_le_div_iff₀ two_pos (by positivity)]
    nlinarith [sq_nonneg x]
  linarith [ show -x ^ 2 / (2 * Real.sin θ ^ 2) = -(x ^ 2 / (2 * Real.sin θ ^ 2)) by ring,
    show -x ^ 2 / 2 = -(x ^ 2 / 2) by ring ]

private lemma craigIntegrand_le_one (x θ : ℝ) :
    Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  have hnum : -x ^ 2 ≤ 0 := by nlinarith [sq_nonneg x]
  have hden : 0 ≤ 2 * Real.sin θ ^ 2 := by positivity
  exact div_nonpos_of_nonpos_of_nonneg hnum hden

private lemma continuousOn_craigIntegrand (x : ℝ) :
    ContinuousOn (fun θ : ℝ ↦ Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)))
      (Ioc 0 (Real.pi / 2)) := by
  refine ContinuousOn.rexp (continuousOn_const.div ?_ ?_)
  · exact continuousOn_const.mul ((Real.continuous_sin.pow 2).continuousOn)
  · intro θ hθ
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (sin_pos_of_mem_Ioc_pi_div_two hθ).ne')

private lemma intervalIntegrable_craigIntegrand (x : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)))
      volume 0 (Real.pi / 2) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
  refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono' ?_ ?_
  · exact (continuousOn_craigIntegrand x).aestronglyMeasurable measurableSet_Ioc
  · refine Filter.Eventually.of_forall fun θ ↦ ?_
    rw [Real.norm_of_nonneg (craigIntegrand_nonneg x θ)]
    exact craigIntegrand_le_one x θ

private lemma craigDeriv_norm_le {x : ℝ} (hx : 0 < x) (θ : ℝ) :
    ‖-(x / Real.sin θ ^ 2) * Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2))‖ ≤ 2 / x := by
  by_cases hsin : Real.sin θ = 0
  · rw [hsin, sq, mul_zero, div_zero, neg_zero, zero_mul, norm_zero]
    positivity
  · have hsin_sq : 0 < Real.sin θ ^ 2 := sq_pos_of_ne_zero hsin
    set t : ℝ := x ^ 2 / (2 * Real.sin θ ^ 2)
    have ht_pos : 0 < t := by positivity
    have hte : t * Real.exp (-t) ≤ 1 := by
      have h1 : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      calc
        t * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hnonneg : 0 ≤ (x / Real.sin θ ^ 2) * Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) := by
      positivity
    rw [neg_mul, norm_neg, Real.norm_of_nonneg hnonneg, le_div_iff₀ hx]
    have hid : (x / Real.sin θ ^ 2) * Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) * x =
        2 * (t * Real.exp (-t)) := by
      dsimp only [t]
      rw [show -x ^ 2 / (2 * Real.sin θ ^ 2) = -(x ^ 2 / (2 * Real.sin θ ^ 2)) by ring]
      ring
    linarith

private lemma hasDerivAt_craigIntegrand_x (x θ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (-u ^ 2 / (2 * Real.sin θ ^ 2)))
      (-(x / Real.sin θ ^ 2) * Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2))) x := by
  have hquad : HasDerivAt (fun u : ℝ ↦ -u ^ 2 / (2 * Real.sin θ ^ 2))
      (-(x / Real.sin θ ^ 2)) x := by
    have h1 : HasDerivAt (fun u : ℝ ↦ -u ^ 2) (-(2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).fun_neg
    refine (h1.div_const (2 * Real.sin θ ^ 2)).congr_deriv ?_
    by_cases hsin : Real.sin θ = 0
    · simp [hsin]
    · field_simp [hsin]
  refine (hquad.exp).congr_deriv ?_
  ring

private lemma hasDerivAt_craigAntideriv {x θ : ℝ} (hx : 0 < x)
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    HasDerivAt
      (fun t : ℝ ↦ -Real.sqrt (2 * Real.pi) * Real.exp (-x ^ 2 / 2) *
        gaussianQ (x * Real.cos t / Real.sin t))
      (-(x / Real.sin θ ^ 2) * Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2))) θ := by
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hsin_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
  have hcos_sq : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have hcot : HasDerivAt (fun t : ℝ ↦ x * Real.cos t / Real.sin t)
      (-(x / Real.sin θ ^ 2)) θ := by
    have hnum : HasDerivAt (fun t : ℝ ↦ x * Real.cos t) (x * (-Real.sin θ)) θ :=
      (Real.hasDerivAt_cos θ).const_mul x
    refine (hnum.div (Real.hasDerivAt_sin θ) hsin_ne).congr_deriv ?_
    field_simp [hsin_ne]
    rw [hcos_sq]
    ring
  have hQ : HasDerivAt (fun t : ℝ ↦ gaussianQ (x * Real.cos t / Real.sin t))
      (-gaussianPDFReal 0 1 (x * Real.cos θ / Real.sin θ) * (-(x / Real.sin θ ^ 2))) θ :=
    (hasDerivAt_gaussianQ (x * Real.cos θ / Real.sin θ)).comp θ hcot
  refine (hQ.const_mul (-Real.sqrt (2 * Real.pi) * Real.exp (-x ^ 2 / 2))).congr_deriv ?_
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  have hsp : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hexp_eq : -x ^ 2 / 2 + -((x * Real.cos θ / Real.sin θ) ^ 2 / 2) =
      -x ^ 2 / (2 * Real.sin θ ^ 2) := by
    field_simp [hsin_ne]
    linarith [Real.sin_sq_add_cos_sq θ]
  calc
    -Real.sqrt (2 * Real.pi) * Real.exp (-x ^ 2 / 2) *
        (-((Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-((x * Real.cos θ / Real.sin θ) ^ 2 / 2))) *
          -(x / Real.sin θ ^ 2))
      = -(Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi))⁻¹) *
          (x / Real.sin θ ^ 2) *
          (Real.exp (-x ^ 2 / 2) *
            Real.exp (-((x * Real.cos θ / Real.sin θ) ^ 2 / 2))) := by ring
    _ = -(x / Real.sin θ ^ 2) * Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) := by
      rw [mul_inv_cancel₀ hsp, ← Real.exp_add, hexp_eq]
      ring

private lemma tendsto_mul_cos_div_sin_nhdsGT_zero {x : ℝ} (hx : 0 < x) :
    Tendsto (fun θ : ℝ ↦ x * Real.cos θ / Real.sin θ) (𝓝[>] 0) atTop := by
  have hsin_nhds : Tendsto Real.sin (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : ContinuousAt Real.sin 0 := Real.continuous_sin.continuousAt
      simpa only [Real.sin_zero] using h0.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
      exact Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hinv : Tendsto (fun θ : ℝ ↦ (Real.sin θ)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsin_nhds
  have hnum : Tendsto (fun θ : ℝ ↦ x * Real.cos θ) (𝓝[>] 0) (𝓝 x) := by
    have h0 : ContinuousAt Real.cos 0 := Real.continuous_cos.continuousAt
    simpa only [Real.cos_zero, mul_one] using
      (h0.tendsto.const_mul x).mono_left nhdsWithin_le_nhds
  exact (Filter.Tendsto.pos_mul_atTop hx hnum hinv).congr fun θ ↦ (div_eq_mul_inv _ _).symm

private lemma integral_craigDeriv_eq {x : ℝ} (hx : 0 < x) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2),
      -(x / Real.sin θ ^ 2) * Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2))) =
      -(Real.sqrt (2 * Real.pi) / 2) * Real.exp (-x ^ 2 / 2) := by
  set G : ℝ → ℝ := fun θ ↦
    -Real.sqrt (2 * Real.pi) * Real.exp (-x ^ 2 / 2) *
      gaussianQ (x * Real.cos θ / Real.sin θ)
  have hpi2 : (0 : ℝ) < Real.pi / 2 := div_pos Real.pi_pos two_pos
  have hint : IntervalIntegrable
      (fun θ : ℝ ↦ -(x / Real.sin θ ^ 2) * Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)))
      volume 0 (Real.pi / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi2.le]
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := 2 / x)).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine (ContinuousOn.neg (continuousOn_const.div ?_ ?_)).mul
        (continuousOn_craigIntegrand x)
      · exact (Real.continuous_sin.pow 2).continuousOn
      · intro θ hθ
        exact pow_ne_zero 2 (sin_pos_of_mem_Ioc_pi_div_two hθ).ne'
    · exact Filter.Eventually.of_forall (craigDeriv_norm_le hx)
  have hG0 : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have hQ0 : Tendsto (fun θ : ℝ ↦ gaussianQ (x * Real.cos θ / Real.sin θ)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_gaussianQ_atTop.comp (tendsto_mul_cos_div_sin_nhdsGT_zero hx)
    simpa [G] using hQ0.const_mul (-Real.sqrt (2 * Real.pi) * Real.exp (-x ^ 2 / 2))
  have hGpi2 : Tendsto G (𝓝[<] (Real.pi / 2))
      (𝓝 (-(Real.sqrt (2 * Real.pi) / 2) * Real.exp (-x ^ 2 / 2))) := by
    have hcot_cont : ContinuousAt (fun θ : ℝ ↦ x * Real.cos θ / Real.sin θ) (Real.pi / 2) := by
      refine ((continuousAt_const.mul Real.continuous_cos.continuousAt).div
        Real.continuous_sin.continuousAt ?_)
      rw [Real.sin_pi_div_two]
      exact one_ne_zero
    have hG_cont : ContinuousAt G (Real.pi / 2) :=
      continuousAt_const.mul (continuous_gaussianQ.continuousAt.comp hcot_cont)
    have hval : G (Real.pi / 2) = -(Real.sqrt (2 * Real.pi) / 2) * Real.exp (-x ^ 2 / 2) := by
      dsimp only [G]
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_div, gaussianQ_zero]
      ring
    exact hval ▸ hG_cont.tendsto.mono_left nhdsWithin_le_nhds
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hpi2
    (fun θ hθ ↦ hasDerivAt_craigAntideriv hx hθ) hint hG0 hGpi2, sub_zero]

private lemma hasDerivAt_craigIntegral {x₀ : ℝ} (hx₀ : 0 < x₀) :
    HasDerivAt
      (fun x : ℝ ↦ Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)))
      (-gaussianPDFReal 0 1 x₀) x₀ := by
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  set μ : Measure ℝ := volume.restrict (Ioc 0 (Real.pi / 2))
  let F : ℝ → ℝ → ℝ := fun x θ ↦ Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2))
  let F' : ℝ → ℝ → ℝ := fun x θ ↦
    -(x / Real.sin θ ^ 2) * Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2))
  have hs : Ioi (x₀ / 2) ∈ 𝓝 x₀ := Ioi_mem_nhds (by linarith)
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) μ :=
    Filter.Eventually.of_forall fun x ↦
      (continuousOn_craigIntegrand x).aestronglyMeasurable measurableSet_Ioc
  have hF_int : Integrable (F x₀) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi2).mp (intervalIntegrable_craigIntegrand x₀)
  have hF'_meas : AEStronglyMeasurable (F' x₀) μ := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine (ContinuousOn.neg (continuousOn_const.div ?_ ?_)).mul
      (continuousOn_craigIntegrand x₀)
    · exact (Real.continuous_sin.pow 2).continuousOn
    · intro θ hθ
      exact pow_ne_zero 2 (sin_pos_of_mem_Ioc_pi_div_two hθ).ne'
  have h_bound : ∀ᵐ θ ∂μ, ∀ x ∈ Ioi (x₀ / 2), ‖F' x θ‖ ≤ 4 / x₀ := by
    refine Filter.Eventually.of_forall fun θ x hx ↦ ?_
    rw [mem_Ioi] at hx
    have hx_pos : 0 < x := by linarith
    refine (craigDeriv_norm_le hx_pos θ).trans ?_
    rw [div_le_div_iff₀ hx_pos hx₀]
    linarith
  have bound_int : Integrable (fun _ : ℝ ↦ 4 / x₀) μ :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have h_diff : ∀ᵐ θ ∂μ, ∀ x ∈ Ioi (x₀ / 2), HasDerivAt (F · θ) (F' x θ) x :=
    Filter.Eventually.of_forall fun θ x _ ↦ hasDerivAt_craigIntegrand_x x θ
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound bound_int h_diff).2
  have hconv : (fun x : ℝ ↦ Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2), F x θ) =
      fun x : ℝ ↦ Real.pi⁻¹ * ∫ θ, F x θ ∂μ := by
    ext x
    rw [intervalIntegral.integral_of_le hpi2]
  change HasDerivAt (fun x : ℝ ↦ Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2), F x θ)
    (-gaussianPDFReal 0 1 x₀) x₀
  rw [hconv]
  refine (hparam.const_mul Real.pi⁻¹).congr_deriv ?_
  rw [← intervalIntegral.integral_of_le hpi2, integral_craigDeriv_eq hx₀,
    TauCeti.Probability.gaussianPDFReal_zero_one]
  have hs2p : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [show -x₀ ^ 2 / 2 = -(x₀ ^ 2 / 2) by ring]
  field_simp [hs2p, hpi_ne]
  rw [Real.sq_sqrt (by positivity)]

private lemma tendsto_craigIntegral_atTop :
    Tendsto
      (fun x : ℝ ↦ Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)))
      atTop (𝓝 0) := by
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hquad : Tendsto (fun x : ℝ ↦ -x ^ 2 / 2) atTop atBot := by
    have hlin : Tendsto (fun x : ℝ ↦ -x + 1) atTop atBot :=
      tendsto_neg_atTop_atBot.atBot_add (tendsto_const_nhds (x := (1 : ℝ)))
    refine tendsto_atBot_mono (fun x ↦ ?_) hlin
    nlinarith [sq_nonneg (x - 1)]
  have hexp : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hquad).const_mul (1 / 2 : ℝ)
  refine squeeze_zero (fun x ↦ ?_) (fun x ↦ ?_) hexp
  · refine mul_nonneg (by positivity) ?_
    exact intervalIntegral.integral_nonneg hpi2 fun θ _ ↦ craigIntegrand_nonneg x θ
  · have hint_le : (∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2))) ≤
        ∫ _ in (0 : ℝ)..(Real.pi / 2), Real.exp (-x ^ 2 / 2) := by
      rw [intervalIntegral.integral_of_le hpi2, intervalIntegral.integral_of_le hpi2]
      refine setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi2).mp
          (intervalIntegrable_craigIntegrand x))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        measurableSet_Ioc fun θ hθ ↦ craigIntegrand_le_exp_neg_sq_div_two x hθ
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
    calc
      Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2))
        ≤ Real.pi⁻¹ * ((Real.pi / 2) * Real.exp (-x ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (1 / 2) * Real.exp (-x ^ 2 / 2) := by
          field_simp [Real.pi_pos.ne']

/-! ### Craig's integral identity -/

/-- **Craig's integral representation** for the standard Gaussian upper tail function: for every
$x \ge 0$,
$$
  Q(x) = \frac{1}{\pi} \int_0^{\pi / 2} \exp\!\left(-\frac{x^2}{2 \sin^2 \theta}\right)
    \mathrm{d}\theta.
$$ -/
theorem gaussianQ_eq_craigIntegral {x : ℝ} (hx : 0 ≤ x) :
    gaussianQ x = Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp only [zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, gaussianQ_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    field_simp [Real.pi_pos.ne']
  · let D : ℝ → ℝ := fun u ↦
      (Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.exp (-u ^ 2 / (2 * Real.sin θ ^ 2))) - gaussianQ u
    have hD_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt D 0 u := by
      intro u hu
      simpa using (hasDerivAt_craigIntegral hu).fun_sub (hasDerivAt_gaussianQ u)
    have hD_diff : DifferentiableOn ℝ D (Ioi 0) :=
      fun u hu ↦ (hD_deriv u hu).differentiableAt.differentiableWithinAt
    have hD_zero : EqOn (deriv D) 0 (Ioi 0) :=
      fun u hu ↦ (hD_deriv u hu).deriv
    have hD_const : ∀ y ∈ Ioi (0 : ℝ), D y = D x := fun y hy ↦
      IsOpen.is_const_of_deriv_eq_zero isOpen_Ioi isPreconnected_Ioi hD_diff hD_zero hy hx_pos
    have hD_tendsto_zero : Tendsto D atTop (𝓝 0) := by
      simpa using tendsto_craigIntegral_atTop.sub tendsto_gaussianQ_atTop
    have hD_tendsto_const : Tendsto D atTop (𝓝 (D x)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      exact (hD_const y hy).symm
    have hDx : D x = 0 := tendsto_nhds_unique hD_tendsto_const hD_tendsto_zero
    dsimp only [D] at hDx
    linarith

/-! ### Exponential Laplace transform and MGF averaging of Gaussian tails -/

/-- Laplace transform of the exponential distribution `ProbabilityTheory.expMeasure` at a
nonnegative argument: for $r > 0$ and $s \ge 0$,
$$
  \int e^{-s y}\,\mathrm{d}(\mathrm{expMeasure}\;r)(y) = \frac{r}{r + s}.
$$ -/
theorem mgf_neg_expMeasure {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    ∫ y, Real.exp (-s * y) ∂expMeasure r = r / (r + s) := by
  have hrs : 0 < r + s := by linarith
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr]
  have hcongr : (∫ y in Ioi (0 : ℝ), (r * Real.exp (-(r * y))) • Real.exp (-s * y)) =
      ∫ y in Ioi (0 : ℝ), r * Real.exp (-((r + s) * y)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [smul_eq_mul, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hcongr]
  have hderiv : ∀ y ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(r / (r + s)) * Real.exp (-((r + s) * t)))
        (r * Real.exp (-((r + s) * y))) y := by
    intro y _
    have hlin : HasDerivAt (fun t : ℝ ↦ -((r + s) * t)) (-(r + s)) y := by
      simpa using ((hasDerivAt_id' y).const_mul (r + s)).fun_neg
    refine (hlin.exp.const_mul (-(r / (r + s)))).congr_deriv ?_
    field_simp [hrs.ne']
  have hnonneg : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ r * Real.exp (-((r + s) * y)) :=
    fun y _ ↦ by positivity
  have htendsto : Tendsto (fun t : ℝ ↦ -(r / (r + s)) * Real.exp (-((r + s) * t)))
      atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ -((r + s) * t)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hrs tendsto_id)
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (-(r / (r + s)))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htendsto]
  simp

private lemma trig_resolvent_hasDerivAt {c θ : ℝ} (hc : 0 < c)
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    HasDerivAt
      (fun t : ℝ ↦ t - Real.sqrt (c / (1 + c)) *
        Real.arctan (Real.sqrt ((1 + c) / c) * Real.tan t))
      (Real.sin θ ^ 2 / (Real.sin θ ^ 2 + c)) θ := by
  have h1c : 0 < 1 + c := by linarith
  set s : ℝ := Real.sqrt (c / (1 + c))
  set k : ℝ := Real.sqrt ((1 + c) / c)
  have hsk : s * k = 1 := by
    dsimp only [s, k]
    rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ h1c.ne', div_self hc.ne',
      Real.sqrt_one]
  have hk_sq : k ^ 2 = (1 + c) / c := Real.sq_sqrt (by positivity)
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hcos_ne : Real.cos θ ≠ 0 := hcos_pos.ne'
  have hcos_sq : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have htan : HasDerivAt (fun t : ℝ ↦ k * Real.tan t) (k * (1 / Real.cos θ ^ 2)) θ :=
    (Real.hasDerivAt_tan hcos_ne).const_mul k
  have harctan : HasDerivAt (fun t : ℝ ↦ Real.arctan (k * Real.tan t))
      ((1 / (1 + (k * Real.tan θ) ^ 2)) * (k * (1 / Real.cos θ ^ 2))) θ := by
    change HasDerivAt (Real.arctan ∘ fun t : ℝ ↦ k * Real.tan t) _ θ
    exact (Real.hasDerivAt_arctan (k * Real.tan θ)).comp θ htan
  refine ((hasDerivAt_id' θ).fun_sub (harctan.const_mul s)).congr_deriv ?_
  have hden_pos : 0 < Real.sin θ ^ 2 + c := by positivity
  rw [Real.tan_eq_sin_div_cos, mul_pow, hk_sq, div_pow]
  have hinner_ne : 1 + (1 + c) / c * (Real.sin θ ^ 2 / Real.cos θ ^ 2) ≠ 0 := by positivity
  have hnum_eq : s * (1 / (1 + (1 + c) / c * (Real.sin θ ^ 2 / Real.cos θ ^ 2)) *
      (k * (1 / Real.cos θ ^ 2))) = c / (Real.sin θ ^ 2 + c) := by
    calc
      s * (1 / (1 + (1 + c) / c * (Real.sin θ ^ 2 / Real.cos θ ^ 2)) *
          (k * (1 / Real.cos θ ^ 2)))
        = (s * k) * (1 / (1 + (1 + c) / c * (Real.sin θ ^ 2 / Real.cos θ ^ 2)) *
            (1 / Real.cos θ ^ 2)) := by ring
      _ = c / (Real.sin θ ^ 2 + c) := by
          rw [hsk, one_mul]
          field_simp [hc.ne', hcos_ne, hden_pos.ne', hinner_ne]
          rw [hcos_sq]
          ring
  rw [hnum_eq]
  field_simp [hden_pos.ne']
  ring

private lemma integral_sin_sq_div_sin_sq_add {c : ℝ} (hc : 0 < c) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 / (Real.sin θ ^ 2 + c)) =
      (Real.pi / 2) * (1 - Real.sqrt (c / (1 + c))) := by
  have h1c : 0 < 1 + c := by linarith
  set s : ℝ := Real.sqrt (c / (1 + c))
  set k : ℝ := Real.sqrt ((1 + c) / c)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (by positivity)
  set G : ℝ → ℝ := fun θ ↦ θ - s * Real.arctan (k * Real.tan θ)
  have hpi2 : (0 : ℝ) < Real.pi / 2 := div_pos Real.pi_pos two_pos
  have hint : IntervalIntegrable (fun θ : ℝ ↦ Real.sin θ ^ 2 / (Real.sin θ ^ 2 + c))
      volume 0 (Real.pi / 2) := by
    refine Continuous.intervalIntegrable ?_ 0 (Real.pi / 2)
    exact (Real.continuous_sin.pow 2).div
      ((Real.continuous_sin.pow 2).add continuous_const) fun θ ↦ by positivity
  have hG0 : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have htan0 : ContinuousAt Real.tan 0 := by
      refine Real.continuousAt_tan.mpr ?_
      rw [Real.cos_zero]
      exact one_ne_zero
    have hG_cont : ContinuousAt G 0 :=
      continuousAt_id.sub (continuousAt_const.mul
        (Real.continuous_arctan.continuousAt.comp (continuousAt_const.mul htan0)))
    have hval : G 0 = 0 := by simp [G]
    simpa only [hval] using hG_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hGpi2 : Tendsto G (𝓝[<] (Real.pi / 2)) (𝓝 ((Real.pi / 2) * (1 - s))) := by
    have hktan : Tendsto (fun θ : ℝ ↦ k * Real.tan θ) (𝓝[<] (Real.pi / 2)) atTop :=
      Filter.Tendsto.const_mul_atTop hk_pos Real.tendsto_tan_pi_div_two
    have harctan : Tendsto (fun θ : ℝ ↦ Real.arctan (k * Real.tan θ))
        (𝓝[<] (Real.pi / 2)) (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hktan
    have hid : Tendsto (fun θ : ℝ ↦ θ) (𝓝[<] (Real.pi / 2)) (𝓝 (Real.pi / 2)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hsub := hid.sub (harctan.const_mul s)
    convert hsub using 2
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hpi2
    (fun θ hθ ↦ trig_resolvent_hasDerivAt hc hθ) hint hG0 hGpi2, sub_zero]

/-- Exact expectation of $Q(\sqrt{a Y})$ when $Y$ follows `ProbabilityTheory.expMeasure r`
($r > 0$, $a \ge 0$):
$$
  \int Q(\sqrt{a y})\,\mathrm{d}(\mathrm{expMeasure}\;r)(y)
    = \frac{1}{2}\left(1 - \sqrt{\frac{a}{2 r + a}}\right).
$$ -/
theorem integral_gaussianQ_sqrt_expMeasure {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    ∫ y, gaussianQ (Real.sqrt (a * y)) ∂expMeasure r =
      (1 - Real.sqrt (a / (2 * r + a))) / 2 := by
  have hprob : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [gaussianQ_zero]
  · have hae : (fun y : ℝ ↦ gaussianQ (Real.sqrt (a * y))) =ᵐ[expMeasure r]
        fun y : ℝ ↦ Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          Real.exp (-(a / (2 * Real.sin θ ^ 2)) * y) := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with y hy
      rw [gaussianQ_eq_craigIntegral (Real.sqrt_nonneg (a * y))]
      congr 1
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [Real.sq_sqrt (by positivity)]
      congr 1
      ring
    rw [integral_congr_ae hae, integral_const_mul]
    set ν : Measure ℝ := volume.restrict (uIoc 0 (Real.pi / 2))
    have hν_fin : IsFiniteMeasure ν := by
      dsimp only [ν]
      rw [uIoc_of_le (by positivity)]
      infer_instance
    let f : ℝ → ℝ → ℝ := fun θ y ↦ Real.exp (-(a / (2 * Real.sin θ ^ 2)) * y)
    have hf_int : Integrable (Function.uncurry f) (ν.prod (expMeasure r)) := by
      refine (integrable_const (1 : ℝ)).mono' ?_ ?_
      · refine Measurable.aestronglyMeasurable ?_
        dsimp only [Function.uncurry, f]
        fun_prop
      · filter_upwards [Measure.quasiMeasurePreserving_snd.ae
          (TauCeti.Probability.ae_pos_expMeasure r)] with p hp
        dsimp only [Function.uncurry, f]
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        have hs_nonneg : 0 ≤ a / (2 * Real.sin p.1 ^ 2) := by positivity
        nlinarith
    rw [← intervalIntegral_integral_swap hf_int]
    set c : ℝ := a / (2 * r)
    have hc_pos : 0 < c := by positivity
    have hinner : (∫ θ in (0 : ℝ)..(Real.pi / 2), ∫ y, f θ y ∂expMeasure r) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 / (Real.sin θ ^ 2 + c) := by
      have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
      rw [intervalIntegral.integral_of_le hpi2, intervalIntegral.integral_of_le hpi2]
      refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
      dsimp only [f]
      rw [mgf_neg_expMeasure hr (by positivity)]
      have hsin_ne : Real.sin θ ≠ 0 := (sin_pos_of_mem_Ioc_pi_div_two hθ).ne'
      dsimp only [c]
      field_simp [hr.ne', hsin_ne]
    rw [hinner, integral_sin_sq_div_sin_sq_add hc_pos]
    have hc_eq : c / (1 + c) = a / (2 * r + a) := by
      dsimp only [c]
      have h2ra : 2 * r + a ≠ 0 := by positivity
      field_simp [hr.ne', h2ra]
    rw [hc_eq]
    field_simp [Real.pi_pos.ne']

/-- Exact double-integral expectation formula for the product
$Q(\sqrt{a Y})\,Q(\sqrt{b Y})$ under `ProbabilityTheory.expMeasure r` ($r > 0$, $a, b \ge 0$):
$$
  \int Q(\sqrt{a y})\,Q(\sqrt{b y})\,\mathrm{d}(\mathrm{expMeasure}\;r)(y)
    = \frac{1}{\pi^2} \int_0^{\pi / 2} \int_0^{\pi / 2}
      \left(1 + \frac{a / \sin^2 \theta_1 + b / \sin^2 \theta_2}{2 r}\right)^{-1}
      \mathrm{d}\theta_2\,\mathrm{d}\theta_1.
$$ -/
theorem integral_gaussianQ_sqrt_mul_expMeasure {r a b : ℝ} (hr : 0 < r) (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    ∫ y, gaussianQ (Real.sqrt (a * y)) * gaussianQ (Real.sqrt (b * y)) ∂expMeasure r =
      (Real.pi ^ 2)⁻¹ * ∫ θ₁ in (0 : ℝ)..(Real.pi / 2), ∫ θ₂ in (0 : ℝ)..(Real.pi / 2),
        (1 + (a / Real.sin θ₁ ^ 2 + b / Real.sin θ₂ ^ 2) / (2 * r))⁻¹ := by
  have hprob : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  let K : ℝ → ℝ → ℝ → ℝ := fun θ₁ θ₂ y ↦
    Real.exp (-(a / (2 * Real.sin θ₁ ^ 2) + b / (2 * Real.sin θ₂ ^ 2)) * y)
  have hae : (fun y : ℝ ↦ gaussianQ (Real.sqrt (a * y)) * gaussianQ (Real.sqrt (b * y)))
      =ᵐ[expMeasure r]
      fun y : ℝ ↦ (Real.pi ^ 2)⁻¹ * ∫ θ₁ in (0 : ℝ)..(Real.pi / 2),
        ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), K θ₁ θ₂ y := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with y hy
    rw [gaussianQ_eq_craigIntegral (Real.sqrt_nonneg (a * y)),
      gaussianQ_eq_craigIntegral (Real.sqrt_nonneg (b * y))]
    set I₁ : ℝ := ∫ θ₁ in (0 : ℝ)..(Real.pi / 2),
      Real.exp (-Real.sqrt (a * y) ^ 2 / (2 * Real.sin θ₁ ^ 2))
    set I₂ : ℝ := ∫ θ₂ in (0 : ℝ)..(Real.pi / 2),
      Real.exp (-Real.sqrt (b * y) ^ 2 / (2 * Real.sin θ₂ ^ 2))
    rw [show Real.pi⁻¹ * I₁ * (Real.pi⁻¹ * I₂) = (Real.pi ^ 2)⁻¹ * (I₁ * I₂) by ring]
    congr 1
    dsimp only [I₁, I₂]
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun θ₁ _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ₂ _ ↦ ?_
    dsimp only [K]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← Real.exp_add]
    congr 1
    ring
  rw [integral_congr_ae hae, integral_const_mul]
  congr 1
  set ν : Measure ℝ := volume.restrict (uIoc 0 (Real.pi / 2))
  have hν_fin : IsFiniteMeasure ν := by
    dsimp only [ν]
    rw [uIoc_of_le hpi2]
    infer_instance
  let g : ℝ → ℝ → ℝ := fun θ₁ y ↦ ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), K θ₁ θ₂ y
  have hg_int : Integrable (Function.uncurry g) (ν.prod (expMeasure r)) := by
    refine (integrable_const (Real.pi / 2)).mono' ?_ ?_
    · have hmeasK : StronglyMeasurable (fun q : (ℝ × ℝ) × ℝ ↦ K q.1.1 q.2 q.1.2) := by
        refine Measurable.stronglyMeasurable ?_
        dsimp only [K]
        fun_prop
      have hsm : StronglyMeasurable (fun p : ℝ × ℝ ↦ ∫ θ₂, K p.1 θ₂ p.2 ∂ν) :=
        hmeasK.integral_prod_right'
      refine hsm.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only [Function.uncurry, g, ν]
      rw [uIoc_of_le hpi2, ← intervalIntegral.integral_of_le hpi2]
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (TauCeti.Probability.ae_pos_expMeasure r)] with p hp
      dsimp only [Function.uncurry, g]
      have hK_int : IntervalIntegrable (fun θ₂ ↦ K p.1 θ₂ p.2) volume 0 (Real.pi / 2) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi2]
        refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono' ?_ ?_
        · refine Measurable.aestronglyMeasurable ?_
          dsimp only [K]
          fun_prop
        · refine Filter.Eventually.of_forall fun θ₂ ↦ ?_
          dsimp only [K]
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
          have hs : 0 ≤ a / (2 * Real.sin p.1 ^ 2) + b / (2 * Real.sin θ₂ ^ 2) := by positivity
          nlinarith
      have hnn : 0 ≤ ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), K p.1 θ₂ p.2 :=
        intervalIntegral.integral_nonneg hpi2 fun θ₂ _ ↦ (Real.exp_pos _).le
      rw [Real.norm_of_nonneg hnn]
      have hle : (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), K p.1 θ₂ p.2) ≤
          ∫ _ in (0 : ℝ)..(Real.pi / 2), (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on hpi2 hK_int intervalIntegrable_const fun θ₂ _ ↦ ?_
        dsimp only [K]
        rw [Real.exp_le_one_iff]
        have hs : 0 ≤ a / (2 * Real.sin p.1 ^ 2) + b / (2 * Real.sin θ₂ ^ 2) := by positivity
        nlinarith
      simpa using hle
  rw [← intervalIntegral_integral_swap hg_int]
  refine intervalIntegral.integral_congr fun θ₁ _ ↦ ?_
  dsimp only [g]
  have hh_int : Integrable (Function.uncurry (fun θ₂ y ↦ K θ₁ θ₂ y))
      (ν.prod (expMeasure r)) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      dsimp only [Function.uncurry, K]
      fun_prop
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (TauCeti.Probability.ae_pos_expMeasure r)] with p hp
      dsimp only [Function.uncurry, K]
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      have hs : 0 ≤ a / (2 * Real.sin θ₁ ^ 2) + b / (2 * Real.sin p.1 ^ 2) := by positivity
      nlinarith
  rw [← intervalIntegral_integral_swap hh_int]
  refine intervalIntegral.integral_congr fun θ₂ _ ↦ ?_
  dsimp only [K]
  set s : ℝ := a / (2 * Real.sin θ₁ ^ 2) + b / (2 * Real.sin θ₂ ^ 2)
  have hs_nonneg : 0 ≤ s := by positivity
  rw [mgf_neg_expMeasure hr hs_nonneg]
  have hrs_ne : r + s ≠ 0 := by linarith
  have hs_div : s / r = (a / Real.sin θ₁ ^ 2 + b / Real.sin θ₂ ^ 2) / (2 * r) := by
    dsimp only [s]
    rw [div_mul_eq_div_div_swap a 2, div_mul_eq_div_div_swap b 2]
    field_simp [hr.ne']
  rw [← hs_div, show 1 + s / r = (r + s) / r by field_simp [hr.ne'], inv_div]

end ProbabilityTheory
