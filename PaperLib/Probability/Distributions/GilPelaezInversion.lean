module

public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.CDF

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Dirichlet Sine Integral and Gil–Pelaez Characteristic Function Inversion

Proves the uniform bound and improper limit for the Dirichlet sine integral
$\int_a^b \frac{\sin t}{t}\,dt$, the scaled improper Dirichlet limit
$\lim_{(a,b) \to (0^+, \infty)} \int_a^b \frac{\sin(ut)}{t}\,dt
= \frac{\pi}{2}\mathrm{sgn}(u)$, and the classical Gil–Pelaez characteristic function
inversion theorems for probability measures on $\mathbb{R}$.

## Main declarations

- `Real.integral_sin_div_Ioc_le`: uniform bound
  $\left|\int_{(a, b]} \frac{\sin t}{t}\,dt\right| \le 4$ for $0 \le a \le b$.
- `Real.tendsto_integral_sin_div_Ioc`: Dirichlet sine integral
  $\lim_{R \to \infty} \int_{(0, R]} \frac{\sin t}{t}\,dt = \frac{\pi}{2}$.
- `Real.tendsto_integral_sin_mul_div_Ioc`: scaled Dirichlet limit
  $\lim_{(a, b) \to (0^+, \infty)} \int_{(a, b]} \frac{\sin(ut)}{t}\,dt
  = \frac{\pi}{2}\mathrm{sgn}(u)$.
- `ProbabilityTheory.tendsto_integral_charFun_gilPelaez`: symmetric characteristic-function
  inversion limit
  $\lim_{(a, b) \to (0^+, \infty)} \frac{1}{\pi}
  \int_{(a, b]} \frac{\mathrm{Im}(e^{-itx}\varphi_\mu(t))}{t}\,dt
  = \frac{1}{2}(\mu((x, \infty)) - \mu((-\infty, x)))$.
- `ProbabilityTheory.measureReal_Iio_eq_half_sub_integral_charFun`: improper integral form of
  symmetric Gil–Pelaez inversion
  $\frac{1}{2}(\mu((x, \infty)) - \mu((-\infty, x))) = \frac{1}{\pi}\int_{(0, \infty)}
  \frac{\mathrm{Im}(e^{-itx}\varphi_\mu(t))}{t}\,dt$ when the integrand is integrable on
  $(0, \infty)$.
- `ProbabilityTheory.cdf_eq_half_sub_integral_charFun`: cumulative distribution function inversion
  $F_\mu(x) = \frac{1}{2} - \frac{1}{\pi}\int_{(0, \infty)}
  \frac{\mathrm{Im}(e^{-itx}\varphi_\mu(t))}{t}\,dt$ at continuity points $\mu(\{x\}) = 0$.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace Real

private lemma abs_sin_div_le_one {t : ℝ} (ht : 0 < t) : |Real.sin t / t| ≤ 1 := by
  rw [abs_div, abs_of_pos ht, div_le_one ht]
  exact Real.abs_sin_le_abs.trans_eq (abs_of_pos ht)

private lemma integrableOn_sin_div_Ioc {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ ↦ Real.sin t / t) (Ioc a b) := by
  have hmeas : Measurable (fun t : ℝ ↦ Real.sin t / t) := by fun_prop
  refine Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hmeas.aestronglyMeasurable
    (M := 1) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs]
  exact abs_sin_div_le_one (ha.trans_lt ht.1)

private lemma abs_integral_sin_div_Ioc_le_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |∫ t in Ioc a b, Real.sin t / t| ≤ b - a := by
  calc |∫ t in Ioc a b, Real.sin t / t|
      ≤ ∫ t in Ioc a b, |Real.sin t / t| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun t : ℝ ↦ Real.sin t / t)
    _ ≤ ∫ _ in Ioc a b, (1 : ℝ) := by
        refine setIntegral_mono_on (integrableOn_sin_div_Ioc ha).abs
          (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc ?_
        intro t ht
        exact abs_sin_div_le_one (ha.trans_lt ht.1)
    _ = b - a := by simp [Real.volume_real_Ioc_of_le hab]

private lemma abs_integral_sin_div_Ioc_ge_one_le {c b : ℝ} (hc : 1 ≤ c) (hcb : c ≤ b) :
    |∫ t in Ioc c b, Real.sin t / t| ≤ 3 := by
  have hpos : ∀ t ∈ uIcc c b, 0 < t := by
    intro t ht
    rw [uIcc_of_le hcb] at ht
    linarith [ht.1]
  have hu : ∀ t ∈ uIcc c b, HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(t ^ 2)⁻¹) t :=
    fun t ht ↦ hasDerivAt_inv (hpos t ht).ne'
  have hv : ∀ t ∈ uIcc c b, HasDerivAt (fun x : ℝ ↦ -Real.cos x) (Real.sin t) t := by
    intro t _
    convert (Real.hasDerivAt_cos t).neg using 1
    ring
  have hu' : IntervalIntegrable (fun t : ℝ ↦ -(t ^ 2)⁻¹) volume c b := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    exact ((continuousOn_pow 2).inv₀ fun x hx ↦ pow_ne_zero 2 (hpos x hx).ne').neg t ht
  have hu2' : IntervalIntegrable (fun t : ℝ ↦ (t ^ 2)⁻¹) volume c b := by
    convert hu'.neg using 1
    ext t
    simp
  have hv' : IntervalIntegrable Real.sin volume c b := Real.continuous_sin.intervalIntegrable c b
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hrewrite : ∫ t in Ioc c b, Real.sin t / t =
      Real.cos c / c - Real.cos b / b - ∫ t in c..b, Real.cos t / t ^ 2 := by
    rw [← intervalIntegral.integral_of_le hcb]
    have hfun : (fun t : ℝ ↦ Real.sin t / t) = fun t : ℝ ↦ t⁻¹ * Real.sin t := by
      ext t; ring
    rw [hfun, hibp]
    have hfun2 : (fun t : ℝ ↦ -(t ^ 2)⁻¹ * -Real.cos t) = fun t : ℝ ↦ Real.cos t / t ^ 2 := by
      ext t; ring
    rw [hfun2]
    ring
  have htail_deriv : ∀ t ∈ uIcc c b, HasDerivAt (fun x : ℝ ↦ -x⁻¹) ((t ^ 2)⁻¹) t := by
    intro t ht
    have h := (hasDerivAt_inv (hpos t ht).ne').neg
    rw [neg_neg] at h
    exact h
  have htail_int : ∫ t in c..b, (t ^ 2)⁻¹ = c⁻¹ - b⁻¹ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt htail_deriv hu2']
    ring
  have htail_le : |∫ t in c..b, Real.cos t / t ^ 2| ≤ 1 := by
    have hnorm : |∫ t in c..b, Real.cos t / t ^ 2| ≤ ∫ t in c..b, |Real.cos t / t ^ 2| := by
      rw [← Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_integral_norm hcb
    have hmono : ∫ t in c..b, |Real.cos t / t ^ 2| ≤ ∫ t in c..b, (t ^ 2)⁻¹ := by
      refine intervalIntegral.integral_mono_on hcb ?_ hu2' ?_
      · refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
        exact (Real.continuous_cos.continuousOn.div
          (continuousOn_pow 2) fun x hx ↦ pow_ne_zero 2 (hpos x hx).ne').abs t ht
      · intro t ht
        rw [abs_div, abs_of_pos (sq_pos_of_pos (hpos t (uIcc_of_le hcb ▸ ht))), div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr (sq_nonneg t)) (Real.abs_cos_le_one t)
    have hc1 : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc
    have hb0 : 0 ≤ b⁻¹ := inv_nonneg.mpr (by linarith)
    linarith
  have hc0 : 0 < c := by linarith
  have hb0 : 0 < b := by linarith
  have hc_bound : |Real.cos c / c| ≤ 1 := by
    rw [abs_div, abs_of_pos hc0, div_le_one hc0]
    exact (Real.abs_cos_le_one c).trans hc
  have hb_bound : |Real.cos b / b| ≤ 1 := by
    rw [abs_div, abs_of_pos hb0, div_le_one hb0]
    exact (Real.abs_cos_le_one b).trans (by linarith)
  rw [hrewrite]
  calc |Real.cos c / c - Real.cos b / b - ∫ t in c..b, Real.cos t / t ^ 2|
      ≤ |Real.cos c / c - Real.cos b / b| + |∫ t in c..b, Real.cos t / t ^ 2| :=
        abs_sub _ _
    _ ≤ (|Real.cos c / c| + |Real.cos b / b|) + |∫ t in c..b, Real.cos t / t ^ 2| := by
        gcongr
        exact abs_sub _ _
    _ ≤ (1 + 1) + 1 := by linarith
    _ = 3 := by norm_num

/-- **Uniform bound for the Dirichlet sine integral:** for any `0 ≤ a ≤ b`,
`|∫ t in Ioc a b, Real.sin t / t| ≤ 4`. -/
theorem integral_sin_div_Ioc_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |∫ t in Ioc a b, Real.sin t / t| ≤ 4 := by
  by_cases hb1 : b ≤ 1
  · exact (abs_integral_sin_div_Ioc_le_sub ha hab).trans (by linarith)
  · push Not at hb1
    set c : ℝ := max a 1
    have hac : a ≤ c := le_max_left a 1
    have hcb : c ≤ b := max_le hab hb1.le
    have hca : c - a ≤ 1 := by
      rcases le_total a 1 with ha1 | ha1
      · simp [c, max_eq_right ha1]; linarith
      · simp [c, max_eq_left ha1]
    have hunion : Ioc a b = Ioc a c ∪ Ioc c b := (Ioc_union_Ioc_eq_Ioc hac hcb).symm
    have hdisj : Disjoint (Ioc a c) (Ioc c b) :=
      disjoint_left.mpr fun _ ht1 ht2 ↦ lt_irrefl _ (ht2.1.trans_le ht1.2)
    have hsplit : ∫ t in Ioc a b, Real.sin t / t =
        (∫ t in Ioc a c, Real.sin t / t) + (∫ t in Ioc c b, Real.sin t / t) := by
      rw [hunion]
      exact setIntegral_union hdisj measurableSet_Ioc
        (integrableOn_sin_div_Ioc ha) (integrableOn_sin_div_Ioc (ha.trans hac))
    rw [hsplit]
    calc |(∫ t in Ioc a c, Real.sin t / t) + (∫ t in Ioc c b, Real.sin t / t)|
        ≤ |∫ t in Ioc a c, Real.sin t / t| + |∫ t in Ioc c b, Real.sin t / t| :=
          abs_add_le _ _
      _ ≤ (c - a) + 3 :=
          add_le_add (abs_integral_sin_div_Ioc_le_sub ha hac)
            (abs_integral_sin_div_Ioc_ge_one_le (le_max_right a 1) hcb)
      _ ≤ 4 := by linarith

private lemma integral_sin_mul_exp_Ioc (R u : ℝ) (hR : 0 ≤ R) :
    ∫ t in Ioc 0 R, Real.sin t * Real.exp (-t * u) =
      (1 - Real.exp (-R * u) * (Real.cos R + u * Real.sin R)) / (1 + u ^ 2) := by
  have hu2 : 0 < 1 + u ^ 2 := by positivity
  let F : ℝ → ℝ := fun t ↦ -Real.exp (-t * u) * (Real.cos t + u * Real.sin t) / (1 + u ^ 2)
  have hderiv : ∀ t ∈ uIcc 0 R, HasDerivAt F (Real.sin t * Real.exp (-t * u)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ -x * u) (-u) t := by
      simpa using ((hasDerivAt_id t).neg.mul_const u)
    have h2a := (Real.hasDerivAt_exp (-t * u)).comp t h1
    have h2 : HasDerivAt (fun x : ℝ ↦ -Real.exp (-x * u)) (-(Real.exp (-t * u) * (-u))) t :=
      h2a.neg
    have h3 : HasDerivAt (fun x : ℝ ↦ Real.cos x + u * Real.sin x)
        (-Real.sin t + u * Real.cos t) t :=
      (Real.hasDerivAt_cos t).add ((Real.hasDerivAt_sin t).const_mul u)
    have h4 := (h2.mul h3).div_const (1 + u ^ 2)
    convert h4 using 1
    field_simp [hu2.ne']
    ring
  have hcont : Continuous (fun t : ℝ ↦ Real.sin t * Real.exp (-t * u)) := by fun_prop
  rw [← intervalIntegral.integral_of_le hR,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 R)]
  simp only [F, neg_zero, zero_mul, Real.exp_zero, Real.cos_zero, Real.sin_zero, mul_zero,
    add_zero, neg_mul, one_mul]
  ring

private lemma sin_div_eq_integral_exp {t : ℝ} (ht : 0 < t) :
    Real.sin t / t = ∫ u in Ioi (0 : ℝ), Real.sin t * Real.exp (-t * u) := by
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr ht) 0]
  simp [div_eq_mul_inv, mul_comm]

private lemma integrable_sin_mul_exp_prod (R : ℝ) :
    Integrable (Function.uncurry fun t u : ℝ ↦ Real.sin t * Real.exp (-t * u))
      ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  rw [MeasureTheory.integrable_prod_iff]
  · refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht.1) 0).const_mul (Real.sin t)
    · have hbound : ∀ᵐ t ∂(volume.restrict (Ioc 0 R)),
          ‖∫ u in Ioi (0 : ℝ),
            ‖Function.uncurry (fun t u : ℝ ↦ Real.sin t * Real.exp (-t * u)) (t, u)‖‖ ≤ 1 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have ht0 : 0 < t := ht.1
        have hcalc : ∫ u in Ioi (0 : ℝ), ‖Real.sin t * Real.exp (-t * u)‖ = |Real.sin t| / t := by
          simp_rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr ht0) 0]
          simp [div_eq_mul_inv, mul_comm]
        dsimp only [Function.uncurry]
        rw [Real.norm_eq_abs, hcalc, abs_div, abs_abs, abs_of_pos ht0]
        simpa [abs_div, abs_of_pos ht0] using abs_sin_div_le_one ht0
      have hasm : AEStronglyMeasurable
          (fun t : ℝ ↦ ∫ u in Ioi (0 : ℝ),
            ‖Function.uncurry (fun t u : ℝ ↦ Real.sin t * Real.exp (-t * u)) (t, u)‖)
          volume :=
        (by fun_prop : Continuous (fun p : ℝ × ℝ ↦
          ‖Function.uncurry (fun t u : ℝ ↦ Real.sin t * Real.exp (-t * u))
            p‖)).aestronglyMeasurable.integral_prod_right'
      exact Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hasm hbound
  · exact (by fun_prop : Continuous
      (Function.uncurry fun t u : ℝ ↦ Real.sin t * Real.exp (-t * u))).aestronglyMeasurable

/-- **Dirichlet sine integral:** `∫ t in Ioc 0 R, Real.sin t / t → Real.pi / 2` as `R → ∞`. -/
theorem tendsto_integral_sin_div_Ioc :
    Tendsto (fun R : ℝ ↦ ∫ t in Ioc 0 R, Real.sin t / t) atTop (𝓝 (Real.pi / 2)) := by
  have heq : ∀ᶠ R : ℝ in atTop, ∫ t in Ioc 0 R, Real.sin t / t =
      ∫ u in Ioi (0 : ℝ),
        (1 - Real.exp (-R * u) * (Real.cos R + u * Real.sin R)) / (1 + u ^ 2) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hR0 : 0 < R := by linarith
    have h1 : ∫ t in Ioc 0 R, Real.sin t / t =
        ∫ t in Ioc 0 R, ∫ u in Ioi (0 : ℝ), Real.sin t * Real.exp (-t * u) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      exact sin_div_eq_integral_exp ht.1
    rw [h1, MeasureTheory.integral_integral_swap (integrable_sin_mul_exp_prod R)]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    exact integral_sin_mul_exp_Ioc R u hR0.le
  have hlim : Tendsto
      (fun R : ℝ ↦ ∫ u in Ioi (0 : ℝ),
        (1 - Real.exp (-R * u) * (Real.cos R + u * Real.sin R)) / (1 + u ^ 2))
      atTop (𝓝 (∫ u in Ioi (0 : ℝ), (1 + u ^ 2)⁻¹)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u : ℝ ↦ 2 * (1 + u ^ 2)⁻¹)
      (Eventually.of_forall fun R ↦ ?_) ?_
      (integrable_inv_one_add_sq.integrableOn.const_mul 2) ?_
    · refine Continuous.aestronglyMeasurable ?_
      exact (continuous_const.sub ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).mul
        (continuous_const.add (continuous_id.mul continuous_const)))).div
        (continuous_const.add (continuous_pow 2)) fun u ↦ (by positivity : 1 + u ^ 2 ≠ 0)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      have hu2 : 0 < 1 + u ^ 2 := by positivity
      have hexp_le : Real.exp (-R * u) ≤ Real.exp (-u) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hlin_le : Real.exp (-u) * (1 + u) ≤ 1 := by
        have h := Real.add_one_le_exp u
        calc Real.exp (-u) * (1 + u)
            ≤ Real.exp (-u) * Real.exp u :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have htrig : |Real.cos R + u * Real.sin R| ≤ 1 + u := by
        calc |Real.cos R + u * Real.sin R|
            ≤ |Real.cos R| + |u * Real.sin R| := abs_add_le _ _
          _ = |Real.cos R| + u * |Real.sin R| := by rw [abs_mul, abs_of_pos hu0]
          _ ≤ 1 + u * 1 := add_le_add (Real.abs_cos_le_one R)
              (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one R) hu0.le)
          _ = 1 + u := by ring
      have hnum : |1 - Real.exp (-R * u) * (Real.cos R + u * Real.sin R)| ≤ 2 := by
        calc |1 - Real.exp (-R * u) * (Real.cos R + u * Real.sin R)|
            ≤ |(1 : ℝ)| + |Real.exp (-R * u) * (Real.cos R + u * Real.sin R)| := abs_sub _ _
          _ = 1 + Real.exp (-R * u) * |Real.cos R + u * Real.sin R| := by
              rw [abs_one, abs_mul, abs_of_pos (Real.exp_pos _)]
          _ ≤ 1 + Real.exp (-u) * (1 + u) := by gcongr
          _ ≤ 2 := by linarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hu2, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hu2.le)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      have hexp0 : Tendsto (fun R : ℝ ↦ Real.exp (-R * u)) atTop (𝓝 0) := by
        have hlin : Tendsto (fun R : ℝ ↦ -R * u) atTop atBot := by
          simpa [mul_comm] using
            tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hu0) tendsto_id
        exact Real.tendsto_exp_atBot.comp hlin
      have hosc : Tendsto (fun R : ℝ ↦ Real.exp (-R * u) * (Real.cos R + u * Real.sin R))
          atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun R ↦ ?_) (by simpa using hexp0.mul_const (1 + u))
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have htrig : |Real.cos R + u * Real.sin R| ≤ 1 + u := by
          calc |Real.cos R + u * Real.sin R|
              ≤ |Real.cos R| + |u * Real.sin R| := abs_add_le _ _
            _ = |Real.cos R| + u * |Real.sin R| := by rw [abs_mul, abs_of_pos hu0]
            _ ≤ 1 + u * 1 := add_le_add (Real.abs_cos_le_one R)
                (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one R) hu0.le)
            _ = 1 + u := by ring
        rw [← neg_mul]
        exact mul_le_mul_of_nonneg_left htrig (Real.exp_pos _).le
      have hlim_u : Tendsto
          (fun R : ℝ ↦ (1 - Real.exp (-R * u) * (Real.cos R + u * Real.sin R)) / (1 + u ^ 2))
          atTop (𝓝 ((1 - 0) / (1 + u ^ 2))) :=
        (tendsto_const_nhds.sub hosc).div_const _
      simpa [one_div] using hlim_u
  have hval : ∫ u in Ioi (0 : ℝ), (1 + u ^ 2)⁻¹ = Real.pi / 2 := by
    simp [integral_Ioi_inv_one_add_sq]
  rw [hval] at hlim
  exact hlim.congr' (heq.mono fun _ h ↦ h.symm)

private lemma integral_sin_mul_div_Ioc_of_pos {u a b : ℝ} (hu : 0 < u) (hab : a ≤ b) :
    ∫ t in Ioc a b, Real.sin (u * t) / t = ∫ s in Ioc (u * a) (u * b), Real.sin s / s := by
  have hub : u * a ≤ u * b := mul_le_mul_of_nonneg_left hab hu.le
  rw [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hub]
  have hcomp := intervalIntegral.integral_comp_mul_left (fun s : ℝ ↦ Real.sin s / s)
    hu.ne' (a := a) (b := b)
  have hfun : (fun t : ℝ ↦ Real.sin (u * t) / (u * t)) =
      fun t : ℝ ↦ u⁻¹ * (Real.sin (u * t) / t) := by
    ext t; ring
  rw [hfun, intervalIntegral.integral_const_mul, smul_eq_mul] at hcomp
  exact mul_left_cancel₀ (inv_ne_zero hu.ne') hcomp

private lemma abs_integral_sin_mul_div_Ioc_le (u : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |∫ t in Ioc a b, Real.sin (u * t) / t| ≤ 4 := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hneg : (fun t : ℝ ↦ Real.sin (u * t) / t) =
        fun t : ℝ ↦ -(Real.sin ((-u) * t) / t) := by
      ext t; rw [neg_mul, Real.sin_neg]; ring
    rw [hneg, integral_neg, abs_neg,
      integral_sin_mul_div_Ioc_of_pos (neg_pos.mpr hu) hab]
    exact integral_sin_div_Ioc_le (mul_nonneg (neg_nonneg.mpr hu.le) ha)
      (mul_le_mul_of_nonneg_left hab (neg_nonneg.mpr hu.le))
  · simp
  · rw [integral_sin_mul_div_Ioc_of_pos hu hab]
    exact integral_sin_div_Ioc_le (mul_nonneg hu.le ha) (mul_le_mul_of_nonneg_left hab hu.le)

private lemma tendsto_integral_sin_mul_div_Ioc_of_pos {u : ℝ} (hu : 0 < u) :
    Tendsto (fun p : ℝ × ℝ ↦ ∫ t in Ioc p.1 p.2, Real.sin (u * t) / t)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (Real.pi / 2)) := by
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop,
      ∫ t in Ioc p.1 p.2, Real.sin (u * t) / t =
        (∫ s in Ioc 0 (u * p.2), Real.sin s / s) -
          (∫ s in Ioc 0 (u * p.1), Real.sin s / s) := by
    have hp1 : ∀ᶠ a : ℝ in 𝓝[>] 0, a ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
    have hp2 : ∀ᶠ b : ℝ in atTop, (1 : ℝ) ≤ b := eventually_ge_atTop 1
    filter_upwards [Filter.Eventually.prod_mk hp1 hp2] with p hp
    have hab : p.1 ≤ p.2 := le_trans hp.1.2.le hp.2
    rw [integral_sin_mul_div_Ioc_of_pos hu hab]
    have hua : 0 ≤ u * p.1 := mul_nonneg hu.le hp.1.1.le
    have huab : u * p.1 ≤ u * p.2 := mul_le_mul_of_nonneg_left hab hu.le
    have hunion : Ioc 0 (u * p.2) = Ioc 0 (u * p.1) ∪ Ioc (u * p.1) (u * p.2) :=
      (Ioc_union_Ioc_eq_Ioc hua huab).symm
    have hdisj : Disjoint (Ioc 0 (u * p.1)) (Ioc (u * p.1) (u * p.2)) :=
      disjoint_left.mpr fun _ ht1 ht2 ↦ lt_irrefl _ (ht2.1.trans_le ht1.2)
    have hsplit : ∫ s in Ioc 0 (u * p.2), Real.sin s / s =
        (∫ s in Ioc 0 (u * p.1), Real.sin s / s) +
          (∫ s in Ioc (u * p.1) (u * p.2), Real.sin s / s) := by
      rw [hunion]
      exact setIntegral_union hdisj measurableSet_Ioc
        (integrableOn_sin_div_Ioc le_rfl) (integrableOn_sin_div_Ioc hua)
    linarith
  have hmul_top : Tendsto (fun b : ℝ ↦ u * b) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hu (tendsto_id : Tendsto id atTop atTop)
  have htop : Tendsto (fun p : ℝ × ℝ ↦ ∫ s in Ioc 0 (u * p.2), Real.sin s / s)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (Real.pi / 2)) :=
    tendsto_integral_sin_div_Ioc.comp (hmul_top.comp tendsto_snd)
  have hbot : Tendsto (fun p : ℝ × ℝ ↦ ∫ s in Ioc 0 (u * p.1), Real.sin s / s)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
    have ha0 : Tendsto (fun p : ℝ × ℝ ↦ u * p.1) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
      have h1 : Tendsto (fun a : ℝ ↦ u * a) (𝓝[>] 0) (𝓝 0) := by
        have hid : Tendsto (fun a : ℝ ↦ a) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ)) tendsto_id
        simpa using (tendsto_const_nhds (x := u)).mul hid
      exact h1.comp tendsto_fst
    refine squeeze_zero_norm' ?_ ha0
    filter_upwards [Filter.Eventually.prod_mk (Ioo_mem_nhdsGT zero_lt_one) Filter.univ_mem]
      with p hp
    rw [Real.norm_eq_abs]
    simpa [sub_zero] using abs_integral_sin_div_Ioc_le_sub le_rfl (mul_nonneg hu.le hp.1.1.le)
  have hsub := htop.sub hbot
  rw [sub_zero] at hsub
  exact hsub.congr' (hev.mono fun _ h ↦ h.symm)

/-- **Scaled Dirichlet sine limit:** for any `u : ℝ`,
`∫ t in Ioc a b, Real.sin (u * t) / t → (Real.pi / 2) * Real.sign u`
as `(a, b) → (0⁺, ∞)`. -/
theorem tendsto_integral_sin_mul_div_Ioc (u : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ ∫ t in Ioc p.1 p.2, Real.sin (u * t) / t)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 ((Real.pi / 2) * Real.sign u)) := by
  rcases lt_trichotomy u 0 with hu | hu | hu
  · rw [Real.sign_of_neg hu, mul_neg_one]
    have hfun : (fun p : ℝ × ℝ ↦ ∫ t in Ioc p.1 p.2, Real.sin (u * t) / t) =
        fun p : ℝ × ℝ ↦ -(∫ t in Ioc p.1 p.2, Real.sin ((-u) * t) / t) := by
      ext p
      have : (fun t : ℝ ↦ Real.sin (u * t) / t) = fun t : ℝ ↦ -(Real.sin ((-u) * t) / t) := by
        ext t; rw [neg_mul, Real.sin_neg]; ring
      rw [this, integral_neg]
    rw [hfun]
    exact (tendsto_integral_sin_mul_div_Ioc_of_pos (neg_pos.mpr hu)).neg
  · subst hu
    simp only [zero_mul, Real.sin_zero, zero_div, integral_zero, Real.sign_zero, mul_zero]
    exact tendsto_const_nhds
  · rw [Real.sign_of_pos hu, mul_one]
    exact tendsto_integral_sin_mul_div_Ioc_of_pos hu

end Real

namespace ProbabilityTheory

open Real

private lemma charFun_shift_im_div (μ : Measure ℝ) [IsProbabilityMeasure μ] (x t : ℝ) :
    (Complex.exp (-Complex.I * t * x) * charFun μ t).im / t =
      ∫ y : ℝ, Real.sin (t * (y - x)) / t ∂μ := by
  have hint : Integrable (fun y : ℝ ↦ Complex.exp (Complex.I * (t * (y - x)))) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) (ae_of_all _ fun y ↦ ?_)
    have : Complex.I * (t * (y - x)) = ((t * (y - x) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hmul : Complex.exp (-Complex.I * t * x) * charFun μ t =
      ∫ y : ℝ, Complex.exp (Complex.I * (t * (y - x))) ∂μ := by
    rw [charFun_apply_real, ← MeasureTheory.integral_const_mul]
    congr 1 with y
    rw [← Complex.exp_add]
    congr 1
    ring
  have him : (∫ y : ℝ, Complex.exp (Complex.I * (t * (y - x))) ∂μ).im =
      ∫ y : ℝ, Real.sin (t * (y - x)) ∂μ := by
    have hcomm := Complex.imCLM.integral_comp_comm hint
    simp only [Complex.imCLM_apply] at hcomm
    rw [← hcomm]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have : Complex.I * (t * (y - x)) = ((t * (y - x) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_im]
  rw [hmul, him, ← MeasureTheory.integral_div]

private lemma integrable_sin_mul_sub_div_prod {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (x : ℝ) {a b : ℝ} (ha : 0 < a) :
    Integrable (Function.uncurry fun t y : ℝ ↦ Real.sin (t * (y - x)) / t)
      ((volume.restrict (Ioc a b)).prod μ) := by
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp⟩
  have hmeas : Measurable (Function.uncurry fun t y : ℝ ↦ Real.sin (t * (y - x)) / t) := by
    unfold Function.uncurry
    fun_prop
  refine Integrable.mono' (integrable_const a⁻¹) hmeas.aestronglyMeasurable ?_
  have hae : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioc a b)).prod μ, p.1 ∈ Ioc a b := by
    rw [ae_iff]
    have hset : {p : ℝ × ℝ | ¬ p.1 ∈ Ioc a b} = (Ioc a b)ᶜ ×ˢ univ := by ext p; simp
    rw [hset, Measure.prod_prod]
    simp
  filter_upwards [hae] with p hp
  have ht0 : 0 < p.1 := ha.trans hp.1
  dsimp only [Function.uncurry]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos ht0]
  refine (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) ht0.le).trans ?_
  rw [one_div]
  exact inv_anti₀ ha hp.1.le

/-- **Symmetric Gil–Pelaez characteristic function inversion:** for any probability measure `μ` on
`ℝ` and any `x : ℝ`,
`(1 / Real.pi) * ∫ t in Ioc a b, (Complex.exp (-Complex.I * t * x) * charFun μ t).im / t`
converges to `(1 / 2) * (μ.real (Ioi x) - μ.real (Iio x))` as `(a, b) → (0⁺, ∞)`. -/
theorem tendsto_integral_charFun_gilPelaez {μ : Measure ℝ} [IsProbabilityMeasure μ] (x : ℝ) :
    Tendsto
      (fun p : ℝ × ℝ ↦ (1 / Real.pi) *
        ∫ t in Ioc p.1 p.2, (Complex.exp (-Complex.I * t * x) * charFun μ t).im / t)
      (𝓝[>] 0 ×ˢ atTop)
      (𝓝 ((1 / 2) * (μ.real (Ioi x) - μ.real (Iio x)))) := by
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop,
      ∫ t in Ioc p.1 p.2, (Complex.exp (-Complex.I * t * x) * charFun μ t).im / t =
        ∫ y : ℝ, (∫ t in Ioc p.1 p.2, Real.sin ((y - x) * t) / t) ∂μ := by
    filter_upwards [Filter.Eventually.prod_mk (Ioo_mem_nhdsGT zero_lt_one)
      (eventually_ge_atTop (1 : ℝ))] with p hp
    have : IsFiniteMeasure (volume.restrict (Ioc p.1 p.2)) := ⟨by simp⟩
    simp_rw [charFun_shift_im_div μ x]
    rw [MeasureTheory.integral_integral_swap
      (integrable_sin_mul_sub_div_prod (μ := μ) (b := p.2) x hp.1.1)]
    simp only [mul_comm _ (_ - x)]
  have hmeas_prod : ∀ p : ℝ × ℝ,
      AEStronglyMeasurable (fun y : ℝ ↦ ∫ t in Ioc p.1 p.2, Real.sin ((y - x) * t) / t) μ := by
    intro p
    have hm : Measurable (fun q : ℝ × ℝ ↦ Real.sin ((q.1 - x) * q.2) / q.2) := by fun_prop
    exact hm.aestronglyMeasurable.integral_prod_right'
  have hdct := tendsto_integral_filter_of_dominated_convergence
    (μ := μ)
    (F := fun (p : ℝ × ℝ) (y : ℝ) ↦ ∫ t in Ioc p.1 p.2, Real.sin ((y - x) * t) / t)
    (f := fun y : ℝ ↦ (Real.pi / 2) * Real.sign (y - x))
    (l := 𝓝[>] (0 : ℝ) ×ˢ atTop)
    (fun _ : ℝ ↦ (4 : ℝ))
    (Eventually.of_forall hmeas_prod)
    (by
      filter_upwards [Filter.Eventually.prod_mk (Ioo_mem_nhdsGT zero_lt_one)
        (eventually_ge_atTop (1 : ℝ))] with p hp
      filter_upwards with y
      rw [Real.norm_eq_abs]
      exact abs_integral_sin_mul_div_Ioc_le (y - x) hp.1.1.le (le_trans hp.1.2.le hp.2))
    (integrable_const 4)
    (ae_of_all _ fun y ↦ Real.tendsto_integral_sin_mul_div_Ioc (y - x))
  have hsign : ∫ y : ℝ, Real.sign (y - x) ∂μ = μ.real (Ioi x) - μ.real (Iio x) := by
    have hfun : (fun y : ℝ ↦ Real.sign (y - x)) =
        fun y : ℝ ↦ (Ioi x).indicator (fun _ ↦ (1 : ℝ)) y -
          (Iio x).indicator (fun _ ↦ (1 : ℝ)) y := by
      ext y
      rcases lt_trichotomy y x with hyx | hyx | hyx
      · rw [Real.sign_of_neg (sub_neg.mpr hyx),
          indicator_of_notMem (notMem_Ioi.mpr hyx.le), indicator_of_mem hyx]
        ring
      · rw [hyx, sub_self, Real.sign_zero,
          indicator_of_notMem (lt_irrefl x), indicator_of_notMem (lt_irrefl x)]
        ring
      · rw [Real.sign_of_pos (sub_pos.mpr hyx),
          indicator_of_mem hyx, indicator_of_notMem (notMem_Iio.mpr hyx.le)]
        ring
    rw [hfun, integral_sub ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi)
      ((integrable_const (1 : ℝ)).indicator measurableSet_Iio),
      integral_indicator_const _ measurableSet_Ioi,
      integral_indicator_const _ measurableSet_Iio]
    simp
  have hval : (1 / Real.pi) * ∫ y : ℝ, (Real.pi / 2) * Real.sign (y - x) ∂μ =
      (1 / 2) * (μ.real (Ioi x) - μ.real (Iio x)) := by
    rw [MeasureTheory.integral_const_mul, hsign]
    field_simp [Real.pi_ne_zero]
  rw [← hval]
  convert (hdct.congr' (hev.mono fun _ h ↦ h.symm)).const_mul (1 / Real.pi)

/-- **Improper-integral Gil–Pelaez inversion:** when `t ↦ (Complex.exp (-Complex.I * t * x) *
charFun μ t).im / t` is integrable on `Ioi 0`, `(1 / 2) * (μ.real (Ioi x) - μ.real (Iio x))`
equals `(1 / Real.pi)` times its integral over `Ioi 0`. -/
theorem measureReal_Iio_eq_half_sub_integral_charFun {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {x : ℝ}
    (hint : IntegrableOn
      (fun t : ℝ ↦ (Complex.exp (-Complex.I * t * x) * charFun μ t).im / t) (Ioi 0)) :
    (1 / 2) * (μ.real (Ioi x) - μ.real (Iio x)) =
      (1 / Real.pi) *
        ∫ t in Ioi (0 : ℝ), (Complex.exp (-Complex.I * t * x) * charFun μ t).im / t := by
  let f : ℝ → ℝ := fun t ↦ (Complex.exp (-Complex.I * t * x) * charFun μ t).im / t
  let p : ℕ → ℝ × ℝ := fun n ↦ ((1 : ℝ) / (n + 1 : ℕ), (n + 1 : ℝ))
  have hp1_pos : ∀ n : ℕ, 0 < (p n).1 := fun n ↦
    div_pos zero_lt_one (by exact_mod_cast Nat.succ_pos n)
  have hp1_lim : Tendsto (fun n : ℕ ↦ (p n).1) atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [p, Nat.cast_add_one] using hnat
  have hp1 : Tendsto (fun n : ℕ ↦ (p n).1) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hp1_lim, Eventually.of_forall hp1_pos⟩
  have hp2 : Tendsto (fun n : ℕ ↦ (p n).2) atTop atTop := by
    simpa [p] using tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h1 : Tendsto (fun n : ℕ ↦ (1 / Real.pi) * ∫ t in Ioc (p n).1 (p n).2, f t)
      atTop (𝓝 ((1 / 2) * (μ.real (Ioi x) - μ.real (Iio x)))) :=
    (tendsto_integral_charFun_gilPelaez x).comp (hp1.prodMk hp2)
  have h2 : Tendsto (fun n : ℕ ↦ ∫ t in Ioc (p n).1 (p n).2, f t)
      atTop (𝓝 (∫ t in Ioi (0 : ℝ), f t)) := by
    have heq : ∀ n : ℕ, ∫ t in Ioc (p n).1 (p n).2, f t =
        ∫ t in Ioi (0 : ℝ), (Ioc (p n).1 (p n).2).indicator f t := by
      intro n
      have hsub : Ioc (p n).1 (p n).2 ⊆ Ioi (0 : ℝ) := fun t ht ↦ lt_trans (hp1_pos n) ht.1
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub]
    simp_rw [heq]
    refine tendsto_integral_of_dominated_convergence (fun t : ℝ ↦ ‖f t‖)
      (fun n ↦ hint.aestronglyMeasurable.indicator measurableSet_Ioc) hint.norm ?_ ?_
    · intro n
      refine Eventually.of_forall fun t ↦ ?_
      by_cases ht : t ∈ Ioc (p n).1 (p n).2 <;> simp [ht]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      have hev_mem : ∀ᶠ n : ℕ in atTop, t ∈ Ioc (p n).1 (p n).2 := by
        have hlow : ∀ᶠ n : ℕ in atTop, (p n).1 < t := hp1_lim.eventually (gt_mem_nhds ht0)
        have hhigh : ∀ᶠ n : ℕ in atTop, t ≤ (p n).2 := hp2.eventually (eventually_ge_atTop t)
        filter_upwards [hlow, hhigh] with n hn1 hn2
        exact ⟨hn1, hn2⟩
      refine tendsto_const_nhds.congr' (hev_mem.mono fun n hn ↦ ?_)
      dsimp only
      rw [indicator_of_mem hn]
  exact tendsto_nhds_unique h1 (h2.const_mul (1 / Real.pi))

/-- **Gil–Pelaez cumulative distribution function inversion:** at any continuity point `x` of `μ`
(`μ {x} = 0`), if `t ↦ (Complex.exp (-Complex.I * t * x) * charFun μ t).im / t` is integrable on
`Ioi 0`, then
`cdf μ x = 1 / 2 - (1 / Real.pi) * ∫ t in Ioi (0 : ℝ),
(Complex.exp (-Complex.I * t * x) * charFun μ t).im / t`. -/
theorem cdf_eq_half_sub_integral_charFun {μ : Measure ℝ} [IsProbabilityMeasure μ] {x : ℝ}
    (hint : IntegrableOn
      (fun t : ℝ ↦ (Complex.exp (-Complex.I * t * x) * charFun μ t).im / t) (Ioi 0))
    (hx : μ {x} = 0) :
    cdf μ x = 1 / 2 - (1 / Real.pi) *
      ∫ t in Ioi (0 : ℝ), (Complex.exp (-Complex.I * t * x) * charFun μ t).im / t := by
  have hcdf : cdf μ x = μ.real (Iic x) := cdf_eq_real μ x
  have hdisj : Disjoint (Iio x) {x} := Set.disjoint_singleton_right.mpr (lt_irrefl x)
  have hiic : μ.real (Iic x) = μ.real (Iio x) := by
    rw [← Iio_union_right, measureReal_union hdisj (measurableSet_singleton x)]
    simp [measureReal_def, hx]
  have hcompl : μ.real (Iic x) + μ.real (Ioi x) = 1 := by
    rw [← compl_Iic, measureReal_add_measureReal_compl measurableSet_Iic, probReal_univ]
  have hmain := measureReal_Iio_eq_half_sub_integral_charFun hint
  linarith

end ProbabilityTheory
