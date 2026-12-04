module

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Mathlib.Probability.Distributions.Exponential

import PaperLib.Analysis.LaplaceTransform.Quadrant.Defs
import PaperLib.Probability.JumpDirichletHeatKernel.StableSubordinator

/-!
# The Mittag-Leffler Waiting-Time Distribution

Constructs the Mittag-Leffler probability distribution on $(0, \infty)$ with shape
$\alpha \in (0, 1]$ and rate/scale $\xi_0 > 0$:
$$f_{\alpha, \xi_0}(t) = \xi_0 t^{\alpha - 1} E_{\alpha, \alpha}(-\xi_0 t^\alpha) \qquad (t > 0),$$
extended by $0$ on $(-\infty, 0]$. For $\alpha = 1$, it reduces to `ProbabilityTheory.expMeasure`.
For $\alpha \in (0, 1)$, we identify $f_{\alpha, \xi_0}$ almost everywhere on $(0, \infty)$ with
the exponential mixture $\int_0^\infty \xi_0 e^{-\xi_0 u}\,\eta_{2\alpha}(u, t)\,du$ of the
one-sided $\alpha$-stable subordinator density `ProbabilityTheory.stableSubDensity` via Tonelli's
theorem and Lerch's uniqueness theorem (`ae_eq_zero_of_laplace_eq_zero_nat`). This yields pointwise
nonnegativity, total mass $1$, the full half-line Laplace transform $\xi_0 / (\xi_0 + s^\alpha)$
for all $s \ge 0$ (extending `PaperLib.Analysis.SpecialFunctions.MittagLeffler` past
$|w| < s^\alpha$), scale equivariance, CDF/survival formulas via `Real.mittagLefflerOne`, and the
decay $\lim_{x \to \infty} E_\alpha(-x) = 0$.

## Main declarations

* `ProbabilityTheory.mittagLefflerPDFReal`, `ProbabilityTheory.mittagLefflerPDF`,
  `ProbabilityTheory.mittagLefflerMeasure`: densities and Borel measure on `ℝ`.
* `ProbabilityTheory.mittagLefflerPDFReal_one`,
  `ProbabilityTheory.mittagLefflerPDFReal_one_ae_eq_exponentialPDFReal`,
  `ProbabilityTheory.mittagLefflerMeasure_one_eq_expMeasure`: exponential reduction at $\alpha = 1$.
* `ProbabilityTheory.mittagLefflerPDFReal_nonneg`, `ProbabilityTheory.mittagLeffler_neg_nonneg`,
  `ProbabilityTheory.integrableOn_mittagLefflerPDFReal`,
  `ProbabilityTheory.integrable_mittagLefflerPDFReal`,
  `ProbabilityTheory.integral_mittagLefflerPDFReal_Ioi`,
  `ProbabilityTheory.integral_mittagLefflerPDFReal`,
  `ProbabilityTheory.lintegral_mittagLefflerPDF_eq_one`,
  `ProbabilityTheory.isProbabilityMeasure_mittagLefflerMeasure`: nonnegativity, normalization, and
  probability measure instance for $\alpha \in (0, 1]$ and $\xi_0 > 0$.
* `ProbabilityTheory.integrableOn_exp_neg_mul_mittagLefflerPDFReal`,
  `ProbabilityTheory.integral_exp_neg_mul_mittagLefflerPDFReal`,
  `ProbabilityTheory.integrable_exp_neg_mul_mittagLefflerMeasure`,
  `ProbabilityTheory.integral_exp_neg_mul_mittagLefflerMeasure`,
  `ProbabilityTheory.realLaplaceTransform_mittagLefflerPDFReal`,
  `ProbabilityTheory.laplaceTransform_ofReal_mittagLefflerPDFReal`: full half-line Laplace
  transform on $s \ge 0$.
* `ProbabilityTheory.mittagLefflerPDFReal_scale`,
  `ProbabilityTheory.mittagLefflerMeasure_map_scale`,
  `ProbabilityTheory.rnDeriv_mittagLefflerMeasure`: scaling transport and Radon-Nikodym derivative.
* `ProbabilityTheory.integral_mittagLefflerPDFReal_Ioc`,
  `ProbabilityTheory.cdf_mittagLefflerMeasure`, `ProbabilityTheory.mittagLefflerMeasure_Ioi`,
  `ProbabilityTheory.mittagLefflerOne_neg_nonneg`, `ProbabilityTheory.mittagLefflerOne_neg_le_one`,
  `ProbabilityTheory.tendsto_mittagLefflerOne_neg_atTop`: CDF, survival function, and decay of
  $E_\alpha(-x)$.
* `ProbabilityTheory.mittagLefflerPDFReal_one_one`,
  `ProbabilityTheory.isProbabilityMeasure_mittagLefflerMeasure_one_one`,
  `ProbabilityTheory.isProbabilityMeasure_mittagLefflerMeasure_half_one`,
  `ProbabilityTheory.not_isProbabilityMeasure_mittagLefflerMeasure_zero`,
  `ProbabilityTheory.not_isProbabilityMeasure_mittagLefflerMeasure_one_zero`,
  `ProbabilityTheory.not_isProbabilityMeasure_mittagLefflerMeasure_one_of_nonpos`: concrete
  witnesses and sharpness counterexamples.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace ProbabilityTheory

/-! ### Definitions and Basic Pointwise API -/

/-- Real-valued Mittag-Leffler waiting-time density
$f_{\alpha, \xi_0}(t) = \xi_0 t^{\alpha - 1} E_{\alpha, \alpha}(-\xi_0 t^\alpha)$ for $t > 0$,
extended by $0$ for $t \le 0$. -/
def mittagLefflerPDFReal (α ξ₀ t : ℝ) : ℝ :=
  if 0 < t then ξ₀ * t ^ (α - 1) * Real.mittagLeffler α α (-ξ₀ * t ^ α) else 0

/-- `ℝ≥0∞`-valued Mittag-Leffler density `ENNReal.ofReal (mittagLefflerPDFReal α ξ₀ t)`. -/
def mittagLefflerPDF (α ξ₀ t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (mittagLefflerPDFReal α ξ₀ t)

/-- Mittag-Leffler waiting-time Borel measure on `ℝ` with density `mittagLefflerPDF α ξ₀` against
Lebesgue measure. -/
def mittagLefflerMeasure (α ξ₀ : ℝ) : Measure ℝ :=
  volume.withDensity (mittagLefflerPDF α ξ₀)

/-- Definitional unfolding of `mittagLefflerPDFReal`. -/
lemma mittagLefflerPDFReal_def (α ξ₀ t : ℝ) :
    mittagLefflerPDFReal α ξ₀ t =
      if 0 < t then ξ₀ * t ^ (α - 1) * Real.mittagLeffler α α (-ξ₀ * t ^ α) else 0 := rfl

/-- Definitional unfolding of `mittagLefflerPDF`. -/
lemma mittagLefflerPDF_def (α ξ₀ t : ℝ) :
    mittagLefflerPDF α ξ₀ t = ENNReal.ofReal (mittagLefflerPDFReal α ξ₀ t) := rfl

/-- Definitional unfolding of `mittagLefflerMeasure`. -/
lemma mittagLefflerMeasure_def (α ξ₀ : ℝ) :
    mittagLefflerMeasure α ξ₀ = volume.withDensity (mittagLefflerPDF α ξ₀) := rfl

/-- Evaluation of `mittagLefflerPDFReal α ξ₀ t` at a positive point $t > 0$. -/
@[simp]
lemma mittagLefflerPDFReal_of_pos (α ξ₀ : ℝ) {t : ℝ} (ht : 0 < t) :
    mittagLefflerPDFReal α ξ₀ t = ξ₀ * t ^ (α - 1) * Real.mittagLeffler α α (-ξ₀ * t ^ α) :=
  ite_eq_left ht

/-- Vanishing of `mittagLefflerPDFReal α ξ₀ t` for $t \le 0$. -/
@[simp]
lemma mittagLefflerPDFReal_of_nonpos (α ξ₀ : ℝ) {t : ℝ} (ht : t ≤ 0) :
    mittagLefflerPDFReal α ξ₀ t = 0 :=
  ite_eq_right (not_lt.mpr ht)

/-- Vanishing of `mittagLefflerPDFReal α 0 t` when the rate parameter is $0$. -/
@[simp]
lemma mittagLefflerPDFReal_zero_rate (α t : ℝ) : mittagLefflerPDFReal α 0 t = 0 := by
  by_cases ht : 0 < t <;> simp [mittagLefflerPDFReal_def, ht]

/-- Vanishing of `mittagLefflerPDF α ξ₀ t` for $t \le 0$. -/
@[simp]
lemma mittagLefflerPDF_of_nonpos (α ξ₀ : ℝ) {t : ℝ} (ht : t ≤ 0) :
    mittagLefflerPDF α ξ₀ t = 0 := by
  rw [mittagLefflerPDF_def, mittagLefflerPDFReal_of_nonpos α ξ₀ ht, ENNReal.ofReal_zero]

/-- Vanishing of `mittagLefflerPDF α 0 t` when the rate parameter is $0$. -/
@[simp]
lemma mittagLefflerPDF_zero_rate (α t : ℝ) : mittagLefflerPDF α 0 t = 0 := by
  rw [mittagLefflerPDF_def, mittagLefflerPDFReal_zero_rate, ENNReal.ofReal_zero]

/-- At rate $\xi_0 = 0$, `mittagLefflerMeasure α 0` is the zero measure. -/
@[simp]
lemma mittagLefflerMeasure_zero_rate (α : ℝ) : mittagLefflerMeasure α 0 = 0 := by
  rw [mittagLefflerMeasure_def,
    show mittagLefflerPDF α 0 = 0 from funext (mittagLefflerPDF_zero_rate α), withDensity_zero]

/-- Continuity of `mittagLefflerPDFReal α ξ₀` on $(0, \infty)$ for any $\alpha > 0$. -/
theorem continuousOn_mittagLefflerPDFReal {α : ℝ} (hα : 0 < α) (ξ₀ : ℝ) :
    ContinuousOn (mittagLefflerPDFReal α ξ₀) (Ioi 0) := by
  refine ContinuousOn.congr ?_ (fun t ht ↦ mittagLefflerPDFReal_of_pos α ξ₀ (mem_Ioi.mp ht))
  refine (continuousOn_const.mul
    (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne')).mul ?_
  exact (Real.contDiff_mittagLeffler hα α).continuous.comp_continuousOn
    (continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne'))

/-- Measurability of `mittagLefflerPDFReal α ξ₀` for $\alpha > 0$. -/
@[fun_prop]
theorem measurable_mittagLefflerPDFReal {α : ℝ} (hα : 0 < α) (ξ₀ : ℝ) :
    Measurable (mittagLefflerPDFReal α ξ₀) := by
  have heq : mittagLefflerPDFReal α ξ₀ =
      (Ioi (0 : ℝ)).indicator
        (fun t ↦ ξ₀ * t ^ (α - 1) * Real.mittagLeffler α α (-ξ₀ * t ^ α)) := by
    ext t; by_cases ht : 0 < t
    · simp [ht]
    · rw [indicator_of_notMem ht, mittagLefflerPDFReal_of_nonpos α ξ₀ (not_lt.mp ht)]
  rw [heq]
  exact ((measurable_const.mul (measurable_id.pow_const _)).mul
    ((Real.contDiff_mittagLeffler hα α).continuous.measurable.comp
      (measurable_const.mul (measurable_id.pow_const _)))).indicator measurableSet_Ioi

/-- Strong measurability of `mittagLefflerPDFReal α ξ₀` for $\alpha > 0$. -/
@[fun_prop]
theorem stronglyMeasurable_mittagLefflerPDFReal {α : ℝ} (hα : 0 < α) (ξ₀ : ℝ) :
    StronglyMeasurable (mittagLefflerPDFReal α ξ₀) :=
  (measurable_mittagLefflerPDFReal hα ξ₀).stronglyMeasurable

/-- Measurability of `mittagLefflerPDF α ξ₀` for $\alpha > 0$. -/
@[fun_prop]
theorem measurable_mittagLefflerPDF {α : ℝ} (hα : 0 < α) (ξ₀ : ℝ) :
    Measurable (mittagLefflerPDF α ξ₀) :=
  (measurable_mittagLefflerPDFReal hα ξ₀).ennreal_ofReal

/-- `mittagLefflerMeasure α ξ₀` assigns zero mass to $(-\infty, 0]$. -/
@[simp]
theorem mittagLefflerMeasure_Iic_zero (α ξ₀ : ℝ) : mittagLefflerMeasure α ξ₀ (Iic 0) = 0 := by
  rw [mittagLefflerMeasure_def, withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun measurableSet_Iic fun t ht ↦ mittagLefflerPDF_of_nonpos α ξ₀ ht,
    lintegral_zero]

/-- Samples from `mittagLefflerMeasure α ξ₀` are almost surely strictly positive. -/
theorem ae_pos_mittagLefflerMeasure (α ξ₀ : ℝ) : ∀ᵐ t ∂mittagLefflerMeasure α ξ₀, 0 < t := by
  rw [ae_iff]; simpa only [not_lt, ← Iic_def] using mittagLefflerMeasure_Iic_zero α ξ₀

/-- `mittagLefflerMeasure α ξ₀` coincides with the density measure over `volume.restrict (Ioi 0)`.
-/
theorem mittagLefflerMeasure_eq_withDensity_restrict_Ioi (α ξ₀ : ℝ) :
    mittagLefflerMeasure α ξ₀ =
      (volume.restrict (Ioi (0 : ℝ))).withDensity (mittagLefflerPDF α ξ₀) := by
  rw [← restrict_withDensity measurableSet_Ioi, ← mittagLefflerMeasure_def]
  refine Measure.ext fun s hs ↦ ?_
  have hsub : s \ Ioi (0 : ℝ) ⊆ Iic 0 := fun _ hx ↦ not_lt.mp hx.2
  rw [Measure.restrict_apply hs,
    ← measure_inter_add_sdiff s (measurableSet_Ioi (a := (0 : ℝ))),
    measure_mono_null hsub (mittagLefflerMeasure_Iic_zero α ξ₀), add_zero]

/-- Pointwise scaling equivariance of the Mittag-Leffler density: for any $c > 0$,
$f_{\alpha, \xi_0 / c^\alpha}(t) = c^{-1} f_{\alpha, \xi_0}(t / c)$. -/
theorem mittagLefflerPDFReal_scale (α ξ₀ : ℝ) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    mittagLefflerPDFReal α (ξ₀ / c ^ α) t = c⁻¹ * mittagLefflerPDFReal α ξ₀ (t / c) := by
  by_cases ht : 0 < t
  · rw [mittagLefflerPDFReal_of_pos α _ ht, mittagLefflerPDFReal_of_pos α _ (div_pos ht hc),
      Real.div_rpow ht.le hc.le, Real.div_rpow ht.le hc.le, ← mul_assoc c⁻¹]
    have hcα : c ^ α = c * c ^ (α - 1) := by
      calc c ^ α = c ^ (1 + (α - 1)) := by congr 1; ring
        _ = c ^ (1 : ℝ) * c ^ (α - 1) := Real.rpow_add hc _ _
        _ = c * c ^ (α - 1) := by rw [Real.rpow_one]
    have hc1_ne : c ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
    rw [show -(ξ₀ / c ^ α) * t ^ α = -ξ₀ * (t ^ α / c ^ α) by ring]
    congr 1; rw [hcα]; field_simp [hc.ne', hc1_ne]
  · rw [mittagLefflerPDFReal_of_nonpos α _ (not_lt.mp ht),
      mittagLefflerPDFReal_of_nonpos α _ (div_nonpos_of_nonpos_of_nonneg (not_lt.mp ht) hc.le),
      mul_zero]

/-! ### Exponential Special Case (`α = 1`) -/

/-- At $\alpha = 1$, the Mittag-Leffler density reduces to the exponential density on $(0, \infty)$.
-/
theorem mittagLefflerPDFReal_one (ξ₀ t : ℝ) :
    mittagLefflerPDFReal 1 ξ₀ t = if 0 < t then ξ₀ * Real.exp (-ξ₀ * t) else 0 := by
  rw [mittagLefflerPDFReal_def]
  by_cases ht : 0 < t <;> simp [ht, Real.rpow_zero, Real.rpow_one, Real.mittagLeffler_one_one]

/-- On $(0, \infty)$, `mittagLefflerPDFReal 1 ξ₀` coincides pointwise with `exponentialPDFReal ξ₀`.
-/
theorem mittagLefflerPDFReal_one_eq_exponentialPDFReal_of_pos {ξ₀ t : ℝ} (ht : 0 < t) :
    mittagLefflerPDFReal 1 ξ₀ t = exponentialPDFReal ξ₀ t := by
  rw [mittagLefflerPDFReal_one, ite_eq_left ht, exponentialPDFReal, gammaPDFReal,
    ite_eq_left ht.le]
  simp [Real.rpow_one, Real.Gamma_one, sub_self, Real.rpow_zero, neg_mul]

/-- Almost-everywhere equality between `mittagLefflerPDFReal 1 ξ₀` and `exponentialPDFReal ξ₀`
(they differ only at the Lebesgue-null singleton $\{0\}$). -/
theorem mittagLefflerPDFReal_one_ae_eq_exponentialPDFReal (ξ₀ : ℝ) :
    mittagLefflerPDFReal 1 ξ₀ =ᵐ[volume] exponentialPDFReal ξ₀ := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with t ht
  rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp ht) with hlt | hgt
  · rw [mittagLefflerPDFReal_of_nonpos 1 ξ₀ hlt.le, exponentialPDFReal, gammaPDFReal,
      ite_eq_right (not_le.mpr hlt)]
  · exact mittagLefflerPDFReal_one_eq_exponentialPDFReal_of_pos hgt

/-- Almost-everywhere equality between `mittagLefflerPDF 1 ξ₀` and `exponentialPDF ξ₀`. -/
theorem mittagLefflerPDF_one_ae_eq_exponentialPDF (ξ₀ : ℝ) :
    mittagLefflerPDF 1 ξ₀ =ᵐ[volume] exponentialPDF ξ₀ := by
  filter_upwards [mittagLefflerPDFReal_one_ae_eq_exponentialPDFReal ξ₀] with t ht
  rw [mittagLefflerPDF_def, exponentialPDF, ht]

/-- At $\alpha = 1$, `mittagLefflerMeasure 1 ξ₀` equals Mathlib's `expMeasure ξ₀`. -/
theorem mittagLefflerMeasure_one_eq_expMeasure (ξ₀ : ℝ) :
    mittagLefflerMeasure 1 ξ₀ = expMeasure ξ₀ := by
  rw [mittagLefflerMeasure_def, expMeasure, gammaMeasure]
  exact withDensity_congr_ae (mittagLefflerPDF_one_ae_eq_exponentialPDF ξ₀)

/-! ### Exponential Mixture of the One-Sided Stable Subordinator (`α ∈ (0, 1)`) -/

private def stableExpMixtureENNReal (α ξ₀ t : ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (ξ₀ * Real.exp (-ξ₀ * u) * stableSubDensity (2 * α) u t)

private def stableExpMixture (α ξ₀ t : ℝ) : ℝ :=
  (stableExpMixtureENNReal α ξ₀ t).toReal

private lemma integrableOn_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(a * u))) (Ioi 0) volume := by
  rw [← integrable_indicator_iff measurableSet_Ioi]
  refine (((integrable_indicator_iff measurableSet_Ioi).mpr
    (integrableOn_exp_neg_Ioi 0)).comp_mul_left' ha.ne').congr (ae_of_all _ fun u ↦ ?_)
  by_cases hu : 0 < u
  · simp [hu, mul_pos ha hu]
  · have hau : ¬ 0 < a * u := fun h ↦ hu ((mul_pos_iff_of_pos_left ha).mp h)
    simp [hu, hau]

private lemma integral_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-(a * u)) = a⁻¹ := by
  have h := MeasureTheory.integral_comp_mul_left_Ioi (fun x : ℝ ↦ Real.exp (-x)) 0 ha
  simpa only [mul_zero, smul_eq_mul, integral_exp_neg_Ioi_zero, mul_one] using h

private lemma measurable_stableExpKernel {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ξ₀ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (ξ₀ * Real.exp (-ξ₀ * p.1) * stableSubDensity (2 * α) p.1 p.2)) :=
  ((measurable_const.mul (Real.measurable_exp.comp
    (measurable_const.mul measurable_fst))).mul
      (measurable_uncurry_stableSubDensity (by linarith) (by linarith))).ennreal_ofReal

private lemma measurable_stableExpMixtureENNReal {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ξ₀ : ℝ) :
    Measurable (stableExpMixtureENNReal α ξ₀) :=
  ((measurable_stableExpKernel hα0 hα1 ξ₀).comp measurable_swap).lintegral_prod_right'
    (ν := volume.restrict (Ioi (0 : ℝ)))

private lemma measurable_stableExpMixture {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ξ₀ : ℝ) :
    Measurable (stableExpMixture α ξ₀) :=
  (measurable_stableExpMixtureENNReal hα0 hα1 ξ₀).ennreal_toReal

private lemma lintegral_exp_neg_mul_stableExpMixtureENNReal {α ξ₀ s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hξ : 0 < ξ₀) (hs : 0 ≤ s) :
    ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-s * t)) * stableExpMixtureENNReal α ξ₀ t =
      ENNReal.ofReal (ξ₀ / (ξ₀ + s ^ α)) := by
  have h2α0 : 0 < 2 * α := by linarith
  have h2α2 : 2 * α < 2 := by linarith
  have hjoint : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (Real.exp (-s * p.1) *
        (ξ₀ * Real.exp (-ξ₀ * p.2) * stableSubDensity (2 * α) p.2 p.1))) := by
    refine ((Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul
      ((measurable_const.mul (Real.measurable_exp.comp
        (measurable_const.mul measurable_snd))).mul
          ((measurable_uncurry_stableSubDensity h2α0 h2α2).comp measurable_swap))).ennreal_ofReal
  have hpull : ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-s * t)) * stableExpMixtureENNReal α ξ₀ t =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-s * t) *
          (ξ₀ * Real.exp (-ξ₀ * u) * stableSubDensity (2 * α) u t)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hm_u : Measurable (fun u : ℝ ↦
        ENNReal.ofReal (ξ₀ * Real.exp (-ξ₀ * u) * stableSubDensity (2 * α) u t)) :=
      (measurable_stableExpKernel hα0 hα1 ξ₀).comp (measurable_id.prodMk measurable_const)
    rw [stableExpMixtureENNReal, ← lintegral_const_mul _ hm_u]
    exact setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦
      (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  rw [hpull, lintegral_lintegral_swap hjoint.aemeasurable]
  have hinner : ∫⁻ u in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-s * t) *
        (ξ₀ * Real.exp (-ξ₀ * u) * stableSubDensity (2 * α) u t)) =
      ∫⁻ u in Ioi (0 : ℝ),
        ENNReal.ofReal (ξ₀ * Real.exp (-((ξ₀ + s ^ α) * u))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hm_t : Measurable (fun t : ℝ ↦ Real.exp (-(s * t)) * stableSubDensity (2 * α) u t) :=
      (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg).mul
        (measurable_stableSubDensity (2 * α) u)
    have hint_t : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s * t)) * stableSubDensity (2 * α) u t)
        (Ioi 0) volume := by
      refine (integrableOn_stableSubDensity (2 * α) u).mono' hm_t.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (stableSubDensity_nonneg _ _ _))]
      exact mul_le_of_le_one_left (stableSubDensity_nonneg _ _ _)
        (Real.exp_le_one_iff.mpr (by nlinarith [hs, (mem_Ioi.mp ht).le]))
    have hfactor : ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-s * t) *
          (ξ₀ * Real.exp (-ξ₀ * u) * stableSubDensity (2 * α) u t)) =
        ENNReal.ofReal (ξ₀ * Real.exp (-ξ₀ * u)) *
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s * t)) *
            stableSubDensity (2 * α) u t) := by
      rw [← lintegral_const_mul _ hm_t.ennreal_ofReal]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg hξ.le (Real.exp_pos _).le), neg_mul]
      congr 1; ring
    rw [hfactor, ← ofReal_integral_eq_lintegral_ofReal hint_t
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦
          mul_nonneg (Real.exp_pos _).le (stableSubDensity_nonneg _ _ _)),
      laplace_stableSubDensity h2α0 h2α2 (mem_Ioi.mp hu) hs, show 2 * α / 2 = α by ring,
      ← ENNReal.ofReal_mul (mul_nonneg hξ.le (Real.exp_pos _).le)]
    congr 1; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hrate : 0 < ξ₀ + s ^ α := add_pos_of_pos_of_nonneg hξ (Real.rpow_nonneg hs α)
  rw [hinner, ← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_exp_neg_mul_Ioi hrate).const_mul ξ₀)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ mul_nonneg hξ.le (Real.exp_pos _).le),
    integral_const_mul, integral_exp_neg_mul_Ioi hrate, div_eq_mul_inv]

private lemma stableExpMixtureENNReal_ae_lt_top {α ξ₀ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hξ : 0 < ξ₀) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), stableExpMixtureENNReal α ξ₀ t < ⊤ := by
  have h0 := lintegral_exp_neg_mul_stableExpMixtureENNReal hα0 hα1 hξ le_rfl
  simp only [neg_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul,
    Real.zero_rpow hα0.ne', add_zero, div_self hξ.ne'] at h0
  exact ae_lt_top (measurable_stableExpMixtureENNReal hα0 hα1 ξ₀)
    (by rw [h0]; exact ENNReal.one_ne_top)

private lemma integrableOn_exp_neg_mul_stableExpMixture {α ξ₀ s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hξ : 0 < ξ₀) (hs : 0 ≤ s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * stableExpMixture α ξ₀ t) (Ioi 0) volume := by
  have hm : Measurable (fun t : ℝ ↦ Real.exp (-s * t) * stableExpMixture α ξ₀ t) :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
      (measurable_stableExpMixture hα0 hα1 ξ₀)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hae : (fun t : ℝ ↦ ‖Real.exp (-s * t) * stableExpMixture α ξ₀ t‖ₑ)
      =ᵐ[volume.restrict (Ioi 0)]
      fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-s * t)) * stableExpMixtureENNReal α ξ₀ t := by
    filter_upwards [stableExpMixtureENNReal_ae_lt_top hα0 hα1 hξ] with t ht
    simp only [stableExpMixture]
    rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal ht.ne]
  rw [lintegral_congr_ae hae, lintegral_exp_neg_mul_stableExpMixtureENNReal hα0 hα1 hξ hs]
  exact ENNReal.ofReal_lt_top

private lemma integral_exp_neg_mul_stableExpMixture {α ξ₀ s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hξ : 0 < ξ₀) (hs : 0 ≤ s) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * stableExpMixture α ξ₀ t = ξ₀ / (ξ₀ + s ^ α) := by
  have hint := integrableOn_exp_neg_mul_stableExpMixture hα0 hα1 hξ hs
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ Real.exp (-s * t) * stableExpMixture α ξ₀ t :=
    ae_of_all _ fun _ ↦ mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
  have hrate : 0 ≤ ξ₀ / (ξ₀ + s ^ α) :=
    div_nonneg hξ.le (add_nonneg hξ.le (Real.rpow_nonneg hs α))
  rw [← ENNReal.toReal_ofReal hrate, ← lintegral_exp_neg_mul_stableExpMixtureENNReal hα0 hα1 hξ hs]
  have hae : (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-s * t)) * stableExpMixtureENNReal α ξ₀ t)
      =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-s * t) * stableExpMixture α ξ₀ t) := by
    filter_upwards [stableExpMixtureENNReal_ae_lt_top hα0 hα1 hξ] with t ht
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, stableExpMixture, ENNReal.ofReal_toReal ht.ne]
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]

private lemma mittagLefflerPDFReal_ae_eq_stableExpMixture {α ξ₀ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hξ : 0 < ξ₀) :
    mittagLefflerPDFReal α ξ₀ =ᵐ[volume.restrict (Ioi (0 : ℝ))] stableExpMixture α ξ₀ := by
  set s₀ : ℝ := (ξ₀ + 1) ^ (1 / α) + 1
  have hs₀_pos : 0 < s₀ := by
    have : 0 < (ξ₀ + 1) ^ (1 / α) := Real.rpow_pos_of_pos (by linarith) _
    linarith
  have hbound : ∀ n : ℕ, |-ξ₀| < (s₀ + n) ^ α := fun n ↦ by
    rw [abs_neg, abs_of_pos hξ]
    have hgt : (ξ₀ + 1) ^ (1 / α) < s₀ + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpow := Real.rpow_lt_rpow (Real.rpow_pos_of_pos (by linarith) _).le hgt hα0
    have hinv : ((ξ₀ + 1) ^ (1 / α)) ^ α = ξ₀ + 1 := by
      rw [← Real.rpow_mul (by linarith : 0 ≤ ξ₀ + 1), one_div_mul_cancel hα0.ne', Real.rpow_one]
    linarith
  have hml_int : ∀ n : ℕ,
      IntegrableOn (fun t : ℝ ↦ Real.exp (-((s₀ + n) * t)) * mittagLefflerPDFReal α ξ₀ t)
        (Ioi 0) volume := fun n ↦ by
    have hs_pos : 0 < s₀ + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine IntegrableOn.congr_fun
      ((Real.integrableOn_exp_neg_mul_rpow_mul_mittagLeffler
        (w := -ξ₀) hα0 hα0 hs_pos (hbound n)).const_mul ξ₀)
      (fun t ht ↦ ?_) measurableSet_Ioi
    rw [mittagLefflerPDFReal_of_pos α ξ₀ (mem_Ioi.mp ht)]; simp only [neg_mul]; ring
  have hml_val : ∀ n : ℕ,
      ∫ t in Ioi (0 : ℝ), Real.exp (-((s₀ + n) * t)) * mittagLefflerPDFReal α ξ₀ t =
        ξ₀ / (ξ₀ + (s₀ + n) ^ α) := fun n ↦ by
    have hs_pos : 0 < s₀ + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have heq : ∫ t in Ioi (0 : ℝ), Real.exp (-((s₀ + n) * t)) * mittagLefflerPDFReal α ξ₀ t =
        ξ₀ * ∫ t in Ioi (0 : ℝ), Real.exp (-(s₀ + n) * t) *
          (t ^ (α - 1) * Real.mittagLeffler α α (-ξ₀ * t ^ α)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [mittagLefflerPDFReal_of_pos α ξ₀ (mem_Ioi.mp ht)]; simp only [neg_mul]; ring
    rw [heq, Real.integral_exp_neg_mul_rpow_mul_mittagLeffler hα0 hα0 hs_pos (hbound n),
      sub_self, Real.rpow_zero, sub_neg_eq_add]
    ring
  have hdiff_int : IntegrableOn (fun t : ℝ ↦
      Real.exp (-(s₀ * t)) • (mittagLefflerPDFReal α ξ₀ t - stableExpMixture α ξ₀ t))
      (Ioi 0) volume := by
    have h1 := hml_int 0; simp only [Nat.cast_zero, add_zero] at h1
    have h2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s₀ * t)) * stableExpMixture α ξ₀ t)
        (Ioi 0) volume := by
      simpa only [neg_mul] using integrableOn_exp_neg_mul_stableExpMixture hα0 hα1 hξ hs₀_pos.le
    refine IntegrableOn.congr_fun (h1.sub h2) (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.sub_apply, smul_eq_mul]; ring
  have hdiff_lap : ∀ n : ℕ,
      ∫ t in Ioi (0 : ℝ),
        Real.exp (-((s₀ + n) * t)) • (mittagLefflerPDFReal α ξ₀ t - stableExpMixture α ξ₀ t) =
        0 := fun n ↦ by
    have hs_nn : 0 ≤ s₀ + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2_int : IntegrableOn (fun t : ℝ ↦
        Real.exp (-((s₀ + n) * t)) * stableExpMixture α ξ₀ t) (Ioi 0) volume := by
      simpa only [neg_mul] using integrableOn_exp_neg_mul_stableExpMixture hα0 hα1 hξ hs_nn
    have h2_val : ∫ t in Ioi (0 : ℝ), Real.exp (-((s₀ + n) * t)) * stableExpMixture α ξ₀ t =
        ξ₀ / (ξ₀ + (s₀ + n) ^ α) := by
      simpa only [neg_mul] using integral_exp_neg_mul_stableExpMixture hα0 hα1 hξ hs_nn
    have hcongr : ∫ t in Ioi (0 : ℝ),
        Real.exp (-((s₀ + n) * t)) • (mittagLefflerPDFReal α ξ₀ t - stableExpMixture α ξ₀ t) =
        ∫ t in Ioi (0 : ℝ), (Real.exp (-((s₀ + n) * t)) * mittagLefflerPDFReal α ξ₀ t -
          Real.exp (-((s₀ + n) * t)) * stableExpMixture α ξ₀ t) :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp only [smul_eq_mul]; ring
    rw [hcongr, integral_sub (hml_int n) h2_int, hml_val n, h2_val, sub_self]
  filter_upwards [ae_eq_zero_of_laplace_eq_zero_nat hdiff_int hdiff_lap] with t ht
  exact sub_eq_zero.mp ht

/-! ### Nonnegativity, Integrability, Normalization, and Probability Measure -/

/-- Pointwise nonnegativity of the Mittag-Leffler density for $\alpha \in (0, 1]$, $\xi_0 > 0$,
and all $t \in \mathbb{R}$. -/
theorem mittagLefflerPDFReal_nonneg {α ξ₀ : ℝ} (hα : α ∈ Ioc 0 1) (hξ : 0 < ξ₀) (t : ℝ) :
    0 ≤ mittagLefflerPDFReal α ξ₀ t := by
  rcases hα.2.eq_or_lt with rfl | hα1
  · rw [mittagLefflerPDFReal_one]; split_ifs <;> positivity
  · by_cases ht : 0 < t
    · by_contra hlt
      push Not at hlt
      have hopen : IsOpen (Ioi (0 : ℝ) ∩ mittagLefflerPDFReal α ξ₀ ⁻¹' Iio 0) :=
        (continuousOn_mittagLefflerPDFReal hα.1 ξ₀).isOpen_inter_preimage isOpen_Ioi isOpen_Iio
      have hpos : 0 < volume (Ioi (0 : ℝ) ∩ mittagLefflerPDFReal α ξ₀ ⁻¹' Iio 0) :=
        hopen.measure_pos volume ⟨t, ht, hlt⟩
      have hae : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] mittagLefflerPDFReal α ξ₀ := by
        filter_upwards [mittagLefflerPDFReal_ae_eq_stableExpMixture hα.1 hα1 hξ] with x hx
        rw [hx]; exact ENNReal.toReal_nonneg
      have hnull : volume (Ioi (0 : ℝ) ∩ mittagLefflerPDFReal α ξ₀ ⁻¹' Iio 0) = 0 := by
        have hsub : Ioi (0 : ℝ) ∩ mittagLefflerPDFReal α ξ₀ ⁻¹' Iio 0 =
            {x | ¬ 0 ≤ mittagLefflerPDFReal α ξ₀ x} ∩ Ioi (0 : ℝ) := by
          ext x; simp [not_le, and_comm]
        rw [hsub, ← Measure.restrict_apply' measurableSet_Ioi]
        exact ae_iff.mp hae
      exact hpos.ne' hnull
    · rw [mittagLefflerPDFReal_of_nonpos α ξ₀ (not_lt.mp ht)]

/-- Nonnegativity of $E_{\alpha, \alpha}(-x)$ for $\alpha \in (0, 1]$ and $x \ge 0$. -/
theorem mittagLeffler_neg_nonneg {α x : ℝ} (hα : α ∈ Ioc 0 1) (hx : 0 ≤ x) :
    0 ≤ Real.mittagLeffler α α (-x) := by
  rcases hx.eq_or_lt with rfl | hxpos
  · rw [neg_zero, Real.mittagLeffler_zero]
    exact inv_nonneg.mpr (Real.Gamma_pos_of_pos hα.1).le
  · set t : ℝ := x ^ (1 / α)
    have ht : 0 < t := Real.rpow_pos_of_pos hxpos _
    have htα : t ^ α = x := by
      rw [← Real.rpow_mul hxpos.le, one_div_mul_cancel hα.1.ne', Real.rpow_one]
    have hnn := mittagLefflerPDFReal_nonneg hα zero_lt_one t
    rw [mittagLefflerPDFReal_of_pos α 1 ht, one_mul, neg_one_mul, htα] at hnn
    exact nonneg_of_mul_nonneg_right hnn (Real.rpow_pos_of_pos ht _)

/-- Conversion of `mittagLefflerPDF α ξ₀ t` back to `ℝ` via `ENNReal.toReal`. -/
@[simp]
theorem toReal_mittagLefflerPDF {α ξ₀ : ℝ} (hα : α ∈ Ioc 0 1) (hξ : 0 < ξ₀) (t : ℝ) :
    (mittagLefflerPDF α ξ₀ t).toReal = mittagLefflerPDFReal α ξ₀ t :=
  ENNReal.toReal_ofReal (mittagLefflerPDFReal_nonneg hα hξ t)

/-- Full half-line integrability of $t \mapsto e^{-s t} f_{\alpha, \xi_0}(t)$ on $(0, \infty)$ for
all $\alpha \in (0, 1]$, $\xi_0 > 0$, and $s \ge 0$ (no $|w| < s^\alpha$ restriction). -/
theorem integrableOn_exp_neg_mul_mittagLefflerPDFReal {α ξ₀ s : ℝ}
    (hα : α ∈ Ioc 0 1) (hξ : 0 < ξ₀) (hs : 0 ≤ s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * mittagLefflerPDFReal α ξ₀ t) (Ioi 0) volume := by
  rcases hα.2.eq_or_lt with rfl | hα1
  · have hrate : 0 < s + ξ₀ := by linarith
    refine IntegrableOn.congr_fun ((integrableOn_exp_neg_mul_Ioi hrate).const_mul ξ₀)
      (fun t ht ↦ ?_) measurableSet_Ioi
    rw [mittagLefflerPDFReal_one, ite_eq_left (mem_Ioi.mp ht),
      ← mul_assoc, mul_comm (Real.exp (-s * t)) ξ₀, mul_assoc, ← Real.exp_add]
    congr 2; ring
  · refine (integrableOn_exp_neg_mul_stableExpMixture hα.1 hα1 hξ hs).congr ?_
    filter_upwards [mittagLefflerPDFReal_ae_eq_stableExpMixture hα.1 hα1 hξ] with t ht
    rw [ht]

/-- Full half-line Laplace transform of the Mittag-Leffler density: for all $\alpha \in (0, 1]$,
$\xi_0 > 0$, and $s \ge 0$,
$$\int_0^\infty e^{-s t} f_{\alpha, \xi_0}(t)\,dt = \frac{\xi_0}{\xi_0 + s^\alpha}.$$ -/
theorem integral_exp_neg_mul_mittagLefflerPDFReal {α ξ₀ s : ℝ}
    (hα : α ∈ Ioc 0 1) (hξ : 0 < ξ₀) (hs : 0 ≤ s) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * mittagLefflerPDFReal α ξ₀ t =
      ξ₀ / (ξ₀ + s ^ α) := by
  rcases hα.2.eq_or_lt with rfl | hα1
  · have hrate : 0 < s + ξ₀ := by linarith
    have heq : ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * mittagLefflerPDFReal 1 ξ₀ t =
        ξ₀ * ∫ t in Ioi (0 : ℝ), Real.exp (-((s + ξ₀) * t)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [mittagLefflerPDFReal_one, ite_eq_left (mem_Ioi.mp ht),
        ← mul_assoc, mul_comm (Real.exp (-s * t)) ξ₀, mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [heq, integral_exp_neg_mul_Ioi hrate, Real.rpow_one, add_comm s ξ₀, div_eq_mul_inv]
  · rw [← integral_exp_neg_mul_stableExpMixture hα.1 hα1 hξ hs]
    refine integral_congr_ae ?_
    filter_upwards [mittagLefflerPDFReal_ae_eq_stableExpMixture hα.1 hα1 hξ] with t ht
    rw [ht]

/-- Integrability of `mittagLefflerPDFReal α ξ₀` on $(0, \infty)$. -/
theorem integrableOn_mittagLefflerPDFReal {α ξ₀ : ℝ} (hα : α ∈ Ioc 0 1) (hξ : 0 < ξ₀) :
    IntegrableOn (mittagLefflerPDFReal α ξ₀) (Ioi 0) volume := by
  simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul] using
    integrableOn_exp_neg_mul_mittagLefflerPDFReal hα hξ le_rfl

private lemma indicator_Ioi_mittagLefflerPDFReal (α ξ₀ : ℝ) :
    (Ioi (0 : ℝ)).indicator (mittagLefflerPDFReal α ξ₀) = mittagLefflerPDFReal α ξ₀ := by
  ext t; by_cases ht : 0 < t
  · simp [ht]
  · rw [indicator_of_notMem ht, mittagLefflerPDFReal_of_nonpos α ξ₀ (not_lt.mp ht)]

/-- Global Lebesgue integrability of `mittagLefflerPDFReal α ξ₀` on $\mathbb{R}$. -/
theorem integrable_mittagLefflerPDFReal {α ξ₀ : ℝ} (hα : α ∈ Ioc 0 1) (hξ : 0 < ξ₀) :
    Integrable (mittagLefflerPDFReal α ξ₀) volume := by
  rw [← indicator_Ioi_mittagLefflerPDFReal α ξ₀, integrable_indicator_iff measurableSet_Ioi]
  exact integrableOn_mittagLefflerPDFReal hα hξ

/-- Normalization of `mittagLefflerPDFReal α ξ₀` over $(0, \infty)$. -/
theorem integral_mittagLefflerPDFReal_Ioi {α ξ₀ : ℝ} (hα : α ∈ Ioc 0 1) (hξ : 0 < ξ₀) :
    ∫ t in Ioi (0 : ℝ), mittagLefflerPDFReal α ξ₀ t = 1 := by
  have h := integral_exp_neg_mul_mittagLefflerPDFReal hα hξ le_rfl
  simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul, Real.zero_rpow hα.1.ne', add_zero,
    div_self hξ.ne'] using h

/-- Global normalization of `mittagLefflerPDFReal α ξ₀` over $\mathbb{R}$. -/
theorem integral_mittagLefflerPDFReal {α ξ₀ : ℝ} (hα : α ∈ Ioc 0 1) (hξ : 0 < ξ₀) :
    ∫ t : ℝ, mittagLefflerPDFReal α ξ₀ t = 1 := by
  rw [← integral_mittagLefflerPDFReal_Ioi hα hξ, ← integral_indicator measurableSet_Ioi,
    indicator_Ioi_mittagLefflerPDFReal]

/-- Total Lebesgue integral of `mittagLefflerPDF α ξ₀` equals $1$. -/
@[simp]
theorem lintegral_mittagLefflerPDF_eq_one {α ξ₀ : ℝ} (hα : α ∈ Ioc 0 1) (hξ : 0 < ξ₀) :
    ∫⁻ t : ℝ, mittagLefflerPDF α ξ₀ t = 1 := by
  rw [show mittagLefflerPDF α ξ₀ = fun t ↦ ENNReal.ofReal (mittagLefflerPDFReal α ξ₀ t) from rfl,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_mittagLefflerPDFReal hα hξ)
      (ae_of_all _ fun t ↦ mittagLefflerPDFReal_nonneg hα hξ t),
    integral_mittagLefflerPDFReal hα hξ, ENNReal.ofReal_one]

/-- For $\alpha \in (0, 1]$ and $\xi_0 > 0$, `mittagLefflerMeasure α ξ₀` is a probability measure.
-/
theorem isProbabilityMeasure_mittagLefflerMeasure {α ξ₀ : ℝ} (hα : α ∈ Ioc 0 1) (hξ : 0 < ξ₀) :
    IsProbabilityMeasure (mittagLefflerMeasure α ξ₀) where
  measure_univ := by
    rw [mittagLefflerMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_mittagLefflerPDF_eq_one hα hξ]

/-! ### Expectation, Laplace Transform, Scaling, and Radon-Nikodym Derivative -/

/-- Bochner integral against `mittagLefflerMeasure α ξ₀` reduces to a weighted set integral over
$(0, \infty)$. -/
theorem integral_mittagLefflerMeasure_eq_setIntegral {α ξ₀ : ℝ}
    (hα : α ∈ Ioc 0 1) (hξ : 0 < ξ₀) (f : ℝ → ℝ) :
    ∫ t, f t ∂mittagLefflerMeasure α ξ₀ =
      ∫ t in Ioi (0 : ℝ), f t * mittagLefflerPDFReal α ξ₀ t := by
  rw [mittagLefflerMeasure_def,
    integral_withDensity_eq_integral_toReal_smul (measurable_mittagLefflerPDF hα.1 ξ₀)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_indicator measurableSet_Ioi]
  congr 1; ext t; by_cases ht : 0 < t
  · simp [ht, toReal_mittagLefflerPDF hα hξ, smul_eq_mul, mul_comm]
  · rw [indicator_of_notMem ht, toReal_mittagLefflerPDF hα hξ,
      mittagLefflerPDFReal_of_nonpos α ξ₀ (not_lt.mp ht), zero_smul]

/-- Integrability of $t \mapsto e^{-s t}$ against `mittagLefflerMeasure α ξ₀` for all $s \ge 0$. -/
theorem integrable_exp_neg_mul_mittagLefflerMeasure {α ξ₀ s : ℝ}
    (hα : α ∈ Ioc 0 1) (hξ : 0 < ξ₀) (hs : 0 ≤ s) :
    Integrable (fun t : ℝ ↦ Real.exp (-s * t)) (mittagLefflerMeasure α ξ₀) := by
  have _ := isProbabilityMeasure_mittagLefflerMeasure hα hξ
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_pos_mittagLefflerMeasure α ξ₀] with t ht
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (by nlinarith [hs, ht])

/-- Laplace transform (moment generating function at $-s$) of `mittagLefflerMeasure α ξ₀` for all
$s \ge 0$. -/
theorem integral_exp_neg_mul_mittagLefflerMeasure {α ξ₀ s : ℝ}
    (hα : α ∈ Ioc 0 1) (hξ : 0 < ξ₀) (hs : 0 ≤ s) :
    ∫ t, Real.exp (-s * t) ∂(mittagLefflerMeasure α ξ₀) = ξ₀ / (ξ₀ + s ^ α) := by
  rw [integral_mittagLefflerMeasure_eq_setIntegral hα hξ,
    integral_exp_neg_mul_mittagLefflerPDFReal hα hξ hs]

/-- Unilateral real Laplace transform of `mittagLefflerPDFReal α ξ₀` on the entire half-line
$s \ge 0$. -/
theorem realLaplaceTransform_mittagLefflerPDFReal {α ξ₀ s : ℝ}
    (hα : α ∈ Ioc 0 1) (hξ : 0 < ξ₀) (hs : 0 ≤ s) :
    LaplaceTransform.realLaplaceTransform (mittagLefflerPDFReal α ξ₀) s =
      ξ₀ / (ξ₀ + s ^ α) := by
  rw [LaplaceTransform.realLaplaceTransform_def]
  exact integral_exp_neg_mul_mittagLefflerPDFReal hα hξ hs

/-- Unilateral complex Laplace transform of `mittagLefflerPDFReal α ξ₀` at a real frequency
$s \ge 0$. -/
theorem laplaceTransform_ofReal_mittagLefflerPDFReal {α ξ₀ s : ℝ}
    (hα : α ∈ Ioc 0 1) (hξ : 0 < ξ₀) (hs : 0 ≤ s) :
    LaplaceTransform.laplaceTransform (mittagLefflerPDFReal α ξ₀) (s : ℂ) =
      ((ξ₀ / (ξ₀ + s ^ α) : ℝ) : ℂ) := by
  rw [LaplaceTransform.laplaceTransform_ofReal,
    realLaplaceTransform_mittagLefflerPDFReal hα hξ hs]

/-- Scaling law of `mittagLefflerMeasure`: multiplying by $c > 0$ rescales the rate parameter from
$\xi_0$ to $\xi_0 / c^\alpha$. -/
theorem mittagLefflerMeasure_map_scale {α ξ₀ c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    (mittagLefflerMeasure α ξ₀).map (fun t : ℝ ↦ c * t) =
      mittagLefflerMeasure α (ξ₀ / c ^ α) := by
  refine Measure.ext fun s hs ↦ ?_
  have hm_mul : Measurable (fun t : ℝ ↦ c * t) := measurable_const.mul measurable_id
  rw [Measure.map_apply hm_mul hs, mittagLefflerMeasure_def, mittagLefflerMeasure_def,
    withDensity_apply _ (hm_mul hs), withDensity_apply _ hs]
  have hm_div : Measurable (fun y : ℝ ↦ mittagLefflerPDF α ξ₀ (y / c)) :=
    (measurable_mittagLefflerPDF hα ξ₀).comp (measurable_id.div_const c)
  have hchg : ∫⁻ t in (fun t : ℝ ↦ c * t) ⁻¹' s, mittagLefflerPDF α ξ₀ t =
      ENNReal.ofReal c⁻¹ * ∫⁻ y in s, mittagLefflerPDF α ξ₀ (y / c) := by
    have hmap : Measure.map (fun t : ℝ ↦ c * t) volume = ENNReal.ofReal c⁻¹ • volume := by
      have h := Real.map_volume_mul_left hc.ne'
      rwa [abs_of_pos (inv_pos.mpr hc)] at h
    have h1 := lintegral_map (μ := volume) (hm_div.indicator hs) hm_mul
    rw [hmap, lintegral_smul_measure, smul_eq_mul, lintegral_indicator hs] at h1
    symm; refine h1.trans ?_
    rw [← lintegral_indicator (hm_mul hs)]
    congr 1; ext t; by_cases ht : c * t ∈ s
    · rw [indicator_of_mem ht, mul_div_cancel_left₀ t hc.ne',
        indicator_of_mem (mem_preimage.mpr ht)]
    · rw [indicator_of_notMem ht, indicator_of_notMem (by simpa [mem_preimage] using ht)]
  rw [hchg, ← lintegral_const_mul (ENNReal.ofReal c⁻¹) hm_div]
  refine setLIntegral_congr_fun hs fun y _ ↦ ?_
  rw [mittagLefflerPDF_def, mittagLefflerPDF_def, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),
    mittagLefflerPDFReal_scale α ξ₀ hc y]

/-- Radon-Nikodym derivative of `mittagLefflerMeasure α ξ₀` with respect to Lebesgue measure. -/
theorem rnDeriv_mittagLefflerMeasure {α ξ₀ : ℝ} (hα : α ∈ Ioc 0 1) (hξ : 0 < ξ₀) :
    (mittagLefflerMeasure α ξ₀).rnDeriv volume =ᵐ[volume] mittagLefflerPDF α ξ₀ := by
  have _ := isProbabilityMeasure_mittagLefflerMeasure hα hξ
  rw [mittagLefflerMeasure_def]
  exact Measure.rnDeriv_withDensity volume (measurable_mittagLefflerPDF hα.1 ξ₀)

/-! ### Cumulative Distribution Function, Survival Function, and Asymptotic Decay -/

/-- Exact integral of `mittagLefflerPDFReal α ξ₀` on $(0, t]$ for $t \ge 0$:
$$\int_0^t f_{\alpha, \xi_0}(u)\,du = 1 - E_\alpha(-\xi_0 t^\alpha).$$ -/
theorem integral_mittagLefflerPDFReal_Ioc {α ξ₀ t : ℝ}
    (hα : α ∈ Ioc 0 1) (hξ : 0 < ξ₀) (ht : 0 ≤ t) :
    ∫ u in Ioc (0 : ℝ) t, mittagLefflerPDFReal α ξ₀ u =
      1 - Real.mittagLefflerOne α (-ξ₀ * t ^ α) := by
  have hF_cont : ContinuousOn (fun u : ℝ ↦ -Real.mittagLefflerOne α (-ξ₀ * u ^ α)) (Icc 0 t) :=
    ((Real.contDiff_mittagLefflerOne hα.1).continuous.comp_continuousOn
      (continuousOn_const.mul
        (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα.1.le))).neg
  have hF_deriv : ∀ u ∈ Ioo (0 : ℝ) t,
      HasDerivAt (fun x : ℝ ↦ -Real.mittagLefflerOne α (-ξ₀ * x ^ α))
        (mittagLefflerPDFReal α ξ₀ u) u := fun u hu ↦ by
    refine (Real.hasDerivAt_mittagLefflerOne_mul_rpow hα.1 (-ξ₀) hu.1).neg.congr_deriv ?_
    rw [mittagLefflerPDFReal_of_pos α ξ₀ hu.1]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF_cont hF_deriv
    (integrable_mittagLefflerPDFReal hα hξ).intervalIntegrable
  rw [intervalIntegral.integral_of_le ht] at hftc
  rw [hftc, Real.zero_rpow hα.1.ne', mul_zero, Real.mittagLefflerOne_zero]; ring

/-- Cumulative distribution function of `mittagLefflerMeasure α ξ₀`:
$\mathrm{cdf}(t) = 1 - E_\alpha(-\xi_0 t^\alpha)$ for $t \ge 0$ and $0$ for $t < 0$. -/
theorem cdf_mittagLefflerMeasure {α ξ₀ : ℝ} (hα : α ∈ Ioc 0 1) (hξ : 0 < ξ₀) (t : ℝ) :
    cdf (mittagLefflerMeasure α ξ₀) t =
      if 0 ≤ t then 1 - Real.mittagLefflerOne α (-ξ₀ * t ^ α) else 0 := by
  have _ := isProbabilityMeasure_mittagLefflerMeasure hα hξ
  rw [cdf_eq_real, mittagLefflerMeasure_def, measureReal_def,
    withDensity_apply _ measurableSet_Iic,
    show mittagLefflerPDF α ξ₀ = fun x ↦ ENNReal.ofReal (mittagLefflerPDFReal α ξ₀ x) from rfl,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_mittagLefflerPDFReal hα hξ).integrableOn
      (ae_of_all _ fun x ↦ mittagLefflerPDFReal_nonneg hα hξ x),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic
      fun x _ ↦ mittagLefflerPDFReal_nonneg hα hξ x)]
  split_ifs with ht
  · have hdisj : Disjoint (Iic (0 : ℝ)) (Ioc (0 : ℝ) t) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ (not_lt.mpr hx1) hx2.1
    rw [(Iic_union_Ioc_eq_Iic ht).symm, setIntegral_union hdisj measurableSet_Ioc
        (integrable_mittagLefflerPDFReal hα hξ).integrableOn
        (integrable_mittagLefflerPDFReal hα hξ).integrableOn,
      setIntegral_congr_fun measurableSet_Iic
        (fun u hu ↦ mittagLefflerPDFReal_of_nonpos α ξ₀ hu),
      integral_zero, zero_add, integral_mittagLefflerPDFReal_Ioc hα hξ ht]
  · exact setIntegral_eq_zero_of_forall_eq_zero fun _ hu ↦
      mittagLefflerPDFReal_of_nonpos α ξ₀ (le_trans hu (not_le.mp ht).le)

/-- Survival function (upper tail probability) of `mittagLefflerMeasure α ξ₀` for $t \ge 0$:
$\mu_{\alpha, \xi_0}((t, \infty)) = E_\alpha(-\xi_0 t^\alpha)$. -/
theorem mittagLefflerMeasure_Ioi {α ξ₀ t : ℝ} (hα : α ∈ Ioc 0 1) (hξ : 0 < ξ₀) (ht : 0 ≤ t) :
    mittagLefflerMeasure α ξ₀ (Ioi t) =
      ENNReal.ofReal (Real.mittagLefflerOne α (-ξ₀ * t ^ α)) := by
  have _ := isProbabilityMeasure_mittagLefflerMeasure hα hξ
  rw [show Ioi t = (Iic t)ᶜ from compl_Iic.symm, prob_compl_eq_one_sub measurableSet_Iic]
  have hcdf := cdf_mittagLefflerMeasure hα hξ t
  rw [ite_eq_left ht, cdf_eq_real, measureReal_def] at hcdf
  have hne : mittagLefflerMeasure α ξ₀ (Iic t) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
  rw [show Real.mittagLefflerOne α (-ξ₀ * t ^ α) =
      1 - (mittagLefflerMeasure α ξ₀ (Iic t)).toReal by linarith,
    ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_toReal hne]

private lemma cdf_mittagLefflerMeasure_rpow_inv {α x : ℝ} (hα : α ∈ Ioc 0 1) (hx : 0 ≤ x) :
    cdf (mittagLefflerMeasure α 1) (x ^ (1 / α)) = 1 - Real.mittagLefflerOne α (-x) := by
  have htα : (x ^ (1 / α)) ^ α = x := by
    rw [← Real.rpow_mul hx, one_div_mul_cancel hα.1.ne', Real.rpow_one]
  rw [cdf_mittagLefflerMeasure hα zero_lt_one, ite_eq_left (Real.rpow_nonneg hx _),
    neg_one_mul, htα]

/-- Nonnegativity of $E_\alpha(-x)$ for $\alpha \in (0, 1]$ and $x \ge 0$. -/
theorem mittagLefflerOne_neg_nonneg {α x : ℝ} (hα : α ∈ Ioc 0 1) (hx : 0 ≤ x) :
    0 ≤ Real.mittagLefflerOne α (-x) := by
  have _ := isProbabilityMeasure_mittagLefflerMeasure hα zero_lt_one
  have hcdf := cdf_mittagLefflerMeasure_rpow_inv hα hx
  have hle : cdf (mittagLefflerMeasure α 1) (x ^ (1 / α)) ≤ 1 := by
    rw [cdf_eq_real, measureReal_def]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := mittagLefflerMeasure α 1))
  linarith

/-- Upper bound $E_\alpha(-x) \le 1$ for $\alpha \in (0, 1]$ and $x \ge 0$. -/
theorem mittagLefflerOne_neg_le_one {α x : ℝ} (hα : α ∈ Ioc 0 1) (hx : 0 ≤ x) :
    Real.mittagLefflerOne α (-x) ≤ 1 := by
  have _ := isProbabilityMeasure_mittagLefflerMeasure hα zero_lt_one
  have hcdf := cdf_mittagLefflerMeasure_rpow_inv hα hx
  have hnn : 0 ≤ cdf (mittagLefflerMeasure α 1) (x ^ (1 / α)) := by
    rw [cdf_eq_real, measureReal_def]; exact ENNReal.toReal_nonneg
  linarith

/-- Asymptotic decay $\lim_{x \to +\infty} E_\alpha(-x) = 0$ for $\alpha \in (0, 1]$. -/
theorem tendsto_mittagLefflerOne_neg_atTop {α : ℝ} (hα : α ∈ Ioc 0 1) :
    Tendsto (fun x : ℝ ↦ Real.mittagLefflerOne α (-x)) atTop (𝓝 0) := by
  have htend_int : Tendsto (fun t : ℝ ↦ ∫ u in Ioc (0 : ℝ) t, mittagLefflerPDFReal α 1 u)
      atTop (𝓝 1) := by
    have h0 : Tendsto (fun t : ℝ ↦ ∫ u in Ioc (0 : ℝ) t, mittagLefflerPDFReal α 1 u)
        atTop (𝓝 (∫ u in Ioi (0 : ℝ), mittagLefflerPDFReal α 1 u)) := by
      refine (intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ))
        (f := mittagLefflerPDFReal α 1)
        (integrableOn_mittagLefflerPDFReal hα zero_lt_one) tendsto_id).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact intervalIntegral.integral_of_le (μ := volume) (f := mittagLefflerPDFReal α 1) ht
    rwa [integral_mittagLefflerPDFReal_Ioi hα zero_lt_one] at h0
  have hcomp : Tendsto (fun x : ℝ ↦ 1 - (∫ u in Ioc (0 : ℝ) (x ^ (1 / α)),
      mittagLefflerPDFReal α 1 u)) atTop (𝓝 (1 - 1)) :=
    tendsto_const_nhds.sub (htend_int.comp (tendsto_rpow_atTop (div_pos zero_lt_one hα.1)))
  rw [sub_self] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have htα : (x ^ (1 / α)) ^ α = x := by
    rw [← Real.rpow_mul hx, one_div_mul_cancel hα.1.ne', Real.rpow_one]
  rw [integral_mittagLefflerPDFReal_Ioc hα zero_lt_one (Real.rpow_nonneg hx _),
    neg_one_mul, htα]
  ring

/-! ### Concrete Witnesses and Boundary Sharpness -/

/-- Concrete unit-rate exponential density witness at $\alpha = 1$, $\xi_0 = 1$:
$f_{1, 1}(t) = e^{-t}$ for $t > 0$ and $0$ otherwise. -/
theorem mittagLefflerPDFReal_one_one (t : ℝ) :
    mittagLefflerPDFReal 1 1 t = if 0 < t then Real.exp (-t) else 0 := by
  rw [mittagLefflerPDFReal_one]; simp

/-- Positive witness: `mittagLefflerMeasure 1 1` is a probability measure. -/
theorem isProbabilityMeasure_mittagLefflerMeasure_one_one :
    IsProbabilityMeasure (mittagLefflerMeasure 1 1) :=
  isProbabilityMeasure_mittagLefflerMeasure (by norm_num) one_pos

/-- Positive witness: `mittagLefflerMeasure (1 / 2) 1` is a probability measure. -/
theorem isProbabilityMeasure_mittagLefflerMeasure_half_one :
    IsProbabilityMeasure (mittagLefflerMeasure (1 / 2) 1) :=
  isProbabilityMeasure_mittagLefflerMeasure (by norm_num) one_pos

/-- Negative sharpness witness: at rate $\xi_0 = 0$, `mittagLefflerMeasure α 0` is the zero measure
and hence never a probability measure. -/
theorem not_isProbabilityMeasure_mittagLefflerMeasure_zero (α : ℝ) :
    ¬ IsProbabilityMeasure (mittagLefflerMeasure α 0) := by
  intro h
  have h1 : mittagLefflerMeasure α 0 univ = 1 := h.measure_univ
  simp only [mittagLefflerMeasure_zero_rate, FunLike.coe_zero, Pi.zero_apply] at h1
  exact zero_ne_one h1

/-- Concrete negative sharpness witness at $\alpha = 1$, $\xi_0 = 0$. -/
theorem not_isProbabilityMeasure_mittagLefflerMeasure_one_zero :
    ¬ IsProbabilityMeasure (mittagLefflerMeasure 1 0) :=
  not_isProbabilityMeasure_mittagLefflerMeasure_zero 1

/-- Negative sharpness witness: at $\alpha = 1$ and any $\xi_0 \le 0$, `mittagLefflerMeasure 1 ξ₀`
is the zero measure and hence not a probability measure. -/
theorem not_isProbabilityMeasure_mittagLefflerMeasure_one_of_nonpos {ξ₀ : ℝ} (hξ : ξ₀ ≤ 0) :
    ¬ IsProbabilityMeasure (mittagLefflerMeasure 1 ξ₀) := by
  intro h
  have hpdf : mittagLefflerPDF 1 ξ₀ = 0 := by
    ext t
    rw [mittagLefflerPDF_def, mittagLefflerPDFReal_one, Pi.zero_apply, ENNReal.ofReal_eq_zero]
    split_ifs
    · exact mul_nonpos_of_nonpos_of_nonneg hξ (Real.exp_pos _).le
    · exact le_rfl
  have h1 : mittagLefflerMeasure 1 ξ₀ univ = 1 := h.measure_univ
  simp only [mittagLefflerMeasure_def, hpdf, withDensity_zero, FunLike.coe_zero,
    Pi.zero_apply] at h1
  exact zero_ne_one h1

end ProbabilityTheory
