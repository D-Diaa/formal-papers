module

public import PaperLib.Probability.JumpDirichletHeatKernel.StableSubordinator
public import PaperLib.Probability.Moments.CarlemanWeakConvergence
public import TauCeti.MeasureTheory.Measure.Weighted
public import TauCeti.Probability.Distributions.Beta.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Two- and Three-Parameter Mittag-Leffler Distributions

This module constructs the two-parameter Mittag-Leffler distribution $\mathrm{ML}(\alpha, \gamma)$
(`ProbabilityTheory.twoParamMittagLefflerMeasure`) for $\alpha \in (0, 1)$, $\gamma > 0$ and the
three-parameter Mittag-Leffler distribution $\mathrm{ML}(\alpha, \beta, \gamma)$
(`ProbabilityTheory.threeParamMittagLefflerMeasure`) in the canonical parameter regime
$0 < \alpha \le 1$, $\gamma > 0$, $\beta \ge \gamma \alpha$ (totalized to `0` outside).

For $0 < \alpha < 1$ and $\gamma > 0$, $\mathrm{ML}(\alpha, \gamma)$ is obtained by weighting
Lebesgue measure on $(0, \infty)$ by $s^{-\gamma \alpha} \eta_{2\alpha}(1, s)$, where
$\eta_{2\alpha}(1, s) = \mathrm{stableSubDensity}\,(2\alpha)\,1\,s$ is the unit-time one-sided
$\alpha$-stable subordinator density, and pushing forward along $s \mapsto s^{-\alpha}$.
Using the Gamma-Laplace representation of $s^{-r}$ and Tonelli's theorem, we evaluate all
negative real-power moments of $\eta_{2\alpha}(1, s)$, deduce probability normalization and raw
moments for $\mathrm{ML}(\alpha, \gamma)$, and extend via independent Beta products
$X_{\alpha,\gamma} B_{\gamma\alpha, \beta - \gamma\alpha}^\alpha$ and $\alpha = 1$ boundary
specializations to $\mathrm{ML}(\alpha, \beta, \gamma)$. Finally, combining the uniform lower
bound $\Gamma(x) \ge e^{-1}$ on $(0, \infty)$ with rising-factorial bounds proves Carleman's
condition and moment determinacy on the entire canonical parameter domain.

## Main declarations

- `ProbabilityTheory.twoParamMittagLefflerMeasure`: two-parameter Mittag-Leffler law
  $\mathrm{ML}(\alpha, \gamma)$ for $0 < \alpha < 1$, $\gamma > 0$ (totalized to `0` outside).
- `ProbabilityTheory.integral_rpow_neg_mul_stableSubDensity`: negative real-power moments
  $\int_0^\infty s^{-r} \eta_{2\alpha}(1, s)\,ds = \Gamma(r / \alpha + 1) / \Gamma(r + 1)$.
- `ProbabilityTheory.isProbabilityMeasure_twoParamMittagLefflerMeasure`,
  `ProbabilityTheory.integrable_pow_twoParamMittagLefflerMeasure`,
  `ProbabilityTheory.integral_pow_twoParamMittagLefflerMeasure`: probability normalization,
  integrability, and raw moments of $\mathrm{ML}(\alpha, \gamma)$.
- `ProbabilityTheory.threeParamMittagLefflerMeasure`: three-parameter Mittag-Leffler law
  $\mathrm{ML}(\alpha, \beta, \gamma)$ across all four canonical sub-regimes.
- `ProbabilityTheory.threeParamMittagLefflerMeasure_one_eq_betaMeasure`,
  `ProbabilityTheory.threeParamMittagLefflerMeasure_one_self`,
  `ProbabilityTheory.threeParamMittagLefflerMeasure_eq_twoParam`: boundary reductions to
  `ProbabilityTheory.betaMeasure`, `Measure.dirac 1`, and `twoParamMittagLefflerMeasure`.
- `ProbabilityTheory.isProbabilityMeasure_threeParamMittagLefflerMeasure`,
  `ProbabilityTheory.ae_nonneg_threeParamMittagLefflerMeasure`,
  `ProbabilityTheory.integrable_pow_threeParamMittagLefflerMeasure`,
  `ProbabilityTheory.integral_pow_threeParamMittagLefflerMeasure`: normalization, nonnegativity,
  and closed-form raw moments
  $\frac{\Gamma(\beta)\Gamma(\gamma + m)}{\Gamma(\beta + m\alpha)\Gamma(\gamma)}$.
- `ProbabilityTheory.isMomentDeterminate_threeParamMittagLefflerMeasure`,
  `ProbabilityTheory.isMomentDeterminate_twoParamMittagLefflerMeasure`: Carleman moment determinacy
  across the entire canonical parameter regime.
- `ProbabilityTheory.exists_threeParamMittagLefflerMeasure_witness`: interior non-vacuity and
  boundary sharpness witnesses.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace ProbabilityTheory

/-! ### Negative Real-Power Moments of the One-Sided Stable Subordinator -/

private lemma integrableOn_comp_mul_right_Ioi {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : IntegrableOn f (Ioi 0) volume) :
    IntegrableOn (fun u : ℝ ↦ f (u * c)) (Ioi 0) volume := by
  have hind : Integrable (fun u : ℝ ↦ (Ioi (0 : ℝ)).indicator f (u * c)) volume :=
    ((integrable_indicator_iff measurableSet_Ioi).mpr hf).comp_mul_right' hc.ne'
  rw [← integrable_indicator_iff measurableSet_Ioi]
  refine hind.congr (ae_of_all _ fun u ↦ ?_)
  by_cases hu : 0 < u
  · simp [hu, mul_pos hu hc]
  · have huc : ¬ 0 < u * c := fun h ↦ hu ((mul_pos_iff_of_pos_right hc).mp h)
    simp [hu, huc]

private lemma rpow_neg_eq_gamma_inv_mul_integral {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    s ^ (-r) = (Real.Gamma r)⁻¹ * ∫ u in Ioi (0 : ℝ), u ^ (r - 1) * Real.exp (-(u * s)) := by
  have hΓ : Real.Gamma r = ∫ w in Ioi (0 : ℝ), Real.exp (-w) * w ^ (r - 1) :=
    Real.Gamma_eq_integral hr
  have hchg := MeasureTheory.integral_comp_mul_right_Ioi
    (fun w : ℝ ↦ w ^ (r - 1) * Real.exp (-w)) 0 hs
  simp only [zero_mul, smul_eq_mul] at hchg
  have hpull : ∫ u in Ioi (0 : ℝ), (u * s) ^ (r - 1) * Real.exp (-(u * s)) =
      s ^ (r - 1) * ∫ u in Ioi (0 : ℝ), u ^ (r - 1) * Real.exp (-(u * s)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [Real.mul_rpow hu.le hs.le]; ring
  rw [hpull] at hchg
  have hΓ' : ∫ w in Ioi (0 : ℝ), w ^ (r - 1) * Real.exp (-w) = Real.Gamma r := by
    rw [hΓ]; refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ mul_comm _ _
  rw [hΓ'] at hchg
  have hΓpos : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr
  have hs_pow : s ^ (-r) = s⁻¹ * (s ^ (r - 1))⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_neg hs.le, ← Real.rpow_add hs]; congr 1; ring
  rw [hs_pow]
  have hsr : s ^ (r - 1) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
  have hval : ∫ u in Ioi (0 : ℝ), u ^ (r - 1) * Real.exp (-(u * s)) =
      (s ^ (r - 1))⁻¹ * (s⁻¹ * Real.Gamma r) := by
    rw [← hchg, inv_mul_cancel_left₀ hsr]
  rw [hval]
  field_simp [hΓpos.ne', hs.ne', hsr]

/-- Exact negative real-power moments of the unit-time one-sided $\alpha$-stable subordinator
density `stableSubDensity (2 * α) 1` on $(0, \infty)$: for $0 < \alpha < 1$ and $r > 0$,
$$\int_0^\infty s^{-r}\,\eta_{2\alpha}(1, s)\,ds = \frac{\Gamma(r / \alpha + 1)}{\Gamma(r + 1)}.$$
-/
theorem integral_rpow_neg_mul_stableSubDensity {α r : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r) :
    ∫ s in Ioi (0 : ℝ), s ^ (-r) * stableSubDensity (2 * α) 1 s =
      Real.Gamma (r / α + 1) / Real.Gamma (r + 1) := by
  have h2α0 : 0 < 2 * α := by linarith
  have h2α2 : 2 * α < 2 := by linarith
  let f : ℝ → ℝ := fun s ↦ s ^ (-r) * stableSubDensity (2 * α) 1 s
  have hint : IntegrableOn f (Ioi 0) volume :=
    integrableOn_rpow_neg_mul_stableSubDensity h2α0 h2α2 one_pos hr
  have hnn : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ f s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hs).le _) (stableSubDensity_nonneg _ _ _)
  have hint_eq : ∫ s in Ioi (0 : ℝ), f s =
      (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (f s)).toReal :=
    integral_eq_lintegral_of_nonneg_ae hnn hint.aestronglyMeasurable
  let K : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (p.2 ^ (r - 1) * Real.exp (-(p.2 * p.1)) * stableSubDensity (2 * α) 1 p.1)
  have hK_meas : Measurable K :=
    (((measurable_snd.pow_const (r - 1)).mul
      (Real.measurable_exp.comp (measurable_snd.mul measurable_fst).neg)).mul
      ((measurable_stableSubDensity (2 * α) 1).comp measurable_fst)).ennreal_ofReal
  have h_inner_meas : Measurable (fun s : ℝ ↦ ∫⁻ u in Ioi (0 : ℝ), K (s, u)) :=
    hK_meas.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
  have hΓr : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr
  have h1 : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (f s) =
      ENNReal.ofReal (Real.Gamma r)⁻¹ *
        ∫⁻ s in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), K (s, u) := by
    rw [← lintegral_const_mul _ h_inner_meas]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hint_u : IntegrableOn (fun u : ℝ ↦ u ^ (r - 1) * Real.exp (-(u * s)))
        (Ioi 0) volume := by
      have h0 : IntegrableOn (fun w : ℝ ↦ w ^ (r - 1) * Real.exp (-w)) (Ioi 0) volume := by
        simpa [Real.rpow_one] using
          integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := r - 1) (by linarith) one_pos
      refine IntegrableOn.congr_fun
        ((integrableOn_comp_mul_right_Ioi hs h0).const_mul (s ^ (r - 1))⁻¹)
        (fun u hu ↦ ?_) measurableSet_Ioi
      rw [Real.mul_rpow hu.le hs.le]
      have hsr : s ^ (r - 1) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
      field_simp [hsr]
    dsimp only [f, K]
    rw [rpow_neg_eq_gamma_inv_mul_integral hr hs, mul_assoc, ← integral_mul_const,
      ENNReal.ofReal_mul (inv_nonneg.mpr hΓr.le),
      ofReal_integral_eq_lintegral_ofReal (hint_u.mul_const (stableSubDensity (2 * α) 1 s))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
          mul_nonneg (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le)
            (stableSubDensity_nonneg _ _ _))]
  have h2 : (∫⁻ s in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), K (s, u)) =
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (r - 1) * Real.exp (-u ^ α)) := by
    rw [lintegral_lintegral_swap hK_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hm_s : Measurable (fun s : ℝ ↦
        Real.exp (-(u * s)) * stableSubDensity (2 * α) 1 s) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul
        (measurable_stableSubDensity (2 * α) 1)
    have hint_s : IntegrableOn
        (fun s : ℝ ↦ Real.exp (-(u * s)) * stableSubDensity (2 * α) 1 s) (Ioi 0) volume := by
      refine (integrableOn_stableSubDensity (2 * α) 1).mono' hm_s.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (stableSubDensity_nonneg _ _ _))]
      exact mul_le_of_le_one_left (stableSubDensity_nonneg _ _ _)
        (Real.exp_le_one_iff.mpr (by nlinarith [hu.le, hs.le]))
    have hmul : ∫⁻ s in Ioi (0 : ℝ), K (s, u) =
        ENNReal.ofReal (u ^ (r - 1)) *
          ∫⁻ s in Ioi (0 : ℝ),
            ENNReal.ofReal (Real.exp (-(u * s)) * stableSubDensity (2 * α) 1 s) := by
      rw [← lintegral_const_mul _ hm_s.ennreal_ofReal]
      refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      dsimp only [K]
      rw [mul_assoc, ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _)]
    rw [hmul, ← ofReal_integral_eq_lintegral_ofReal hint_s
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ ↦
          mul_nonneg (Real.exp_pos _).le (stableSubDensity_nonneg _ _ _)),
      laplace_stableSubDensity h2α0 h2α2 one_pos hu.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _), one_mul,
      show 2 * α / 2 = α by ring]
  have houter_int : IntegrableOn (fun u : ℝ ↦ u ^ (r - 1) * Real.exp (-u ^ α))
      (Ioi 0) volume :=
    integrableOn_rpow_mul_exp_neg_rpow (p := α) (s := r - 1) (by linarith) hα0
  have houter_nn : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      0 ≤ u ^ (r - 1) * Real.exp (-u ^ α) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
      mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le
  have h3 : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (r - 1) * Real.exp (-u ^ α)) =
      ENNReal.ofReal ((1 / α) * Real.Gamma (r / α)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal houter_int houter_nn,
      integral_rpow_mul_exp_neg_rpow hα0 (by linarith : -1 < r - 1),
      show r - 1 + 1 = r by ring]
  have hΓrα : 0 < Real.Gamma (r / α) := Real.Gamma_pos_of_pos (div_pos hr hα0)
  rw [hint_eq, h1, h2, h3, ← ENNReal.ofReal_mul (inv_nonneg.mpr hΓr.le),
    ENNReal.toReal_ofReal (by positivity)]
  rw [Real.Gamma_add_one (div_pos hr hα0).ne', Real.Gamma_add_one hr.ne']
  field_simp [hr.ne', hα0.ne', hΓr.ne', hΓrα.ne']

/-! ### Two-Parameter Mittag-Leffler Distribution -/

private def twoParamMLWeight (α γ s : ℝ) : ℝ≥0 :=
  Real.toNNReal (s ^ (-(γ * α)) * stableSubDensity (2 * α) 1 s)

private lemma measurable_twoParamMLWeight (α γ : ℝ) : Measurable (twoParamMLWeight α γ) :=
  ((measurable_id.pow_const (-(γ * α))).mul (measurable_stableSubDensity (2 * α) 1)).real_toNNReal

private lemma lintegral_twoParamMLWeight {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) :
    ∫⁻ s in Ioi (0 : ℝ), (twoParamMLWeight α γ s : ℝ≥0∞) =
      ENNReal.ofReal (Real.Gamma (γ + 1) / Real.Gamma (γ * α + 1)) := by
  have h2α0 : 0 < 2 * α := by linarith
  have h2α2 : 2 * α < 2 := by linarith
  have hγα : 0 < γ * α := mul_pos hγ hα0
  have hint := integrableOn_rpow_neg_mul_stableSubDensity h2α0 h2α2 one_pos hγα
  have hnn : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      0 ≤ s ^ (-(γ * α)) * stableSubDensity (2 * α) 1 s :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
      mul_nonneg (Real.rpow_nonneg hs.le _) (stableSubDensity_nonneg _ _ _)
  have hcongr : ∫⁻ s in Ioi (0 : ℝ), (twoParamMLWeight α γ s : ℝ≥0∞) =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (-(γ * α)) * stableSubDensity (2 * α) 1 s) :=
    setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ rfl
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    integral_rpow_neg_mul_stableSubDensity hα0 hα1 hγα, mul_div_cancel_right₀ γ hα0.ne']

/-- Two-parameter Mittag-Leffler Borel probability measure $\mathrm{ML}(\alpha, \gamma)$ on
$\mathbb{R}$ for $\alpha \in (0, 1)$ and $\gamma > 0$, defined by weighting Lebesgue measure on
$(0, \infty)$ by $s^{-\gamma \alpha} \eta_{2\alpha}(1, s)$ and pushing forward along
$s \mapsto s^{-\alpha}$ (totalized to `0` outside $0 < \alpha < 1$, $\gamma > 0$). -/
def twoParamMittagLefflerMeasure (α γ : ℝ) : Measure ℝ :=
  if 0 < α ∧ α < 1 ∧ 0 < γ then
    ((volume.restrict (Ioi (0 : ℝ))).weighted
      (fun s : ℝ ↦ Real.toNNReal (s ^ (-(γ * α)) * stableSubDensity (2 * α) 1 s))).map
      (fun s : ℝ ↦ s ^ (-α))
  else 0

/-- Definitional unfolding of `ProbabilityTheory.twoParamMittagLefflerMeasure`. -/
lemma twoParamMittagLefflerMeasure_def (α γ : ℝ) :
    twoParamMittagLefflerMeasure α γ =
      if 0 < α ∧ α < 1 ∧ 0 < γ then
        ((volume.restrict (Ioi (0 : ℝ))).weighted
          (fun s : ℝ ↦ Real.toNNReal (s ^ (-(γ * α)) * stableSubDensity (2 * α) 1 s))).map
          (fun s : ℝ ↦ s ^ (-α))
      else 0 := rfl

/-- Unfolding of `twoParamMittagLefflerMeasure α γ` in the valid parameter regime
$0 < \alpha < 1$, $\gamma > 0$. -/
lemma twoParamMittagLefflerMeasure_of_pos {α γ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) :
    twoParamMittagLefflerMeasure α γ =
      ((volume.restrict (Ioi (0 : ℝ))).weighted
        (fun s : ℝ ↦ Real.toNNReal (s ^ (-(γ * α)) * stableSubDensity (2 * α) 1 s))).map
        (fun s : ℝ ↦ s ^ (-α)) :=
  ite_eq_left ⟨hα0, hα1, hγ⟩

/-- Outside the valid parameter regime $0 < \alpha < 1$, $\gamma > 0$,
`twoParamMittagLefflerMeasure α γ` is the zero measure. -/
@[simp]
lemma twoParamMittagLefflerMeasure_of_not {α γ : ℝ} (h : ¬ (0 < α ∧ α < 1 ∧ 0 < γ)) :
    twoParamMittagLefflerMeasure α γ = 0 :=
  ite_eq_right h

/-- For $0 < \alpha < 1$ and $\gamma > 0$, `twoParamMittagLefflerMeasure α γ` is a probability
measure. -/
theorem isProbabilityMeasure_twoParamMittagLefflerMeasure {α γ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) :
    IsProbabilityMeasure (twoParamMittagLefflerMeasure α γ) := by
  rw [twoParamMittagLefflerMeasure_of_pos hα0 hα1 hγ]
  change IsProbabilityMeasure
    (((volume.restrict (Ioi (0 : ℝ))).weighted (twoParamMLWeight α γ)).map
      (fun s : ℝ ↦ s ^ (-α)))
  have hZ := lintegral_twoParamMLWeight hα0 hα1 hγ
  have hval_pos : 0 < Real.Gamma (γ + 1) / Real.Gamma (γ * α + 1) :=
    div_pos (Real.Gamma_pos_of_pos (by positivity))
      (Real.Gamma_pos_of_pos (mul_pos hγ hα0 |> fun h ↦ by linarith))
  have hZ_pos : 0 < ∫⁻ s in Ioi (0 : ℝ), (twoParamMLWeight α γ s : ℝ≥0∞) := by
    rw [hZ]; exact ENNReal.ofReal_pos.mpr hval_pos
  have hZ_ne_top : ∫⁻ s in Ioi (0 : ℝ), (twoParamMLWeight α γ s : ℝ≥0∞) ≠ ⊤ := by
    rw [hZ]; exact ENNReal.ofReal_ne_top
  have _ := Measure.isProbabilityMeasure_weighted hZ_pos hZ_ne_top
  exact (Measure.isProbabilityMeasure_map_iff (measurable_id.pow_const (-α)).aemeasurable).mpr
    inferInstance

/-- `twoParamMittagLefflerMeasure α γ` is a probability measure if and only if
$0 < \alpha < 1$ and $\gamma > 0$. -/
@[simp]
theorem isProbabilityMeasure_twoParamMittagLefflerMeasure_iff {α γ : ℝ} :
    IsProbabilityMeasure (twoParamMittagLefflerMeasure α γ) ↔
      0 < α ∧ α < 1 ∧ 0 < γ := by
  refine ⟨fun h ↦ ?_, fun ⟨hα0, hα1, hγ⟩ ↦
    isProbabilityMeasure_twoParamMittagLefflerMeasure hα0 hα1 hγ⟩
  by_contra hnot
  rw [twoParamMittagLefflerMeasure_of_not hnot] at h
  exact not_isProbabilityMeasure_zero h

/-- Samples from `twoParamMittagLefflerMeasure α γ` are almost surely strictly positive for
$0 < \alpha < 1$ and $\gamma > 0$. -/
theorem ae_pos_twoParamMittagLefflerMeasure {α γ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) :
    ∀ᵐ x ∂twoParamMittagLefflerMeasure α γ, 0 < x := by
  rw [twoParamMittagLefflerMeasure_of_pos hα0 hα1 hγ]
  refine (ae_map_iff (f := fun s : ℝ ↦ s ^ (-α))
    (measurable_id.pow_const (-α)).aemeasurable measurableSet_Ioi).mpr ?_
  have hs_pos : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))).weighted (twoParamMLWeight α γ),
      0 < s :=
    Measure.weighted_absolutelyContinuous.ae_le (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hs_pos] with s hs
  exact Real.rpow_pos_of_pos hs (-α)

/-- Samples from `twoParamMittagLefflerMeasure α γ` are almost surely nonnegative for all
parameters. -/
theorem ae_nonneg_twoParamMittagLefflerMeasure (α γ : ℝ) :
    ∀ᵐ x ∂twoParamMittagLefflerMeasure α γ, 0 ≤ x := by
  by_cases h : 0 < α ∧ α < 1 ∧ 0 < γ
  · exact (ae_pos_twoParamMittagLefflerMeasure h.1 h.2.1 h.2.2).mono fun _ hx ↦ hx.le
  · rw [twoParamMittagLefflerMeasure_of_not h]
    simp

private lemma twoParamMLWeight_mul_rpow {α γ p s : ℝ} (hs : 0 < s) :
    (twoParamMLWeight α γ s : ℝ) * (s ^ (-α)) ^ p =
      s ^ (-((γ + p) * α)) * stableSubDensity (2 * α) 1 s := by
  have hnn : 0 ≤ s ^ (-(γ * α)) * stableSubDensity (2 * α) 1 s :=
    mul_nonneg (Real.rpow_nonneg hs.le _) (stableSubDensity_nonneg _ _ _)
  dsimp only [twoParamMLWeight]
  rw [Real.coe_toNNReal _ hnn, ← Real.rpow_mul hs.le, mul_right_comm, ← Real.rpow_add hs]
  congr 2; ring

/-- Integrability of real powers $x \mapsto x^p$ under `twoParamMittagLefflerMeasure α γ` for all
$p > -\gamma$. -/
theorem integrable_rpow_twoParamMittagLefflerMeasure {α γ p : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hp : -γ < p) :
    Integrable (fun x : ℝ ↦ x ^ p) (twoParamMittagLefflerMeasure α γ) := by
  rw [twoParamMittagLefflerMeasure_of_pos hα0 hα1 hγ]
  let ν := (volume.restrict (Ioi (0 : ℝ))).weighted (twoParamMLWeight α γ)
  change Integrable (fun x : ℝ ↦ x ^ p) (ν.map (fun s : ℝ ↦ s ^ (-α)))
  have hZ := lintegral_twoParamMLWeight hα0 hα1 hγ
  have hval_pos : 0 < Real.Gamma (γ + 1) / Real.Gamma (γ * α + 1) :=
    div_pos (Real.Gamma_pos_of_pos (by positivity))
      (Real.Gamma_pos_of_pos (mul_pos hγ hα0 |> fun h ↦ by linarith))
  have hZ_pos : 0 < ∫⁻ s in Ioi (0 : ℝ), (twoParamMLWeight α γ s : ℝ≥0∞) := by
    rw [hZ]; exact ENNReal.ofReal_pos.mpr hval_pos
  have hZ_ne_top : ∫⁻ s in Ioi (0 : ℝ), (twoParamMLWeight α γ s : ℝ≥0∞) ≠ ⊤ := by
    rw [hZ]; exact ENNReal.ofReal_ne_top
  refine (integrable_map_measure (g := fun x : ℝ ↦ x ^ p)
    (measurable_id.pow_const p).aestronglyMeasurable
    (measurable_id.pow_const (-α)).aemeasurable).mpr ?_
  change Integrable (fun s : ℝ ↦ (s ^ (-α)) ^ p) ν
  rw [Measure.integrable_weighted_iff (measurable_twoParamMLWeight α γ).aemeasurable
    hZ_pos hZ_ne_top]
  have hr_pos : 0 < (γ + p) * α := mul_pos (by linarith) hα0
  have hint := integrableOn_rpow_neg_mul_stableSubDensity
    (by linarith : 0 < 2 * α) (by linarith : 2 * α < 2) one_pos hr_pos
  refine hint.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change s ^ (-((γ + p) * α)) * stableSubDensity (2 * α) 1 s =
    (twoParamMLWeight α γ s : ℝ) * (s ^ (-α)) ^ p
  exact (twoParamMLWeight_mul_rpow hs).symm

/-- Exact real-power moments of `twoParamMittagLefflerMeasure α γ` for $0 < \alpha < 1$,
$\gamma > 0$, and $p > -\gamma$:
$$\int_{\mathbb{R}} x^p\,d\mathrm{ML}(\alpha, \gamma)(x) =
  \frac{\Gamma(\gamma \alpha)\Gamma(\gamma + p)}{\Gamma(\gamma \alpha + p\alpha)\Gamma(\gamma)}.
$$ -/
theorem integral_rpow_twoParamMittagLefflerMeasure {α γ p : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hp : -γ < p) :
    ∫ x : ℝ, x ^ p ∂twoParamMittagLefflerMeasure α γ =
      Real.Gamma (γ * α) * Real.Gamma (γ + p) /
        (Real.Gamma (γ * α + p * α) * Real.Gamma γ) := by
  rw [twoParamMittagLefflerMeasure_of_pos hα0 hα1 hγ]
  let ν := (volume.restrict (Ioi (0 : ℝ))).weighted (twoParamMLWeight α γ)
  have hmap : ∫ x : ℝ, x ^ p ∂(ν.map (fun s : ℝ ↦ s ^ (-α))) =
      ∫ s : ℝ, (s ^ (-α)) ^ p ∂ν :=
    integral_map (measurable_id.pow_const (-α)).aemeasurable
      (measurable_id.pow_const p).aestronglyMeasurable
  change ∫ x : ℝ, x ^ p ∂(ν.map (fun s : ℝ ↦ s ^ (-α))) = _
  rw [hmap, Measure.integral_weighted (measurable_twoParamMLWeight α γ).aemeasurable,
    lintegral_twoParamMLWeight hα0 hα1 hγ]
  have hval_nn : 0 ≤ Real.Gamma (γ + 1) / Real.Gamma (γ * α + 1) :=
    div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
      (Real.Gamma_pos_of_pos (mul_pos hγ hα0 |> fun h ↦ by linarith)).le
  rw [ENNReal.toReal_ofReal hval_nn, smul_eq_mul]
  have hr_pos : 0 < (γ + p) * α := mul_pos (by linarith) hα0
  have hcongr : ∫ s in Ioi (0 : ℝ), (twoParamMLWeight α γ s : ℝ) • (s ^ (-α)) ^ p =
      ∫ s in Ioi (0 : ℝ), s ^ (-((γ + p) * α)) * stableSubDensity (2 * α) 1 s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [smul_eq_mul, twoParamMLWeight_mul_rpow hs]
  change (Real.Gamma (γ + 1) / Real.Gamma (γ * α + 1))⁻¹ *
      (∫ s in Ioi (0 : ℝ), (twoParamMLWeight α γ s : ℝ) • (s ^ (-α)) ^ p) = _
  rw [hcongr, integral_rpow_neg_mul_stableSubDensity hα0 hα1 hr_pos,
    mul_div_cancel_right₀ (γ + p) hα0.ne', show (γ + p) * α = γ * α + p * α by ring]
  have hγα : 0 < γ * α := mul_pos hγ hα0
  have hγp : 0 < γ + p := by linarith
  have hγαpα : 0 < γ * α + p * α := by linarith
  rw [Real.Gamma_add_one hγα.ne', Real.Gamma_add_one hγ.ne', Real.Gamma_add_one hγp.ne',
    Real.Gamma_add_one hγαpα.ne']
  field_simp [hγ.ne', hα0.ne', hγp.ne', hγα.ne', hγαpα.ne',
    (Real.Gamma_pos_of_pos hγα).ne', (Real.Gamma_pos_of_pos hγ).ne',
    (Real.Gamma_pos_of_pos hγp).ne', (Real.Gamma_pos_of_pos hγαpα).ne']

/-- Integrability of natural powers $x \mapsto x^m$ under `twoParamMittagLefflerMeasure α γ` for
$0 < \alpha < 1$ and $\gamma > 0$. -/
theorem integrable_pow_twoParamMittagLefflerMeasure {α γ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (m : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ m) (twoParamMittagLefflerMeasure α γ) := by
  have hm : -γ < (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  simpa only [Real.rpow_natCast] using
    integrable_rpow_twoParamMittagLefflerMeasure hα0 hα1 hγ hm

/-- Exact natural-power raw moments of `twoParamMittagLefflerMeasure α γ` for
$0 < \alpha < 1$, $\gamma > 0$, and $m \in \mathbb{N}$:
$$\int_{\mathbb{R}} x^m\,d\mathrm{ML}(\alpha, \gamma)(x) =
  \frac{\Gamma(\gamma \alpha)\Gamma(\gamma + m)}{\Gamma(\gamma \alpha + m\alpha)\Gamma(\gamma)}.
$$ -/
theorem integral_pow_twoParamMittagLefflerMeasure {α γ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (m : ℕ) :
    ∫ x : ℝ, x ^ m ∂twoParamMittagLefflerMeasure α γ =
      Real.Gamma (γ * α) * Real.Gamma (γ + m) /
        (Real.Gamma (γ * α + m * α) * Real.Gamma γ) := by
  have hm : -γ < (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  simpa only [Real.rpow_natCast] using
    integral_rpow_twoParamMittagLefflerMeasure hα0 hα1 hγ hm

/-! ### Three-Parameter Mittag-Leffler Distribution -/

/-- Three-parameter Mittag-Leffler Borel probability measure $\mathrm{ML}(\alpha, \beta, \gamma)$
on $\mathbb{R}$ in the canonical parameter regime $0 < \alpha \le 1$, $\gamma > 0$,
$\beta \ge \gamma \alpha$ (totalized to `0` outside):
- For $0 < \alpha < 1$, $\gamma > 0$, $\beta > \gamma \alpha$: law of $X_{\alpha,\gamma} B^\alpha$
  for independent $X_{\alpha,\gamma} \sim \mathrm{ML}(\alpha, \gamma)$ and
  $B \sim \mathrm{Beta}(\gamma \alpha, \beta - \gamma \alpha)$.
- For $0 < \alpha < 1$, $\gamma > 0$, $\beta = \gamma \alpha$: $\mathrm{ML}(\alpha, \gamma)$.
- For $\alpha = 1$, $\gamma > 0$, $\beta > \gamma$: $\mathrm{Beta}(\gamma, \beta - \gamma)$.
- For $\alpha = 1$, $\gamma > 0$, $\beta = \gamma$: the Dirac point mass $\delta_1$ at $1$. -/
def threeParamMittagLefflerMeasure (α β γ : ℝ) : Measure ℝ :=
  if 0 < α ∧ α < 1 ∧ 0 < γ ∧ γ * α < β then
    ((twoParamMittagLefflerMeasure α γ).prod (betaMeasure (γ * α) (β - γ * α))).map
      (fun z : ℝ × ℝ ↦ z.1 * z.2 ^ α)
  else if 0 < α ∧ α < 1 ∧ 0 < γ ∧ β = γ * α then
    twoParamMittagLefflerMeasure α γ
  else if α = 1 ∧ 0 < γ ∧ γ < β then
    betaMeasure γ (β - γ)
  else if α = 1 ∧ 0 < γ ∧ β = γ then
    Measure.dirac 1
  else 0

/-- Definitional unfolding of `ProbabilityTheory.threeParamMittagLefflerMeasure`. -/
lemma threeParamMittagLefflerMeasure_def (α β γ : ℝ) :
    threeParamMittagLefflerMeasure α β γ =
      if 0 < α ∧ α < 1 ∧ 0 < γ ∧ γ * α < β then
        ((twoParamMittagLefflerMeasure α γ).prod (betaMeasure (γ * α) (β - γ * α))).map
          (fun z : ℝ × ℝ ↦ z.1 * z.2 ^ α)
      else if 0 < α ∧ α < 1 ∧ 0 < γ ∧ β = γ * α then
        twoParamMittagLefflerMeasure α γ
      else if α = 1 ∧ 0 < γ ∧ γ < β then
        betaMeasure γ (β - γ)
      else if α = 1 ∧ 0 < γ ∧ β = γ then
        Measure.dirac 1
      else 0 := rfl

/-- Unfolding of `threeParamMittagLefflerMeasure α β γ` in the strict interior regime
$0 < \alpha < 1$, $\gamma > 0$, $\beta > \gamma \alpha$. -/
lemma threeParamMittagLefflerMeasure_of_lt_one_of_lt {α β γ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hγαβ : γ * α < β) :
    threeParamMittagLefflerMeasure α β γ =
      ((twoParamMittagLefflerMeasure α γ).prod (betaMeasure (γ * α) (β - γ * α))).map
        (fun z : ℝ × ℝ ↦ z.1 * z.2 ^ α) :=
  ite_eq_left ⟨hα0, hα1, hγ, hγαβ⟩

/-- Boundary reduction of `threeParamMittagLefflerMeasure` at $\beta = \gamma \alpha$
($0 < \alpha < 1$, $\gamma > 0$) to the two-parameter Mittag-Leffler distribution. -/
@[simp]
theorem threeParamMittagLefflerMeasure_eq_twoParam {α γ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) :
    threeParamMittagLefflerMeasure α (γ * α) γ = twoParamMittagLefflerMeasure α γ := by
  rw [threeParamMittagLefflerMeasure_def]
  have h1 : ¬ (0 < α ∧ α < 1 ∧ 0 < γ ∧ γ * α < γ * α) := by simp
  rw [ite_eq_right h1, ite_eq_left ⟨hα0, hα1, hγ, rfl⟩]

/-- Boundary reduction of `threeParamMittagLefflerMeasure` at $\alpha = 1$, $0 < \gamma < \beta$
to `ProbabilityTheory.betaMeasure`. -/
lemma threeParamMittagLefflerMeasure_one_of_lt {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β) :
    threeParamMittagLefflerMeasure 1 β γ = betaMeasure γ (β - γ) := by
  rw [threeParamMittagLefflerMeasure_def]
  have h1 : ¬ ((0 : ℝ) < 1 ∧ (1 : ℝ) < 1 ∧ 0 < γ ∧ γ * 1 < β) := by norm_num
  have h2 : ¬ ((0 : ℝ) < 1 ∧ (1 : ℝ) < 1 ∧ 0 < γ ∧ β = γ * 1) := by norm_num
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left ⟨rfl, hγ, hγβ⟩]

/-- At $\alpha = 1$, $\beta = w_1 + w_2$, $\gamma = w_1$ with $w_1, w_2 > 0$, the three-parameter
Mittag-Leffler measure coincides with `betaMeasure w₁ w₂`. -/
@[simp]
theorem threeParamMittagLefflerMeasure_one_eq_betaMeasure {w₁ w₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    threeParamMittagLefflerMeasure 1 (w₁ + w₂) w₁ = betaMeasure w₁ w₂ := by
  rw [threeParamMittagLefflerMeasure_one_of_lt hw₁ (lt_add_of_pos_right w₁ hw₂),
    add_sub_cancel_left]

/-- At $\alpha = 1$ and $\beta = \gamma > 0$, the three-parameter Mittag-Leffler measure
degenerates to the Dirac mass $\delta_1$ at $1$. -/
@[simp]
theorem threeParamMittagLefflerMeasure_one_self {γ : ℝ} (hγ : 0 < γ) :
    threeParamMittagLefflerMeasure 1 γ γ = Measure.dirac 1 := by
  rw [threeParamMittagLefflerMeasure_def]
  have h1 : ¬ ((0 : ℝ) < 1 ∧ (1 : ℝ) < 1 ∧ 0 < γ ∧ γ * 1 < γ) := by norm_num
  have h2 : ¬ ((0 : ℝ) < 1 ∧ (1 : ℝ) < 1 ∧ 0 < γ ∧ γ = γ * 1) := by norm_num
  have h3 : ¬ ((1 : ℝ) = 1 ∧ 0 < γ ∧ γ < γ) := by simp
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left ⟨rfl, hγ, rfl⟩]

/-- Outside the canonical parameter regime $0 < \alpha \le 1$, $\gamma > 0$,
$\gamma \alpha \le \beta$, `threeParamMittagLefflerMeasure α β γ` is the zero measure. -/
@[simp]
lemma threeParamMittagLefflerMeasure_of_not {α β γ : ℝ}
    (h : ¬ (0 < α ∧ α ≤ 1 ∧ 0 < γ ∧ γ * α ≤ β)) :
    threeParamMittagLefflerMeasure α β γ = 0 := by
  rw [threeParamMittagLefflerMeasure_def]
  have h1 : ¬ (0 < α ∧ α < 1 ∧ 0 < γ ∧ γ * α < β) :=
    fun ⟨a, b, c, d⟩ ↦ h ⟨a, b.le, c, d.le⟩
  have h2 : ¬ (0 < α ∧ α < 1 ∧ 0 < γ ∧ β = γ * α) :=
    fun ⟨a, b, c, d⟩ ↦ h ⟨a, b.le, c, d.symm.le⟩
  have h3 : ¬ (α = 1 ∧ 0 < γ ∧ γ < β) :=
    fun ⟨a, c, d⟩ ↦ h ⟨a ▸ zero_lt_one, a ▸ le_rfl, c, by rw [a, mul_one]; exact d.le⟩
  have h4 : ¬ (α = 1 ∧ 0 < γ ∧ β = γ) :=
    fun ⟨a, c, d⟩ ↦ h ⟨a ▸ zero_lt_one, a ▸ le_rfl, c, by rw [a, d, mul_one]⟩
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]

/-- In the canonical parameter regime $0 < \alpha \le 1$, $\gamma > 0$, $\gamma \alpha \le \beta$,
`threeParamMittagLefflerMeasure α β γ` is a probability measure. -/
theorem isProbabilityMeasure_threeParamMittagLefflerMeasure {α β γ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : 0 < γ) (hγαβ : γ * α ≤ β) :
    IsProbabilityMeasure (threeParamMittagLefflerMeasure α β γ) := by
  rcases hα1.eq_or_lt with rfl | hα_lt
  · rw [mul_one] at hγαβ
    rcases hγαβ.eq_or_lt with rfl | hγ_lt
    · rw [threeParamMittagLefflerMeasure_one_self hγ]
      exact Measure.dirac.isProbabilityMeasure
    · rw [threeParamMittagLefflerMeasure_one_of_lt hγ hγ_lt]
      exact isProbabilityMeasureBeta hγ (sub_pos.mpr hγ_lt)
  · rcases hγαβ.eq_or_lt with rfl | hγα_lt
    · rw [threeParamMittagLefflerMeasure_eq_twoParam hα0 hα_lt hγ]
      exact isProbabilityMeasure_twoParamMittagLefflerMeasure hα0 hα_lt hγ
    · rw [threeParamMittagLefflerMeasure_of_lt_one_of_lt hα0 hα_lt hγ hγα_lt]
      have _ := isProbabilityMeasure_twoParamMittagLefflerMeasure hα0 hα_lt hγ
      have _ := isProbabilityMeasureBeta (mul_pos hγ hα0) (sub_pos.mpr hγα_lt)
      exact (Measure.isProbabilityMeasure_map_iff
        (measurable_fst.mul (measurable_snd.pow_const α)).aemeasurable).mpr inferInstance

/-- `threeParamMittagLefflerMeasure α β γ` is a probability measure if and only if
$0 < \alpha \le 1$, $\gamma > 0$, and $\gamma \alpha \le \beta$. -/
@[simp]
theorem isProbabilityMeasure_threeParamMittagLefflerMeasure_iff {α β γ : ℝ} :
    IsProbabilityMeasure (threeParamMittagLefflerMeasure α β γ) ↔
      0 < α ∧ α ≤ 1 ∧ 0 < γ ∧ γ * α ≤ β := by
  refine ⟨fun h ↦ ?_, fun ⟨hα0, hα1, hγ, hγαβ⟩ ↦
    isProbabilityMeasure_threeParamMittagLefflerMeasure hα0 hα1 hγ hγαβ⟩
  by_contra hnot
  rw [threeParamMittagLefflerMeasure_of_not hnot] at h
  exact not_isProbabilityMeasure_zero h

private lemma ae_snd_nonneg_prod_betaMeasure (μ : Measure ℝ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᵐ z ∂(μ.prod (betaMeasure a b)), 0 ≤ z.2 := by
  have _ := isProbabilityMeasureBeta ha hb
  refine (Measure.ae_prod_iff_ae_ae (p := fun z : ℝ × ℝ ↦ 0 ≤ z.2)
    (measurable_snd measurableSet_Ici)).mpr (ae_of_all _ fun _ ↦ ?_)
  exact (TauCeti.Probability.ae_mem_Icc_betaMeasure a b).mono fun _ hy ↦ hy.1

/-- Samples from `threeParamMittagLefflerMeasure α β γ` are almost surely nonnegative for all
parameters. -/
theorem ae_nonneg_threeParamMittagLefflerMeasure (α β γ : ℝ) :
    ∀ᵐ x ∂threeParamMittagLefflerMeasure α β γ, 0 ≤ x := by
  by_cases h : 0 < α ∧ α ≤ 1 ∧ 0 < γ ∧ γ * α ≤ β
  · rcases h with ⟨hα0, hα1, hγ, hγαβ⟩
    rcases hα1.eq_or_lt with rfl | hα_lt
    · rw [mul_one] at hγαβ
      rcases hγαβ.eq_or_lt with rfl | hγ_lt
      · rw [threeParamMittagLefflerMeasure_one_self hγ, ae_dirac_iff measurableSet_Ici]
        exact zero_le_one
      · rw [threeParamMittagLefflerMeasure_one_of_lt hγ hγ_lt]
        exact (TauCeti.Probability.ae_mem_Icc_betaMeasure γ (β - γ)).mono fun _ hx ↦ hx.1
    · rcases hγαβ.eq_or_lt with rfl | hγα_lt
      · rw [threeParamMittagLefflerMeasure_eq_twoParam hα0 hα_lt hγ]
        exact ae_nonneg_twoParamMittagLefflerMeasure α γ
      · rw [threeParamMittagLefflerMeasure_of_lt_one_of_lt hα0 hα_lt hγ hγα_lt]
        have _ := isProbabilityMeasure_twoParamMittagLefflerMeasure hα0 hα_lt hγ
        have _ := isProbabilityMeasureBeta (mul_pos hγ hα0) (sub_pos.mpr hγα_lt)
        have hm : Measurable (fun z : ℝ × ℝ ↦ z.1 * z.2 ^ α) :=
          measurable_fst.mul (measurable_snd.pow_const α)
        refine (ae_map_iff (p := fun x : ℝ ↦ 0 ≤ x) hm.aemeasurable measurableSet_Ici).mpr ?_
        refine (Measure.ae_prod_iff_ae_ae (p := fun z : ℝ × ℝ ↦ 0 ≤ z.1 * z.2 ^ α)
          (hm measurableSet_Ici)).mpr ?_
        filter_upwards [ae_nonneg_twoParamMittagLefflerMeasure α γ] with x hx
        filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure (γ * α) (β - γ * α)]
          with y hy
        exact mul_nonneg hx (Real.rpow_nonneg hy.1 α)
  · rw [threeParamMittagLefflerMeasure_of_not h]
    simp

/-- Samples from `threeParamMittagLefflerMeasure α β γ` are almost surely strictly positive in
the canonical parameter regime $0 < \alpha \le 1$, $\gamma > 0$, $\gamma \alpha \le \beta$. -/
theorem ae_pos_threeParamMittagLefflerMeasure {α β γ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : 0 < γ) (hγαβ : γ * α ≤ β) :
    ∀ᵐ x ∂threeParamMittagLefflerMeasure α β γ, 0 < x := by
  rcases hα1.eq_or_lt with rfl | hα_lt
  · rw [mul_one] at hγαβ
    rcases hγαβ.eq_or_lt with rfl | hγ_lt
    · rw [threeParamMittagLefflerMeasure_one_self hγ, ae_dirac_iff measurableSet_Ioi]
      exact zero_lt_one
    · rw [threeParamMittagLefflerMeasure_one_of_lt hγ hγ_lt]
      exact (TauCeti.Probability.ae_mem_Ioo_betaMeasure γ (β - γ)).mono fun _ hx ↦ hx.1
  · rcases hγαβ.eq_or_lt with rfl | hγα_lt
    · rw [threeParamMittagLefflerMeasure_eq_twoParam hα0 hα_lt hγ]
      exact ae_pos_twoParamMittagLefflerMeasure hα0 hα_lt hγ
    · rw [threeParamMittagLefflerMeasure_of_lt_one_of_lt hα0 hα_lt hγ hγα_lt]
      have _ := isProbabilityMeasure_twoParamMittagLefflerMeasure hα0 hα_lt hγ
      have _ := isProbabilityMeasureBeta (mul_pos hγ hα0) (sub_pos.mpr hγα_lt)
      have hm : Measurable (fun z : ℝ × ℝ ↦ z.1 * z.2 ^ α) :=
        measurable_fst.mul (measurable_snd.pow_const α)
      refine (ae_map_iff (p := fun x : ℝ ↦ 0 < x) hm.aemeasurable measurableSet_Ioi).mpr ?_
      refine (Measure.ae_prod_iff_ae_ae (p := fun z : ℝ × ℝ ↦ 0 < z.1 * z.2 ^ α)
        (hm measurableSet_Ioi)).mpr ?_
      filter_upwards [ae_pos_twoParamMittagLefflerMeasure hα0 hα_lt hγ] with x hx
      filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure (γ * α) (β - γ * α)]
        with y hy
      exact mul_pos hx (Real.rpow_pos_of_pos hy.1 α)

/-! ### Moments and Carleman Moment Determinacy -/

/-- Integrability of natural powers $x \mapsto x^m$ under `threeParamMittagLefflerMeasure α β γ`
in the canonical parameter regime $0 < \alpha \le 1$, $\gamma > 0$, $\gamma \alpha \le \beta$. -/
theorem integrable_pow_threeParamMittagLefflerMeasure {α β γ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : 0 < γ) (hγαβ : γ * α ≤ β) (m : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ m) (threeParamMittagLefflerMeasure α β γ) := by
  rcases hα1.eq_or_lt with rfl | hα_lt
  · rw [mul_one] at hγαβ
    rcases hγαβ.eq_or_lt with rfl | hγ_lt
    · rw [threeParamMittagLefflerMeasure_one_self hγ]
      exact integrable_dirac (by simp)
    · rw [threeParamMittagLefflerMeasure_one_of_lt hγ hγ_lt]
      exact TauCeti.Probability.integrable_pow_betaMeasure hγ (sub_pos.mpr hγ_lt) m
  · rcases hγαβ.eq_or_lt with rfl | hγα_lt
    · rw [threeParamMittagLefflerMeasure_eq_twoParam hα0 hα_lt hγ]
      exact integrable_pow_twoParamMittagLefflerMeasure hα0 hα_lt hγ m
    · rw [threeParamMittagLefflerMeasure_of_lt_one_of_lt hα0 hα_lt hγ hγα_lt]
      let μ₁ := twoParamMittagLefflerMeasure α γ
      let μ₂ := betaMeasure (γ * α) (β - γ * α)
      have _ := isProbabilityMeasure_twoParamMittagLefflerMeasure hα0 hα_lt hγ
      have _ := isProbabilityMeasureBeta (mul_pos hγ hα0) (sub_pos.mpr hγα_lt)
      have hg_meas : Measurable (fun z : ℝ × ℝ ↦ z.1 * z.2 ^ α) :=
        measurable_fst.mul (measurable_snd.pow_const α)
      refine (integrable_map_measure (g := fun x : ℝ ↦ x ^ m)
        (continuous_id.pow m).aestronglyMeasurable hg_meas.aemeasurable).mpr ?_
      have hint1 : Integrable (fun x : ℝ ↦ x ^ m) μ₁ :=
        integrable_pow_twoParamMittagLefflerMeasure hα0 hα_lt hγ m
      have hint2 : Integrable (fun y : ℝ ↦ y ^ ((m : ℝ) * α)) μ₂ := by
        have hb := (TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff
          (q := (m : ℝ) * α) (s := 0) (mul_pos hγ hα0) (sub_pos.mpr hγα_lt)).mpr
          ⟨by positivity, by linarith⟩
        simpa only [Real.rpow_zero, mul_one] using hb
      have hprod : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ m * z.2 ^ ((m : ℝ) * α)) (μ₁.prod μ₂) :=
        hint1.mul_prod hint2
      refine hprod.congr ?_
      filter_upwards [ae_snd_nonneg_prod_betaMeasure μ₁
        (mul_pos hγ hα0) (sub_pos.mpr hγα_lt)] with z hz
      dsimp only [Function.comp_def]
      rw [mul_pow, ← Real.rpow_natCast (z.2 ^ α) m, ← Real.rpow_mul hz, mul_comm α m]

/-- Exact natural-power raw moments of `threeParamMittagLefflerMeasure α β γ` in the canonical
parameter regime $0 < \alpha \le 1$, $\gamma > 0$, $\gamma \alpha \le \beta$:
$$\int_{\mathbb{R}} x^m\,d\mathrm{ML}(\alpha, \beta, \gamma)(x) =
  \frac{\Gamma(\beta)\Gamma(\gamma + m)}{\Gamma(\beta + m\alpha)\Gamma(\gamma)}.$$ -/
theorem integral_pow_threeParamMittagLefflerMeasure {α β γ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : 0 < γ) (hγαβ : γ * α ≤ β) (m : ℕ) :
    ∫ x : ℝ, x ^ m ∂threeParamMittagLefflerMeasure α β γ =
      Real.Gamma β * Real.Gamma (γ + m) / (Real.Gamma (β + m * α) * Real.Gamma γ) := by
  rcases hα1.eq_or_lt with rfl | hα_lt
  · rw [mul_one] at hγαβ
    rcases hγαβ.eq_or_lt with rfl | hγ_lt
    · rw [threeParamMittagLefflerMeasure_one_self hγ, integral_dirac, one_pow, mul_one]
      have hΓγ : Real.Gamma γ ≠ 0 := (Real.Gamma_pos_of_pos hγ).ne'
      have hΓγm : Real.Gamma (γ + m) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity : 0 < γ + m)).ne'
      field_simp [hΓγ, hΓγm]
    · rw [threeParamMittagLefflerMeasure_one_of_lt hγ hγ_lt,
        TauCeti.Probability.integral_pow_betaMeasure hγ (sub_pos.mpr hγ_lt) m, mul_one]
      have hsub : γ + (β - γ) = β := by ring
      rw [hsub]
      ring
  · rcases hγαβ.eq_or_lt with rfl | hγα_lt
    · rw [threeParamMittagLefflerMeasure_eq_twoParam hα0 hα_lt hγ,
        integral_pow_twoParamMittagLefflerMeasure hα0 hα_lt hγ m]
    · rw [threeParamMittagLefflerMeasure_of_lt_one_of_lt hα0 hα_lt hγ hγα_lt]
      let μ₁ := twoParamMittagLefflerMeasure α γ
      let μ₂ := betaMeasure (γ * α) (β - γ * α)
      have _ := isProbabilityMeasure_twoParamMittagLefflerMeasure hα0 hα_lt hγ
      have _ := isProbabilityMeasureBeta (mul_pos hγ hα0) (sub_pos.mpr hγα_lt)
      have hg_meas : Measurable (fun z : ℝ × ℝ ↦ z.1 * z.2 ^ α) :=
        measurable_fst.mul (measurable_snd.pow_const α)
      have hmap : ∫ x : ℝ, x ^ m ∂(μ₁.prod μ₂).map (fun z : ℝ × ℝ ↦ z.1 * z.2 ^ α) =
          ∫ z : ℝ × ℝ, (z.1 * z.2 ^ α) ^ m ∂(μ₁.prod μ₂) :=
        integral_map hg_meas.aemeasurable (continuous_id.pow m).aestronglyMeasurable
      change ∫ x : ℝ, x ^ m ∂(μ₁.prod μ₂).map (fun z : ℝ × ℝ ↦ z.1 * z.2 ^ α) = _
      rw [hmap]
      have hcongr : ∫ z : ℝ × ℝ, (z.1 * z.2 ^ α) ^ m ∂(μ₁.prod μ₂) =
          ∫ z : ℝ × ℝ, z.1 ^ m * z.2 ^ ((m : ℝ) * α) ∂(μ₁.prod μ₂) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_snd_nonneg_prod_betaMeasure μ₁
          (mul_pos hγ hα0) (sub_pos.mpr hγα_lt)] with z hz
        rw [mul_pow, ← Real.rpow_natCast (z.2 ^ α) m, ← Real.rpow_mul hz, mul_comm α m]
      have hprod_mul : ∫ z : ℝ × ℝ, z.1 ^ m * z.2 ^ ((m : ℝ) * α) ∂(μ₁.prod μ₂) =
          (∫ x : ℝ, x ^ m ∂μ₁) * (∫ y : ℝ, y ^ ((m : ℝ) * α) ∂μ₂) :=
        integral_prod_mul (fun x : ℝ ↦ x ^ m) (fun y : ℝ ↦ y ^ ((m : ℝ) * α))
      rw [hcongr, hprod_mul, integral_pow_twoParamMittagLefflerMeasure hα0 hα_lt hγ m]
      have hbeta : ∫ y : ℝ, y ^ ((m : ℝ) * α) ∂μ₂ =
          beta (γ * α + m * α) (β - γ * α) / beta (γ * α) (β - γ * α) := by
        have hb := TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure
          (q := (m : ℝ) * α) (s := 0) (mul_pos hγ hα0) (sub_pos.mpr hγα_lt)
          (by positivity) (by linarith)
        simpa only [Real.rpow_zero, mul_one, add_zero] using hb
      rw [hbeta, beta, beta]
      have hsum1 : γ * α + m * α + (β - γ * α) = β + m * α := by ring
      have hsum2 : γ * α + (β - γ * α) = β := by ring
      rw [hsum1, hsum2]
      have hβ_pos : 0 < β := by linarith [mul_pos hγ hα0]
      have hΓ1 : Real.Gamma (γ * α) ≠ 0 := (Real.Gamma_pos_of_pos (mul_pos hγ hα0)).ne'
      have hΓ2 : Real.Gamma (γ + m) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity : 0 < γ + m)).ne'
      have hΓ3 : Real.Gamma (γ * α + m * α) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity : 0 < γ * α + m * α)).ne'
      have hΓ4 : Real.Gamma γ ≠ 0 := (Real.Gamma_pos_of_pos hγ).ne'
      have hΓ5 : Real.Gamma (β - γ * α) ≠ 0 :=
        (Real.Gamma_pos_of_pos (sub_pos.mpr hγα_lt)).ne'
      have hΓ6 : Real.Gamma (β + m * α) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity : 0 < β + m * α)).ne'
      have hΓ7 : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ_pos).ne'
      field_simp [hΓ1, hΓ2, hΓ3, hΓ4, hΓ5, hΓ6, hΓ7]

/-- First raw moment (mean) of `threeParamMittagLefflerMeasure α β γ` in the canonical
parameter regime:
$$\int_{\mathbb{R}} x\,d\mathrm{ML}(\alpha, \beta, \gamma)(x) =
  \frac{\Gamma(\beta)\Gamma(\gamma + 1)}{\Gamma(\beta + \alpha)\Gamma(\gamma)}.$$ -/
theorem integral_id_threeParamMittagLefflerMeasure {α β γ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : 0 < γ) (hγαβ : γ * α ≤ β) :
    ∫ x : ℝ, x ∂threeParamMittagLefflerMeasure α β γ =
      Real.Gamma β * Real.Gamma (γ + 1) / (Real.Gamma (β + α) * Real.Gamma γ) := by
  simpa using integral_pow_threeParamMittagLefflerMeasure hα0 hα1 hγ hγαβ 1

private lemma exp_neg_one_le_Gamma_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    Real.exp (-1) ≤ Real.Gamma x := by
  have h_exp : ∫ t in Ioi (1 : ℝ), Real.exp (-t) = Real.exp (-1) := by
    have hderiv : ∀ t ∈ Ioi (1 : ℝ),
        HasDerivAt (fun u : ℝ ↦ -Real.exp (-u)) (Real.exp (-t)) t := fun t _ ↦ by
      have h : HasDerivAt (fun u : ℝ ↦ -Real.exp (-u)) (-(Real.exp (-t) * -1)) t :=
        ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).neg
      exact h.congr_deriv (by ring)
    have htend : Tendsto (fun u : ℝ ↦ -Real.exp (-u)) atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.neg
    have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 1) volume :=
      (integrableOn_exp_neg_Ioi 0).mono_set (Ioi_subset_Ioi zero_le_one)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (by fun_prop) hderiv hint htend
    linarith
  have hx_pos : 0 < x := by linarith
  have hmono : ∫ t in Ioi (1 : ℝ), Real.exp (-t) ≤
      ∫ t in Ioi (1 : ℝ), Real.exp (-t) * t ^ (x - 1) := by
    refine setIntegral_mono_on
      ((integrableOn_exp_neg_Ioi 0).mono_set (Ioi_subset_Ioi zero_le_one))
      ((Real.GammaIntegral_convergent hx_pos).mono_set (Ioi_subset_Ioi zero_le_one))
      measurableSet_Ioi fun t ht ↦ ?_
    exact le_mul_of_one_le_right (Real.exp_pos _).le
      (Real.one_le_rpow (mem_Ioi.mp ht).le (by linarith))
  have hsub : ∫ t in Ioi (1 : ℝ), Real.exp (-t) * t ^ (x - 1) ≤ Real.Gamma x := by
    rw [Real.Gamma_eq_integral hx_pos]
    refine setIntegral_mono_set (Real.GammaIntegral_convergent hx_pos)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (mem_Ioi.mp ht).le _))
      (Eventually.of_forall fun _ h ↦ Ioi_subset_Ioi zero_le_one h)
  linarith

private lemma exp_neg_one_le_Gamma {x : ℝ} (hx : 0 < x) : Real.exp (-1) ≤ Real.Gamma x := by
  rcases le_or_gt 1 x with hx1 | hx1
  · exact exp_neg_one_le_Gamma_of_one_le hx1
  · have h1 : Real.exp (-1) ≤ Real.Gamma (x + 1) := exp_neg_one_le_Gamma_of_one_le (by linarith)
    have h2 : Real.Gamma (x + 1) ≤ Real.Gamma x := by
      rw [Real.Gamma_add_one hx.ne']
      exact mul_le_of_le_one_left (Real.Gamma_pos_of_pos hx).le hx1.le
    linarith

/-- **Carleman moment determinacy for `threeParamMittagLefflerMeasure`**: for every
$0 < \alpha \le 1$, $\gamma > 0$, and $\gamma \alpha \le \beta$, the three-parameter Mittag-Leffler
probability measure is uniquely determined by its sequence of raw polynomial moments. -/
theorem isMomentDeterminate_threeParamMittagLefflerMeasure {α β γ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : 0 < γ) (hγαβ : γ * α ≤ β) :
    IsMomentDeterminate
      ⟨threeParamMittagLefflerMeasure α β γ,
        isProbabilityMeasure_threeParamMittagLefflerMeasure hα0 hα1 hγ hγαβ⟩ := by
  refine isMomentDeterminate_of_carleman
    (integrable_pow_threeParamMittagLefflerMeasure hα0 hα1 hγ hγαβ) ?_
  have hβ_pos : 0 < β := by linarith [mul_pos hγ hα0]
  let C : ℝ := max (Real.Gamma β * Real.exp 1) 1
  have hC1 : 1 ≤ C := le_max_right _ _
  have hC_ge : Real.Gamma β * Real.exp 1 ≤ C := le_max_left _ _
  let A : ℝ := C * (γ + 2)
  have hA : 0 < A := mul_pos (by linarith) (by linarith)
  refine satisfiesCarlemanSeries_of_le_pow
    (m := fun k : ℕ ↦ ∫ x : ℝ, x ^ k ∂threeParamMittagLefflerMeasure α β γ) hA fun n hn ↦ ?_
  rw [integral_pow_threeParamMittagLefflerMeasure hα0 hα1 hγ hγαβ (2 * n)]
  have hΓγ : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ
  have hΓβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ_pos
  have harg_den : 0 < β + ((2 * n : ℕ) : ℝ) * α := by positivity
  have hΓnum : 0 < Real.Gamma (γ + ((2 * n : ℕ) : ℝ)) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hΓden : Real.exp (-1) ≤ Real.Gamma (β + ((2 * n : ℕ) : ℝ) * α) :=
    exp_neg_one_le_Gamma harg_den
  refine ⟨div_nonneg (mul_nonneg hΓβ.le hΓnum.le)
    (mul_nonneg (Real.Gamma_pos_of_pos harg_den).le hΓγ.le), ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hprod_le : ∏ j ∈ Finset.range (2 * n), (γ + (j : ℝ)) ≤ ((γ + 2) * n) ^ (2 * n) := by
    calc ∏ j ∈ Finset.range (2 * n), (γ + (j : ℝ))
      _ ≤ ∏ _j ∈ Finset.range (2 * n), ((γ + 2) * n) := by
          refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j hj ↦ ?_
          have hj_le : (j : ℝ) ≤ 2 * n := by exact_mod_cast (Finset.mem_range.mp hj).le
          nlinarith
      _ = ((γ + 2) * n) ^ (2 * n) := by simp
  have hΓnum_le : Real.Gamma (γ + ((2 * n : ℕ) : ℝ)) ≤
      ((γ + 2) * n) ^ (2 * n) * Real.Gamma γ := by
    rw [← Real.prod_range_add_mul_Gamma hγ (2 * n)]
    exact mul_le_mul_of_nonneg_right hprod_le hΓγ.le
  have hden_pos : 0 < Real.exp (-1) * Real.Gamma γ := mul_pos (Real.exp_pos _) hΓγ
  have hC_pow : C ≤ C ^ (2 * n) := by
    calc C = C ^ 1 := (pow_one C).symm
      _ ≤ C ^ (2 * n) := pow_le_pow_right₀ hC1 (by omega)
  calc Real.Gamma β * Real.Gamma (γ + ((2 * n : ℕ) : ℝ)) /
        (Real.Gamma (β + ((2 * n : ℕ) : ℝ) * α) * Real.Gamma γ)
    _ ≤ Real.Gamma β * (((γ + 2) * n) ^ (2 * n) * Real.Gamma γ) /
          (Real.exp (-1) * Real.Gamma γ) := by
        refine div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hΓnum_le hΓβ.le) hden_pos
          (mul_le_mul_of_nonneg_right hΓden hΓγ.le)
    _ = (Real.Gamma β * Real.exp 1) * ((γ + 2) * n) ^ (2 * n) := by
        rw [Real.exp_neg]
        field_simp [hΓγ.ne', (Real.exp_pos (1 : ℝ)).ne']
    _ ≤ C * ((γ + 2) * n) ^ (2 * n) :=
        mul_le_mul_of_nonneg_right hC_ge (by positivity)
    _ ≤ C ^ (2 * n) * ((γ + 2) * n) ^ (2 * n) :=
        mul_le_mul_of_nonneg_right hC_pow (by positivity)
    _ = (A * n) ^ (2 * n) := by
        dsimp [A]
        rw [← mul_pow]
        ring_nf

/-- **Carleman moment determinacy for `twoParamMittagLefflerMeasure`**: for every
$0 < \alpha < 1$ and $\gamma > 0$, the two-parameter Mittag-Leffler probability measure is
moment-determinate. -/
theorem isMomentDeterminate_twoParamMittagLefflerMeasure {α γ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) :
    IsMomentDeterminate
      ⟨twoParamMittagLefflerMeasure α γ,
        isProbabilityMeasure_twoParamMittagLefflerMeasure hα0 hα1 hγ⟩ := by
  have heq : (⟨twoParamMittagLefflerMeasure α γ,
      isProbabilityMeasure_twoParamMittagLefflerMeasure hα0 hα1 hγ⟩ : ProbabilityMeasure ℝ) =
      ⟨threeParamMittagLefflerMeasure α (γ * α) γ,
        isProbabilityMeasure_threeParamMittagLefflerMeasure hα0 hα1.le hγ le_rfl⟩ :=
    Subtype.ext (threeParamMittagLefflerMeasure_eq_twoParam hα0 hα1 hγ).symm
  rw [heq]
  exact isMomentDeterminate_threeParamMittagLefflerMeasure hα0 hα1.le hγ le_rfl

/-! ### Non-Vacuity and Boundary Sharpness Witnesses -/

/-- Non-vacuity witness for `threeParamMittagLefflerMeasure` at the genuine interior parameters
$\alpha = 1 / 2$, $\beta = 1$, $\gamma = 1$ (where $0 < \alpha < 1$, $\gamma > 0$, and
$\beta > \gamma \alpha$), certifying probability normalization, almost-sure nonnegativity, exact
first and second moments ($2 / \sqrt{\pi}$ and $2$), and Carleman moment determinacy. -/
theorem exists_threeParamMittagLefflerMeasure_witness :
    ∃ (α β γ : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : 0 < γ) (hγαβ : γ * α ≤ β),
      0 < α ∧ α < 1 ∧ γ * α < β ∧
        IsProbabilityMeasure (threeParamMittagLefflerMeasure α β γ) ∧
        (∀ᵐ x ∂threeParamMittagLefflerMeasure α β γ, 0 ≤ x) ∧
        ∫ x : ℝ, x ∂threeParamMittagLefflerMeasure α β γ = 2 / √π ∧
        ∫ x : ℝ, x ^ 2 ∂threeParamMittagLefflerMeasure α β γ = 2 ∧
        IsMomentDeterminate ⟨threeParamMittagLefflerMeasure α β γ,
          isProbabilityMeasure_threeParamMittagLefflerMeasure hα0 hα1 hγ hγαβ⟩ := by
  refine ⟨1 / 2, 1, 1, by norm_num, by norm_num, one_pos, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · exact isProbabilityMeasure_threeParamMittagLefflerMeasure
      (by norm_num) (by norm_num) one_pos (by norm_num)
  · exact ae_nonneg_threeParamMittagLefflerMeasure (1 / 2) 1 1
  · rw [integral_id_threeParamMittagLefflerMeasure
      (by norm_num) (by norm_num) one_pos (by norm_num)]
    have h12 : Real.Gamma ((1 : ℝ) + 1 / 2) = (1 / 2 : ℝ) * √π := by
      rw [add_comm, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_one, Real.Gamma_two, h12]
    field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]
  · rw [integral_pow_threeParamMittagLefflerMeasure
      (by norm_num) (by norm_num) one_pos (by norm_num) 2]
    have h3 : Real.Gamma ((1 : ℝ) + (2 : ℕ)) = 2 := by
      rw [Nat.cast_ofNat, show (1 : ℝ) + 2 = 2 + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_two]
      norm_num
    have h2 : Real.Gamma ((1 : ℝ) + ((2 : ℕ) : ℝ) * (1 / 2)) = 1 := by
      norm_num
    rw [Real.Gamma_one, h3, h2]
    norm_num
  · exact isMomentDeterminate_threeParamMittagLefflerMeasure
      (by norm_num) (by norm_num) one_pos (by norm_num)

/-- Boundary sharpness witness: at $\alpha = 0$ (outside $0 < \alpha \le 1$),
`threeParamMittagLefflerMeasure 0 1 1` is the zero measure and not a probability measure. -/
theorem not_isProbabilityMeasure_threeParamMittagLefflerMeasure_zero_alpha :
    ¬ IsProbabilityMeasure (threeParamMittagLefflerMeasure 0 1 1) := by
  simp

/-- Boundary sharpness witness: when $\beta < \gamma \alpha$ (such as $\alpha = 1 / 2$,
$\beta = 1 / 4$, $\gamma = 1$), `threeParamMittagLefflerMeasure` is not a probability measure. -/
theorem not_isProbabilityMeasure_threeParamMittagLefflerMeasure_lt_prod :
    ¬ IsProbabilityMeasure (threeParamMittagLefflerMeasure (1 / 2) (1 / 4) 1) := by
  simp; norm_num

end ProbabilityTheory
