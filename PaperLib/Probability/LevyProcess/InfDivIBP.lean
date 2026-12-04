module

public import PaperLib.Probability.LevyProcess.RealCumulantDeriv

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.Probability.Distributions.CompoundPoisson.Moments
import TauCeti.Probability.Distributions.CompoundPoisson.Transforms
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Integration by Parts for 1D Infinitely Divisible Distributions

Establishes the integration-by-parts identity for 1D infinitely divisible distributions relative to
the canonical `RealLevyTriplet` and indicator truncation $\mathbf{1}_{[-1, 1]}$
(Carmona–Guerra–Hu–Méjane 2006), together with non-vacuity and boundary sharpness witnesses:

1. **First-moment transfer and compound Poisson / Gaussian–compound-Poisson IBP**:
   `integrable_abs_levyMeasure_restrict_of_integrable_id` transfers `Integrable (fun x ↦ x) ν` to
   $\int_{\{|u| \ge 1\}} |u|\,\mathrm{d}\pi(u) < \infty$, and
   `integral_mul_compoundPoissonSemigroup` proves exact integration by parts for finite-activity
   compound Poisson laws.
2. **General infinitely divisible IBP (`integral_mul_eq_realLevyIBP`)**: approximates $\nu$ by
   $(\gamma_{\varepsilon} + \sigma B_1 + P_1^{\pi_\varepsilon}) * \rho_\varepsilon$ with
   $\varepsilon_n = 1/(n+1)$, passes to the limit using the spectral $L^2$ small-jump bound
   $\int r^2\,\mathrm{d}\rho_\varepsilon(r) \le \int_{|u| < \varepsilon} u^2\,\mathrm{d}\pi(u)$
   via Fatou's lemma and `Real.sinc`, and dominated convergence on the Lévy integral.
3. **Non-vacuity and sharpness witnesses**: `witness_gaussianReal_realLevyTriplet`,
   `witness_compoundPoisson_dirac_realLevyTriplet`, and `witness_sharp_expMoment_boundary`.

All results hold under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.integrable_abs_levyMeasure_restrict_of_integrable_id`.
* `ProbabilityTheory.integral_mul_compoundPoissonSemigroup`.
* `ProbabilityTheory.integral_mul_eq_realLevyIBP`.
* `ProbabilityTheory.witness_gaussianReal_realLevyTriplet`,
  `ProbabilityTheory.witness_compoundPoisson_dirac_realLevyTriplet`,
  `ProbabilityTheory.witness_sharp_expMoment_boundary`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

section Helpers

private lemma integrable_shift_bound {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hf : Measurable f) {M : ℝ} (hf_bd : ∀ x, |f x| ≤ M) (u : ℝ) :
    Integrable (fun x ↦ f (x + u)) μ :=
  Integrable.of_bound (hf.comp (measurable_id.add_const u)).aestronglyMeasurable M
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hf_bd _)

private lemma abs_integral_shift_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf : Measurable f) {M : ℝ} (hf_bd : ∀ x, |f x| ≤ M) (u : ℝ) :
    |∫ x, f (x + u) ∂μ| ≤ M := by
  rw [← Real.norm_eq_abs]
  calc ‖∫ x, f (x + u) ∂μ‖ ≤ ∫ x, ‖f (x + u)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _, M ∂μ := integral_mono (integrable_shift_bound hf hf_bd u).norm
        (integrable_const M) (fun x ↦ by rw [Real.norm_eq_abs]; exact hf_bd _)
    _ = M := by simp

private lemma integrable_mul_of_integrable_id_of_bound {μ : Measure ℝ} (hid : Integrable id μ)
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f μ) {M₀ : ℝ} (hf_bd : ∀ x, |f x| ≤ M₀) :
    Integrable (fun x ↦ x * f x) μ :=
  (hid.norm.const_mul M₀).mono' (aestronglyMeasurable_id.mul hf_meas) (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M₀]
    exact mul_le_mul_of_nonneg_left (hf_bd x) (abs_nonneg x))

private lemma hasDerivAt_integral_shift {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) {M₀ M₁ : ℝ} (hf_bd : ∀ x, |f x| ≤ M₀)
    (hf'_bd : ∀ x, |deriv f x| ≤ M₁) (z : ℝ) :
    HasDerivAt (fun w : ℝ ↦ ∫ r, f (w + r) ∂μ) (∫ r, deriv f (z + r) ∂μ) z :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := fun w r ↦ f (w + r))
    (F' := fun w r ↦ deriv f (w + r)) (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun w ↦
      (hf.continuous.measurable.comp (measurable_const_add w)).aestronglyMeasurable)
    (Integrable.of_bound
      (hf.continuous.measurable.comp (measurable_const_add z)).aestronglyMeasurable
      M₀ (ae_of_all _ fun r ↦ by rw [Real.norm_eq_abs]; exact hf_bd _))
    ((measurable_deriv f).comp (measurable_const_add z)).aestronglyMeasurable
    (ae_of_all _ fun r w _ ↦ by rw [Real.norm_eq_abs]; exact hf'_bd _)
    (integrable_const M₁) (ae_of_all _ fun r w _ ↦ by
      simpa [Function.comp_def] using
        (hf (w + r)).hasDerivAt.comp w ((hasDerivAt_id w).add_const r))).2

private lemma integrable_cexp_sub_one_of_isFiniteMeasure (π : Measure ℝ) [IsFiniteMeasure π]
    (t : ℝ) : Integrable (fun u : ℝ ↦ Complex.exp ((u * t : ℝ) * Complex.I) - 1) π :=
  Integrable.of_bound (by fun_prop) 2 (ae_of_all _ fun u ↦ by
    calc ‖Complex.exp ((u * t : ℝ) * Complex.I) - 1‖
        ≤ ‖Complex.exp ((u * t : ℝ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; ring)

private lemma integrable_indicator_mul_of_isFiniteMeasure (π : Measure ℝ) [IsFiniteMeasure π]
    (t : ℝ) : Integrable (fun u : ℝ ↦ (Set.Icc (-1 : ℝ) 1).indicator (fun u ↦ u * t) u) π :=
  Integrable.of_bound
    ((measurable_id.mul_const t).indicator isClosed_Icc.measurableSet).aestronglyMeasurable
    |t| (ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs]
      by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
      · rw [Set.indicator_of_mem hu, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg t) (abs_le.mpr hu)
      · rw [Set.indicator_of_notMem hu, abs_zero]; exact abs_nonneg t)

private lemma integrable_id_conv {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable id μ) (hν : Integrable id ν) :
    Integrable id (μ ∗ ν) := by
  rw [Measure.conv, integrable_map_measure measurable_id.aestronglyMeasurable
    measurable_add.aemeasurable]
  exact (measurePreserving_fst.integrable_comp_of_integrable hμ).add
    (measurePreserving_snd.integrable_comp_of_integrable hν)

end Helpers

/-! ### First-moment transfer and compound Poisson integration by parts -/

section InfDivIBP

/-- **First-moment transfer to the Lévy measure**: if an infinitely divisible law $\nu$ on
$\mathbb{R}$ has a finite first moment, then $\int_{\{|u| \ge 1\}} |u|\,\mathrm{d}\pi(u) < \infty$.
-/
theorem integrable_abs_levyMeasure_restrict_of_integrable_id {ν : Measure ℝ}
    (hν : IsInfinitelyDivisible ν) (hid : Integrable (fun x : ℝ ↦ x) ν) :
    Integrable (fun u : ℝ ↦ |u|)
      ((RealLevyTriplet.ofInfinitelyDivisible hν).levyMeasure.restrict {u : ℝ | 1 ≤ |u|}) := by
  refine ⟨continuous_abs.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hlt : ∫⁻ u in {u : ℝ | 1 ≤ |u|}, ENNReal.ofReal |u|
      ∂(RealLevyTriplet.ofInfinitelyDivisible hν).levyMeasure < ⊤ := by
    refine lintegral_levyMeasure_restrict_lt_top_of_conv hν (by fun_prop) ?_ fun M hM ↦ ?_
    · have hf := hid.2; rw [HasFiniteIntegral] at hf
      simpa only [Real.eNorm_eq_ofReal_abs] using hf
    · refine ⟨1, ENNReal.ofReal M, by simp, ENNReal.ofReal_ne_top, fun x y hy ↦ ?_⟩
      rw [one_mul, ← ENNReal.ofReal_add (abs_nonneg _) hM]
      refine ENNReal.ofReal_le_ofReal ?_
      have htri : |x| ≤ |x + y| + |-y| := by
        simpa [add_neg_cancel_right] using abs_add_le (x + y) (-y)
      rw [abs_neg] at htri
      linarith [abs_le.mp hy]
  simpa only [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs, abs_abs] using hlt

private lemma integrable_id_restrict_norm_ge {π : Measure ℝ} (hπ : IsLevyMeasure π)
    (habs : Integrable (fun u : ℝ ↦ |u|) (π.restrict {u : ℝ | 1 ≤ |u|})) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun u : ℝ ↦ u) (π.restrict {u : ℝ | ε ≤ |u|}) := by
  set S₁ : Set ℝ := {u : ℝ | 1 ≤ |u|}
  set Sε : Set ℝ := {u : ℝ | ε ≤ |u|}
  have hS₁ : MeasurableSet S₁ := measurableSet_le measurable_const continuous_abs.measurable
  have hSε : MeasurableSet Sε := measurableSet_le measurable_const continuous_abs.measurable
  have hfin : IsFiniteMeasure (π.restrict Sε) := hπ.isFiniteMeasure_restrict_norm_ge hε
  rw [← Measure.restrict_add_restrict_compl hS₁ (μ := π.restrict Sε)]
  refine Integrable.add_measure ?_ ?_
  · refine (habs.mono_measure ?_).mono' measurable_id.aestronglyMeasurable
      (ae_of_all _ fun u ↦ by simp)
    rw [Measure.restrict_restrict hS₁, Set.inter_comm, ← Measure.restrict_restrict hSε]
    exact Measure.restrict_le_self
  · refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem hS₁.compl] with u hu
    rw [Real.norm_eq_abs]; exact (not_le.mp hu).le

private lemma integrable_id_compoundPoissonSemigroup (πf : Measure ℝ) [IsFiniteMeasure πf]
    (hπf : Integrable (fun u : ℝ ↦ u) πf) :
    Integrable id (compoundPoissonSemigroup πf 1) := by
  by_cases hπ0 : πf Set.univ = 0
  · rw [Measure.measure_univ_eq_zero.mp hπ0, compoundPoissonSemigroup_zero_measure]
    exact integrable_dirac' stronglyMeasurable_id (by simp)
  · have hq_id : Integrable id (ProbabilityTheory.cond πf Set.univ) := by
      change Integrable id ((πf Set.univ)⁻¹ • πf.restrict Set.univ)
      rw [Measure.restrict_univ]; exact hπf.smul_measure (ENNReal.inv_ne_top.mpr hπ0)
    have hq_prob : IsProbabilityMeasure (ProbabilityTheory.cond πf Set.univ) :=
      cond_isProbabilityMeasure hπ0
    rw [compoundPoissonSemigroup_def, mul_one]
    exact TauCeti.Probability.integrable_id_compoundPoissonMeasure hq_id _

/-- **Compound Poisson integration by parts**: for any finite measure $\pi_f$ on $\mathbb{R}$ with
finite first moment and any bounded measurable function $f : \mathbb{R} \to \mathbb{R}$,
$$\int_{\mathbb{R}} y f(y)\,\mathrm{d}P_1^{\pi_f}(y)
  = \int_{\mathbb{R}} \Bigl(\int_{\mathbb{R}} f(y + u)\,\mathrm{d}P_1^{\pi_f}(y)\Bigr)
    u\,\mathrm{d}\pi_f(u).$$ -/
theorem integral_mul_compoundPoissonSemigroup (πf : Measure ℝ) [IsFiniteMeasure πf]
    (hπf : Integrable (fun u : ℝ ↦ u) πf) {f : ℝ → ℝ} (hf : Measurable f) {M₀ : ℝ}
    (hf_bd : ∀ y, |f y| ≤ M₀) :
    ∫ y, y * f y ∂(compoundPoissonSemigroup πf 1) =
      ∫ u, (∫ y, f (y + u) ∂(compoundPoissonSemigroup πf 1)) * u ∂πf := by
  have hM₀ : 0 ≤ M₀ := (abs_nonneg (f 0)).trans (hf_bd 0)
  by_cases hπ0 : πf Set.univ = 0
  · rw [Measure.measure_univ_eq_zero.mp hπ0, compoundPoissonSemigroup_zero_measure,
      integral_zero_measure, integral_dirac' _ 0]
    · simp
    · exact (measurable_id.mul hf).stronglyMeasurable
  set r : ℝ := πf.real Set.univ
  have hr_pos : 0 < r := ENNReal.toReal_pos hπ0 (measure_ne_top _ _)
  set q : Measure ℝ := ProbabilityTheory.cond πf Set.univ
  have hq_prob : IsProbabilityMeasure q := cond_isProbabilityMeasure hπ0
  have hq_id : Integrable id q := by
    change Integrable id ((πf Set.univ)⁻¹ • πf.restrict Set.univ)
    rw [Measure.restrict_univ]; exact hπf.smul_measure (ENNReal.inv_ne_top.mpr hπ0)
  have hint_lhs := integrable_mul_of_integrable_id_of_bound
    (integrable_id_compoundPoissonSemigroup πf hπf) hf.aestronglyMeasurable hf_bd
  have hpow_step : ∀ k : ℕ, ∫ y, y * f y ∂(q.convolutionPower (k + 1)) =
      ((k : ℝ) + 1) * ∫ u, (∫ y, f (y + u) ∂(q.convolutionPower k)) * u ∂q := fun k ↦ by
    have hlaw := q.hasLaw_sum_pi_convolutionPower (k + 1)
    have hpow_mul := integrable_mul_of_integrable_id_of_bound
      (q.integrable_id_convolutionPower hq_id (k + 1)) hf.aestronglyMeasurable hf_bd
    rw [← hlaw.integral_comp (f := fun y : ℝ ↦ y * f y) hpow_mul.aestronglyMeasurable]
    simp only [Function.comp_apply, Finset.sum_mul]
    have hi_int : ∀ i : Fin (k + 1),
        Integrable (fun z : Fin (k + 1) → ℝ ↦ z i * f (∑ j, z j)) (Measure.pi fun _ ↦ q) :=
      fun i ↦ ((integrable_eval (i := i) (μ := fun _ ↦ q) hq_id).norm.const_mul M₀).mono'
        ((measurable_pi_apply i).mul (hf.comp (Finset.measurable_fun_sum _ fun j _ ↦
          measurable_pi_apply j))).aestronglyMeasurable (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M₀]
          exact mul_le_mul_of_nonneg_left (hf_bd _) (abs_nonneg _))
    rw [integral_finsetSum Finset.univ fun i _ ↦ hi_int i]
    have hterm : ∀ i : Fin (k + 1),
        ∫ z : Fin (k + 1) → ℝ, z i * f (∑ j, z j) ∂(Measure.pi fun _ ↦ q) =
          ∫ u, (∫ y, f (y + u) ∂(q.convolutionPower k)) * u ∂q := fun i ↦ by
      have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ q) i).symm
      rw [← hmp.integral_comp']
      have heq_fn : (fun p : ℝ × (Fin k → ℝ) ↦
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i).symm p i *
            f (∑ j, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i).symm p j)) =
          fun p : ℝ × (Fin k → ℝ) ↦ p.1 * f (p.1 + ∑ j : Fin k, p.2 j) := by
        ext p; simp
      rw [heq_fn]
      have hprod_int : Integrable (fun p : ℝ × (Fin k → ℝ) ↦ p.1 * f (p.1 + ∑ j : Fin k, p.2 j))
          (q.prod (Measure.pi fun _ ↦ q)) := by
        have hcomp : Integrable (fun z : Fin (k + 1) → ℝ ↦ z i * f (∑ j, z j))
            ((q.prod (Measure.pi fun _ ↦ q)).map
              (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i).symm) := by
          rw [hmp.map_eq]; exact hi_int i
        exact ((integrable_map_measure (by fun_prop) hmp.measurable.aemeasurable).mp hcomp).congr
          (ae_of_all _ fun p ↦ congrFun heq_fn p)
      rw [integral_prod _ hprod_int]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      have hlaw_k := q.hasLaw_sum_pi_convolutionPower k
      have hpi_k : ∫ w : Fin k → ℝ, f (u + ∑ j : Fin k, w j) ∂(Measure.pi fun _ ↦ q) =
          ∫ y, f (y + u) ∂(q.convolutionPower k) := by
        rw [← hlaw_k.integral_comp (f := fun y : ℝ ↦ f (y + u))
          (integrable_shift_bound hf hf_bd u).aestronglyMeasurable]
        exact integral_congr_ae (ae_of_all _ fun w ↦ by simp [add_comm u])
      simp_rw [mul_comm u _, integral_mul_const, hpi_k]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
  rw [compoundPoissonSemigroup_eq_sum] at hint_lhs
  have hsumm_lhs := (hasSum_integral_measure hint_lhs).summable
  have hsum_lhs : ∫ y, y * f y ∂(compoundPoissonSemigroup πf 1) =
      ∑' n : ℕ, (Real.exp (-r) * r ^ n / (n.factorial : ℝ)) *
        ∫ y, y * f y ∂(q.convolutionPower n) := by
    rw [compoundPoissonSemigroup_eq_sum, integral_sum_measure hint_lhs]
    refine tsum_congr fun n ↦ ?_
    change ∫ x, x * f x ∂(ENNReal.ofReal (Real.exp (-(r * 1)) * (r * 1) ^ n / (n.factorial : ℝ)) •
      q.convolutionPower n) = _
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_one]
  have hsumm_lhs' : Summable fun n : ℕ ↦ (Real.exp (-r) * r ^ n / (n.factorial : ℝ)) *
      ∫ y, y * f y ∂(q.convolutionPower n) := by
    refine hsumm_lhs.congr fun n ↦ ?_
    change ∫ x, x * f x ∂(ENNReal.ofReal (Real.exp (-(r * 1)) * (r * 1) ^ n / (n.factorial : ℝ)) •
      q.convolutionPower n) = _
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_one]
  rw [hsum_lhs, hsumm_lhs'.tsum_eq_zero_add]
  have hzero : (Real.exp (-r) * r ^ 0 / ((0 : ℕ).factorial : ℝ)) *
      ∫ y, y * f y ∂(q.convolutionPower 0) = 0 := by
    rw [Measure.convolutionPower_zero, integral_dirac' _ 0]
    · simp
    · exact (measurable_id.mul hf).stronglyMeasurable
  rw [hzero, zero_add]
  set G : ℕ → ℝ → ℝ := fun k u ↦
    (Real.exp (-r) * r ^ k / (k.factorial : ℝ)) * (∫ y, f (y + u) ∂(q.convolutionPower k)) * u
  have hG_meas : ∀ k : ℕ, Measurable (fun u : ℝ ↦ ∫ y, f (y + u) ∂(q.convolutionPower k)) :=
    fun k ↦ (hf.comp (measurable_snd.add measurable_fst)).stronglyMeasurable.integral_prod_right'
      (ν := q.convolutionPower k) |>.measurable
  have hG_int : ∀ k : ℕ, Integrable (G k) q := fun k ↦
    ((hq_id.norm.const_mul ((Real.exp (-r) * r ^ k / (k.factorial : ℝ)) * M₀)).mono'
      (((hG_meas k).const_mul _).mul measurable_id).aestronglyMeasurable
      (ae_of_all _ fun u ↦ by
        have hcoef : 0 ≤ Real.exp (-r) * r ^ k / (k.factorial : ℝ) :=
          div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hr_pos.le k)) (Nat.cast_nonneg _)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hcoef, Real.norm_eq_abs, mul_assoc]
        change (Real.exp (-r) * r ^ k / (k.factorial : ℝ)) *
            (|∫ y, f (y + u) ∂q.convolutionPower k| * |u|) ≤
          (Real.exp (-r) * r ^ k / (k.factorial : ℝ)) * M₀ * |u|
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (abs_integral_shift_le hf hf_bd u) (abs_nonneg u)) hcoef))
  have hG_sum_norm : Summable (fun k : ℕ ↦ ∫ u, ‖G k u‖ ∂q) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) ((Real.summable_pow_div_factorial r).mul_left
        (Real.exp (-r) * (M₀ * ∫ u, |u| ∂q)))
    calc ∫ u, ‖G k u‖ ∂q
        ≤ ∫ u, ((Real.exp (-r) * r ^ k / (k.factorial : ℝ)) * M₀) * |u| ∂q := by
          refine integral_mono (hG_int k).norm (hq_id.norm.const_mul _) fun u ↦ ?_
          have hcoef : 0 ≤ Real.exp (-r) * r ^ k / (k.factorial : ℝ) :=
            div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hr_pos.le k))
              (Nat.cast_nonneg _)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hcoef, mul_assoc]
          have hbd := abs_integral_shift_le (μ := q.convolutionPower k) hf hf_bd u
          calc (Real.exp (-r) * r ^ k / (k.factorial : ℝ)) *
                (|∫ y, f (y + u) ∂q.convolutionPower k| * |u|)
              ≤ (Real.exp (-r) * r ^ k / (k.factorial : ℝ)) * (M₀ * |u|) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbd (abs_nonneg u)) hcoef
            _ = _ := by ring
      _ = (Real.exp (-r) * (M₀ * ∫ u, |u| ∂q)) * (r ^ k / (k.factorial : ℝ)) := by
          rw [integral_const_mul]; ring
  have hshift_eq : (∑' k : ℕ, (Real.exp (-r) * r ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        ∫ y, y * f y ∂(q.convolutionPower (k + 1))) = r * ∑' k : ℕ, ∫ u, G k u ∂q := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [hpow_step k]
    simp only [← integral_const_mul]
    have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hne : (k : ℝ) + 1 ≠ 0 := by positivity
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only [G]; rw [hfac, pow_succ]; field_simp [hne]
  have hswap := (integral_tsum_of_summable_integral_norm hG_int hG_sum_norm).symm
  rw [hshift_eq, ← hswap, ← integral_const_mul]
  have htsum_pt : ∀ u : ℝ, r * ∑' k : ℕ, G k u =
      r * ((∫ y, f (y + u) ∂(compoundPoissonSemigroup πf 1)) * u) := fun u ↦ by
    have hcp_int := integral_compoundPoissonSemigroup_eq_tsum πf 1
      (hf.comp (measurable_id.add_const u)) (fun y ↦ hf_bd (y + u))
    have hcp_int' : ∫ x, f (x + u) ∂compoundPoissonSemigroup πf 1 =
        Real.exp (-r) * ∑' n : ℕ, (r ^ n / (n.factorial : ℝ)) *
          ∫ y, f (y + u) ∂(q.convolutionPower n) := by
      simpa [r, q, mul_one, Function.comp_def] using hcp_int
    rw [hcp_int', ← tsum_mul_left, ← tsum_mul_left]
    have hmul_u : (∑' n : ℕ, Real.exp (-r) * (r ^ n / (n.factorial : ℝ) *
        ∫ y, f (y + u) ∂q.convolutionPower n)) * u =
        ∑' n : ℕ, (Real.exp (-r) * (r ^ n / (n.factorial : ℝ) *
          ∫ y, f (y + u) ∂q.convolutionPower n)) * u := (tsum_mul_right).symm
    rw [hmul_u, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    dsimp only [G]; ring
  simp_rw [htsum_pt]
  have hπ_smul : πf = (πf Set.univ) • q := by
    simp only [q, ProbabilityTheory.cond, Measure.restrict_univ, smul_smul,
      ENNReal.mul_inv_cancel hπ0 (measure_ne_top _ _), one_smul]
  conv_rhs => rw [hπ_smul]
  rw [integral_smul_measure, ← hπ_smul, integral_const_mul]
  simp [r, measureReal_def]

private lemma integral_mul_gaussian_conv_compoundPoisson (b : ℝ) (v : ℝ≥0) (πf : Measure ℝ)
    [IsFiniteMeasure πf] (hπf : Integrable (fun u : ℝ ↦ u) πf) {g : ℝ → ℝ}
    (hg : Differentiable ℝ g) {M₀ M₁ : ℝ} (hg_bd : ∀ x, |g x| ≤ M₀)
    (hg'_bd : ∀ x, |deriv g x| ≤ M₁) :
    let μ := gaussianReal b v ∗ compoundPoissonSemigroup πf 1
    ∫ z, z * g z ∂μ = b * (∫ z, g z ∂μ) + (v : ℝ) * (∫ z, deriv g z ∂μ) +
        ∫ u, (∫ z, g (z + u) ∂μ) * u ∂πf := by
  intro μ
  have hM₀ : 0 ≤ M₀ := (abs_nonneg (g 0)).trans (hg_bd 0)
  set γ : Measure ℝ := gaussianReal b v
  set κ : Measure ℝ := compoundPoissonSemigroup πf 1
  have hγ_id : Integrable id γ := (memLp_id_gaussianReal 1).integrable le_rfl
  have hκ_id : Integrable id κ := integrable_id_compoundPoissonSemigroup πf hπf
  have hμ_mul := integrable_mul_of_integrable_id_of_bound (integrable_id_conv hγ_id hκ_id)
    hg.continuous.aestronglyMeasurable hg_bd
  have hprod_right : Integrable (fun p : ℝ × ℝ ↦ p.2 * g (p.1 + p.2)) (γ.prod κ) :=
    ((measurePreserving_snd.integrable_comp_of_integrable hκ_id).norm.const_mul M₀).mono'
      ((measurable_snd.mul (hg.continuous.measurable.comp measurable_add)).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M₀]
        exact mul_le_mul_of_nonneg_left (hg_bd _) (abs_nonneg _))
  have hlhs_split : ∫ z, z * g z ∂μ =
      (∫ x, x * (∫ y, g (x + y) ∂κ) ∂γ) + ∫ x, (∫ y, y * g (x + y) ∂κ) ∂γ := by
    rw [show μ = γ ∗ κ from rfl, integral_conv hμ_mul]
    simp_rw [add_mul]
    have hsplit_y : ∀ x : ℝ, ∫ y, (x * g (x + y) + y * g (x + y)) ∂κ =
        x * (∫ y, g (x + y) ∂κ) + ∫ y, y * g (x + y) ∂κ := fun x ↦ by
      have hx1 : Integrable (fun y ↦ x * g (x + y)) κ :=
        (Integrable.of_bound
          (hg.continuous.measurable.comp (measurable_const_add x)).aestronglyMeasurable M₀
          (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hg_bd _)).const_mul x
      have hx2 : Integrable (fun y ↦ y * g (x + y)) κ :=
        integrable_mul_of_integrable_id_of_bound hκ_id
          (hg.continuous.measurable.comp (measurable_const_add x)).aestronglyMeasurable
          (fun y ↦ hg_bd (x + y))
      rw [integral_add hx1 hx2, integral_const_mul]
    simp_rw [hsplit_y]
    have hint1 : Integrable (fun x ↦ x * ∫ y, g (x + y) ∂κ) γ := by
      have hm : Measurable (fun x : ℝ ↦ ∫ y, g (x + y) ∂κ) :=
        (hg.continuous.measurable.comp measurable_add).stronglyMeasurable.integral_prod_right'
          |>.measurable
      refine (hγ_id.norm.const_mul M₀).mono' (measurable_id.mul hm).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M₀]
          have hbd : |∫ y, g (x + y) ∂κ| ≤ M₀ := by
            simpa only [add_comm x] using abs_integral_shift_le hg.continuous.measurable hg_bd x
          exact mul_le_mul_of_nonneg_left hbd (abs_nonneg x))
    exact integral_add hint1 hprod_right.integral_prod_left
  set G : ℝ → ℝ := fun x ↦ ∫ y, g (x + y) ∂κ
  have hG_deriv : ∀ x : ℝ, HasDerivAt G (∫ y, deriv g (x + y) ∂κ) x :=
    hasDerivAt_integral_shift (μ := κ) hg hg_bd hg'_bd
  have hG_diff : Differentiable ℝ G := fun x ↦ (hG_deriv x).differentiableAt
  have hG_bd : ∀ x, |G x| ≤ M₀ := fun x ↦ by
    have hbd := abs_integral_shift_le (μ := κ) hg.continuous.measurable hg_bd x
    simpa [G, add_comm x] using hbd
  have hG_xmul : Integrable (fun x ↦ (x - b) * G x) γ :=
    ((hγ_id.sub (integrable_const b)).norm.const_mul M₀).mono'
      ((measurable_id.sub_const b).mul hG_diff.continuous.measurable).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M₀]
        exact mul_le_mul_of_nonneg_left (hG_bd x) (abs_nonneg _))
  have hG_dint : Integrable (deriv G) γ :=
    Integrable.of_bound (measurable_deriv G).aestronglyMeasurable M₁ (ae_of_all _ fun x ↦ by
      rw [(hG_deriv x).deriv, Real.norm_eq_abs]
      have hbd := abs_integral_shift_le (μ := κ) (measurable_deriv g) hg'_bd x
      simpa [add_comm x] using hbd)
  have hterm1 : ∫ x, x * G x ∂γ = b * (∫ z, g z ∂μ) + (v : ℝ) * (∫ z, deriv g z ∂μ) := by
    have hibp := TauCeti.Probability.integral_sub_mul_eq_mul_integral_deriv_gaussianReal
      b v G hG_diff hG_xmul hG_dint
    have hxG : ∫ x, x * G x ∂γ = b * (∫ x, G x ∂γ) + ∫ x, (x - b) * G x ∂γ := by
      have hG_int : Integrable (fun x ↦ b * G x) γ :=
        (Integrable.of_bound hG_diff.continuous.aestronglyMeasurable M₀
          (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hG_bd x)).const_mul b
      rw [← integral_const_mul b G, ← integral_add hG_int hG_xmul]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    have hμ_g : Integrable g μ := Integrable.of_bound hg.continuous.aestronglyMeasurable M₀
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hg_bd x)
    have hμ_dg : Integrable (deriv g) μ := Integrable.of_bound
      (measurable_deriv g).aestronglyMeasurable M₁
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hg'_bd x)
    rw [hxG, hibp, show ∫ x, G x ∂γ = ∫ z, g z ∂μ from (integral_conv hμ_g).symm,
      show ∫ x, deriv G x ∂γ = ∫ z, deriv g z ∂μ from by
        simp_rw [fun x ↦ (hG_deriv x).deriv]; exact (integral_conv hμ_dg).symm]
  have hterm2 : ∫ x, (∫ y, y * g (x + y) ∂κ) ∂γ = ∫ u, (∫ z, g (z + u) ∂μ) * u ∂πf := by
    have hcp : ∀ x : ℝ, ∫ y, y * g (x + y) ∂κ = ∫ u, (∫ y, g (x + y + u) ∂κ) * u ∂πf := fun x ↦ by
      simpa [Function.comp_def, add_assoc] using integral_mul_compoundPoissonSemigroup πf hπf
        (hg.continuous.measurable.comp (measurable_const_add x)) (fun y ↦ hg_bd (x + y))
    simp_rw [hcp]
    have hmeas_int : Measurable fun p : ℝ × ℝ ↦ (∫ y, g (p.1 + y + p.2) ∂κ) * p.2 := by
      have hm1 : Measurable fun p : ℝ × ℝ ↦ ∫ y, g (p.1 + y + p.2) ∂κ :=
        ((hg.continuous.measurable.comp
          ((measurable_fst.fst.add measurable_snd).add measurable_fst.snd)).stronglyMeasurable
          |>.integral_prod_right' (ν := κ)).measurable
      exact hm1.mul measurable_snd
    have hprod_swap : Integrable (fun p : ℝ × ℝ ↦ (∫ y, g (p.1 + y + p.2) ∂κ) * p.2)
        (γ.prod πf) := by
      have hbd_prod : Integrable (fun p : ℝ × ℝ ↦ M₀ * |p.2|) (γ.prod πf) :=
        ⟨by fun_prop, by
          rw [HasFiniteIntegral, lintegral_prod _ (by fun_prop)]
          simp_rw [Real.eNorm_eq_ofReal (mul_nonneg hM₀ (abs_nonneg _))]
          rw [lintegral_const, measure_univ, mul_one]
          have hf2 := (hπf.norm.const_mul M₀).2
          rw [HasFiniteIntegral] at hf2
          simpa [Real.eNorm_eq_ofReal (mul_nonneg hM₀ (abs_nonneg _)), Real.norm_eq_abs] using hf2⟩
      refine hbd_prod.mono' hmeas_int.aestronglyMeasurable (ae_of_all _ fun ⟨x, u⟩ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hbd : |∫ y, g (x + y + u) ∂κ| ≤ M₀ := by
        have h1 := abs_integral_shift_le (μ := κ) hg.continuous.measurable hg_bd (x + u)
        simpa [add_assoc, add_comm, add_left_comm] using h1
      exact mul_le_mul_of_nonneg_right hbd (abs_nonneg u)
    rw [integral_integral_swap hprod_swap]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [integral_mul_const,
      ← integral_conv (integrable_shift_bound hg.continuous.measurable hg_bd u)]
  rw [hlhs_split, hterm1, hterm2]

private lemma secondMoment_smallJump_le {π : Measure ℝ} (hπ : IsLevyMeasure π) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let τs : RealLevyTriplet := ⟨0, 0, le_rfl, π.restrict {u : ℝ | |u| < ε}, hπ.restrict _⟩
    let ρ : Measure ℝ := realLevyMeasure τs
    IsProbabilityMeasure ρ ∧ Integrable (fun r : ℝ ↦ r ^ 2) ρ ∧
      ∫ r, r ^ 2 ∂ρ ≤ ∫ u in {u : ℝ | |u| < ε}, u ^ 2 ∂π := by
  intro τs ρ
  have _ := hε
  have hprob : IsProbabilityMeasure ρ := inferInstance
  have hchar : ∀ h : ℝ, charFun ρ h = Complex.exp (∫ u in {u : ℝ | |u| < ε},
      (Complex.exp ((u * h : ℝ) * Complex.I) - 1 - ((u * h : ℝ) : ℂ) * Complex.I) ∂π) := by
    intro h
    rw [charFun_realLevyMeasure, realLevyExponent_def]
    simp only [τs, zero_mul, Complex.ofReal_zero, zero_div, sub_zero, zero_add]
    congr 1
    refine setIntegral_congr_fun (measurableSet_lt continuous_abs.measurable measurable_const)
      fun u hu ↦ ?_
    have hu1 : u ∈ {y : ℝ | |y| ≤ (1 : ℝ)} := (Set.mem_ofPred.mp hu).le.trans hε1
    rw [realLevyKernel_def, Set.indicator_of_mem hu1, id_eq]
    congr 2; push_cast; ring
  have hcos_id : ∀ h r : ℝ, h ≠ 0 →
      2 * (1 - Real.cos (h * r)) / h ^ 2 = r ^ 2 * (Real.sinc (h * r / 2)) ^ 2 := fun h r hh ↦ by
    have hcos : 1 - Real.cos (h * r) = 2 * Real.sin (h * r / 2) ^ 2 := by
      have hc := Real.cos_two_mul' (h * r / 2)
      rw [show 2 * (h * r / 2) = h * r by ring] at hc; linarith [Real.sin_sq_add_cos_sq (h * r / 2)]
    rw [hcos]
    by_cases hr : r = 0
    · simp [hr]
    · rw [Real.sinc_of_ne_zero (div_ne_zero (mul_ne_zero hh hr) two_ne_zero)]
      field_simp
  have hcexp_re_le : ∀ w : ℂ, w.re ≤ 0 → (1 - Complex.exp w).re ≤ ‖w‖ := fun w hw ↦ by
    have hftc : ∫ t in (0 : ℝ)..1, w * Complex.exp ((t : ℂ) * w) = Complex.exp w - 1 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ Complex.exp ((t : ℂ) * w))
        (fun t _ ↦ ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w).cexp.congr_deriv
          (by simp [mul_comm]))
        ((by fun_prop : Continuous fun t : ℝ ↦ _).intervalIntegrable _ _)]
      simp
    have hnorm : ‖Complex.exp w - 1‖ ≤ ‖w‖ := by
      rw [← hftc]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := ‖w‖)
        fun t ht ↦ ?_).trans_eq (by simp)
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [norm_mul, Complex.norm_exp]
      have hre : ((t : ℂ) * w).re ≤ 0 := by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact mul_nonpos_of_nonneg_of_nonpos ht.1.le hw
      exact mul_le_of_le_one_right (norm_nonneg w) (Real.exp_le_one_iff.mpr hre)
    calc (1 - Complex.exp w).re ≤ |(1 - Complex.exp w).re| := le_abs_self _
      _ ≤ ‖1 - Complex.exp w‖ := Complex.abs_re_le_norm _
      _ = ‖Complex.exp w - 1‖ := norm_sub_rev _ _
      _ ≤ ‖w‖ := hnorm
  have hsmall_sq : IntegrableOn (fun u : ℝ ↦ u ^ 2) {u : ℝ | |u| < ε} π := by
    refine hπ.integrable_min_one_norm_sq.restrict.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem
      (measurableSet_lt continuous_abs.measurable measurable_const)] with u (hu : |u| < ε)
    rw [Real.norm_eq_abs, abs_sq, Real.norm_eq_abs,
      min_eq_right (by nlinarith [abs_nonneg u, sq_abs u, hu.le.trans hε1]), sq_abs]
  let hk : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)
  have hstep : ∀ k : ℕ, ∫ r, 2 * (1 - Real.cos (hk k * r)) / hk k ^ 2 ∂ρ ≤
      ∫ u in {u : ℝ | |u| < ε}, u ^ 2 ∂π := fun k ↦ by
    have hkne : hk k ≠ 0 := (by positivity : 0 < hk k).ne'
    have hcos_int : Integrable (fun r : ℝ ↦ Real.cos (hk k * r)) ρ :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun r ↦ by
        rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have hcexp_int : Integrable (fun r : ℝ ↦ Complex.exp ((r * hk k : ℝ) * Complex.I)) ρ :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun r ↦ by
        rw [Complex.norm_exp_ofReal_mul_I])
    have hre_cos : ∫ r, Real.cos (hk k * r) ∂ρ = (charFun ρ (hk k)).re := by
      have hcomm : (fun r : ℝ ↦ Real.cos (hk k * r)) =
          fun r : ℝ ↦ Complex.reCLM (Complex.exp ((r * hk k : ℝ) * Complex.I)) := by
        funext r; rw [Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re, mul_comm]
      rw [hcomm, Complex.reCLM.integral_comp_comm hcexp_int]; simp [charFun_apply_real, mul_comm]
    have hlhs_eq : ∫ r, 2 * (1 - Real.cos (hk k * r)) / hk k ^ 2 ∂ρ =
        2 * (1 - (charFun ρ (hk k)).re) / hk k ^ 2 := by
      simp_rw [div_eq_mul_inv, integral_mul_const, integral_const_mul]
      rw [integral_sub (integrable_const 1) hcos_int, integral_const, probReal_univ, one_smul,
        hre_cos]
    rw [hlhs_eq, hchar (hk k)]
    set w : ℂ := ∫ u in {u : ℝ | |u| < ε},
      (Complex.exp ((u * hk k : ℝ) * Complex.I) - 1 - ((u * hk k : ℝ) : ℂ) * Complex.I) ∂π
    have hw_int : Integrable (fun u : ℝ ↦
        Complex.exp ((u * hk k : ℝ) * Complex.I) - 1 - ((u * hk k : ℝ) : ℂ) * Complex.I)
        (π.restrict {u : ℝ | |u| < ε}) :=
      (hsmall_sq.const_mul (hk k ^ 2 / 2)).mono' (by fun_prop) (ae_of_all _ fun u ↦
        (norm_cexp_mul_I_sub_one_sub_le_half_sq (u * hk k)).trans_eq (by ring))
    have hw_re : w.re ≤ 0 := by
      change Complex.reCLM (∫ u in {u : ℝ | |u| < ε},
        (Complex.exp ((u * hk k : ℝ) * Complex.I) - 1 - ((u * hk k : ℝ) : ℂ) * Complex.I) ∂π) ≤ 0
      rw [← Complex.reCLM.integral_comp_comm hw_int]
      refine integral_nonpos_of_ae (ae_of_all _ fun u ↦ ?_)
      change Complex.reCLM (Complex.exp ((u * hk k : ℝ) * Complex.I) - 1 -
          ((u * hk k : ℝ) : ℂ) * Complex.I) ≤ 0
      rw [Complex.reCLM_apply, Complex.sub_re, Complex.sub_re, Complex.exp_ofReal_mul_I_re,
        Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im]
      linarith [Real.cos_le_one (u * hk k)]
    have hw_norm : ‖w‖ ≤ (hk k ^ 2 / 2) * ∫ u in {u : ℝ | |u| < ε}, u ^ 2 ∂π := by
      calc ‖w‖ ≤ ∫ u in {u : ℝ | |u| < ε},
              ‖Complex.exp ((u * hk k : ℝ) * Complex.I) - 1 -
                ((u * hk k : ℝ) : ℂ) * Complex.I‖ ∂π := norm_integral_le_integral_norm _
        _ ≤ ∫ u in {u : ℝ | |u| < ε}, (hk k ^ 2 / 2) * u ^ 2 ∂π :=
            integral_mono hw_int.norm (hsmall_sq.const_mul _) fun u ↦
              (norm_cexp_mul_I_sub_one_sub_le_half_sq (u * hk k)).trans_eq (by ring)
        _ = (hk k ^ 2 / 2) * ∫ u in {u : ℝ | |u| < ε}, u ^ 2 ∂π := integral_const_mul _ _
    have h1re : 1 - (Complex.exp w).re = (1 - Complex.exp w).re := by simp
    rw [h1re]
    calc 2 * (1 - Complex.exp w).re / hk k ^ 2
        ≤ 2 * ‖w‖ / hk k ^ 2 := by gcongr; exact hcexp_re_le w hw_re
      _ ≤ 2 * ((hk k ^ 2 / 2) * ∫ u in {u : ℝ | |u| < ε}, u ^ 2 ∂π) / hk k ^ 2 := by gcongr
      _ = ∫ u in {u : ℝ | |u| < ε}, u ^ 2 ∂π := by field_simp [hkne]
  have hliminf : ∫⁻ r, ENNReal.ofReal (r ^ 2) ∂ρ ≤
      ENNReal.ofReal (∫ u in {u : ℝ | |u| < ε}, u ^ 2 ∂π) := by
    let g : ℕ → ℝ → ℝ≥0∞ := fun k r ↦ ENNReal.ofReal (2 * (1 - Real.cos (hk k * r)) / hk k ^ 2)
    have hlim : ∀ r : ℝ, ENNReal.ofReal (r ^ 2) = liminf (fun k ↦ g k r) atTop := fun r ↦ by
      have ht_r : Tendsto (fun k : ℕ ↦ 2 * (1 - Real.cos (hk k * r)) / hk k ^ 2)
          atTop (𝓝 (r ^ 2)) := by
        rw [show (fun k : ℕ ↦ 2 * (1 - Real.cos (hk k * r)) / hk k ^ 2) =
          fun k : ℕ ↦ r ^ 2 * (Real.sinc (hk k * r / 2)) ^ 2 from
            funext fun k ↦ hcos_id (hk k) r (by positivity)]
        have hk0 : Tendsto hk atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
        have hsinc := (Real.continuous_sinc.tendsto 0).comp
          (by simpa using (hk0.mul_const r).div_const 2)
        simpa [Real.sinc_zero] using tendsto_const_nhds.mul (hsinc.pow 2)
      exact ((ENNReal.continuous_ofReal.tendsto (r ^ 2)).comp ht_r).liminf_eq.symm
    calc ∫⁻ r, ENNReal.ofReal (r ^ 2) ∂ρ
        = ∫⁻ r, liminf (fun k ↦ g k r) atTop ∂ρ := lintegral_congr hlim
      _ ≤ liminf (fun k ↦ ∫⁻ r, g k r ∂ρ) atTop := lintegral_liminf_le fun k ↦
          (ENNReal.continuous_ofReal.comp (by fun_prop)).measurable
      _ ≤ ENNReal.ofReal (∫ u in {u : ℝ | |u| < ε}, u ^ 2 ∂π) := by
          refine liminf_le_of_frequently_le' (Eventually.frequently (.of_forall fun k ↦ ?_))
          have hgk_int : Integrable (fun r : ℝ ↦ 2 * (1 - Real.cos (hk k * r)) / hk k ^ 2) ρ :=
            Integrable.of_bound (by fun_prop) (4 / hk k ^ 2) (ae_of_all _ fun r ↦ by
              rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg zero_le_two
                (sub_nonneg.mpr (Real.cos_le_one _))) (sq_nonneg _))]
              have hle : 1 - Real.cos (hk k * r) ≤ 2 := by linarith [Real.neg_one_le_cos (hk k * r)]
              exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
          dsimp only [g]
          rw [← ofReal_integral_eq_lintegral_ofReal hgk_int (ae_of_all _ fun r ↦
            div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr (Real.cos_le_one _)))
              (sq_nonneg _))]
          exact ENNReal.ofReal_le_ofReal (hstep k)
  have hsq_int : Integrable (fun r : ℝ ↦ r ^ 2) ρ := by
    refine ⟨by fun_prop, ?_⟩; rw [HasFiniteIntegral]
    simpa only [Real.eNorm_eq_ofReal (sq_nonneg _)] using hliminf.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hprob, hsq_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun _ ↦ sq_nonneg _)] at hliminf
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun u ↦ sq_nonneg u)).mp hliminf

private lemma integral_abs_le_sqrt_integral_sq {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hsq : Integrable (fun r : ℝ ↦ r ^ 2) ρ) :
    Integrable (fun r : ℝ ↦ |r|) ρ ∧ ∫ r, |r| ∂ρ ≤ Real.sqrt (∫ r, r ^ 2 ∂ρ) := by
  have habs_int : Integrable (fun r : ℝ ↦ |r|) ρ :=
    ((integrable_const (1 : ℝ)).add hsq).mono' (by fun_prop) (ae_of_all _ fun r ↦ by
      rw [Real.norm_eq_abs, abs_abs, Pi.add_apply]; nlinarith [sq_nonneg (|r| - 1), sq_abs r])
  refine ⟨habs_int, Real.le_sqrt_of_sq_le ?_⟩
  set c : ℝ := ∫ r, |r| ∂ρ
  have h0 : 0 ≤ ∫ r, (|r| - c) ^ 2 ∂ρ := integral_nonneg fun _ ↦ sq_nonneg _
  have hlin : Integrable (fun r : ℝ ↦ 2 * c * |r|) ρ := habs_int.const_mul _
  have hexp : ∫ r, (|r| - c) ^ 2 ∂ρ = (∫ r, r ^ 2 ∂ρ) - c ^ 2 := by
    have h1 : ∫ r, (|r| - c) ^ 2 ∂ρ = ∫ r, ((r ^ 2 - 2 * c * |r|) + c ^ 2) ∂ρ :=
      integral_congr_ae (ae_of_all _ fun r ↦ by
        dsimp only; rw [sub_sq, sq_abs]; ring)
    have h2 : ∫ r, ((r ^ 2 - 2 * c * |r|) + c ^ 2) ∂ρ =
        (∫ r, (r ^ 2 - 2 * c * |r|) ∂ρ) + ∫ _, c ^ 2 ∂ρ :=
      integral_add (hsq.sub hlin) (integrable_const _)
    have h3 : ∫ r, (r ^ 2 - 2 * c * |r|) ∂ρ = (∫ r, r ^ 2 ∂ρ) - ∫ r, 2 * c * |r| ∂ρ :=
      integral_sub hsq hlin
    rw [h1, h2, h3, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
    change (∫ r, r ^ 2 ∂ρ) - 2 * c * c + c ^ 2 = _; ring
  linarith

private lemma realLevy_smallJump_factorization {ν : Measure ℝ} (hν : IsInfinitelyDivisible ν)
    (hid : Integrable (fun x : ℝ ↦ x) ν) {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {M₀ M₁ : ℝ} (hf_bd : ∀ x, |f x| ≤ M₀) (hf'_bd : ∀ x, |deriv f x| ≤ M₁) (n : ℕ) :
    let τ := RealLevyTriplet.ofInfinitelyDivisible hν
    let ε := (1 : ℝ) / ((n : ℝ) + 1)
    let πn := τ.levyMeasure.restrict {u : ℝ | ε ≤ |u|}
    let bn := τ.drift - ∫ u, (Set.Icc (-1 : ℝ) 1).indicator id u ∂πn
    let σv : ℝ≥0 := ⟨τ.var, τ.var_nonneg⟩
    let μn := gaussianReal bn σv ∗ compoundPoissonSemigroup πn 1
    let τs : RealLevyTriplet :=
      ⟨0, 0, le_rfl, τ.levyMeasure.restrict {u : ℝ | |u| < ε}, τ.isLevyMeasure.restrict _⟩
    let ρn := realLevyMeasure τs
    IsProbabilityMeasure μn ∧ IsProbabilityMeasure ρn ∧ ν = μn ∗ ρn ∧
      ∫ z, z * (∫ r, f (z + r) ∂ρn) ∂μn =
        τ.drift * (∫ x, f x ∂ν) + τ.var * (∫ x, deriv f x ∂ν) +
          ∫ u in {u : ℝ | ε ≤ |u|}, ((∫ x, f (x + u) ∂ν) -
            (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ ∫ x, f x ∂ν) u) * u ∂τ.levyMeasure := by
  intro τ ε πn bn σv μn τs ρn
  have hν_prob : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hε_pos : 0 < ε := by positivity
  have hε_le1 : ε ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hπn_fin : IsFiniteMeasure πn := τ.isLevyMeasure.isFiniteMeasure_restrict_norm_ge hε_pos
  have hπn_id : Integrable (fun u : ℝ ↦ u) πn := integrable_id_restrict_norm_ge τ.isLevyMeasure
    (integrable_abs_levyMeasure_restrict_of_integrable_id hν hid) hε_pos
  have hprob_μn : IsProbabilityMeasure μn := inferInstance
  have hprob_ρn : IsProbabilityMeasure ρn := inferInstance
  have hfact : ν = μn ∗ ρn := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    rw [charFun_eq_exp_realLevyExponent hν t, charFun_conv]
    have hμ_cf : charFun μn t = Complex.exp ((bn * t : ℂ) * Complex.I -
        (((τ.var / 2) * t ^ 2 : ℝ) : ℂ) +
        ∫ u, (Complex.exp ((u * t : ℝ) * Complex.I) - 1) ∂πn) := by
      dsimp only [μn]
      rw [charFun_conv, charFun_gaussianReal, charFun_compoundPoissonSemigroup πn 1 t,
        ← Complex.exp_add]
      congr 1
      simp only [σv, NNReal.coe_one, Complex.ofReal_one, one_mul, RCLike.inner_apply, conj_trivial]
      have heq_pi : ∫ u, (Complex.exp ((t * u : ℝ) * Complex.I) - 1) ∂πn =
          ∫ u, (Complex.exp ((u * t : ℝ) * Complex.I) - 1) ∂πn :=
        integral_congr_ae (ae_of_all _ fun u ↦ by simp only [mul_comm t u])
      rw [heq_pi]
      have hsig : ((σv : ℝ) : ℂ) = (τ.var : ℂ) := rfl
      rw [hsig]; push_cast; ring
    have hρ_cf : charFun ρn t = Complex.exp (realLevyExponent τs t) := charFun_realLevyMeasure τs t
    rw [hμ_cf, hρ_cf, ← Complex.exp_add]
    congr 1
    have hIcc_eq : {y : ℝ | |y| ≤ (1 : ℝ)} = Set.Icc (-1 : ℝ) 1 := by
      ext y; exact abs_le (a := y) (b := 1)
    have h0_sub : realLevyExponent τs t =
        ∫ u in {u : ℝ | |u| < ε}, realLevyKernel t u ∂τ.levyMeasure := by
      rw [realLevyExponent_def]; simp [τs]
    rw [h0_sub, realLevyExponent_def]
    set S_big : Set ℝ := {u : ℝ | ε ≤ |u|}
    have hS_big : MeasurableSet S_big :=
      measurableSet_le measurable_const continuous_abs.measurable
    have hS_compl : {u : ℝ | |u| < ε} = S_bigᶜ := by ext u; simp [S_big]
    have hker_int := integrable_realLevyKernel τ.isLevyMeasure t
    have hkern_big : ∫ u in S_big, realLevyKernel t u ∂τ.levyMeasure =
        (∫ u, (Complex.exp ((u * t : ℝ) * Complex.I) - 1) ∂πn) -
          (((∫ u, (Set.Icc (-1 : ℝ) 1).indicator id u ∂πn) * t : ℝ) : ℂ) * Complex.I := by
      have h1 := integrable_cexp_sub_one_of_isFiniteMeasure πn t
      have h2 : Integrable (fun u : ℝ ↦
          (((Set.Icc (-1 : ℝ) 1).indicator (fun u ↦ u * t) u : ℝ) : ℂ) * Complex.I) πn :=
        (integrable_indicator_mul_of_isFiniteMeasure πn t).ofReal.mul_const Complex.I
      have hid_ind : (((∫ u, (Set.Icc (-1 : ℝ) 1).indicator id u ∂πn) * t : ℝ) : ℂ) * Complex.I =
          ∫ u, (((Set.Icc (-1 : ℝ) 1).indicator (fun u ↦ u * t) u : ℝ) : ℂ) * Complex.I ∂πn := by
        rw [show (∫ u, (Set.Icc (-1 : ℝ) 1).indicator id u ∂πn) * t =
            ∫ u, (Set.Icc (-1 : ℝ) 1).indicator (fun u ↦ u * t) u ∂πn by
          rw [← integral_mul_const]
          exact integral_congr_ae (ae_of_all _ fun u ↦ by by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1 <;>
            simp [hu])]
        rw [← integral_complex_ofReal, ← integral_mul_const]
      rw [hid_ind, ← integral_sub h1 h2]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      rw [realLevyKernel_def, hIcc_eq]
      by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hu, mul_comm t u]
    have hsplit_tau : ∫ u, realLevyKernel t u ∂τ.levyMeasure =
        (∫ u in S_big, realLevyKernel t u ∂τ.levyMeasure) +
          ∫ u in S_bigᶜ, realLevyKernel t u ∂τ.levyMeasure := by
      conv_lhs => rw [← Measure.restrict_add_restrict_compl hS_big (μ := τ.levyMeasure)]
      exact integral_add_measure hker_int.restrict hker_int.restrict
    rw [hsplit_tau, hkern_big, ← hS_compl]
    simp only [bn]; push_cast; ring
  refine ⟨hprob_μn, hprob_ρn, hfact, ?_⟩
  set F : ℝ → ℝ := fun z ↦ ∫ r, f (z + r) ∂ρn
  have hF_deriv := hasDerivAt_integral_shift (μ := ρn) hf hf_bd hf'_bd
  have hF_diff : Differentiable ℝ F := fun z ↦ (hF_deriv z).differentiableAt
  have hF_bd : ∀ z, |F z| ≤ M₀ := fun z ↦ by
    have hbd := abs_integral_shift_le (μ := ρn) hf.continuous.measurable hf_bd z
    have heq : (fun r ↦ f (r + z)) = fun r ↦ f (z + r) := funext fun r ↦ by rw [add_comm]
    change |∫ r, f (z + r) ∂ρn| ≤ M₀
    rw [← heq]; exact hbd
  have hF'_bd : ∀ z, |deriv F z| ≤ M₁ := fun z ↦ by
    rw [(hF_deriv z).deriv]
    have hbd := abs_integral_shift_le (μ := ρn) (measurable_deriv f) hf'_bd z
    have heq : (fun r ↦ deriv f (r + z)) = fun r ↦ deriv f (z + r) :=
      funext fun r ↦ by rw [add_comm]
    rw [← heq]; exact hbd
  have hibp_μn := integral_mul_gaussian_conv_compoundPoisson bn σv πn hπn_id hF_diff hF_bd hF'_bd
  have hf_int_ν : Integrable f ν := Integrable.of_bound hf.continuous.aestronglyMeasurable M₀
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hf_bd x)
  have hderiv_int_ν : Integrable (deriv f) ν := Integrable.of_bound
    (measurable_deriv f).aestronglyMeasurable M₁
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hf'_bd x)
  have hF_μn : ∫ z, F z ∂μn = ∫ x, f x ∂ν := by
    dsimp only [F]
    have hconv := integral_conv (hfact ▸ hf_int_ν)
    rw [← hfact] at hconv; exact hconv.symm
  have hF'_μn : ∫ z, deriv F z ∂μn = ∫ x, deriv f x ∂ν := by
    have hconv := integral_conv (hfact ▸ hderiv_int_ν)
    rw [← hfact] at hconv
    rw [show (fun z ↦ deriv F z) = fun z ↦ ∫ r, deriv f (z + r) ∂ρn from
      funext fun z ↦ (hF_deriv z).deriv]
    exact hconv.symm
  have hFu_μn : ∀ u : ℝ, ∫ z, F (z + u) ∂μn = ∫ x, f (x + u) ∂ν := fun u ↦ by
    have hfu : Integrable (fun x ↦ f (x + u)) (μn ∗ ρn) :=
      hfact ▸ integrable_shift_bound hf.continuous.measurable hf_bd u
    have hconv := integral_conv hfu
    rw [← hfact] at hconv; rw [hconv]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only [F]; congr 1; ext r; congr 1; ring)
  have hind_int_πn : Integrable (fun u : ℝ ↦ (Set.Icc (-1 : ℝ) 1).indicator id u) πn :=
    Integrable.of_bound (measurable_id.indicator isClosed_Icc.measurableSet).aestronglyMeasurable
      1 (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs]
        by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
        · simpa [Set.indicator_of_mem hu] using abs_le.mpr hu
        · simp [Set.indicator_of_notMem hu])
  have hind_f_πn : Integrable (fun u : ℝ ↦
      (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ ∫ x, f x ∂ν) u * u) πn := by
    rw [show (fun u : ℝ ↦ (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ ∫ x, f x ∂ν) u * u) =
        fun u : ℝ ↦ (∫ x, f x ∂ν) * (Set.Icc (-1 : ℝ) 1).indicator id u from
      funext fun u ↦ by by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hu, mul_comm]]
    exact hind_int_πn.const_mul _
  have hfu_πn : Integrable (fun u : ℝ ↦ (∫ x, f (x + u) ∂ν) * u) πn := by
    have hm : Measurable fun u : ℝ ↦ ∫ x, f (x + u) ∂ν :=
      (hf.continuous.measurable.comp
        (measurable_snd.add measurable_fst)).stronglyMeasurable.integral_prod_right'
        (ν := ν) |>.measurable
    refine (hπn_id.norm.const_mul M₀).mono' (hm.mul measurable_id).aestronglyMeasurable
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M₀]
        have hbd := abs_integral_shift_le (μ := ν) hf.continuous.measurable hf_bd u
        calc |∫ x, f (x + u) ∂ν| * |u| ≤ M₀ * |u| := mul_le_mul_of_nonneg_right hbd (abs_nonneg u)
          _ = |u| * M₀ := mul_comm M₀ |u|)
  change ∫ z, z * F z ∂μn = _ at hibp_μn
  rw [hibp_μn, hF_μn, hF'_μn]
  have hFu_int : ∫ u, (∫ z, F (z + u) ∂μn) * u ∂πn = ∫ u, (∫ x, f (x + u) ∂ν) * u ∂πn := by
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only; rw [hFu_μn u]
  rw [hFu_int]
  have hbn_sub : bn * ∫ x, f x ∂ν = τ.drift * ∫ x, f x ∂ν -
      ∫ u, (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ ∫ x, f x ∂ν) u * u ∂πn := by
    dsimp only [bn]; rw [sub_mul, ← integral_mul_const]
    congr 1; exact integral_congr_ae (ae_of_all _ fun u ↦ by
      by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hu, mul_comm])
  have hsub_int : (∫ u, (∫ x, f (x + u) ∂ν) * u ∂πn) -
        ∫ u, (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ ∫ x, f x ∂ν) u * u ∂πn =
      ∫ u in {u : ℝ | ε ≤ |u|}, ((∫ x, f (x + u) ∂ν) -
        (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ ∫ x, f x ∂ν) u) * u ∂τ.levyMeasure := by
    rw [← integral_sub hfu_πn hind_f_πn]; exact integral_congr_ae (ae_of_all _ fun u ↦ by ring)
  have hσv : (σv : ℝ) = τ.var := rfl
  rw [hbn_sub, hσv]; linarith [hsub_int]

/-- **Integration by parts for infinitely divisible distributions** (Carmona–Guerra–Hu–Méjane 2006):
if $\nu$ is infinitely divisible on $\mathbb{R}$ with $\int |x|\,\mathrm{d}\nu(x) < \infty$ and
$f : \mathbb{R} \to \mathbb{R}$ is everywhere differentiable with bounded value and bounded
derivative, then
$$\int_{\mathbb{R}} x f(x)\,\mathrm{d}\nu(x)
  = \gamma \int_{\mathbb{R}} f(x)\,\mathrm{d}\nu(x)
  + \sigma^2 \int_{\mathbb{R}} f'(x)\,\mathrm{d}\nu(x)
  + \int_{\mathbb{R}} \Bigl(\int_{\mathbb{R}} f(x + u)\,\mathrm{d}\nu(x)
    - \mathbf{1}_{[-1,1]}(u)\int_{\mathbb{R}} f(x)\,\mathrm{d}\nu(x)\Bigr) u\,\mathrm{d}\pi(u).$$ -/
theorem integral_mul_eq_realLevyIBP {ν : Measure ℝ} (hν : IsInfinitelyDivisible ν)
    (hid : Integrable (fun x : ℝ ↦ x) ν) {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf_bd : ∃ M₀, ∀ x, |f x| ≤ M₀) (hf'_bd : ∃ M₁, ∀ x, |deriv f x| ≤ M₁) :
    ∫ x, x * f x ∂ν =
      (RealLevyTriplet.ofInfinitelyDivisible hν).drift * (∫ x, f x ∂ν) +
        (RealLevyTriplet.ofInfinitelyDivisible hν).var * (∫ x, deriv f x ∂ν) +
        ∫ u, ((∫ x, f (x + u) ∂ν) -
          (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ ∫ x, f x ∂ν) u) * u
          ∂(RealLevyTriplet.ofInfinitelyDivisible hν).levyMeasure := by
  have hν_prob : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  rcases hf_bd with ⟨M₀, hf_bd⟩; rcases hf'_bd with ⟨M₁, hf'_bd⟩
  have hM₀ : 0 ≤ M₀ := (abs_nonneg (f 0)).trans (hf_bd 0)
  have hM₁ : 0 ≤ M₁ := (abs_nonneg (deriv f 0)).trans (hf'_bd 0)
  set τ := RealLevyTriplet.ofInfinitelyDivisible hν
  have habs_restrict := integrable_abs_levyMeasure_restrict_of_integrable_id hν hid
  set ε : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by positivity
  have hε_le1 : ∀ n : ℕ, ε n ≤ 1 := fun n ↦ div_le_one_of_le₀ (by linarith) (by positivity)
  set πn : ℕ → Measure ℝ := fun n ↦ τ.levyMeasure.restrict {u : ℝ | ε n ≤ |u|}
  set bn : ℕ → ℝ := fun n ↦ τ.drift - ∫ u, (Set.Icc (-1 : ℝ) 1).indicator id u ∂(πn n)
  set σv : ℝ≥0 := ⟨τ.var, τ.var_nonneg⟩
  set μn : ℕ → Measure ℝ := fun n ↦ gaussianReal (bn n) σv ∗ compoundPoissonSemigroup (πn n) 1
  set τs : ℕ → RealLevyTriplet := fun n ↦
    ⟨0, 0, le_rfl, τ.levyMeasure.restrict {u : ℝ | |u| < ε n}, τ.isLevyMeasure.restrict _⟩
  set ρn : ℕ → Measure ℝ := fun n ↦ realLevyMeasure (τs n)
  have hstep := fun n ↦ realLevy_smallJump_factorization hν hid hf hf_bd hf'_bd n
  have hlhs_tend : Tendsto (fun n : ℕ ↦ ∫ z, z * (∫ r, f (z + r) ∂(ρn n)) ∂(μn n)) atTop
      (𝓝 (∫ x, x * f x ∂ν)) := by
    have hint_xf := integrable_mul_of_integrable_id_of_bound hid hf.continuous.aestronglyMeasurable
      hf_bd
    have hdiff_bound : ∀ n : ℕ,
        |∫ x, x * f x ∂ν - ∫ z, z * (∫ r, f (z + r) ∂(ρn n)) ∂(μn n)| ≤
          M₀ * Real.sqrt (∫ u in {u : ℝ | |u| < ε n}, u ^ 2 ∂τ.levyMeasure) := fun n ↦ by
      have hprob_μn : IsProbabilityMeasure (μn n) := (hstep n).1
      have hprob_ρn : IsProbabilityMeasure (ρn n) := (hstep n).2.1
      have hfact : ν = μn n ∗ ρn n := (hstep n).2.2.1
      have hπn_fin : IsFiniteMeasure (πn n) :=
        τ.isLevyMeasure.isFiniteMeasure_restrict_norm_ge (hε_pos n)
      have hπn_id : Integrable (fun u : ℝ ↦ u) (πn n) :=
        integrable_id_restrict_norm_ge τ.isLevyMeasure habs_restrict (hε_pos n)
      have hsm := secondMoment_smallJump_le τ.isLevyMeasure (hε_pos n) (hε_le1 n)
      obtain ⟨habs_ρn, habs_le⟩ := integral_abs_le_sqrt_integral_sq hsm.2.1
      have hρn_id : Integrable id (ρn n) :=
        habs_ρn.mono' measurable_id.aestronglyMeasurable (ae_of_all _ fun r ↦ by simp)
      have hμn_id : Integrable id (μn n) :=
        integrable_id_conv ((memLp_id_gaussianReal 1).integrable le_rfl)
          (integrable_id_compoundPoissonSemigroup (πn n) hπn_id)
      have hconv_xf : ∫ x, x * f x ∂ν =
          (∫ z, z * (∫ r, f (z + r) ∂(ρn n)) ∂(μn n)) +
            ∫ z, ∫ r, r * f (z + r) ∂(ρn n) ∂(μn n) := by
        rw [hfact, integral_conv (hfact ▸ hint_xf)]
        simp_rw [add_mul]
        have hsplit_r : ∀ z : ℝ, ∫ r, (z * f (z + r) + r * f (z + r)) ∂(ρn n) =
            z * (∫ r, f (z + r) ∂(ρn n)) + ∫ r, r * f (z + r) ∂(ρn n) := fun z ↦ by
          have hz1 : Integrable (fun r ↦ z * f (z + r)) (ρn n) :=
            (Integrable.of_bound
              (hf.continuous.measurable.comp (measurable_const_add z)).aestronglyMeasurable M₀
              (ae_of_all _ fun r ↦ by rw [Real.norm_eq_abs]; exact hf_bd _)).const_mul z
          have hz2 : Integrable (fun r ↦ r * f (z + r)) (ρn n) :=
            integrable_mul_of_integrable_id_of_bound hρn_id
              (hf.continuous.measurable.comp (measurable_const_add z)).aestronglyMeasurable
              (fun r ↦ hf_bd (z + r))
          rw [integral_add hz1 hz2, integral_const_mul]
        simp_rw [hsplit_r]
        have hint1 : Integrable (fun z ↦ z * ∫ r, f (z + r) ∂(ρn n)) (μn n) := by
          have hm : Measurable fun z : ℝ ↦ ∫ r, f (z + r) ∂(ρn n) :=
            (hf.continuous.measurable.comp
              measurable_add).stronglyMeasurable.integral_prod_right'.measurable
          refine (hμn_id.norm.const_mul M₀).mono' (measurable_id.mul hm).aestronglyMeasurable
            (ae_of_all _ fun z ↦ by
              rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M₀]
              have hbd := abs_integral_shift_le (μ := ρn n) hf.continuous.measurable hf_bd z
              have heq : (fun r ↦ f (r + z)) = fun r ↦ f (z + r) :=
                funext fun r ↦ by rw [add_comm]
              change |z| * |∫ r, f (z + r) ∂ρn n| ≤ |z| * M₀
              exact mul_le_mul_of_nonneg_left (by rw [← heq]; exact hbd) (abs_nonneg z))
        have hint2 : Integrable (fun z ↦ ∫ r, r * f (z + r) ∂(ρn n)) (μn n) := by
          have hm : Measurable fun z : ℝ ↦ ∫ r, r * f (z + r) ∂(ρn n) :=
            ((measurable_snd.mul (hf.continuous.measurable.comp measurable_add)).stronglyMeasurable
              |>.integral_prod_right').measurable
          refine Integrable.of_bound hm.aestronglyMeasurable (M₀ * ∫ r, |r| ∂(ρn n))
            (ae_of_all _ fun z ↦ ?_)
          calc ‖∫ r, r * f (z + r) ∂(ρn n)‖
              ≤ ∫ r, ‖r * f (z + r)‖ ∂(ρn n) := norm_integral_le_integral_norm _
            _ ≤ ∫ r, M₀ * |r| ∂(ρn n) := integral_mono
                (integrable_mul_of_integrable_id_of_bound hρn_id
                  (hf.continuous.measurable.comp (measurable_const_add z)).aestronglyMeasurable
                  (fun r ↦ hf_bd _)).norm (habs_ρn.const_mul M₀) (fun r ↦ by
                  rw [Real.norm_eq_abs, abs_mul, mul_comm M₀]
                  exact mul_le_mul_of_nonneg_left (hf_bd _) (abs_nonneg r))
            _ = M₀ * ∫ r, |r| ∂(ρn n) := integral_const_mul _ _
        exact integral_add hint1 hint2
      have hinner_bd : ∀ z : ℝ, |∫ r, r * f (z + r) ∂(ρn n)| ≤ M₀ * ∫ r, |r| ∂(ρn n) := fun z ↦ by
        rw [← Real.norm_eq_abs]
        calc ‖∫ r, r * f (z + r) ∂(ρn n)‖
            ≤ ∫ r, ‖r * f (z + r)‖ ∂(ρn n) := norm_integral_le_integral_norm _
          _ ≤ ∫ r, M₀ * |r| ∂(ρn n) := integral_mono
              (integrable_mul_of_integrable_id_of_bound hρn_id
                (hf.continuous.measurable.comp (measurable_const_add z)).aestronglyMeasurable
                (fun r ↦ hf_bd _)).norm (habs_ρn.const_mul M₀) (fun r ↦ by
                rw [Real.norm_eq_abs, abs_mul, mul_comm M₀]
                exact mul_le_mul_of_nonneg_left (hf_bd _) (abs_nonneg r))
          _ = M₀ * ∫ r, |r| ∂(ρn n) := integral_const_mul _ _
      rw [hconv_xf, add_sub_cancel_left]
      calc |∫ z, ∫ r, r * f (z + r) ∂(ρn n) ∂(μn n)|
          ≤ ∫ z, |∫ r, r * f (z + r) ∂(ρn n)| ∂(μn n) := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun z ↦ ∫ r, r * f (z + r) ∂(ρn n))
        _ ≤ ∫ _, (M₀ * ∫ r, |r| ∂(ρn n)) ∂(μn n) := by
            refine integral_mono ?_ (integrable_const _) hinner_bd
            have hm : Measurable fun z : ℝ ↦ ∫ r, r * f (z + r) ∂(ρn n) :=
              ((measurable_snd.mul
                (hf.continuous.measurable.comp measurable_add)).stronglyMeasurable
                |>.integral_prod_right').measurable
            exact (Integrable.of_bound hm.aestronglyMeasurable (M₀ * ∫ r, |r| ∂(ρn n))
              (ae_of_all _ hinner_bd)).norm
        _ = M₀ * ∫ r, |r| ∂(ρn n) := by simp
        _ ≤ M₀ * Real.sqrt (∫ r, r ^ 2 ∂(ρn n)) := mul_le_mul_of_nonneg_left habs_le hM₀
        _ ≤ M₀ * Real.sqrt (∫ u in {u : ℝ | |u| < ε n}, u ^ 2 ∂τ.levyMeasure) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsm.2.2) hM₀
    have hsmall_tend : Tendsto (fun n : ℕ ↦ ∫ u in {u : ℝ | |u| < ε n}, u ^ 2 ∂τ.levyMeasure)
        atTop (𝓝 0) := by
      have hmeas : ∀ n : ℕ, MeasurableSet {u : ℝ | |u| < ε n} := fun n ↦
        measurableSet_lt continuous_abs.measurable measurable_const
      simp_rw [← integral_indicator (hmeas _)]
      rw [show (0 : ℝ) = ∫ _, (0 : ℝ) ∂τ.levyMeasure by simp]
      refine tendsto_integral_of_dominated_convergence (fun u : ℝ ↦ min (1 : ℝ) (‖u‖ ^ 2))
        (fun n ↦ (measurable_id.pow_const 2 |>.indicator (hmeas n)).aestronglyMeasurable)
        τ.isLevyMeasure.integrable_min_one_norm_sq (fun n ↦ ae_of_all _ fun u ↦ ?_) ?_
      · by_cases hu : |u| < ε n
        · rw [Set.indicator_of_mem hu, Real.norm_of_nonneg (sq_nonneg u), Real.norm_eq_abs,
            min_eq_right (by nlinarith [abs_nonneg u, sq_abs u, hu.le.trans (hε_le1 n)]), sq_abs]
        · rw [Set.indicator_of_notMem hu, norm_zero]; exact le_min zero_le_one (sq_nonneg _)
      · have hae : ∀ᵐ u ∂τ.levyMeasure, u ≠ 0 := by
          rw [ae_iff]; simpa [not_not] using τ.isLevyMeasure.measure_singleton_zero
        filter_upwards [hae] with u hu
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt (abs_pos.mpr hu)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        have hle : ε n ≤ |u| := le_trans (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hn 1)) hN.le
        exact (Set.indicator_of_notMem (not_lt.mpr hle) _).symm
    have hsqrt_tend : Tendsto
        (fun n : ℕ ↦ M₀ * Real.sqrt (∫ u in {u : ℝ | |u| < ε n}, u ^ 2 ∂τ.levyMeasure))
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (Real.continuous_sqrt.continuousAt.tendsto.comp hsmall_tend)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by
      simpa [Real.norm_eq_abs, abs_sub_comm] using hdiff_bound n) hsqrt_tend
  have hrhs_tend : Tendsto (fun n : ℕ ↦ τ.drift * (∫ x, f x ∂ν) + τ.var * (∫ x, deriv f x ∂ν) +
      ∫ u in {u : ℝ | ε n ≤ |u|}, ((∫ x, f (x + u) ∂ν) -
        (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ ∫ x, f x ∂ν) u) * u ∂τ.levyMeasure) atTop
      (𝓝 (τ.drift * (∫ x, f x ∂ν) + τ.var * (∫ x, deriv f x ∂ν) +
        ∫ u, ((∫ x, f (x + u) ∂ν) -
          (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ ∫ x, f x ∂ν) u) * u ∂τ.levyMeasure)) := by
    set H : ℝ → ℝ := fun u ↦ ((∫ x, f (x + u) ∂ν) -
      (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ ∫ x, f x ∂ν) u) * u
    have hH_meas : Measurable H :=
      (((hf.continuous.measurable.comp
        (measurable_snd.add measurable_fst)).stronglyMeasurable.integral_prod_right'
          (ν := ν) |>.measurable).sub
        (measurable_const.indicator isClosed_Icc.measurableSet)).mul measurable_id
    set S₁ : Set ℝ := {u : ℝ | 1 ≤ |u|}
    have hS₁ : MeasurableSet S₁ := measurableSet_le measurable_const continuous_abs.measurable
    have hH_int : Integrable H τ.levyMeasure := by
      have hdom : Integrable (fun u : ℝ ↦ M₁ * min (1 : ℝ) (‖u‖ ^ 2) +
          M₀ * S₁.indicator (fun u ↦ |u|) u) τ.levyMeasure :=
        (τ.isLevyMeasure.integrable_min_one_norm_sq.const_mul M₁).add
          (((integrable_indicator_iff hS₁).mpr habs_restrict).const_mul M₀)
      refine hdom.mono' hH_meas.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_eq_abs]
      by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
      · have hf_int_u := integrable_shift_bound (μ := ν) hf.continuous.measurable hf_bd u
        have hf_int_0 : Integrable f ν := by
          simpa using integrable_shift_bound (μ := ν) hf.continuous.measurable hf_bd 0
        have hsub : (∫ x, f (x + u) ∂ν) -
            (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ ∫ x, f x ∂ν) u =
            ∫ x, (f (x + u) - f x) ∂ν := by
          rw [Set.indicator_of_mem hu, ← integral_sub hf_int_u hf_int_0]
        have hmvt : ∀ x : ℝ, |f (x + u) - f x| ≤ M₁ * |u| := fun x ↦ by
          simpa [Real.norm_eq_abs, add_sub_cancel_left] using
            convex_univ.norm_image_sub_le_of_norm_deriv_le (fun y _ ↦ hf y)
              (fun y _ ↦ by rw [Real.norm_eq_abs]; exact hf'_bd y)
              (Set.mem_univ x) (Set.mem_univ (x + u))
        have hint_sub : |∫ x, (f (x + u) - f x) ∂ν| ≤ M₁ * |u| := by
          rw [← Real.norm_eq_abs]
          calc ‖∫ x, (f (x + u) - f x) ∂ν‖
              ≤ ∫ x, ‖f (x + u) - f x‖ ∂ν := norm_integral_le_integral_norm _
            _ ≤ ∫ _, M₁ * |u| ∂ν := integral_mono (hf_int_u.sub (by simpa using hf_int_0)).norm
                (integrable_const _) (fun x ↦ by rw [Real.norm_eq_abs]; exact hmvt x)
            _ = M₁ * |u| := by simp
        dsimp only [H]; rw [hsub, abs_mul]
        calc |∫ x, (f (x + u) - f x) ∂ν| * |u| ≤ (M₁ * |u|) * |u| :=
              mul_le_mul_of_nonneg_right hint_sub (abs_nonneg u)
          _ = M₁ * min (1 : ℝ) (‖u‖ ^ 2) := by
              rw [mul_assoc, ← sq, Real.norm_eq_abs,
                min_eq_right (by nlinarith [abs_nonneg u, sq_abs u, abs_le.mpr hu]), sq_abs]
          _ ≤ M₁ * min (1 : ℝ) (‖u‖ ^ 2) + M₀ * S₁.indicator (fun u ↦ |u|) u :=
              le_add_of_nonneg_right
                (mul_nonneg hM₀ (Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) u))
      · have huS : u ∈ S₁ := not_le.mp (fun h ↦ hu (abs_le.mp h)) |>.le
        have hbd := abs_integral_shift_le (μ := ν) hf.continuous.measurable hf_bd u
        dsimp only [H]; rw [Set.indicator_of_notMem hu, sub_zero, abs_mul, Set.indicator_of_mem huS]
        exact (mul_le_mul_of_nonneg_right hbd (abs_nonneg u)).trans
          (le_add_of_nonneg_left (mul_nonneg hM₁ (le_min zero_le_one (sq_nonneg _))))
    have hint_tend : Tendsto (fun n : ℕ ↦ ∫ u in {u : ℝ | ε n ≤ |u|}, H u ∂τ.levyMeasure)
        atTop (𝓝 (∫ u, H u ∂τ.levyMeasure)) := by
      have hmeas : ∀ n : ℕ, MeasurableSet {u : ℝ | ε n ≤ |u|} := fun n ↦
        measurableSet_le measurable_const continuous_abs.measurable
      simp_rw [← integral_indicator (hmeas _)]
      refine tendsto_integral_of_dominated_convergence (fun u ↦ ‖H u‖)
        (fun n ↦ (hH_meas.indicator (hmeas n)).aestronglyMeasurable) hH_int.norm
        (fun n ↦ ae_of_all _ fun u ↦ norm_indicator_le_norm_self _ _) ?_
      have hae : ∀ᵐ u ∂τ.levyMeasure, u ≠ 0 := by
        rw [ae_iff]; simpa [not_not] using τ.isLevyMeasure.measure_singleton_zero
      filter_upwards [hae] with u hu
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (abs_pos.mpr hu)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hle : ε n ≤ |u| := le_trans (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn 1)) hN.le
      exact (Set.indicator_of_mem hle _).symm
    exact tendsto_const_nhds.add hint_tend
  exact tendsto_nhds_unique (hlhs_tend.congr fun n ↦ (hstep n).2.2.2) hrhs_tend

end InfDivIBP

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Witness 1 (Gaussian)**: `gaussianReal m v` is infinitely divisible with `drift = m`,
`var = v`, and `levyMeasure = 0`. -/
theorem witness_gaussianReal_realLevyTriplet (m : ℝ) (v : ℝ≥0) :
    ∃ h : IsInfinitelyDivisible (gaussianReal m v),
      (RealLevyTriplet.ofInfinitelyDivisible h).drift = m ∧
      (RealLevyTriplet.ofInfinitelyDivisible h).var = v ∧
      (RealLevyTriplet.ofInfinitelyDivisible h).levyMeasure = 0 :=
  ⟨IsInfinitelyDivisible.gaussianReal m v, by
    rw [realLevyTriplet_ofInfinitelyDivisible_gaussianReal]; simp⟩

/-- **Witness 2 (Dirac compound Poisson)**: for $r \ge 0$ and $a \ne 0$,
`compoundPoissonSemigroup ((r : ℝ≥0∞) • Measure.dirac a) 1` is infinitely divisible with
`var = 0`, `levyMeasure = (r : ℝ≥0∞) • Measure.dirac a`, and
`drift = if |a| ≤ 1 then (r : ℝ) * a else 0`. -/
theorem witness_compoundPoisson_dirac_realLevyTriplet (r : ℝ≥0) {a : ℝ} (ha : a ≠ 0) :
    let πf : Measure ℝ := (r : ℝ≥0∞) • Measure.dirac a
    have : IsFiniteMeasure πf := ⟨by simp [πf]⟩
    ∃ h : IsInfinitelyDivisible (compoundPoissonSemigroup πf 1),
      (RealLevyTriplet.ofInfinitelyDivisible h).var = 0 ∧
      (RealLevyTriplet.ofInfinitelyDivisible h).levyMeasure = πf ∧
      (RealLevyTriplet.ofInfinitelyDivisible h).drift = if |a| ≤ 1 then (r : ℝ) * a else 0 := by
  intro πf _
  have h0 : πf {0} = 0 := by
    have hmem : (0 : ℝ) ≠ a := ha.symm
    simp [πf, Measure.dirac_apply' a (measurableSet_singleton 0), hmem]
  refine ⟨IsInfinitelyDivisible.compoundPoissonSemigroup πf 1, ?_, ?_, ?_⟩
  · rw [realLevyTriplet_ofInfinitelyDivisible_compoundPoisson πf h0]
  · rw [realLevyTriplet_ofInfinitelyDivisible_compoundPoisson πf h0]
  · rw [realLevyTriplet_ofInfinitelyDivisible_compoundPoisson πf h0]
    have hint_dir : ∫ x in Set.Icc (-1 : ℝ) 1, (x : ℝ) ∂Measure.dirac a =
        if |a| ≤ 1 then a else 0 := by
      have hsd := setIntegral_dirac' (f := (id : ℝ → ℝ)) (s := Set.Icc (-1 : ℝ) 1)
        stronglyMeasurable_id a measurableSet_Icc
      change ∫ x in Set.Icc (-1 : ℝ) 1, id x ∂Measure.dirac a = _
      rw [hsd]
      by_cases ha1 : |a| ≤ 1
      · simp [ha1, abs_le.mp ha1]
      · simp [ha1, show a ∉ Set.Icc (-1 : ℝ) 1 from fun h ↦ ha1 (abs_le.mpr h)]
    change ∫ u in Set.Icc (-1 : ℝ) 1, u ∂πf = _
    rw [Measure.restrict_smul, integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul, hint_dir]
    by_cases ha1 : |a| ≤ 1 <;> simp [ha1]

/-- **Witness 3 (Sharpness of the exponential-moment boundary)**: for every $B > 0$, the
compound Poisson law $\nu$ with finite Lévy measure
$\pi = \mathbf{1}_{[1, \infty)}(u)\, u^{-2} e^{-B u}\,\mathrm{d}u$ is infinitely divisible and
satisfies $\int e^{B|x|}\,\mathrm{d}\nu(x) < \infty$, yet both
$u \mapsto u^2 e^{B u}$ and $u \mapsto u e^{(B/2)u}(e^{(B/2)u} - 1)$ fail to be integrable on
$(0, \infty)$ under $\pi$. -/
theorem witness_sharp_expMoment_boundary {B : ℝ} (hB : 0 < B) :
    let π : Measure ℝ :=
      (volume.restrict (Set.Ici 1)).withDensity (fun u ↦ ENNReal.ofReal (Real.exp (-B * u) / u ^ 2))
    let ν : Measure ℝ := compoundPoissonSemigroup π 1
    IsInfinitelyDivisible ν ∧
      Integrable (fun x : ℝ ↦ Real.exp (B * |x|)) ν ∧
      ¬ Integrable (fun u : ℝ ↦ u ^ 2 * Real.exp (B * u)) (π.restrict (Set.Ioi 0)) ∧
      ¬ Integrable (fun u : ℝ ↦ u * Real.exp ((B / 2) * u) * (Real.exp ((B / 2) * u) - 1))
        (π.restrict (Set.Ioi 0)) := by
  intro π ν
  have hd_meas : Measurable fun u : ℝ ↦ Real.exp (-B * u) / u ^ 2 := by fun_prop
  have hd_nn : ∀ u : ℝ, 0 ≤ Real.exp (-B * u) / u ^ 2 := fun u ↦ by positivity
  have hinv_sq_int : IntegrableOn (fun u : ℝ ↦ 1 / u ^ 2) (Set.Ici (1 : ℝ)) volume := by
    have h1 : IntegrableOn (fun u : ℝ ↦ u ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    refine (h1.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi).congr_set_ae Ioi_ae_eq_Ici.symm
    have hu0 : 0 < u := zero_lt_one.trans hu
    rw [one_div, ← Real.rpow_natCast u 2, ← Real.rpow_neg hu0.le]; norm_num
  have h_exp_int : ∀ t : ℝ, |t| ≤ B → Integrable (fun u : ℝ ↦ Real.exp (t * u)) π := fun t ht ↦ by
    have hprod_int : IntegrableOn (fun u : ℝ ↦ (Real.exp (-B * u) / u ^ 2) * Real.exp (t * u))
        (Set.Ici 1) volume := by
      refine hinv_sq_int.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with u (hu : 1 ≤ u)
      have hu0 : 0 < u := zero_lt_one.trans_le hu
      rw [Real.norm_of_nonneg (mul_nonneg (hd_nn u) (Real.exp_pos _).le)]
      have hle : t * u ≤ B * u := mul_le_mul_of_nonneg_right ((le_abs_self t).trans ht) hu0.le
      calc (Real.exp (-B * u) / u ^ 2) * Real.exp (t * u)
          ≤ (Real.exp (-B * u) / u ^ 2) * Real.exp (B * u) := by gcongr
        _ = 1 / u ^ 2 := by
            rw [div_mul_eq_mul_div, ← Real.exp_add, show -B * u + B * u = 0 by ring, Real.exp_zero]
    refine ⟨by fun_prop, ?_⟩; rw [HasFiniteIntegral]
    simp_rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]; dsimp only [π]
    rw [lintegral_withDensity_eq_lintegral_mul _ hd_meas.ennreal_ofReal (by fun_prop)]
    refine (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ici fun u _ ↦ ?_)).trans_lt
      hprod_int.2
    dsimp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hd_nn u),
      Real.eNorm_eq_ofReal (mul_nonneg (hd_nn u) (Real.exp_pos _).le)]
  have hπ_fin : IsFiniteMeasure π := by
    have h0 := h_exp_int 0 (by simp [hB.le]); simp only [zero_mul, Real.exp_zero] at h0
    exact (integrable_const_iff_isFiniteMeasure one_ne_zero).mp h0
  have h_id : IsInfinitelyDivisible ν := IsInfinitelyDivisible.compoundPoissonSemigroup π 1
  have h_nu_exp : Integrable (fun x : ℝ ↦ Real.exp (B * |x|)) ν := by
    by_cases hπ0 : π Set.univ = 0
    · rw [show ν = compoundPoissonSemigroup π 1 from rfl,
        Measure.measure_univ_eq_zero.mp hπ0, compoundPoissonSemigroup_zero_measure]
      exact integrable_dirac' (by fun_prop) (by simp)
    · have hq_prob : IsProbabilityMeasure (ProbabilityTheory.cond π Set.univ) :=
        cond_isProbabilityMeasure hπ0
      have hq_exp : ∀ t : ℝ, |t| ≤ B →
          Integrable (fun u : ℝ ↦ Real.exp (t * u)) (ProbabilityTheory.cond π Set.univ) :=
        fun t ht ↦ by
          change Integrable _ ((π Set.univ)⁻¹ • π.restrict Set.univ)
          rw [Measure.restrict_univ]
          exact (h_exp_int t ht).smul_measure (ENNReal.inv_ne_top.mpr hπ0)
      rw [show ν = TauCeti.Probability.compoundPoissonMeasure (π Set.univ).toNNReal
          (ProbabilityTheory.cond π Set.univ) from by
        dsimp only [ν]; rw [compoundPoissonSemigroup_def, mul_one]]
      exact integrable_exp_mul_abs
        (TauCeti.Probability.integrable_exp_mul_compoundPoissonMeasure
          (f := AddMonoidHom.id ℝ) _ measurable_id (hq_exp B (by rw [abs_of_pos hB])))
        (TauCeti.Probability.integrable_exp_mul_compoundPoissonMeasure
          (f := AddMonoidHom.id ℝ) _ measurable_id (hq_exp (-B) (by rw [abs_neg, abs_of_pos hB])))
  have hnot1 : ¬ Integrable (fun u : ℝ ↦ u ^ 2 * Real.exp (B * u)) (π.restrict (Set.Ioi 0)) := by
    intro hint
    have hint1 : IntegrableOn (fun u : ℝ ↦ u ^ 2 * Real.exp (B * u)) (Set.Ici 1) π :=
      hint.mono_measure (Measure.restrict_mono_set _ fun u hu ↦ zero_lt_one.trans_le hu)
    have hfin := hint1.2; rw [HasFiniteIntegral] at hfin
    have htop : ∫⁻ u in Set.Ici (1 : ℝ), ‖u ^ 2 * Real.exp (B * u)‖ₑ ∂π = ⊤ := by
      dsimp only [π]
      rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hd_meas.ennreal_ofReal (by fun_prop)
          measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, Set.inter_self]
      have heq : ∫⁻ u in Set.Ici (1 : ℝ),
          ((fun x ↦ ENNReal.ofReal (Real.exp (-B * x) / x ^ 2)) *
            fun u ↦ ‖u ^ 2 * Real.exp (B * u)‖ₑ) u ∂volume =
          ∫⁻ _ in Set.Ici (1 : ℝ), (1 : ℝ≥0∞) ∂volume := by
        refine setLIntegral_congr_fun measurableSet_Ici fun u (hu : 1 ≤ u) ↦ ?_
        have hu0 : 0 < u := zero_lt_one.trans_le hu; dsimp only [Pi.mul_apply]
        rw [Real.eNorm_eq_ofReal (mul_nonneg (sq_nonneg u) (Real.exp_pos _).le),
          ← ENNReal.ofReal_mul (hd_nn u)]
        have h1 : (Real.exp (-B * u) / u ^ 2) * (u ^ 2 * Real.exp (B * u)) = 1 := by
          field_simp [hu0.ne']
          rw [← Real.exp_add, show -(B * u) + B * u = 0 by ring, Real.exp_zero]
        rw [h1, ENNReal.ofReal_one]
      rw [heq, setLIntegral_one, Real.volume_Ici]
    rw [htop] at hfin; exact lt_irrefl ⊤ hfin
  have hnot2 : ¬ Integrable
      (fun u : ℝ ↦ u * Real.exp ((B / 2) * u) * (Real.exp ((B / 2) * u) - 1))
      (π.restrict (Set.Ioi 0)) := by
    intro hint
    set M : ℝ := max 1 (2 / B)
    have hM1 : 1 ≤ M := le_max_left _ _; have hM_pos : 0 < M := zero_lt_one.trans_le hM1
    have hintM := hint.mono_measure (Measure.restrict_mono_set _ (Set.Ici_subset_Ioi.mpr hM_pos))
    have hinv_int : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Set.Ioi M) volume := by
      refine (IntegrableOn.mono_set ?_ Set.Ioi_subset_Ici_self)
      refine ⟨measurable_id.inv.aestronglyMeasurable, ?_⟩
      have hfin := hintM.2; rw [HasFiniteIntegral] at hfin
      have hle : ∫⁻ u in Set.Ici M, ‖u⁻¹‖ₑ ∂volume ≤
          2 * ∫⁻ u in Set.Ici M,
            ‖u * Real.exp ((B / 2) * u) * (Real.exp ((B / 2) * u) - 1)‖ₑ ∂π := by
        dsimp only [π]
        rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hd_meas.ennreal_ofReal (by fun_prop)
            measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
          Set.inter_eq_left.mpr (Set.Ici_subset_Ici.mpr hM1),
          ← lintegral_const_mul _ (by fun_prop)]
        refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun u (hu : M ≤ u) ↦ ?_)
        have hu1 : 1 ≤ u := hM1.trans hu; have hu0 : 0 < u := zero_lt_one.trans_le hu1
        have hBu : 1 ≤ (B / 2) * u := by
          have h2B : 2 / B ≤ u := (le_max_right 1 (2 / B)).trans hu
          calc (1 : ℝ) = (B / 2) * (2 / B) := by field_simp [hB.ne']
            _ ≤ (B / 2) * u := mul_le_mul_of_nonneg_left h2B (by positivity)
        have hexp2 : 2 ≤ Real.exp ((B / 2) * u) := by linarith [Real.add_one_le_exp ((B / 2) * u)]
        have hexp_sub : (1 / 2 : ℝ) * Real.exp ((B / 2) * u) ≤ Real.exp ((B / 2) * u) - 1 := by
          linarith
        have hprod_nn : 0 ≤ u * Real.exp ((B / 2) * u) * (Real.exp ((B / 2) * u) - 1) :=
          mul_nonneg (mul_nonneg hu0.le (Real.exp_pos _).le) (by linarith)
        dsimp only [Pi.mul_apply]
        rw [Real.eNorm_eq_ofReal (inv_nonneg.mpr hu0.le), Real.eNorm_eq_ofReal hprod_nn,
          ← ENNReal.ofReal_mul (hd_nn u), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hlower : (1 / 2 : ℝ) * u⁻¹ ≤ (Real.exp (-B * u) / u ^ 2) *
            (u * Real.exp ((B / 2) * u) * (Real.exp ((B / 2) * u) - 1)) := by
          calc (1 / 2 : ℝ) * u⁻¹ = (Real.exp (-B * u) / u ^ 2) *
                (u * Real.exp ((B / 2) * u) * ((1 / 2 : ℝ) * Real.exp ((B / 2) * u))) := by
                field_simp [hu0.ne']
                rw [← Real.exp_nat_mul, ← Real.exp_add,
                  show -(u * B) + (2 : ℕ) * (u * B / 2) = 0 by norm_num; ring, Real.exp_zero]
            _ ≤ (Real.exp (-B * u) / u ^ 2) *
                (u * Real.exp ((B / 2) * u) * (Real.exp ((B / 2) * u) - 1)) := by gcongr
        linarith
      rw [HasFiniteIntegral]; exact hle.trans_lt (ENNReal.mul_lt_top (by norm_num) hfin)
    exact not_integrableOn_Ioi_inv hinv_int
  exact ⟨h_id, h_nu_exp, hnot1, hnot2⟩

end Witnesses

end ProbabilityTheory
