module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul

import PaperLib.Analysis.Asymptotics.Tauberian.HardyLittlewood
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Logarithmic Tail Asymptotics from MGF Boundary Singularities

This module establishes Benaim–Friz's Tauberian logarithmic tail asymptotic theorem for real-valued
random variables whose moment generating function exhibits regular variation of an $n$-th derivative
at the abscissa of convergence (Benaim & Friz, *J. Appl. Probab.* 45 (2008), Criterion 1, p. 20).

## Main declarations

- `ProbabilityTheory.measureReal_Ioi_le_exp_mul_mgf`,
  `ProbabilityTheory.measureReal_Iic_le_exp_mul_mgf`: exponential Chernoff upper bounds for
  strict upper and non-strict lower tail probabilities.
- `ProbabilityTheory.limsup_log_measureReal_Ioi_div_le_neg`: asymptotic upper bound
  $\log \mathbb{P}(X > \kappa) / \kappa \le -r$ eventually for every $r < \lambda_+$.
- `ProbabilityTheory.isEquivalent_log_measureReal_Ioi_of_tendsto_iteratedDeriv_mgf`: Benaim–Friz
  Criterion 1 for the right tail $\log \mathbb{P}(X > \kappa) \sim -\lambda_+ \kappa$ as
  $\kappa \to +\infty$ from regular variation of $s \mapsto M^{(n)}(\lambda_+ - s)$ as
  $s \to 0^+$.
- `ProbabilityTheory.isEquivalent_log_measureReal_Iic_neg_of_tendsto_iteratedDeriv_mgf`: symmetric
  left-tail criterion $\log \mathbb{P}(X \le -\kappa) \sim -\lambda_- \kappa$ as
  $\kappa \to +\infty$.
- `ProbabilityTheory.exists_probMeasure_isEquivalent_log_measureReal_Ioi_mgf`: example realization
  via the standard unit exponential distribution.
-/

public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics ENNReal

namespace ProbabilityTheory

section Chernoff

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma tendsto_const_div_atTop (c : ℝ) :
    Tendsto (fun x : ℝ ↦ c / x) atTop (𝓝 0) :=
  (tendsto_const_nhds (x := c)).div_atTop tendsto_id

private lemma tendsto_log_div_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
  (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).congr fun x ↦ by
    simp only [pow_one, one_mul, add_zero]

/-- Exponential Markov upper bound for the strict upper tail $\mathbb{P}(X > \kappa)$. -/
theorem measureReal_Ioi_le_exp_mul_mgf {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {r κ : ℝ} (hr : 0 ≤ r) (hint : r ∈ integrableExpSet X P) :
    P.real {ω | κ < X ω} ≤ Real.exp (-r * κ) * mgf X P r :=
  (measureReal_mono fun _ h ↦ by
    simp only [Set.mem_ofPred_eq] at h ⊢; exact le_of_lt h).trans
    (measure_ge_le_exp_mul_mgf κ hr hint)

/-- Exponential Markov upper bound for the lower tail $\mathbb{P}(X \le -\kappa)$. -/
theorem measureReal_Iic_le_exp_mul_mgf {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {r κ : ℝ} (hr : 0 ≤ r) (hint : -r ∈ integrableExpSet X P) :
    P.real {ω | X ω ≤ -κ} ≤ Real.exp (-r * κ) * mgf X P (-r) := by
  have h := measure_le_le_exp_mul_mgf (-κ) (neg_nonpos.mpr hr) hint
  rwa [neg_neg, mul_neg, ← neg_mul] at h

/-- If the MGF of $X$ is finite on $(-\lambda_-, \lambda_+)$ and $\mathbb{P}(X > \kappa) > 0$
for all $\kappa$, then $\log \mathbb{P}(X > \kappa) / \kappa \le -r$ eventually as
$\kappa \to +\infty$ for every $r < \lambda_+$. -/
theorem limsup_log_measureReal_Ioi_div_le_neg {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {lamNeg lamPos : ℝ} (hneg : 0 < lamNeg) (hpos : 0 < lamPos)
    (hint : Set.Ioo (-lamNeg) lamPos ⊆ integrableExpSet X P)
    (htail : ∀ κ : ℝ, 0 < P.real {ω | κ < X ω}) {r : ℝ} (hr : r < lamPos) :
    ∀ᶠ κ in Filter.atTop, Real.log (P.real {ω | κ < X ω}) / κ ≤ -r := by
  let u : ℝ := max ((r + lamPos) / 2) (lamPos / 2)
  have hu_gt_r : r < u := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hu_pos : 0 < u := lt_of_lt_of_le (half_pos hpos) (le_max_right _ _)
  have hu_lt : u < lamPos := max_lt (by linarith) (half_lt_self hpos)
  have hu_int : u ∈ integrableExpSet X P := hint ⟨by linarith, hu_lt⟩
  have hmgf_pos : 0 < mgf X P u := mgf_pos hu_int
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_const_div_atTop (Real.log (mgf X P u))).eventually
      (gt_mem_nhds (sub_pos.mpr hu_gt_r))] with κ hκ hκ_small
  have hmarkov := measureReal_Ioi_le_exp_mul_mgf hu_pos.le hu_int (κ := κ)
  have hlog := Real.log_le_log (htail κ) hmarkov
  rw [Real.log_mul (Real.exp_ne_zero _) hmgf_pos.ne', Real.log_exp] at hlog
  have hdiv := div_le_div_of_nonneg_right hlog hκ.le
  rw [add_div, mul_div_cancel_right₀ _ hκ.ne'] at hdiv
  linarith

end Chernoff

section TauberianHelpers

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Truncated exponential-power moment
$U(t) = \int_{\{0 < X \le t\}} X^n \mathrm{e}^{\lambda_+ X}\,d\mathbb{P}$. -/
private noncomputable def posUpperTruncMoment (X : Ω → ℝ) (P : Measure Ω) (n : ℕ)
    (lamPos t : ℝ) : ℝ :=
  ∫ ω in {ω | 0 < X ω ∧ X ω ≤ t}, X ω ^ n * Real.exp (lamPos * X ω) ∂P

private lemma measurableSet_pos_le {X : Ω → ℝ} (hX : Measurable X) (t : ℝ) :
    MeasurableSet {ω | 0 < X ω ∧ X ω ≤ t} :=
  (measurableSet_lt measurable_const hX).inter (measurableSet_le hX measurable_const)

private lemma integrableOn_posUpperTruncMoment_set {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Measurable X) (n : ℕ) {lamPos : ℝ} (hpos : 0 < lamPos)
    (t : ℝ) :
    IntegrableOn (fun ω ↦ X ω ^ n * Real.exp (lamPos * X ω)) {ω | 0 < X ω ∧ X ω ≤ t} P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ X ω ^ n * Real.exp (lamPos * X ω))
      (P.restrict {ω | 0 < X ω ∧ X ω ≤ t}) :=
    ((hX.pow_const n).mul ((measurable_const.mul hX).exp)).aestronglyMeasurable
  refine Integrable.mono' (integrable_const ((max t 0) ^ n * Real.exp (lamPos * t))) hmeas ?_
  filter_upwards [ae_restrict_mem (measurableSet_pos_le hX t)] with ω ⟨hω0, hωt⟩
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hω0.le n) (Real.exp_nonneg _))]
  exact mul_le_mul (pow_le_pow_left₀ hω0.le (hωt.trans (le_max_left t 0)) n)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hωt hpos.le))
    (Real.exp_nonneg _) (pow_nonneg (le_max_right t 0) n)

private lemma posUpperTruncMoment_nonneg {X : Ω → ℝ} (hX : Measurable X) (P : Measure Ω) (n : ℕ)
    (lamPos t : ℝ) :
    0 ≤ posUpperTruncMoment X P n lamPos t :=
  setIntegral_nonneg (measurableSet_pos_le hX t) fun _ hω ↦
    mul_nonneg (pow_nonneg hω.1.le n) (Real.exp_nonneg _)

private lemma posUpperTruncMoment_monotone {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (n : ℕ) {lamPos : ℝ} (hpos : 0 < lamPos) :
    Monotone (posUpperTruncMoment X P n lamPos) := by
  intro t₁ t₂ ht
  refine setIntegral_mono_set (integrableOn_posUpperTruncMoment_set hX n hpos t₂) ?_ ?_
  · filter_upwards [ae_restrict_mem (measurableSet_pos_le hX t₂)] with ω hω
    exact mul_nonneg (pow_nonneg hω.1.le n) (Real.exp_nonneg _)
  · exact Eventually.of_forall fun ω ⟨h0, h1⟩ ↦ ⟨h0, h1.trans ht⟩

private lemma posUpperTruncMoment_sub_le {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (n : ℕ) {lamPos : ℝ} (hpos : 0 < lamPos) {κ η : ℝ} (hκ : 0 < κ)
    (hη : 0 < η) :
    posUpperTruncMoment X P n lamPos ((1 + η) * κ) - posUpperTruncMoment X P n lamPos κ ≤
      ((1 + η) * κ) ^ n * Real.exp (lamPos * ((1 + η) * κ)) * P.real {ω | κ < X ω} := by
  have hsub : {ω | 0 < X ω ∧ X ω ≤ κ} ⊆ {ω | 0 < X ω ∧ X ω ≤ (1 + η) * κ} := fun ω hω ↦
    ⟨hω.1, hω.2.trans (by nlinarith)⟩
  have hdiff_set : {ω | 0 < X ω ∧ X ω ≤ (1 + η) * κ} \ {ω | 0 < X ω ∧ X ω ≤ κ} =
      {ω | κ < X ω ∧ X ω ≤ (1 + η) * κ} := by
    ext ω; simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h0, h2⟩, hnot⟩
      refine ⟨?_, h2⟩
      by_contra hle
      push Not at hle
      exact hnot ⟨h0, hle⟩
    · rintro ⟨hgt, h2⟩
      exact ⟨⟨hκ.trans hgt, h2⟩, fun ⟨_, hle⟩ ↦ not_lt_of_ge hle hgt⟩
  have hint := integrableOn_posUpperTruncMoment_set (P := P) hX n hpos ((1 + η) * κ)
  rw [posUpperTruncMoment, posUpperTruncMoment,
    ← setIntegral_sdiff (measurableSet_pos_le hX κ) hint hsub, hdiff_set]
  let B : Set Ω := {ω | κ < X ω ∧ X ω ≤ (1 + η) * κ}
  have hB_meas : MeasurableSet B :=
    (measurableSet_lt measurable_const hX).inter (measurableSet_le hX measurable_const)
  have h_le_const : ∫ ω in B, X ω ^ n * Real.exp (lamPos * X ω) ∂P ≤
      ∫ _ in B, ((1 + η) * κ) ^ n * Real.exp (lamPos * ((1 + η) * κ)) ∂P := by
    refine setIntegral_mono_on (hint.mono_set fun ω hω ↦ ⟨hκ.trans hω.1, hω.2⟩)
      (integrableOn_const (μ := P) (s := B) (hs := measure_ne_top P B)) hB_meas fun ω hω ↦ ?_
    have hX0 : 0 ≤ X ω := (hκ.trans hω.1).le
    exact mul_le_mul (pow_le_pow_left₀ hX0 hω.2 n)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω.2 hpos.le))
      (Real.exp_nonneg _) (pow_nonneg (by positivity) n)
  rw [setIntegral_const, smul_eq_mul, mul_comm (P.real B)] at h_le_const
  refine h_le_const.trans (mul_le_mul_of_nonneg_left
    (measureReal_mono fun _ hω ↦ hω.1) (by positivity))

/-- Tonelli identity expressing the positive-side MGF derivative as the Laplace transform of
`posUpperTruncMoment`. -/
private lemma setIntegral_Ioi_pow_mul_exp_eq_mul_laplace {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Measurable X) (n : ℕ) {lamPos s : ℝ} (hs0 : 0 < s)
    (hslam : s < lamPos)
    (hint_pos : IntegrableOn (fun ω ↦ X ω ^ n * Real.exp ((lamPos - s) * X ω))
      {ω | 0 < X ω} P) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * posUpperTruncMoment X P n lamPos t) (Ioi 0) volume ∧
      ∫ ω in {ω | 0 < X ω}, X ω ^ n * Real.exp ((lamPos - s) * X ω) ∂P =
        s * ∫ t in Ioi 0, Real.exp (-s * t) * posUpperTruncMoment X P n lamPos t := by
  let μ₀ : Measure Ω := P.restrict {ω | 0 < X ω}
  let ν₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : Ω × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal
    (if X p.1 ≤ p.2 then s * (X p.1 ^ n * Real.exp (lamPos * X p.1)) * Real.exp (-s * p.2) else 0)
  have hF_meas : Measurable F := by
    refine ENNReal.measurable_ofReal.comp (Measurable.ite (measurableSet_le (hX.comp measurable_fst)
      measurable_snd) ?_ measurable_const)
    exact Measurable.mul
      (measurable_const.mul (Measurable.mul (Measurable.pow_const (hX.comp measurable_fst) n)
        ((measurable_const.mul (hX.comp measurable_fst)).exp)))
      ((measurable_const.mul measurable_snd).exp)
  have h_row : ∀ ω : Ω, 0 < X ω →
      (∫⁻ t, F (ω, t) ∂ν₀) = ENNReal.ofReal (X ω ^ n * Real.exp ((lamPos - s) * X ω)) := by
    intro ω hω
    let c : ℝ := s * (X ω ^ n * Real.exp (lamPos * X ω))
    have hc_nonneg : 0 ≤ c := by positivity
    have h_eq_ind : (fun t ↦ F (ω, t)) =
        (Ici (X ω)).indicator (fun t ↦ ENNReal.ofReal (c * Real.exp (-s * t))) := by
      ext t; dsimp only [F, c]
      by_cases ht : X ω ≤ t
      · rw [ite_eq_left ht, indicator_of_mem ht]
      · rw [ite_eq_right ht, indicator_of_notMem ht, ENNReal.ofReal_zero]
    rw [h_eq_ind, lintegral_indicator measurableSet_Ici]
    have h_inter : ν₀.restrict (Ici (X ω)) = volume.restrict (Ioi (X ω)) := by
      dsimp only [ν₀]
      rw [Measure.restrict_restrict measurableSet_Ici,
        inter_eq_left.mpr (Ici_subset_Ioi.mpr hω), (Measure.restrict_congr_set Ioi_ae_eq_Ici).symm]
    rw [h_inter]
    have hint_exp : IntegrableOn (fun t ↦ c * Real.exp (-s * t)) (Ioi (X ω)) volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs0) (X ω)).const_mul c
    rw [← ofReal_integral_eq_lintegral_ofReal hint_exp
      (Eventually.of_forall fun t ↦ mul_nonneg hc_nonneg (Real.exp_nonneg _)),
      integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hs0) (X ω)]
    congr 1
    dsimp only [c]
    have h_alg : s * (X ω ^ n * Real.exp (lamPos * X ω)) * (-Real.exp (-s * X ω) / -s) =
        X ω ^ n * (Real.exp (lamPos * X ω) * Real.exp (-s * X ω)) := by
      field_simp [hs0.ne']
    rw [h_alg, ← Real.exp_add]
    congr 2; ring
  have h_col : ∀ t : ℝ, 0 < t →
      (∫⁻ ω, F (ω, t) ∂μ₀) =
        ENNReal.ofReal (s * Real.exp (-s * t) * posUpperTruncMoment X P n lamPos t) := by
    intro t _
    let d : ℝ := s * Real.exp (-s * t)
    have hd_nonneg : 0 ≤ d := by positivity
    have h_eq_ind : (fun ω ↦ F (ω, t)) =
        {ω | X ω ≤ t}.indicator
          (fun ω ↦ ENNReal.ofReal (d * (X ω ^ n * Real.exp (lamPos * X ω)))) := by
      ext ω; dsimp only [F, d]
      by_cases hω : X ω ≤ t
      · rw [ite_eq_left hω, indicator_of_mem hω]; ring_nf
      · rw [ite_eq_right hω, indicator_of_notMem hω, ENNReal.ofReal_zero]
    rw [h_eq_ind, lintegral_indicator (measurableSet_le hX measurable_const)]
    have h_inter : μ₀.restrict {ω | X ω ≤ t} = P.restrict {ω | 0 < X ω ∧ X ω ≤ t} := by
      dsimp only [μ₀]
      rw [Measure.restrict_restrict (measurableSet_le hX measurable_const)]
      congr 1; ext ω; simp [and_comm]
    rw [h_inter]
    have hint_t : IntegrableOn (fun ω ↦ d * (X ω ^ n * Real.exp (lamPos * X ω)))
        {ω | 0 < X ω ∧ X ω ≤ t} P :=
      (integrableOn_posUpperTruncMoment_set hX n (hs0.trans hslam) t).const_mul d
    have hae_nonneg : ∀ᵐ ω ∂(P.restrict {ω | 0 < X ω ∧ X ω ≤ t}),
        0 ≤ d * (X ω ^ n * Real.exp (lamPos * X ω)) := by
      filter_upwards [ae_restrict_mem (measurableSet_pos_le hX t)] with ω hω
      exact mul_nonneg hd_nonneg (mul_nonneg (pow_nonneg hω.1.le n) (Real.exp_nonneg _))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_t hae_nonneg, integral_const_mul]
    rfl
  have h_pos_meas : MeasurableSet {ω | 0 < X ω} := measurableSet_lt measurable_const hX
  have h_lhs : (∫⁻ ω, ∫⁻ t, F (ω, t) ∂ν₀ ∂μ₀) =
      ENNReal.ofReal (∫ ω in {ω | 0 < X ω}, X ω ^ n * Real.exp ((lamPos - s) * X ω) ∂P) := by
    have h_congr : (∫⁻ ω, ∫⁻ t, F (ω, t) ∂ν₀ ∂μ₀) =
        ∫⁻ ω, ENNReal.ofReal (X ω ^ n * Real.exp ((lamPos - s) * X ω)) ∂μ₀ := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem h_pos_meas] with ω hω
      exact h_row ω hω
    have hae_nonneg : ∀ᵐ ω ∂μ₀, 0 ≤ X ω ^ n * Real.exp ((lamPos - s) * X ω) := by
      filter_upwards [ae_restrict_mem h_pos_meas] with ω hω
      exact mul_nonneg (pow_nonneg hω.le n) (Real.exp_nonneg _)
    rw [h_congr, ← ofReal_integral_eq_lintegral_ofReal hint_pos hae_nonneg]
  have h_rhs : (∫⁻ t, ∫⁻ ω, F (ω, t) ∂μ₀ ∂ν₀) =
      ∫⁻ t, ENNReal.ofReal (s * Real.exp (-s * t) * posUpperTruncMoment X P n lamPos t) ∂ν₀ := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact h_col t ht
  have h_swap :
      (∫⁻ t, ENNReal.ofReal (s * Real.exp (-s * t) * posUpperTruncMoment X P n lamPos t) ∂ν₀) =
        ENNReal.ofReal (∫ ω in {ω | 0 < X ω}, X ω ^ n * Real.exp ((lamPos - s) * X ω) ∂P) := by
    rw [← h_rhs, (lintegral_lintegral_swap (f := fun ω t ↦ F (ω, t))
      hF_meas.aemeasurable).symm, h_lhs]
  have hU_meas : Measurable (posUpperTruncMoment X P n lamPos) :=
    (posUpperTruncMoment_monotone hX n (hs0.trans hslam)).measurable
  have h_prod_meas : Measurable (fun t : ℝ ↦
      s * Real.exp (-s * t) * posUpperTruncMoment X P n lamPos t) :=
    (measurable_const.mul ((measurable_const.mul measurable_id).exp)).mul hU_meas
  have h_prod_nonneg : ∀ t : ℝ, 0 ≤ s * Real.exp (-s * t) * posUpperTruncMoment X P n lamPos t :=
    fun t ↦ mul_nonneg (by positivity) (posUpperTruncMoment_nonneg hX P n lamPos t)
  have h_fin : HasFiniteIntegral
      (fun t : ℝ ↦ s * Real.exp (-s * t) * posUpperTruncMoment X P n lamPos t) ν₀ := by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall h_prod_nonneg), h_swap]
    exact ENNReal.ofReal_lt_top
  have hint_s : IntegrableOn
      (fun t : ℝ ↦ s * Real.exp (-s * t) * posUpperTruncMoment X P n lamPos t) (Ioi 0) volume :=
    ⟨h_prod_meas.aestronglyMeasurable, h_fin⟩
  have hint_clean : IntegrableOn
      (fun t ↦ Real.exp (-s * t) * posUpperTruncMoment X P n lamPos t) (Ioi 0) volume := by
    refine (hint_s.const_mul s⁻¹).congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hs0.ne', one_mul]
  refine ⟨hint_clean, ?_⟩
  have h_eq_ofReal : ENNReal.ofReal (∫ t in Ioi 0,
      s * Real.exp (-s * t) * posUpperTruncMoment X P n lamPos t) =
      ENNReal.ofReal (∫ ω in {ω | 0 < X ω}, X ω ^ n * Real.exp ((lamPos - s) * X ω) ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_s (Eventually.of_forall h_prod_nonneg), h_swap]
  have h_int_nonneg_lhs :
      0 ≤ ∫ ω in {ω | 0 < X ω}, X ω ^ n * Real.exp ((lamPos - s) * X ω) ∂P :=
    setIntegral_nonneg h_pos_meas fun ω hω ↦
      mul_nonneg (pow_nonneg (le_of_lt hω) n) (Real.exp_nonneg _)
  have h_int_nonneg_rhs :
      0 ≤ ∫ t in Ioi 0, s * Real.exp (-s * t) * posUpperTruncMoment X P n lamPos t :=
    setIntegral_nonneg measurableSet_Ioi fun t _ ↦ h_prod_nonneg t
  rw [ENNReal.ofReal_eq_ofReal_iff h_int_nonneg_rhs h_int_nonneg_lhs] at h_eq_ofReal
  rw [← h_eq_ofReal, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring

private lemma integrableOn_exp_mul_posUpperTruncMoment {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Measurable X) (n : ℕ) {lamNeg lamPos : ℝ} (hneg : 0 < lamNeg)
    (hpos : 0 < lamPos) (hint : Set.Ioo (-lamNeg) lamPos ⊆ integrableExpSet X P)
    {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * posUpperTruncMoment X P n lamPos t)
      (Ioi 0) volume := by
  have hint_int : Set.Ioo (-lamNeg) lamPos ⊆ interior (integrableExpSet X P) :=
    interior_maximal hint isOpen_Ioo
  have h_small : ∀ u ∈ Set.Ioo (0 : ℝ) lamPos,
      IntegrableOn (fun t ↦ Real.exp (-u * t) * posUpperTruncMoment X P n lamPos t)
        (Ioi 0) volume := by
    intro u hu
    have hu_mem : lamPos - u ∈ Set.Ioo (-lamNeg) lamPos :=
      ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hint_u : Integrable (fun ω ↦ X ω ^ n * Real.exp ((lamPos - u) * X ω)) P :=
      integrable_pow_mul_exp_of_mem_interior_integrableExpSet (hint_int hu_mem) n
    exact (setIntegral_Ioi_pow_mul_exp_eq_mul_laplace hX n hu.1 hu.2 hint_u.integrableOn).1
  by_cases hslam : s < lamPos
  · exact h_small s ⟨hs, hslam⟩
  · push Not at hslam
    let s₀ : ℝ := lamPos / 2
    have hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) lamPos := ⟨half_pos hpos, half_lt_self hpos⟩
    have hU_meas : Measurable (posUpperTruncMoment X P n lamPos) :=
      (posUpperTruncMoment_monotone hX n hpos).measurable
    have hmeas : AEStronglyMeasurable
        (fun t ↦ Real.exp (-s * t) * posUpperTruncMoment X P n lamPos t)
        (volume.restrict (Ioi 0)) :=
      (((measurable_const.mul measurable_id).exp).mul hU_meas).aestronglyMeasurable
    refine (h_small s₀ hs₀).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hU0 : 0 ≤ posUpperTruncMoment X P n lamPos t :=
      posUpperTruncMoment_nonneg hX P n lamPos t
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) hU0)]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hU0
    have hs₀_le : s₀ ≤ s := (half_lt_self hpos).le.trans hslam
    nlinarith

/-- Splitting off the `{X ≤ 0}` contribution shows the positive-side integral carries the same
regularly varying asymptotic as `s → 0⁺`. -/
private lemma isEquivalent_setIntegral_Ioi_of_tendsto_iteratedDeriv_mgf {X : Ω → ℝ} {P : Measure Ω}
    (hX : Measurable X) {lamNeg lamPos : ℝ} (hneg : 0 < lamNeg)
    (hpos : 0 < lamPos) (hint : Set.Ioo (-lamNeg) lamPos ⊆ integrableExpSet X P)
    (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) {l : ℝ → ℝ} (hl_meas : Measurable l)
    (hl_sv : Asymptotics.IsSlowlyVarying l)
    (hmgf : Asymptotics.IsEquivalent (nhdsWithin 0 (Set.Ioi 0))
      (fun s ↦ iteratedDeriv n (mgf X P) (lamPos - s))
      (fun s ↦ s ^ (-ρ) * l s⁻¹)) :
    Asymptotics.IsEquivalent (nhdsWithin 0 (Set.Ioi 0))
      (fun s ↦ ∫ ω in {ω | 0 < X ω}, X ω ^ n * Real.exp ((lamPos - s) * X ω) ∂P)
      (fun s ↦ s ^ (-ρ) * l s⁻¹) := by
  have hint_int : Set.Ioo (-lamNeg) lamPos ⊆ interior (integrableExpSet X P) :=
    interior_maximal hint isOpen_Ioo
  have h0_int : (0 : ℝ) ∈ interior (integrableExpSet X P) := hint_int ⟨by linarith, hpos⟩
  have h_abs_int : Integrable (fun ω ↦ |X ω| ^ n) P :=
    integrable_pow_abs_of_mem_interior_integrableExpSet h0_int n
  let M : ℝ := ∫ ω in {ω | 0 < X ω}ᶜ, |X ω| ^ n ∂P
  let w : ℝ → ℝ := fun s ↦ s ^ (-ρ) * l s⁻¹
  have hw_top : Tendsto w (𝓝[>] (0 : ℝ)) atTop := by
    have h1 := (hl_sv.tendsto_rpow_mul_atTop hl_meas hρ).comp tendsto_inv_nhdsGT_zero
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    dsimp only [Function.comp_apply, w]
    rw [Real.inv_rpow hs.le, Real.rpow_neg hs.le]
  have hw_pos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < w s := hw_top.eventually (eventually_gt_atTop 0)
  have h_quot_mgf : Tendsto
      (fun s ↦ iteratedDeriv n (mgf X P) (lamPos - s) / w s) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (hw_pos.mono fun _ h ↦ h.ne')).mp hmgf
  have h_rem_lim : Tendsto
      (fun s ↦ (∫ ω in {ω | 0 < X ω}ᶜ, X ω ^ n * Real.exp ((lamPos - s) * X ω) ∂P) / w s)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := M)).div_atTop hw_top)
    have hIoo_mem : Set.Ioo (0 : ℝ) lamPos ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hpos
    filter_upwards [hIoo_mem, hw_pos] with s hs hws
    rw [norm_norm, norm_div, Real.norm_of_nonneg hws.le]
    refine div_le_div_of_nonneg_right ?_ hws.le
    have h_norm_le : ‖∫ ω in {ω | 0 < X ω}ᶜ, X ω ^ n * Real.exp ((lamPos - s) * X ω) ∂P‖ ≤ M := by
      refine norm_integral_le_of_norm_le h_abs_int.integrableOn ?_
      filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const hX).compl] with ω hω
      simp only [mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
      have hexp_le : Real.exp ((lamPos - s) * X ω) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by linarith [hs.2]) hω)
      nlinarith [pow_nonneg (abs_nonneg (X ω)) n]
    exact h_norm_le
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have h_diff := h_quot_mgf.sub h_rem_lim
  rw [sub_zero] at h_diff
  have hIoo_mem : Set.Ioo (0 : ℝ) lamPos ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hpos
  refine h_diff.congr' ?_
  filter_upwards [hIoo_mem] with s hs
  have hu_mem : lamPos - s ∈ Set.Ioo (-lamNeg) lamPos := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hu_int : lamPos - s ∈ interior (integrableExpSet X P) := hint_int hu_mem
  have hint_all : Integrable (fun ω ↦ X ω ^ n * Real.exp ((lamPos - s) * X ω)) P :=
    integrable_pow_mul_exp_of_mem_interior_integrableExpSet hu_int n
  rw [iteratedDeriv_mgf hu_int n]
  dsimp only [Pi.div_apply]
  change (∫ ω, X ω ^ n * Real.exp ((lamPos - s) * X ω) ∂P) / w s -
    (∫ ω in {ω | 0 < X ω}ᶜ, X ω ^ n * Real.exp ((lamPos - s) * X ω) ∂P) / w s =
    (∫ ω in {ω | 0 < X ω}, X ω ^ n * Real.exp ((lamPos - s) * X ω) ∂P) / w s
  rw [← integral_add_compl (measurableSet_lt measurable_const hX) hint_all, add_div,
    add_sub_cancel_right]

/-- Monotone density theorem (Landau–Karamata differentiation): if $U$ is monotone and
$\int_0^T U(t)\,dt \sim A T^{\rho + 1} L(T)$ with $\rho > 0, A > 0$, then
$U(T) \sim (\rho + 1) A T^\rho L(T)$. -/
private lemma isEquivalent_monotone_of_isEquivalent_primitive {U : ℝ → ℝ}
    (hU_mono : Monotone U) {ρ A : ℝ} (hρ : 0 < ρ) (hA : 0 < A)
    {l : ℝ → ℝ} (hl_sv : Asymptotics.IsSlowlyVarying l)
    (hI : (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, U t) ~[atTop] (fun T ↦ A * T ^ (ρ + 1) * l T)) :
    U ~[atTop] (fun T ↦ ((ρ + 1) * A) * T ^ ρ * l T) := by
  let I : ℝ → ℝ := fun T ↦ ∫ t in (0 : ℝ)..T, U t
  have h_denom_ne : ∀ᶠ T : ℝ in atTop, A * T ^ (ρ + 1) * l T ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hl_sv.eventually_ne_zero] with T hT hLT
    exact mul_ne_zero (mul_ne_zero hA.ne' (Real.rpow_pos_of_pos hT _).ne') hLT
  have hI_lim : Tendsto (fun T : ℝ ↦ I T / (A * T ^ (ρ + 1) * l T)) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one h_denom_ne).mp hI
  have h_ratio_scale : ∀ c : ℝ, 0 < c →
      Tendsto (fun T : ℝ ↦ (I (c * T) - I T) / (A * T ^ (ρ + 1) * l T))
        atTop (𝓝 (c ^ (ρ + 1) - 1)) := by
    intro c hc
    have h_map : Tendsto (fun T : ℝ ↦ c * T) atTop atTop := tendsto_id.const_mul_atTop hc
    have hIc : Tendsto (fun T : ℝ ↦ I (c * T) / (A * (c * T) ^ (ρ + 1) * l (c * T)))
        atTop (𝓝 1) := hI_lim.comp h_map
    have h_term1 : Tendsto (fun T : ℝ ↦ I (c * T) / (A * T ^ (ρ + 1) * l T))
        atTop (𝓝 (c ^ (ρ + 1))) := by
      have h_prod := (hIc.mul (hl_sv.tendsto_div hc)).const_mul (c ^ (ρ + 1))
      rw [mul_one, mul_one] at h_prod
      refine h_prod.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ), hl_sv.eventually_ne_zero,
        h_map.eventually hl_sv.eventually_ne_zero] with T hT hLT hLcT
      rw [Real.mul_rpow hc.le hT.le]
      field_simp [hA.ne', (Real.rpow_pos_of_pos hc _).ne',
        (Real.rpow_pos_of_pos hT _).ne', hLT, hLcT]
    refine (h_term1.sub hI_lim).congr' ?_
    filter_upwards with T
    rw [sub_div]
  have h_nhds_gt : ∀ᶠ c : ℝ in 𝓝[>] (1 : ℝ), 1 < c := self_mem_nhdsWithin
  have hU_lim : Tendsto (fun T : ℝ ↦ U T / (((ρ + 1) * A) * T ^ ρ * l T)) atTop (𝓝 1) := by
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have hd_rpow : HasDerivAt (fun x : ℝ ↦ x ^ (ρ + 1)) (ρ + 1) 1 := by
        simpa only [Real.one_rpow, mul_one] using
          Real.hasDerivAt_rpow_const (p := ρ + 1) (x := (1 : ℝ)) (Or.inl one_ne_zero)
      have h_slope_inv : Tendsto (fun c : ℝ ↦ ((1 - c ^ (-(ρ + 1))) / (1 - c⁻¹)) / (ρ + 1))
          (𝓝[>] (1 : ℝ)) (𝓝 1) := by
        have h_inv_tend : Tendsto (fun c : ℝ ↦ c⁻¹) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℝ)) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have hcont : Tendsto (fun c : ℝ ↦ c⁻¹) (𝓝 (1 : ℝ)) (𝓝 (1 : ℝ)⁻¹) :=
              (continuousAt_inv₀ one_ne_zero).tendsto
            rw [inv_one] at hcont
            exact hcont.mono_left nhdsWithin_le_nhds
          · filter_upwards [h_nhds_gt] with c hc
            exact ne_of_lt (inv_lt_one_of_one_lt₀ hc)
        have h1 := ((hasDerivAt_iff_tendsto_slope.mp hd_rpow).comp h_inv_tend).div_const (ρ + 1)
        rw [div_self (by linarith)] at h1
        refine h1.congr' ?_
        filter_upwards [h_nhds_gt] with c hc
        simp only [Function.comp_apply, slope_def_field, Real.one_rpow]
        rw [Real.inv_rpow (zero_lt_one.trans hc).le, Real.rpow_neg (zero_lt_one.trans hc).le]
        have h1c : 1 - c⁻¹ = -(c⁻¹ - 1) := by ring
        have h1p : 1 - (c ^ (ρ + 1))⁻¹ = -((c ^ (ρ + 1))⁻¹ - 1) := by ring
        rw [h1c, h1p, neg_div_neg_eq]
      obtain ⟨c, hc1, hc_gt⟩ := (h_nhds_gt.and (h_slope_inv.eventually (lt_mem_nhds ha))).exists
      have hc0 : 0 < c := zero_lt_one.trans hc1
      have hcinv0 : 0 < c⁻¹ := inv_pos.mpr hc0
      have hcinv_lt : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc1
      have h_diff_inv : Tendsto
          (fun T : ℝ ↦ ((I T - I (c⁻¹ * T)) / (A * T ^ (ρ + 1) * l T)) /
            ((1 - c⁻¹) * (ρ + 1))) atTop
          (𝓝 (((1 - c ^ (-(ρ + 1))) / (1 - c⁻¹)) / (ρ + 1))) := by
        have h_eq_lim :
            Tendsto (fun T : ℝ ↦ (I T - I (c⁻¹ * T)) / (A * T ^ (ρ + 1) * l T))
              atTop (𝓝 (1 - c ^ (-(ρ + 1)))) := by
          have h_neg := (h_ratio_scale c⁻¹ hcinv0).neg
          rw [neg_sub, Real.inv_rpow hc0.le] at h_neg
          rw [Real.rpow_neg hc0.le]
          refine h_neg.congr fun T ↦ ?_
          rw [← neg_div, neg_sub]
        have h_div := h_eq_lim.div_const ((1 - c⁻¹) * (ρ + 1))
        rw [← div_div] at h_div
        refine h_div.congr fun T ↦ ?_
        ring
      filter_upwards [eventually_gt_atTop (0 : ℝ), hl_sv.eventually_pos,
        h_diff_inv.eventually (lt_mem_nhds hc_gt)] with T hT hLT hT_gt
      refine hT_gt.trans_le ?_
      have h_int_sub : I T - I (c⁻¹ * T) = ∫ t in (c⁻¹ * T)..T, U t := by
        dsimp only [I]
        rw [sub_eq_iff_eq_add', intervalIntegral.integral_add_adjacent_intervals
          (hU_mono.intervalIntegrable (μ := volume)) (hU_mono.intervalIntegrable (μ := volume))]
      have h_int_le : I T - I (c⁻¹ * T) ≤ (T - c⁻¹ * T) * U T := by
        rw [h_int_sub]
        have hle : c⁻¹ * T ≤ T := by nlinarith
        have h_mono := intervalIntegral.integral_mono_on hle
          (hU_mono.intervalIntegrable (μ := volume))
          intervalIntegrable_const fun t ht ↦ hU_mono ht.2
        rwa [intervalIntegral.integral_const, smul_eq_mul] at h_mono
      have h_lhs_pos : 0 < (1 - c⁻¹) * (ρ + 1) := mul_pos (sub_pos.mpr hcinv_lt) (by linarith)
      have h_AT_pos : 0 < A * T ^ (ρ + 1) * l T :=
        mul_pos (mul_pos hA (Real.rpow_pos_of_pos hT _)) hLT
      have h_T_rpow : T ^ (ρ + 1) = T ^ ρ * T := Real.rpow_add_one hT.ne' ρ
      have h_div_le : (I T - I (c⁻¹ * T)) / (A * T ^ (ρ + 1) * l T) ≤
          ((1 - c⁻¹) * T * U T) / (A * T ^ (ρ + 1) * l T) :=
        div_le_div_of_nonneg_right (by linarith) h_AT_pos.le
      have h_simp : (((1 - c⁻¹) * T * U T) / (A * T ^ (ρ + 1) * l T)) /
          ((1 - c⁻¹) * (ρ + 1)) = U T / (((ρ + 1) * A) * T ^ ρ * l T) := by
        rw [h_T_rpow]
        field_simp [(sub_ne_zero.mpr hcinv_lt.ne'), (by linarith : ρ + 1 ≠ 0),
          hA.ne', hT.ne', (Real.rpow_pos_of_pos hT ρ).ne', hLT.ne']
      rw [← h_simp]
      exact div_le_div_of_nonneg_right h_div_le h_lhs_pos.le
    · have hd_rpow : HasDerivAt (fun x : ℝ ↦ x ^ (ρ + 1)) (ρ + 1) 1 := by
        simpa only [Real.one_rpow, mul_one] using
          Real.hasDerivAt_rpow_const (p := ρ + 1) (x := (1 : ℝ)) (Or.inl one_ne_zero)
      have h_slope : Tendsto (fun c : ℝ ↦ ((c ^ (ρ + 1) - 1) / (c - 1)) / (ρ + 1))
          (𝓝[>] (1 : ℝ)) (𝓝 1) := by
        have h1 := ((hasDerivAt_iff_tendsto_slope.mp hd_rpow).mono_left
          (nhdsWithin_mono 1 (fun (x : ℝ) (hc : x ∈ Set.Ioi (1 : ℝ)) ↦ ne_of_gt hc))).div_const
            (ρ + 1)
        rw [div_self (by linarith)] at h1
        refine h1.congr' ?_
        filter_upwards [h_nhds_gt] with c _
        simp only [slope_def_field, Real.one_rpow]
      obtain ⟨c, hc1, hc_lt⟩ := (h_nhds_gt.and (h_slope.eventually (gt_mem_nhds hb))).exists
      have hc0 : 0 < c := zero_lt_one.trans hc1
      have h_div_lim : Tendsto
          (fun T : ℝ ↦ ((I (c * T) - I T) / (A * T ^ (ρ + 1) * l T)) / ((c - 1) * (ρ + 1)))
          atTop (𝓝 (((c ^ (ρ + 1) - 1) / (c - 1)) / (ρ + 1))) := by
        have h1 := (h_ratio_scale c hc0).div_const ((c - 1) * (ρ + 1))
        rw [← div_div] at h1
        refine h1.congr fun T ↦ ?_
        ring
      filter_upwards [eventually_gt_atTop (0 : ℝ), hl_sv.eventually_pos,
        h_div_lim.eventually (gt_mem_nhds hc_lt)] with T hT hLT hT_lt
      refine lt_of_le_of_lt ?_ hT_lt
      have h_int_sub : I (c * T) - I T = ∫ t in T..(c * T), U t := by
        dsimp only [I]
        rw [sub_eq_iff_eq_add', intervalIntegral.integral_add_adjacent_intervals
          (hU_mono.intervalIntegrable (μ := volume)) (hU_mono.intervalIntegrable (μ := volume))]
      have h_int_ge : (c - 1) * T * U T ≤ I (c * T) - I T := by
        rw [h_int_sub]
        have hle : T ≤ c * T := by nlinarith
        have h_mono := intervalIntegral.integral_mono_on hle intervalIntegrable_const
          (hU_mono.intervalIntegrable (μ := volume)) fun t ht ↦ hU_mono ht.1
        rw [intervalIntegral.integral_const, smul_eq_mul] at h_mono
        nlinarith
      have h_AT_pos : 0 < A * T ^ (ρ + 1) * l T :=
        mul_pos (mul_pos hA (Real.rpow_pos_of_pos hT _)) hLT
      have h_rhs_pos : 0 < (c - 1) * (ρ + 1) := mul_pos (sub_pos.mpr hc1) (by linarith)
      have h_div_ge : ((c - 1) * T * U T) / (A * T ^ (ρ + 1) * l T) ≤
          (I (c * T) - I T) / (A * T ^ (ρ + 1) * l T) :=
        div_le_div_of_nonneg_right h_int_ge h_AT_pos.le
      have h_T_rpow : T ^ (ρ + 1) = T ^ ρ * T := Real.rpow_add_one hT.ne' ρ
      have h_simp : (((c - 1) * T * U T) / (A * T ^ (ρ + 1) * l T)) /
          ((c - 1) * (ρ + 1)) = U T / (((ρ + 1) * A) * T ^ ρ * l T) := by
        rw [h_T_rpow]
        field_simp [(sub_ne_zero.mpr (ne_of_gt hc1)), (by linarith : ρ + 1 ≠ 0),
          hA.ne', hT.ne', (Real.rpow_pos_of_pos hT ρ).ne', hLT.ne']
      rw [← h_simp]
      exact div_le_div_of_nonneg_right h_div_ge h_rhs_pos.le
  exact Asymptotics.isEquivalent_of_tendsto_one hU_lim

/-- For a Borel measurable slowly varying function $l$, $\log l(\kappa) / \kappa \to 0$ as
$\kappa \to +\infty$ by Potter's bound. -/
private lemma tendsto_log_slowlyVarying_div_atTop {l : ℝ → ℝ}
    (hl_sv : Asymptotics.IsSlowlyVarying l) (hl_meas : Measurable l) :
    Tendsto (fun κ : ℝ ↦ Real.log (l κ) / κ) atTop (𝓝 0) := by
  obtain ⟨T, hT, hl_pos, hpot⟩ := hl_sv.exists_potter_bound hl_meas one_lt_two zero_lt_one
  let c₁ : ℝ := T * l T / 2
  let c₂ : ℝ := 2 * l T / T
  have hc₁ : 0 < c₁ := div_pos (mul_pos hT (hl_pos T le_rfl)) two_pos
  have hc₂ : 0 < c₂ := div_pos (mul_pos two_pos (hl_pos T le_rfl)) hT
  have h_lo : Tendsto (fun κ : ℝ ↦ Real.log c₁ / κ - Real.log κ / κ) atTop (𝓝 0) := by
    have h1 := (tendsto_const_div_atTop (Real.log c₁)).sub tendsto_log_div_atTop
    rwa [sub_zero] at h1
  have h_hi : Tendsto (fun κ : ℝ ↦ Real.log c₂ / κ + Real.log κ / κ) atTop (𝓝 0) := by
    have h1 := (tendsto_const_div_atTop (Real.log c₂)).add tendsto_log_div_atTop
    rwa [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo h_hi ?_ ?_
  · filter_upwards [eventually_ge_atTop (max T 1)] with κ hκ
    have hκT : T ≤ κ := (le_max_left T 1).trans hκ
    have hκ1 : 1 ≤ κ := (le_max_right T 1).trans hκ
    have hκ0 : 0 < κ := zero_lt_one.trans_le hκ1
    have h_pot_lo := hpot κ hκT T le_rfl
    have hTκ_pos : 0 < T / κ := div_pos hT hκ0
    rw [Asymptotics.max_rpow_eq_of_le_one hTκ_pos ((div_le_one hκ0).mpr hκT) zero_lt_one,
      Real.rpow_neg_one, inv_div] at h_pot_lo
    have h_l_lo : c₁ * κ⁻¹ ≤ l κ := by
      have h1 := (div_le_iff₀ (hl_pos κ hκT)).mp h_pot_lo
      dsimp only [c₁]
      rw [← div_eq_mul_inv, div_le_iff₀ hκ0]
      have h2 : 2 * (κ / T) * l κ * T = l κ * 2 * κ := by field_simp [hT.ne']
      have h3 : l T * T ≤ 2 * (κ / T) * l κ * T := mul_le_mul_of_nonneg_right h1 hT.le
      linarith
    have hlog := Real.log_le_log (mul_pos hc₁ (inv_pos.mpr hκ0)) h_l_lo
    rw [Real.log_mul hc₁.ne' (inv_ne_zero hκ0.ne'), Real.log_inv] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hκ0.le
    rwa [add_div, neg_div] at hdiv
  · filter_upwards [eventually_ge_atTop (max T 1)] with κ hκ
    have hκT : T ≤ κ := (le_max_left T 1).trans hκ
    have hκ1 : 1 ≤ κ := (le_max_right T 1).trans hκ
    have hκ0 : 0 < κ := zero_lt_one.trans_le hκ1
    have h_pot_hi := hpot T le_rfl κ hκT
    rw [Asymptotics.max_rpow_eq_of_one_le ((one_le_div hT).mpr hκT) zero_lt_one,
      Real.rpow_one] at h_pot_hi
    have h_l_hi : l κ ≤ c₂ * κ := by
      have h1 := (div_le_iff₀ (hl_pos T le_rfl)).mp h_pot_hi
      dsimp only [c₂]
      calc l κ ≤ 2 * (κ / T) * l T := h1
        _ = 2 * l T / T * κ := by ring
    have hlog := Real.log_le_log (hl_pos κ hκT) h_l_hi
    rw [Real.log_mul hc₂.ne' hκ0.ne'] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hκ0.le
    rwa [add_div] at hdiv

/-- Measurable specialization of Benaim–Friz Criterion 1 for the right tail. -/
private lemma isEquivalent_log_measureReal_Ioi_of_measurable {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Measurable X) {lamNeg lamPos : ℝ} (hneg : 0 < lamNeg)
    (hpos : 0 < lamPos) (hint : Set.Ioo (-lamNeg) lamPos ⊆ integrableExpSet X P)
    (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) {l : ℝ → ℝ} (hl_meas : Measurable l)
    (hl_sv : Asymptotics.IsSlowlyVarying l)
    (hmgf : Asymptotics.IsEquivalent (nhdsWithin 0 (Set.Ioi 0))
      (fun s ↦ iteratedDeriv n (mgf X P) (lamPos - s))
      (fun s ↦ s ^ (-ρ) * l s⁻¹)) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun κ ↦ Real.log (P.real {ω | κ < X ω}))
      (fun κ ↦ -lamPos * κ) := by
  let U : ℝ → ℝ := posUpperTruncMoment X P n lamPos
  have hU_mono : Monotone U := posUpperTruncMoment_monotone hX n hpos
  have hU_nonneg : ∀ t, 0 ≤ U t := posUpperTruncMoment_nonneg hX P n lamPos
  have hint_int : Set.Ioo (-lamNeg) lamPos ⊆ interior (integrableExpSet X P) :=
    interior_maximal hint isOpen_Ioo
  have h_pos_eq := isEquivalent_setIntegral_Ioi_of_tendsto_iteratedDeriv_mgf
    hX hneg hpos hint n hρ hl_meas hl_sv hmgf
  have h_lap_eq : (fun s : ℝ ↦ ∫ t in Ioi 0, Real.exp (-s * t) * U t) ~[𝓝[>] 0]
      (fun s ↦ 1 * s ^ (-(ρ + 1)) * l s⁻¹) := by
    have h_div_s : (fun s : ℝ ↦
        (∫ ω in {ω | 0 < X ω}, X ω ^ n * Real.exp ((lamPos - s) * X ω) ∂P) / s) ~[𝓝[>] 0]
        (fun s ↦ (s ^ (-ρ) * l s⁻¹) / s) :=
      h_pos_eq.div (EventuallyEq.refl _ _).isEquivalent
    have hIoo_mem : Set.Ioo (0 : ℝ) lamPos ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hpos
    have h_div_s' : (fun s : ℝ ↦ ∫ t in Ioi 0, Real.exp (-s * t) * U t) ~[𝓝[>] 0]
        (fun s ↦ (s ^ (-ρ) * l s⁻¹) / s) := by
      refine h_div_s.congr' ?_ (EventuallyEq.refl _ _)
      filter_upwards [hIoo_mem] with s hs
      have hu_mem : lamPos - s ∈ Set.Ioo (-lamNeg) lamPos :=
        ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hint_u : Integrable (fun ω ↦ X ω ^ n * Real.exp ((lamPos - s) * X ω)) P :=
        integrable_pow_mul_exp_of_mem_interior_integrableExpSet (hint_int hu_mem) n
      dsimp only [Pi.sub_apply, Pi.div_apply]
      rw [(setIntegral_Ioi_pow_mul_exp_eq_mul_laplace hX n hs.1 hs.2 hint_u.integrableOn).2,
        mul_div_cancel_left₀ _ hs.1.ne']
    refine h_div_s'.trans (EventuallyEq.isEquivalent ?_)
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [one_mul, neg_add, Real.rpow_add hs, Real.rpow_neg_one]
    ring
  have hI_eq := hl_sv.isEquivalent_integral_of_isEquivalent_laplace
    (by linarith : 0 ≤ ρ + 1) zero_lt_one
    ((hU_mono.locallyIntegrable (μ := volume)).locallyIntegrableOn (s := Ici 0))
    (fun s hs ↦ integrableOn_exp_mul_posUpperTruncMoment hX n hneg hpos hint hs)
    (fun t _ ↦ hU_nonneg t) h_lap_eq
  have hA_pos : 0 < 1 / Real.Gamma (ρ + 1 + 1) :=
    div_pos zero_lt_one (Real.Gamma_pos_of_pos (by linarith))
  have hU_eq := isEquivalent_monotone_of_isEquivalent_primitive
    hU_mono hρ hA_pos hl_sv hI_eq
  let C₀ : ℝ := (ρ + 1) * (1 / Real.Gamma (ρ + 1 + 1))
  have hC₀_pos : 0 < C₀ := mul_pos (by linarith) hA_pos
  have hU_denom_ne : ∀ᶠ T : ℝ in atTop, C₀ * T ^ ρ * l T ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hl_sv.eventually_ne_zero] with T hT hLT
    exact mul_ne_zero (mul_ne_zero hC₀_pos.ne' (Real.rpow_pos_of_pos hT ρ).ne') hLT
  have hU_lim : Tendsto (fun T : ℝ ↦ U T / (C₀ * T ^ ρ * l T)) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hU_denom_ne).mp hU_eq
  have h_diff_lower : ∀ η : ℝ, 0 < η →
      ∀ᶠ κ : ℝ in atTop, (C₀ * ((1 + η) ^ ρ - 1) / 2) * κ ^ ρ * l κ ≤
        U ((1 + η) * κ) - U κ := by
    intro η hη
    let c : ℝ := 1 + η
    have hc1 : 1 < c := by linarith
    have hc0 : 0 < c := zero_lt_one.trans hc1
    have h_map : Tendsto (fun κ : ℝ ↦ c * κ) atTop atTop := tendsto_id.const_mul_atTop hc0
    have h_term1 : Tendsto (fun κ : ℝ ↦ U (c * κ) / (C₀ * κ ^ ρ * l κ))
        atTop (𝓝 (c ^ ρ)) := by
      have h_prod := ((hU_lim.comp h_map).mul (hl_sv.tendsto_div hc0)).const_mul (c ^ ρ)
      rw [mul_one, mul_one] at h_prod
      refine h_prod.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ), hl_sv.eventually_ne_zero,
        h_map.eventually hl_sv.eventually_ne_zero] with κ hκ hLκ hLcκ
      dsimp only [Function.comp_apply]
      rw [Real.mul_rpow hc0.le hκ.le]
      field_simp [hC₀_pos.ne', (Real.rpow_pos_of_pos hc0 ρ).ne',
        (Real.rpow_pos_of_pos hκ ρ).ne', hLκ, hLcκ]
    have h_diff_lim : Tendsto (fun κ : ℝ ↦ (U (c * κ) - U κ) / (C₀ * κ ^ ρ * l κ))
        atTop (𝓝 (c ^ ρ - 1)) := by
      refine (h_term1.sub hU_lim).congr' ?_
      filter_upwards with κ; rw [sub_div]
    have h_gap_pos : 0 < c ^ ρ - 1 := sub_pos.mpr (Real.one_lt_rpow hc1 hρ)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hl_sv.eventually_pos,
      h_diff_lim.eventually (lt_mem_nhds (half_lt_self h_gap_pos))] with κ hκ hLκ h_gt
    have h_denom_pos : 0 < C₀ * κ ^ ρ * l κ :=
      mul_pos (mul_pos hC₀_pos (Real.rpow_pos_of_pos hκ ρ)) hLκ
    have h1 := (lt_div_iff₀ h_denom_pos).mp h_gt
    calc (C₀ * ((1 + η) ^ ρ - 1) / 2) * κ ^ ρ * l κ
        = (c ^ ρ - 1) / 2 * (C₀ * κ ^ ρ * l κ) := by dsimp only [c]; ring
      _ ≤ U (c * κ) - U κ := h1.le
  have htail_pos : ∀ κ : ℝ, 0 < P.real {ω | κ < X ω} := by
    obtain ⟨κ₁, hκ₁⟩ := eventually_atTop.mp
      ((eventually_gt_atTop (0 : ℝ)).and (hl_sv.eventually_pos.and (h_diff_lower 1 zero_lt_one)))
    intro κ₀
    let κ : ℝ := max κ₀ κ₁
    obtain ⟨hκ_pos, hLκ_pos, h_low⟩ := hκ₁ κ (le_max_right κ₀ κ₁)
    have h_lhs_pos : 0 < (C₀ * ((1 + 1) ^ ρ - 1) / 2) * κ ^ ρ * l κ := by
      have h2ρ : 0 < (1 + (1 : ℝ)) ^ ρ - 1 :=
        sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 1 + 1) hρ)
      exact mul_pos (mul_pos (div_pos (mul_pos hC₀_pos h2ρ) two_pos)
        (Real.rpow_pos_of_pos hκ_pos ρ)) hLκ_pos
    have h_up := posUpperTruncMoment_sub_le (P := P) hX n hpos hκ_pos zero_lt_one
    have h_prod_pos : 0 < ((1 + 1) * κ) ^ n * Real.exp (lamPos * ((1 + 1) * κ)) *
        P.real {ω | κ < X ω} := lt_of_lt_of_le (h_lhs_pos.trans_le h_low) h_up
    have hPκ_pos : 0 < P.real {ω | κ < X ω} :=
      pos_of_mul_pos_right h_prod_pos (by positivity)
    exact hPκ_pos.trans_le (measureReal_mono fun _ hω ↦ lt_of_le_of_lt (le_max_left κ₀ κ₁) hω)
  refine Asymptotics.isEquivalent_of_tendsto_one (tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩)
  · let δ : ℝ := (1 - a) / 2
    have hδ : 0 < δ := div_pos (sub_pos.mpr ha) two_pos
    let r : ℝ := lamPos * (1 - δ)
    have hr : r < lamPos := by dsimp only [r]; nlinarith
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      limsup_log_measureReal_Ioi_div_le_neg (X := X) (P := P) hneg hpos hint htail_pos hr]
      with κ hκ h_le
    have h_eq : Real.log (P.real {ω | κ < X ω}) / (-lamPos * κ) =
        -(Real.log (P.real {ω | κ < X ω}) / κ) / lamPos := by
      field_simp [hpos.ne', hκ.ne']
    change a < Real.log (P.real {ω | κ < X ω}) / (-lamPos * κ)
    rw [h_eq]
    have h1 : r / lamPos ≤ -(Real.log (P.real {ω | κ < X ω}) / κ) / lamPos := by
      rw [div_le_div_iff_of_pos_right hpos]; linarith
    have h2 : r / lamPos = 1 - δ := by dsimp only [r]; field_simp [hpos.ne']
    dsimp only [δ] at h2
    linarith
  · let η : ℝ := (b - 1) / 3
    have hη : 0 < η := div_pos (sub_pos.mpr hb) (by norm_num)
    let c_low : ℝ := C₀ * ((1 + η) ^ ρ - 1) / 2
    have hc_low : 0 < c_low :=
      div_pos (mul_pos hC₀_pos (sub_pos.mpr (Real.one_lt_rpow (by linarith) hρ))) two_pos
    have hlog_shift : Tendsto (fun κ : ℝ ↦ Real.log ((1 + η) * κ) / κ) atTop (𝓝 0) := by
      have h1 := (tendsto_const_div_atTop (Real.log (1 + η))).add tendsto_log_div_atTop
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with κ hκ
      rw [Real.log_mul (by linarith) hκ.ne', add_div]
    have h_err_lim : Tendsto (fun κ : ℝ ↦
        (Real.log c_low + ρ * Real.log κ + Real.log (l κ) -
          (n : ℝ) * Real.log ((1 + η) * κ)) / κ) atTop (𝓝 0) := by
      have h1 := (((tendsto_const_div_atTop (Real.log c_low)).add
        (tendsto_log_div_atTop.const_mul ρ)).add
        (tendsto_log_slowlyVarying_div_atTop hl_sv hl_meas)).sub
        (hlog_shift.const_mul (n : ℝ))
      simp only [mul_zero, add_zero, sub_zero] at h1
      refine h1.congr fun κ ↦ ?_
      ring
    filter_upwards [eventually_gt_atTop (0 : ℝ), hl_sv.eventually_pos, h_diff_lower η hη,
      h_err_lim.eventually (lt_mem_nhds (neg_lt_zero.mpr (mul_pos hpos (half_pos hη))))]
      with κ hκ hLκ hU_low h_err
    have h_up := posUpperTruncMoment_sub_le (P := P) hX n hpos hκ hη
    have h_chain : c_low * κ ^ ρ * l κ ≤
        ((1 + η) * κ) ^ n * Real.exp (lamPos * ((1 + η) * κ)) * P.real {ω | κ < X ω} :=
      hU_low.trans h_up
    have h_lhs_pos : 0 < c_low * κ ^ ρ * l κ :=
      mul_pos (mul_pos hc_low (Real.rpow_pos_of_pos hκ ρ)) hLκ
    have hlog := Real.log_le_log h_lhs_pos h_chain
    rw [Real.log_mul (mul_ne_zero (pow_ne_zero n (by positivity)) (Real.exp_ne_zero _))
        (htail_pos κ).ne',
      Real.log_mul (pow_ne_zero n (by positivity)) (Real.exp_ne_zero _),
      Real.log_pow, Real.log_exp,
      Real.log_mul (mul_ne_zero hc_low.ne' (Real.rpow_pos_of_pos hκ ρ).ne') hLκ.ne',
      Real.log_mul hc_low.ne' (Real.rpow_pos_of_pos hκ ρ).ne',
      Real.log_rpow hκ] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hκ.le
    have h_exp_eq : (lamPos * ((1 + η) * κ)) / κ = lamPos * (1 + η) := by
      field_simp [hκ.ne']
    have h_lower_div : -lamPos * (1 + 2 * η) ≤ Real.log (P.real {ω | κ < X ω}) / κ := by
      simp only [add_div] at hdiv
      rw [h_exp_eq] at hdiv
      have h_err' : -(lamPos * (η / 2)) <
          Real.log c_low / κ + ρ * Real.log κ / κ + Real.log (l κ) / κ -
            (n : ℝ) * Real.log ((1 + η) * κ) / κ := by
        refine lt_of_lt_of_eq h_err ?_
        ring
      nlinarith [mul_pos hpos hη]
    have h_eq : Real.log (P.real {ω | κ < X ω}) / (-lamPos * κ) =
        -(Real.log (P.real {ω | κ < X ω}) / κ) / lamPos := by
      field_simp [hpos.ne', hκ.ne']
    change Real.log (P.real {ω | κ < X ω}) / (-lamPos * κ) < b
    rw [h_eq]
    have h_ub : -(Real.log (P.real {ω | κ < X ω}) / κ) / lamPos ≤ 1 + 2 * η := by
      rw [div_le_iff₀ hpos]
      have hmul := mul_le_mul_of_nonneg_left h_lower_div hpos.le
      nlinarith
    dsimp only [η] at h_ub
    linarith

private lemma iteratedDeriv_comp_neg (f : ℝ → ℝ) (n : ℕ) (u : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ f (-t)) u = (-1 : ℝ) ^ n * iteratedDeriv n f (-u) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have h1 : deriv (iteratedDeriv n (fun t : ℝ ↦ f (-t))) u =
        deriv (fun t : ℝ ↦ (-1 : ℝ) ^ n * iteratedDeriv n f (-t)) u := by
      congr 1; ext t; exact ih t
    rw [h1, deriv_const_mul_field]
    have h2 : deriv (fun t : ℝ ↦ iteratedDeriv n f (-t)) u =
        -deriv (iteratedDeriv n f) (-u) := by
      simpa using (deriv_comp_neg (iteratedDeriv n f) u)
    rw [h2]; ring

end TauberianHelpers

section MainTheorems

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Benaim–Friz Criterion 1 (right tail)**: if the MGF of $X$ is finite on
$(-\lambda_-, \lambda_+)$ with $\lambda_-, \lambda_+ > 0$ and
$s \mapsto M^{(n)}(\lambda_+ - s)$ is regularly varying of index $-\rho < 0$ at $0^+$ with
Borel measurable slowly varying factor $l(s^{-1})$, then
$\log \mathbb{P}(X > \kappa) \sim -\lambda_+ \kappa$ as $\kappa \to +\infty$. -/
theorem isEquivalent_log_measureReal_Ioi_of_tendsto_iteratedDeriv_mgf
    {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {lamNeg lamPos : ℝ} (hneg : 0 < lamNeg) (hpos : 0 < lamPos)
    (hint : Set.Ioo (-lamNeg) lamPos ⊆ integrableExpSet X P)
    (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) {l : ℝ → ℝ} (hl_meas : Measurable l)
    (hl_sv : Asymptotics.IsSlowlyVarying l)
    (hmgf : Asymptotics.IsEquivalent (nhdsWithin 0 (Set.Ioi 0))
      (fun s ↦ iteratedDeriv n (mgf X P) (lamPos - s))
      (fun s ↦ s ^ (-ρ) * l s⁻¹)) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun κ ↦ Real.log (P.real {ω | κ < X ω}))
      (fun κ ↦ -lamPos * κ) := by
  have hint_int : Set.Ioo (-lamNeg) lamPos ⊆ interior (integrableExpSet X P) :=
    interior_maximal hint isOpen_Ioo
  have hX_ae : AEMeasurable X P :=
    aemeasurable_of_mem_interior_integrableExpSet (hint_int ⟨by linarith, hpos⟩)
  let Y : Ω → ℝ := hX_ae.mk X
  have hXY : X =ᵐ[P] Y := hX_ae.ae_eq_mk
  have hintY : Set.Ioo (-lamNeg) lamPos ⊆ integrableExpSet Y P := by
    intro t ht
    refine (hint ht).congr ?_
    filter_upwards [hXY] with ω hω
    simp [hω]
  have hmgf_eq : mgf X P = mgf Y P := by
    ext t; exact mgf_congr hXY
  have hres := isEquivalent_log_measureReal_Ioi_of_measurable
    hX_ae.measurable_mk hneg hpos hintY n hρ hl_meas hl_sv (hmgf_eq ▸ hmgf)
  refine hres.congr' (Filter.Eventually.of_forall fun κ ↦ ?_) (EventuallyEq.refl _ _)
  dsimp only [Pi.sub_apply]
  congr 2
  refine measureReal_congr ?_
  filter_upwards [hXY] with ω hω
  rw [hω]

/-- **Benaim–Friz Criterion 1 (left tail)**: if the MGF of $X$ is finite on
$(-\lambda_-, \lambda_+)$ with $\lambda_-, \lambda_+ > 0$ and
$s \mapsto (-1)^n M^{(n)}(-(\lambda_- - s))$ is regularly varying of index $-\rho < 0$ at $0^+$
with Borel measurable slowly varying factor $l(s^{-1})$, then
$\log \mathbb{P}(X \le -\kappa) \sim -\lambda_- \kappa$ as $\kappa \to +\infty$. -/
theorem isEquivalent_log_measureReal_Iic_neg_of_tendsto_iteratedDeriv_mgf
    {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {lamNeg lamPos : ℝ} (hneg : 0 < lamNeg) (hpos : 0 < lamPos)
    (hint : Set.Ioo (-lamNeg) lamPos ⊆ integrableExpSet X P)
    (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) {l : ℝ → ℝ} (hl_meas : Measurable l)
    (hl_sv : Asymptotics.IsSlowlyVarying l)
    (hmgf : Asymptotics.IsEquivalent (nhdsWithin 0 (Set.Ioi 0))
      (fun s ↦ (-1 : ℝ) ^ n * iteratedDeriv n (mgf X P) (-(lamNeg - s)))
      (fun s ↦ s ^ (-ρ) * l s⁻¹)) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun κ ↦ Real.log (P.real {ω | X ω ≤ -κ}))
      (fun κ ↦ -lamNeg * κ) := by
  have hint_neg : Set.Ioo (-lamPos) lamNeg ⊆ integrableExpSet (-X) P := by
    intro t ht
    have h1 : -t ∈ integrableExpSet X P := hint ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h_eq : (fun ω ↦ Real.exp (t * (-X) ω)) = (fun ω ↦ Real.exp (-t * X ω)) := by
      ext ω; simp [mul_neg, neg_mul]
    rw [integrableExpSet, Set.mem_ofPred_eq, h_eq]
    exact h1
  have hmgf_neg : Asymptotics.IsEquivalent (nhdsWithin 0 (Set.Ioi 0))
      (fun s ↦ iteratedDeriv n (mgf (-X) P) (lamNeg - s))
      (fun s ↦ s ^ (-ρ) * l s⁻¹) := by
    have hfn : mgf (-X) P = fun t : ℝ ↦ mgf X P (-t) := by
      ext t; exact mgf_neg
    rw [hfn]
    exact hmgf.congr' (Filter.Eventually.of_forall fun s ↦ by
      dsimp only [Pi.sub_apply]
      rw [iteratedDeriv_comp_neg]) (EventuallyEq.refl _ _)
  have h_right := isEquivalent_log_measureReal_Ioi_of_tendsto_iteratedDeriv_mgf
    hpos hneg hint_neg n hρ hl_meas hl_sv hmgf_neg
  have h_denom_ne : ∀ᶠ κ : ℝ in atTop, -lamNeg * κ ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with κ hκ
    exact mul_ne_zero (neg_ne_zero.mpr hneg.ne') hκ.ne'
  have h_lim_gt : Tendsto (fun κ : ℝ ↦ Real.log (P.real {ω | κ < -X ω}) / (-lamNeg * κ))
      atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one h_denom_ne).mp h_right
  have h_lim_shift : Tendsto
      (fun κ : ℝ ↦ Real.log (P.real {ω | κ - 1 < -X ω}) / (-lamNeg * κ))
      atTop (𝓝 1) := by
    have h_sub1 : Tendsto (fun κ : ℝ ↦ κ - 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-1) tendsto_id
    have h_ratio : Tendsto (fun κ : ℝ ↦ (-lamNeg * (κ - 1)) / (-lamNeg * κ)) atTop (𝓝 1) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with κ hκ
      field_simp [hneg.ne', hκ.ne']
    have h_prod := (h_lim_gt.comp h_sub1).mul h_ratio
    rw [mul_one] at h_prod
    refine h_prod.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with κ hκ
    have hne : -lamNeg * (κ - 1) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr hneg.ne') (sub_ne_zero.mpr hκ.ne')
    dsimp only [Function.comp_apply]
    rw [div_mul_div_cancel₀ hne]
  refine Asymptotics.isEquivalent_of_tendsto_one
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lim_shift h_lim_gt ?_ ?_)
  · filter_upwards [eventually_gt_atTop (1 : ℝ),
      h_lim_shift.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      h_lim_gt.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with κ hκ _ h_pos_gt
    have h_neg_d : -lamNeg * κ < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hneg) (by linarith)
    have h_pos_d : 0 < lamNeg * κ := mul_pos hneg (by linarith)
    have h_log_neg_gt : Real.log (P.real {ω | κ < -X ω}) < 0 := by
      have h1 := (lt_div_iff_of_neg h_neg_d).mp h_pos_gt
      nlinarith
    have hP_gt_pos : 0 < P.real {ω | κ < -X ω} := by
      refine lt_of_le_of_ne measureReal_nonneg fun h0 ↦ ?_
      rw [← h0, Real.log_zero] at h_log_neg_gt
      exact lt_irrefl 0 h_log_neg_gt
    have hP_pos' : 0 < P.real {ω | X ω ≤ -κ} :=
      hP_gt_pos.trans_le (measureReal_mono fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω ⊢; linarith)
    have hP_le : P.real {ω | X ω ≤ -κ} ≤ P.real {ω | κ - 1 < -X ω} :=
      measureReal_mono fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
    have hlog_le := Real.log_le_log hP_pos' hP_le
    calc Real.log (P.real {ω | κ - 1 < -X ω}) / (-lamNeg * κ)
        = -(Real.log (P.real {ω | κ - 1 < -X ω}) / (lamNeg * κ)) := by ring
      _ ≤ -(Real.log (P.real {ω | X ω ≤ -κ}) / (lamNeg * κ)) :=
          neg_le_neg (div_le_div_of_nonneg_right hlog_le h_pos_d.le)
      _ = Real.log (P.real {ω | X ω ≤ -κ}) / (-lamNeg * κ) := by ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ),
      h_lim_gt.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with κ hκ h_pos_q
    have h_neg_d : -lamNeg * κ < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hneg) hκ
    have h_pos_d : 0 < lamNeg * κ := mul_pos hneg hκ
    have h_log_neg : Real.log (P.real {ω | κ < -X ω}) < 0 := by
      have h1 := (lt_div_iff_of_neg h_neg_d).mp h_pos_q
      nlinarith
    have hP_pos : 0 < P.real {ω | κ < -X ω} := by
      refine lt_of_le_of_ne measureReal_nonneg fun h0 ↦ ?_
      rw [← h0, Real.log_zero] at h_log_neg
      exact lt_irrefl 0 h_log_neg
    have hP_le : P.real {ω | κ < -X ω} ≤ P.real {ω | X ω ≤ -κ} :=
      measureReal_mono fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
    have hlog_le := Real.log_le_log hP_pos hP_le
    calc Real.log (P.real {ω | X ω ≤ -κ}) / (-lamNeg * κ)
        = -(Real.log (P.real {ω | X ω ≤ -κ}) / (lamNeg * κ)) := by ring
      _ ≤ -(Real.log (P.real {ω | κ < -X ω}) / (lamNeg * κ)) :=
          neg_le_neg (div_le_div_of_nonneg_right hlog_le h_pos_d.le)
      _ = Real.log (P.real {ω | κ < -X ω}) / (-lamNeg * κ) := by ring

/-- Non-vacuity witness for Benaim–Friz Criterion 1: the unit exponential distribution
`expMeasure 1` has MGF $(1 - u)^{-1}$ for $u < 1$ with boundary singularity at $\lambda_+ = 1$
($n = 0$, $\rho = 1$, $l \equiv 1$) and logarithmic tail $\log \mathbb{P}(X > \kappa) = -\kappa$
for all $\kappa \ge 0$. -/
theorem exists_probMeasure_isEquivalent_log_measureReal_Ioi_mgf :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (X : ℝ → ℝ)
      (lamNeg lamPos : ℝ) (n : ℕ) (ρ : ℝ) (l : ℝ → ℝ),
      0 < lamNeg ∧ 0 < lamPos ∧
      Set.Ioo (-lamNeg) lamPos ⊆ integrableExpSet X P ∧
      0 < ρ ∧ Measurable l ∧ Asymptotics.IsSlowlyVarying l ∧
      Asymptotics.IsEquivalent (nhdsWithin 0 (Set.Ioi 0))
        (fun s ↦ iteratedDeriv n (mgf X P) (lamPos - s))
        (fun s ↦ s ^ (-ρ) * l s⁻¹) ∧
      Asymptotics.IsEquivalent Filter.atTop
        (fun κ ↦ Real.log (P.real {ω | κ < X ω}))
        (fun κ ↦ -lamPos * κ) := by
  refine ⟨expMeasure 1, isProbabilityMeasure_expMeasure zero_lt_one, id, 1, 1, 0, 1,
    fun _ ↦ 1, zero_lt_one, zero_lt_one, ?_, zero_lt_one, measurable_const,
    Asymptotics.isSlowlyVarying_const zero_lt_one, ?_, ?_⟩
  · rw [TauCeti.Probability.integrableExpSet_id_expMeasure zero_lt_one]
    exact Set.Ioo_subset_Iio_self
  · refine EventuallyEq.isEquivalent ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [iteratedDeriv_zero, TauCeti.Probability.mgf_id_expMeasure zero_lt_one (by linarith),
      Real.rpow_neg_one]
    field_simp [hs.ne']; ring
  · refine EventuallyEq.isEquivalent ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with κ hκ
    have hset : {ω : ℝ | κ < id ω} = Set.Ioi κ := rfl
    rw [hset, TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one κ, ite_eq_left hκ,
      Real.log_exp]
    ring

end MainTheorems

end ProbabilityTheory
