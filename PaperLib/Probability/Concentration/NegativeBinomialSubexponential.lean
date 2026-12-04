module

public import PaperLib.Probability.Concentration.SubGamma
public import PaperLib.Probability.Concentration.SubWeibullBernstein
public import PaperLib.Probability.EmpiricalProcess.ExpPowerOrlicz
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

import PaperLib.Probability.Concentration.SubGammaMax
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Integral
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Negative Binomial Sub-Exponential $\psi_1$-Orlicz Scale, Bernstein Concentration, and Maxima

This module develops the $\psi_1$-Orlicz-to-Bernstein moment bridge, the exact $1/4$ weighted
sub-exponential Bernstein concentration inequality, exponential tail-truncation control, and sharp
non-asymptotic $\psi_1$-Orlicz parameters, concentration, and maximal inequalities for general
negative binomial distributions $\mathrm{NB}(r, p)$ ($r > 0$, $p \in (0, 1)$), proved under
standard Lean axioms:

1. **General $\psi_1$-Orlicz-to-Bernstein and $1/4$ concentration**:
   `hasBernsteinMomentBound_of_eLuxemburgNorm_expPowerYoung_one`,
   `eLuxemburgNorm_expPowerYoung_one_sub_mean_le`,
   `hasTwoSidedSubGammaMGF_of_eLuxemburgNorm_expPowerYoung_one`,
   `hasTwoSidedSubGammaMGF_sub_mean_of_eLuxemburgNorm_expPowerYoung_one`,
   `measureReal_abs_sum_ge_le_quarter_of_hasTwoSidedSubGammaMGF` (both positive-weight and general
   forms, plus centered $\psi_1$ corollary), and `integral_indicator_gt_of_eLuxemburgNorm_one`.
2. **Negative binomial $\psi_1$-Orlicz scale, concentration, and maximal bounds**:
   `nbPsi1Norm` and `nbCenteredSubexpScale`, exact normalization
   `mgf_id_map_cast_negativeBinomialMeasure_inv_nbPsi1Norm`, `HasLaw` Orlicz and sub-gamma
   bridges, weighted independent Bernstein tail
   `measureReal_abs_sum_sub_mean_ge_le_negativeBinomial`,
   centered/uncentered finite-maximum expectation and tail bounds without independence, and the
   non-vacuity and sub-exponential separation witness at $(r, p) = (1, 1 / 2)$.

## Main declarations

* `hasBernsteinMomentBound_of_eLuxemburgNorm_expPowerYoung_one`
* `eLuxemburgNorm_expPowerYoung_one_sub_mean_le`
* `hasTwoSidedSubGammaMGF_of_eLuxemburgNorm_expPowerYoung_one`
* `hasTwoSidedSubGammaMGF_sub_mean_of_eLuxemburgNorm_expPowerYoung_one`
* `measureReal_abs_sum_ge_le_quarter_of_hasTwoSidedSubGammaMGF_of_ne_zero`
* `measureReal_abs_sum_ge_le_quarter_of_hasTwoSidedSubGammaMGF`
* `measureReal_abs_sum_ge_le_quarter_of_eLuxemburgNorm_expPowerYoung_one`
* `integral_indicator_gt_of_eLuxemburgNorm_one`
* `nbPsi1Norm`, `nbCenteredSubexpScale`
* `mgf_id_map_cast_negativeBinomialMeasure_inv_nbPsi1Norm`
* `eLuxemburgNorm_expPowerYoung_one_id_map_cast_negativeBinomialMeasure_le`
* `eLuxemburgNorm_expPowerYoung_one_of_hasLaw_map_cast_negativeBinomialMeasure_le`
* `eLuxemburgNorm_expPowerYoung_one_of_hasLaw_negativeBinomialMeasure_le`
* `lintegral_exp_div_nbPsi1Norm_le_two`
* `hasTwoSidedSubGammaMGF_sub_mean_of_hasLaw_map_cast_negativeBinomialMeasure`
* `hasTwoSidedSubGammaMGF_sub_mean_of_hasLaw_negativeBinomialMeasure`
* `measureReal_abs_sum_sub_mean_ge_le_negativeBinomial`
* `integral_sup'_sub_mean_le_negativeBinomial`
* `measureReal_sup'_sub_mean_ge_le_negativeBinomial`
* `integral_sup'_le_negativeBinomial`
* `measureReal_sup'_ge_le_negativeBinomial`
* `nbPsi1Norm_one_half`, `exists_nontrivial_nbPsi1Norm_witness`
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Nat NNReal Topology

namespace ProbabilityTheory

open TauCeti.Probability

/-! ### 1. $\psi_1$-Orlicz Norm to Bernstein Moments and Exact `1/4` Bernstein Tail -/

section Psi1Bernstein

private lemma coe_sup'_toNNReal_eq {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    ((s.sup' hs (fun i ↦ Real.toNNReal (f i)) : ℝ≥0) : ℝ) = s.sup' hs f := by
  set A : ℝ := s.sup' hs f
  have hA : 0 ≤ A := (hf hs.choose hs.choose_spec).trans (Finset.le_sup' f hs.choose_spec)
  refine le_antisymm ?_ (Finset.sup'_le hs f fun i hi ↦ ?_)
  · rw [← Real.coe_toNNReal A hA, NNReal.coe_le_coe]
    refine Finset.sup'_le hs _ fun i hi ↦ ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal A hA, Real.coe_toNNReal _ (hf i hi)]
    exact Finset.le_sup' f hi
  · rw [← Real.coe_toNNReal _ (hf i hi)]
    exact NNReal.coe_le_coe.mpr (Finset.le_sup' (fun j ↦ Real.toNNReal (f j)) hi)

private lemma sup'_two_mul_sq {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    s.sup' hs (fun i ↦ 2 * f i ^ 2) = 2 * (s.sup' hs f) ^ 2 := by
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hs f
  refine le_antisymm (Finset.sup'_le hs _ fun i hi ↦ ?_) ?_
  · have hfi := hf i hi; have hle := Finset.le_sup' f hi; gcongr
  · rw [hi₀_eq]; exact Finset.le_sup' (fun i ↦ 2 * f i ^ 2) hi₀

private lemma eLuxemburgNorm_expPowerYoung_one_const_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (c : ℝ) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (fun _ ↦ c) μ ≤
      ENNReal.ofReal (|c| / Real.log 2) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [abs_zero, zero_div, ENNReal.ofReal_zero]
    exact (MeasureTheory.eLuxemburgNorm_zero_of_map_zero (expPowerYoung_zero zero_lt_one) μ).le
  · have hr_pos : 0 < |c| / Real.log 2 := div_pos (abs_pos.2 hc) (Real.log_pos one_lt_two)
    set r : ℝ≥0 := Real.toNNReal (|c| / Real.log 2)
    have hr_coe : (r : ℝ) = |c| / Real.log 2 := Real.coe_toNNReal _ hr_pos.le
    rw [← hr_coe, ENNReal.ofReal_coe_nnreal,
      MeasureTheory.eLuxemburgNorm_le_coe_iff (isYoungFunction_expPowerYoung le_rfl)
        aestronglyMeasurable_const (Real.toNNReal_pos.2 hr_pos)]
    have h1 : ∀ _ : Ω, expPowerYoung 1 (‖c‖₊ / r) ≤ 1 := fun _ ↦ le_of_eq (by
      rw [expPowerYoung_apply, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, hr_coe,
        div_div_cancel₀ (abs_pos.2 hc).ne', Real.rpow_one, Real.exp_log zero_lt_two]
      norm_num)
    exact (lintegral_mono h1).trans (by simp)

private lemma lintegral_exp_abs_div_le_two {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) {a : ℝ} (ha : 0 < a)
    (hnorm : MeasureTheory.eLuxemburgNorm (expPowerYoung 1) X μ ≤ ENNReal.ofReal a) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (|X ω| / a)) ∂μ ≤ 2 := by
  set c : ℝ≥0 := Real.toNNReal a
  have hc_coe : (c : ℝ) = a := Real.coe_toNNReal a ha.le
  have hint1 : ∫⁻ ω, expPowerYoung 1 (‖X ω‖₊ / c) ∂μ ≤ 1 :=
    (MeasureTheory.eLuxemburgNorm_le_coe_iff (isYoungFunction_expPowerYoung le_rfl) hX
      (Real.toNNReal_pos.2 ha)).1 (by rwa [← ENNReal.ofReal_coe_nnreal, hc_coe])
  have hadd : (∫⁻ ω, expPowerYoung 1 (‖X ω‖₊ / c) ∂μ) + ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂μ =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (|X ω| / a)) ∂μ := by
    rw [← lintegral_add_right _ measurable_const]
    refine lintegral_congr fun ω ↦ ?_
    have hge1 : 1 ≤ Real.exp (|X ω| / a) :=
      Real.one_le_exp (div_nonneg (abs_nonneg _) ha.le)
    rw [expPowerYoung_apply, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, hc_coe,
      Real.rpow_one, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (sub_nonneg.2 hge1) zero_le_one, sub_add_cancel]
  rw [← hadd, show (∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂μ) = 1 by simp]
  exact (add_le_add_left hint1 1).trans_eq one_add_one_eq_two

private lemma integrable_exp_abs_div_of_eLuxemburgNorm_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) {a : ℝ} (ha : 0 < a)
    (hnorm : MeasureTheory.eLuxemburgNorm (expPowerYoung 1) X μ ≤ ENNReal.ofReal a) :
    Integrable (fun ω ↦ Real.exp (|X ω| / a)) μ ∧
      ∫ ω, Real.exp (|X ω| / a) ∂μ ≤ 2 := by
  have hint_l := lintegral_exp_abs_div_le_two hX ha hnorm
  have hint : Integrable (fun ω ↦ Real.exp (|X ω| / a)) μ :=
    (lintegral_ofReal_ne_top_iff_integrable
      (Real.continuous_exp.comp_aestronglyMeasurable
        ((continuous_abs.div_const a).comp_aestronglyMeasurable hX))
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).1 (hint_l.trans_lt ENNReal.ofNat_lt_top).ne
  have hreal := ENNReal.toReal_mono ENNReal.ofNat_ne_top
    ((ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).trans_le hint_l)
  exact ⟨hint, by rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.exp_nonneg _),
    ENNReal.toReal_ofNat] at hreal⟩

private lemma integrable_of_eLuxemburgNorm_expPowerYoung_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) {a : ℝ} (ha : 0 < a)
    (hnorm : MeasureTheory.eLuxemburgNorm (expPowerYoung 1) X μ ≤ ENNReal.ofReal a) :
    Integrable X μ :=
  ((integrable_exp_abs_div_of_eLuxemburgNorm_one hX ha hnorm).1.const_mul a).mono' hX
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact ((div_le_iff₀ ha).1 (by linarith [Real.add_one_le_exp (|X ω| / a)])).trans_eq
        (mul_comm _ _))

/-- **$\psi_1$-Orlicz to Bernstein moment bridge**: on a probability space, if
`MeasureTheory.eLuxemburgNorm (expPowerYoung 1) X μ ≤ ENNReal.ofReal a` for `0 < a`, then `X`
satisfies `HasBernsteinMomentBound X (Real.toNNReal (2 * a ^ 2)) (Real.toNNReal a) μ`. -/
theorem hasBernsteinMomentBound_of_eLuxemburgNorm_expPowerYoung_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) {a : ℝ} (ha : 0 < a)
    (hnorm : MeasureTheory.eLuxemburgNorm (expPowerYoung 1) X μ ≤ ENNReal.ofReal a) :
    HasBernsteinMomentBound X (Real.toNNReal (2 * a ^ 2)) (Real.toNNReal a) μ := by
  have hlexp := lintegral_exp_abs_div_le_two hX ha hnorm
  rw [hasBernsteinMomentBound_iff]
  intro m hm
  have hm0 : (0 : ℕ) ≠ m := by omega
  have hpt : ∀ ω : Ω, (1 : ℝ≥0∞) + ENNReal.ofReal ((|X ω| / a) ^ m / (m ! : ℝ)) ≤
      ENNReal.ofReal (Real.exp (|X ω| / a)) := fun ω ↦ by
    set u : ℝ := |X ω| / a
    have hu : 0 ≤ u := div_nonneg (abs_nonneg _) ha.le
    have hsub : ({0, m} : Finset ℕ) ⊆ Finset.range (m + 1) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [Finset.mem_range]
    have hsum : ∑ i ∈ ({0, m} : Finset ℕ), u ^ i / (i ! : ℝ) ≤
        ∑ i ∈ Finset.range (m + 1), u ^ i / (i ! : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ by positivity
    rw [Finset.sum_pair hm0, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hsum
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hsum.trans (Real.sum_le_exp_of_nonneg hu (m + 1)))
  have hint_sum : (∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂μ) +
      ∫⁻ ω, ENNReal.ofReal ((|X ω| / a) ^ m / (m ! : ℝ)) ∂μ ≤ 2 := by
    rw [← lintegral_add_left measurable_const]
    exact (lintegral_mono hpt).trans hlexp
  have hint_one : ∫⁻ ω, ENNReal.ofReal ((|X ω| / a) ^ m / (m ! : ℝ)) ∂μ ≤ 1 := by
    rw [show (∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂μ) = 1 by simp, ← one_add_one_eq_two] at hint_sum
    exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp hint_sum
  have hden_pos : 0 < (m ! : ℝ) * a ^ m := by positivity
  have heq : (fun ω ↦ ENNReal.ofReal ((|X ω| / a) ^ m / (m ! : ℝ))) =
      fun ω ↦ ENNReal.ofReal (((m ! : ℝ) * a ^ m)⁻¹) * ENNReal.ofReal (|X ω| ^ m) := by
    funext ω
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hden_pos.le), div_pow, div_div, mul_comm (a ^ m),
      div_eq_inv_mul]
  rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hint_one
  have hmul := mul_le_mul_of_nonneg_left hint_one
    (zero_le : 0 ≤ ENNReal.ofReal ((m ! : ℝ) * a ^ m))
  rw [mul_one, ← mul_assoc, ← ENNReal.ofReal_mul hden_pos.le,
    mul_inv_cancel₀ hden_pos.ne', ENNReal.ofReal_one, one_mul] at hmul
  refine hmul.trans_eq ?_
  congr 1
  rw [Real.coe_toNNReal _ ha.le, Real.coe_toNNReal _ (by positivity),
    show a ^ m = a ^ (m - 2) * a ^ 2 by rw [← pow_add, Nat.sub_add_cancel hm]]
  ring

/-- **$\psi_1$-Orlicz centering bound**: on a probability space, if
`MeasureTheory.eLuxemburgNorm (expPowerYoung 1) X μ ≤ ENNReal.ofReal b` for `0 < b`, then
`MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (fun ω ↦ X ω - μ[X]) μ ≤`
`ENNReal.ofReal (b + |μ[X]| / Real.log 2)`. -/
theorem eLuxemburgNorm_expPowerYoung_one_sub_mean_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) {b : ℝ} (hb : 0 < b)
    (hnorm : MeasureTheory.eLuxemburgNorm (expPowerYoung 1) X μ ≤ ENNReal.ofReal b) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (fun ω ↦ X ω - μ[X]) μ ≤
      ENNReal.ofReal (b + |μ[X]| / Real.log 2) := by
  have htri := MeasureTheory.eLuxemburgNorm_add_le (isYoungFunction_expPowerYoung le_rfl) hX
    (aestronglyMeasurable_const (b := μ[X])).neg
  rw [show (fun ω ↦ X ω - μ[X]) = X + (-fun _ : Ω ↦ μ[X]) by funext ω; simp [sub_eq_add_neg]]
  refine htri.trans ?_
  rw [MeasureTheory.eLuxemburgNorm_neg]
  exact (add_le_add hnorm (eLuxemburgNorm_expPowerYoung_one_const_le (μ := μ) (μ[X]))).trans_eq
    (ENNReal.ofReal_add hb.le (div_nonneg (abs_nonneg _) (Real.log_pos one_lt_two).le)).symm

/-- **Centered $\psi_1$-Orlicz to two-sided sub-gamma MGF bridge**: if `μ[X] = 0` and
`MeasureTheory.eLuxemburgNorm (expPowerYoung 1) X μ ≤ ENNReal.ofReal a` (`0 < a`), then `X` has a
two-sided sub-gamma MGF with parameters `(Real.toNNReal (2 * a ^ 2), Real.toNNReal a)`. -/
theorem hasTwoSidedSubGammaMGF_of_eLuxemburgNorm_expPowerYoung_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) (hmean : μ[X] = 0) {a : ℝ} (ha : 0 < a)
    (hnorm : MeasureTheory.eLuxemburgNorm (expPowerYoung 1) X μ ≤ ENNReal.ofReal a) :
    HasTwoSidedSubGammaMGF X (Real.toNNReal (2 * a ^ 2)) (Real.toNNReal a) μ :=
  (hasBernsteinMomentBound_of_eLuxemburgNorm_expPowerYoung_one hX ha hnorm).hasTwoSidedSubGammaMGF
    hX.aemeasurable hmean

/-- **Uncentered $\psi_1$-Orlicz to two-sided sub-gamma MGF bridge**: if `0 < b` and
`MeasureTheory.eLuxemburgNorm (expPowerYoung 1) X μ ≤ ENNReal.ofReal b`, then `X - μ[X]` has a
two-sided sub-gamma MGF with parameters `(Real.toNNReal (2 * a ^ 2), Real.toNNReal a)` where
`a = b + |μ[X]| / Real.log 2`. -/
theorem hasTwoSidedSubGammaMGF_sub_mean_of_eLuxemburgNorm_expPowerYoung_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) {b : ℝ} (hb : 0 < b)
    (hnorm : MeasureTheory.eLuxemburgNorm (expPowerYoung 1) X μ ≤ ENNReal.ofReal b) :
    HasTwoSidedSubGammaMGF (fun ω ↦ X ω - μ[X])
      (Real.toNNReal (2 * (b + |μ[X]| / Real.log 2) ^ 2))
      (Real.toNNReal (b + |μ[X]| / Real.log 2)) μ := by
  have ha : 0 < b + |μ[X]| / Real.log 2 :=
    add_pos_of_pos_of_nonneg hb (div_nonneg (abs_nonneg _) (Real.log_pos one_lt_two).le)
  have hX_int : Integrable X μ := integrable_of_eLuxemburgNorm_expPowerYoung_one hX hb hnorm
  have hmean : μ[fun ω ↦ X ω - μ[X]] = 0 := by
    rw [integral_sub hX_int (integrable_const _), integral_const, smul_eq_mul,
      probReal_univ, one_mul, sub_self]
  exact hasTwoSidedSubGammaMGF_of_eLuxemburgNorm_expPowerYoung_one
    (hX.sub aestronglyMeasurable_const) hmean ha
    (eLuxemburgNorm_expPowerYoung_one_sub_mean_le hX hb hnorm)

private lemma quarter_min_le_rational_bernstein {V M t : ℝ} (hV : 0 < V) (hM : 0 < M)
    (ht : 0 ≤ t) :
    (1 / 4 : ℝ) * min (t ^ 2 / (2 * V)) (t / M) ≤ t ^ 2 / (2 * (2 * V + M * t)) := by
  have hden : 0 < 2 * (2 * V + M * t) := by positivity
  rcases le_total (M * t) (2 * V) with hle | hle
  · refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans ?_
    rw [show (1 / 4 : ℝ) * (t ^ 2 / (2 * V)) = t ^ 2 / (8 * V) by ring]
    exact div_le_div_of_nonneg_left (sq_nonneg t) hden (by linarith)
  · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans ?_
    rw [show (1 / 4 : ℝ) * (t / M) = t / (4 * M) by ring, div_le_div_iff₀ (by positivity) hden]
    nlinarith

private lemma measureReal_abs_sum_ge_le_quarter_of_pos
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {s : Finset ι} (hs : s.Nonempty)
    {a : ι → ℝ} (ha : ∀ i ∈ s, 0 < a i) {w : ι → ℝ}
    (hM_pos : 0 < s.sup' hs (fun i ↦ |w i| * a i))
    (hsub : ∀ i ∈ s, HasTwoSidedSubGammaMGF (X i) (Real.toNNReal (2 * (a i) ^ 2))
      (Real.toNNReal (a i)) μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i ∈ s, w i * X i ω|} ≤
      2 * Real.exp (-(1 / 4 : ℝ) * min (t ^ 2 / (2 * ∑ i ∈ s, (w i * a i) ^ 2))
        (t / s.sup' hs (fun i ↦ |w i| * a i))) := by
  have := h_indep.isProbabilityMeasure
  set V : ℝ := ∑ i ∈ s, (w i * a i) ^ 2
  set M : ℝ := s.sup' hs (fun i ↦ |w i| * a i)
  obtain ⟨i₀, hi₀, hM_eq⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ |w i| * a i)
  have hwi₀ : w i₀ ≠ 0 := fun hzero ↦ by
    rw [hzero, abs_zero, zero_mul] at hM_eq; linarith [hM_pos]
  have hV_pos : 0 < V :=
    (sq_pos_of_ne_zero (mul_ne_zero hwi₀ (ha i₀ hi₀).ne')).trans_le
      (Finset.single_le_sum (f := fun i ↦ (w i * a i) ^ 2) (fun i _ ↦ sq_nonneg _) hi₀)
  have h_indep_w : iIndepFun (fun i ω ↦ w i * X i ω) μ :=
    h_indep.comp (fun i x ↦ w i * x) fun _ ↦ measurable_const_mul _
  set v : ι → ℝ≥0 := fun i ↦ ‖w i‖₊ ^ 2 * Real.toNNReal (2 * (a i) ^ 2)
  set c : ι → ℝ≥0 := fun i ↦ ‖w i‖₊ * Real.toNNReal (a i)
  have hsum_sg : HasTwoSidedSubGammaMGF (fun ω ↦ ∑ i ∈ s, w i * X i ω) (∑ i ∈ s, v i)
      (s.sup c) μ :=
    HasTwoSidedSubGammaMGF.sum_of_iIndepFun h_indep_w fun i hi ↦ (hsub i hi).const_mul (w i)
  have hv_coe : ((∑ i ∈ s, v i : ℝ≥0) : ℝ) = 2 * V := by
    push_cast; dsimp only [v, V]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, sq_abs,
      Real.coe_toNNReal _ (by positivity)]
    ring
  have hc_coe : ((s.sup c : ℝ≥0) : ℝ) = M := by
    have hsup_eq : s.sup c = s.sup' hs (fun i ↦ Real.toNNReal (|w i| * a i)) := by
      have hcf : ∀ i ∈ s, c i = Real.toNNReal (|w i| * a i) := fun i hi ↦ by
        apply NNReal.coe_injective
        rw [NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal _ (ha i hi).le,
          Real.coe_toNNReal _ (mul_nonneg (abs_nonneg _) (ha i hi).le)]
      refine le_antisymm (Finset.sup_le fun i hi ↦ ?_) (Finset.sup'_le hs _ fun i hi ↦ ?_)
      · exact hcf i hi ▸ Finset.le_sup' (fun j ↦ Real.toNNReal (|w j| * a j)) hi
      · exact hcf i hi ▸ Finset.le_sup hi
    rw [hsup_eq]
    exact coe_sup'_toNNReal_eq hs fun i hi ↦ mul_nonneg (abs_nonneg _) (ha i hi).le
  refine (hsum_sg.measureReal_abs_ge_le ht).trans ?_
  rw [hv_coe, hc_coe]
  gcongr
  rw [neg_div, neg_mul, neg_le_neg_iff]
  exact quarter_min_le_rational_bernstein hV_pos hM_pos ht

/-- **Exact `1/4` weighted Bernstein tail inequality (non-zero weights)**: for independent
two-sided sub-gamma variables `X i` with parameters `(2 * (a i) ^ 2, a i)` (`0 < a i`), weights
`w` with at least one nonzero entry on `s`, nonempty finite `s`, and `t ≥ 0`,
`μ.real {ω | t ≤ |∑ i ∈ s, w i * X i ω|} ≤ 2 * exp (-(1 / 4) * min (t ^ 2 / (2 * V)) (t / M))`
where `V = ∑ i ∈ s, (w i * a i) ^ 2 > 0` and `M = s.sup' hs (fun i ↦ |w i| * a i) > 0`. -/
theorem measureReal_abs_sum_ge_le_quarter_of_hasTwoSidedSubGammaMGF_of_ne_zero
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {s : Finset ι} (hs : s.Nonempty)
    {a : ι → ℝ} (ha : ∀ i ∈ s, 0 < a i) {w : ι → ℝ} (hw : ∃ i ∈ s, w i ≠ 0)
    (hsub : ∀ i ∈ s, HasTwoSidedSubGammaMGF (X i) (Real.toNNReal (2 * (a i) ^ 2))
      (Real.toNNReal (a i)) μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i ∈ s, w i * X i ω|} ≤
      2 * Real.exp (-(1 / 4 : ℝ) * min (t ^ 2 / (2 * ∑ i ∈ s, (w i * a i) ^ 2))
        (t / s.sup' hs (fun i ↦ |w i| * a i))) := by
  obtain ⟨i₀, hi₀, hwi₀⟩ := hw
  have hM_pos : 0 < s.sup' hs (fun i ↦ |w i| * a i) :=
    (mul_pos (abs_pos.2 hwi₀) (ha i₀ hi₀)).trans_le
      (Finset.le_sup' (fun i ↦ |w i| * a i) hi₀)
  exact measureReal_abs_sum_ge_le_quarter_of_pos h_indep hs ha hM_pos hsub ht

/-- **Exact `1/4` weighted Bernstein tail inequality (general weights)**: unguarded form valid for
arbitrary `w : ι → ℝ`, handling `M = 0` (where all weights on `s` vanish) directly. -/
theorem measureReal_abs_sum_ge_le_quarter_of_hasTwoSidedSubGammaMGF
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {s : Finset ι} (hs : s.Nonempty)
    {a : ι → ℝ} (ha : ∀ i ∈ s, 0 < a i) (w : ι → ℝ)
    (hsub : ∀ i ∈ s, HasTwoSidedSubGammaMGF (X i) (Real.toNNReal (2 * (a i) ^ 2))
      (Real.toNNReal (a i)) μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i ∈ s, w i * X i ω|} ≤
      2 * Real.exp (-(1 / 4 : ℝ) * min (t ^ 2 / (2 * ∑ i ∈ s, (w i * a i) ^ 2))
        (t / s.sup' hs (fun i ↦ |w i| * a i))) := by
  have := h_indep.isProbabilityMeasure
  set V : ℝ := ∑ i ∈ s, (w i * a i) ^ 2
  set M : ℝ := s.sup' hs (fun i ↦ |w i| * a i)
  have hM_nn : 0 ≤ M :=
    (mul_nonneg (abs_nonneg _) (ha hs.choose hs.choose_spec).le).trans
      (Finset.le_sup' (fun i ↦ |w i| * a i) hs.choose_spec)
  rcases hM_nn.eq_or_lt with hM0 | hM_pos
  · have hw0 : ∀ i ∈ s, w i = 0 := fun i hi ↦ by
      have hle : |w i| * a i ≤ 0 := hM0 ▸ Finset.le_sup' (fun j ↦ |w j| * a j) hi
      have heq0 : |w i| * a i = 0 :=
        le_antisymm hle (mul_nonneg (abs_nonneg _) (ha i hi).le)
      exact abs_eq_zero.mp ((mul_eq_zero.mp heq0).resolve_right (ha i hi).ne')
    have hV0 : V = 0 := Finset.sum_eq_zero fun i hi ↦ by simp [hw0 i hi]
    rw [hV0, ← hM0]
    simp only [mul_zero, div_zero, min_self, Real.exp_zero, mul_one]
    exact (measureReal_mono (subset_univ _)).trans (by simp)
  · exact measureReal_abs_sum_ge_le_quarter_of_pos h_indep hs ha hM_pos hsub ht

/-- **Centered $\psi_1$-Orlicz weighted Bernstein tail inequality (`1/4` form)**: for mutually
independent centered variables `X i` with `eLuxemburgNorm (expPowerYoung 1) (X i) μ ≤ a i`,
`μ.real {ω | t ≤ |∑ i ∈ s, w i * X i ω|} ≤ 2 * exp (-(1 / 4) * min (t ^ 2 / (2 * V)) (t / M))`. -/
theorem measureReal_abs_sum_ge_le_quarter_of_eLuxemburgNorm_expPowerYoung_one
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {s : Finset ι} (hs : s.Nonempty)
    (hX : ∀ i ∈ s, AEStronglyMeasurable (X i) μ) (hmean : ∀ i ∈ s, μ[X i] = 0)
    {a : ι → ℝ} (ha : ∀ i ∈ s, 0 < a i)
    (hnorm : ∀ i ∈ s, MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (X i) μ ≤
      ENNReal.ofReal (a i))
    (w : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i ∈ s, w i * X i ω|} ≤
      2 * Real.exp (-(1 / 4 : ℝ) * min (t ^ 2 / (2 * ∑ i ∈ s, (w i * a i) ^ 2))
        (t / s.sup' hs (fun i ↦ |w i| * a i))) := by
  have := h_indep.isProbabilityMeasure
  exact measureReal_abs_sum_ge_le_quarter_of_hasTwoSidedSubGammaMGF h_indep hs ha w
    (fun i hi ↦ hasTwoSidedSubGammaMGF_of_eLuxemburgNorm_expPowerYoung_one (hX i hi) (hmean i hi)
      (ha i hi) (hnorm i hi)) ht

/-- **Exponential tail-truncation moment bound under $\psi_1$-Orlicz control**: if `0 < b` and
`MeasureTheory.eLuxemburgNorm (expPowerYoung 1) Y μ ≤ ENNReal.ofReal b`, then for any `K : ℝ`,
`∫ ω, Set.indicator {ω | K < |Y ω|} (fun ω ↦ |Y ω|) ω ∂μ ≤ 4 * b * exp (-K / (2 * b))`. -/
theorem integral_indicator_gt_of_eLuxemburgNorm_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : AEStronglyMeasurable Y μ) {b : ℝ} (hb : 0 < b)
    (hnorm : MeasureTheory.eLuxemburgNorm (expPowerYoung 1) Y μ ≤ ENNReal.ofReal b)
    (K : ℝ) :
    ∫ ω, Set.indicator {ω | K < |Y ω|} (fun ω ↦ |Y ω|) ω ∂μ ≤
      4 * b * Real.exp (-K / (2 * b)) := by
  obtain ⟨hint_exp, hval_exp⟩ := integrable_exp_abs_div_of_eLuxemburgNorm_one hY hb hnorm
  have hpt : ∀ ω : Ω, Set.indicator {ω | K < |Y ω|} (fun ω ↦ |Y ω|) ω ≤
      (2 * b * Real.exp (-K / (2 * b))) * Real.exp (|Y ω| / b) := fun ω ↦ by
    by_cases hgt : K < |Y ω|
    · rw [Set.indicator_of_mem hgt]
      set u : ℝ := |Y ω| / b
      have hu_exp : u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
      have hhalf : -u / 2 ≤ -K / (2 * b) := by
        have hdiv : K / b < u := (div_lt_div_iff_of_pos_right hb).mpr hgt
        rw [show -K / (2 * b) = -(K / b) / 2 by ring]; linarith
      have hexp_split : Real.exp (u / 2) = Real.exp (-u / 2) * Real.exp u := by
        rw [← Real.exp_add]; congr 1; ring
      have hu_bound : u ≤ 2 * Real.exp (-K / (2 * b)) * Real.exp u := by
        calc u = 2 * (u / 2) := by ring
          _ ≤ 2 * Real.exp (u / 2) := by gcongr
          _ = 2 * Real.exp (-u / 2) * Real.exp u := by rw [hexp_split]; ring
          _ ≤ 2 * Real.exp (-K / (2 * b)) * Real.exp u := by gcongr
      have hmul := mul_le_mul_of_nonneg_left hu_bound hb.le
      have hbu : b * u = |Y ω| := by dsimp [u]; field_simp [hb.ne']
      linarith [hmul, hbu]
    · rw [Set.indicator_of_notMem hgt]; positivity
  have hind_meas : AEStronglyMeasurable
      (fun ω ↦ Set.indicator {ω | K < |Y ω|} (fun ω ↦ |Y ω|) ω) μ := by
    obtain ⟨Y', hY'm, hY'ae⟩ := hY.aemeasurable
    have hind_m : Measurable (Set.indicator {ω | K < |Y' ω|} (fun ω ↦ |Y' ω|)) :=
      (continuous_abs.measurable.comp hY'm).indicator
        (measurableSet_lt measurable_const (continuous_abs.measurable.comp hY'm))
    refine hind_m.aestronglyMeasurable.congr ?_
    filter_upwards [hY'ae] with ω hω
    by_cases h : K < |Y' ω| <;> simp [Set.indicator, hω, h]
  have hind_int : Integrable (fun ω ↦ Set.indicator {ω | K < |Y ω|} (fun ω ↦ |Y ω|) ω) μ :=
    (hint_exp.const_mul (2 * b * Real.exp (-K / (2 * b)))).mono' hind_meas
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _)]
        exact hpt ω)
  calc ∫ ω, Set.indicator {ω | K < |Y ω|} (fun ω ↦ |Y ω|) ω ∂μ
      ≤ ∫ ω, (2 * b * Real.exp (-K / (2 * b))) * Real.exp (|Y ω| / b) ∂μ :=
        integral_mono hind_int (hint_exp.const_mul _) hpt
    _ = (2 * b * Real.exp (-K / (2 * b))) * ∫ ω, Real.exp (|Y ω| / b) ∂μ :=
        integral_const_mul _ _
    _ ≤ (2 * b * Real.exp (-K / (2 * b))) * 2 := by gcongr
    _ = 4 * b * Real.exp (-K / (2 * b)) := by ring

end Psi1Bernstein

/-! ### 2. Negative Binomial $\psi_1$-Orlicz Scale, Concentration, and Maximal Bounds -/

section NegativeBinomialSubexp

/-- Exact $\psi_1$-Orlicz norm scale for $\mathrm{NB}(r, p)$ ($r > 0$, $0 < p < 1$), chosen so
that $\mathbb{E}[\exp(Y / b_{r,p})] = 2$. -/
def nbPsi1Norm (r p : ℝ) : ℝ :=
  (Real.log ((1 - p / Real.rpow 2 (1 / r)) / (1 - p)))⁻¹

/-- Definitional unfolding of `nbPsi1Norm`. -/
lemma nbPsi1Norm_def (r p : ℝ) :
    nbPsi1Norm r p = (Real.log ((1 - p / Real.rpow 2 (1 / r)) / (1 - p)))⁻¹ := by rfl

/-- Centered sub-exponential Bernstein scale `b_{r,p} + μ_{r,p} / log 2` for
$\mathrm{NB}(r, p) - r(1 - p)/p$. -/
def nbCenteredSubexpScale (r p : ℝ) : ℝ :=
  nbPsi1Norm r p + (r * (1 - p) / p) / Real.log 2

/-- Definitional unfolding of `nbCenteredSubexpScale`. -/
lemma nbCenteredSubexpScale_def (r p : ℝ) :
    nbCenteredSubexpScale r p = nbPsi1Norm r p + (r * (1 - p) / p) / Real.log 2 := by rfl

private lemma one_lt_two_rpow_inv {r : ℝ} (hr : 0 < r) : 1 < Real.rpow 2 (1 / r) :=
  Real.one_lt_rpow one_lt_two (by positivity)

private lemma nbPsi1Norm_arg_gt_one {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) :
    1 < (1 - p / Real.rpow 2 (1 / r)) / (1 - p) := by
  have hdiv_lt : p / Real.rpow 2 (1 / r) < p := div_lt_self hp0 (one_lt_two_rpow_inv hr)
  rw [one_lt_div (sub_pos.2 hp1)]
  linarith

/-- Positivity of `nbPsi1Norm r p` for `0 < r`, `0 < p`, `p < 1`. -/
theorem nbPsi1Norm_pos {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) :
    0 < nbPsi1Norm r p := by
  rw [nbPsi1Norm_def]
  exact inv_pos.2 (Real.log_pos (nbPsi1Norm_arg_gt_one hr hp0 hp1))

/-- Positivity of `nbCenteredSubexpScale r p` for `0 < r`, `0 < p`, `p < 1`. -/
theorem nbCenteredSubexpScale_pos {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) :
    0 < nbCenteredSubexpScale r p := by
  rw [nbCenteredSubexpScale_def]
  exact add_pos_of_pos_of_nonneg (nbPsi1Norm_pos hr hp0 hp1)
    (div_nonneg (div_nonneg (mul_nonneg hr.le (sub_nonneg.2 hp1.le)) hp0.le)
      (Real.log_pos one_lt_two).le)

private lemma mul_exp_inv_nbPsi1Norm_lt_one {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) * Real.exp (nbPsi1Norm r p)⁻¹ < 1 := by
  have harg := nbPsi1Norm_arg_gt_one hr hp0 hp1
  have hdiv_pos : 0 < p / Real.rpow 2 (1 / r) :=
    div_pos hp0 (zero_lt_one.trans (one_lt_two_rpow_inv hr))
  rw [nbPsi1Norm_def, inv_inv, Real.exp_log (zero_lt_one.trans harg),
    mul_div_cancel₀ _ (sub_pos.2 hp1).ne']
  linarith

/-- **Exact $\psi_1$-moment normalization of $\mathrm{NB}(r, p)$**: at tilt `(nbPsi1Norm r p)⁻¹`,
the moment-generating function of `(negativeBinomialMeasure r p).map Nat.cast` equals `2`. -/
theorem mgf_id_map_cast_negativeBinomialMeasure_inv_nbPsi1Norm {r p : ℝ}
    (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) :
    mgf id ((negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) (nbPsi1Norm r p)⁻¹ = 2 := by
  have hdom := mul_exp_inv_nbPsi1Norm_lt_one hr hp0 hp1
  have harg := nbPsi1Norm_arg_gt_one hr hp0 hp1
  rw [mgf_id_map_cast_negativeBinomialMeasure hr.le hp0 hp1.le hdom]
  have hexp : (1 - p) * Real.exp (nbPsi1Norm r p)⁻¹ = 1 - p / Real.rpow 2 (1 / r) := by
    rw [nbPsi1Norm_def, inv_inv, Real.exp_log (zero_lt_one.trans harg),
      mul_div_cancel₀ _ (sub_pos.2 hp1).ne']
  rw [hexp, show 1 - (1 - p / Real.rpow 2 (1 / r)) = p / Real.rpow 2 (1 / r) by ring,
    div_div_eq_mul_div, mul_div_cancel_left₀ _ hp0.ne']
  change ((2 : ℝ) ^ (1 / r)) ^ r = 2
  rw [← Real.rpow_mul zero_le_two, one_div_mul_cancel hr.ne', Real.rpow_one]

/-- **$\psi_1$-Orlicz norm bound for the canonical negative binomial pushforward law**:
`MeasureTheory.eLuxemburgNorm (expPowerYoung 1) id ((negativeBinomialMeasure r p).map Nat.cast)`
`≤ ENNReal.ofReal (nbPsi1Norm r p)`. -/
theorem eLuxemburgNorm_expPowerYoung_one_id_map_cast_negativeBinomialMeasure_le {r p : ℝ}
    (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 1) id
        ((negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) ≤
      ENNReal.ofReal (nbPsi1Norm r p) := by
  set ν : Measure ℝ := (negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)
  set b : ℝ := nbPsi1Norm r p
  have hb : 0 < b := nbPsi1Norm_pos hr hp0 hp1
  set c : ℝ≥0 := Real.toNNReal b
  have hc_coe : (c : ℝ) = b := Real.coe_toNNReal b hb.le
  rw [← hc_coe, ENNReal.ofReal_coe_nnreal,
    MeasureTheory.eLuxemburgNorm_le_coe_iff (isYoungFunction_expPowerYoung le_rfl)
      aestronglyMeasurable_id (Real.toNNReal_pos.2 hb)]
  have hae_nonneg : ∀ᵐ x ∂ν, (0 : ℝ) ≤ x := by
    rw [ae_map_iff (by fun_prop) measurableSet_Ici]
    exact ae_of_all _ fun k ↦ Nat.cast_nonneg k
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (b⁻¹ * x)) ν :=
    (integrable_exp_mul_id_map_cast_negativeBinomialMeasure_iff hr hp0 b⁻¹).2
      (mul_exp_inv_nbPsi1Norm_lt_one hr hp0 hp1)
  have hprob_nb : IsProbabilityMeasure (negativeBinomialMeasure r p) :=
    isProbabilityMeasure_negativeBinomialMeasure hr.le hp0 hp1.le
  have hprob_ν : IsProbabilityMeasure ν :=
    (hasLaw_map (by fun_prop : AEMeasurable (Nat.cast : ℕ → ℝ)
      (negativeBinomialMeasure r p))).isProbabilityMeasure_iff.1 hprob_nb
  have hint_sub : Integrable (fun x : ℝ ↦ Real.exp (b⁻¹ * x) - 1) ν :=
    hint_exp.sub (integrable_const 1)
  have hcongr : (fun x : ℝ ↦ expPowerYoung 1 (‖id x‖₊ / c)) =ᵐ[ν]
      fun x : ℝ ↦ ENNReal.ofReal (Real.exp (b⁻¹ * x) - 1) := by
    filter_upwards [hae_nonneg] with x hx
    rw [id_eq, expPowerYoung_apply, NNReal.coe_div, coe_nnNorm, Real.norm_of_nonneg hx, hc_coe,
      Real.rpow_one, div_eq_inv_mul]
  rw [lintegral_congr_ae hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_sub
    (hae_nonneg.mono fun x hx ↦
      sub_nonneg.2 (Real.one_le_exp (mul_nonneg (inv_nonneg.2 hb.le) hx)))]
  have hint_val : ∫ x : ℝ, (Real.exp (b⁻¹ * x) - 1) ∂ν = 1 := by
    rw [integral_sub hint_exp (integrable_const 1), integral_const, smul_eq_mul, probReal_univ,
      one_mul]
    change mgf id ν b⁻¹ - 1 = 1
    rw [mgf_id_map_cast_negativeBinomialMeasure_inv_nbPsi1Norm hr hp0 hp1]
    norm_num
  rw [hint_val, ENNReal.ofReal_one]

/-- **$\psi_1$-Orlicz norm bound for any real-cast negative binomial variable**:
if `HasLaw X ((negativeBinomialMeasure r p).map Nat.cast) μ`, then
`MeasureTheory.eLuxemburgNorm (expPowerYoung 1) X μ ≤ ENNReal.ofReal (nbPsi1Norm r p)`. -/
theorem eLuxemburgNorm_expPowerYoung_one_of_hasLaw_map_cast_negativeBinomialMeasure_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {r p : ℝ}
    (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hX : HasLaw X ((negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) μ) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 1) X μ ≤ ENNReal.ofReal (nbPsi1Norm r p) := by
  set b : ℝ := nbPsi1Norm r p
  have hb : 0 < b := nbPsi1Norm_pos hr hp0 hp1
  set c : ℝ≥0 := Real.toNNReal b
  have hc_coe : (c : ℝ) = b := Real.coe_toNNReal b hb.le
  rw [← hc_coe, ENNReal.ofReal_coe_nnreal,
    MeasureTheory.eLuxemburgNorm_le_coe_iff (isYoungFunction_expPowerYoung le_rfl)
      hX.aemeasurable.aestronglyMeasurable (Real.toNNReal_pos.2 hb)]
  have hmeas_y : AEMeasurable (fun x : ℝ ↦ expPowerYoung 1 (‖x‖₊ / c))
      ((negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) :=
    (isYoungFunction_expPowerYoung le_rfl).measurable.comp_aemeasurable
      (aestronglyMeasurable_id.nnNorm.aemeasurable.div_const c)
  rw [hX.lintegral_comp hmeas_y]
  have hbase := eLuxemburgNorm_expPowerYoung_one_id_map_cast_negativeBinomialMeasure_le hr hp0 hp1
  change _ ≤ ENNReal.ofReal b at hbase
  rw [← hc_coe, ENNReal.ofReal_coe_nnreal,
    MeasureTheory.eLuxemburgNorm_le_coe_iff (isYoungFunction_expPowerYoung le_rfl)
      aestronglyMeasurable_id (Real.toNNReal_pos.2 hb)] at hbase
  simpa only [id_eq] using hbase

/-- **$\psi_1$-Orlicz norm bound for any `ℕ`-valued negative binomial variable** (`HasLaw Y`):
`MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (fun ω ↦ (Y ω : ℝ)) μ ≤`
`ENNReal.ofReal (nbPsi1Norm r p)`. -/
theorem eLuxemburgNorm_expPowerYoung_one_of_hasLaw_negativeBinomialMeasure_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℕ} {r p : ℝ}
    (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hY : HasLaw Y (negativeBinomialMeasure r p) μ) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (fun ω ↦ (Y ω : ℝ)) μ ≤
      ENNReal.ofReal (nbPsi1Norm r p) :=
  eLuxemburgNorm_expPowerYoung_one_of_hasLaw_map_cast_negativeBinomialMeasure_le hr hp0 hp1
    ((hasLaw_map (by fun_prop)).fun_comp hY)

/-- **Exponential moment bound at `nbPsi1Norm` for `HasLaw Y (negativeBinomialMeasure r p) μ`**:
`∫⁻ ω, ENNReal.ofReal (Real.exp ((Y ω : ℝ) / nbPsi1Norm r p)) ∂μ ≤ 2`. -/
theorem lintegral_exp_div_nbPsi1Norm_le_two
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℕ} {r p : ℝ}
    (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hY : HasLaw Y (negativeBinomialMeasure r p) μ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp ((Y ω : ℝ) / nbPsi1Norm r p)) ∂μ ≤ 2 := by
  have := isProbabilityMeasure_negativeBinomialMeasure hr.le hp0 hp1.le
  have := hY.isProbabilityMeasure
  have hmeas : AEStronglyMeasurable (fun ω ↦ (Y ω : ℝ)) μ :=
    (measurable_from_top.comp_aemeasurable hY.aemeasurable).aestronglyMeasurable
  have hnorm :=
    eLuxemburgNorm_expPowerYoung_one_of_hasLaw_negativeBinomialMeasure_le hr hp0 hp1 hY
  have hlexp := lintegral_exp_abs_div_le_two hmeas (nbPsi1Norm_pos hr hp0 hp1) hnorm
  have heq : (fun ω ↦ ENNReal.ofReal (Real.exp ((Y ω : ℝ) / nbPsi1Norm r p))) =
      fun ω ↦ ENNReal.ofReal (Real.exp (|(Y ω : ℝ)| / nbPsi1Norm r p)) := by
    funext ω; rw [abs_of_nonneg (Nat.cast_nonneg (Y ω))]
  rw [heq]
  exact hlexp

/-- **Centered negative binomial two-sided sub-gamma MGF bridge (`ℝ`-valued cast law)**:
if `HasLaw X ((negativeBinomialMeasure r p).map Nat.cast) μ` (`0 < r`, `0 < p < 1`), then
`X - r(1 - p)/p` has a two-sided sub-gamma MGF with `(2 * a ^ 2, a)` where
`a = nbCenteredSubexpScale r p`. -/
theorem hasTwoSidedSubGammaMGF_sub_mean_of_hasLaw_map_cast_negativeBinomialMeasure
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hX : HasLaw X ((negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) μ) :
    HasTwoSidedSubGammaMGF (fun ω ↦ X ω - r * (1 - p) / p)
      (Real.toNNReal (2 * (nbCenteredSubexpScale r p) ^ 2))
      (Real.toNNReal (nbCenteredSubexpScale r p)) μ := by
  have hmean : μ[X] = r * (1 - p) / p :=
    integral_of_hasLaw_map_cast_negativeBinomialMeasure hX hr.le hp0 hp1.le
  have hnorm := eLuxemburgNorm_expPowerYoung_one_of_hasLaw_map_cast_negativeBinomialMeasure_le
    hr hp0 hp1 hX
  have hsg := hasTwoSidedSubGammaMGF_sub_mean_of_eLuxemburgNorm_expPowerYoung_one
    hX.aemeasurable.aestronglyMeasurable (nbPsi1Norm_pos hr hp0 hp1) hnorm
  have hmean_nn : 0 ≤ r * (1 - p) / p :=
    div_nonneg (mul_nonneg hr.le (sub_nonneg.2 hp1.le)) hp0.le
  rw [hmean, abs_of_nonneg hmean_nn, ← nbCenteredSubexpScale_def] at hsg
  exact hsg

/-- **Centered negative binomial two-sided sub-gamma MGF bridge (`ℕ`-valued)**: if
`HasLaw Y (negativeBinomialMeasure r p) μ` (`0 < r`, `0 < p < 1`), then `(Y : ℝ) - r(1 - p)/p`
has a two-sided sub-gamma MGF with `(Real.toNNReal (2 * a ^ 2), Real.toNNReal a)` where
`a = nbCenteredSubexpScale r p`. -/
theorem hasTwoSidedSubGammaMGF_sub_mean_of_hasLaw_negativeBinomialMeasure
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℕ} {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hY : HasLaw Y (negativeBinomialMeasure r p) μ) :
    HasTwoSidedSubGammaMGF (fun ω ↦ (Y ω : ℝ) - r * (1 - p) / p)
      (Real.toNNReal (2 * (nbCenteredSubexpScale r p) ^ 2))
      (Real.toNNReal (nbCenteredSubexpScale r p)) μ :=
  hasTwoSidedSubGammaMGF_sub_mean_of_hasLaw_map_cast_negativeBinomialMeasure hr hp0 hp1
    ((hasLaw_map (by fun_prop)).fun_comp hY)

/-- **Weighted Bernstein concentration for independent negative binomial random variables**:
if `(Y i)` are mutually independent with `Y i ~ NB(r i, p i)` (`0 < r i`, `0 < p i < 1`), then
`μ.real {ω | t ≤ |∑ i ∈ s, w i * ((Y i ω : ℝ) - r i * (1 - p i) / p i)|}`
`≤ 2 * exp (-(1 / 4) * min (t ^ 2 / (2 * ∑ i ∈ s, (w i * a i) ^ 2)) (t / max_s |w i| * a i))`
where `a i = nbCenteredSubexpScale (r i) (p i)`. -/
theorem measureReal_abs_sum_sub_mean_ge_le_negativeBinomial
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : ι → Ω → ℕ}
    (h_indep : iIndepFun Y μ) {s : Finset ι} (hs : s.Nonempty)
    {r p : ι → ℝ} (hr : ∀ i ∈ s, 0 < r i) (hp0 : ∀ i ∈ s, 0 < p i) (hp1 : ∀ i ∈ s, p i < 1)
    (hY : ∀ i ∈ s, HasLaw (Y i) (negativeBinomialMeasure (r i) (p i)) μ)
    (w : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i ∈ s, w i * ((Y i ω : ℝ) - r i * (1 - p i) / p i)|} ≤
      2 * Real.exp (-(1 / 4 : ℝ) *
        min (t ^ 2 / (2 * ∑ i ∈ s, (w i * nbCenteredSubexpScale (r i) (p i)) ^ 2))
          (t / s.sup' hs (fun i ↦ |w i| * nbCenteredSubexpScale (r i) (p i)))) := by
  have := h_indep.isProbabilityMeasure
  have h_indep_c : iIndepFun (fun i ω ↦ (Y i ω : ℝ) - r i * (1 - p i) / p i) μ :=
    h_indep.comp (fun i (k : ℕ) ↦ (k : ℝ) - r i * (1 - p i) / p i) fun _ ↦ measurable_from_top
  exact measureReal_abs_sum_ge_le_quarter_of_hasTwoSidedSubGammaMGF h_indep_c hs
    (fun i hi ↦ nbCenteredSubexpScale_pos (hr i hi) (hp0 i hi) (hp1 i hi)) w
    (fun i hi ↦ hasTwoSidedSubGammaMGF_sub_mean_of_hasLaw_negativeBinomialMeasure
      (hr i hi) (hp0 i hi) (hp1 i hi) (hY i hi)) ht

/-- **Centered negative binomial finite maximum expectation inequality (no independence needed)**:
`∫ ω, s.sup' hs (fun i ↦ |(Y i ω : ℝ) - r i * (1 - p i) / p i|) ∂μ ≤`
`2 * A * √(log (2 * s.card)) + A * log (2 * s.card)`, where
`A = s.sup' hs (fun i ↦ nbCenteredSubexpScale (r i) (p i))`. -/
theorem integral_sup'_sub_mean_le_negativeBinomial
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ι → Ω → ℕ} {s : Finset ι} (hs : s.Nonempty)
    {r p : ι → ℝ} (hr : ∀ i ∈ s, 0 < r i) (hp0 : ∀ i ∈ s, 0 < p i) (hp1 : ∀ i ∈ s, p i < 1)
    (hY : ∀ i ∈ s, HasLaw (Y i) (negativeBinomialMeasure (r i) (p i)) μ) :
    ∫ ω, s.sup' hs (fun i ↦ |(Y i ω : ℝ) - r i * (1 - p i) / p i|) ∂μ ≤
      2 * s.sup' hs (fun i ↦ nbCenteredSubexpScale (r i) (p i)) *
          Real.sqrt (Real.log (2 * (s.card : ℝ))) +
        s.sup' hs (fun i ↦ nbCenteredSubexpScale (r i) (p i)) * Real.log (2 * (s.card : ℝ)) := by
  have hmax := HasTwoSidedSubGammaMGF.integral_sup'_abs_le_sup' hs fun i hi ↦
    hasTwoSidedSubGammaMGF_sub_mean_of_hasLaw_negativeBinomialMeasure
      (hr i hi) (hp0 i hi) (hp1 i hi) (hY i hi)
  have ha_nn : ∀ i ∈ s, 0 ≤ nbCenteredSubexpScale (r i) (p i) := fun i hi ↦
    (nbCenteredSubexpScale_pos (hr i hi) (hp0 i hi) (hp1 i hi)).le
  rw [coe_sup'_toNNReal_eq hs ha_nn,
    coe_sup'_toNNReal_eq hs (fun i hi ↦ by positivity [ha_nn i hi]),
    sup'_two_mul_sq hs ha_nn] at hmax
  set A : ℝ := s.sup' hs (fun i ↦ nbCenteredSubexpScale (r i) (p i))
  set L : ℝ := Real.log (2 * (s.card : ℝ))
  have hA : 0 ≤ A := (ha_nn hs.choose hs.choose_spec).trans
    (Finset.le_sup' (fun i ↦ nbCenteredSubexpScale (r i) (p i)) hs.choose_spec)
  have hL : 0 ≤ L :=
    Real.log_nonneg (by have h1 : (1 : ℝ) ≤ s.card := Nat.one_le_cast.mpr hs.card_pos; linarith)
  refine hmax.trans_eq ?_
  rw [show 2 * (2 * A ^ 2) * L = (2 * A) ^ 2 * L by ring,
    Real.sqrt_mul (sq_nonneg (2 * A)), Real.sqrt_sq (by positivity)]

/-- **Centered negative binomial finite maximum quantile tail bound (no independence needed)**:
for `t ≥ 0` and `A = s.sup' hs (fun i ↦ nbCenteredSubexpScale (r i) (p i))`,
`μ.real {ω | 2 * A * √(log (2 * s.card) + t) + A * (log (2 * s.card) + t) ≤`
`s.sup' hs (fun i ↦ |(Y i ω : ℝ) - r i * (1 - p i) / p i|)} ≤ exp (-t)`. -/
theorem measureReal_sup'_sub_mean_ge_le_negativeBinomial
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ι → Ω → ℕ} {s : Finset ι} (hs : s.Nonempty)
    {r p : ι → ℝ} (hr : ∀ i ∈ s, 0 < r i) (hp0 : ∀ i ∈ s, 0 < p i) (hp1 : ∀ i ∈ s, p i < 1)
    (hY : ∀ i ∈ s, HasLaw (Y i) (negativeBinomialMeasure (r i) (p i)) μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | 2 * s.sup' hs (fun i ↦ nbCenteredSubexpScale (r i) (p i)) *
          Real.sqrt (Real.log (2 * (s.card : ℝ)) + t) +
        s.sup' hs (fun i ↦ nbCenteredSubexpScale (r i) (p i)) *
          (Real.log (2 * (s.card : ℝ)) + t) ≤
        s.sup' hs (fun i ↦ |(Y i ω : ℝ) - r i * (1 - p i) / p i|)} ≤ Real.exp (-t) := by
  have ha_nn : ∀ i ∈ s, 0 ≤ nbCenteredSubexpScale (r i) (p i) := fun i hi ↦
    (nbCenteredSubexpScale_pos (hr i hi) (hp0 i hi) (hp1 i hi)).le
  have hA_pos : 0 < s.sup' hs (fun i ↦ nbCenteredSubexpScale (r i) (p i)) :=
    (nbCenteredSubexpScale_pos (hr hs.choose hs.choose_spec)
      (hp0 hs.choose hs.choose_spec) (hp1 hs.choose hs.choose_spec)).trans_le
      (Finset.le_sup' (fun i ↦ nbCenteredSubexpScale (r i) (p i)) hs.choose_spec)
  have hc_pos : 0 < s.sup' hs (fun i ↦ Real.toNNReal (nbCenteredSubexpScale (r i) (p i))) := by
    rw [← NNReal.coe_pos, coe_sup'_toNNReal_eq hs ha_nn]; exact hA_pos
  have hmax := HasTwoSidedSubGammaMGF.measureReal_sup'_abs_ge_le_sup' hs
    (fun i hi ↦ hasTwoSidedSubGammaMGF_sub_mean_of_hasLaw_negativeBinomialMeasure
      (hr i hi) (hp0 i hi) (hp1 i hi) (hY i hi)) (Or.inr hc_pos) ht
  rw [coe_sup'_toNNReal_eq hs ha_nn,
    coe_sup'_toNNReal_eq hs (fun i hi ↦ by positivity [ha_nn i hi]),
    sup'_two_mul_sq hs ha_nn] at hmax
  have hsqrt :
      √(2 * (2 * (s.sup' hs (fun i ↦ nbCenteredSubexpScale (r i) (p i))) ^ 2) *
          (Real.log (2 * (s.card : ℝ)) + t)) =
        2 * s.sup' hs (fun i ↦ nbCenteredSubexpScale (r i) (p i)) *
          √(Real.log (2 * (s.card : ℝ)) + t) := by
    rw [show 2 * (2 * (s.sup' hs (fun i ↦ nbCenteredSubexpScale (r i) (p i))) ^ 2) *
          (Real.log (2 * (s.card : ℝ)) + t) =
        (2 * s.sup' hs (fun i ↦ nbCenteredSubexpScale (r i) (p i))) ^ 2 *
          (Real.log (2 * (s.card : ℝ)) + t) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  simpa only [hsqrt] using hmax

/-- **Uncentered negative binomial finite maximum expectation bound (no independence needed)**:
`∫ ω, s.sup' hs (fun i ↦ (Y i ω : ℝ)) ∂μ ≤ B * log (2 * s.card)` where
`B = s.sup' hs (fun i ↦ nbPsi1Norm (r i) (p i))`. -/
theorem integral_sup'_le_negativeBinomial
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ι → Ω → ℕ} {s : Finset ι} (hs : s.Nonempty)
    {r p : ι → ℝ} (hr : ∀ i ∈ s, 0 < r i) (hp0 : ∀ i ∈ s, 0 < p i) (hp1 : ∀ i ∈ s, p i < 1)
    (hY : ∀ i ∈ s, HasLaw (Y i) (negativeBinomialMeasure (r i) (p i)) μ) :
    ∫ ω, s.sup' hs (fun i ↦ (Y i ω : ℝ)) ∂μ ≤
      s.sup' hs (fun i ↦ nbPsi1Norm (r i) (p i)) * Real.log (2 * (s.card : ℝ)) := by
  set B : ℝ := s.sup' hs (fun i ↦ nbPsi1Norm (r i) (p i))
  have hB_pos : 0 < B :=
    (nbPsi1Norm_pos (hr hs.choose hs.choose_spec) (hp0 hs.choose hs.choose_spec)
      (hp1 hs.choose hs.choose_spec)).trans_le
      (Finset.le_sup' (fun i ↦ nbPsi1Norm (r i) (p i)) hs.choose_spec)
  set M : Ω → ℝ := fun ω ↦ s.sup' hs (fun i ↦ (Y i ω : ℝ))
  have hY_meas : ∀ i ∈ s, AEStronglyMeasurable (fun ω ↦ (Y i ω : ℝ)) μ := fun i hi ↦
    (measurable_from_top.comp_aemeasurable (hY i hi).aemeasurable).aestronglyMeasurable
  have hM_int : Integrable M μ := integrable_finset_sup' hs fun i hi ↦
    integrable_of_eLuxemburgNorm_expPowerYoung_one (hY_meas i hi)
      (nbPsi1Norm_pos (hr i hi) (hp0 i hi) (hp1 i hi))
      (eLuxemburgNorm_expPowerYoung_one_of_hasLaw_negativeBinomialMeasure_le
        (hr i hi) (hp0 i hi) (hp1 i hi) (hY i hi))
  have hterm_exp_int : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp ((Y i ω : ℝ) / B)) μ := fun i hi ↦ by
    have hbi := nbPsi1Norm_pos (hr i hi) (hp0 i hi) (hp1 i hi)
    have htop := (integrable_exp_abs_div_of_eLuxemburgNorm_one (hY_meas i hi) hbi
      (eLuxemburgNorm_expPowerYoung_one_of_hasLaw_negativeBinomialMeasure_le
        (hr i hi) (hp0 i hi) (hp1 i hi) (hY i hi))).1
    refine htop.mono' (Real.continuous_exp.measurable.comp_aemeasurable
      ((hY_meas i hi).aemeasurable.div_const B)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    exact Real.exp_le_exp.2 (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hbi
      (Finset.le_sup' (fun j ↦ nbPsi1Norm (r j) (p j)) hi))
  have hsum_int : Integrable (fun ω ↦ ∑ i ∈ s, Real.exp ((Y i ω : ℝ) / B)) μ :=
    integrable_finsetSum s hterm_exp_int
  have hpw : ∀ ω : Ω, Real.exp (M ω / B) ≤ ∑ i ∈ s, Real.exp ((Y i ω : ℝ) / B) := fun ω ↦ by
    obtain ⟨i₀, hi₀, hM_eq⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ (Y i ω : ℝ))
    change Real.exp (s.sup' hs (fun i ↦ (Y i ω : ℝ)) / B) ≤ _
    rw [hM_eq]
    exact Finset.single_le_sum (f := fun i ↦ Real.exp ((Y i ω : ℝ) / B))
      (fun i _ ↦ Real.exp_nonneg _) hi₀
  have hM_exp_int : Integrable (fun ω ↦ Real.exp (M ω / B)) μ :=
    hsum_int.mono' (Real.continuous_exp.measurable.comp_aemeasurable
      (hM_int.aemeasurable.div_const B)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hpw ω)
  have hjensen : Real.exp ((∫ ω, M ω ∂μ) / B) ≤ ∫ ω, Real.exp (M ω / B) ∂μ := by
    simp_rw [div_eq_inv_mul]
    rw [← integral_const_mul]
    exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (by simp) (hM_int.const_mul B⁻¹)
      (by simpa only [Function.comp_def, div_eq_inv_mul] using hM_exp_int)
  have hsum_le : ∫ ω, ∑ i ∈ s, Real.exp ((Y i ω : ℝ) / B) ∂μ ≤ 2 * (s.card : ℝ) := by
    rw [integral_finsetSum s hterm_exp_int]
    have hterm_le : ∀ i ∈ s, ∫ ω, Real.exp ((Y i ω : ℝ) / B) ∂μ ≤ 2 := fun i hi ↦ by
      have hbi := nbPsi1Norm_pos (hr i hi) (hp0 i hi) (hp1 i hi)
      obtain ⟨hint_bi, hval_bi⟩ := integrable_exp_abs_div_of_eLuxemburgNorm_one (hY_meas i hi) hbi
        (eLuxemburgNorm_expPowerYoung_one_of_hasLaw_negativeBinomialMeasure_le
          (hr i hi) (hp0 i hi) (hp1 i hi) (hY i hi))
      refine (integral_mono (hterm_exp_int i hi) hint_bi fun ω ↦ ?_).trans hval_bi
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact Real.exp_le_exp.2 (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hbi
        (Finset.le_sup' (fun j ↦ nbPsi1Norm (r j) (p j)) hi))
    exact (Finset.sum_le_sum hterm_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
  have hcard_pos : 0 < 2 * (s.card : ℝ) := by
    have : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos; positivity
  have hexp_le : Real.exp ((∫ ω, M ω ∂μ) / B) ≤ Real.exp (Real.log (2 * (s.card : ℝ))) :=
    (hjensen.trans ((integral_mono hM_exp_int hsum_int hpw).trans hsum_le)).trans_eq
      (Real.exp_log hcard_pos).symm
  exact ((div_le_iff₀ hB_pos).1 (Real.exp_le_exp.mp hexp_le)).trans_eq (mul_comm _ B)

/-- **Uncentered negative binomial finite maximum sub-exponential tail bound (no independence
needed)**: for every `u : ℝ` (in particular `u ≥ 0`),
`μ.real {ω | u ≤ s.sup' hs (fun i ↦ (Y i ω : ℝ))} ≤ 2 * s.card * exp (-u / B)` where
`B = s.sup' hs (fun i ↦ nbPsi1Norm (r i) (p i))`. -/
theorem measureReal_sup'_ge_le_negativeBinomial
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ι → Ω → ℕ} {s : Finset ι} (hs : s.Nonempty)
    {r p : ι → ℝ} (hr : ∀ i ∈ s, 0 < r i) (hp0 : ∀ i ∈ s, 0 < p i) (hp1 : ∀ i ∈ s, p i < 1)
    (hY : ∀ i ∈ s, HasLaw (Y i) (negativeBinomialMeasure (r i) (p i)) μ) (u : ℝ) :
    μ.real {ω | u ≤ s.sup' hs (fun i ↦ (Y i ω : ℝ))} ≤
      2 * (s.card : ℝ) * Real.exp (-u / s.sup' hs (fun i ↦ nbPsi1Norm (r i) (p i))) := by
  set B : ℝ := s.sup' hs (fun i ↦ nbPsi1Norm (r i) (p i))
  have hB_pos : 0 < B :=
    (nbPsi1Norm_pos (hr hs.choose hs.choose_spec) (hp0 hs.choose hs.choose_spec)
      (hp1 hs.choose hs.choose_spec)).trans_le
      (Finset.le_sup' (fun i ↦ nbPsi1Norm (r i) (p i)) hs.choose_spec)
  rw [show {ω | u ≤ s.sup' hs (fun i ↦ (Y i ω : ℝ))} = ⋃ i ∈ s, {ω | u ≤ (Y i ω : ℝ)} by
    ext ω; simp [Finset.le_sup'_iff]]
  have hbiUnion : μ.real (⋃ i ∈ s, {ω | u ≤ (Y i ω : ℝ)}) ≤
      ∑ i ∈ s, μ.real {ω | u ≤ (Y i ω : ℝ)} := by
    have hle := measure_biUnion_finset_le (μ := μ) s (fun i ↦ {ω | u ≤ (Y i ω : ℝ)})
    have hne : ∑ i ∈ s, μ {ω | u ≤ (Y i ω : ℝ)} ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun i _ ↦ measure_ne_top _ _
    exact (ENNReal.toReal_mono hne hle).trans_eq (ENNReal.toReal_sum fun i _ ↦ measure_ne_top _ _)
  refine hbiUnion.trans ?_
  have hterm : ∀ i ∈ s, μ.real {ω | u ≤ (Y i ω : ℝ)} ≤ 2 * Real.exp (-u / B) := fun i hi ↦ by
    have hbi := nbPsi1Norm_pos (hr i hi) (hp0 i hi) (hp1 i hi)
    have hmeas_Y : AEMeasurable (fun ω ↦ (Y i ω : ℝ)) μ :=
      measurable_from_top.comp_aemeasurable (hY i hi).aemeasurable
    have hmeas_exp : AEMeasurable (fun ω ↦ ENNReal.ofReal (Real.exp ((Y i ω : ℝ) / B))) μ :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (Real.measurable_exp.comp_aemeasurable (hmeas_Y.div_const B))
    have hsub : {ω | u ≤ (Y i ω : ℝ)} ⊆
        {ω | ENNReal.ofReal (Real.exp (u / B)) ≤
          ENNReal.ofReal (Real.exp ((Y i ω : ℝ) / B))} := fun ω hω ↦
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hω hB_pos.le))
    have hmk : ENNReal.ofReal (Real.exp (u / B)) * μ {ω | u ≤ (Y i ω : ℝ)} ≤ 2 := by
      refine (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans ?_
      refine (mul_meas_ge_le_lintegral₀ hmeas_exp _).trans ?_
      refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hbi
          (Finset.le_sup' (fun j ↦ nbPsi1Norm (r j) (p j)) hi)))).trans ?_
      exact lintegral_exp_div_nbPsi1Norm_le_two (hr i hi) (hp0 i hi) (hp1 i hi) (hY i hi)
    have hreal := ENNReal.toReal_mono ENNReal.ofNat_ne_top hmk
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
      ENNReal.toReal_ofNat] at hreal
    calc μ.real {ω | u ≤ (Y i ω : ℝ)}
        = Real.exp (-u / B) * (Real.exp (u / B) * μ.real {ω | u ≤ (Y i ω : ℝ)}) := by
          rw [← mul_assoc, ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-u / B) * 2 := mul_le_mul_of_nonneg_left hreal (Real.exp_nonneg _)
      _ = 2 * Real.exp (-u / B) := mul_comm _ _
  exact (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; ring)

/-- **Exact value of `nbPsi1Norm` at `(r, p) = (1, 1 / 2)`**:
`nbPsi1Norm 1 (1 / 2) = (Real.log (3 / 2))⁻¹`. -/
theorem nbPsi1Norm_one_half : nbPsi1Norm 1 (1 / 2 : ℝ) = (Real.log (3 / 2))⁻¹ := by
  rw [nbPsi1Norm_def, div_one, show Real.rpow 2 1 = (2 : ℝ) ^ (1 : ℝ) from rfl, Real.rpow_one]
  norm_num

/-- **Non-vacuity and sub-exponential separation witness at `(r, p) = (1, 1 / 2)`**:
under `μ = negativeBinomialMeasure 1 (1 / 2)`, `id : ℕ → ℕ` is a non-degenerate negative binomial
law with `nbPsi1Norm 1 (1 / 2) = (Real.log (3 / 2))⁻¹ > 0`, finite $\psi_1$-Orlicz norm
`≤ (Real.log (3 / 2))⁻¹`, centered two-sided sub-gamma MGF, and no sub-Gaussian MGF at any
variance proxy `σ : ℝ≥0`. -/
theorem exists_nontrivial_nbPsi1Norm_witness :
    let μ : Measure ℕ := negativeBinomialMeasure 1 (1 / 2)
    IsProbabilityMeasure μ ∧
      nbPsi1Norm 1 (1 / 2) = (Real.log (3 / 2))⁻¹ ∧
      0 < nbPsi1Norm 1 (1 / 2) ∧
      0 < nbCenteredSubexpScale 1 (1 / 2) ∧
      μ.real {0} = 1 / 2 ∧
      μ.real {1} = 1 / 4 ∧
      MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (Nat.cast : ℕ → ℝ) μ ≤
        ENNReal.ofReal (Real.log (3 / 2))⁻¹ ∧
      HasTwoSidedSubGammaMGF (fun k : ℕ ↦ (k : ℝ) - 1)
        (Real.toNNReal (2 * (nbCenteredSubexpScale 1 (1 / 2)) ^ 2))
        (Real.toNNReal (nbCenteredSubexpScale 1 (1 / 2))) μ ∧
      ∀ σ : ℝ≥0, ¬ HasSubgaussianMGF (fun k : ℕ ↦ (k : ℝ) - 1) σ μ := by
  dsimp only
  set μ : Measure ℕ := negativeBinomialMeasure 1 (1 / 2)
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_negativeBinomialMeasure zero_le_one (by norm_num) (by norm_num)
  have hlaw : HasLaw (id : ℕ → ℕ) μ μ := HasLaw.id
  have hsg : HasTwoSidedSubGammaMGF (fun k : ℕ ↦ (k : ℝ) - 1)
      (Real.toNNReal (2 * (nbCenteredSubexpScale 1 (1 / 2)) ^ 2))
      (Real.toNNReal (nbCenteredSubexpScale 1 (1 / 2))) μ := by
    have h0 := hasTwoSidedSubGammaMGF_sub_mean_of_hasLaw_negativeBinomialMeasure
      (μ := μ) zero_lt_one (by norm_num) (by norm_num) hlaw
    have hmean1 : (1 : ℝ) * (1 - 1 / 2) / (1 / 2) = 1 := by norm_num
    rwa [hmean1] at h0
  refine ⟨hprob, nbPsi1Norm_one_half, nbPsi1Norm_pos zero_lt_one (by norm_num) (by norm_num),
    nbCenteredSubexpScale_pos zero_lt_one (by norm_num) (by norm_num), ?_, ?_, ?_, hsg, ?_⟩
  · rw [negativeBinomialMeasure_real_singleton_zero zero_le_one (by norm_num) (by norm_num)]
    norm_num
  · rw [negativeBinomialMeasure_real_singleton zero_le_one (by norm_num) (by norm_num),
      negativeBinomialWeightReal_eq_coeff zero_le_one]
    norm_num
  · rw [← nbPsi1Norm_one_half]
    exact eLuxemburgNorm_expPowerYoung_one_of_hasLaw_negativeBinomialMeasure_le
      zero_lt_one (by norm_num) (by norm_num) hlaw
  · intro σ hsub
    have hint : Integrable (fun k : ℕ ↦ Real.exp (Real.log 2 * ((k : ℝ) - 1))) μ :=
      hsub.integrable_exp_mul (Real.log 2)
    have hint_cast : Integrable (fun x : ℝ ↦ Real.exp (Real.log 2 * x))
        (μ.map (Nat.cast : ℕ → ℝ)) := by
      rw [(MeasurableEmbedding.natCast (α := ℝ)).integrable_map_iff]
      have heq : (fun k : ℕ ↦ Real.exp (Real.log 2 * (k : ℝ))) =
          fun k : ℕ ↦ Real.exp (Real.log 2) * Real.exp (Real.log 2 * ((k : ℝ) - 1)) := by
        funext k; rw [← Real.exp_add]; congr 1; ring
      simpa only [Function.comp_def, heq] using hint.const_mul (Real.exp (Real.log 2))
    have hdom := (integrable_exp_mul_id_map_cast_negativeBinomialMeasure_iff
      zero_lt_one (by norm_num) (Real.log 2)).1 hint_cast
    rw [Real.exp_log zero_lt_two] at hdom
    norm_num at hdom

end NegativeBinomialSubexp

end ProbabilityTheory
