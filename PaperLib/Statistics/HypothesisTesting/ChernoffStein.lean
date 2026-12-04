module

public import PaperLib.Statistics.HypothesisTesting.TypeTwoError
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Bernoulli

import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.StrongLaw

/-!
# The Chernoff–Stein Lemma Across Finite-KL, Infinite-KL, and Singular Regimes

Asymptotic exponential decay rates for the optimal randomized (`minTypeIIError`) and deterministic
(`minDetTypeIIError`) Type II error probabilities of level-$\alpha$ binary hypothesis tests on
$n$ i.i.d. observations:

1. **Likelihood-ratio acceptance sets and strong-law tails**: lower and upper empirical
   log-likelihood-ratio acceptance regions (`steinLowerAcceptSet`, `steinUpperAcceptSet`),
   finite-sample change-of-measure exponential achievability and uniform converse bounds, and
   strong-law convergence of rejection-tail probabilities under finite KL.
2. **The Chernoff–Stein lemma across all regimes**: finite-KL achievability, uniform converse (even
   when `klDiv P Q = 0`), exact exponent limit (`tendsto_neg_inv_mul_log_minTypeIIError_klDiv`),
   deterministic equivalence (`tendsto_neg_inv_mul_log_minDetTypeIIError_klDiv`), infinite-KL
   divergence under `P ≪ Q` (`tendsto_neg_inv_mul_log_minTypeIIError_atTop_of_ac_of_klDiv_eq_top`),
   and singular finite-sample zeroing (`eventually_minTypeIIError_eq_zero_of_not_ac`).
3. **Concrete Bernoulli and singular point-mass witnesses on `Bool`**: closed-form binary KL
   formulas, positive-KL and zero-KL Bernoulli exponent limits, and singular Dirac zeroing.

## Main declarations

- **Likelihood-ratio acceptance sets**:
  `ProbabilityTheory.steinLowerAcceptSet`, `ProbabilityTheory.steinLowerAcceptSet_def`,
  `ProbabilityTheory.mem_steinLowerAcceptSet_iff`,
  `ProbabilityTheory.measurableSet_steinLowerAcceptSet`,
  `ProbabilityTheory.steinUpperAcceptSet`, `ProbabilityTheory.steinUpperAcceptSet_def`,
  `ProbabilityTheory.mem_steinUpperAcceptSet_iff`,
  `ProbabilityTheory.measurableSet_steinUpperAcceptSet`,
  `ProbabilityTheory.measureReal_steinLowerAcceptSet_le_exp`,
  `ProbabilityTheory.le_testPower_one_sub_of_steinUpperAcceptSet`,
  `ProbabilityTheory.tendsto_measureReal_compl_steinLowerAcceptSet`,
  `ProbabilityTheory.tendsto_measureReal_compl_steinUpperAcceptSet`.
- **The Chernoff–Stein lemma across all regimes**:
  `ProbabilityTheory.eventually_minDetTypeIIError_le_exp`,
  `ProbabilityTheory.eventually_minTypeIIError_le_exp`,
  `ProbabilityTheory.eventually_le_minTypeIIError`,
  `ProbabilityTheory.eventually_le_minDetTypeIIError`,
  `ProbabilityTheory.tendsto_neg_inv_mul_log_minTypeIIError_klDiv`,
  `ProbabilityTheory.tendsto_neg_inv_mul_log_minDetTypeIIError_klDiv`,
  `ProbabilityTheory.tendsto_neg_inv_mul_log_minTypeIIError_atTop_of_ac_of_klDiv_eq_top`,
  `ProbabilityTheory.minDetTypeIIError_eq_zero_of_measure_zero`,
  `ProbabilityTheory.eventually_minTypeIIError_eq_zero_of_not_ac`.
- **Bernoulli and singular witnesses on `Bool`**:
  `ProbabilityTheory.klDiv_bernoulliMeasure_of_mem_Ioo`,
  `ProbabilityTheory.toReal_klDiv_bernoulliMeasure_of_mem_Ioo`,
  `ProbabilityTheory.tendsto_neg_inv_mul_log_minTypeIIError_bernoulli`,
  `ProbabilityTheory.exists_bernoulli_chernoffStein_witness`,
  `ProbabilityTheory.exists_zero_klDiv_chernoffStein_witness`,
  `ProbabilityTheory.minTypeIIError_dirac_true_dirac_false`.
-/

public section

open Filter InformationTheory MeasureTheory Set
open scoped ENNReal NNReal Topology unitInterval

namespace ProbabilityTheory

/-! ### Private helpers for tests, product measures, and SLLN tails -/

section Helpers

private lemma isRandomizedTest_one_sub {Ω : Type*} [MeasurableSpace Ω] {φ : Ω → ℝ}
    (hφ : IsRandomizedTest φ) : IsRandomizedTest (fun x ↦ 1 - φ x) :=
  (isRandomizedTest_iff).2 ⟨measurable_const.sub hφ.measurable,
    fun x ↦ ⟨sub_nonneg.mpr (hφ.le_one x), sub_le_self 1 (hφ.nonneg x)⟩⟩

private lemma testPower_one_sub {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {φ : Ω → ℝ} (hφ : IsRandomizedTest φ) :
    testPower (fun x ↦ 1 - φ x) μ = 1 - testPower φ μ := by
  rw [testPower_def, testPower_def, integral_sub (integrable_const 1) (hφ.integrable μ),
    integral_const, probReal_univ, smul_eq_mul, mul_one]

private lemma measurableSet_pi_good_rnDeriv {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) (n : ℕ) :
    MeasurableSet {x : Fin n → X | ∀ i, P.rnDeriv Q (x i) ≠ 0 ∧ P.rnDeriv Q (x i) ≠ ∞} := by
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i : Fin n ↦ ?_
  have hm : Measurable (fun x : Fin n → X ↦ P.rnDeriv Q (x i)) :=
    (Measure.measurable_rnDeriv P Q).comp (measurable_pi_apply i)
  exact (hm (measurableSet_singleton 0)).compl.inter (hm (measurableSet_singleton ∞)).compl

private lemma prod_rnDeriv_eq_ofReal_exp_sum_llr {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) {n : ℕ} {x : Fin n → X}
    (hx : ∀ i, P.rnDeriv Q (x i) ≠ 0 ∧ P.rnDeriv Q (x i) ≠ ∞) :
    ∏ i : Fin n, P.rnDeriv Q (x i) =
      ENNReal.ofReal (Real.exp (∑ i : Fin n, llr P Q (x i))) := by
  have hterm : ∀ i : Fin n, P.rnDeriv Q (x i) = ENNReal.ofReal (Real.exp (llr P Q (x i))) :=
    fun i ↦ by rw [llr_def, Real.exp_log (ENNReal.toReal_pos (hx i).1 (hx i).2),
      ENNReal.ofReal_toReal (hx i).2]
  rw [Finset.prod_congr rfl fun i _ ↦ hterm i,
    ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le), Real.exp_sum]

private lemma pi_eq_withDensity_rnDeriv {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ P) =
      (Measure.pi fun _ : Fin n ↦ Q).withDensity (fun x ↦ ∏ i : Fin n, P.rnDeriv Q (x i)) := by
  have hwith : Q.withDensity (P.rnDeriv Q) = P := Measure.withDensity_rnDeriv_eq P Q hPQ
  let _hsf : ∀ _ : Fin n, SigmaFinite (Q.withDensity (P.rnDeriv Q)) := fun _ ↦ by
    rw [hwith]; infer_instance
  simpa only [hwith] using
    TauCeti.pi_withDensity (fun _ : Fin n ↦ Q) (fun _ ↦ Measure.measurable_rnDeriv P Q)

private lemma map_infinitePi_fin {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ P).map (fun (ω : ℕ → X) (i : Fin n) ↦ ω i) =
      Measure.pi fun _ : Fin n ↦ P := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hmeas : Measurable (fun (ω : ℕ → X) (i : Fin n) ↦ ω i) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
  have hpre : (fun (ω : ℕ → X) (i : Fin n) ↦ ω i) ⁻¹' (Set.univ.pi s) =
      (Finset.range n : Set ℕ).pi fun i ↦ if hi : i < n then s ⟨i, hi⟩ else Set.univ := by
    ext ω; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Finset.mem_coe, Finset.mem_range]
    exact ⟨fun h i hi ↦ by simpa [hi] using h ⟨i, hi⟩,
      fun h i ↦ by simpa [i.isLt] using h i.1 i.2⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs), hpre,
    Measure.infinitePi_pi _ fun i _ ↦ by
      split_ifs with hin
      · exact hs ⟨i, hin⟩
      · exact MeasurableSet.univ]
  let g : ℕ → ℝ≥0∞ := fun i ↦ if hi : i < n then P (s ⟨i, hi⟩) else 1
  rw [Finset.prod_congr rfl fun i hi ↦ show P (if hi : i < n then s ⟨i, hi⟩ else Set.univ) =
      g i from by simp [g, Finset.mem_range.1 hi], ← Fin.prod_univ_eq_prod_range g n]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [g, i.isLt]

private lemma tendsto_pi_measureReal_avg_abs_ge {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] {f : X → ℝ} (hmf : Measurable f)
    (hint : Integrable f P) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → X | ε ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) - ∫ y, f y ∂P|})
      atTop (𝓝 0) := by
  let Pℕ := Measure.infinitePi fun _ : ℕ ↦ P
  let avg : ℕ → (ℕ → X) → ℝ := fun n ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (ω i)
  have hsl : ∀ᵐ ω ∂Pℕ, Tendsto (fun n ↦ avg n ω) atTop (𝓝 (∫ y, f y ∂P)) := by
    filter_upwards [TauCeti.Probability.strong_law_ae_infinitePi P hint] with ω hω
    simpa only [avg, smul_eq_mul] using hω
  have hmeas_avg : ∀ n, AEStronglyMeasurable (avg n) Pℕ := fun n ↦
    (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      hmf.comp (measurable_pi_apply i))).aestronglyMeasurable
  refine ((tendstoInMeasure_iff_measureReal_dist.1
    (tendstoInMeasure_of_tendsto_ae hmeas_avg hsl)) ε hε).congr fun n ↦ ?_
  have hproj : Measurable (fun (ω : ℕ → X) (i : Fin n) ↦ ω i) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
  have hset_meas : MeasurableSet {x : Fin n → X |
      ε ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) - ∫ y, f y ∂P|} :=
    measurableSet_le measurable_const ((measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      hmf.comp (measurable_pi_apply i))).sub measurable_const).norm
  rw [← map_infinitePi_fin P n, map_measureReal_apply hproj hset_meas]
  congr 1; ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Real.dist_eq, avg]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ f (ω i)) n]

private lemma measureReal_le_of_subset_bad_union {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    {n : ℕ} {S T : Set (Fin n → X)}
    (hsub : S ⊆ {x | ¬ ∀ i, P.rnDeriv Q (x i) ≠ 0 ∧ P.rnDeriv Q (x i) ≠ ∞} ∪ T) :
    (Measure.pi fun _ : Fin n ↦ P).real S ≤ (Measure.pi fun _ : Fin n ↦ P).real T := by
  have hae_good : ∀ᵐ y ∂P, P.rnDeriv Q y ≠ 0 ∧ P.rnDeriv Q y ≠ ∞ := by
    filter_upwards [Measure.rnDeriv_pos hPQ, hPQ.ae_le (Measure.rnDeriv_lt_top P Q)] with y h0 ht
    exact ⟨h0.ne', ht.ne⟩
  let bad : Set X := {y | ¬ (P.rnDeriv Q y ≠ 0 ∧ P.rnDeriv Q y ≠ ∞)}
  have hbad_meas : MeasurableSet bad :=
    (((Measure.measurable_rnDeriv P Q) (measurableSet_singleton 0)).compl.inter
      ((Measure.measurable_rnDeriv P Q) (measurableSet_singleton ∞)).compl).compl
  have hsub_bad : {x : Fin n → X | ¬ ∀ i, P.rnDeriv Q (x i) ≠ 0 ∧ P.rnDeriv Q (x i) ≠ ∞} ⊆
      ⋃ i : Fin n, (fun x : Fin n → X ↦ x i) ⁻¹' bad := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq, not_forall] at hx; obtain ⟨i, hi⟩ := hx
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  have hbad_pi : (Measure.pi fun _ : Fin n ↦ P)
      {x : Fin n → X | ¬ ∀ i, P.rnDeriv Q (x i) ≠ 0 ∧ P.rnDeriv Q (x i) ≠ ∞} = 0 :=
    measure_mono_null hsub_bad (measure_iUnion_null fun i ↦ by
      rw [(measurePreserving_eval (fun _ : Fin n ↦ P) i).measure_preimage
        hbad_meas.nullMeasurableSet, ae_iff.1 hae_good])
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq ?_)
  rw [measureReal_def, hbad_pi]; simp

private lemma tendsto_neg_inv_mul_log_of_sandwiched {a b : ℕ → ℝ} {L c : ℝ} (hc : 0 < c)
    (h1 : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, b n ≤ Real.exp (-(n : ℝ) * (L - ε)))
    (h2 : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, c * Real.exp (-(n : ℝ) * (L + ε)) ≤ a n)
    (hle : ∀ᶠ n : ℕ in atTop, a n ≤ b n) :
    Tendsto (fun n : ℕ ↦ -((n : ℝ)⁻¹ * Real.log (a n))) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]; intro δ hδ; have hδ2 : 0 < δ / 2 := half_pos hδ
  have hc_log : Tendsto (fun n : ℕ ↦ -((n : ℝ)⁻¹ * Real.log c)) atTop (𝓝 0) := by
    simpa only [zero_mul, neg_zero, Function.comp_def] using
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (Real.log c)).neg
  refine eventually_atTop.1 ?_
  filter_upwards [h1 (δ / 2) hδ2, h2 (δ / 2) hδ2, hle, eventually_ge_atTop 1,
    hc_log.eventually (gt_mem_nhds hδ2)] with n hb ha hab hn hclog
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn_inv : 0 < (n : ℝ)⁻¹ := inv_pos.2 hn_pos
  have ha_pos : 0 < a n := (mul_pos hc (Real.exp_pos _)).trans_le ha
  have hlog_ub : Real.log (a n) ≤ -(n : ℝ) * (L - δ / 2) := (Real.log_le_log ha_pos hab).trans
    ((Real.log_le_log (ha_pos.trans_le hab) hb).trans_eq (Real.log_exp _))
  have hlog_lb : Real.log c + -(n : ℝ) * (L + δ / 2) ≤ Real.log (a n) := by
    rw [← Real.log_exp (-(n : ℝ) * (L + δ / 2)), ← Real.log_mul hc.ne' (Real.exp_pos _).ne']
    exact Real.log_le_log (mul_pos hc (Real.exp_pos _)) ha
  have hleft : L - δ < -((n : ℝ)⁻¹ * Real.log (a n)) := by
    have hmul := neg_le_neg (mul_le_mul_of_nonneg_left hlog_ub hn_inv.le)
    rw [show -((n : ℝ)⁻¹ * (-(n : ℝ) * (L - δ / 2))) = L - δ / 2 by field_simp [hn_pos.ne']]
      at hmul
    linarith
  have hright : -((n : ℝ)⁻¹ * Real.log (a n)) < L + δ := by
    have hmul := neg_le_neg (mul_le_mul_of_nonneg_left hlog_lb hn_inv.le)
    rw [show -((n : ℝ)⁻¹ * (Real.log c + -(n : ℝ) * (L + δ / 2))) =
        (L + δ / 2) + -((n : ℝ)⁻¹ * Real.log c) by field_simp [hn_pos.ne']; ring] at hmul
    linarith
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

end Helpers

/-! ### Likelihood-ratio acceptance sets, change-of-measure bounds, and SLLN tails -/

section AcceptSets

variable {X : Type*} [MeasurableSpace X]

/-- The lower likelihood-ratio acceptance region for the Chernoff–Stein achievability test. -/
def steinLowerAcceptSet (P Q : Measure X) (r : ℝ) (n : ℕ) : Set (Fin n → X) :=
  {x | (∀ i, P.rnDeriv Q (x i) ≠ 0 ∧ P.rnDeriv Q (x i) ≠ ∞) ∧
    r ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, llr P Q (x i)}

/-- Definitional unfolding of `ProbabilityTheory.steinLowerAcceptSet`. -/
lemma steinLowerAcceptSet_def (P Q : Measure X) (r : ℝ) (n : ℕ) :
    steinLowerAcceptSet P Q r n = {x | (∀ i, P.rnDeriv Q (x i) ≠ 0 ∧ P.rnDeriv Q (x i) ≠ ∞) ∧
      r ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, llr P Q (x i)} := by rfl

/-- Membership characterization for `ProbabilityTheory.steinLowerAcceptSet`. -/
@[simp, grind =]
lemma mem_steinLowerAcceptSet_iff (P Q : Measure X) (r : ℝ) (n : ℕ) (x : Fin n → X) :
    x ∈ steinLowerAcceptSet P Q r n ↔ (∀ i, P.rnDeriv Q (x i) ≠ 0 ∧ P.rnDeriv Q (x i) ≠ ∞) ∧
      r ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, llr P Q (x i) := by
  rw [steinLowerAcceptSet_def]; rfl

/-- Measurability of `ProbabilityTheory.steinLowerAcceptSet`. -/
lemma measurableSet_steinLowerAcceptSet (P Q : Measure X) (r : ℝ) (n : ℕ) :
    MeasurableSet (steinLowerAcceptSet P Q r n) :=
  (measurableSet_pi_good_rnDeriv P Q n).inter (measurableSet_le measurable_const
    (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (MeasureTheory.measurable_llr P Q).comp (measurable_pi_apply i))))

/-- The upper likelihood-ratio acceptance region for the Chernoff–Stein converse bound. -/
def steinUpperAcceptSet (P Q : Measure X) (r : ℝ) (n : ℕ) : Set (Fin n → X) :=
  {x | (∀ i, P.rnDeriv Q (x i) ≠ 0 ∧ P.rnDeriv Q (x i) ≠ ∞) ∧
    (n : ℝ)⁻¹ * ∑ i : Fin n, llr P Q (x i) ≤ r}

/-- Definitional unfolding of `ProbabilityTheory.steinUpperAcceptSet`. -/
lemma steinUpperAcceptSet_def (P Q : Measure X) (r : ℝ) (n : ℕ) :
    steinUpperAcceptSet P Q r n = {x | (∀ i, P.rnDeriv Q (x i) ≠ 0 ∧ P.rnDeriv Q (x i) ≠ ∞) ∧
      (n : ℝ)⁻¹ * ∑ i : Fin n, llr P Q (x i) ≤ r} := by rfl

/-- Membership characterization for `ProbabilityTheory.steinUpperAcceptSet`. -/
@[simp, grind =]
lemma mem_steinUpperAcceptSet_iff (P Q : Measure X) (r : ℝ) (n : ℕ) (x : Fin n → X) :
    x ∈ steinUpperAcceptSet P Q r n ↔ (∀ i, P.rnDeriv Q (x i) ≠ 0 ∧ P.rnDeriv Q (x i) ≠ ∞) ∧
      (n : ℝ)⁻¹ * ∑ i : Fin n, llr P Q (x i) ≤ r := by
  rw [steinUpperAcceptSet_def]; rfl

/-- Measurability of `ProbabilityTheory.steinUpperAcceptSet`. -/
lemma measurableSet_steinUpperAcceptSet (P Q : Measure X) (r : ℝ) (n : ℕ) :
    MeasurableSet (steinUpperAcceptSet P Q r n) :=
  (measurableSet_pi_good_rnDeriv P Q n).inter (measurableSet_le (measurable_const.mul
    (Finset.measurable_sum _ fun i _ ↦
      (MeasureTheory.measurable_llr P Q).comp (measurable_pi_apply i))) measurable_const)

/-- **Change-of-measure upper bound (Achievability)**: when `P ≪ Q`, the $Q^{\otimes n}$-measure
of `steinLowerAcceptSet P Q r n` is at most $\exp(-n r)$. -/
theorem measureReal_steinLowerAcceptSet_le_exp {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (r : ℝ) (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ Q).real (steinLowerAcceptSet P Q r n) ≤
      Real.exp (-(n : ℝ) * r) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [measureReal_le_one]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  let Qn := Measure.pi fun _ : Fin n ↦ Q; let A := steinLowerAcceptSet P Q r n
  have hA_meas : MeasurableSet A := measurableSet_steinLowerAcceptSet P Q r n
  let d : (Fin n → X) → ℝ≥0∞ := fun x ↦ ∏ i : Fin n, P.rnDeriv Q (x i)
  have hmul_le : ENNReal.ofReal (Real.exp ((n : ℝ) * r)) * Qn A ≤ 1 := calc
    ENNReal.ofReal (Real.exp ((n : ℝ) * r)) * Qn A
      = ∫⁻ _ in A, ENNReal.ofReal (Real.exp ((n : ℝ) * r)) ∂Qn := by rw [setLIntegral_const]
    _ ≤ ∫⁻ x in A, d x ∂Qn := lintegral_mono_ae (ae_restrict_of_forall_mem hA_meas fun x hx ↦ by
        rw [mem_steinLowerAcceptSet_iff] at hx
        have hmul := mul_le_mul_of_nonneg_left hx.2 hn_pos.le
        rw [mul_inv_cancel_left₀ hn_pos.ne'] at hmul
        dsimp only [d]; rw [prod_rnDeriv_eq_ofReal_exp_sum_llr P Q hx.1]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hmul))
    _ = (Measure.pi fun _ : Fin n ↦ P) A := by
        rw [pi_eq_withDensity_rnDeriv P Q hPQ n, withDensity_apply d hA_meas]
    _ ≤ 1 := prob_le_one
  have hinv : ENNReal.ofReal (Real.exp (-(n : ℝ) * r)) *
      ENNReal.ofReal (Real.exp ((n : ℝ) * r)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      show -(n : ℝ) * r + (n : ℝ) * r = 0 by ring, Real.exp_zero, ENNReal.ofReal_one]
  have hQ_le : Qn A ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * r)) := calc
    Qn A = ENNReal.ofReal (Real.exp (-(n : ℝ) * r)) *
        (ENNReal.ofReal (Real.exp ((n : ℝ) * r)) * Qn A) := by rw [← mul_assoc, hinv, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * r)) * 1 := by gcongr
    _ = ENNReal.ofReal (Real.exp (-(n : ℝ) * r)) := mul_one _
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hQ_le).trans_eq
    (ENNReal.toReal_ofReal (Real.exp_pos _).le)

/-- **Change-of-measure lower bound (Converse)**: when `P ≪ Q`, any randomized test `φ` of level
`α` satisfies `(1 - α - P^n((B_n)ᶜ)) * exp(-n r) ≤ testPower (1 - φ) Q^n` where
`B_n = steinUpperAcceptSet P Q r n`. -/
theorem le_testPower_one_sub_of_steinUpperAcceptSet {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (r α : ℝ) (n : ℕ) {φ : (Fin n → X) → ℝ}
    (hφ : IsRandomizedTest φ) (hsize : testPower φ (Measure.pi fun _ : Fin n ↦ P) ≤ α) :
    (1 - α - (Measure.pi fun _ : Fin n ↦ P).real (steinUpperAcceptSet P Q r n)ᶜ) *
        Real.exp (-(n : ℝ) * r) ≤
      testPower (fun x ↦ 1 - φ x) (Measure.pi fun _ : Fin n ↦ Q) := by
  let Pn := Measure.pi fun _ : Fin n ↦ P; let Qn := Measure.pi fun _ : Fin n ↦ Q
  let B := steinUpperAcceptSet P Q r n
  have hB_meas : MeasurableSet B := measurableSet_steinUpperAcceptSet P Q r n
  let ψ : (Fin n → X) → ℝ := fun x ↦ 1 - φ x
  have hψ : IsRandomizedTest ψ := isRandomizedTest_one_sub hφ
  let d : (Fin n → X) → ℝ≥0∞ := fun x ↦ ∏ i : Fin n, P.rnDeriv Q (x i)
  have hd_meas : Measurable d := Finset.measurable_prod _ fun i _ ↦
    (Measure.measurable_rnDeriv P Q).comp (measurable_pi_apply i)
  have hd_le : ∀ x ∈ B, d x ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * r)) := fun x hx ↦ by
    rw [mem_steinUpperAcceptSet_iff] at hx
    have hsum : ∑ i : Fin n, llr P Q (x i) ≤ (n : ℝ) * r := by
      rcases n.eq_zero_or_pos with rfl | hn
      · simp
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
        have hmul := mul_le_mul_of_nonneg_left hx.2 hn_pos.le
        rwa [mul_inv_cancel_left₀ hn_pos.ne'] at hmul
    dsimp only [d]; rw [prod_rnDeriv_eq_ofReal_exp_sum_llr P Q hx.1]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hsum)
  have hint_ψ : Integrable ψ Pn := hψ.integrable Pn
  have hsplit := (integral_add_compl hB_meas hint_ψ).symm
  have hcompl_le : ∫ x in Bᶜ, ψ x ∂Pn ≤ Pn.real Bᶜ := (setIntegral_mono_on hint_ψ.integrableOn
    integrableOn_const hB_meas.compl fun x _ ↦ hψ.le_one x).trans_eq (by simp [measureReal_def])
  have htotal : 1 - α ≤ ∫ x, ψ x ∂Pn := by rw [← testPower_def, testPower_one_sub Pn hφ]; linarith
  have hset_ge : 1 - α - Pn.real Bᶜ ≤ ∫ x in B, ψ x ∂Pn := by linarith
  have hset_le : ∫ x in B, ψ x ∂Pn ≤ Real.exp ((n : ℝ) * r) * testPower ψ Qn := by
    refine (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (Real.exp_pos _).le (hψ.testPower_nonneg Qn))).1 ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
      ofReal_integral_eq_lintegral_ofReal hint_ψ.integrableOn (ae_of_all _ fun x ↦ hψ.nonneg x),
      testPower_def,
      ofReal_integral_eq_lintegral_ofReal (hψ.integrable Qn) (ae_of_all _ fun x ↦ hψ.nonneg x)]
    dsimp only [Pn, Qn]
    rw [pi_eq_withDensity_rnDeriv P Q hPQ n,
      setLIntegral_withDensity_eq_setLIntegral_mul _ hd_meas hψ.measurable.ennreal_ofReal hB_meas]
    calc ∫⁻ x in B, (d * fun x ↦ ENNReal.ofReal (ψ x)) x ∂Qn
        ≤ ∫⁻ x in B, ENNReal.ofReal (Real.exp ((n : ℝ) * r)) * ENNReal.ofReal (ψ x) ∂Qn :=
          lintegral_mono_ae (ae_restrict_of_forall_mem hB_meas fun x hx ↦
            mul_le_mul_of_nonneg_right (hd_le x hx) zero_le)
      _ = ENNReal.ofReal (Real.exp ((n : ℝ) * r)) * ∫⁻ x in B, ENNReal.ofReal (ψ x) ∂Qn :=
          lintegral_const_mul _ hψ.measurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * r)) * ∫⁻ x, ENNReal.ofReal (ψ x) ∂Qn :=
          mul_le_mul_of_nonneg_left
            (setLIntegral_le_lintegral B (fun x ↦ ENNReal.ofReal (ψ x))) zero_le
  refine (mul_le_mul_of_nonneg_right (hset_ge.trans hset_le)
    (Real.exp_pos (-(n : ℝ) * r)).le).trans_eq ?_
  rw [mul_right_comm, ← Real.exp_add, show (n : ℝ) * r + -(n : ℝ) * r = 0 by ring,
    Real.exp_zero, one_mul]

private lemma tendsto_measureReal_compl_stein_tail {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hkl : klDiv P Q ≠ ∞) {ε : ℝ} (hε : 0 < ε)
    (S : ∀ n : ℕ, Set (Fin n → X))
    (hsub : ∀ n : ℕ, (S n)ᶜ ⊆
      {x : Fin n → X | ¬ ∀ i, P.rnDeriv Q (x i) ≠ 0 ∧ P.rnDeriv Q (x i) ≠ ∞} ∪
      {x : Fin n → X | ε ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, llr P Q (x i) - ∫ y, llr P Q y ∂P|}) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real (S n)ᶜ) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_pi_measureReal_avg_abs_ge P
    (MeasureTheory.measurable_llr P Q) (klDiv_ne_top_iff.1 hkl).2 hε) (fun _ ↦ measureReal_nonneg)
    fun n ↦ measureReal_le_of_subset_bad_union P Q (klDiv_ne_top_iff.1 hkl).1 (hsub n)

/-- Under finite KL `klDiv P Q ≠ ∞`, the $P^{\otimes n}$-probability of rejecting outside
`steinLowerAcceptSet P Q ((klDiv P Q).toReal - ε) n` tends to `0`. -/
theorem tendsto_measureReal_compl_steinLowerAcceptSet {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hkl : klDiv P Q ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
      (steinLowerAcceptSet P Q ((klDiv P Q).toReal - ε) n)ᶜ) atTop (𝓝 0) := by
  have hmean : ∫ y, llr P Q y ∂P = (klDiv P Q).toReal :=
    (toReal_klDiv_of_measure_eq (klDiv_ne_top_iff.1 hkl).1 (by simp [measure_univ])).symm
  refine tendsto_measureReal_compl_stein_tail hkl hε _ fun n x hx ↦ ?_
  simp only [Set.mem_compl_iff, mem_steinLowerAcceptSet_iff, not_and, not_le] at hx
  by_cases hgood : ∀ i, P.rnDeriv Q (x i) ≠ 0 ∧ P.rnDeriv Q (x i) ≠ ∞
  · refine Or.inr ?_; have hlt := hx hgood; simp only [Set.mem_ofPred_eq, hmean]
    exact (by linarith : ε ≤ -((n : ℝ)⁻¹ * ∑ i : Fin n, llr P Q (x i) -
      (klDiv P Q).toReal)).trans (neg_le_abs _)
  · exact Or.inl hgood

/-- Under finite KL `klDiv P Q ≠ ∞`, the $P^{\otimes n}$-probability outside
`steinUpperAcceptSet P Q ((klDiv P Q).toReal + ε) n` tends to `0`. -/
theorem tendsto_measureReal_compl_steinUpperAcceptSet {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hkl : klDiv P Q ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
      (steinUpperAcceptSet P Q ((klDiv P Q).toReal + ε) n)ᶜ) atTop (𝓝 0) := by
  have hmean : ∫ y, llr P Q y ∂P = (klDiv P Q).toReal :=
    (toReal_klDiv_of_measure_eq (klDiv_ne_top_iff.1 hkl).1 (by simp [measure_univ])).symm
  refine tendsto_measureReal_compl_stein_tail hkl hε _ fun n x hx ↦ ?_
  simp only [Set.mem_compl_iff, mem_steinUpperAcceptSet_iff, not_and, not_le] at hx
  by_cases hgood : ∀ i, P.rnDeriv Q (x i) ≠ 0 ∧ P.rnDeriv Q (x i) ≠ ∞
  · refine Or.inr ?_; have hlt := hx hgood; simp only [Set.mem_ofPred_eq, hmean]
    exact (by linarith : ε ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, llr P Q (x i) -
      (klDiv P Q).toReal).trans (le_abs_self _)
  · exact Or.inl hgood

end AcceptSets

/-! ### The Chernoff–Stein Lemma across finite-KL, infinite-KL, and singular regimes -/

section ChernoffStein

variable {X : Type*} [MeasurableSpace X]

/-- **Chernoff–Stein Achievability (Deterministic)**: when `klDiv P Q ≠ ∞` and `α, ε > 0`,
eventually `minDetTypeIIError P Q α n ≤ exp(-n ((klDiv P Q).toReal - ε))`. -/
theorem eventually_minDetTypeIIError_le_exp {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hkl : klDiv P Q ≠ ∞) {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      minDetTypeIIError P Q α n ≤ Real.exp (-(n : ℝ) * ((klDiv P Q).toReal - ε)) := by
  filter_upwards [(tendsto_measureReal_compl_steinLowerAcceptSet hkl hε).eventually
    (gt_mem_nhds hα)] with n hn
  exact (minDetTypeIIError_le_measureReal α
    (measurableSet_steinLowerAcceptSet P Q ((klDiv P Q).toReal - ε) n) hn.le).trans
    (measureReal_steinLowerAcceptSet_le_exp (klDiv_ne_top_iff.1 hkl).1
      ((klDiv P Q).toReal - ε) n)

/-- **Chernoff–Stein Achievability (Randomized)**: when `klDiv P Q ≠ ∞` and `α, ε > 0`,
eventually `minTypeIIError P Q α n ≤ exp(-n ((klDiv P Q).toReal - ε))`. -/
theorem eventually_minTypeIIError_le_exp {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hkl : klDiv P Q ≠ ∞) {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      minTypeIIError P Q α n ≤ Real.exp (-(n : ℝ) * ((klDiv P Q).toReal - ε)) :=
  (eventually_minDetTypeIIError_le_exp hkl hα hε).mono fun _ hn ↦
    (minTypeIIError_le_minDetTypeIIError P Q α _).trans hn

/-- **Chernoff–Stein Converse (Randomized)**: when `klDiv P Q ≠ ∞`, `0 ≤ α < 1`, and `ε > 0`,
eventually `((1 - α) / 2) * exp(-n ((klDiv P Q).toReal + ε)) ≤ minTypeIIError P Q α n`. -/
theorem eventually_le_minTypeIIError {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hkl : klDiv P Q ≠ ∞) {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((1 - α) / 2) * Real.exp (-(n : ℝ) * ((klDiv P Q).toReal + ε)) ≤
        minTypeIIError P Q α n := by
  filter_upwards [(tendsto_measureReal_compl_steinUpperAcceptSet hkl hε).eventually
    (gt_mem_nhds (half_pos (sub_pos.2 hα1)))] with n hn
  refine le_minTypeIIError hα0 fun φ hφ hsize ↦ (mul_le_mul_of_nonneg_right
    (by linarith : (1 - α) / 2 ≤ 1 - α - (Measure.pi fun _ : Fin n ↦ P).real
      (steinUpperAcceptSet P Q ((klDiv P Q).toReal + ε) n)ᶜ)
    (Real.exp_pos _).le).trans (le_testPower_one_sub_of_steinUpperAcceptSet
      (klDiv_ne_top_iff.1 hkl).1 ((klDiv P Q).toReal + ε) α n hφ hsize)

/-- **Chernoff–Stein Converse (Deterministic)**: when `klDiv P Q ≠ ∞`, `0 ≤ α < 1`, and `ε > 0`,
eventually `((1 - α) / 2) * exp(-n ((klDiv P Q).toReal + ε)) ≤ minDetTypeIIError P Q α n`. -/
theorem eventually_le_minDetTypeIIError {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hkl : klDiv P Q ≠ ∞) {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((1 - α) / 2) * Real.exp (-(n : ℝ) * ((klDiv P Q).toReal + ε)) ≤
        minDetTypeIIError P Q α n :=
  (eventually_le_minTypeIIError hkl hα0 hα1 hε).mono fun _ hn ↦
    hn.trans (minTypeIIError_le_minDetTypeIIError P Q α _)

/-- **Chernoff–Stein Lemma (Finite-KL Regime)**: when `klDiv P Q ≠ ∞` and `α ∈ (0, 1)`,
`-n⁻¹ * log (minTypeIIError P Q α n) → (klDiv P Q).toReal` (including when `klDiv P Q = 0`). -/
theorem tendsto_neg_inv_mul_log_minTypeIIError_klDiv (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hkl : klDiv P Q ≠ ∞) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ -((n : ℝ)⁻¹ * Real.log (minTypeIIError P Q α n))) atTop
      (𝓝 (klDiv P Q).toReal) :=
  tendsto_neg_inv_mul_log_of_sandwiched (half_pos (sub_pos.2 hα.2))
    (fun _ hε ↦ eventually_minTypeIIError_le_exp hkl hα.1 hε)
    (fun _ hε ↦ eventually_le_minTypeIIError hkl hα.1.le hα.2 hε)
    (Eventually.of_forall fun _ ↦ le_rfl)

/-- **Chernoff–Stein Deterministic Equivalence (Finite-KL Regime)**: deterministic indicator tests
`Aᶜ.indicator 1` achieve the same exponent `(klDiv P Q).toReal` for all `α ∈ (0, 1)`. -/
theorem tendsto_neg_inv_mul_log_minDetTypeIIError_klDiv (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hkl : klDiv P Q ≠ ∞) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ -((n : ℝ)⁻¹ * Real.log (minDetTypeIIError P Q α n))) atTop
      (𝓝 (klDiv P Q).toReal) :=
  tendsto_neg_inv_mul_log_of_sandwiched (half_pos (sub_pos.2 hα.2))
    (fun _ hε ↦ eventually_minDetTypeIIError_le_exp hkl hα.1 hε)
    (fun _ hε ↦ eventually_le_minDetTypeIIError hkl hα.1.le hα.2 hε)
    (Eventually.of_forall fun _ ↦ le_rfl)

private lemma integrable_max_neg_llr {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) : Integrable (fun x ↦ max (-(llr P Q x)) 0) P := by
  refine (integrable_toReal_rnDeriv_mul_iff hPQ).1 (Integrable.of_mem_Icc 0 1
    ((Measure.measurable_rnDeriv P Q).ennreal_toReal.mul
      ((MeasureTheory.measurable_llr P Q).neg.max measurable_const)).aemeasurable
    (ae_of_all Q fun x ↦ ⟨mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _), ?_⟩))
  by_cases h0 : (P.rnDeriv Q x).toReal = 0
  · simp [h0]
  have hu : 0 < (P.rnDeriv Q x).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
  by_cases h1 : 1 ≤ (P.rnDeriv Q x).toReal
  · rw [llr_def, max_eq_right (neg_nonpos.2 (Real.log_nonneg h1)), mul_zero]; exact zero_le_one
  · rw [llr_def, max_eq_left (neg_nonneg.2 (Real.log_neg hu (lt_of_not_ge h1)).le), ← Real.log_inv]
    have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 hu)) hu.le
    rw [mul_sub, mul_inv_cancel₀ hu.ne', mul_one] at hmul; linarith

private lemma min_llr_eq_min_posPart_sub (P Q : Measure X) (k : ℕ) (x : X) :
    min (llr P Q x) (k : ℝ) = min (max (llr P Q x) 0) (k : ℝ) - max (-(llr P Q x)) 0 := by
  rcases le_total (llr P Q x) 0 with hx | hx
  · simp [hx, min_eq_left (hx.trans (Nat.cast_nonneg k))]
  · simp [hx]

private lemma exists_integral_min_llr_gt {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hnot : ¬ Integrable (llr P Q) P) (M : ℝ) :
    ∃ k : ℕ, M + 1 < ∫ x, min (llr P Q x) (k : ℝ) ∂P ∧
      Integrable (fun x ↦ min (llr P Q x) (k : ℝ)) P := by
  let negPart : X → ℝ := fun x ↦ max (-(llr P Q x)) 0
  let posPart : X → ℝ := fun x ↦ max (llr P Q x) 0
  have hint_neg : Integrable negPart P := integrable_max_neg_llr hPQ
  have hnot_pos : ¬ Integrable posPart P := fun hp ↦ hnot <| by
    rw [show llr P Q = fun x ↦ posPart x - negPart x from funext fun x ↦ by
      rcases le_total (llr P Q x) 0 with hx | hx <;> simp [posPart, negPart, hx]]
    exact hp.sub hint_neg
  have hlint_pos : ∫⁻ x, ENNReal.ofReal (posPart x) ∂P = ⊤ := by
    by_contra hne
    exact hnot_pos ((lintegral_ofReal_ne_top_iff_integrable ((MeasureTheory.measurable_llr P Q).max
      measurable_const).aestronglyMeasurable (ae_of_all P fun _ ↦ le_max_right _ _)).1 hne)
  have hYm : ∀ k : ℕ, Measurable (fun x ↦ min (posPart x) (k : ℝ)) := fun k ↦
    ((MeasureTheory.measurable_llr P Q).max measurable_const).min measurable_const
  have hYi : ∀ k : ℕ, Integrable (fun x ↦ min (posPart x) (k : ℝ)) P := fun k ↦
    Integrable.of_mem_Icc 0 k (hYm k).aemeasurable
      (ae_of_all P fun x ↦ ⟨le_min (le_max_right _ _) (Nat.cast_nonneg k), min_le_right _ _⟩)
  have hex_pos : ∃ k : ℕ, M + 1 + ∫ x, negPart x ∂P < ∫ x, min (posPart x) (k : ℝ) ∂P := by
    by_contra! hb
    have hsup : (fun x ↦ ENNReal.ofReal (posPart x)) =
        fun x ↦ ⨆ k : ℕ, ENNReal.ofReal (min (posPart x) (k : ℝ)) := by
      ext x; refine le_antisymm ?_ (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
      obtain ⟨k, hk⟩ := exists_nat_ge (posPart x); exact le_iSup_of_le k (by simp [min_eq_left hk])
    have hbound : ∫⁻ x, ENNReal.ofReal (posPart x) ∂P ≤
        ENNReal.ofReal (M + 1 + ∫ x, negPart x ∂P) := by
      rw [hsup, lintegral_iSup' (fun k ↦ (hYm k).ennreal_ofReal.aemeasurable)
        (ae_of_all P fun x _ _ hij ↦
          ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 hij)))]
      exact iSup_le fun k ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (hYi k)
          (ae_of_all P fun x ↦ le_min (le_max_right _ _) (Nat.cast_nonneg k))]
        exact ENNReal.ofReal_le_ofReal (hb k)
    exact ENNReal.ofReal_lt_top.not_ge (hlint_pos ▸ hbound)
  obtain ⟨k, hk⟩ := hex_pos
  refine ⟨k, ?_, ((hYi k).sub hint_neg).congr
    (ae_of_all P fun x ↦ (min_llr_eq_min_posPart_sub P Q k x).symm)⟩
  rw [show (fun x ↦ min (llr P Q x) (k : ℝ)) = fun x ↦ min (posPart x) (k : ℝ) - negPart x from
    funext (min_llr_eq_min_posPart_sub P Q k), integral_sub (hYi k) hint_neg]; linarith

/-- **Chernoff–Stein Lemma (Infinite-KL Absolutely Continuous Regime)**: if `P ≪ Q` and
`klDiv P Q = ∞`, then `-n⁻¹ * log (minTypeIIError P Q α n) → +∞` for all `α ∈ (0, 1)`. -/
theorem tendsto_neg_inv_mul_log_minTypeIIError_atTop_of_ac_of_klDiv_eq_top
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hkl : klDiv P Q = ∞) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ -((n : ℝ)⁻¹ * Real.log (minTypeIIError P Q α n))) atTop atTop := by
  rw [tendsto_atTop]; intro M
  obtain ⟨k, hk, hint_fk⟩ := exists_integral_min_llr_gt hPQ (klDiv_eq_top_iff.1 hkl hPQ) M
  let fk : X → ℝ := fun x ↦ min (llr P Q x) (k : ℝ)
  filter_upwards [(tendsto_pi_measureReal_avg_abs_ge P
    ((MeasureTheory.measurable_llr P Q).min measurable_const) hint_fk one_pos).eventually
    (gt_mem_nhds hα.1), eventually_ge_atTop 1] with n hn hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hn_inv : 0 < (n : ℝ)⁻¹ := inv_pos.2 hn_pos
  have hcompl_lt : (Measure.pi fun _ : Fin n ↦ P).real (steinLowerAcceptSet P Q M n)ᶜ < α := by
    refine (measureReal_le_of_subset_bad_union P Q hPQ fun x hx ↦ ?_).trans_lt hn
    simp only [Set.mem_compl_iff, mem_steinLowerAcceptSet_iff, not_and, not_le] at hx
    by_cases hgood : ∀ i, P.rnDeriv Q (x i) ≠ 0 ∧ P.rnDeriv Q (x i) ≠ ∞
    · refine Or.inr ?_; have hlt := hx hgood
      have hle_avg := mul_le_mul_of_nonneg_left (Finset.sum_le_sum
        fun i (_ : i ∈ Finset.univ) ↦ min_le_left (llr P Q (x i)) (k : ℝ)) hn_inv.le
      simp only [Set.mem_ofPred_eq]
      exact (by linarith : 1 ≤ -((n : ℝ)⁻¹ * ∑ i : Fin n, fk (x i) -
        ∫ y, fk y ∂P)).trans (neg_le_abs _)
    · exact Or.inl hgood
  have hlog := Real.log_le_log (minTypeIIError_pos_of_ac hPQ hα.1.le hα.2 n)
    ((minTypeIIError_le_minDetTypeIIError P Q α n).trans
      ((minDetTypeIIError_le_measureReal α (measurableSet_steinLowerAcceptSet P Q M n)
        hcompl_lt.le).trans (measureReal_steinLowerAcceptSet_le_exp hPQ M n)))
  rw [Real.log_exp] at hlog
  exact (show -((n : ℝ)⁻¹ * (-(n : ℝ) * M)) = M by field_simp [hn_pos.ne']) ▸
    neg_le_neg (mul_le_mul_of_nonneg_left hlog hn_inv.le)

/-- **Singular Regime Exact Threshold**: if `MeasurableSet S`, `Q S = 0`, and
`(1 - P.real S) ^ n ≤ α`, then `minDetTypeIIError P Q α n = 0 ∧ minTypeIIError P Q α n = 0`. -/
theorem minDetTypeIIError_eq_zero_of_measure_zero {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {S : Set X} (hS : MeasurableSet S) (hQS : Q S = 0)
    (α : ℝ) {n : ℕ} (hn : (1 - P.real S) ^ n ≤ α) :
    minDetTypeIIError P Q α n = 0 ∧ minTypeIIError P Q α n = 0 := by
  let A : Set (Fin n → X) := {x | ∃ i : Fin n, x i ∈ S}
  have hA_meas : MeasurableSet A := by
    rw [show A = ⋃ i : Fin n, (fun x : Fin n → X ↦ x i) ⁻¹' S by ext x; simp [A]]
    exact MeasurableSet.iUnion fun i ↦ (measurable_pi_apply i) hS
  have hP_compl : (Measure.pi fun _ : Fin n ↦ P).real Aᶜ = (1 - P.real S) ^ n := by
    rw [measureReal_def, show Aᶜ = Set.univ.pi (fun _ : Fin n ↦ Sᶜ) by ext x; simp [A],
      Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, ← measureReal_def, probReal_compl_eq_one_sub hS]
  have hQ_zero : (Measure.pi fun _ : Fin n ↦ Q).real A = 0 := by
    have hsub : A ⊆ ⋃ i : Fin n, (fun x : Fin n → X ↦ x i) ⁻¹' S := fun x hx ↦ by
      simpa [A] using hx
    rw [measureReal_def, measure_mono_null hsub (measure_iUnion_null fun i ↦ by
      rw [(measurePreserving_eval (fun _ : Fin n ↦ Q) i).measure_preimage hS.nullMeasurableSet,
        hQS]), ENNReal.toReal_zero]
  have hdet0 : minDetTypeIIError P Q α n = 0 := le_antisymm
    ((minDetTypeIIError_le_measureReal α hA_meas (hP_compl ▸ hn)).trans_eq hQ_zero)
    (minDetTypeIIError_nonneg P Q α n)
  exact ⟨hdet0, le_antisymm ((minTypeIIError_le_minDetTypeIIError P Q α n).trans_eq hdet0)
    (minTypeIIError_nonneg P Q α n)⟩

/-- **Chernoff–Stein Singular Regime (`¬ P ≪ Q`)**: when `¬ P ≪ Q`, there exists measurable `S`
with `Q S = 0`, `0 < P.real S`, and for `α > 0`, both optimal Type II errors vanish once
`(1 - P.real S) ^ n ≤ α` (hence eventually). -/
theorem eventually_minTypeIIError_eq_zero_of_not_ac {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hnot : ¬ P ≪ Q) {α : ℝ} (hα : 0 < α) :
    ∃ S : Set X, MeasurableSet S ∧ Q S = 0 ∧ 0 < P.real S ∧
      (∀ n : ℕ, (1 - P.real S) ^ n ≤ α →
        minDetTypeIIError P Q α n = 0 ∧ minTypeIIError P Q α n = 0) ∧
      (∀ᶠ n : ℕ in atTop, minDetTypeIIError P Q α n = 0 ∧ minTypeIIError P Q α n = 0) := by
  obtain ⟨s, hQs, hPs⟩ : ∃ s : Set X, Q s = 0 ∧ P s ≠ 0 := by
    by_contra! h; exact hnot fun s hs ↦ h s hs
  let S := toMeasurable Q s
  have hS : MeasurableSet S := measurableSet_toMeasurable Q s
  have hQS : Q S = 0 := by simpa [S, measure_toMeasurable] using hQs
  have hPS_pos : 0 < P.real S := ENNReal.toReal_pos
    (fun h0 ↦ hPs (measure_mono_null (subset_toMeasurable Q s) h0)) (measure_ne_top P S)
  refine ⟨S, hS, hQS, hPS_pos, fun n hn ↦ minDetTypeIIError_eq_zero_of_measure_zero hS hQS α hn,
    ?_⟩
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr measureReal_le_one)
    (sub_lt_self 1 hPS_pos)).eventually (gt_mem_nhds hα)] with n hn
  exact minDetTypeIIError_eq_zero_of_measure_zero hS hQS α hn.le

end ChernoffStein

/-! ### Nontrivial Bernoulli and singular witnesses on `Bool` -/

section Witnesses

private lemma binaryKL_real_nonneg_of_mem_Ioo (p : unitInterval) {q : unitInterval}
    (hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1) :
    0 ≤ (p : ℝ) * Real.log ((p : ℝ) / q) +
      (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - q)) := by
  rcases p.2.1.eq_or_lt with hp0 | hp0
  · rw [← hp0]; simp only [zero_div, Real.log_zero, mul_zero, zero_add, sub_zero, one_mul,
      one_div, Real.log_inv, Left.nonneg_neg_iff]
    exact Real.log_nonpos (sub_pos.mpr hq.2).le (sub_le_self 1 hq.1.le)
  · rcases p.2.2.eq_or_lt with hp1 | hp1
    · rw [hp1]; simp only [one_mul, one_div, Real.log_inv, sub_self, zero_div, Real.log_zero,
        mul_zero, add_zero, Left.nonneg_neg_iff]; exact Real.log_nonpos hq.1.le hq.2.le
    · have h1m := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq.1 hp0)) hp0.le
      rw [mul_sub, mul_div_cancel₀ _ hp0.ne', mul_one, ← inv_div (p : ℝ) (q : ℝ),
        Real.log_inv] at h1m
      have hp1_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
      have h2m := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hq.2) hp1_pos)) hp1_pos.le
      rw [mul_sub, mul_div_cancel₀ _ hp1_pos.ne', mul_one,
        ← inv_div (1 - (p : ℝ)) (1 - (q : ℝ)), Real.log_inv] at h2m
      linarith

/-- Exact closed-form KL divergence between `bernoulliMeasure true false p` and
`bernoulliMeasure true false q` on `Bool` for `q ∈ (0, 1)`. -/
theorem klDiv_bernoulliMeasure_of_mem_Ioo (p : unitInterval) {q : unitInterval}
    (hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1) :
    klDiv (bernoulliMeasure true false p) (bernoulliMeasure true false q) =
      ENNReal.ofReal ((p : ℝ) * Real.log ((p : ℝ) / q) +
        (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - q))) := by
  have hq_nz : ∀ b : Bool, bernoulliMeasure true false q {b} ≠ 0 := by
    rintro (_ | _)
    · rw [bernoulliMeasure_apply_of_notMem_of_mem q (measurableSet_singleton false) (by simp) rfl,
        ENNReal.coe_ne_zero, ← NNReal.coe_ne_zero]; change 1 - (q : ℝ) ≠ 0; linarith [hq.2]
    · rw [bernoulliMeasure_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp),
        ENNReal.coe_ne_zero, ← NNReal.coe_ne_zero]; exact hq.1.ne'
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hq_nz, Fintype.sum_bool,
    bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp),
    bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp),
    bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl,
    bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton false) (by simp) rfl,
    probReal_univ, probReal_univ]
  congr 1; ring

/-- Real-valued KL divergence between `bernoulliMeasure true false p` and
`bernoulliMeasure true false q` on `Bool` for `q ∈ (0, 1)`. -/
theorem toReal_klDiv_bernoulliMeasure_of_mem_Ioo (p : unitInterval) {q : unitInterval}
    (hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1) :
    (klDiv (bernoulliMeasure true false p) (bernoulliMeasure true false q)).toReal =
      (p : ℝ) * Real.log ((p : ℝ) / q) + (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - q)) :=
  klDiv_bernoulliMeasure_of_mem_Ioo p hq ▸ ENNReal.toReal_ofReal
    (binaryKL_real_nonneg_of_mem_Ioo p hq)

/-- **Bernoulli Chernoff–Stein Theorem**: for `q ∈ (0, 1)` and `α ∈ (0, 1)`, the exponent of
testing `bernoulliMeasure true false p` vs `bernoulliMeasure true false q` equals binary KL. -/
theorem tendsto_neg_inv_mul_log_minTypeIIError_bernoulli (p : unitInterval) {q : unitInterval}
    (hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ -((n : ℝ)⁻¹ * Real.log
      (minTypeIIError (bernoulliMeasure true false p) (bernoulliMeasure true false q) α n)))
      atTop (𝓝 ((p : ℝ) * Real.log ((p : ℝ) / q) +
        (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - q)))) := by
  have hkl : klDiv (bernoulliMeasure true false p) (bernoulliMeasure true false q) ≠ ∞ :=
    (klDiv_bernoulliMeasure_of_mem_Ioo p hq).symm ▸ ENNReal.ofReal_ne_top
  rw [← toReal_klDiv_bernoulliMeasure_of_mem_Ioo p hq]
  exact tendsto_neg_inv_mul_log_minTypeIIError_klDiv _ _ hkl hα

/-- **Concrete finite positive KL Bernoulli witness on `Bool`** (`p = 1/4`, `q = 1/2`). -/
theorem exists_bernoulli_chernoffStein_witness :
    ∃ (p q : unitInterval),
      let P := bernoulliMeasure true false p; let Q := bernoulliMeasure true false q
      p ≠ q ∧ 0 < klDiv P Q ∧ klDiv P Q ≠ ∞ ∧
        (klDiv P Q).toReal = (1 / 4 : ℝ) * Real.log (1 / 2) + (3 / 4 : ℝ) * Real.log (3 / 2) ∧
        ∀ α ∈ Ioo (0 : ℝ) 1,
          Tendsto (fun n : ℕ ↦ -((n : ℝ)⁻¹ * Real.log (minTypeIIError P Q α n)))
            atTop (𝓝 (klDiv P Q).toReal) ∧
          Tendsto (fun n : ℕ ↦ -((n : ℝ)⁻¹ * Real.log (minDetTypeIIError P Q α n)))
            atTop (𝓝 (klDiv P Q).toReal) := by
  let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let P := bernoulliMeasure true false p; let Q := bernoulliMeasure true false q
  have hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hne : p ≠ q := fun h ↦ by
    have hv : (1 / 4 : ℝ) = 1 / 2 := congrArg Subtype.val h; norm_num at hv
  have hkl_ne_top : klDiv P Q ≠ ∞ :=
    (klDiv_bernoulliMeasure_of_mem_Ioo p hq).symm ▸ ENNReal.ofReal_ne_top
  have hkl_pos : 0 < klDiv P Q := pos_iff_ne_zero.2 fun h0 ↦ hne <| by
    rw [klDiv_eq_zero_iff] at h0
    have htrue := congrArg (fun μ : Measure Bool ↦ μ.real {true}) h0
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp),
      bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp)]
      at htrue
    exact Subtype.ext htrue
  have htoReal : (klDiv P Q).toReal =
      (1 / 4 : ℝ) * Real.log (1 / 2) + (3 / 4 : ℝ) * Real.log (3 / 2) := by
    dsimp only [P, Q]; rw [toReal_klDiv_bernoulliMeasure_of_mem_Ioo p hq,
      show (p : ℝ) = 1 / 4 by rfl, show (q : ℝ) = 1 / 2 by rfl]; norm_num
  exact ⟨p, q, hne, hkl_pos, hkl_ne_top, htoReal, fun α hα ↦
    ⟨tendsto_neg_inv_mul_log_minTypeIIError_klDiv P Q hkl_ne_top hα,
      tendsto_neg_inv_mul_log_minDetTypeIIError_klDiv P Q hkl_ne_top hα⟩⟩

/-- **Zero-KL witness on `Bool`** (`P = Q = Ber(1/2)`). -/
theorem exists_zero_klDiv_chernoffStein_witness :
    ∃ (P : Measure Bool), IsProbabilityMeasure P ∧ klDiv P P = 0 ∧
      ∀ α ∈ Ioo (0 : ℝ) 1, (∀ n, minTypeIIError P P α n = 1 - α) ∧
        Tendsto (fun n : ℕ ↦ -((n : ℝ)⁻¹ * Real.log (minTypeIIError P P α n))) atTop (𝓝 0) :=
  let P := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  ⟨P, inferInstance, klDiv_self P, fun α hα ↦
    ⟨fun n ↦ minTypeIIError_self P ⟨hα.1.le, hα.2.le⟩ n,
      by simpa using tendsto_neg_inv_mul_log_minTypeIIError_klDiv P P (by simp) hα⟩⟩

/-- **Singular witness on `Bool`**: `Measure.dirac true` vs `Measure.dirac false`. -/
theorem minTypeIIError_dirac_true_dirac_false :
    ¬ (Measure.dirac true ≪ Measure.dirac false) ∧
      klDiv (Measure.dirac true) (Measure.dirac false) = ∞ ∧
      (∀ α : ℝ, 0 ≤ α → ∀ n : ℕ, 1 ≤ n →
        minDetTypeIIError (Measure.dirac true) (Measure.dirac false) α n = 0 ∧
        minTypeIIError (Measure.dirac true) (Measure.dirac false) α n = 0) ∧
      (∀ α ∈ Icc (0 : ℝ) 1,
        minTypeIIError (Measure.dirac true) (Measure.dirac false) α 0 = 1 - α) :=
  have hnot : ¬ (Measure.dirac true ≪ Measure.dirac false) := fun hac ↦ by
    have h0 : Measure.dirac true ({true} : Set Bool) = 0 := hac (by simp); simp at h0
  ⟨hnot, klDiv_of_not_ac hnot, fun α hα n hn ↦
    minDetTypeIIError_eq_zero_of_measure_zero (measurableSet_singleton true) (by simp) α
      (by rw [show (Measure.dirac true).real ({true} : Set Bool) = 1 by simp, sub_self,
        zero_pow (Nat.pos_iff_ne_zero.1 hn)]; exact hα),
    fun α hα ↦ minTypeIIError_zero_n (Measure.dirac true) (Measure.dirac false) hα⟩

end Witnesses

end ProbabilityTheory
