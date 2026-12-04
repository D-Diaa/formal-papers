module

public import PaperLib.Probability.Decision.ProperScoring.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Discrete and Continuous Logarithmic Scoring Rules

Strict properness of the extended-real discrete negative log-probability score
`ProbabilityTheory.discreteNegLogScore` on finitely supported and two-point probability measures
(alongside the countable-support Gibbs inequality and finite-entropy uniqueness criterion), the
continuous negative log-density Gibbs inequality and almost-everywhere uniqueness theorem, and
concrete Bernoulli and step-density non-vacuity witnesses.

## Main declarations

- `ProbabilityTheory.finiteSupportProbMeasures`, `ProbabilityTheory.twoPointProbMeasures`,
  `ProbabilityTheory.countableSupportProbMeasures`: discrete support classes of probability
  measures.
- `ProbabilityTheory.discreteNegLogScore`, `ProbabilityTheory.discreteNegLogScore_nonneg`,
  `ProbabilityTheory.measurable_discreteNegLogScore`,
  `ProbabilityTheory.measurable_discreteNegLogScore_apply`: discrete negative log-probability
  score in `EReal`, nonnegativity, and outcome and Giry measurability.
- `ProbabilityTheory.expectedScoreEReal_discreteNegLogScore_le`,
  `ProbabilityTheory.isProperScoringRuleEReal_discreteNegLogScore_countableSupport`,
  `ProbabilityTheory.eq_of_expectedScoreEReal_discreteNegLogScore_eq`,
  `ProbabilityTheory.isStrictlyProperScoringRuleEReal_discreteNegLogScore_finiteSupport`,
  `ProbabilityTheory.isStrictlyProperScoringRuleEReal_discreteNegLogScore_twoPoint`: countable
  Gibbs inequality, finite-entropy uniqueness, and strict properness on finite and two-point laws.
- `ProbabilityTheory.integral_neg_log_le_neg_log`, `ProbabilityTheory.integral_neg_log_eq_iff`:
  continuous negative log-density Gibbs inequality and almost-everywhere equality criterion.
- `ProbabilityTheory.discreteNegLogScore_bernoulli_strict_lt`,
  `ProbabilityTheory.integral_neg_log_step_strict_lt`: discrete and continuous strict-gap
  witnesses.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Discrete Negative Log-Probability Score -/

section DiscreteNegLogScore

/-- Probability measures supported on a finite subset of `X`. -/
def finiteSupportProbMeasures (X : Type*) [MeasurableSpace X] : Set (Measure X) :=
  {Q | IsProbabilityMeasure Q ∧ ∃ s : Finset X, Q (s : Set X)ᶜ = 0}

/-- Probability measures supported on at most two points of `X`. -/
def twoPointProbMeasures (X : Type*) [MeasurableSpace X] : Set (Measure X) :=
  {Q | IsProbabilityMeasure Q ∧ ∃ x y : X, Q ({x, y} : Set X)ᶜ = 0}

/-- Probability measures supported on a countable subset of `X`. -/
def countableSupportProbMeasures (X : Type*) [MeasurableSpace X] : Set (Measure X) :=
  {Q | IsProbabilityMeasure Q ∧ ∃ s : Set X, s.Countable ∧ Q sᶜ = 0}

variable {X : Type*} [MeasurableSpace X]

/-- Discrete negative log-probability score `-log (Q {x})` in `EReal` (`⊤` when `Q {x} = 0`). -/
noncomputable def discreteNegLogScore (Q : Measure X) (x : X) : EReal :=
  if Q {x} = 0 then ⊤ else ((-Real.log (Q {x}).toReal : ℝ) : EReal)

/-- Unfolding formula for `ProbabilityTheory.discreteNegLogScore`. -/
lemma discreteNegLogScore_def (Q : Measure X) (x : X) : discreteNegLogScore Q x =
    if Q {x} = 0 then ⊤ else ((-Real.log (Q {x}).toReal : ℝ) : EReal) := rfl

/-- Evaluation of `discreteNegLogScore` at a zero-mass point. -/
@[simp, grind =] lemma discreteNegLogScore_apply_of_zero {Q : Measure X} {x : X}
    (hx : Q {x} = 0) : discreteNegLogScore Q x = ⊤ := by simp [discreteNegLogScore_def, hx]

/-- Evaluation of `discreteNegLogScore` at a nonzero-mass point. -/
lemma discreteNegLogScore_apply_of_ne_zero {Q : Measure X} {x : X} (hx : Q {x} ≠ 0) :
    discreteNegLogScore Q x = ((-Real.log (Q {x}).toReal : ℝ) : EReal) := by
  simp [discreteNegLogScore_def, hx]

/-- Evaluation of `discreteNegLogScore` at a positive-mass point. -/
lemma discreteNegLogScore_apply_of_pos {Q : Measure X} {x : X} (hx : 0 < Q {x}) :
    discreteNegLogScore Q x = ((-Real.log (Q {x}).toReal : ℝ) : EReal) :=
  discreteNegLogScore_apply_of_ne_zero hx.ne'

/-- `discreteNegLogScore` depends on `Q` only through `Q {x}`. -/
lemma discreteNegLogScore_eq_of_measure_singleton_eq {P Q : Measure X} {x : X}
    (h : P {x} = Q {x}) : discreteNegLogScore P x = discreteNegLogScore Q x := by
  simp [discreteNegLogScore_def, h]

/-- For any probability measure `Q`, `discreteNegLogScore Q x` is nonnegative everywhere. -/
theorem discreteNegLogScore_nonneg (Q : Measure X) [IsProbabilityMeasure Q] (x : X) :
    0 ≤ discreteNegLogScore Q x := by
  by_cases hx : Q {x} = 0
  · simp [hx]
  · rw [discreteNegLogScore_apply_of_ne_zero hx, EReal.coe_nonneg, neg_nonneg]
    refine Real.log_nonpos (ENNReal.toReal_pos hx (measure_ne_top Q _)).le ?_
    simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one : Q {x} ≤ 1)

private lemma measurable_discreteNegLogScore_val : Measurable fun r : ℝ≥0∞ ↦
    if r = 0 then (⊤ : EReal) else ((-Real.log r.toReal : ℝ) : EReal) := by
  rw [show (fun r : ℝ≥0∞ ↦ if r = 0 then (⊤ : EReal) else ((-Real.log r.toReal : ℝ) : EReal)) =
    Set.piecewise {0} (fun _ ↦ (⊤ : EReal)) (fun r ↦ ((-Real.log r.toReal : ℝ) : EReal)) from
    funext fun r ↦ by simp [Set.piecewise]]
  exact Measurable.piecewise (measurableSet_singleton 0) measurable_const
    ((Real.measurable_log.comp ENNReal.measurable_toReal).neg).coe_real_ereal

/-- Under `[MeasurableSingletonClass X]`, `discreteNegLogScore Q` is measurable when `SFinite Q`. -/
theorem measurable_discreteNegLogScore [MeasurableSingletonClass X] (Q : Measure X) [SFinite Q] :
    Measurable (discreteNegLogScore Q) := by
  have hcount : Set.Countable {x : X | 0 < Q {x}} :=
    Measure.countable_meas_level_set_pos (μ := Q) measurable_id
  intro s _; by_cases htop : (⊤ : EReal) ∈ s
  · have heq : discreteNegLogScore Q ⁻¹' s =
        {x : X | 0 < Q {x}}ᶜ ∪ ({x : X | 0 < Q {x}} ∩ discreteNegLogScore Q ⁻¹' s) := by
      ext x; simp only [mem_preimage, mem_union, mem_compl_iff, mem_ofPred_eq, not_lt,
        nonpos_iff_eq_zero, mem_inter_iff]
      exact ⟨fun hx ↦ (eq_or_ne (Q {x}) 0).elim Or.inl fun h ↦ Or.inr ⟨pos_iff_ne_zero.mpr h, hx⟩,
        fun h ↦ h.elim (fun h0 ↦ by rwa [discreteNegLogScore_apply_of_zero h0]) (·.2)⟩
    rw [heq]; exact hcount.measurableSet.compl.union (hcount.mono inter_subset_left).measurableSet
  · exact (hcount.mono fun x hx ↦ by
      by_contra h0; simp only [mem_ofPred_eq, not_lt, nonpos_iff_eq_zero] at h0
      rw [mem_preimage, discreteNegLogScore_apply_of_zero h0] at hx; exact htop hx).measurableSet

/-- Under `[MeasurableSingletonClass X]`, `Q ↦ discreteNegLogScore Q x` is Giry-measurable. -/
theorem measurable_discreteNegLogScore_apply [MeasurableSingletonClass X] (x : X) :
    Measurable (fun Q : Measure X ↦ discreteNegLogScore Q x) :=
  measurable_discreteNegLogScore_val.comp (Measure.measurable_coe (measurableSet_singleton x))

/-- Every two-point probability measure has finite support. -/
theorem twoPointProbMeasures_subset_finiteSupportProbMeasures :
    twoPointProbMeasures X ⊆ finiteSupportProbMeasures X := by
  classical
  rintro Q ⟨hQ, x, y, hsupp⟩
  exact ⟨hQ, {x, y}, by simpa only [Finset.coe_insert, Finset.coe_singleton] using hsupp⟩

/-- Every finitely supported probability measure has countable support. -/
theorem finiteSupportProbMeasures_subset_countableSupportProbMeasures :
    finiteSupportProbMeasures X ⊆ countableSupportProbMeasures X := by
  rintro Q ⟨hQ, s, hsupp⟩; exact ⟨hQ, (s : Set X), s.countable_toSet, hsupp⟩

/-- Every Bernoulli measure belongs to `twoPointProbMeasures X`. -/
lemma bernoulliMeasure_mem_twoPointProbMeasures [MeasurableSingletonClass X]
    (x y : X) (p : unitInterval) : bernoulliMeasure x y p ∈ twoPointProbMeasures X :=
  ⟨inferInstance, x, y, bernoulliMeasure_apply_of_notMem_of_notMem p
    ((measurableSet_singleton y).insert x).compl (by simp) (by simp)⟩

private lemma real_log_eq_sub_one_iff {x : ℝ} (hx : 0 < x) : Real.log x = x - 1 ↔ x = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hne
  have hlog_ne : Real.log x ≠ 0 :=
    fun h0 ↦ hne (by rw [← Real.exp_log hx, h0, Real.exp_zero])
  have hlt := Real.add_one_lt_exp hlog_ne
  rw [Real.exp_log hx] at hlt; linarith

private lemma tsum_measure_singleton_countable [MeasurableSingletonClass X]
    (R : Measure X) {s : Set X} (hs : s.Countable) : (∑' z : s, R {(z : X)}) = R s := by
  rw [← setLIntegral_one, lintegral_countable (fun _ ↦ 1) hs]; simp

private lemma tsum_subtype_eq_filter_pos
    (Q : Measure X) (s : Set X) (f : X → ℝ≥0∞) :
    (∑' z : s, f z * Q {(z : X)}) = ∑' z : {x : X | x ∈ s ∧ Q {x} ≠ 0}, f z * Q {(z : X)} := by
  let s₀ := {x : X | x ∈ s ∧ Q {x} ≠ 0}
  have hunion : s = s₀ ∪ (s \ s₀) := by
    ext x; simp only [s₀, mem_union, mem_sdiff, mem_ofPred_eq]; tauto
  have hzero : (∑' z : (s \ s₀ : Set X), f z * Q {(z : X)}) = 0 := tsum_eq_zero_iff.mpr fun z ↦ by
    have hm := z.2; simp only [s₀, mem_sdiff, mem_ofPred_eq, not_and, not_not] at hm
    simp [hm.2 hm.1]
  calc ∑' z : s, f z * Q {(z : X)}
      = ∑' z : (s₀ ∪ (s \ s₀) : Set X), f z * Q {(z : X)} := by rw [← hunion]
    _ = (∑' z : s₀, f z * Q {(z : X)}) + ∑' z : (s \ s₀ : Set X), f z * Q {(z : X)} :=
        tsum_union_of_disjoint (f := fun x ↦ f x * Q {x}) disjoint_sdiff_self_right
    _ = ∑' z : s₀, f z * Q {(z : X)} := by rw [hzero, add_zero]

private lemma measure_eq_of_eq_on_countable_support [MeasurableSingletonClass X]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {s : Set X} (hs : s.Countable) (hQsupp : Q sᶜ = 0) (heq : ∀ z ∈ s, P {z} = Q {z}) :
    P = Q := by
  have hQs : Q s = 1 := by simpa [hQsupp] using measure_add_measure_compl hs.measurableSet (μ := Q)
  have hts : (∑' z : s, P {(z : X)}) = ∑' z : s, Q {(z : X)} := tsum_congr fun z ↦ heq z.1 z.2
  have hPs : P s = 1 := by
    rw [← tsum_measure_singleton_countable P hs, hts, tsum_measure_singleton_countable Q hs, hQs]
  have hPsupp : P sᶜ = 0 := by rw [prob_compl_eq_one_sub hs.measurableSet, hPs, tsub_self]
  ext A _
  have hPA : P (A ∩ s) = P A := by
    simpa [measure_mono_null (fun _ (hx : _ ∈ A \ s) ↦ hx.2) hPsupp] using
      measure_inter_add_sdiff A hs.measurableSet (μ := P)
  have hQA : Q (A ∩ s) = Q A := by
    simpa [measure_mono_null (fun _ (hx : _ ∈ A \ s) ↦ hx.2) hQsupp] using
      measure_inter_add_sdiff A hs.measurableSet (μ := Q)
  rw [← hPA, ← hQA, ← tsum_measure_singleton_countable P (hs.mono inter_subset_right),
    ← tsum_measure_singleton_countable Q (hs.mono inter_subset_right)]
  exact tsum_congr fun z ↦ heq z.1 z.2.2

private lemma expectedScoreEReal_discreteNegLogScore_eq_tsum [MeasurableSingletonClass X]
    (P Q : Measure X) [IsProbabilityMeasure P]
    {s : Set X} (hs : s.Countable) (hQsupp : Q sᶜ = 0) :
    expectedScoreEReal discreteNegLogScore P Q =
      ((∑' z : {x : X | x ∈ s ∧ Q {x} ≠ 0},
        (discreteNegLogScore P z.1).toENNReal * Q {(z : X)} : ℝ≥0∞) : EReal) := by
  rw [expectedScoreEReal_of_nonneg (discreteNegLogScore_nonneg P),
    ← lintegral_add_compl _ hs.measurableSet]
  have hzero : ∫⁻ x in sᶜ, (discreteNegLogScore P x).toENNReal ∂Q = 0 := by
    have hrest : Q.restrict sᶜ = 0 := Measure.restrict_eq_zero.mpr hQsupp; simp [hrest]
  rw [hzero, add_zero, lintegral_countable _ hs]
  exact congrArg ((↑) : ℝ≥0∞ → EReal)
    (tsum_subtype_eq_filter_pos Q s fun x ↦ (discreteNegLogScore P x).toENNReal)

private lemma tsum_ennreal_discrete_sub_le [MeasurableSingletonClass X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {s : Set X} (hs : s.Countable) (hQsupp : Q sᶜ = 0) :
    let s₀ := {x : X | x ∈ s ∧ Q {x} ≠ 0}
    let A := ∑' z : s₀, (discreteNegLogScore P z.1).toENNReal * Q {(z : X)}
    let B := ∑' z : s₀, (discreteNegLogScore Q z.1).toENNReal * Q {(z : X)}
    B ≤ A ∧ (B ≠ ⊤ → A = B → P = Q) := by
  classical
  intro s₀ A B
  by_cases hex : ∃ z : s₀, P {(z : X)} = 0
  · obtain ⟨z₀, hz₀⟩ := hex
    have hA_top : A = ⊤ := eq_top_iff.mpr <|
      (show (discreteNegLogScore P z₀.1).toENNReal * Q {(z₀ : X)} = ⊤ by
        simp [discreteNegLogScore_apply_of_zero hz₀, ENNReal.top_mul z₀.2.2]) ▸
        le_tsum (fun z : s₀ ↦ (discreteNegLogScore P z.1).toENNReal * Q {(z : X)}) z₀
    exact ⟨hA_top ▸ le_top, fun hB_ne hAB ↦ absurd (hAB.symm.trans hA_top) hB_ne⟩
  · push Not at hex
    let q : s₀ → ℝ := fun z ↦ (Q {(z : X)}).toReal
    let p : s₀ → ℝ := fun z ↦ (P {(z : X)}).toReal
    let gap : s₀ → ℝ := fun z ↦ q z * (p z / q z - 1 - Real.log (p z / q z))
    have hq_pos : ∀ z : s₀, 0 < q z := fun z ↦ ENNReal.toReal_pos z.2.2 (measure_ne_top Q _)
    have hp_pos : ∀ z : s₀, 0 < p z := fun z ↦ ENNReal.toReal_pos (hex z) (measure_ne_top P _)
    have hle1 : ∀ (R : Measure X) [IsProbabilityMeasure R] (x : X), (R {x}).toReal ≤ 1 :=
      fun R _ x ↦ by simpa only [ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one : R {x} ≤ 1)
    have hgap_nn : ∀ z : s₀, 0 ≤ gap z := fun z ↦ mul_nonneg (hq_pos z).le
      (by linarith [Real.log_le_sub_one_of_pos (div_pos (hp_pos z) (hq_pos z))])
    have hterm_eq : ∀ (R : Measure X) [IsProbabilityMeasure R] (z : s₀) (hR : R {(z : X)} ≠ 0),
        (discreteNegLogScore R z.1).toENNReal * Q {(z : X)} =
          ENNReal.ofReal (q z * (-Real.log (R {(z : X)}).toReal)) := fun R _ z hR ↦ by
      have hnl : 0 ≤ -Real.log (R {(z : X)}).toReal := neg_nonneg.mpr
        (Real.log_nonpos (ENNReal.toReal_pos hR (measure_ne_top R _)).le (hle1 R z.1))
      have hsc : (discreteNegLogScore R z.1).toENNReal =
          ENNReal.ofReal (-Real.log (R {(z : X)}).toReal) := by
        rw [discreteNegLogScore_apply_of_ne_zero hR, EReal.real_coe_toENNReal]
      rw [hsc, (ENNReal.ofReal_toReal (measure_ne_top Q _) :
        ENNReal.ofReal (q z) = Q {(z : X)}).symm, ← ENNReal.ofReal_mul hnl, mul_comm]
    have htsum_eq : A + ∑' z : s₀, P {(z : X)} =
        B + (∑' z : s₀, Q {(z : X)}) + ∑' z : s₀, ENNReal.ofReal (gap z) := by
      rw [show A = ∑' z : s₀, ENNReal.ofReal (q z * (-Real.log (p z))) from
          tsum_congr fun z ↦ hterm_eq P z (hex z),
        show B = ∑' z : s₀, ENNReal.ofReal (q z * (-Real.log (q z))) from
          tsum_congr fun z ↦ hterm_eq Q z z.2.2,
        ← tsum_congr (fun z : s₀ ↦ ENNReal.ofReal_toReal (measure_ne_top P {(z : X)})),
        ← tsum_congr (fun z : s₀ ↦ ENNReal.ofReal_toReal (measure_ne_top Q {(z : X)})),
        ← tsum_add, ← tsum_add, ← tsum_add]
      refine tsum_congr fun z ↦ ?_
      have hL : 0 ≤ q z * (-Real.log (p z)) :=
        mul_nonneg (hq_pos z).le (neg_nonneg.mpr (Real.log_nonpos (hp_pos z).le (hle1 P z.1)))
      have hR : 0 ≤ q z * (-Real.log (q z)) :=
        mul_nonneg (hq_pos z).le (neg_nonneg.mpr (Real.log_nonpos (hq_pos z).le (hle1 Q z.1)))
      have hreal : q z * (-Real.log (p z)) + p z = q z * (-Real.log (q z)) + q z + gap z := by
        simp only [gap, Real.log_div (hp_pos z).ne' (hq_pos z).ne']
        field_simp [(hq_pos z).ne']; ring
      rw [← ENNReal.ofReal_add hL (hp_pos z).le, ← ENNReal.ofReal_add hR (hq_pos z).le,
        ← ENNReal.ofReal_add (add_nonneg hR (hq_pos z).le) (hgap_nn z), hreal]
    have hQ_sum : (∑' z : s₀, Q {(z : X)}) = 1 := by
      have hQs : Q s = 1 := by
        simpa [hQsupp] using measure_add_measure_compl hs.measurableSet (μ := Q)
      have hflt := tsum_subtype_eq_filter_pos Q s fun _ ↦ 1
      simp only [one_mul, tsum_measure_singleton_countable Q hs, hQs] at hflt; exact hflt.symm
    have hP_sum_eq : (∑' z : s₀, P {(z : X)}) = P s₀ :=
      tsum_measure_singleton_countable P (hs.mono fun _ (hx : _ ∈ s₀) ↦ hx.1)
    have hP_le : (∑' z : s₀, P {(z : X)}) ≤ 1 := by rw [hP_sum_eq]; exact prob_le_one
    rw [hQ_sum] at htsum_eq
    refine ⟨(ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp <|
      calc B + 1 ≤ B + 1 + ∑' z : s₀, ENNReal.ofReal (gap z) := le_self_add
        _ = A + ∑' z : s₀, P {(z : X)} := htsum_eq.symm
        _ ≤ A + 1 := add_le_add_right hP_le A, fun hB_ne hAB ↦ ?_⟩
    rw [hAB] at htsum_eq
    have hgap_zero : (∑' z : s₀, ENNReal.ofReal (gap z)) = 0 := le_zero_iff.mp
      ((ENNReal.add_le_add_iff_left (ENNReal.add_ne_top.mpr ⟨hB_ne, ENNReal.one_ne_top⟩)).mp (by
        calc B + 1 + ∑' z : s₀, ENNReal.ofReal (gap z) = B + ∑' z : s₀, P {(z : X)} := htsum_eq.symm
          _ ≤ B + 1 := add_le_add_right hP_le B
          _ = B + 1 + 0 := (add_zero _).symm))
    have hpq : ∀ z : s₀, P {(z : X)} = Q {(z : X)} := fun z ↦ by
      have hgz : gap z = 0 := le_antisymm
        (ENNReal.ofReal_eq_zero.mp (tsum_eq_zero_iff.mp hgap_zero z)) (hgap_nn z)
      rcases mul_eq_zero.mp hgz with hq0 | hd0
      · exact absurd hq0 (hq_pos z).ne'
      · have hdiv1 := (real_log_eq_sub_one_iff (div_pos (hp_pos z) (hq_pos z))).mp (by linarith)
        rw [← ENNReal.ofReal_toReal (measure_ne_top P _),
          ← ENNReal.ofReal_toReal (measure_ne_top Q _)]
        exact congrArg ENNReal.ofReal ((div_eq_one_iff_eq (hq_pos z).ne').mp hdiv1)
    refine measure_eq_of_eq_on_countable_support hs hQsupp fun z hzs ↦ ?_
    by_cases hQz : Q {z} = 0
    · have hdisj : Disjoint s₀ {z} := Set.disjoint_singleton_right.mpr fun hm ↦ hm.2 hQz
      have hP_le_sub : P s₀ + P {z} ≤ 1 := by
        rw [← measure_union hdisj (measurableSet_singleton z)]; exact prob_le_one
      rw [show P s₀ = 1 by rw [← hP_sum_eq, tsum_congr hpq, hQ_sum]] at hP_le_sub
      exact (le_zero_iff.mp ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp
        (hP_le_sub.trans_eq (add_zero 1).symm))).trans hQz.symm
    · exact hpq ⟨z, ⟨hzs, hQz⟩⟩

/-- Countable-support Gibbs inequality for `discreteNegLogScore`. -/
theorem expectedScoreEReal_discreteNegLogScore_le [MeasurableSingletonClass X]
    {P Q : Measure X} (hP : P ∈ countableSupportProbMeasures X)
    (hQ : Q ∈ countableSupportProbMeasures X) :
    expectedScoreEReal discreteNegLogScore Q Q ≤ expectedScoreEReal discreteNegLogScore P Q := by
  have _ : IsProbabilityMeasure P := hP.1; have _ : IsProbabilityMeasure Q := hQ.1
  obtain ⟨s, hs, hQsupp⟩ := hQ.2
  rw [expectedScoreEReal_discreteNegLogScore_eq_tsum P Q hs hQsupp,
    expectedScoreEReal_discreteNegLogScore_eq_tsum Q Q hs hQsupp,
    EReal.coe_ennreal_le_coe_ennreal_iff]
  exact (tsum_ennreal_discrete_sub_le P Q hs hQsupp).1

/-- `discreteNegLogScore` is proper on `countableSupportProbMeasures X`. -/
theorem isProperScoringRuleEReal_discreteNegLogScore_countableSupport
    [MeasurableSingletonClass X] :
    IsProperScoringRuleEReal (countableSupportProbMeasures X) discreteNegLogScore :=
  fun _ hP _ hQ ↦ expectedScoreEReal_discreteNegLogScore_le hP hQ

/-- Strict equality criterion for `discreteNegLogScore` on countable support when `Q` has finite
self-score (`≠ ⊤`). -/
theorem eq_of_expectedScoreEReal_discreteNegLogScore_eq [MeasurableSingletonClass X]
    {P Q : Measure X} [IsProbabilityMeasure P] (hQ : Q ∈ countableSupportProbMeasures X)
    (hfin : expectedScoreEReal discreteNegLogScore Q Q ≠ ⊤)
    (heq : expectedScoreEReal discreteNegLogScore P Q =
      expectedScoreEReal discreteNegLogScore Q Q) : P = Q := by
  have _ : IsProbabilityMeasure Q := hQ.1; obtain ⟨s, hs, hQsupp⟩ := hQ.2
  rw [expectedScoreEReal_discreteNegLogScore_eq_tsum Q Q hs hQsupp] at hfin heq
  rw [expectedScoreEReal_discreteNegLogScore_eq_tsum P Q hs hQsupp] at heq
  have hB_ne : (∑' z : {x : X | x ∈ s ∧ Q {x} ≠ 0},
      (discreteNegLogScore Q z.1).toENNReal * Q {(z : X)}) ≠ ⊤ := fun htop ↦
    hfin (by rw [htop]; rfl)
  exact (tsum_ennreal_discrete_sub_le P Q hs hQsupp).2 hB_ne (EReal.coe_ennreal_injective heq)

/-- Every finitely supported probability measure has finite self-score under
`discreteNegLogScore`. -/
theorem expectedScoreEReal_discreteNegLogScore_self_ne_top_of_finiteSupport
    [MeasurableSingletonClass X] {Q : Measure X} (hQ : Q ∈ finiteSupportProbMeasures X) :
    expectedScoreEReal discreteNegLogScore Q Q ≠ ⊤ := by
  classical
  have _ : IsProbabilityMeasure Q := hQ.1; obtain ⟨s, hQsupp⟩ := hQ.2
  rw [expectedScoreEReal_discreteNegLogScore_eq_tsum Q Q s.countable_toSet hQsupp]
  let s₀_fin : Finset X := s.filter fun x ↦ Q {x} ≠ 0
  have htsum_eq : (∑' z : {x : X | x ∈ (s : Set X) ∧ Q {x} ≠ 0},
      (discreteNegLogScore Q z.1).toENNReal * Q {(z : X)}) =
      ∑ x ∈ s₀_fin, (discreteNegLogScore Q x).toENNReal * Q {x} := by
    rw [← show (s₀_fin : Set X) = {x : X | x ∈ (s : Set X) ∧ Q {x} ≠ 0} from by
        ext x; simp [s₀_fin],
      Finset.tsum_subtype' s₀_fin fun x ↦ (discreteNegLogScore Q x).toENNReal * Q {x}]
  rw [ne_eq, EReal.coe_ennreal_eq_top_iff, htsum_eq, ENNReal.sum_eq_top]
  rintro ⟨x, hx, htop⟩
  rw [discreteNegLogScore_apply_of_ne_zero (Finset.mem_filter.mp hx).2,
    EReal.real_coe_toENNReal] at htop
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q _) htop

/-- `discreteNegLogScore` is strictly proper on `finiteSupportProbMeasures X`. -/
theorem isStrictlyProperScoringRuleEReal_discreteNegLogScore_finiteSupport
    [MeasurableSingletonClass X] :
    IsStrictlyProperScoringRuleEReal (finiteSupportProbMeasures X) discreteNegLogScore := by
  refine ⟨fun P hP Q hQ ↦ expectedScoreEReal_discreteNegLogScore_le
    (finiteSupportProbMeasures_subset_countableSupportProbMeasures hP)
    (finiteSupportProbMeasures_subset_countableSupportProbMeasures hQ), fun P hP Q hQ heq ↦ ?_⟩
  have _ : IsProbabilityMeasure P := hP.1
  exact eq_of_expectedScoreEReal_discreteNegLogScore_eq
    (finiteSupportProbMeasures_subset_countableSupportProbMeasures hQ)
    (expectedScoreEReal_discreteNegLogScore_self_ne_top_of_finiteSupport hQ) heq

/-- `discreteNegLogScore` is strictly proper on `twoPointProbMeasures X`. -/
theorem isStrictlyProperScoringRuleEReal_discreteNegLogScore_twoPoint [MeasurableSingletonClass X] :
    IsStrictlyProperScoringRuleEReal (twoPointProbMeasures X) discreteNegLogScore :=
  let sub := @twoPointProbMeasures_subset_finiteSupportProbMeasures X _
  let hs := @isStrictlyProperScoringRuleEReal_discreteNegLogScore_finiteSupport X _ _
  ⟨fun P hP Q hQ ↦ hs.1 P (sub hP) Q (sub hQ), fun P hP Q hQ ↦ hs.2 P (sub hP) Q (sub hQ)⟩

end DiscreteNegLogScore

/-! ### Continuous Negative Log-Density Score (Gibbs' Inequality) -/

section ContinuousNegLogScore
variable {X : Type*} [MeasurableSpace X]

private lemma neg_log_gap_nonneg_ae {μ : Measure X} {p q : X → ℝ}
    (hp_nn : ∀ᵐ x ∂μ, 0 ≤ p x) (hq_nn : ∀ᵐ x ∂μ, 0 ≤ q x)
    (hsupp : ∀ᵐ x ∂μ, 0 < q x → 0 < p x) :
    ∀ᵐ x ∂μ, 0 ≤ q x * (-Real.log (p x)) - q x * (-Real.log (q x)) - (q x - p x) := by
  filter_upwards [hp_nn, hq_nn, hsupp] with x hpx hqx hqx_px
  rcases hqx.eq_or_lt with hq0 | hq_pos
  · simp [← hq0, hpx]
  · have hp_pos := hqx_px hq_pos
    have hlog := Real.log_le_sub_one_of_pos (div_pos hp_pos hq_pos)
    rw [Real.log_div hp_pos.ne' hq_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hq_pos.le
    have hid : q x * (p x / q x - 1) = p x - q x := by field_simp [hq_pos.ne']
    linarith

private lemma integral_neg_log_gap {μ : Measure X} {p q : X → ℝ}
    (hp_int : Integrable p μ) (hq_int : Integrable q μ)
    (hq_log_q : Integrable (fun x ↦ q x * Real.log (q x)) μ)
    (hq_log_p : Integrable (fun x ↦ q x * Real.log (p x)) μ) :
    Integrable (fun x ↦ q x * (-Real.log (p x)) - q x * (-Real.log (q x)) - (q x - p x)) μ ∧
      ∫ x, q x * (-Real.log (p x)) - q x * (-Real.log (q x)) - (q x - p x) ∂μ =
        (∫ x, q x * (-Real.log (p x)) ∂μ) - (∫ x, q x * (-Real.log (q x)) ∂μ) -
          ((∫ x, q x ∂μ) - ∫ x, p x ∂μ) := by
  have h1 : Integrable (fun x ↦ q x * (-Real.log (p x))) μ := by simpa [mul_neg] using hq_log_p.neg
  have h2 : Integrable (fun x ↦ q x * (-Real.log (q x))) μ := by simpa [mul_neg] using hq_log_q.neg
  have hsub1 := integral_sub (h1.sub h2) (hq_int.sub hp_int)
  have hsub2 := integral_sub h1 h2; have hsub3 := integral_sub hq_int hp_int
  simp only [Pi.sub_apply] at hsub1 hsub2 hsub3
  exact ⟨(h1.sub h2).sub (hq_int.sub hp_int), by rw [hsub1, hsub2, hsub3]⟩

/-- Continuous Gibbs' inequality for nonnegative densities `p, q : X → ℝ` with respect to `μ`. -/
theorem integral_neg_log_le_neg_log {μ : Measure X} {p q : X → ℝ}
    (hp_nn : ∀ᵐ x ∂μ, 0 ≤ p x) (hq_nn : ∀ᵐ x ∂μ, 0 ≤ q x)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ)
    (hq_one : ∫ x, q x ∂μ = 1) (hp_le : ∫ x, p x ∂μ ≤ 1)
    (hq_log_q : Integrable (fun x ↦ q x * Real.log (q x)) μ)
    (hq_log_p : Integrable (fun x ↦ q x * Real.log (p x)) μ)
    (hsupp : ∀ᵐ x ∂μ, 0 < q x → 0 < p x) :
    ∫ x, q x * (-Real.log (q x)) ∂μ ≤ ∫ x, q x * (-Real.log (p x)) ∂μ := by
  have hint_nn := integral_nonneg_of_ae (neg_log_gap_nonneg_ae hp_nn hq_nn hsupp)
  rw [(integral_neg_log_gap hp_int hq_int hq_log_q hq_log_p).2, hq_one] at hint_nn; linarith

/-- Almost-everywhere equality characterization in continuous Gibbs' inequality when both `p` and
`q` integrate to `1`. -/
theorem integral_neg_log_eq_iff {μ : Measure X} {p q : X → ℝ}
    (hp_nn : ∀ᵐ x ∂μ, 0 ≤ p x) (hq_nn : ∀ᵐ x ∂μ, 0 ≤ q x)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ)
    (hq_one : ∫ x, q x ∂μ = 1) (hp_one : ∫ x, p x ∂μ = 1)
    (hq_log_q : Integrable (fun x ↦ q x * Real.log (q x)) μ)
    (hq_log_p : Integrable (fun x ↦ q x * Real.log (p x)) μ)
    (hsupp : ∀ᵐ x ∂μ, 0 < q x → 0 < p x) :
    ∫ x, q x * (-Real.log (p x)) ∂μ = ∫ x, q x * (-Real.log (q x)) ∂μ ↔ p =ᵐ[μ] q := by
  refine ⟨fun heq ↦ ?_, fun hae ↦ integral_congr_ae ?_⟩
  · obtain ⟨hΔ_int, hgap⟩ := integral_neg_log_gap hp_int hq_int hq_log_q hq_log_p
    have hΔ_zero :
        ∫ x, q x * (-Real.log (p x)) - q x * (-Real.log (q x)) - (q x - p x) ∂μ = 0 := by
      rw [hgap, heq, hq_one, hp_one]; ring
    have hΔ_ae := (integral_eq_zero_iff_of_nonneg_ae
      (neg_log_gap_nonneg_ae hp_nn hq_nn hsupp) hΔ_int).mp hΔ_zero
    filter_upwards [hp_nn, hq_nn, hsupp, hΔ_ae] with x hpx hqx hqx_px hx0
    simp only [Pi.zero_apply] at hx0
    rcases hqx.eq_or_lt with hq0 | hq_pos
    · rw [← hq0] at hx0; simp only [zero_mul, sub_zero, zero_sub, neg_neg] at hx0; rw [hx0, ← hq0]
    · have hp_pos := hqx_px hq_pos
      have hlog_eq : Real.log (p x / q x) = p x / q x - 1 := by
        rw [Real.log_div hp_pos.ne' hq_pos.ne']
        have hmul : q x * (Real.log (p x) - Real.log (q x) - (p x / q x - 1)) = 0 := by
          field_simp [hq_pos.ne']; linarith
        exact (mul_eq_zero.mp hmul).elim (fun h ↦ absurd h hq_pos.ne') fun h ↦ by linarith
      exact (div_eq_one_iff_eq hq_pos.ne').mp
        ((real_log_eq_sub_one_iff (div_pos hp_pos hq_pos)).mp hlog_eq)
  · filter_upwards [hae] with x hx using by rw [hx]

end ContinuousNegLogScore

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete Bernoulli witness for `discreteNegLogScore`: `(1/3, 2/3)` vs `(1/2, 1/2)` on `Bool`. -/
theorem discreteNegLogScore_bernoulli_strict_lt :
    let q : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let Q := bernoulliMeasure true false q; let P := bernoulliMeasure true false p
    Q ∈ twoPointProbMeasures Bool ∧ P ∈ twoPointProbMeasures Bool ∧
      expectedScoreEReal discreteNegLogScore Q Q < expectedScoreEReal discreteNegLogScore P Q := by
  intro q p Q P
  have hQmem := bernoulliMeasure_mem_twoPointProbMeasures true false q
  have hPmem := bernoulliMeasure_mem_twoPointProbMeasures true false p
  have hne : P ≠ Q := fun h ↦ by
    have ht := congrArg (fun μ : Measure Bool ↦ μ.real {true}) h
    have hPt : P.real {true} = (1 / 2 : ℝ) :=
      bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)
    have hQt : Q.real {true} = (1 / 3 : ℝ) :=
      bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp)
    rw [hPt, hQt] at ht; norm_num at ht
  exact ⟨hQmem, hPmem,
    isStrictlyProperScoringRuleEReal_discreteNegLogScore_twoPoint.lt_of_ne hPmem hQmem hne⟩

/-- Concrete continuous witness for `integral_neg_log_le_neg_log` and `integral_neg_log_eq_iff`
on `ℝ` with Lebesgue measure restricted to `[0, 2)`. -/
theorem integral_neg_log_step_strict_lt :
    let μ : Measure ℝ := volume.restrict (Ico (0 : ℝ) 2)
    let p : ℝ → ℝ := fun _ ↦ 1 / 2
    let q : ℝ → ℝ := fun x ↦ if x < 1 then 1 / 4 else 3 / 4
    ∫ x, q x * (-Real.log (q x)) ∂μ < ∫ x, q x * (-Real.log (p x)) ∂μ := by
  intro μ p q
  have hvol01 : volume (Ico (0 : ℝ) 1) = 1 := by rw [Real.volume_Ico]; norm_num
  have hvol12 : volume (Ico (1 : ℝ) 2) = 1 := by rw [Real.volume_Ico]; norm_num
  have hvol02 : volume (Ico (0 : ℝ) 2) = 2 := by rw [Real.volume_Ico]; norm_num
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ, hvol02]⟩
  have hstep : ∀ a b : ℝ, Integrable ((Iio (1 : ℝ)).indicator (fun _ ↦ a) +
      (Iio (1 : ℝ))ᶜ.indicator (fun _ ↦ b)) μ := fun a b ↦
    ((integrable_const _).indicator measurableSet_Iio).add
      ((integrable_const _).indicator measurableSet_Iio.compl)
  have hif : ∀ a b : ℝ, (fun x : ℝ ↦ if x < 1 then a else b) = (Iio (1 : ℝ)).indicator
      (fun _ ↦ a) + (Iio (1 : ℝ))ᶜ.indicator (fun _ ↦ b) := fun a b ↦ by
    ext x; by_cases hx : x < 1 <;> [simp [hx, Set.indicator_of_mem, Set.indicator_of_notMem];
      simp [hx, Set.indicator_of_notMem, Set.indicator_of_mem, not_lt.mp hx]]
  have hp_int : Integrable p μ := integrable_const _
  have hq_int : Integrable q μ := by rw [show q = _ from hif (1 / 4) (3 / 4)]; exact hstep _ _
  have hq_log_q : Integrable (fun x ↦ q x * Real.log (q x)) μ := by
    rw [show (fun x ↦ q x * Real.log (q x)) = fun x ↦ if x < 1 then (1 / 4 : ℝ) * Real.log (1 / 4)
      else (3 / 4) * Real.log (3 / 4) from funext fun x ↦ by dsimp [q]; split_ifs <;> rfl, hif]
    exact hstep _ _
  have hq_log_p : Integrable (fun x ↦ q x * Real.log (p x)) μ :=
    hq_int.mul_const (Real.log (1 / 2))
  have hp_one : ∫ x, p x ∂μ = 1 := by
    simp only [μ, p, integral_const, smul_eq_mul, Measure.restrict_apply, MeasurableSet.univ,
      univ_inter, measureReal_def, hvol02]; norm_num
  have hq_one : ∫ x, q x ∂μ = 1 := by
    have hq_vol : IntegrableOn q (Ico 0 2) volume := hq_int
    have hdisj : Disjoint (Ico (0 : ℝ) 1) (Ico 1 2) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx2.1 hx1.2
    have hq_eq : ∫ x, q x ∂μ = (∫ x in Ico 0 1, q x) + ∫ x in Ico 1 2, q x := by
      change ∫ x in Ico (0 : ℝ) 2, q x = _
      rw [(Ico_union_Ico_eq_Ico zero_le_one one_le_two).symm]
      exact setIntegral_union hdisj measurableSet_Ico
        (hq_vol.mono_set (Ico_subset_Ico_right (by norm_num)))
        (hq_vol.mono_set (Ico_subset_Ico_left zero_le_one))
    rw [hq_eq,
      show ∫ x in Ico (0 : ℝ) 1, q x = 1 / 4 from by
        rw [setIntegral_congr_fun measurableSet_Ico (g := fun _ ↦ (1 / 4 : ℝ))
          fun x hx ↦ by simp [q, hx.2]]; simp [measureReal_def, hvol01],
      show ∫ x in Ico (1 : ℝ) 2, q x = 3 / 4 from by
        rw [setIntegral_congr_fun measurableSet_Ico (g := fun _ ↦ (3 / 4 : ℝ))
          fun x hx ↦ by simp [q, not_lt.mpr hx.1]]; simp [measureReal_def, hvol12]]
    norm_num
  refine lt_of_le_of_ne (integral_neg_log_le_neg_log (ae_of_all _ fun _ ↦ by norm_num)
    (ae_of_all _ fun x ↦ by dsimp [q]; split_ifs <;> norm_num) hp_int hq_int hq_one hp_one.le
    hq_log_q hq_log_p (ae_of_all _ fun _ _ ↦ by norm_num)) fun heq ↦ ?_
  have hae := (integral_neg_log_eq_iff (ae_of_all _ fun _ ↦ by norm_num)
    (ae_of_all _ fun x ↦ by dsimp [q]; split_ifs <;> norm_num) hp_int hq_int hq_one hp_one
    hq_log_q hq_log_p (ae_of_all _ fun _ _ ↦ by norm_num)).mp heq.symm
  have hpos : 0 < μ (Ico (0 : ℝ) 1) := by
    rw [Measure.restrict_apply measurableSet_Ico,
      inter_eq_left.mpr (Ico_subset_Ico_right (by norm_num)), hvol01]; norm_num
  exact hpos.ne' (measure_mono_null (fun x hx ↦ by
    simp only [mem_compl_iff, mem_ofPred_eq, p, q]; have hlt : x < 1 := hx.2; simp [hlt]) hae)

end Witnesses

end ProbabilityTheory
