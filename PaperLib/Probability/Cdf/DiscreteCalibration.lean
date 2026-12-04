module

public import PaperLib.Probability.Cdf.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Probability.Cdf

/-!
# Discrete Probability Calibration and Tie-Breaking Probability Integral Transforms

This module develops finite weighted empirical probability distributions on `ℝ`, general
cumulative distribution function (CDF) super-uniform calibration, and the randomized tie-breaking
probability integral transform (PIT):

1. **Discrete weighted empirical probabilities and CDFs**: `ProbabilityTheory.discreteProb`,
   `ProbabilityTheory.discreteCDF`, `ProbabilityTheory.discreteLeftCDF`, their normalized
   `PMF ℝ` realization `ProbabilityTheory.discreteWeightPMF`, and the induced Borel probability
   measure `ProbabilityTheory.discreteWeightMeasure`, bridged to `ProbabilityTheory.cdf` and
   `ProbabilityTheory.IsCdf`.
2. **General super-uniform calibration**: for any Borel probability measure `μ` on `ℝ` and any
   threshold `t ≥ 0`, `ProbabilityTheory.cdf_le_measureReal_le` proves
   `μ.real {y : ℝ | cdf μ y ≤ t} ≤ t`, specializing via `ProbabilityTheory.HasLaw` and to
   `ProbabilityTheory.discreteCDF_calibration_super_uniform`.
3. **Randomized tie-breaking PIT**: for any Borel probability measure `μ` on `ℝ`,
   `ProbabilityTheory.tieBreakPIT μ (y, u) = μ.real (Set.Iio y) + u * μ.real {y}` is measurable
   and has exact standard uniform law `TauCeti.Probability.uniformMeasure 0 1` under
   `μ.prod (TauCeti.Probability.uniformMeasure 0 1)`
   (`ProbabilityTheory.hasLaw_tieBreakPIT_uniformMeasure`), bridging to
   `MeasureTheory.pdf.IsUniform`, independent random variables via `HasLaw`, finite discrete laws,
   and the discrete weighted calibration sum identity.
4. **Concrete non-vacuity witnesses**: two-atom and three-atom asymmetric weighted discrete
   distributions exhibiting strict super-uniformity gaps (`1 / 3 < 1 / 2` and `1 / 6 < 1 / 2`)
   alongside exact tie-breaking uniform calibration at level `1 / 2`.

## Main declarations

* `ProbabilityTheory.discreteProb`, `ProbabilityTheory.discreteCDF`,
  `ProbabilityTheory.discreteLeftCDF`: finite weighted empirical probability, CDF, and left-limit
  CDF on `ℝ`.
* `ProbabilityTheory.discreteWeightPMF`, `ProbabilityTheory.discreteWeightMeasure`,
  `ProbabilityTheory.discreteWeightMeasure_apply`, `ProbabilityTheory.cdf_discreteWeightMeasure`,
  `ProbabilityTheory.isCdf_discreteCDF`: normalized discrete probability mass function, Borel
  probability measure, and CDF bridge.
* `ProbabilityTheory.cdf_le_measureReal_le`, `ProbabilityTheory.HasLaw.measureReal_cdf_le`,
  `ProbabilityTheory.discreteCDF_calibration_super_uniform`: general and discrete super-uniformity
  calibration bounds.
* `ProbabilityTheory.tieBreakPIT`, `ProbabilityTheory.measurable_tieBreakPIT`,
  `ProbabilityTheory.hasLaw_tieBreakPIT_uniformMeasure`, `ProbabilityTheory.isUniform_tieBreakPIT`,
  `ProbabilityTheory.HasLaw.tieBreakPIT`, `ProbabilityTheory.HasLaw.isUniform_tieBreakPIT`,
  `ProbabilityTheory.hasLaw_tieBreakPIT_uniformMeasure_of_finset`,
  `ProbabilityTheory.isUniform_tieBreakPIT_of_finset`,
  `ProbabilityTheory.discreteCDF_calibration_tie_breaking_uniform`: randomized tie-breaking PIT
  measurability, exact `Uniform(0, 1)` distribution, and finite sum calibration identity.
* `ProbabilityTheory.twoAtom_discreteCalibration_witness`,
  `ProbabilityTheory.threeAtom_discreteCalibration_witness`: concrete discrete calibration
  witnesses.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Discrete Weighted Empirical Probabilities, CDFs, and Associated Law -/

section DiscreteWeight

/-- Normalized discrete weighted empirical probability of a decidable predicate `P` on a finite
support `S : Finset ℝ` with integer weights `w : ℝ → ℕ`. Evaluates to `0` when the total weight
vanishes. -/
noncomputable def discreteProb (S : Finset ℝ) (w : ℝ → ℕ) (P : ℝ → Prop) [DecidablePred P] :
    ℝ :=
  ((∑ y ∈ S.filter P, w y : ℕ) : ℝ) / ((∑ y ∈ S, w y : ℕ) : ℝ)

/-- Unfolding of `ProbabilityTheory.discreteProb`. -/
theorem discreteProb_def (S : Finset ℝ) (w : ℝ → ℕ) (P : ℝ → Prop) [DecidablePred P] :
    discreteProb S w P = ((∑ y ∈ S.filter P, w y : ℕ) : ℝ) / ((∑ y ∈ S, w y : ℕ) : ℝ) :=
  (rfl)

/-- Every discrete weighted empirical probability is nonnegative. -/
theorem discreteProb_nonneg (S : Finset ℝ) (w : ℝ → ℕ) (P : ℝ → Prop) [DecidablePred P] :
    0 ≤ discreteProb S w P := by
  rw [discreteProb_def]
  positivity

/-- Every discrete weighted empirical probability is at most `1`. -/
theorem discreteProb_le_one (S : Finset ℝ) (w : ℝ → ℕ) (P : ℝ → Prop) [DecidablePred P] :
    discreteProb S w P ≤ 1 := by
  rw [discreteProb_def]
  by_cases hW : ((∑ y ∈ S, w y : ℕ) : ℝ) = 0
  · simp [hW]
  · have hpos : (0 : ℝ) < ((∑ y ∈ S, w y : ℕ) : ℝ) :=
      lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hW)
    refine div_le_one_of_le₀ ?_ hpos.le
    exact_mod_cast Finset.sum_le_sum_of_subset (Finset.filter_subset P S)

/-- Monotonicity of `ProbabilityTheory.discreteProb` under predicate implication on `S`. -/
theorem discreteProb_mono {S : Finset ℝ} {w : ℝ → ℕ} {P Q : ℝ → Prop} [DecidablePred P]
    [DecidablePred Q] (hPQ : ∀ y ∈ S, P y → Q y) :
    discreteProb S w P ≤ discreteProb S w Q := by
  rw [discreteProb_def, discreteProb_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.sum_le_sum_of_subset fun y hy ↦
    Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hy).1, hPQ y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2⟩

/-- Discrete weighted cumulative distribution function `P(Y ≤ y)` associated to `(S, w)`. -/
noncomputable def discreteCDF (S : Finset ℝ) (w : ℝ → ℕ) (y : ℝ) : ℝ :=
  discreteProb S w (· ≤ y)

/-- Function-level unfolding of `ProbabilityTheory.discreteCDF`. -/
theorem discreteCDF_def (S : Finset ℝ) (w : ℝ → ℕ) :
    discreteCDF S w = fun y ↦ discreteProb S w (· ≤ y) :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.discreteCDF`. -/
@[simp, grind =]
theorem discreteCDF_apply (S : Finset ℝ) (w : ℝ → ℕ) (y : ℝ) :
    discreteCDF S w y = discreteProb S w (· ≤ y) :=
  (rfl)

/-- Every discrete weighted CDF is nonnegative. -/
theorem discreteCDF_nonneg (S : Finset ℝ) (w : ℝ → ℕ) (y : ℝ) : 0 ≤ discreteCDF S w y :=
  discreteProb_nonneg S w (· ≤ y)

/-- Every discrete weighted CDF is bounded above by `1`. -/
theorem discreteCDF_le_one (S : Finset ℝ) (w : ℝ → ℕ) (y : ℝ) : discreteCDF S w y ≤ 1 :=
  discreteProb_le_one S w (· ≤ y)

/-- Monotonicity of `ProbabilityTheory.discreteCDF`. -/
theorem discreteCDF_mono (S : Finset ℝ) (w : ℝ → ℕ) : Monotone (discreteCDF S w) :=
  fun _ _ hxy ↦ discreteProb_mono fun _ _ hy ↦ hy.trans hxy

/-- Discrete weighted left-limit cumulative distribution function `P(Y < y)` associated to
`(S, w)`. -/
noncomputable def discreteLeftCDF (S : Finset ℝ) (w : ℝ → ℕ) (y : ℝ) : ℝ :=
  discreteProb S w (· < y)

/-- Function-level unfolding of `ProbabilityTheory.discreteLeftCDF`. -/
theorem discreteLeftCDF_def (S : Finset ℝ) (w : ℝ → ℕ) :
    discreteLeftCDF S w = fun y ↦ discreteProb S w (· < y) :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.discreteLeftCDF`. -/
@[simp, grind =]
theorem discreteLeftCDF_apply (S : Finset ℝ) (w : ℝ → ℕ) (y : ℝ) :
    discreteLeftCDF S w y = discreteProb S w (· < y) :=
  (rfl)

/-- Every discrete weighted left-limit CDF is nonnegative. -/
theorem discreteLeftCDF_nonneg (S : Finset ℝ) (w : ℝ → ℕ) (y : ℝ) : 0 ≤ discreteLeftCDF S w y :=
  discreteProb_nonneg S w (· < y)

/-- Every discrete weighted left-limit CDF is bounded above by `1`. -/
theorem discreteLeftCDF_le_one (S : Finset ℝ) (w : ℝ → ℕ) (y : ℝ) : discreteLeftCDF S w y ≤ 1 :=
  discreteProb_le_one S w (· < y)

/-- Monotonicity of `ProbabilityTheory.discreteLeftCDF`. -/
theorem discreteLeftCDF_mono (S : Finset ℝ) (w : ℝ → ℕ) : Monotone (discreteLeftCDF S w) :=
  fun _ _ hxy ↦ discreteProb_mono fun _ _ hy ↦ hy.trans_le hxy

/-- The discrete left-limit CDF never exceeds the discrete CDF at the same point. -/
theorem discreteLeftCDF_le_discreteCDF (S : Finset ℝ) (w : ℝ → ℕ) (y : ℝ) :
    discreteLeftCDF S w y ≤ discreteCDF S w y :=
  discreteProb_mono fun _ _ hy ↦ hy.le

private lemma discreteWeight_sum_ennreal (S : Finset ℝ) (w : ℝ → ℕ) (hW : 0 < ∑ u ∈ S, w u) :
    ∑ y ∈ S, (if y ∈ S then (w y : ℝ≥0∞) / ((∑ u ∈ S, w u : ℕ) : ℝ≥0∞) else 0) = 1 := by
  have hne0 : ((∑ u ∈ S, w u : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
  have hneTop : ((∑ u ∈ S, w u : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc
    ∑ y ∈ S, (if y ∈ S then (w y : ℝ≥0∞) / ((∑ u ∈ S, w u : ℕ) : ℝ≥0∞) else 0)
      = ∑ y ∈ S, (w y : ℝ≥0∞) / ((∑ u ∈ S, w u : ℕ) : ℝ≥0∞) :=
          Finset.sum_congr rfl fun y hy ↦ ite_eq_left_iff.mpr fun h ↦ absurd hy h
    _ = (∑ y ∈ S, (w y : ℝ≥0∞)) / ((∑ u ∈ S, w u : ℕ) : ℝ≥0∞) := by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    _ = ((∑ u ∈ S, w u : ℕ) : ℝ≥0∞) / ((∑ u ∈ S, w u : ℕ) : ℝ≥0∞) := by norm_cast
    _ = 1 := ENNReal.div_self hne0 hneTop

/-- Normalized probability mass function on `ℝ` assigning mass
`(w y : ℝ≥0∞) / (∑ u ∈ S, w u : ℝ≥0∞)` to each `y ∈ S` and `0` outside `S`. -/
noncomputable def discreteWeightPMF (S : Finset ℝ) (w : ℝ → ℕ) (hW : 0 < ∑ u ∈ S, w u) : PMF ℝ :=
  PMF.ofFinset (fun y ↦ if y ∈ S then (w y : ℝ≥0∞) / ((∑ u ∈ S, w u : ℕ) : ℝ≥0∞) else 0) S
    (discreteWeight_sum_ennreal S w hW) (fun _ hy ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hy)

/-- Pointwise evaluation of `ProbabilityTheory.discreteWeightPMF`. -/
@[simp, grind =]
theorem discreteWeightPMF_apply (S : Finset ℝ) (w : ℝ → ℕ) (hW : 0 < ∑ u ∈ S, w u) (y : ℝ) :
    discreteWeightPMF S w hW y =
      if y ∈ S then (w y : ℝ≥0∞) / ((∑ u ∈ S, w u : ℕ) : ℝ≥0∞) else 0 :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.discreteWeightPMF` inside the support `S`. -/
theorem discreteWeightPMF_apply_of_mem {S : Finset ℝ} {w : ℝ → ℕ} (hW : 0 < ∑ u ∈ S, w u)
    {y : ℝ} (hy : y ∈ S) :
    discreteWeightPMF S w hW y = (w y : ℝ≥0∞) / ((∑ u ∈ S, w u : ℕ) : ℝ≥0∞) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hy h

/-- Pointwise evaluation of `ProbabilityTheory.discreteWeightPMF` outside the support `S`. -/
theorem discreteWeightPMF_apply_of_notMem {S : Finset ℝ} {w : ℝ → ℕ} (hW : 0 < ∑ u ∈ S, w u)
    {y : ℝ} (hy : y ∉ S) : discreteWeightPMF S w hW y = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hy

/-- Borel probability measure on `ℝ` induced by `ProbabilityTheory.discreteWeightPMF`. -/
noncomputable def discreteWeightMeasure (S : Finset ℝ) (w : ℝ → ℕ) (hW : 0 < ∑ u ∈ S, w u) :
    Measure ℝ :=
  (discreteWeightPMF S w hW).toMeasure

/-- Unfolding of `ProbabilityTheory.discreteWeightMeasure`. -/
theorem discreteWeightMeasure_def (S : Finset ℝ) (w : ℝ → ℕ) (hW : 0 < ∑ u ∈ S, w u) :
    discreteWeightMeasure S w hW = (discreteWeightPMF S w hW).toMeasure :=
  (rfl)

/-- Every `ProbabilityTheory.discreteWeightMeasure` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureDiscreteWeightMeasure (S : Finset ℝ) (w : ℝ → ℕ)
    (hW : 0 < ∑ u ∈ S, w u) : IsProbabilityMeasure (discreteWeightMeasure S w hW) := by
  rw [discreteWeightMeasure_def]
  infer_instance

/-- Explicit probability-measure witness for `ProbabilityTheory.discreteWeightMeasure`. -/
theorem isProbabilityMeasure_discreteWeightMeasure (S : Finset ℝ) (w : ℝ → ℕ)
    (hW : 0 < ∑ u ∈ S, w u) : IsProbabilityMeasure (discreteWeightMeasure S w hW) :=
  inferInstance

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (S : Finset ι)
    (m : ι → Measure α) (s : Set α) : (∑ i ∈ S, m i) s = ∑ i ∈ S, m i s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => simp [Finset.sum_insert ha, ih]

private lemma lintegral_finset_sum_measure {α ι : Type*} [MeasurableSpace α] (S : Finset ι)
    (m : ι → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ i ∈ S, m i) = ∑ i ∈ S, ∫⁻ x, f x ∂(m i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => simp [Finset.sum_insert ha, lintegral_add_measure, ih]

/-- Evaluation of `ProbabilityTheory.discreteWeightMeasure` on an arbitrary subset `s : Set ℝ`. -/
theorem discreteWeightMeasure_apply (S : Finset ℝ) (w : ℝ → ℕ) (hW : 0 < ∑ u ∈ S, w u)
    (s : Set ℝ) :
    discreteWeightMeasure S w hW s =
      ∑ y ∈ S, s.indicator (fun z ↦ (w z : ℝ≥0∞) / ((∑ u ∈ S, w u : ℕ) : ℝ≥0∞)) y := by
  rw [discreteWeightMeasure_def, PMF.toMeasure_apply_eq_tsum]
  rw [tsum_eq_sum (s := S) ?_]
  · refine Finset.sum_congr rfl fun y hy ↦ ?_
    by_cases hys : y ∈ s <;> simp [hys, hy]
  · intro y hy
    by_cases hys : y ∈ s <;> simp [hys, hy]

/-- Representation of `ProbabilityTheory.discreteWeightMeasure` as a finite weighted sum of Dirac
point masses. -/
theorem discreteWeightMeasure_eq_sum_dirac (S : Finset ℝ) (w : ℝ → ℕ) (hW : 0 < ∑ u ∈ S, w u) :
    discreteWeightMeasure S w hW =
      ∑ y ∈ S, ((w y : ℝ≥0∞) / ((∑ u ∈ S, w u : ℕ) : ℝ≥0∞)) • Measure.dirac y := by
  ext s hs
  rw [discreteWeightMeasure_apply, measure_finset_sum_apply]
  simp only [_root_.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hys : y ∈ s <;> simp [hys]

private lemma lintegral_discreteWeightMeasure (S : Finset ℝ) (w : ℝ → ℕ)
    (hW : 0 < ∑ u ∈ S, w u) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y : ℝ, f y ∂(discreteWeightMeasure S w hW) =
      ∑ y ∈ S, ((w y : ℝ≥0∞) / ((∑ u ∈ S, w u : ℕ) : ℝ≥0∞)) * f y := by
  rw [discreteWeightMeasure_eq_sum_dirac, lintegral_finset_sum_measure]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ hf, smul_eq_mul]

/-- Real measure of any predicate subset under `ProbabilityTheory.discreteWeightMeasure` equals
`ProbabilityTheory.discreteProb`. -/
theorem discreteWeightMeasure_real_eq_discreteProb (S : Finset ℝ) (w : ℝ → ℕ)
    (hW : 0 < ∑ u ∈ S, w u) (P : ℝ → Prop) [DecidablePred P] :
    (discreteWeightMeasure S w hW).real {y : ℝ | P y} = discreteProb S w P := by
  rw [Measure.real, discreteWeightMeasure_def, PMF.toMeasure_apply_eq_tsum]
  rw [tsum_eq_sum (s := S) ?_]
  · have hsum :
        ∑ x ∈ S, {y : ℝ | P y}.indicator (discreteWeightPMF S w hW) x =
          ∑ x ∈ S.filter P, (w x : ℝ≥0∞) / ((∑ u ∈ S, w u : ℕ) : ℝ≥0∞) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      by_cases hPx : P x <;> simp [hPx, hx]
    rw [hsum, ENNReal.toReal_sum (fun x _ ↦ ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
      (Nat.cast_ne_zero.mpr hW.ne'))]
    simp_rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ← Finset.sum_div]
    rw [discreteProb_def]
    norm_cast
  · intro x hx
    by_cases hPx : P x <;> simp [hPx, hx]

/-- Real measure of `Set.Iio y` under `ProbabilityTheory.discreteWeightMeasure` equals
`ProbabilityTheory.discreteLeftCDF`. -/
theorem discreteWeightMeasure_real_Iio (S : Finset ℝ) (w : ℝ → ℕ) (hW : 0 < ∑ u ∈ S, w u)
    (y : ℝ) : (discreteWeightMeasure S w hW).real (Set.Iio y) = discreteLeftCDF S w y := by
  have hset : Set.Iio y = {x : ℝ | x < y} := rfl
  rw [hset]
  simpa only [discreteLeftCDF_apply] using
    discreteWeightMeasure_real_eq_discreteProb S w hW (· < y)

/-- Real measure of a singleton `{y}` under `ProbabilityTheory.discreteWeightMeasure`. -/
theorem discreteWeightMeasure_real_singleton (S : Finset ℝ) (w : ℝ → ℕ) (hW : 0 < ∑ u ∈ S, w u)
    (y : ℝ) :
    (discreteWeightMeasure S w hW).real {y} =
      if y ∈ S then (w y : ℝ) / ((∑ u ∈ S, w u : ℕ) : ℝ) else 0 := by
  have hset : ({y} : Set ℝ) = {x : ℝ | x = y} := rfl
  rw [hset, discreteWeightMeasure_real_eq_discreteProb, discreteProb_def]
  by_cases hy : y ∈ S
  · have hfilt : S.filter (· = y) = {y} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hy, h⟩⟩
    simp [hy, hfilt]
  · have hfilt : S.filter (· = y) = ∅ := by
      ext z
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hz heq
      exact hy (heq ▸ hz)
    simp [hy, hfilt]

/-- Pointwise evaluation of `ProbabilityTheory.cdf` for `discreteWeightMeasure`. -/
theorem cdf_discreteWeightMeasure_apply (S : Finset ℝ) (w : ℝ → ℕ) (hW : 0 < ∑ u ∈ S, w u)
    (y : ℝ) : cdf (discreteWeightMeasure S w hW) y = discreteCDF S w y := by
  have hset : Set.Iic y = {x : ℝ | x ≤ y} := rfl
  rw [cdf_eq_real, hset]
  simpa only [discreteCDF_apply] using
    discreteWeightMeasure_real_eq_discreteProb S w hW (· ≤ y)

/-- Function-level equality between `ProbabilityTheory.cdf (discreteWeightMeasure S w hW)` and
`ProbabilityTheory.discreteCDF S w`. -/
theorem cdf_discreteWeightMeasure (S : Finset ℝ) (w : ℝ → ℕ) (hW : 0 < ∑ u ∈ S, w u) :
    (cdf (discreteWeightMeasure S w hW) : ℝ → ℝ) = discreteCDF S w :=
  funext (cdf_discreteWeightMeasure_apply S w hW)

/-- Whenever `0 < ∑ u ∈ S, w u`, `ProbabilityTheory.discreteCDF S w` satisfies
`ProbabilityTheory.IsCdf`. -/
theorem isCdf_discreteCDF (S : Finset ℝ) (w : ℝ → ℕ) (hW : 0 < ∑ u ∈ S, w u) :
    IsCdf (discreteCDF S w) := by
  rw [← cdf_discreteWeightMeasure S w hW]
  exact isCdf_cdf (discreteWeightMeasure S w hW)

end DiscreteWeight

/-! ### 2. General and Discrete Super-Uniform CDF Calibration -/

section SuperUniformCalibration

/-- For every Borel probability measure `μ` on `ℝ` and every `t ≥ 0`, the sublevel set
`{y : ℝ | cdf μ y ≤ t}` has `μ`-measure at most `t`. -/
theorem cdf_le_measureReal_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 ≤ t) :
    μ.real {y : ℝ | cdf μ y ≤ t} ≤ t := by
  rcases le_or_gt 1 t with ht1 | ht1
  · exact (measureReal_mono (Set.subset_univ _)).trans (by simp [ht1])
  · set A : Set ℝ := {y : ℝ | cdf μ y ≤ t}
    by_cases hAne : A.Nonempty
    · obtain ⟨M, hM⟩ := eventually_atTop.mp
        ((tendsto_cdf_atTop μ).eventually (eventually_gt_nhds ht1))
      have hAbdd : BddAbove A := ⟨M, fun y (hy : cdf μ y ≤ t) ↦
        le_of_not_gt fun hMy ↦ hy.not_gt (hM y hMy.le)⟩
      set q : ℝ := sSup A
      by_cases hq : q ∈ A
      · have hAeq : A = Set.Iic q := by
          ext y
          exact ⟨fun hy ↦ le_csSup hAbdd hy, fun hy ↦ (monotone_cdf μ hy).trans hq⟩
        rw [hAeq, ← cdf_eq_real]
        exact hq
      · have hAeq : A = Set.Iio q := by
          ext y
          refine ⟨fun hy ↦ (le_csSup hAbdd hy).lt_of_ne fun heq ↦ ?_, fun hy ↦ ?_⟩
          · have hqy : q = y := heq.symm
            exact hq (hqy ▸ hy)
          · obtain ⟨z, hzA, hyz⟩ := exists_lt_of_lt_csSup hAne hy
            exact (monotone_cdf μ hyz.le).trans hzA
        rw [hAeq, Measure.measureReal_Iio_le_iff_forall_cdf_le]
        intro y hy
        have hyA : y ∈ A := hAeq.symm ▸ hy
        exact hyA
    · rw [Set.not_nonempty_iff_eq_empty] at hAne
      simpa [hAne] using ht

/-- Calibration inequality for any real-valued random variable `X` with law `μ` on an arbitrary
measurable space `(Ω, P)`. -/
theorem HasLaw.measureReal_cdf_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hX : HasLaw X μ P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω : Ω | cdf μ (X ω) ≤ t} ≤ t := by
  have hm : MeasurableSet {y : ℝ | cdf μ y ≤ t} :=
    measurableSet_le (monotone_cdf μ).measurable measurable_const
  simpa only [hX.measureReal_eq hm] using cdf_le_measureReal_le μ ht

/-- Super-uniform calibration for finite weighted discrete distributions: whenever
`0 < ∑ u ∈ S, w u` and `0 ≤ t`, `discreteProb S w (fun y ↦ discreteCDF S w y ≤ t) ≤ t`. -/
theorem discreteCDF_calibration_super_uniform (S : Finset ℝ) (w : ℝ → ℕ)
    (hW : 0 < ∑ u ∈ S, w u) {t : ℝ} (ht : 0 ≤ t) :
    discreteProb S w (fun y ↦ discreteCDF S w y ≤ t) ≤ t := by
  classical
  rw [← discreteWeightMeasure_real_eq_discreteProb S w hW]
  have heq : {y : ℝ | discreteCDF S w y ≤ t} = {y : ℝ | cdf (discreteWeightMeasure S w hW) y ≤ t} :=
    Set.ext fun y ↦ by simp [cdf_discreteWeightMeasure_apply]
  rw [heq]
  exact cdf_le_measureReal_le (discreteWeightMeasure S w hW) ht

end SuperUniformCalibration

/-! ### 3. Randomized Tie-Breaking Probability Integral Transform -/

section TieBreakingPIT

/-- Randomized tie-breaking probability integral transform
`μ.real (Set.Iio p.1) + p.2 * μ.real {p.1}` for a measure `μ` on `ℝ`. -/
noncomputable def tieBreakPIT (μ : Measure ℝ) (p : ℝ × ℝ) : ℝ :=
  μ.real (Set.Iio p.1) + p.2 * μ.real {p.1}

/-- Function-level unfolding of `ProbabilityTheory.tieBreakPIT`. -/
theorem tieBreakPIT_def (μ : Measure ℝ) :
    tieBreakPIT μ = fun p ↦ μ.real (Set.Iio p.1) + p.2 * μ.real {p.1} :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.tieBreakPIT`. -/
@[simp, grind =]
theorem tieBreakPIT_apply (μ : Measure ℝ) (p : ℝ × ℝ) :
    tieBreakPIT μ p = μ.real (Set.Iio p.1) + p.2 * μ.real {p.1} :=
  (rfl)

/-- Decomposition of the CDF of a finite Borel measure on `ℝ` into left-ray mass and point
mass. -/
theorem measureReal_Iio_add_singleton (μ : Measure ℝ) [IsFiniteMeasure μ] (y : ℝ) :
    μ.real (Set.Iio y) + μ.real {y} = μ.real (Set.Iic y) := by
  have hunion : Set.Iio y ∪ {y} = Set.Iic y := Set.Iio_union_right
  have hdisj : Disjoint (Set.Iio y) {y} :=
    Set.disjoint_left.mpr fun _ hz heq ↦ hz.ne (Set.mem_singleton_iff.mp heq)
  rw [← hunion, measureReal_union hdisj (measurableSet_singleton y)]

/-- For a Borel probability measure `μ` on `ℝ`, the point mass `μ.real {y}` equals the jump
`cdf μ y - μ.real (Set.Iio y)`. -/
theorem measureReal_singleton_eq_cdf_sub (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    μ.real {y} = cdf μ y - μ.real (Set.Iio y) := by
  rw [cdf_eq_real, ← measureReal_Iio_add_singleton μ y]
  ring

/-- For every finite Borel measure `μ` on `ℝ`, `ProbabilityTheory.tieBreakPIT μ` is Borel
measurable on `ℝ × ℝ`. -/
theorem measurable_tieBreakPIT (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measurable (tieBreakPIT μ) := by
  have hIio : Measurable fun y : ℝ ↦ μ.real (Set.Iio y) :=
    Monotone.measurable fun _ _ h ↦ measureReal_mono (Set.Iio_subset_Iio h)
  have hIic : Measurable fun y : ℝ ↦ μ.real (Set.Iic y) :=
    Monotone.measurable fun _ _ h ↦ measureReal_mono (Set.Iic_subset_Iic.mpr h)
  have hSingle : Measurable fun y : ℝ ↦ μ.real {y} := by
    have heq : (fun y : ℝ ↦ μ.real {y}) = fun y ↦ μ.real (Set.Iic y) - μ.real (Set.Iio y) := by
      ext y
      rw [← measureReal_Iio_add_singleton μ y]
      ring
    rw [heq]
    exact hIic.sub hIio
  rw [tieBreakPIT_def]
  exact (hIio.comp measurable_fst).add (measurable_snd.mul (hSingle.comp measurable_fst))

/-- Pointwise evaluation of `ProbabilityTheory.tieBreakPIT` for `discreteWeightMeasure`. -/
theorem tieBreakPIT_discreteWeightMeasure (S : Finset ℝ) (w : ℝ → ℕ) (hW : 0 < ∑ u ∈ S, w u)
    (p : ℝ × ℝ) :
    tieBreakPIT (discreteWeightMeasure S w hW) p =
      discreteLeftCDF S w p.1 +
        p.2 * (if p.1 ∈ S then (w p.1 : ℝ) / ((∑ u ∈ S, w u : ℕ) : ℝ) else 0) := by
  rw [tieBreakPIT_apply, discreteWeightMeasure_real_Iio, discreteWeightMeasure_real_singleton]

private lemma uniformMeasure_zero_one_Iic (s : ℝ) :
    TauCeti.Probability.uniformMeasure 0 1 (Set.Iic s) =
      ENNReal.ofReal (if s ≤ 0 then 0 else if 1 ≤ s then 1 else s) := by
  have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  rw [← ofReal_cdf _ s, TauCeti.Probability.cdf_uniformMeasure zero_lt_one s]
  simp

private lemma tieBreakPIT_slice_measure (μ : Measure ℝ) [IsProbabilityMeasure μ] (t y : ℝ) :
    TauCeti.Probability.uniformMeasure 0 1 {u : ℝ | tieBreakPIT μ (y, u) ≤ t} =
      if cdf μ y ≤ t then 1
      else if t < μ.real (Set.Iio y) then 0
      else ENNReal.ofReal ((t - μ.real (Set.Iio y)) / μ.real {y}) := by
  let ν := TauCeti.Probability.uniformMeasure 0 1
  have hle_sum : μ.real (Set.Iio y) + μ.real {y} = cdf μ y := by
    rw [measureReal_Iio_add_singleton μ y, cdf_eq_real]
  have hmeas_set : MeasurableSet {u : ℝ | tieBreakPIT μ (y, u) ≤ t} := by
    simp_rw [tieBreakPIT_apply]
    exact measurableSet_le (measurable_const.add (measurable_id.mul measurable_const))
      measurable_const
  split_ifs with h1 h2
  · have hae : ∀ᵐ u ∂ν, u ∈ {u : ℝ | tieBreakPIT μ (y, u) ≤ t} := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 0) (b := 1)] with u hu
      change μ.real (Set.Iio y) + u * μ.real {y} ≤ t
      have hmul : u * μ.real {y} ≤ 1 * μ.real {y} :=
        mul_le_mul_of_nonneg_right hu.2 measureReal_nonneg
      linarith
    have hcompl : ν {u : ℝ | tieBreakPIT μ (y, u) ≤ t}ᶜ = 0 :=
      ae_iff.mp hae
    have hsum := measure_add_measure_compl hmeas_set (μ := ν)
    rw [hcompl, add_zero, measure_univ] at hsum
    exact hsum
  · refine measure_eq_zero_iff_ae_notMem.mpr ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 0) (b := 1)] with u hu
    change ¬ (μ.real (Set.Iio y) + u * μ.real {y} ≤ t)
    have hnonneg : 0 ≤ u * μ.real {y} := mul_nonneg hu.1.le measureReal_nonneg
    linarith
  · have hpos : 0 < μ.real {y} := by
      have hgt : t < cdf μ y := lt_of_not_ge h1
      have hle : μ.real (Set.Iio y) ≤ t := not_lt.mp h2
      linarith
    have hset : {u : ℝ | tieBreakPIT μ (y, u) ≤ t} =
        Set.Iic ((t - μ.real (Set.Iio y)) / μ.real {y}) := by
      ext u
      simp only [Set.mem_ofPred_eq, tieBreakPIT_apply, Set.mem_Iic]
      rw [le_div_iff₀ hpos]
      constructor <;> intro hu <;> linarith
    rw [hset, uniformMeasure_zero_one_Iic]
    have hle_t : μ.real (Set.Iio y) ≤ t := not_lt.mp h2
    have hgt_t : t < cdf μ y := lt_of_not_ge h1
    have hs0 : 0 ≤ (t - μ.real (Set.Iio y)) / μ.real {y} :=
      div_nonneg (sub_nonneg.mpr hle_t) hpos.le
    have hs1 : (t - μ.real (Set.Iio y)) / μ.real {y} < 1 := by
      rw [div_lt_one hpos]
      linarith
    rcases eq_or_lt_of_le hs0 with hzero | hpos_s
    · simp [← hzero]
    · simp [not_le_of_gt hpos_s, not_le_of_gt hs1]

private lemma tieBreakPIT_prod_Iic (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    (μ.prod (TauCeti.Probability.uniformMeasure 0 1)) ((tieBreakPIT μ) ⁻¹' Set.Iic t) =
      ENNReal.ofReal (if t ≤ 0 then 0 else if 1 ≤ t then 1 else t) := by
  have hmeas_pre : MeasurableSet ((tieBreakPIT μ) ⁻¹' Set.Iic t) :=
    (measurable_tieBreakPIT μ) measurableSet_Iic
  rw [Measure.prod_apply hmeas_pre]
  have hpre_eq : ∀ y : ℝ, Prod.mk y ⁻¹' ((tieBreakPIT μ) ⁻¹' Set.Iic t) =
      {u : ℝ | tieBreakPIT μ (y, u) ≤ t} := fun _ ↦ rfl
  simp_rw [hpre_eq, tieBreakPIT_slice_measure μ t]
  have hmA : MeasurableSet {y : ℝ | cdf μ y ≤ t} :=
    measurableSet_le (monotone_cdf μ).measurable measurable_const
  rcases le_or_gt t 0 with ht0 | ht0
  · have hsub : ∫⁻ y : ℝ, (if cdf μ y ≤ t then (1 : ℝ≥0∞)
        else if t < μ.real (Set.Iio y) then 0
        else ENNReal.ofReal ((t - μ.real (Set.Iio y)) / μ.real {y})) ∂μ =
        ∫⁻ y : ℝ, (if cdf μ y ≤ t then (1 : ℝ≥0∞) else 0) ∂μ := by
      refine lintegral_congr fun y ↦ ?_
      split_ifs with h1 h2
      · rfl
      · rfl
      · have hle : μ.real (Set.Iio y) ≤ t := not_lt.mp h2
        have ht_eq : t = 0 := le_antisymm ht0 (measureReal_nonneg.trans hle)
        have hIio_eq : μ.real (Set.Iio y) = 0 := le_antisymm (hle.trans ht0) measureReal_nonneg
        simp [ht_eq, hIio_eq]
    rw [hsub]
    have hzero_set : {y : ℝ | cdf μ y ≤ t} =ᵐ[μ] (∅ : Set ℝ) := by
      rcases eq_or_lt_of_le ht0 with rfl | ht_neg
      · have hle0 := cdf_le_measureReal_le μ (le_refl 0)
        have hμ0 : μ {y : ℝ | cdf μ y ≤ 0} = 0 := by
          rw [← measureReal_eq_zero_iff]
          exact le_antisymm hle0 measureReal_nonneg
        exact ae_eq_empty.mpr hμ0
      · have hempty : {y : ℝ | cdf μ y ≤ t} = ∅ :=
          Set.eq_empty_of_forall_notMem fun y hy ↦ (ht_neg.trans_le (cdf_nonneg μ y)).not_ge hy
        rw [hempty]
    have hind : (fun y : ℝ ↦ if cdf μ y ≤ t then (1 : ℝ≥0∞) else 0) =
        {y : ℝ | cdf μ y ≤ t}.indicator (fun _ ↦ 1) := by
      ext y
      simp [Set.indicator]
    rw [hind, lintegral_indicator hmA, lintegral_one, Measure.restrict_apply_univ,
      measure_congr hzero_set, measure_empty, ite_eq_left_iff.mpr fun h ↦ absurd ht0 h,
      ENNReal.ofReal_zero]
  · rcases le_or_gt 1 t with ht1 | ht1
    · have hconst : (fun y : ℝ ↦ if cdf μ y ≤ t then (1 : ℝ≥0∞)
          else if t < μ.real (Set.Iio y) then 0
          else ENNReal.ofReal ((t - μ.real (Set.Iio y)) / μ.real {y})) = fun _ ↦ 1 := by
        ext y
        exact ite_eq_left_iff.mpr fun h ↦ absurd ((cdf_le_one μ y).trans ht1) h
      rw [hconst, lintegral_const, one_mul, measure_univ,
        ite_eq_right_iff.mpr fun h ↦ absurd h ht0.not_ge,
        ite_eq_left_iff.mpr fun h ↦ absurd ht1 h, ENNReal.ofReal_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht0.not_ge,
        ite_eq_right_iff.mpr fun h ↦ absurd h ht1.not_ge]
      by_cases hjump : ∃ y₀ : ℝ, μ.real (Set.Iio y₀) ≤ t ∧ t < cdf μ y₀
      · rcases hjump with ⟨y₀, hy₀_left, hy₀_right⟩
        have hΔpos : 0 < μ.real {y₀} := by
          rw [measureReal_singleton_eq_cdf_sub]
          linarith
        let c : ℝ≥0∞ := ENNReal.ofReal ((t - μ.real (Set.Iio y₀)) / μ.real {y₀})
        have hsplit : (fun y : ℝ ↦ if cdf μ y ≤ t then (1 : ℝ≥0∞)
              else if t < μ.real (Set.Iio y) then 0
              else ENNReal.ofReal ((t - μ.real (Set.Iio y)) / μ.real {y})) =
            (Set.Iio y₀).indicator (fun _ ↦ 1) + ({y₀} : Set ℝ).indicator (fun _ ↦ c) := by
          ext y
          rw [Pi.add_apply]
          rcases lt_trichotomy y y₀ with hlt | rfl | hgt
          · have hcdf : cdf μ y ≤ t := by
              rw [cdf_eq_real]
              exact (measureReal_mono (Set.Iic_subset_Iio.mpr hlt)).trans hy₀_left
            simp [hlt, hlt.ne, hcdf]
          · simp [hy₀_right.not_ge, hy₀_left.not_gt, c]
          · have hIio : t < μ.real (Set.Iio y) := by
              have hle : cdf μ y₀ ≤ μ.real (Set.Iio y) := by
                rw [cdf_eq_real]
                exact measureReal_mono (Set.Iic_subset_Iio.mpr hgt)
              exact hy₀_right.trans_le hle
            have hnotle : ¬ (cdf μ y ≤ t) := (hy₀_right.trans_le (monotone_cdf μ hgt.le)).not_ge
            simp [hgt.not_gt, ne_of_gt hgt, hnotle, hIio]
        have hadd :
            ∫⁻ y : ℝ, ((Set.Iio y₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) +
                ({y₀} : Set ℝ).indicator (fun _ ↦ c)) y ∂μ =
              ∫⁻ y : ℝ, (Set.Iio y₀).indicator (fun _ ↦ 1) y ∂μ +
                ∫⁻ y : ℝ, ({y₀} : Set ℝ).indicator (fun _ ↦ c) y ∂μ :=
          lintegral_add_left (measurable_const.indicator measurableSet_Iio) _
        rw [hsplit, hadd, lintegral_indicator measurableSet_Iio,
          lintegral_indicator (measurableSet_singleton y₀), lintegral_const, lintegral_const,
          Measure.restrict_apply_univ, Measure.restrict_apply_univ, one_mul,
          ← ofReal_measureReal (measure_ne_top μ (Set.Iio y₀)),
          ← ofReal_measureReal (measure_ne_top μ {y₀})]
        have hc0 : 0 ≤ (t - μ.real (Set.Iio y₀)) / μ.real {y₀} :=
          div_nonneg (sub_nonneg.mpr hy₀_left) hΔpos.le
        rw [← ENNReal.ofReal_mul hc0, div_mul_cancel₀ _ hΔpos.ne',
          ← ENNReal.ofReal_add measureReal_nonneg (sub_nonneg.mpr hy₀_left), add_sub_cancel]
      · push Not at hjump
        set A : Set ℝ := {y : ℝ | cdf μ y ≤ t}
        have hind : (fun y : ℝ ↦ if cdf μ y ≤ t then (1 : ℝ≥0∞)
              else if t < μ.real (Set.Iio y) then 0
              else ENNReal.ofReal ((t - μ.real (Set.Iio y)) / μ.real {y})) =
            A.indicator (fun _ ↦ 1) := by
          ext y
          by_cases hyA : y ∈ A
          · have hy' : cdf μ y ≤ t := hyA
            simp [A, Set.indicator, hy']
          · have hgt : t < cdf μ y := lt_of_not_ge hyA
            have hIio : t < μ.real (Set.Iio y) := lt_of_not_ge fun h ↦ hgt.not_ge (hjump y h)
            simp [A, hyA, hgt.not_ge, hIio]
        rw [hind, lintegral_indicator hmA, lintegral_one, Measure.restrict_apply_univ]
        by_cases hAne : A.Nonempty
        · obtain ⟨M, hM⟩ := eventually_atTop.mp
            ((tendsto_cdf_atTop μ).eventually (eventually_gt_nhds ht1))
          have hAbdd : BddAbove A := ⟨M, fun y (hy : cdf μ y ≤ t) ↦
            le_of_not_gt fun hMy ↦ hy.not_gt (hM y hMy.le)⟩
          set q : ℝ := sSup A
          have hq : q ∈ A := by
            by_contra hqA
            have hq_gt : t < cdf μ q := lt_of_not_ge hqA
            have hIio_le : μ.real (Set.Iio q) ≤ t := by
              rw [Measure.measureReal_Iio_le_iff_forall_cdf_le]
              intro y hy
              obtain ⟨z, hzA, hyz⟩ := exists_lt_of_lt_csSup hAne hy
              exact (monotone_cdf μ hyz.le).trans hzA
            exact hq_gt.not_ge (hjump q hIio_le)
          have hAeq : A = Set.Iic q := by
            ext y
            exact ⟨fun hy ↦ le_csSup hAbdd hy, fun hy ↦ (monotone_cdf μ hy).trans hq⟩
          have hcdf_ge : t ≤ cdf μ q := by
            have htend : Tendsto (cdf μ) (𝓝[>] q) (𝓝 (cdf μ q)) :=
              ((cdf μ).right_continuous q).mono_left (nhdsWithin_mono q Set.Ioi_subset_Ici_self)
            have hev : ∀ᶠ y in 𝓝[>] q, t ≤ cdf μ y := by
              refine eventually_of_mem self_mem_nhdsWithin fun y hy ↦ ?_
              have hyA : y ∉ A := fun hyA ↦ (le_csSup hAbdd hyA).not_gt hy
              exact le_of_lt (lt_of_not_ge hyA)
            exact ge_of_tendsto htend hev
          have hcdf_eq : cdf μ q = t := le_antisymm hq hcdf_ge
          rw [hAeq, ← ofReal_cdf μ q, hcdf_eq]
        · rw [Set.not_nonempty_iff_eq_empty] at hAne
          have ht_le0 : t ≤ 0 := by
            refine ge_of_tendsto (tendsto_cdf_atBot μ) (Eventually.of_forall fun y ↦ ?_)
            have hyA : y ∉ A := by rw [hAne]; simp
            exact le_of_lt (lt_of_not_ge hyA)
          exact absurd ht_le0 ht0.not_ge

/-- For every Borel probability measure `μ` on `ℝ`, the randomized tie-breaking PIT
`ProbabilityTheory.tieBreakPIT μ` has law `TauCeti.Probability.uniformMeasure 0 1` under the
product measure `μ.prod (TauCeti.Probability.uniformMeasure 0 1)`. -/
theorem hasLaw_tieBreakPIT_uniformMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    HasLaw (tieBreakPIT μ) (TauCeti.Probability.uniformMeasure 0 1)
      (μ.prod (TauCeti.Probability.uniformMeasure 0 1)) where
  aemeasurable := (measurable_tieBreakPIT μ).aemeasurable
  map_eq := by
    let ν := TauCeti.Probability.uniformMeasure 0 1
    let P := μ.prod ν
    have hP : IsProbabilityMeasure P := inferInstance
    have hν : IsProbabilityMeasure ν :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
    have hmap : IsProbabilityMeasure (P.map (tieBreakPIT μ)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_tieBreakPIT μ).aemeasurable).mpr hP
    refine Measure.eq_of_cdf (P.map (tieBreakPIT μ)) ν ?_
    ext t
    rw [cdf_eq_real, map_measureReal_apply (measurable_tieBreakPIT μ) measurableSet_Iic,
      Measure.real, tieBreakPIT_prod_Iic μ t,
      TauCeti.Probability.cdf_uniformMeasure zero_lt_one t]
    simp only [sub_zero, div_one]
    rw [ENNReal.toReal_ofReal]
    split_ifs <;> linarith

/-- Under `μ.prod (TauCeti.Probability.uniformMeasure 0 1)`, `ProbabilityTheory.tieBreakPIT μ`
is uniformly distributed on `Set.Ioc 0 1` in the sense of `MeasureTheory.pdf.IsUniform`. -/
theorem isUniform_tieBreakPIT (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    pdf.IsUniform (tieBreakPIT μ) (Set.Ioc 0 1)
      (μ.prod (TauCeti.Probability.uniformMeasure 0 1)) volume :=
  TauCeti.Probability.isUniform_of_hasLaw_uniformMeasure (hasLaw_tieBreakPIT_uniformMeasure μ)

/-- If `Y : Ω → ℝ` has law `μ`, `U : Ω → ℝ` has standard uniform law `uniformMeasure 0 1`, and
`Y ⟂ᵢ[P] U`, then `fun ω ↦ tieBreakPIT μ (Y ω, U ω)` has law `uniformMeasure 0 1` under `P`. -/
theorem HasLaw.tieBreakPIT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y U : Ω → ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hY : HasLaw Y μ P)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) (hYU : Y ⟂ᵢ[P] U) :
    HasLaw (fun ω ↦ ProbabilityTheory.tieBreakPIT μ (Y ω, U ω))
      (TauCeti.Probability.uniformMeasure 0 1) P := by
  have hP : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hprod : HasLaw (fun ω ↦ (Y ω, U ω))
      (μ.prod (TauCeti.Probability.uniformMeasure 0 1)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hY hU).mp hYU
  exact (hasLaw_tieBreakPIT_uniformMeasure μ).fun_comp hprod

/-- If `Y : Ω → ℝ` has law `μ`, `U : Ω → ℝ` has standard uniform law `uniformMeasure 0 1`, and
`Y ⟂ᵢ[P] U`, then `fun ω ↦ tieBreakPIT μ (Y ω, U ω)` is uniformly distributed on `Set.Ioc 0 1`
under `P`. -/
theorem HasLaw.isUniform_tieBreakPIT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y U : Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] (hY : HasLaw Y μ P)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) (hYU : Y ⟂ᵢ[P] U) :
    pdf.IsUniform (fun ω ↦ ProbabilityTheory.tieBreakPIT μ (Y ω, U ω)) (Set.Ioc 0 1) P volume :=
  TauCeti.Probability.isUniform_of_hasLaw_uniformMeasure (hY.tieBreakPIT hU hYU)

/-- Specialization of `ProbabilityTheory.hasLaw_tieBreakPIT_uniformMeasure` to any finite weighted
discrete probability measure `ProbabilityTheory.discreteWeightMeasure S w hW`. -/
theorem hasLaw_tieBreakPIT_uniformMeasure_of_finset (S : Finset ℝ) (w : ℝ → ℕ)
    (hW : 0 < ∑ u ∈ S, w u) :
    HasLaw (tieBreakPIT (discreteWeightMeasure S w hW))
      (TauCeti.Probability.uniformMeasure 0 1)
      ((discreteWeightMeasure S w hW).prod (TauCeti.Probability.uniformMeasure 0 1)) :=
  hasLaw_tieBreakPIT_uniformMeasure (discreteWeightMeasure S w hW)

/-- Specialization of `ProbabilityTheory.isUniform_tieBreakPIT` to any finite weighted discrete
probability measure `ProbabilityTheory.discreteWeightMeasure S w hW`. -/
theorem isUniform_tieBreakPIT_of_finset (S : Finset ℝ) (w : ℝ → ℕ) (hW : 0 < ∑ u ∈ S, w u) :
    pdf.IsUniform (tieBreakPIT (discreteWeightMeasure S w hW)) (Set.Ioc 0 1)
      ((discreteWeightMeasure S w hW).prod (TauCeti.Probability.uniformMeasure 0 1)) volume :=
  isUniform_tieBreakPIT (discreteWeightMeasure S w hW)

/-- Discrete tie-breaking PIT calibration sum identity: for every finite weighted distribution
`(S, w)` with `0 < ∑ u ∈ S, w u` and every `t ∈ Set.Icc (0 : ℝ) 1`, the weight-averaged
probability that the randomized tie-breaking PIT is at most `t` equals `t`. -/
theorem discreteCDF_calibration_tie_breaking_uniform (S : Finset ℝ) (w : ℝ → ℕ)
    (hW : 0 < ∑ u ∈ S, w u) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑ y ∈ S, ((w y : ℝ) / ((∑ u ∈ S, w u : ℕ) : ℝ)) *
        (TauCeti.Probability.uniformMeasure 0 1).real
          {u : ℝ | discreteLeftCDF S w y + u * ((w y : ℝ) / ((∑ v ∈ S, w v : ℕ) : ℝ)) ≤ t} = t := by
  let μ := discreteWeightMeasure S w hW
  let ν := TauCeti.Probability.uniformMeasure 0 1
  have hmeas_set : MeasurableSet ((tieBreakPIT μ) ⁻¹' Set.Iic t) :=
    (measurable_tieBreakPIT μ) measurableSet_Iic
  have hlhs : (μ.prod ν) ((tieBreakPIT μ) ⁻¹' Set.Iic t) = ENNReal.ofReal t := by
    have hprod := tieBreakPIT_prod_Iic μ t
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · simpa using hprod
    · rcases eq_or_lt_of_le ht1 with rfl | ht1'
      · simpa [not_le_of_gt ht0'] using hprod
      · simpa [not_le_of_gt ht0', not_le_of_gt ht1'] using hprod
  rw [Measure.prod_apply hmeas_set] at hlhs
  have hpre : ∀ y : ℝ, Prod.mk y ⁻¹' ((tieBreakPIT μ) ⁻¹' Set.Iic t) =
      {u : ℝ | tieBreakPIT μ (y, u) ≤ t} := fun _ ↦ rfl
  simp_rw [hpre] at hlhs
  have hmeas_f : Measurable fun y : ℝ ↦ ν {u : ℝ | tieBreakPIT μ (y, u) ≤ t} := by
    have hset : MeasurableSet {p : ℝ × ℝ | tieBreakPIT μ p ≤ t} :=
      measurableSet_le (measurable_tieBreakPIT μ) measurable_const
    have hf : Measurable fun p : ℝ × ℝ ↦ if tieBreakPIT μ p ≤ t then (1 : ℝ≥0∞) else 0 :=
      Measurable.ite hset measurable_const measurable_const
    have hlint_eq : (fun y : ℝ ↦ ν {u : ℝ | tieBreakPIT μ (y, u) ≤ t}) =
        fun y : ℝ ↦ ∫⁻ u : ℝ, (if tieBreakPIT μ (y, u) ≤ t then (1 : ℝ≥0∞) else 0) ∂ν := by
      ext y
      have hind : (fun u : ℝ ↦ if tieBreakPIT μ (y, u) ≤ t then (1 : ℝ≥0∞) else 0) =
          {u : ℝ | tieBreakPIT μ (y, u) ≤ t}.indicator (fun _ ↦ 1) := by
        ext u
        simp [Set.indicator]
      have hmu : MeasurableSet {u : ℝ | tieBreakPIT μ (y, u) ≤ t} :=
        measurableSet_le
          ((measurable_tieBreakPIT μ).comp (measurable_const.prodMk measurable_id))
          measurable_const
      rw [hind, lintegral_indicator hmu, lintegral_one, Measure.restrict_apply_univ]
    rw [hlint_eq]
    exact hf.lintegral_prod_right'
  have hlint : ∫⁻ y : ℝ, ν {u : ℝ | tieBreakPIT μ (y, u) ≤ t} ∂μ =
      ∑ y ∈ S, ((w y : ℝ≥0∞) / ((∑ u ∈ S, w u : ℕ) : ℝ≥0∞)) *
        ν {u : ℝ | discreteLeftCDF S w y + u * ((w y : ℝ) / ((∑ v ∈ S, w v : ℕ) : ℝ)) ≤ t} := by
    rw [show μ = discreteWeightMeasure S w hW from rfl,
      lintegral_discreteWeightMeasure S w hW _ hmeas_f]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    congr 2
    ext u
    simp only [μ, tieBreakPIT_discreteWeightMeasure, hy, ↓reduceIte]
  rw [hlint] at hlhs
  have hlhs_real := congrArg ENNReal.toReal hlhs
  rw [ENNReal.toReal_ofReal ht0, ENNReal.toReal_sum] at hlhs_real
  · refine Eq.trans ?_ hlhs_real
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    rfl
  · intro y _
    exact ENNReal.mul_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
      (Nat.cast_ne_zero.mpr hW.ne')) (measure_ne_top ν _)

end TieBreakingPIT

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Two-atom asymmetric discrete calibration witness (`S = {0, 1}` with weights `w(0) = 1`,
`w(1) = 2`): `discreteCDF` satisfies `IsCdf`, exhibits a strict super-uniformity gap
`1 / 3 < 1 / 2` at threshold `t = 1 / 2`, while the randomized tie-breaking PIT has exact
`Uniform(0, 1)` law and probability `1 / 2` of falling at most `1 / 2`. -/
theorem twoAtom_discreteCalibration_witness :
    let S : Finset ℝ := {0, 1}
    let w : ℝ → ℕ := fun y ↦ if y = 0 then 1 else if y = 1 then 2 else 0
    ∃ hW : 0 < ∑ u ∈ S, w u,
      IsCdf (discreteCDF S w) ∧
      discreteProb S w (fun y ↦ discreteCDF S w y ≤ 1 / 2) = 1 / 3 ∧
      discreteProb S w (fun y ↦ discreteCDF S w y ≤ 1 / 2) < 1 / 2 ∧
      HasLaw (tieBreakPIT (discreteWeightMeasure S w hW))
        (TauCeti.Probability.uniformMeasure 0 1)
        ((discreteWeightMeasure S w hW).prod (TauCeti.Probability.uniformMeasure 0 1)) ∧
      ((discreteWeightMeasure S w hW).prod (TauCeti.Probability.uniformMeasure 0 1)).real
        {p : ℝ × ℝ | tieBreakPIT (discreteWeightMeasure S w hW) p ≤ 1 / 2} = 1 / 2 := by
  classical
  let S : Finset ℝ := {0, 1}
  let w : ℝ → ℕ := fun y ↦ if y = 0 then 1 else if y = 1 then 2 else 0
  have hsumW : ∑ u ∈ S, w u = 3 := by
    rw [Finset.sum_pair (by norm_num : (0 : ℝ) ≠ 1)]
    norm_num [w]
  have hW : 0 < ∑ u ∈ S, w u := by omega
  have hcdf0 : discreteCDF S w 0 = 1 / 3 := by
    rw [discreteCDF_apply, discreteProb_def, hsumW]
    have hfilt : S.filter (· ≤ (0 : ℝ)) = {0} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, S]
      constructor
      · rintro ⟨rfl | rfl, hz⟩ <;> linarith
      · rintro rfl
        exact ⟨Or.inl rfl, le_rfl⟩
    rw [hfilt, Finset.sum_singleton]
    norm_num [w]
  have hcdf1 : discreteCDF S w 1 = 1 := by
    rw [discreteCDF_apply, discreteProb_def, hsumW]
    have hfilt : S.filter (· ≤ (1 : ℝ)) = S := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, S]
      constructor
      · rintro ⟨hz, _⟩; exact hz
      · rintro (rfl | rfl) <;> exact ⟨by simp, by norm_num⟩
    rw [hfilt, hsumW]
    norm_num
  have hsuper : discreteProb S w (fun y ↦ discreteCDF S w y ≤ 1 / 2) = 1 / 3 := by
    rw [discreteProb_def, hsumW]
    have hfilt : S.filter (fun y ↦ discreteCDF S w y ≤ 1 / 2) = {0} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, S]
      constructor
      · rintro ⟨rfl | rfl, hz⟩
        · rfl
        · rw [hcdf1] at hz; norm_num at hz
      · rintro rfl
        rw [hcdf0]
        exact ⟨Or.inl rfl, by norm_num⟩
    rw [hfilt, Finset.sum_singleton]
    norm_num [w]
  have hlaw : HasLaw (tieBreakPIT (discreteWeightMeasure S w hW))
      (TauCeti.Probability.uniformMeasure 0 1)
      ((discreteWeightMeasure S w hW).prod (TauCeti.Probability.uniformMeasure 0 1)) :=
    hasLaw_tieBreakPIT_uniformMeasure_of_finset S w hW
  have hpit : ((discreteWeightMeasure S w hW).prod
      (TauCeti.Probability.uniformMeasure 0 1)).real
        {p : ℝ × ℝ | tieBreakPIT (discreteWeightMeasure S w hW) p ≤ 1 / 2} = 1 / 2 := by
    have hset : {x : ℝ | x ≤ (1 / 2 : ℝ)} = Set.Iic (1 / 2) := rfl
    rw [hlaw.measureReal_eq (p := (· ≤ (1 / 2 : ℝ))) measurableSet_Iic, hset, ← cdf_eq_real,
      TauCeti.Probability.cdf_uniformMeasure zero_lt_one]
    norm_num
  refine ⟨hW, isCdf_discreteCDF S w hW, hsuper, by rw [hsuper]; norm_num, hlaw, hpit⟩

/-- Three-atom asymmetric discrete calibration witness (`S = {0, 1, 2}` with weights `w(0) = 1`,
`w(1) = 3`, `w(2) = 2`): at threshold `t = 1 / 2` strictly inside the jump at atom `1`
(`discreteLeftCDF = 1 / 6 < 1 / 2 < 2 / 3 = discreteCDF`), `discreteCDF` exhibits a strict
super-uniformity gap `1 / 6 < 1 / 2`, while the randomized tie-breaking PIT has exact
`Uniform(0, 1)` law and probability `1 / 2` of falling at most `1 / 2`. -/
theorem threeAtom_discreteCalibration_witness :
    let S : Finset ℝ := {0, 1, 2}
    let w : ℝ → ℕ := fun y ↦ if y = 0 then 1 else if y = 1 then 3 else if y = 2 then 2 else 0
    ∃ hW : 0 < ∑ u ∈ S, w u,
      IsCdf (discreteCDF S w) ∧
      discreteLeftCDF S w 1 = 1 / 6 ∧
      discreteCDF S w 1 = 2 / 3 ∧
      discreteProb S w (fun y ↦ discreteCDF S w y ≤ 1 / 2) = 1 / 6 ∧
      discreteProb S w (fun y ↦ discreteCDF S w y ≤ 1 / 2) < 1 / 2 ∧
      HasLaw (tieBreakPIT (discreteWeightMeasure S w hW))
        (TauCeti.Probability.uniformMeasure 0 1)
        ((discreteWeightMeasure S w hW).prod (TauCeti.Probability.uniformMeasure 0 1)) ∧
      ((discreteWeightMeasure S w hW).prod (TauCeti.Probability.uniformMeasure 0 1)).real
        {p : ℝ × ℝ | tieBreakPIT (discreteWeightMeasure S w hW) p ≤ 1 / 2} = 1 / 2 := by
  classical
  let S : Finset ℝ := {0, 1, 2}
  let w : ℝ → ℕ := fun y ↦ if y = 0 then 1 else if y = 1 then 3 else if y = 2 then 2 else 0
  have hsumW : ∑ u ∈ S, w u = 6 := by
    have h0 : (0 : ℝ) ∉ ({1, 2} : Finset ℝ) := by simp
    have h12 : (1 : ℝ) ≠ 2 := by norm_num
    rw [Finset.sum_insert h0, Finset.sum_pair h12]
    norm_num [w]
  have hW : 0 < ∑ u ∈ S, w u := by omega
  have hcdf0 : discreteCDF S w 0 = 1 / 6 := by
    rw [discreteCDF_apply, discreteProb_def, hsumW]
    have hfilt : S.filter (· ≤ (0 : ℝ)) = {0} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, S]
      constructor
      · rintro ⟨rfl | rfl | rfl, hz⟩ <;> linarith
      · rintro rfl
        exact ⟨Or.inl rfl, le_rfl⟩
    rw [hfilt, Finset.sum_singleton]
    norm_num [w]
  have hl1 : discreteLeftCDF S w 1 = 1 / 6 := by
    rw [discreteLeftCDF_apply, discreteProb_def, hsumW]
    have hfilt : S.filter (· < (1 : ℝ)) = {0} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, S]
      constructor
      · rintro ⟨rfl | rfl | rfl, hz⟩ <;> linarith
      · rintro rfl
        exact ⟨Or.inl rfl, by norm_num⟩
    rw [hfilt, Finset.sum_singleton]
    norm_num [w]
  have hcdf1 : discreteCDF S w 1 = 2 / 3 := by
    rw [discreteCDF_apply, discreteProb_def, hsumW]
    have hfilt : S.filter (· ≤ (1 : ℝ)) = {0, 1} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, S]
      constructor
      · rintro ⟨rfl | rfl | rfl, hz⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · linarith
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, by norm_num⟩
        · exact ⟨Or.inr (Or.inl rfl), le_rfl⟩
    rw [hfilt, Finset.sum_pair (by norm_num : (0 : ℝ) ≠ 1)]
    norm_num [w]
  have hcdf2 : discreteCDF S w 2 = 1 := by
    rw [discreteCDF_apply, discreteProb_def, hsumW]
    have hfilt : S.filter (· ≤ (2 : ℝ)) = S := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, S]
      constructor
      · rintro ⟨hz, _⟩; exact hz
      · rintro (rfl | rfl | rfl) <;> exact ⟨by simp, by norm_num⟩
    rw [hfilt, hsumW]
    norm_num
  have hsuper : discreteProb S w (fun y ↦ discreteCDF S w y ≤ 1 / 2) = 1 / 6 := by
    rw [discreteProb_def, hsumW]
    have hfilt : S.filter (fun y ↦ discreteCDF S w y ≤ 1 / 2) = {0} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, S]
      constructor
      · rintro ⟨rfl | rfl | rfl, hz⟩
        · rfl
        · rw [hcdf1] at hz; norm_num at hz
        · rw [hcdf2] at hz; norm_num at hz
      · rintro rfl
        rw [hcdf0]
        exact ⟨Or.inl rfl, by norm_num⟩
    rw [hfilt, Finset.sum_singleton]
    norm_num [w]
  have hlaw : HasLaw (tieBreakPIT (discreteWeightMeasure S w hW))
      (TauCeti.Probability.uniformMeasure 0 1)
      ((discreteWeightMeasure S w hW).prod (TauCeti.Probability.uniformMeasure 0 1)) :=
    hasLaw_tieBreakPIT_uniformMeasure_of_finset S w hW
  have hpit : ((discreteWeightMeasure S w hW).prod
      (TauCeti.Probability.uniformMeasure 0 1)).real
        {p : ℝ × ℝ | tieBreakPIT (discreteWeightMeasure S w hW) p ≤ 1 / 2} = 1 / 2 := by
    have hset : {x : ℝ | x ≤ (1 / 2 : ℝ)} = Set.Iic (1 / 2) := rfl
    rw [hlaw.measureReal_eq (p := (· ≤ (1 / 2 : ℝ))) measurableSet_Iic, hset, ← cdf_eq_real,
      TauCeti.Probability.cdf_uniformMeasure zero_lt_one]
    norm_num
  refine ⟨hW, isCdf_discreteCDF S w hW, hl1, hcdf1, hsuper, by rw [hsuper]; norm_num, hlaw, hpit⟩

end Witnesses

end ProbabilityTheory
