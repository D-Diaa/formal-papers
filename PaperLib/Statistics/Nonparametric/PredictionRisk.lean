module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Population Prediction Risk, Classification Accuracy, and Ensemble Ambiguity

This module develops out-of-sample population prediction risk and classification accuracy
functionals for real-valued and discrete predictors on a measurable covariate space `X`,
together with ensemble averaging inequalities, the Krogh--Vedelsby ambiguity decomposition,
exact binary-outcome linearity for mean absolute deviation and probabilistic classification
rate, randomized binary classifier equivalence, and group risk disparities.

All results are proved under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.meanSquaredErrorRisk`, `ProbabilityTheory.meanAbsDevRisk`,
  `ProbabilityTheory.rootMeanSquaredErrorRisk`: population mean squared error, mean absolute
  deviation, and root mean squared error risk functionals, together with `_def`, nonnegativity,
  and square-root identities.
- `ProbabilityTheory.binaryClassificationRate`, `ProbabilityTheory.probClassificationRate`:
  exact discrete classification accuracy and soft probabilistic classification accuracy,
  with measure representation, `[0, 1]` bounds, binary agreement, and MAD complementarity.
- `ProbabilityTheory.groupRiskDisparity`: signed disparity of a risk functional between two
  group distributions, with reflexivity, antisymmetry, and additivity.
- `ProbabilityTheory.ensembleAveragePredictor`: equal-weight finite ensemble average of a
  family of predictors, with constant invariance, interval preservation, and measurability.
- `ProbabilityTheory.avg_sq_sub_eq_sq_sub_ensembleAverage_add_diversity`,
  `ProbabilityTheory.avg_meanSquaredErrorRisk_eq_ensembleAverage_add_diversity`,
  `ProbabilityTheory.avg_meanSquaredErrorRisk_eq_ensembleAverage_add_diversity_of_memLp`,
  `ProbabilityTheory.meanSquaredErrorRisk_ensembleAverage_le`,
  `ProbabilityTheory.meanSquaredErrorRisk_ensembleAverage_lt_of_diversity_pos`:
  pointwise and integrated Krogh--Vedelsby ambiguity decomposition and strict/nonstrict MSE
  contraction under ensemble averaging.
- `ProbabilityTheory.abs_sub_ensembleAverage_eq_avg_of_binary`,
  `ProbabilityTheory.meanAbsDevRisk_ensembleAverage_eq_avg_of_binary`:
  exact linearity of mean absolute deviation under ensemble averaging for binary outcomes.
- `ProbabilityTheory.meanAbsDevRisk_ensembleAverage_le`,
  `ProbabilityTheory.rootMeanSquaredErrorRisk_ensembleAverage_le`:
  general risk contraction for mean absolute deviation and root mean squared error.
- `ProbabilityTheory.probClassificationRate_ensembleAverage_eq_avg`,
  `ProbabilityTheory.randomizedBinaryAction`,
  `ProbabilityTheory.probClassificationRate_eq_randomized_accuracy`:
  linearity of probabilistic classification accuracy and its exact equality with the accuracy
  of a randomized threshold classifier driven by an independent `Uniform[0, 1]` threshold.
- `ProbabilityTheory.exists_binary_outcome_ensemble_mse_strict_lt`,
  `ProbabilityTheory.exists_group_risk_disparity_witness`:
  non-degenerate binary-outcome witnesses demonstrating strict ensemble MSE reduction and
  nonzero group risk disparity across MSE, MAD, and probabilistic accuracy.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

private lemma integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a t, f i x) =
        fun x ↦ f a x + ∑ i ∈ t, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a t, f i x) =
        fun x ↦ f a x + ∑ i ∈ t, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hsum, Finset.sum_insert ha,
      integral_add (hf a (Finset.mem_insert_self a t))
        (integrable_finset_sum_fun t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a t, f i x) =
        fun x ↦ f a x + ∑ i ∈ t, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

variable {X : Type*} [MeasurableSpace X]

/-! ### Out-of-Sample Prediction Risk and Classification Accuracy Functionals -/

/-- Population mean squared error risk of a real-valued predictor `η` under a joint distribution
`P` on outcome-covariate pairs `(y, x) ∈ ℝ × X`. -/
noncomputable def meanSquaredErrorRisk (P : Measure (ℝ × X)) (η : X → ℝ) : ℝ :=
  ∫ w, (w.1 - η w.2) ^ 2 ∂P

/-- Definitional unfolding of `meanSquaredErrorRisk`. -/
theorem meanSquaredErrorRisk_def (P : Measure (ℝ × X)) (η : X → ℝ) :
    meanSquaredErrorRisk P η = ∫ w, (w.1 - η w.2) ^ 2 ∂P := by
  rfl

/-- Population mean squared error risk is nonnegative. -/
theorem meanSquaredErrorRisk_nonneg (P : Measure (ℝ × X)) (η : X → ℝ) :
    0 ≤ meanSquaredErrorRisk P η :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Population mean squared error risk vanishes when `η` agrees `P`-almost everywhere with the
outcome. -/
theorem meanSquaredErrorRisk_eq_zero_of_ae_eq {P : Measure (ℝ × X)} {η : X → ℝ}
    (h : ∀ᵐ w ∂P, w.1 = η w.2) : meanSquaredErrorRisk P η = 0 := by
  rw [meanSquaredErrorRisk_def]
  have h0 : (fun w : ℝ × X ↦ (w.1 - η w.2) ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    filter_upwards [h] with w hw
    simp [hw]
  rw [integral_congr_ae h0, integral_zero]

/-- Population mean absolute deviation (MAD) risk of a real-valued predictor `η` under a joint
distribution `P` on `ℝ × X`. -/
noncomputable def meanAbsDevRisk (P : Measure (ℝ × X)) (η : X → ℝ) : ℝ :=
  ∫ w, |w.1 - η w.2| ∂P

/-- Definitional unfolding of `meanAbsDevRisk`. -/
theorem meanAbsDevRisk_def (P : Measure (ℝ × X)) (η : X → ℝ) :
    meanAbsDevRisk P η = ∫ w, |w.1 - η w.2| ∂P := by
  rfl

/-- Population mean absolute deviation risk is nonnegative. -/
theorem meanAbsDevRisk_nonneg (P : Measure (ℝ × X)) (η : X → ℝ) :
    0 ≤ meanAbsDevRisk P η :=
  integral_nonneg fun _ ↦ abs_nonneg _

/-- Population mean absolute deviation risk vanishes when `η` agrees `P`-almost everywhere with
the outcome. -/
theorem meanAbsDevRisk_eq_zero_of_ae_eq {P : Measure (ℝ × X)} {η : X → ℝ}
    (h : ∀ᵐ w ∂P, w.1 = η w.2) : meanAbsDevRisk P η = 0 := by
  rw [meanAbsDevRisk_def]
  have h0 : (fun w : ℝ × X ↦ |w.1 - η w.2|) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    filter_upwards [h] with w hw
    simp [hw]
  rw [integral_congr_ae h0, integral_zero]

/-- Population root mean squared error (RMSE) risk of a real-valued predictor `η` under `P`. -/
noncomputable def rootMeanSquaredErrorRisk (P : Measure (ℝ × X)) (η : X → ℝ) : ℝ :=
  √(meanSquaredErrorRisk P η)

/-- Definitional unfolding of `rootMeanSquaredErrorRisk`. -/
theorem rootMeanSquaredErrorRisk_def (P : Measure (ℝ × X)) (η : X → ℝ) :
    rootMeanSquaredErrorRisk P η = √(meanSquaredErrorRisk P η) := by
  rfl

/-- Population root mean squared error risk is nonnegative. -/
theorem rootMeanSquaredErrorRisk_nonneg (P : Measure (ℝ × X)) (η : X → ℝ) :
    0 ≤ rootMeanSquaredErrorRisk P η :=
  Real.sqrt_nonneg _

/-- Squaring the population RMSE recovers the population MSE. -/
@[simp]
theorem sq_rootMeanSquaredErrorRisk (P : Measure (ℝ × X)) (η : X → ℝ) :
    rootMeanSquaredErrorRisk P η ^ 2 = meanSquaredErrorRisk P η :=
  Real.sq_sqrt (meanSquaredErrorRisk_nonneg P η)

/-- Exact classification accuracy (agreement rate) of a discrete predictor `η : X → Y` under a
joint distribution `P` on `Y × X`. -/
noncomputable def binaryClassificationRate {Y : Type*} [MeasurableSpace Y] [DecidableEq Y]
    (P : Measure (Y × X)) (η : X → Y) : ℝ :=
  ∫ w, (if w.1 = η w.2 then (1 : ℝ) else 0) ∂P

/-- Definitional unfolding of `binaryClassificationRate`. -/
theorem binaryClassificationRate_def {Y : Type*} [MeasurableSpace Y] [DecidableEq Y]
    (P : Measure (Y × X)) (η : X → Y) :
    binaryClassificationRate P η = ∫ w, (if w.1 = η w.2 then (1 : ℝ) else 0) ∂P := by
  rfl

/-- Exact classification accuracy is nonnegative. -/
theorem binaryClassificationRate_nonneg {Y : Type*} [MeasurableSpace Y] [DecidableEq Y]
    (P : Measure (Y × X)) (η : X → Y) :
    0 ≤ binaryClassificationRate P η := by
  rw [binaryClassificationRate_def]
  refine integral_nonneg fun w ↦ ?_
  split_ifs <;> norm_num

/-- When the agreement set `{w | w.1 = η w.2}` is measurable, `binaryClassificationRate` equals
its real measure under `P`. -/
theorem binaryClassificationRate_eq_measureReal {Y : Type*} [MeasurableSpace Y] [DecidableEq Y]
    (P : Measure (Y × X)) (η : X → Y)
    (hS : MeasurableSet {w : Y × X | w.1 = η w.2}) :
    binaryClassificationRate P η = P.real {w : Y × X | w.1 = η w.2} := by
  rw [binaryClassificationRate_def]
  have hInd : (fun w : Y × X ↦ if w.1 = η w.2 then (1 : ℝ) else 0) =
      Set.indicator {w : Y × X | w.1 = η w.2} (1 : Y × X → ℝ) := by
    ext w
    simp [Set.indicator]
  rw [hInd, integral_indicator_one hS]

/-- Under a probability measure, exact classification accuracy is at most `1`. -/
theorem binaryClassificationRate_le_one {Y : Type*} [MeasurableSpace Y] [DecidableEq Y]
    (P : Measure (Y × X)) [IsProbabilityMeasure P] (η : X → Y) :
    binaryClassificationRate P η ≤ 1 := by
  rw [binaryClassificationRate_def]
  by_cases hInt : Integrable (fun w : Y × X ↦ if w.1 = η w.2 then (1 : ℝ) else 0) P
  · calc
      ∫ w, (if w.1 = η w.2 then (1 : ℝ) else 0) ∂P
          ≤ ∫ _ : Y × X, (1 : ℝ) ∂P := by
            refine integral_mono hInt (integrable_const (1 : ℝ)) fun w ↦ ?_
            split_ifs <;> norm_num
      _ = 1 := by simp
  · rw [integral_undef hInt]
    norm_num

/-- Probabilistic (soft) binary classification accuracy of a score predictor `η : X → ℝ` under
a joint distribution `P` on `ℝ × X`. -/
noncomputable def probClassificationRate (P : Measure (ℝ × X)) (η : X → ℝ) : ℝ :=
  ∫ w, (η w.2 * (if w.1 = 1 then (1 : ℝ) else 0) +
    (1 - η w.2) * (if w.1 = 0 then (1 : ℝ) else 0)) ∂P

/-- Definitional unfolding of `probClassificationRate`. -/
theorem probClassificationRate_def (P : Measure (ℝ × X)) (η : X → ℝ) :
    probClassificationRate P η =
      ∫ w, (η w.2 * (if w.1 = 1 then (1 : ℝ) else 0) +
        (1 - η w.2) * (if w.1 = 0 then (1 : ℝ) else 0)) ∂P := by
  rfl

/-- Probabilistic classification accuracy is nonnegative whenever `η` takes values in `[0, 1]`. -/
theorem probClassificationRate_nonneg (P : Measure (ℝ × X)) {η : X → ℝ}
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ probClassificationRate P η := by
  rw [probClassificationRate_def]
  refine integral_nonneg fun w ↦ ?_
  have ⟨h0, h1⟩ := hη w.2
  change (0 : ℝ) ≤ _
  split_ifs <;> linarith

/-- Under a probability measure, probabilistic classification accuracy is at most `1` whenever
`η` takes values in `[0, 1]`. -/
theorem probClassificationRate_le_one (P : Measure (ℝ × X)) [IsProbabilityMeasure P]
    {η : X → ℝ} (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) :
    probClassificationRate P η ≤ 1 := by
  rw [probClassificationRate_def]
  set g : ℝ × X → ℝ := fun w ↦
    η w.2 * (if w.1 = 1 then (1 : ℝ) else 0) +
      (1 - η w.2) * (if w.1 = 0 then (1 : ℝ) else 0)
  by_cases hInt : Integrable g P
  · calc
      ∫ w, g w ∂P ≤ ∫ _ : ℝ × X, (1 : ℝ) ∂P := by
        refine integral_mono hInt (integrable_const (1 : ℝ)) fun w ↦ ?_
        have ⟨h0, h1⟩ := hη w.2
        dsimp [g]
        split_ifs <;> linarith
      _ = 1 := by simp
  · rw [integral_undef hInt]
    norm_num

/-- For `{0, 1}`-valued predictors and `P`-a.e. binary outcomes, probabilistic classification
accuracy coincides with exact `binaryClassificationRate`. -/
theorem probClassificationRate_eq_binaryClassificationRate (P : Measure (ℝ × X)) {η : X → ℝ}
    (hη : ∀ x, η x = 0 ∨ η x = 1) (hY : ∀ᵐ w ∂P, w.1 = 0 ∨ w.1 = 1) :
    probClassificationRate P η = binaryClassificationRate P η := by
  rw [probClassificationRate_def, binaryClassificationRate_def]
  refine integral_congr_ae ?_
  filter_upwards [hY] with w hw
  rcases hw with h | h <;> rcases hη w.2 with h' | h' <;> simp [h, h']

/-- For `[0, 1]`-valued predictors and `P`-a.e. binary outcomes under a probability measure,
probabilistic classification accuracy equals `1` minus the mean absolute deviation risk. -/
theorem probClassificationRate_eq_one_sub_meanAbsDevRisk_of_binary
    (P : Measure (ℝ × X)) [IsProbabilityMeasure P] {η : X → ℝ}
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) (hY : ∀ᵐ w ∂P, w.1 = 0 ∨ w.1 = 1)
    (hInt : Integrable (fun w : ℝ × X ↦ |w.1 - η w.2|) P) :
    probClassificationRate P η = 1 - meanAbsDevRisk P η := by
  rw [probClassificationRate_def, meanAbsDevRisk_def]
  have hAe : (fun w : ℝ × X ↦
      η w.2 * (if w.1 = 1 then (1 : ℝ) else 0) +
        (1 - η w.2) * (if w.1 = 0 then (1 : ℝ) else 0)) =ᵐ[P]
      fun w ↦ 1 - |w.1 - η w.2| := by
    filter_upwards [hY] with w hw
    have ⟨h0, h1⟩ := hη w.2
    rcases hw with hw0 | hw1
    · rw [hw0]
      simp [abs_of_nonneg h0]
    · rw [hw1]
      simp [abs_of_nonneg (by linarith : 0 ≤ 1 - η w.2)]
  rw [integral_congr_ae hAe, integral_sub (integrable_const (1 : ℝ)) hInt]
  simp

omit [MeasurableSpace X] in
/-- Signed disparity of a population risk functional `risk` between two group distributions `Pa`
and `Pb`. -/
def groupRiskDisparity {α : Type*} [MeasurableSpace α] (Pa Pb : Measure α)
    (risk : Measure α → (X → ℝ) → ℝ) (η : X → ℝ) : ℝ :=
  risk Pa η - risk Pb η

omit [MeasurableSpace X] in
/-- Definitional unfolding of `groupRiskDisparity`. -/
theorem groupRiskDisparity_def {α : Type*} [MeasurableSpace α] (Pa Pb : Measure α)
    (risk : Measure α → (X → ℝ) → ℝ) (η : X → ℝ) :
    groupRiskDisparity Pa Pb risk η = risk Pa η - risk Pb η := by
  rfl

omit [MeasurableSpace X] in
/-- Group risk disparity vanishes when both group distributions coincide. -/
@[simp]
theorem groupRiskDisparity_self {α : Type*} [MeasurableSpace α] (P : Measure α)
    (risk : Measure α → (X → ℝ) → ℝ) (η : X → ℝ) :
    groupRiskDisparity P P risk η = 0 :=
  sub_self _

omit [MeasurableSpace X] in
/-- Swapping the two group distributions negates `groupRiskDisparity`. -/
theorem groupRiskDisparity_symm {α : Type*} [MeasurableSpace α] (Pa Pb : Measure α)
    (risk : Measure α → (X → ℝ) → ℝ) (η : X → ℝ) :
    groupRiskDisparity Pb Pa risk η = -groupRiskDisparity Pa Pb risk η := by
  rw [groupRiskDisparity_def, groupRiskDisparity_def, neg_sub]

omit [MeasurableSpace X] in
/-- Group risk disparity is additive across an intermediate group distribution. -/
theorem groupRiskDisparity_add_trans {α : Type*} [MeasurableSpace α] (Pa Pb Pc : Measure α)
    (risk : Measure α → (X → ℝ) → ℝ) (η : X → ℝ) :
    groupRiskDisparity Pa Pc risk η =
      groupRiskDisparity Pa Pb risk η + groupRiskDisparity Pb Pc risk η := by
  simp only [groupRiskDisparity_def]
  ring

omit [MeasurableSpace X] in
/-- Equal-weight ensemble average of a finite family of predictors `ηs : ι → X → ℝ`. -/
noncomputable def ensembleAveragePredictor {ι : Type*} [Fintype ι]
    (ηs : ι → X → ℝ) (x : X) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ s : ι, ηs s x

omit [MeasurableSpace X] in
/-- Unapplied definitional unfolding of `ensembleAveragePredictor`. -/
theorem ensembleAveragePredictor_def {ι : Type*} [Fintype ι] (ηs : ι → X → ℝ) :
    ensembleAveragePredictor ηs = fun x ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ s : ι, ηs s x := by
  rfl

omit [MeasurableSpace X] in
/-- Pointwise evaluation of `ensembleAveragePredictor`. -/
@[simp]
theorem ensembleAveragePredictor_apply {ι : Type*} [Fintype ι] (ηs : ι → X → ℝ) (x : X) :
    ensembleAveragePredictor ηs x = (Fintype.card ι : ℝ)⁻¹ * ∑ s : ι, ηs s x := by
  rfl

omit [MeasurableSpace X] in
/-- The ensemble average of identical copies of a single predictor `η` equals `η`. -/
@[simp]
theorem ensembleAveragePredictor_const {ι : Type*} [Fintype ι] [Nonempty ι]
    (η : X → ℝ) :
    ensembleAveragePredictor (fun _ : ι ↦ η) = η := by
  ext x
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [ensembleAveragePredictor_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ hcard]

omit [MeasurableSpace X] in
/-- If every ensemble member lies in `[a, b]` at `x`, then so does the ensemble average. -/
theorem ensembleAveragePredictor_mem_Icc {ι : Type*} [Fintype ι] [Nonempty ι]
    {ηs : ι → X → ℝ} {x : X} {a b : ℝ} (h : ∀ s, ηs s x ∈ Set.Icc a b) :
    ensembleAveragePredictor ηs x ∈ Set.Icc a b := by
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hne : (Fintype.card ι : ℝ) ≠ 0 := hpos.ne'
  rw [ensembleAveragePredictor_apply, Set.mem_Icc]
  constructor
  · have hlo : (Fintype.card ι : ℝ) * a ≤ ∑ s : ι, ηs s x := by
      calc
        (Fintype.card ι : ℝ) * a = ∑ _s : ι, a := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ s : ι, ηs s x := Finset.sum_le_sum fun s _ ↦ (h s).1
    have := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hpos.le)
    simpa [inv_mul_cancel_left₀ hne] using this
  · have hhi : ∑ s : ι, ηs s x ≤ (Fintype.card ι : ℝ) * b := by
      calc
        ∑ s : ι, ηs s x ≤ ∑ _s : ι, b := Finset.sum_le_sum fun s _ ↦ (h s).2
        _ = (Fintype.card ι : ℝ) * b := by simp [Finset.sum_const, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hpos.le)
    simpa [inv_mul_cancel_left₀ hne] using this

/-- The ensemble average of measurable predictors is measurable. -/
theorem measurable_ensembleAveragePredictor {ι : Type*} [Fintype ι]
    {ηs : ι → X → ℝ} (h : ∀ s, Measurable (ηs s)) :
    Measurable (ensembleAveragePredictor ηs) := by
  rw [ensembleAveragePredictor_def]
  exact (Finset.measurable_sum Finset.univ fun s _ ↦ h s).const_mul _

/-! ### Ambiguity Decomposition (Krogh--Vedelsby) for Ensemble MSE -/

omit [MeasurableSpace X] in
/-- Pointwise Krogh--Vedelsby ambiguity decomposition: the average squared error of a finite
nonempty ensemble equals the squared error of the ensemble average plus the average squared
deviation (ambiguity / diversity) of ensemble members from the ensemble average. -/
theorem avg_sq_sub_eq_sq_sub_ensembleAverage_add_diversity {ι : Type*} [Fintype ι] [Nonempty ι]
    (y : ℝ) (ηs : ι → X → ℝ) (x : X) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ s : ι, (y - ηs s x) ^ 2 =
      (y - ensembleAveragePredictor ηs x) ^ 2 +
        (Fintype.card ι : ℝ)⁻¹ * ∑ s : ι, (ηs s x - ensembleAveragePredictor ηs x) ^ 2 := by
  set m : ℝ := ensembleAveragePredictor ηs x
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum_eq : ∑ s : ι, ηs s x = (Fintype.card ι : ℝ) * m := by
    rw [show m = (Fintype.card ι : ℝ)⁻¹ * ∑ s : ι, ηs s x from ensembleAveragePredictor_apply ηs x,
      mul_inv_cancel_left₀ hcard]
  have hcross : ∑ s : ι, (ηs s x - m) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      sub_self]
  have hexpand : ∑ s : ι, (y - ηs s x) ^ 2 =
      (Fintype.card ι : ℝ) * (y - m) ^ 2 + ∑ s : ι, (ηs s x - m) ^ 2 := by
    have hterm : ∀ s : ι, (y - ηs s x) ^ 2 =
        (y - m) ^ 2 - 2 * (y - m) * (ηs s x - m) + (ηs s x - m) ^ 2 := fun s ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcross,
      mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hexpand, mul_add, inv_mul_cancel_left₀ hcard]

/-- Integrated Krogh--Vedelsby ambiguity decomposition for population MSE risk. -/
theorem avg_meanSquaredErrorRisk_eq_ensembleAverage_add_diversity
    {ι : Type*} [Fintype ι] [Nonempty ι] (P : Measure (ℝ × X)) (ηs : ι → X → ℝ)
    (hMSE : ∀ s, Integrable (fun w : ℝ × X ↦ (w.1 - ηs s w.2) ^ 2) P)
    (hDiv : ∀ s, Integrable (fun w : ℝ × X ↦
      (ηs s w.2 - ensembleAveragePredictor ηs w.2) ^ 2) P) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ s : ι, meanSquaredErrorRisk P (ηs s) =
      meanSquaredErrorRisk P (ensembleAveragePredictor ηs) +
        (Fintype.card ι : ℝ)⁻¹ * ∑ s : ι,
          ∫ w, (ηs s w.2 - ensembleAveragePredictor ηs w.2) ^ 2 ∂P := by
  have hLHS_int : Integrable (fun w : ℝ × X ↦
      (Fintype.card ι : ℝ)⁻¹ * ∑ s : ι, (w.1 - ηs s w.2) ^ 2) P :=
    (integrable_finset_sum_fun Finset.univ fun s _ ↦ hMSE s).const_mul _
  have hDiv_int : Integrable (fun w : ℝ × X ↦
      (Fintype.card ι : ℝ)⁻¹ * ∑ s : ι,
        (ηs s w.2 - ensembleAveragePredictor ηs w.2) ^ 2) P :=
    (integrable_finset_sum_fun Finset.univ fun s _ ↦ hDiv s).const_mul _
  have hEns_eq : (fun w : ℝ × X ↦ (w.1 - ensembleAveragePredictor ηs w.2) ^ 2) =
      fun w ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ s : ι, (w.1 - ηs s w.2) ^ 2 -
        (Fintype.card ι : ℝ)⁻¹ * ∑ s : ι,
          (ηs s w.2 - ensembleAveragePredictor ηs w.2) ^ 2 := by
    ext w
    linarith [avg_sq_sub_eq_sq_sub_ensembleAverage_add_diversity w.1 ηs w.2]
  have hEns_int : Integrable (fun w : ℝ × X ↦ (w.1 - ensembleAveragePredictor ηs w.2) ^ 2) P := by
    rw [hEns_eq]
    exact hLHS_int.sub hDiv_int
  have hpt : (fun w : ℝ × X ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ s : ι, (w.1 - ηs s w.2) ^ 2) =
      fun w ↦ (w.1 - ensembleAveragePredictor ηs w.2) ^ 2 +
        (Fintype.card ι : ℝ)⁻¹ * ∑ s : ι,
          (ηs s w.2 - ensembleAveragePredictor ηs w.2) ^ 2 := by
    ext w
    exact avg_sq_sub_eq_sq_sub_ensembleAverage_add_diversity w.1 ηs w.2
  simp_rw [meanSquaredErrorRisk_def]
  rw [← integral_finset_sum_fun Finset.univ (fun s _ ↦ hMSE s), ← integral_const_mul,
    ← integral_finset_sum_fun Finset.univ (fun s _ ↦ hDiv s), ← integral_const_mul,
    ← integral_add hEns_int hDiv_int]
  exact congrArg (fun f ↦ ∫ w, f w ∂P) hpt

private lemma memLp_sub_ensembleAverage_of_memLp {ι : Type*} [Fintype ι] [Nonempty ι]
    {P : Measure (ℝ × X)} {ηs : ι → X → ℝ}
    (hMem : ∀ s, MemLp (fun w : ℝ × X ↦ w.1 - ηs s w.2) 2 P) :
    MemLp (fun w : ℝ × X ↦ w.1 - ensembleAveragePredictor ηs w.2) 2 P := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hEq : (fun w : ℝ × X ↦ w.1 - ensembleAveragePredictor ηs w.2) =
      fun w ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ s : ι, (w.1 - ηs s w.2) := by
    ext w
    rw [smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_sub, inv_mul_cancel_left₀ hcard, ensembleAveragePredictor_apply]
  rw [hEq]
  exact (memLp_finset_sum_fun Finset.univ fun s _ ↦ hMem s).const_smul
    ((Fintype.card ι : ℝ)⁻¹)

/-- Integrated Krogh--Vedelsby ambiguity decomposition stated under `MemLp · 2 P` residual
hypotheses. -/
theorem avg_meanSquaredErrorRisk_eq_ensembleAverage_add_diversity_of_memLp
    {ι : Type*} [Fintype ι] [Nonempty ι] (P : Measure (ℝ × X)) (ηs : ι → X → ℝ)
    (hMem : ∀ s, MemLp (fun w : ℝ × X ↦ w.1 - ηs s w.2) 2 P) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ s : ι, meanSquaredErrorRisk P (ηs s) =
      meanSquaredErrorRisk P (ensembleAveragePredictor ηs) +
        (Fintype.card ι : ℝ)⁻¹ * ∑ s : ι,
          ∫ w, (ηs s w.2 - ensembleAveragePredictor ηs w.2) ^ 2 ∂P := by
  have hEns := memLp_sub_ensembleAverage_of_memLp hMem
  refine avg_meanSquaredErrorRisk_eq_ensembleAverage_add_diversity P ηs
    (fun s ↦ (hMem s).integrable_sq) (fun s ↦ ?_)
  have hEq : (fun w : ℝ × X ↦ ηs s w.2 - ensembleAveragePredictor ηs w.2) =
      fun w ↦ (w.1 - ensembleAveragePredictor ηs w.2) - (w.1 - ηs s w.2) := by
    ext w
    ring
  have hDiff : MemLp (fun w : ℝ × X ↦ ηs s w.2 - ensembleAveragePredictor ηs w.2) 2 P := by
    rw [hEq]
    exact hEns.sub (hMem s)
  exact hDiff.integrable_sq

/-- Ensemble averaging never increases population MSE risk relative to the average MSE risk of
the ensemble members. -/
theorem meanSquaredErrorRisk_ensembleAverage_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Measure (ℝ × X)) (ηs : ι → X → ℝ)
    (hMSE : ∀ s, Integrable (fun w : ℝ × X ↦ (w.1 - ηs s w.2) ^ 2) P) :
    meanSquaredErrorRisk P (ensembleAveragePredictor ηs) ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ s : ι, meanSquaredErrorRisk P (ηs s) := by
  by_cases hEns : Integrable (fun w : ℝ × X ↦ (w.1 - ensembleAveragePredictor ηs w.2) ^ 2) P
  · have hAvg_int : Integrable (fun w : ℝ × X ↦
        (Fintype.card ι : ℝ)⁻¹ * ∑ s : ι, (w.1 - ηs s w.2) ^ 2) P :=
      (integrable_finset_sum_fun Finset.univ fun s _ ↦ hMSE s).const_mul _
    simp_rw [meanSquaredErrorRisk_def]
    rw [← integral_finset_sum_fun Finset.univ (fun s _ ↦ hMSE s), ← integral_const_mul]
    refine integral_mono hEns hAvg_int fun w ↦ ?_
    have hdiv_nonneg :
        0 ≤ (Fintype.card ι : ℝ)⁻¹ *
          ∑ s : ι, (ηs s w.2 - ensembleAveragePredictor ηs w.2) ^ 2 :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith [avg_sq_sub_eq_sq_sub_ensembleAverage_add_diversity w.1 ηs w.2]
  · rw [meanSquaredErrorRisk_def, integral_undef hEns]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun s _ ↦ meanSquaredErrorRisk_nonneg P (ηs s))

/-- Ensemble averaging strictly reduces population MSE risk whenever the integrated ensemble
diversity is strictly positive. -/
theorem meanSquaredErrorRisk_ensembleAverage_lt_of_diversity_pos
    {ι : Type*} [Fintype ι] [Nonempty ι] (P : Measure (ℝ × X)) (ηs : ι → X → ℝ)
    (hMSE : ∀ s, Integrable (fun w : ℝ × X ↦ (w.1 - ηs s w.2) ^ 2) P)
    (hDiv : ∀ s, Integrable (fun w : ℝ × X ↦
      (ηs s w.2 - ensembleAveragePredictor ηs w.2) ^ 2) P)
    (hPos : 0 < ∑ s : ι, ∫ w, (ηs s w.2 - ensembleAveragePredictor ηs w.2) ^ 2 ∂P) :
    meanSquaredErrorRisk P (ensembleAveragePredictor ηs) <
      (Fintype.card ι : ℝ)⁻¹ * ∑ s : ι, meanSquaredErrorRisk P (ηs s) := by
  have hEq := avg_meanSquaredErrorRisk_eq_ensembleAverage_add_diversity P ηs hMSE hDiv
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hterm_pos : 0 < (Fintype.card ι : ℝ)⁻¹ *
      ∑ s : ι, ∫ w, (ηs s w.2 - ensembleAveragePredictor ηs w.2) ^ 2 ∂P :=
    mul_pos hcard_pos hPos
  linarith

/-! ### Exact Binary-Outcome MAD Linearity -/

omit [MeasurableSpace X] in
/-- For a binary outcome `y ∈ {0, 1}` and `[0, 1]`-valued ensemble predictions, the absolute
deviation of the ensemble average equals the exact average of the individual absolute
deviations. -/
theorem abs_sub_ensembleAverage_eq_avg_of_binary {ι : Type*} [Fintype ι] [Nonempty ι]
    {y : ℝ} {ηs : ι → X → ℝ} {x : X}
    (hy : y = 0 ∨ y = 1) (hη : ∀ s, ηs s x ∈ Set.Icc (0 : ℝ) 1) :
    |y - ensembleAveragePredictor ηs x| =
      (Fintype.card ι : ℝ)⁻¹ * ∑ s : ι, |y - ηs s x| := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm := ensembleAveragePredictor_mem_Icc hη
  rcases hy with rfl | rfl
  · have hL : |0 - ensembleAveragePredictor ηs x| = ensembleAveragePredictor ηs x := by
      rw [zero_sub, abs_neg, abs_of_nonneg hm.1]
    have hR : ∀ s : ι, |0 - ηs s x| = ηs s x := fun s ↦ by
      rw [zero_sub, abs_neg, abs_of_nonneg (hη s).1]
    simp_rw [hL, hR, ensembleAveragePredictor_apply]
  · have hL : |1 - ensembleAveragePredictor ηs x| = 1 - ensembleAveragePredictor ηs x :=
      abs_of_nonneg (sub_nonneg.mpr hm.2)
    have hR : ∀ s : ι, |1 - ηs s x| = 1 - ηs s x := fun s ↦
      abs_of_nonneg (sub_nonneg.mpr (hη s).2)
    simp_rw [hL, hR, ensembleAveragePredictor_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ hcard]

/-- Under `P`-a.e. binary outcomes and `[0, 1]`-valued predictors, population MAD risk is
exactly linear under ensemble averaging. -/
theorem meanAbsDevRisk_ensembleAverage_eq_avg_of_binary {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Measure (ℝ × X)) (ηs : ι → X → ℝ)
    (hY : ∀ᵐ w ∂P, w.1 = 0 ∨ w.1 = 1) (hη : ∀ s x, ηs s x ∈ Set.Icc (0 : ℝ) 1)
    (hInt : ∀ s, Integrable (fun w : ℝ × X ↦ |w.1 - ηs s w.2|) P) :
    meanAbsDevRisk P (ensembleAveragePredictor ηs) =
      (Fintype.card ι : ℝ)⁻¹ * ∑ s : ι, meanAbsDevRisk P (ηs s) := by
  simp_rw [meanAbsDevRisk_def]
  have hAe : (fun w : ℝ × X ↦ |w.1 - ensembleAveragePredictor ηs w.2|) =ᵐ[P]
      fun w ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ s : ι, |w.1 - ηs s w.2| := by
    filter_upwards [hY] with w hw
    exact abs_sub_ensembleAverage_eq_avg_of_binary hw (fun s ↦ hη s w.2)
  rw [integral_congr_ae hAe, integral_const_mul,
    integral_finset_sum_fun Finset.univ (fun s _ ↦ hInt s)]

/-! ### General Risk Contraction for MAD and RMSE -/

/-- Population MAD risk never increases under ensemble averaging for arbitrary real outcomes. -/
theorem meanAbsDevRisk_ensembleAverage_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Measure (ℝ × X)) (ηs : ι → X → ℝ)
    (hInt : ∀ s, Integrable (fun w : ℝ × X ↦ |w.1 - ηs s w.2|) P) :
    meanAbsDevRisk P (ensembleAveragePredictor ηs) ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ s : ι, meanAbsDevRisk P (ηs s) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases hEns : Integrable (fun w : ℝ × X ↦ |w.1 - ensembleAveragePredictor ηs w.2|) P
  · have hAvg_int : Integrable (fun w : ℝ × X ↦
        (Fintype.card ι : ℝ)⁻¹ * ∑ s : ι, |w.1 - ηs s w.2|) P :=
      (integrable_finset_sum_fun Finset.univ fun s _ ↦ hInt s).const_mul _
    simp_rw [meanAbsDevRisk_def]
    rw [← integral_finset_sum_fun Finset.univ (fun s _ ↦ hInt s), ← integral_const_mul]
    refine integral_mono hEns hAvg_int fun w ↦ ?_
    have hdiff : w.1 - ensembleAveragePredictor ηs w.2 =
        (Fintype.card ι : ℝ)⁻¹ * ∑ s : ι, (w.1 - ηs s w.2) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub,
        inv_mul_cancel_left₀ hcard, ensembleAveragePredictor_apply]
    rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  · rw [meanAbsDevRisk_def, integral_undef hEns]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun s _ ↦ meanAbsDevRisk_nonneg P (ηs s))

private lemma integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ w, f w * g w ∂μ ≤ √(∫ w, f w ^ 2 ∂μ) * √(∫ w, g w ^ 2 ∂μ) := by
  have hf2 : Integrable (fun w ↦ f w ^ 2) μ := hf.integrable_sq
  have hg2 : Integrable (fun w ↦ g w ^ 2) μ := hg.integrable_sq
  have hfg : Integrable (fun w ↦ f w * g w) μ := hf.integrable_mul hg
  set A : ℝ := ∫ w, f w ^ 2 ∂μ
  set B : ℝ := ∫ w, g w ^ 2 ∂μ
  set C : ℝ := ∫ w, f w * g w ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := by
    intro t
    have hnn : 0 ≤ ∫ w, (t * f w - g w) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun w ↦ (t * f w - g w) ^ 2) =
        fun w ↦ (t ^ 2 * f w ^ 2 - (2 * t) * (f w * g w)) + g w ^ 2 := by
      ext w
      ring
    have hsub_int : Integrable (fun w ↦ t ^ 2 * f w ^ 2 - (2 * t) * (f w * g w)) μ :=
      (hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))
    have heq : ∫ w, (t * f w - g w) ^ 2 ∂μ = t ^ 2 * A - 2 * t * C + B := by
      rw [hexp, integral_add hsub_int hg2,
        integral_sub (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
        integral_const_mul, integral_const_mul]
    linarith
  have hC2 : C ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · have hC0 : C = 0 := by
        by_contra hne
        have h := hquad ((B + 1) / (2 * C))
        rw [hA0, mul_zero, zero_sub] at h
        have hcancel : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [hne]
        linarith
      simp [hA0, hC0]
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have h := hquad (C / A)
      have hsimpl : (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A := by
        field_simp [hA0]
        ring
      rw [hsimpl] at h
      have hdiv : C ^ 2 / A ≤ B := sub_nonneg.mp h
      linarith [(div_le_iff₀ hApos).mp hdiv]
  have hprod : 0 ≤ √A * √B := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq : C ^ 2 ≤ (√A * √B) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
    exact hC2
  nlinarith [sq_nonneg (C - √A * √B)]

/-- Population RMSE risk satisfies Minkowski contraction under ensemble averaging for square-
integrable residuals. -/
theorem rootMeanSquaredErrorRisk_ensembleAverage_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Measure (ℝ × X)) (ηs : ι → X → ℝ)
    (hMem : ∀ s, MemLp (fun w : ℝ × X ↦ w.1 - ηs s w.2) 2 P) :
    rootMeanSquaredErrorRisk P (ensembleAveragePredictor ηs) ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ s : ι, rootMeanSquaredErrorRisk P (ηs s) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hR_nonneg : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ s : ι, rootMeanSquaredErrorRisk P (ηs s) :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun s _ ↦ rootMeanSquaredErrorRisk_nonneg P (ηs s))
  rw [rootMeanSquaredErrorRisk_def, Real.sqrt_le_iff]
  refine ⟨hR_nonneg, ?_⟩
  set f : ι → ℝ × X → ℝ := fun s w ↦ w.1 - ηs s w.2
  have hdiff : ∀ w : ℝ × X,
      (w.1 - ensembleAveragePredictor ηs w.2) ^ 2 =
        (Fintype.card ι : ℝ)⁻¹ ^ 2 * ∑ s : ι, ∑ t : ι, f s w * f t w := by
    intro w
    have h1 : w.1 - ensembleAveragePredictor ηs w.2 =
        (Fintype.card ι : ℝ)⁻¹ * ∑ s : ι, f s w := by
      dsimp only [f]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub,
        inv_mul_cancel_left₀ hcard, ensembleAveragePredictor_apply]
    rw [h1, mul_pow, sq (∑ s : ι, f s w), Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
  have hmul_int : ∀ s t : ι, Integrable (fun w ↦ f s w * f t w) P := fun s t ↦
    (hMem s).integrable_mul (hMem t)
  calc
    meanSquaredErrorRisk P (ensembleAveragePredictor ηs)
        = ∫ w, (Fintype.card ι : ℝ)⁻¹ ^ 2 * ∑ s : ι, ∑ t : ι, f s w * f t w ∂P := by
          rw [meanSquaredErrorRisk_def]
          exact congrArg (fun g ↦ ∫ w, g w ∂P) (funext hdiff)
    _ = (Fintype.card ι : ℝ)⁻¹ ^ 2 * ∑ s : ι, ∑ t : ι, ∫ w, f s w * f t w ∂P := by
          rw [integral_const_mul,
            integral_finset_sum_fun Finset.univ (fun s _ ↦
              integrable_finset_sum_fun Finset.univ fun t _ ↦ hmul_int s t)]
          congr 1
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          exact integral_finset_sum_fun Finset.univ fun t _ ↦ hmul_int s t
    _ ≤ (Fintype.card ι : ℝ)⁻¹ ^ 2 *
          ∑ s : ι, ∑ t : ι,
            rootMeanSquaredErrorRisk P (ηs s) * rootMeanSquaredErrorRisk P (ηs t) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
          simpa [f, rootMeanSquaredErrorRisk_def, meanSquaredErrorRisk_def] using
            integral_mul_le_sqrt_mul_sqrt (hMem s) (hMem t)
    _ = ((Fintype.card ι : ℝ)⁻¹ * ∑ s : ι, rootMeanSquaredErrorRisk P (ηs s)) ^ 2 := by
          rw [mul_pow, sq (∑ s : ι, rootMeanSquaredErrorRisk P (ηs s)), Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.mul_sum]

/-! ### Probabilistic Classification Rate Linearity and Randomized Classifier Equivalence -/

/-- Probabilistic classification accuracy is exactly linear under ensemble averaging. -/
theorem probClassificationRate_ensembleAverage_eq_avg {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Measure (ℝ × X)) (ηs : ι → X → ℝ)
    (hInt : ∀ s, Integrable (fun w : ℝ × X ↦
      ηs s w.2 * (if w.1 = 1 then (1 : ℝ) else 0) +
        (1 - ηs s w.2) * (if w.1 = 0 then (1 : ℝ) else 0)) P) :
    probClassificationRate P (ensembleAveragePredictor ηs) =
      (Fintype.card ι : ℝ)⁻¹ * ∑ s : ι, probClassificationRate P (ηs s) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [probClassificationRate_def]
  have hpt : (fun w : ℝ × X ↦
      ensembleAveragePredictor ηs w.2 * (if w.1 = 1 then (1 : ℝ) else 0) +
        (1 - ensembleAveragePredictor ηs w.2) * (if w.1 = 0 then (1 : ℝ) else 0)) =
      fun w ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ s : ι,
        (ηs s w.2 * (if w.1 = 1 then (1 : ℝ) else 0) +
          (1 - ηs s w.2) * (if w.1 = 0 then (1 : ℝ) else 0)) := by
    ext w
    rw [ensembleAveragePredictor_apply, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, mul_add]
    congr 1
    · ring
    · rw [← mul_assoc, mul_sub, inv_mul_cancel₀ hcard]
  rw [hpt, integral_const_mul, integral_finset_sum_fun Finset.univ (fun s _ ↦ hInt s)]

omit [MeasurableSpace X] in
/-- Randomized binary classifier action with score `η` and uniform threshold draw `u`:
predicts `1` if `u ≤ η x` and `0` otherwise. -/
noncomputable def randomizedBinaryAction (η : X → ℝ) (x : X) (u : ℝ) : ℝ :=
  if u ≤ η x then 1 else 0

omit [MeasurableSpace X] in
/-- Unapplied definitional unfolding of `randomizedBinaryAction`. -/
theorem randomizedBinaryAction_def (η : X → ℝ) :
    randomizedBinaryAction η = fun x u ↦ if u ≤ η x then (1 : ℝ) else 0 := by
  rfl

omit [MeasurableSpace X] in
/-- Pointwise evaluation of `randomizedBinaryAction`. -/
@[simp]
theorem randomizedBinaryAction_apply (η : X → ℝ) (x : X) (u : ℝ) :
    randomizedBinaryAction η x u = if u ≤ η x then 1 else 0 := by
  rfl

/-- For a measurable `[0, 1]`-valued score predictor `η` and `P`-a.e. binary outcomes, the
probabilistic classification accuracy `probClassificationRate P η` equals the joint accuracy of
the randomized binary classifier driven by an independent `Uniform[0, 1]` threshold. -/
theorem probClassificationRate_eq_randomized_accuracy
    (P : Measure (ℝ × X)) [IsProbabilityMeasure P] {η : X → ℝ}
    (hMeas : Measurable η) (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hY : ∀ᵐ w ∂P, w.1 = 0 ∨ w.1 = 1) :
    (P.prod (volume.restrict (Set.Icc (0 : ℝ) 1))).real
        {p | randomizedBinaryAction η p.1.2 p.2 = p.1.1} =
      probClassificationRate P η := by
  set U : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hU_univ : U Set.univ = 1 := by
    simp [U, Real.volume_Icc]
  have : IsProbabilityMeasure U := ⟨hU_univ⟩
  set S : Set ((ℝ × X) × ℝ) := {p | randomizedBinaryAction η p.1.2 p.2 = p.1.1}
  have hMeas_act : Measurable (fun p : (ℝ × X) × ℝ ↦ randomizedBinaryAction η p.1.2 p.2) := by
    have hSet : MeasurableSet {p : (ℝ × X) × ℝ | p.2 ≤ η p.1.2} :=
      measurableSet_le measurable_snd (hMeas.comp (measurable_snd.comp measurable_fst))
    exact Measurable.ite hSet measurable_const measurable_const
  have hS : MeasurableSet S :=
    measurableSet_eq_fun hMeas_act (measurable_fst.comp measurable_fst)
  set g : ℝ × X → ℝ := fun w ↦
    η w.2 * (if w.1 = 1 then (1 : ℝ) else 0) +
      (1 - η w.2) * (if w.1 = 0 then (1 : ℝ) else 0)
  have hFiber : (fun w : ℝ × X ↦ U (Prod.mk w ⁻¹' S)) =ᵐ[P] fun w ↦ ENNReal.ofReal (g w) := by
    filter_upwards [hY] with w hw
    have ⟨h0, h1⟩ := hη w.2
    rcases hw with hw0 | hw1
    · have hpre : Prod.mk w ⁻¹' S = Set.Ioi (η w.2) := by
        ext u
        simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, randomizedBinaryAction_apply, hw0,
          Set.mem_Ioi]
        split_ifs with h
        · constructor
          · intro h10
            norm_num at h10
          · intro hgt
            exact absurd h (not_le.mpr hgt)
        · exact ⟨fun _ ↦ not_le.mp h, fun _ ↦ rfl⟩
      have hinter : Set.Ioi (η w.2) ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc (η w.2) 1 := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
        constructor
        · rintro ⟨hu1, _, hu2⟩
          exact ⟨hu1, hu2⟩
        · rintro ⟨hu1, hu2⟩
          exact ⟨hu1, le_trans h0 hu1.le, hu2⟩
      rw [hpre, Measure.restrict_apply measurableSet_Ioi, hinter, Real.volume_Ioc]
      simp [g, hw0]
    · have hpre : Prod.mk w ⁻¹' S = Set.Iic (η w.2) := by
        ext u
        simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, randomizedBinaryAction_apply, hw1,
          Set.mem_Iic]
        split_ifs with h
        · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
        · constructor
          · intro h01
            norm_num at h01
          · intro hle
            exact absurd hle h
      have hinter : Set.Iic (η w.2) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 (η w.2) := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        constructor
        · rintro ⟨hu1, hu0, _⟩
          exact ⟨hu0, hu1⟩
        · rintro ⟨hu0, hu1⟩
          exact ⟨hu1, hu0, le_trans hu1 h1⟩
      rw [hpre, Measure.restrict_apply measurableSet_Iic, hinter, Real.volume_Icc, sub_zero]
      simp [g, hw1]
  have hMeas_g : Measurable g := by
    have h1 : Measurable (fun w : ℝ × X ↦ if w.1 = 1 then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
        measurable_const measurable_const
    have h0 : Measurable (fun w : ℝ × X ↦ if w.1 = 0 then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
        measurable_const measurable_const
    exact ((hMeas.comp measurable_snd).mul h1).add
      ((measurable_const.sub (hMeas.comp measurable_snd)).mul h0)
  have hg_nonneg : ∀ w, 0 ≤ g w := fun w ↦ by
    have ⟨h0, h1⟩ := hη w.2
    dsimp [g]
    split_ifs <;> linarith
  have hg_le : ∀ w, g w ≤ 1 := fun w ↦ by
    have ⟨h0, h1⟩ := hη w.2
    dsimp [g]
    split_ifs <;> linarith
  have hg_int : Integrable g P :=
    Integrable.of_bound hMeas_g.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun w ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg w)]
        exact hg_le w)
  rw [Measure.real_def, Measure.prod_apply hS, lintegral_congr_ae hFiber,
    ← ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall hg_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg hg_nonneg), probClassificationRate_def]

/-! ### Non-Degenerate Intended-Domain Witnesses -/

private lemma integral_bernoulli_mix (p q : ℝ≥0∞) (hp : p ≠ ∞) (hq : q ≠ ∞)
    (f : ℝ × ℝ → ℝ) :
    ∫ w, f w ∂(p • Measure.dirac ((1 : ℝ), (0 : ℝ)) + q • Measure.dirac ((0 : ℝ), (0 : ℝ))) =
      p.toReal * f (1, 0) + q.toReal * f (0, 0) := by
  have : IsFiniteMeasure (p • Measure.dirac ((1 : ℝ), (0 : ℝ))) :=
    ⟨by simpa using hp.lt_top⟩
  have : IsFiniteMeasure (q • Measure.dirac ((0 : ℝ), (0 : ℝ))) :=
    ⟨by simpa using hq.lt_top⟩
  have hf1 : Integrable f (p • Measure.dirac ((1 : ℝ), (0 : ℝ))) :=
    (integrable_dirac (by simp)).smul_measure hp
  have hf0 : Integrable f (q • Measure.dirac ((0 : ℝ), (0 : ℝ))) :=
    (integrable_dirac (by simp)).smul_measure hq
  rw [integral_add_measure hf1 hf0, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]

/-- Explicit binary-outcome witness showing strict MSE reduction under ensemble averaging:
for the uniform probability measure on `{(0, 0), (1, 0)}` and the two constant binary predictors
`η₀ ≡ 0` and `η₁ ≡ 1`, the ensemble average has MSE `1 / 4`, strictly less than the average
individual MSE `1 / 2`. -/
theorem exists_binary_outcome_ensemble_mse_strict_lt :
    ∃ (P : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure P) (ηs : Fin 2 → ℝ → ℝ),
      (∀ᵐ w ∂P, w.1 = 0 ∨ w.1 = 1) ∧
      (∀ s x, ηs s x = 0 ∨ ηs s x = 1) ∧
      meanSquaredErrorRisk P (ensembleAveragePredictor ηs) = 1 / 4 ∧
      ((Fintype.card (Fin 2) : ℝ)⁻¹ * ∑ s : Fin 2, meanSquaredErrorRisk P (ηs s)) = 1 / 2 ∧
      meanSquaredErrorRisk P (ensembleAveragePredictor ηs) <
        (Fintype.card (Fin 2) : ℝ)⁻¹ * ∑ s : Fin 2, meanSquaredErrorRisk P (ηs s) := by
  set p : ℝ≥0∞ := ENNReal.ofReal (1 / 2)
  set P : Measure (ℝ × ℝ) :=
    p • Measure.dirac ((1 : ℝ), (0 : ℝ)) + p • Measure.dirac ((0 : ℝ), (0 : ℝ))
  have hp_ne : p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_toReal : p.toReal = 1 / 2 := ENNReal.toReal_ofReal (by norm_num)
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, p]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  set ηs : Fin 2 → ℝ → ℝ := fun s _ ↦ if s = 0 then (0 : ℝ) else 1
  have hY : ∀ᵐ w ∂P, w.1 = 0 ∨ w.1 = 1 := by
    rw [ae_iff]
    simp [P]
  have hη : ∀ s x, ηs s x = 0 ∨ ηs s x = 1 := fun s x ↦ by
    fin_cases s <;> simp [ηs]
  have hEns_val : ∀ x, ensembleAveragePredictor ηs x = 1 / 2 := fun x ↦ by
    rw [ensembleAveragePredictor_apply, Fin.sum_univ_two]
    norm_num [ηs]
  have hEns_mse : meanSquaredErrorRisk P (ensembleAveragePredictor ηs) = 1 / 4 := by
    rw [meanSquaredErrorRisk_def, integral_bernoulli_mix p p hp_ne hp_ne, hp_toReal,
      hEns_val 0]
    norm_num
  have h0_mse : meanSquaredErrorRisk P (ηs 0) = 1 / 2 := by
    rw [meanSquaredErrorRisk_def, integral_bernoulli_mix p p hp_ne hp_ne, hp_toReal]
    norm_num [ηs]
  have h1_mse : meanSquaredErrorRisk P (ηs 1) = 1 / 2 := by
    rw [meanSquaredErrorRisk_def, integral_bernoulli_mix p p hp_ne hp_ne, hp_toReal]
    norm_num [ηs]
  have hAvg_mse :
      (Fintype.card (Fin 2) : ℝ)⁻¹ * ∑ s : Fin 2, meanSquaredErrorRisk P (ηs s) = 1 / 2 := by
    rw [Fin.sum_univ_two, h0_mse, h1_mse]
    norm_num
  refine ⟨P, hP_prob, ηs, hY, hη, hEns_mse, hAvg_mse, ?_⟩
  linarith

/-- Explicit non-degenerate binary-outcome witness showing simultaneous nonzero group risk
disparities for MSE, MAD, and probabilistic classification accuracy between two distinct
Bernoulli group distributions. -/
theorem exists_group_risk_disparity_witness :
    ∃ (Pa Pb : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure Pa) (_ : IsProbabilityMeasure Pb)
      (η : ℝ → ℝ),
      Measurable η ∧
      (∀ x, η x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᵐ w ∂Pa, w.1 = 0 ∨ w.1 = 1) ∧
      (∀ᵐ w ∂Pb, w.1 = 0 ∨ w.1 = 1) ∧
      groupRiskDisparity Pa Pb meanSquaredErrorRisk η = 1 / 4 ∧
      groupRiskDisparity Pa Pb meanAbsDevRisk η = 1 / 4 ∧
      groupRiskDisparity Pa Pb probClassificationRate η = -(1 / 4) ∧
      groupRiskDisparity Pa Pb meanSquaredErrorRisk η ≠ 0 := by
  set p : ℝ≥0∞ := ENNReal.ofReal (3 / 4)
  set q : ℝ≥0∞ := ENNReal.ofReal (1 / 4)
  set Pa : Measure (ℝ × ℝ) :=
    p • Measure.dirac ((1 : ℝ), (0 : ℝ)) + q • Measure.dirac ((0 : ℝ), (0 : ℝ))
  set Pb : Measure (ℝ × ℝ) :=
    q • Measure.dirac ((1 : ℝ), (0 : ℝ)) + p • Measure.dirac ((0 : ℝ), (0 : ℝ))
  have hp_ne : p ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_ne : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_r : p.toReal = 3 / 4 := ENNReal.toReal_ofReal (by norm_num)
  have hq_r : q.toReal = 1 / 4 := ENNReal.toReal_ofReal (by norm_num)
  have hPa : IsProbabilityMeasure Pa := by
    refine ⟨?_⟩
    simp only [Pa, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, p, q]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hPb : IsProbabilityMeasure Pb := by
    refine ⟨?_⟩
    simp only [Pb, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, p, q]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  set η : ℝ → ℝ := fun _ ↦ 1 / 4
  have hPa_ae : ∀ᵐ w ∂Pa, w.1 = 0 ∨ w.1 = 1 := by
    rw [ae_iff]
    simp [Pa]
  have hPb_ae : ∀ᵐ w ∂Pb, w.1 = 0 ∨ w.1 = 1 := by
    rw [ae_iff]
    simp [Pb]
  have hMSE : groupRiskDisparity Pa Pb meanSquaredErrorRisk η = 1 / 4 := by
    rw [groupRiskDisparity_def, meanSquaredErrorRisk_def, meanSquaredErrorRisk_def,
      integral_bernoulli_mix p q hp_ne hq_ne, integral_bernoulli_mix q p hq_ne hp_ne, hp_r, hq_r]
    norm_num [η]
  have hMAD : groupRiskDisparity Pa Pb meanAbsDevRisk η = 1 / 4 := by
    rw [groupRiskDisparity_def, meanAbsDevRisk_def, meanAbsDevRisk_def,
      integral_bernoulli_mix p q hp_ne hq_ne, integral_bernoulli_mix q p hq_ne hp_ne, hp_r, hq_r]
    norm_num [η]
  have hProb : groupRiskDisparity Pa Pb probClassificationRate η = -(1 / 4) := by
    rw [groupRiskDisparity_def, probClassificationRate_def, probClassificationRate_def,
      integral_bernoulli_mix p q hp_ne hq_ne, integral_bernoulli_mix q p hq_ne hp_ne, hp_r, hq_r]
    norm_num [η]
  refine ⟨Pa, Pb, hPa, hPb, η, measurable_const, fun _ ↦ by norm_num [η], hPa_ae, hPb_ae,
    hMSE, hMAD, hProb, by linarith⟩

end ProbabilityTheory

end
