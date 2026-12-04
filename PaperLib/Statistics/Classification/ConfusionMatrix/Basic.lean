module

public import PaperLib.Statistics.Clustering.KMeans

/-!
# Binary Confusion Matrices and Classification Metrics

Finite-sample binary confusion matrices (`ProbabilityTheory.ConfusionMatrix`) parameterized by
nonnegative integer cell counts $(\mathrm{TP}, \mathrm{FN}, \mathrm{FP}, \mathrm{TN}) \in
\mathbb{N}^4$, marginal and total counts, real-valued binary classification metrics, exact
identities and boundary characterizations under positivity guards, an empirical classifier bridge
(`ProbabilityTheory.confusionMatrixOfClassifier`) linking directly to
`ProbabilityTheory.classificationAccuracy`, and concrete balanced, imbalanced, and sharpness
witnesses.

## Main declarations

- `ProbabilityTheory.ConfusionMatrix`, `ProbabilityTheory.ConfusionMatrix.eta`: extensional
  four-entry binary confusion matrix structure $(\mathrm{TP}, \mathrm{FN}, \mathrm{FP},
  \mathrm{TN})$.
- `ProbabilityTheory.ConfusionMatrix.posTotal`, `ProbabilityTheory.ConfusionMatrix.negTotal`,
  `ProbabilityTheory.ConfusionMatrix.predPosTotal`,
  `ProbabilityTheory.ConfusionMatrix.predNegTotal`, `ProbabilityTheory.ConfusionMatrix.total`,
  `ProbabilityTheory.ConfusionMatrix.total_eq_posTotal_add_negTotal`,
  `ProbabilityTheory.ConfusionMatrix.total_eq_predPosTotal_add_predNegTotal`: actual and predicted
  marginal counts and total sample count decompositions.
- `ProbabilityTheory.ConfusionMatrix.accuracy`,
  `ProbabilityTheory.ConfusionMatrix.truePositiveRate`,
  `ProbabilityTheory.ConfusionMatrix.trueNegativeRate`,
  `ProbabilityTheory.ConfusionMatrix.falsePositiveRate`,
  `ProbabilityTheory.ConfusionMatrix.falseNegativeRate`,
  `ProbabilityTheory.ConfusionMatrix.balancedAccuracy`,
  `ProbabilityTheory.ConfusionMatrix.precision`, `ProbabilityTheory.ConfusionMatrix.f1Score`:
  real-valued classification metrics with unconditional $[0, 1]$ bounds (`*_nonneg`, `*_le_one`,
  `*_mem_Icc`).
- `ProbabilityTheory.ConfusionMatrix.truePositiveRate_add_falseNegativeRate`,
  `ProbabilityTheory.ConfusionMatrix.trueNegativeRate_add_falsePositiveRate`,
  `ProbabilityTheory.ConfusionMatrix.accuracy_eq_weighted_tpr_tnr`,
  `ProbabilityTheory.ConfusionMatrix.accuracy_eq_balancedAccuracy_of_balanced`,
  `ProbabilityTheory.ConfusionMatrix.accuracy_eq_one_iff`,
  `ProbabilityTheory.ConfusionMatrix.balancedAccuracy_eq_one_iff`,
  `ProbabilityTheory.ConfusionMatrix.f1Score_eq_two_mul_precision_mul_tpr_div`: exact
  rate-complement laws, class-prior decomposition of accuracy, balanced-class coincidence,
  unit-score characterizations, and the $F_1$ harmonic-mean identity.
- `ProbabilityTheory.confusionMatrixOfClassifier`,
  `ProbabilityTheory.total_confusionMatrixOfClassifier`,
  `ProbabilityTheory.posTotal_confusionMatrixOfClassifier`,
  `ProbabilityTheory.negTotal_confusionMatrixOfClassifier`,
  `ProbabilityTheory.accuracy_confusionMatrixOfClassifier_eq`: empirical confusion matrix of a
  Boolean classifier on a finite sample and exact accuracy bridge to
  `ProbabilityTheory.classificationAccuracy`.
- `ProbabilityTheory.exists_nontrivial_balanced_confusionMatrix`,
  `ProbabilityTheory.exists_nontrivial_imbalanced_confusionMatrix`,
  `ProbabilityTheory.exists_nontrivial_confusionMatrixOfClassifier`,
  `ProbabilityTheory.exists_confusionMatrix_guard_sharpness`: concrete balanced, imbalanced
  ($\mathrm{BalancedAccuracy} \ne \mathrm{Accuracy}$), empirical, and denominator-guard
  witnesses.
-/

@[expose] public section

namespace ProbabilityTheory

/-- Four-entry binary confusion matrix recording true positives (`tp`), false negatives (`fn`),
false positives (`fp`), and true negatives (`tn`). -/
@[ext]
structure ConfusionMatrix where
  /-- True positive count $\mathrm{TP}$. -/
  tp : ℕ
  /-- False negative count $\mathrm{FN}$. -/
  fn : ℕ
  /-- False positive count $\mathrm{FP}$. -/
  fp : ℕ
  /-- True negative count $\mathrm{TN}$. -/
  tn : ℕ
  deriving DecidableEq, Repr

namespace ConfusionMatrix

/-- Eta expansion identity for `ProbabilityTheory.ConfusionMatrix`. -/
@[simp]
lemma eta (cm : ConfusionMatrix) : ConfusionMatrix.mk cm.tp cm.fn cm.fp cm.tn = cm := rfl

/-! ### Marginal Counts and Total Sample Size -/

section Counts

/-- Total actual positive count $\mathrm{P} = \mathrm{TP} + \mathrm{FN}$. -/
def posTotal (cm : ConfusionMatrix) : ℕ := cm.tp + cm.fn

/-- Unfolding lemma for `ProbabilityTheory.ConfusionMatrix.posTotal`. -/
lemma posTotal_def (cm : ConfusionMatrix) : cm.posTotal = cm.tp + cm.fn := rfl

/-- Constructor evaluation of `ProbabilityTheory.ConfusionMatrix.posTotal`. -/
@[simp, grind =]
lemma posTotal_mk (tp fn fp tn : ℕ) :
    (ConfusionMatrix.mk tp fn fp tn).posTotal = tp + fn := rfl

/-- Total actual negative count $\mathrm{N} = \mathrm{FP} + \mathrm{TN}$. -/
def negTotal (cm : ConfusionMatrix) : ℕ := cm.fp + cm.tn

/-- Unfolding lemma for `ProbabilityTheory.ConfusionMatrix.negTotal`. -/
lemma negTotal_def (cm : ConfusionMatrix) : cm.negTotal = cm.fp + cm.tn := rfl

/-- Constructor evaluation of `ProbabilityTheory.ConfusionMatrix.negTotal`. -/
@[simp, grind =]
lemma negTotal_mk (tp fn fp tn : ℕ) :
    (ConfusionMatrix.mk tp fn fp tn).negTotal = fp + tn := rfl

/-- Total predicted positive count $\widehat{\mathrm{P}} = \mathrm{TP} + \mathrm{FP}$. -/
def predPosTotal (cm : ConfusionMatrix) : ℕ := cm.tp + cm.fp

/-- Unfolding lemma for `ProbabilityTheory.ConfusionMatrix.predPosTotal`. -/
lemma predPosTotal_def (cm : ConfusionMatrix) : cm.predPosTotal = cm.tp + cm.fp := rfl

/-- Constructor evaluation of `ProbabilityTheory.ConfusionMatrix.predPosTotal`. -/
@[simp, grind =]
lemma predPosTotal_mk (tp fn fp tn : ℕ) :
    (ConfusionMatrix.mk tp fn fp tn).predPosTotal = tp + fp := rfl

/-- Total predicted negative count $\widehat{\mathrm{N}} = \mathrm{FN} + \mathrm{TN}$. -/
def predNegTotal (cm : ConfusionMatrix) : ℕ := cm.fn + cm.tn

/-- Unfolding lemma for `ProbabilityTheory.ConfusionMatrix.predNegTotal`. -/
lemma predNegTotal_def (cm : ConfusionMatrix) : cm.predNegTotal = cm.fn + cm.tn := rfl

/-- Constructor evaluation of `ProbabilityTheory.ConfusionMatrix.predNegTotal`. -/
@[simp, grind =]
lemma predNegTotal_mk (tp fn fp tn : ℕ) :
    (ConfusionMatrix.mk tp fn fp tn).predNegTotal = fn + tn := rfl

/-- Total sample count $\mathrm{Total} = \mathrm{TP} + \mathrm{FN} + \mathrm{FP} + \mathrm{TN}$. -/
def total (cm : ConfusionMatrix) : ℕ := cm.tp + cm.fn + cm.fp + cm.tn

/-- Unfolding lemma for `ProbabilityTheory.ConfusionMatrix.total`. -/
lemma total_def (cm : ConfusionMatrix) : cm.total = cm.tp + cm.fn + cm.fp + cm.tn := rfl

/-- Constructor evaluation of `ProbabilityTheory.ConfusionMatrix.total`. -/
@[simp, grind =]
lemma total_mk (tp fn fp tn : ℕ) :
    (ConfusionMatrix.mk tp fn fp tn).total = tp + fn + fp + tn := rfl

/-- Sum of actual positive and actual negative counts equals `total`. -/
@[simp, grind =]
theorem posTotal_add_negTotal_eq_total (cm : ConfusionMatrix) :
    cm.posTotal + cm.negTotal = cm.total := by
  rw [posTotal_def, negTotal_def, total_def]; omega

/-- Sum of predicted positive and predicted negative counts equals `total`. -/
@[simp, grind =]
theorem predPosTotal_add_predNegTotal_eq_total (cm : ConfusionMatrix) :
    cm.predPosTotal + cm.predNegTotal = cm.total := by
  rw [predPosTotal_def, predNegTotal_def, total_def]; omega

/-- Decomposition of `total` into actual positive and actual negative totals. -/
theorem total_eq_posTotal_add_negTotal (cm : ConfusionMatrix) :
    cm.total = cm.posTotal + cm.negTotal :=
  cm.posTotal_add_negTotal_eq_total.symm

/-- Decomposition of `total` into predicted positive and predicted negative totals. -/
theorem total_eq_predPosTotal_add_predNegTotal (cm : ConfusionMatrix) :
    cm.total = cm.predPosTotal + cm.predNegTotal :=
  cm.predPosTotal_add_predNegTotal_eq_total.symm

/-- True positives are bounded above by `posTotal`. -/
lemma tp_le_posTotal (cm : ConfusionMatrix) : cm.tp ≤ cm.posTotal := by
  rw [posTotal_def]; omega

/-- False negatives are bounded above by `posTotal`. -/
lemma fn_le_posTotal (cm : ConfusionMatrix) : cm.fn ≤ cm.posTotal := by
  rw [posTotal_def]; omega

/-- False positives are bounded above by `negTotal`. -/
lemma fp_le_negTotal (cm : ConfusionMatrix) : cm.fp ≤ cm.negTotal := by
  rw [negTotal_def]; omega

/-- True negatives are bounded above by `negTotal`. -/
lemma tn_le_negTotal (cm : ConfusionMatrix) : cm.tn ≤ cm.negTotal := by
  rw [negTotal_def]; omega

/-- True positives are bounded above by `predPosTotal`. -/
lemma tp_le_predPosTotal (cm : ConfusionMatrix) : cm.tp ≤ cm.predPosTotal := by
  rw [predPosTotal_def]; omega

/-- False positives are bounded above by `predPosTotal`. -/
lemma fp_le_predPosTotal (cm : ConfusionMatrix) : cm.fp ≤ cm.predPosTotal := by
  rw [predPosTotal_def]; omega

/-- False negatives are bounded above by `predNegTotal`. -/
lemma fn_le_predNegTotal (cm : ConfusionMatrix) : cm.fn ≤ cm.predNegTotal := by
  rw [predNegTotal_def]; omega

/-- True negatives are bounded above by `predNegTotal`. -/
lemma tn_le_predNegTotal (cm : ConfusionMatrix) : cm.tn ≤ cm.predNegTotal := by
  rw [predNegTotal_def]; omega

/-- Correct classifications `tp + tn` are bounded above by `total`. -/
lemma tp_add_tn_le_total (cm : ConfusionMatrix) : cm.tp + cm.tn ≤ cm.total := by
  rw [total_def]; omega

/-- Misclassifications `fp + fn` are bounded above by `total`. -/
lemma fp_add_fn_le_total (cm : ConfusionMatrix) : cm.fp + cm.fn ≤ cm.total := by
  rw [total_def]; omega

/-- Actual positive count `posTotal` is bounded above by `total`. -/
lemma posTotal_le_total (cm : ConfusionMatrix) : cm.posTotal ≤ cm.total := by
  rw [total_eq_posTotal_add_negTotal]; omega

/-- Actual negative count `negTotal` is bounded above by `total`. -/
lemma negTotal_le_total (cm : ConfusionMatrix) : cm.negTotal ≤ cm.total := by
  rw [total_eq_posTotal_add_negTotal]; omega

/-- Predicted positive count `predPosTotal` is bounded above by `total`. -/
lemma predPosTotal_le_total (cm : ConfusionMatrix) : cm.predPosTotal ≤ cm.total := by
  rw [total_eq_predPosTotal_add_predNegTotal]; omega

/-- Predicted negative count `predNegTotal` is bounded above by `total`. -/
lemma predNegTotal_le_total (cm : ConfusionMatrix) : cm.predNegTotal ≤ cm.total := by
  rw [total_eq_predPosTotal_add_predNegTotal]; omega

/-- Positivity of `posTotal` implies positivity of `total`. -/
lemma total_pos_of_posTotal_pos (cm : ConfusionMatrix) (h : 0 < cm.posTotal) : 0 < cm.total :=
  lt_of_lt_of_le h cm.posTotal_le_total

/-- Positivity of `negTotal` implies positivity of `total`. -/
lemma total_pos_of_negTotal_pos (cm : ConfusionMatrix) (h : 0 < cm.negTotal) : 0 < cm.total :=
  lt_of_lt_of_le h cm.negTotal_le_total

/-- Positivity of `predPosTotal` implies positivity of `total`. -/
lemma total_pos_of_predPosTotal_pos (cm : ConfusionMatrix) (h : 0 < cm.predPosTotal) :
    0 < cm.total :=
  lt_of_lt_of_le h cm.predPosTotal_le_total

/-- Positivity of `predNegTotal` implies positivity of `total`. -/
lemma total_pos_of_predNegTotal_pos (cm : ConfusionMatrix) (h : 0 < cm.predNegTotal) :
    0 < cm.total :=
  lt_of_lt_of_le h cm.predNegTotal_le_total

end Counts

/-! ### Real-Valued Binary Classification Metrics -/

section Metrics

/-- Overall classification accuracy $(\mathrm{TP} + \mathrm{TN}) / \mathrm{Total}$ (returning $0$
when $\mathrm{Total} = 0$ by totalized division). -/
noncomputable def accuracy (cm : ConfusionMatrix) : ℝ :=
  (cm.tp + cm.tn : ℝ) / (cm.total : ℝ)

/-- Unfolding lemma for `ProbabilityTheory.ConfusionMatrix.accuracy`. -/
lemma accuracy_def (cm : ConfusionMatrix) :
    cm.accuracy = (cm.tp + cm.tn : ℝ) / (cm.total : ℝ) := rfl

/-- Constructor evaluation of `ProbabilityTheory.ConfusionMatrix.accuracy`. -/
@[simp, grind =]
lemma accuracy_mk (tp fn fp tn : ℕ) :
    (ConfusionMatrix.mk tp fn fp tn).accuracy = (tp + tn : ℝ) / (tp + fn + fp + tn : ℝ) := by
  simp [accuracy_def]

/-- True positive rate (sensitivity / recall) $\mathrm{TPR} = \mathrm{TP} / \mathrm{P}$
(returning $0$ when $\mathrm{P} = 0$). -/
noncomputable def truePositiveRate (cm : ConfusionMatrix) : ℝ :=
  (cm.tp : ℝ) / (cm.posTotal : ℝ)

/-- Unfolding lemma for `ProbabilityTheory.ConfusionMatrix.truePositiveRate`. -/
lemma truePositiveRate_def (cm : ConfusionMatrix) :
    cm.truePositiveRate = (cm.tp : ℝ) / (cm.posTotal : ℝ) := rfl

/-- Constructor evaluation of `ProbabilityTheory.ConfusionMatrix.truePositiveRate`. -/
@[simp, grind =]
lemma truePositiveRate_mk (tp fn fp tn : ℕ) :
    (ConfusionMatrix.mk tp fn fp tn).truePositiveRate = (tp : ℝ) / (tp + fn : ℝ) := by
  simp [truePositiveRate_def]

/-- True negative rate (specificity) $\mathrm{TNR} = \mathrm{TN} / \mathrm{N}$ (returning $0$ when
$\mathrm{N} = 0$). -/
noncomputable def trueNegativeRate (cm : ConfusionMatrix) : ℝ :=
  (cm.tn : ℝ) / (cm.negTotal : ℝ)

/-- Unfolding lemma for `ProbabilityTheory.ConfusionMatrix.trueNegativeRate`. -/
lemma trueNegativeRate_def (cm : ConfusionMatrix) :
    cm.trueNegativeRate = (cm.tn : ℝ) / (cm.negTotal : ℝ) := rfl

/-- Constructor evaluation of `ProbabilityTheory.ConfusionMatrix.trueNegativeRate`. -/
@[simp, grind =]
lemma trueNegativeRate_mk (tp fn fp tn : ℕ) :
    (ConfusionMatrix.mk tp fn fp tn).trueNegativeRate = (tn : ℝ) / (fp + tn : ℝ) := by
  simp [trueNegativeRate_def]

/-- False positive rate (fall-out) $\mathrm{FPR} = \mathrm{FP} / \mathrm{N}$ (returning $0$ when
$\mathrm{N} = 0$). -/
noncomputable def falsePositiveRate (cm : ConfusionMatrix) : ℝ :=
  (cm.fp : ℝ) / (cm.negTotal : ℝ)

/-- Unfolding lemma for `ProbabilityTheory.ConfusionMatrix.falsePositiveRate`. -/
lemma falsePositiveRate_def (cm : ConfusionMatrix) :
    cm.falsePositiveRate = (cm.fp : ℝ) / (cm.negTotal : ℝ) := rfl

/-- Constructor evaluation of `ProbabilityTheory.ConfusionMatrix.falsePositiveRate`. -/
@[simp, grind =]
lemma falsePositiveRate_mk (tp fn fp tn : ℕ) :
    (ConfusionMatrix.mk tp fn fp tn).falsePositiveRate = (fp : ℝ) / (fp + tn : ℝ) := by
  simp [falsePositiveRate_def]

/-- False negative rate (miss rate) $\mathrm{FNR} = \mathrm{FN} / \mathrm{P}$ (returning $0$ when
$\mathrm{P} = 0$). -/
noncomputable def falseNegativeRate (cm : ConfusionMatrix) : ℝ :=
  (cm.fn : ℝ) / (cm.posTotal : ℝ)

/-- Unfolding lemma for `ProbabilityTheory.ConfusionMatrix.falseNegativeRate`. -/
lemma falseNegativeRate_def (cm : ConfusionMatrix) :
    cm.falseNegativeRate = (cm.fn : ℝ) / (cm.posTotal : ℝ) := rfl

/-- Constructor evaluation of `ProbabilityTheory.ConfusionMatrix.falseNegativeRate`. -/
@[simp, grind =]
lemma falseNegativeRate_mk (tp fn fp tn : ℕ) :
    (ConfusionMatrix.mk tp fn fp tn).falseNegativeRate = (fn : ℝ) / (tp + fn : ℝ) := by
  simp [falseNegativeRate_def]

/-- Balanced accuracy $(\mathrm{TPR} + \mathrm{TNR}) / 2$. -/
noncomputable def balancedAccuracy (cm : ConfusionMatrix) : ℝ :=
  (cm.truePositiveRate + cm.trueNegativeRate) / 2

/-- Unfolding lemma for `ProbabilityTheory.ConfusionMatrix.balancedAccuracy`. -/
lemma balancedAccuracy_def (cm : ConfusionMatrix) :
    cm.balancedAccuracy = (cm.truePositiveRate + cm.trueNegativeRate) / 2 := rfl

/-- Constructor evaluation of `ProbabilityTheory.ConfusionMatrix.balancedAccuracy`. -/
@[simp, grind =]
lemma balancedAccuracy_mk (tp fn fp tn : ℕ) :
    (ConfusionMatrix.mk tp fn fp tn).balancedAccuracy =
      ((tp : ℝ) / (tp + fn : ℝ) + (tn : ℝ) / (fp + tn : ℝ)) / 2 := by
  simp [balancedAccuracy_def]

/-- Positive predictive value (precision) $\mathrm{PPV} = \mathrm{TP} / \widehat{\mathrm{P}}$
(returning $0$ when $\widehat{\mathrm{P}} = 0$). -/
noncomputable def precision (cm : ConfusionMatrix) : ℝ :=
  (cm.tp : ℝ) / (cm.predPosTotal : ℝ)

/-- Unfolding lemma for `ProbabilityTheory.ConfusionMatrix.precision`. -/
lemma precision_def (cm : ConfusionMatrix) :
    cm.precision = (cm.tp : ℝ) / (cm.predPosTotal : ℝ) := rfl

/-- Constructor evaluation of `ProbabilityTheory.ConfusionMatrix.precision`. -/
@[simp, grind =]
lemma precision_mk (tp fn fp tn : ℕ) :
    (ConfusionMatrix.mk tp fn fp tn).precision = (tp : ℝ) / (tp + fp : ℝ) := by
  simp [precision_def]

/-- Sorensen--Dice / $F_1$ score $2 \mathrm{TP} / (2 \mathrm{TP} + \mathrm{FP} + \mathrm{FN})$
(returning $0$ when $2 \mathrm{TP} + \mathrm{FP} + \mathrm{FN} = 0$). -/
noncomputable def f1Score (cm : ConfusionMatrix) : ℝ :=
  (2 * cm.tp : ℝ) / (2 * cm.tp + cm.fp + cm.fn : ℝ)

/-- Unfolding lemma for `ProbabilityTheory.ConfusionMatrix.f1Score`. -/
lemma f1Score_def (cm : ConfusionMatrix) :
    cm.f1Score = (2 * cm.tp : ℝ) / (2 * cm.tp + cm.fp + cm.fn : ℝ) := rfl

/-- Constructor evaluation of `ProbabilityTheory.ConfusionMatrix.f1Score`. -/
@[simp, grind =]
lemma f1Score_mk (tp fn fp tn : ℕ) :
    (ConfusionMatrix.mk tp fn fp tn).f1Score = (2 * tp : ℝ) / (2 * tp + fp + fn : ℝ) := by
  simp [f1Score_def]

end Metrics

/-! ### Unconditional `[0, 1]` Bounds -/

section Bounds

private lemma nat_div_le_one {a b : ℕ} (hab : a ≤ b) : (a : ℝ) / (b : ℝ) ≤ 1 := by
  by_cases hb : b = 0
  · subst hb; simp
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb))]
    exact Nat.cast_le.mpr hab

/-- Unconditional nonnegativity of `accuracy`. -/
theorem accuracy_nonneg (cm : ConfusionMatrix) : 0 ≤ cm.accuracy := by
  rw [accuracy_def]; positivity

/-- Unconditional upper bound `accuracy ≤ 1`. -/
theorem accuracy_le_one (cm : ConfusionMatrix) : cm.accuracy ≤ 1 := by
  rw [accuracy_def, ← Nat.cast_add]
  exact nat_div_le_one cm.tp_add_tn_le_total

/-- Unconditional unit-interval membership `accuracy ∈ [0, 1]`. -/
theorem accuracy_mem_Icc (cm : ConfusionMatrix) : cm.accuracy ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨cm.accuracy_nonneg, cm.accuracy_le_one⟩

/-- Unconditional nonnegativity of `truePositiveRate`. -/
theorem truePositiveRate_nonneg (cm : ConfusionMatrix) : 0 ≤ cm.truePositiveRate := by
  rw [truePositiveRate_def]; positivity

/-- Unconditional upper bound `truePositiveRate ≤ 1`. -/
theorem truePositiveRate_le_one (cm : ConfusionMatrix) : cm.truePositiveRate ≤ 1 := by
  rw [truePositiveRate_def]
  exact nat_div_le_one cm.tp_le_posTotal

/-- Unconditional unit-interval membership `truePositiveRate ∈ [0, 1]`. -/
theorem truePositiveRate_mem_Icc (cm : ConfusionMatrix) :
    cm.truePositiveRate ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨cm.truePositiveRate_nonneg, cm.truePositiveRate_le_one⟩

/-- Unconditional nonnegativity of `trueNegativeRate`. -/
theorem trueNegativeRate_nonneg (cm : ConfusionMatrix) : 0 ≤ cm.trueNegativeRate := by
  rw [trueNegativeRate_def]; positivity

/-- Unconditional upper bound `trueNegativeRate ≤ 1`. -/
theorem trueNegativeRate_le_one (cm : ConfusionMatrix) : cm.trueNegativeRate ≤ 1 := by
  rw [trueNegativeRate_def]
  exact nat_div_le_one cm.tn_le_negTotal

/-- Unconditional unit-interval membership `trueNegativeRate ∈ [0, 1]`. -/
theorem trueNegativeRate_mem_Icc (cm : ConfusionMatrix) :
    cm.trueNegativeRate ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨cm.trueNegativeRate_nonneg, cm.trueNegativeRate_le_one⟩

/-- Unconditional nonnegativity of `falsePositiveRate`. -/
theorem falsePositiveRate_nonneg (cm : ConfusionMatrix) : 0 ≤ cm.falsePositiveRate := by
  rw [falsePositiveRate_def]; positivity

/-- Unconditional upper bound `falsePositiveRate ≤ 1`. -/
theorem falsePositiveRate_le_one (cm : ConfusionMatrix) : cm.falsePositiveRate ≤ 1 := by
  rw [falsePositiveRate_def]
  exact nat_div_le_one cm.fp_le_negTotal

/-- Unconditional unit-interval membership `falsePositiveRate ∈ [0, 1]`. -/
theorem falsePositiveRate_mem_Icc (cm : ConfusionMatrix) :
    cm.falsePositiveRate ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨cm.falsePositiveRate_nonneg, cm.falsePositiveRate_le_one⟩

/-- Unconditional nonnegativity of `falseNegativeRate`. -/
theorem falseNegativeRate_nonneg (cm : ConfusionMatrix) : 0 ≤ cm.falseNegativeRate := by
  rw [falseNegativeRate_def]; positivity

/-- Unconditional upper bound `falseNegativeRate ≤ 1`. -/
theorem falseNegativeRate_le_one (cm : ConfusionMatrix) : cm.falseNegativeRate ≤ 1 := by
  rw [falseNegativeRate_def]
  exact nat_div_le_one cm.fn_le_posTotal

/-- Unconditional unit-interval membership `falseNegativeRate ∈ [0, 1]`. -/
theorem falseNegativeRate_mem_Icc (cm : ConfusionMatrix) :
    cm.falseNegativeRate ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨cm.falseNegativeRate_nonneg, cm.falseNegativeRate_le_one⟩

/-- Unconditional nonnegativity of `balancedAccuracy`. -/
theorem balancedAccuracy_nonneg (cm : ConfusionMatrix) : 0 ≤ cm.balancedAccuracy := by
  rw [balancedAccuracy_def]
  linarith [cm.truePositiveRate_nonneg, cm.trueNegativeRate_nonneg]

/-- Unconditional upper bound `balancedAccuracy ≤ 1`. -/
theorem balancedAccuracy_le_one (cm : ConfusionMatrix) : cm.balancedAccuracy ≤ 1 := by
  rw [balancedAccuracy_def]
  linarith [cm.truePositiveRate_le_one, cm.trueNegativeRate_le_one]

/-- Unconditional unit-interval membership `balancedAccuracy ∈ [0, 1]`. -/
theorem balancedAccuracy_mem_Icc (cm : ConfusionMatrix) :
    cm.balancedAccuracy ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨cm.balancedAccuracy_nonneg, cm.balancedAccuracy_le_one⟩

/-- Unconditional nonnegativity of `precision`. -/
theorem precision_nonneg (cm : ConfusionMatrix) : 0 ≤ cm.precision := by
  rw [precision_def]; positivity

/-- Unconditional upper bound `precision ≤ 1`. -/
theorem precision_le_one (cm : ConfusionMatrix) : cm.precision ≤ 1 := by
  rw [precision_def]
  exact nat_div_le_one cm.tp_le_predPosTotal

/-- Unconditional unit-interval membership `precision ∈ [0, 1]`. -/
theorem precision_mem_Icc (cm : ConfusionMatrix) : cm.precision ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨cm.precision_nonneg, cm.precision_le_one⟩

/-- Unconditional nonnegativity of `f1Score`. -/
theorem f1Score_nonneg (cm : ConfusionMatrix) : 0 ≤ cm.f1Score := by
  rw [f1Score_def]; positivity

/-- Unconditional upper bound `f1Score ≤ 1`. -/
theorem f1Score_le_one (cm : ConfusionMatrix) : cm.f1Score ≤ 1 := by
  rw [f1Score_def]
  have hle : 2 * cm.tp ≤ 2 * cm.tp + cm.fp + cm.fn := by omega
  have hcast := nat_div_le_one hle
  push_cast at hcast
  exact hcast

/-- Unconditional unit-interval membership `f1Score ∈ [0, 1]`. -/
theorem f1Score_mem_Icc (cm : ConfusionMatrix) : cm.f1Score ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨cm.f1Score_nonneg, cm.f1Score_le_one⟩

end Bounds

/-! ### Guarded Identities and Boundary Characterizations -/

section Identities

/-- Complement law $\mathrm{TPR} + \mathrm{FNR} = 1$ whenever actual positives are nonempty
($0 < \mathrm{P}$). -/
theorem truePositiveRate_add_falseNegativeRate (cm : ConfusionMatrix) (h : 0 < cm.posTotal) :
    cm.truePositiveRate + cm.falseNegativeRate = 1 := by
  rw [truePositiveRate_def, falseNegativeRate_def, ← add_div, ← Nat.cast_add, ← posTotal_def]
  exact div_self (Nat.cast_ne_zero.mpr h.ne')

/-- Complement law $\mathrm{TNR} + \mathrm{FPR} = 1$ whenever actual negatives are nonempty
($0 < \mathrm{N}$). -/
theorem trueNegativeRate_add_falsePositiveRate (cm : ConfusionMatrix) (h : 0 < cm.negTotal) :
    cm.trueNegativeRate + cm.falsePositiveRate = 1 := by
  rw [trueNegativeRate_def, falsePositiveRate_def, ← add_div, ← Nat.cast_add,
    add_comm cm.tn cm.fp, ← negTotal_def]
  exact div_self (Nat.cast_ne_zero.mpr h.ne')

/-- Class-prior decomposition of accuracy into a convex combination of `truePositiveRate` and
`trueNegativeRate` whenever both actual classes are nonempty ($0 < \mathrm{P}$ and
$0 < \mathrm{N}$). -/
theorem accuracy_eq_weighted_tpr_tnr (cm : ConfusionMatrix)
    (hpos : 0 < cm.posTotal) (hneg : 0 < cm.negTotal) :
    cm.accuracy =
      (cm.posTotal : ℝ) / (cm.total : ℝ) * cm.truePositiveRate +
        (cm.negTotal : ℝ) / (cm.total : ℝ) * cm.trueNegativeRate := by
  have hposR : (cm.posTotal : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hnegR : (cm.negTotal : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hneg.ne'
  have htotR : (cm.total : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (cm.total_pos_of_posTotal_pos hpos).ne'
  rw [accuracy_def, truePositiveRate_def, trueNegativeRate_def]
  field_simp [hposR, hnegR, htotR]

/-- On balanced datasets ($0 < \mathrm{P}$ and $\mathrm{P} = \mathrm{N}$), `accuracy` equals
`balancedAccuracy`. -/
theorem accuracy_eq_balancedAccuracy_of_balanced (cm : ConfusionMatrix)
    (hpos : 0 < cm.posTotal) (hbal : cm.posTotal = cm.negTotal) :
    cm.accuracy = cm.balancedAccuracy := by
  have hneg : 0 < cm.negTotal := hbal ▸ hpos
  rw [cm.accuracy_eq_weighted_tpr_tnr hpos hneg, balancedAccuracy_def]
  have htot : (cm.total : ℝ) = 2 * (cm.posTotal : ℝ) := by
    rw [cm.total_eq_posTotal_add_negTotal, hbal, Nat.cast_add, two_mul]
  have hposR : (cm.posTotal : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [← hbal, htot]
  field_simp [hposR]

/-- When $0 < \mathrm{Total}$, `accuracy = 1` if and only if there are zero false positives and zero
false negatives. -/
theorem accuracy_eq_one_iff (cm : ConfusionMatrix) (htot : 0 < cm.total) :
    cm.accuracy = 1 ↔ cm.fp = 0 ∧ cm.fn = 0 := by
  have htotR : (cm.total : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr htot.ne'
  rw [accuracy_def, div_eq_one_iff_eq htotR, ← Nat.cast_add, Nat.cast_inj, total_def]
  omega

/-- When $0 < \mathrm{Total}$, `accuracy = 0` if and only if there are zero true positives and zero
true negatives. -/
theorem accuracy_eq_zero_iff (cm : ConfusionMatrix) (htot : 0 < cm.total) :
    cm.accuracy = 0 ↔ cm.tp = 0 ∧ cm.tn = 0 := by
  have htotR : (cm.total : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr htot.ne'
  rw [accuracy_def, div_eq_zero_iff]
  simp only [htotR, or_false]
  rw [← Nat.cast_add, Nat.cast_eq_zero]
  omega

/-- When both actual classes are nonempty ($0 < \mathrm{P}$ and $0 < \mathrm{N}$),
`balancedAccuracy = 1` if and only if there are zero false positives and zero false negatives. -/
theorem balancedAccuracy_eq_one_iff (cm : ConfusionMatrix)
    (hpos : 0 < cm.posTotal) (hneg : 0 < cm.negTotal) :
    cm.balancedAccuracy = 1 ↔ cm.fp = 0 ∧ cm.fn = 0 := by
  have hposR : (cm.posTotal : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hnegR : (cm.negTotal : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hneg.ne'
  have htpr_le : cm.truePositiveRate ≤ 1 := cm.truePositiveRate_le_one
  have htnr_le : cm.trueNegativeRate ≤ 1 := cm.trueNegativeRate_le_one
  have hbal_iff : cm.balancedAccuracy = 1 ↔
      cm.truePositiveRate = 1 ∧ cm.trueNegativeRate = 1 := by
    rw [balancedAccuracy_def]
    exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by linarith⟩
  rw [hbal_iff, truePositiveRate_def, trueNegativeRate_def,
    div_eq_one_iff_eq hposR, div_eq_one_iff_eq hnegR,
    Nat.cast_inj, Nat.cast_inj, posTotal_def, negTotal_def]
  omega

/-- Harmonic-mean identity expressing `f1Score` in terms of `precision` and `truePositiveRate`
whenever $0 < \widehat{\mathrm{P}}$ and $0 < \mathrm{P}$. -/
theorem f1Score_eq_two_mul_precision_mul_tpr_div (cm : ConfusionMatrix)
    (hpred : 0 < cm.predPosTotal) (hpos : 0 < cm.posTotal) :
    cm.f1Score =
      2 * cm.precision * cm.truePositiveRate / (cm.precision + cm.truePositiveRate) := by
  by_cases htp : cm.tp = 0
  · simp [f1Score_def, precision_def, truePositiveRate_def, htp]
  · have htpR : (cm.tp : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr htp
    have hpredR : (cm.predPosTotal : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpred.ne'
    have hposR : (cm.posTotal : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    have hdenom : (2 * cm.tp + cm.fp + cm.fn : ℝ) ≠ 0 := by
      have hpos_nat : 0 < 2 * cm.tp + cm.fp + cm.fn := by omega
      exact_mod_cast hpos_nat.ne'
    have hsum : (cm.posTotal : ℝ) + (cm.predPosTotal : ℝ) =
        (2 * cm.tp + cm.fp + cm.fn : ℝ) := by
      rw [posTotal_def, predPosTotal_def]
      push_cast; ring
    rw [f1Score_def, precision_def, truePositiveRate_def]
    have hadd : (cm.tp : ℝ) / (cm.predPosTotal : ℝ) + (cm.tp : ℝ) / (cm.posTotal : ℝ) =
        (cm.tp : ℝ) * (2 * cm.tp + cm.fp + cm.fn : ℝ) /
          ((cm.predPosTotal : ℝ) * (cm.posTotal : ℝ)) := by
      field_simp [hpredR, hposR]
      linarith [hsum]
    rw [hadd]
    field_simp [htpR, hpredR, hposR, hdenom]

/-- Unconditional vanishing characterization `f1Score = 0 ↔ tp = 0`. -/
theorem f1Score_eq_zero_iff (cm : ConfusionMatrix) : cm.f1Score = 0 ↔ cm.tp = 0 := by
  rw [f1Score_def, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · have : (cm.tp : ℝ) = 0 := by linarith
      exact Nat.cast_eq_zero.mp this
    · have : (2 * cm.tp + cm.fp + cm.fn : ℕ) = 0 := by exact_mod_cast h
      omega
  · intro htp; left; simp [htp]

end Identities

end ConfusionMatrix

/-! ### Empirical Classifier Bridge -/

section EmpiricalClassifier

/-- Empirical binary confusion matrix induced by ground-truth labels `truth : ι → Bool` and
predicted labels `pred : ι → Bool` on a finite index type `ι`. -/
def confusionMatrixOfClassifier {ι : Type*} [Fintype ι]
    (truth pred : ι → Bool) : ConfusionMatrix where
  tp := (Finset.univ.filter fun i ↦ truth i = true ∧ pred i = true).card
  fn := (Finset.univ.filter fun i ↦ truth i = true ∧ pred i = false).card
  fp := (Finset.univ.filter fun i ↦ truth i = false ∧ pred i = true).card
  tn := (Finset.univ.filter fun i ↦ truth i = false ∧ pred i = false).card

/-- Unfolding lemma for `ProbabilityTheory.confusionMatrixOfClassifier`. -/
lemma confusionMatrixOfClassifier_def {ι : Type*} [Fintype ι] (truth pred : ι → Bool) :
    confusionMatrixOfClassifier truth pred =
      { tp := (Finset.univ.filter fun i ↦ truth i = true ∧ pred i = true).card
        fn := (Finset.univ.filter fun i ↦ truth i = true ∧ pred i = false).card
        fp := (Finset.univ.filter fun i ↦ truth i = false ∧ pred i = true).card
        tn := (Finset.univ.filter fun i ↦ truth i = false ∧ pred i = false).card } := rfl

/-- True positive entry of `ProbabilityTheory.confusionMatrixOfClassifier`. -/
@[simp, grind =]
lemma tp_confusionMatrixOfClassifier {ι : Type*} [Fintype ι] (truth pred : ι → Bool) :
    (confusionMatrixOfClassifier truth pred).tp =
      (Finset.univ.filter fun i ↦ truth i = true ∧ pred i = true).card := rfl

/-- False negative entry of `ProbabilityTheory.confusionMatrixOfClassifier`. -/
@[simp, grind =]
lemma fn_confusionMatrixOfClassifier {ι : Type*} [Fintype ι] (truth pred : ι → Bool) :
    (confusionMatrixOfClassifier truth pred).fn =
      (Finset.univ.filter fun i ↦ truth i = true ∧ pred i = false).card := rfl

/-- False positive entry of `ProbabilityTheory.confusionMatrixOfClassifier`. -/
@[simp, grind =]
lemma fp_confusionMatrixOfClassifier {ι : Type*} [Fintype ι] (truth pred : ι → Bool) :
    (confusionMatrixOfClassifier truth pred).fp =
      (Finset.univ.filter fun i ↦ truth i = false ∧ pred i = true).card := rfl

/-- True negative entry of `ProbabilityTheory.confusionMatrixOfClassifier`. -/
@[simp, grind =]
lemma tn_confusionMatrixOfClassifier {ι : Type*} [Fintype ι] (truth pred : ι → Bool) :
    (confusionMatrixOfClassifier truth pred).tn =
      (Finset.univ.filter fun i ↦ truth i = false ∧ pred i = false).card := rfl

/-- Actual positive count of `confusionMatrixOfClassifier truth pred` equals the number of
ground-truth positives. -/
theorem posTotal_confusionMatrixOfClassifier {ι : Type*} [Fintype ι]
    (truth pred : ι → Bool) :
    (confusionMatrixOfClassifier truth pred).posTotal =
      (Finset.univ.filter fun i ↦ truth i = true).card := by
  let s := Finset.univ.filter fun i : ι ↦ truth i = true
  have htp : (confusionMatrixOfClassifier truth pred).tp =
      (s.filter fun i ↦ pred i = true).card := by
    rw [tp_confusionMatrixOfClassifier, Finset.filter_filter]
  have hfn : (confusionMatrixOfClassifier truth pred).fn =
      (s.filter fun i ↦ ¬ (pred i = true)).card := by
    rw [fn_confusionMatrixOfClassifier, Finset.filter_filter]
    simp only [Bool.not_eq_true]
  rw [ConfusionMatrix.posTotal_def, htp, hfn]
  exact s.card_filter_add_card_filter_not (fun i ↦ pred i = true)

/-- Actual negative count of `confusionMatrixOfClassifier truth pred` equals the number of
ground-truth negatives. -/
theorem negTotal_confusionMatrixOfClassifier {ι : Type*} [Fintype ι]
    (truth pred : ι → Bool) :
    (confusionMatrixOfClassifier truth pred).negTotal =
      (Finset.univ.filter fun i ↦ truth i = false).card := by
  let s := Finset.univ.filter fun i : ι ↦ truth i = false
  have hfp : (confusionMatrixOfClassifier truth pred).fp =
      (s.filter fun i ↦ pred i = true).card := by
    rw [fp_confusionMatrixOfClassifier, Finset.filter_filter]
  have htn : (confusionMatrixOfClassifier truth pred).tn =
      (s.filter fun i ↦ ¬ (pred i = true)).card := by
    rw [tn_confusionMatrixOfClassifier, Finset.filter_filter]
    simp only [Bool.not_eq_true]
  rw [ConfusionMatrix.negTotal_def, hfp, htn]
  exact s.card_filter_add_card_filter_not (fun i ↦ pred i = true)

/-- Predicted positive count of `confusionMatrixOfClassifier truth pred` equals the number of
predicted positives. -/
theorem predPosTotal_confusionMatrixOfClassifier {ι : Type*} [Fintype ι]
    (truth pred : ι → Bool) :
    (confusionMatrixOfClassifier truth pred).predPosTotal =
      (Finset.univ.filter fun i ↦ pred i = true).card := by
  let s := Finset.univ.filter fun i : ι ↦ pred i = true
  have htp : (confusionMatrixOfClassifier truth pred).tp =
      (s.filter fun i ↦ truth i = true).card := by
    rw [tp_confusionMatrixOfClassifier, Finset.filter_filter]
    congr 1; ext i; simp [and_comm]
  have hfp : (confusionMatrixOfClassifier truth pred).fp =
      (s.filter fun i ↦ ¬ (truth i = true)).card := by
    rw [fp_confusionMatrixOfClassifier, Finset.filter_filter]
    congr 1; ext i; simp [and_comm]
  rw [ConfusionMatrix.predPosTotal_def, htp, hfp]
  exact s.card_filter_add_card_filter_not (fun i ↦ truth i = true)

/-- Predicted negative count of `confusionMatrixOfClassifier truth pred` equals the number of
predicted negatives. -/
theorem predNegTotal_confusionMatrixOfClassifier {ι : Type*} [Fintype ι]
    (truth pred : ι → Bool) :
    (confusionMatrixOfClassifier truth pred).predNegTotal =
      (Finset.univ.filter fun i ↦ pred i = false).card := by
  let s := Finset.univ.filter fun i : ι ↦ pred i = false
  have hfn : (confusionMatrixOfClassifier truth pred).fn =
      (s.filter fun i ↦ truth i = true).card := by
    rw [fn_confusionMatrixOfClassifier, Finset.filter_filter]
    congr 1; ext i; simp [and_comm]
  have htn : (confusionMatrixOfClassifier truth pred).tn =
      (s.filter fun i ↦ ¬ (truth i = true)).card := by
    rw [tn_confusionMatrixOfClassifier, Finset.filter_filter]
    congr 1; ext i; simp [and_comm]
  rw [ConfusionMatrix.predNegTotal_def, hfn, htn]
  exact s.card_filter_add_card_filter_not (fun i ↦ truth i = true)

/-- Total count of `confusionMatrixOfClassifier truth pred` equals `Fintype.card ι`. -/
theorem total_confusionMatrixOfClassifier {ι : Type*} [Fintype ι]
    (truth pred : ι → Bool) :
    (confusionMatrixOfClassifier truth pred).total = Fintype.card ι := by
  rw [ConfusionMatrix.total_eq_posTotal_add_negTotal,
    posTotal_confusionMatrixOfClassifier, negTotal_confusionMatrixOfClassifier]
  have hneg : (Finset.univ.filter fun i : ι ↦ truth i = false) =
      Finset.univ.filter fun i : ι ↦ ¬ (truth i = true) := by
    ext i; simp [Bool.not_eq_true]
  rw [hneg, Finset.univ.card_filter_add_card_filter_not (fun i ↦ truth i = true), Finset.card_univ]

private lemma tp_add_tn_confusionMatrixOfClassifier {ι : Type*} [Fintype ι]
    (truth pred : ι → Bool) :
    (confusionMatrixOfClassifier truth pred).tp + (confusionMatrixOfClassifier truth pred).tn =
      (Finset.univ.filter fun i ↦ truth i = pred i).card := by
  let s := Finset.univ.filter fun i : ι ↦ truth i = pred i
  have htp : (confusionMatrixOfClassifier truth pred).tp =
      (s.filter fun i ↦ truth i = true).card := by
    rw [tp_confusionMatrixOfClassifier, Finset.filter_filter]
    congr 1; ext i
    cases h1 : truth i <;> cases h2 : pred i <;> simp [h1, h2]
  have htn : (confusionMatrixOfClassifier truth pred).tn =
      (s.filter fun i ↦ ¬ (truth i = true)).card := by
    rw [tn_confusionMatrixOfClassifier, Finset.filter_filter]
    congr 1; ext i
    cases h1 : truth i <;> cases h2 : pred i <;> simp [h1, h2]
  rw [htp, htn]
  exact s.card_filter_add_card_filter_not (fun i ↦ truth i = true)

/-- Accuracy of `confusionMatrixOfClassifier truth pred` coincides with
`ProbabilityTheory.classificationAccuracy Finset.univ truth pred`. -/
theorem accuracy_confusionMatrixOfClassifier_eq {ι : Type*} [Fintype ι]
    (truth pred : ι → Bool) :
    (confusionMatrixOfClassifier truth pred).accuracy =
      ProbabilityTheory.classificationAccuracy Finset.univ truth pred := by
  rw [ConfusionMatrix.accuracy_def, classificationAccuracy_apply,
    total_confusionMatrixOfClassifier, Finset.card_univ, ← Nat.cast_add,
    tp_add_tn_confusionMatrixOfClassifier]

end EmpiricalClassifier

/-! ### Concrete Balanced, Imbalanced, and Guard-Sharpness Witnesses -/

section Witnesses

/-- Nontrivial balanced confusion matrix witness `(4, 1, 2, 3)` verifying exact metric values and
coincidence `balancedAccuracy = accuracy`. -/
theorem exists_nontrivial_balanced_confusionMatrix :
    ∃ cm : ConfusionMatrix,
      0 < cm.posTotal ∧ cm.posTotal = cm.negTotal ∧
      cm.accuracy = 7 / 10 ∧ cm.truePositiveRate = 4 / 5 ∧
      cm.trueNegativeRate = 3 / 5 ∧ cm.falsePositiveRate = 2 / 5 ∧
      cm.falseNegativeRate = 1 / 5 ∧ cm.balancedAccuracy = 7 / 10 ∧
      cm.precision = 2 / 3 ∧ cm.f1Score = 8 / 11 ∧
      cm.balancedAccuracy = cm.accuracy := by
  refine ⟨⟨4, 1, 2, 3⟩, by decide, by decide, ?_⟩
  norm_num

/-- Nontrivial strictly positive imbalanced confusion matrix witness `(1, 1, 1, 7)` demonstrating
strict separation `balancedAccuracy ≠ accuracy` (`11 / 16 < 4 / 5`). -/
theorem exists_nontrivial_imbalanced_confusionMatrix :
    ∃ cm : ConfusionMatrix,
      0 < cm.tp ∧ 0 < cm.fn ∧ 0 < cm.fp ∧ 0 < cm.tn ∧
      cm.posTotal ≠ cm.negTotal ∧
      cm.accuracy = 4 / 5 ∧ cm.truePositiveRate = 1 / 2 ∧
      cm.trueNegativeRate = 7 / 8 ∧ cm.falsePositiveRate = 1 / 8 ∧
      cm.falseNegativeRate = 1 / 2 ∧ cm.balancedAccuracy = 11 / 16 ∧
      cm.precision = 1 / 2 ∧ cm.f1Score = 1 / 2 ∧
      cm.balancedAccuracy ≠ cm.accuracy ∧ cm.balancedAccuracy < cm.accuracy := by
  refine ⟨⟨1, 1, 1, 7⟩, by decide, by decide, by decide, by decide, by decide, ?_⟩
  norm_num

/-- Concrete empirical classifier witness on `Fin 5` exhibiting `confusionMatrixOfClassifier` and
matching `ProbabilityTheory.classificationAccuracy`. -/
theorem exists_nontrivial_confusionMatrixOfClassifier :
    ∃ (truth pred : Fin 5 → Bool),
      confusionMatrixOfClassifier truth pred = ⟨1, 1, 1, 2⟩ ∧
      (confusionMatrixOfClassifier truth pred).accuracy = 3 / 5 ∧
      (confusionMatrixOfClassifier truth pred).balancedAccuracy = 7 / 12 ∧
      ProbabilityTheory.classificationAccuracy Finset.univ truth pred = 3 / 5 := by
  let truth : Fin 5 → Bool := ![true, true, false, false, false]
  let pred : Fin 5 → Bool := ![true, false, true, false, false]
  have hcm : confusionMatrixOfClassifier truth pred = ⟨1, 1, 1, 2⟩ := by
    ext <;> decide
  refine ⟨truth, pred, hcm, ?_, ?_, ?_⟩
  · rw [hcm]; norm_num
  · rw [hcm]; norm_num
  · rw [← accuracy_confusionMatrixOfClassifier_eq, hcm]; norm_num

/-- Sharpness witnesses showing that the positivity guards on `total`, `posTotal`, and `negTotal`
cannot be dropped from `accuracy_eq_one_iff`, `truePositiveRate_add_falseNegativeRate`, and
`balancedAccuracy_eq_one_iff`. -/
theorem exists_confusionMatrix_guard_sharpness :
    (∃ cm : ConfusionMatrix, cm.total = 0 ∧ cm.fp = 0 ∧ cm.fn = 0 ∧ cm.accuracy ≠ 1) ∧
    (∃ cm : ConfusionMatrix,
      cm.posTotal = 0 ∧ 0 < cm.negTotal ∧ cm.fp = 0 ∧ cm.fn = 0 ∧
      cm.truePositiveRate + cm.falseNegativeRate ≠ 1 ∧ cm.balancedAccuracy ≠ 1) := by
  refine ⟨⟨⟨0, 0, 0, 0⟩, by decide, by decide, by decide, by norm_num⟩,
    ⟨⟨0, 0, 0, 1⟩, by decide, by decide, by decide, by decide, by norm_num, by norm_num⟩⟩

end Witnesses

end ProbabilityTheory
