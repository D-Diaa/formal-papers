module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Binary Confusion-Matrix Classification Metrics

Reusable statistical infrastructure for confusion-matrix binary classification metrics over `ℝ`:
accuracy ($\mathrm{AC}$), precision ($\mathrm{PR}$), recall ($\mathrm{RE}$), and Matthews
correlation coefficient ($\mathrm{MCC}$), together with exact range bounds ($\mathrm{AC},
\mathrm{PR}, \mathrm{RE} \in [0, 1]$ and $\mathrm{MCC} \in [-1, 1]$), boundary characterizations,
and label-swap symmetry.

## Main declarations

- **Confusion-matrix metrics**: `Statistics.binaryAccuracy`, `Statistics.binaryPrecision`,
  `Statistics.binaryRecall`, `Statistics.matthewsCorrCoeff`.
- **Range bounds and characterizations**:
  `Statistics.binaryAccuracy_mem_Icc`, `Statistics.binaryAccuracy_eq_one_iff`,
  `Statistics.binaryAccuracy_eq_zero_iff`, `Statistics.binaryPrecision_mem_Icc`,
  `Statistics.binaryPrecision_eq_one_iff`, `Statistics.binaryRecall_mem_Icc`,
  `Statistics.binaryRecall_eq_one_iff`, `Statistics.matthews_denom_sub_sq_num`,
  `Statistics.matthewsCorrCoeff_mem_Icc`,
  `Statistics.matthewsCorrCoeff_eq_one_of_perfect`,
  `Statistics.matthewsCorrCoeff_eq_neg_one_of_inverted`,
  `Statistics.matthewsCorrCoeff_swap_classes`,
  `Statistics.matthewsCorrCoeff_flip_pred`.
-/

namespace Statistics

/-! ### Confusion-matrix binary classification metrics -/

section Definitions

/-- Binary classification accuracy
$\mathrm{AC} = \frac{\mathrm{TP} + \mathrm{TN}}{\mathrm{TP} + \mathrm{TN} + \mathrm{FP} +
\mathrm{FN}}$. -/
@[expose] public noncomputable def binaryAccuracy (tp tn fp fn : ℝ) : ℝ :=
  (tp + tn) / (tp + tn + fp + fn)

/-- Definitional equality for `binaryAccuracy`. -/
public theorem binaryAccuracy_def (tp tn fp fn : ℝ) :
    binaryAccuracy tp tn fp fn = (tp + tn) / (tp + tn + fp + fn) := rfl

/-- Binary classification precision (positive predictive value)
$\mathrm{PR} = \frac{\mathrm{TP}}{\mathrm{TP} + \mathrm{FP}}$. -/
@[expose] public noncomputable def binaryPrecision (tp fp : ℝ) : ℝ :=
  tp / (tp + fp)

/-- Definitional equality for `binaryPrecision`. -/
public theorem binaryPrecision_def (tp fp : ℝ) :
    binaryPrecision tp fp = tp / (tp + fp) := rfl

/-- Binary classification recall (sensitivity / true positive rate)
$\mathrm{RE} = \frac{\mathrm{TP}}{\mathrm{TP} + \mathrm{FN}}$. -/
@[expose] public noncomputable def binaryRecall (tp fn : ℝ) : ℝ :=
  tp / (tp + fn)

/-- Definitional equality for `binaryRecall`. -/
public theorem binaryRecall_def (tp fn : ℝ) :
    binaryRecall tp fn = tp / (tp + fn) := rfl

/-- Matthews correlation coefficient (phi coefficient)
$\mathrm{MCC} = \frac{\mathrm{TP}\cdot\mathrm{TN} - \mathrm{FP}\cdot\mathrm{FN}}
{\sqrt{(\mathrm{TP}+\mathrm{FP})(\mathrm{TP}+\mathrm{FN})(\mathrm{TN}+\mathrm{FP})
(\mathrm{TN}+\mathrm{FN})}}$. -/
@[expose] public noncomputable def matthewsCorrCoeff (tp tn fp fn : ℝ) : ℝ :=
  (tp * tn - fp * fn) /
    Real.sqrt ((tp + fp) * (tp + fn) * (tn + fp) * (tn + fn))

/-- Definitional equality for `matthewsCorrCoeff`. -/
public theorem matthewsCorrCoeff_def (tp tn fp fn : ℝ) :
    matthewsCorrCoeff tp tn fp fn =
      (tp * tn - fp * fn) /
        Real.sqrt ((tp + fp) * (tp + fn) * (tn + fp) * (tn + fn)) := rfl

/-- Zero true and false positives give `binaryAccuracy 0 tn 0 fn = tn / (tn + fn)`. -/
@[simp]
public theorem binaryAccuracy_zero_left (tn fn : ℝ) :
    binaryAccuracy 0 tn 0 fn = tn / (tn + fn) := by
  simp [binaryAccuracy_def]

/-- Zero true positives give `binaryPrecision 0 fp = 0`. -/
@[simp]
public theorem binaryPrecision_zero_left (fp : ℝ) :
    binaryPrecision 0 fp = 0 := by
  simp [binaryPrecision_def]

/-- Zero true positives give `binaryRecall 0 fn = 0`. -/
@[simp]
public theorem binaryRecall_zero_left (fn : ℝ) :
    binaryRecall 0 fn = 0 := by
  simp [binaryRecall_def]

/-- Zero true and false positives give `matthewsCorrCoeff 0 tn 0 fn = 0`. -/
@[simp]
public theorem matthewsCorrCoeff_zero_tp_fp (tn fn : ℝ) :
    matthewsCorrCoeff 0 tn 0 fn = 0 := by
  simp [matthewsCorrCoeff_def]

end Definitions

/-! ### Range bounds and characterizations -/

section Bounds

/-- For nonnegative confusion counts, binary accuracy is nonnegative. -/
theorem binaryAccuracy_nonneg {tp tn fp fn : ℝ}
    (htp : 0 ≤ tp) (htn : 0 ≤ tn) (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) :
    0 ≤ binaryAccuracy tp tn fp fn := by
  rw [binaryAccuracy_def]
  exact div_nonneg (by linarith) (by linarith)

/-- For nonnegative confusion counts, binary accuracy is at most `1`. -/
theorem binaryAccuracy_le_one {tp tn fp fn : ℝ}
    (htp : 0 ≤ tp) (htn : 0 ≤ tn) (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) :
    binaryAccuracy tp tn fp fn ≤ 1 := by
  rw [binaryAccuracy_def]
  by_cases hden : tp + tn + fp + fn = 0
  · rw [hden, div_zero]
    exact zero_le_one
  · have hpos : 0 < tp + tn + fp + fn := lt_of_le_of_ne (by linarith) (Ne.symm hden)
    exact (div_le_one hpos).mpr (by linarith)

/-- For nonnegative confusion counts, binary accuracy lies in `[0, 1]`. -/
theorem binaryAccuracy_mem_Icc {tp tn fp fn : ℝ}
    (htp : 0 ≤ tp) (htn : 0 ≤ tn) (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) :
    binaryAccuracy tp tn fp fn ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨binaryAccuracy_nonneg htp htn hfp hfn, binaryAccuracy_le_one htp htn hfp hfn⟩

/-- When total sample count is positive, accuracy equals `1` if and only if both `fp = 0` and
`fn = 0`. -/
theorem binaryAccuracy_eq_one_iff {tp tn fp fn : ℝ}
    (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) (htot : 0 < tp + tn + fp + fn) :
    binaryAccuracy tp tn fp fn = 1 ↔ fp = 0 ∧ fn = 0 := by
  rw [binaryAccuracy_def, div_eq_one_iff_eq (ne_of_gt htot)]
  constructor
  · intro h
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-- When total sample count is positive, accuracy equals `0` if and only if both `tp = 0` and
`tn = 0`. -/
theorem binaryAccuracy_eq_zero_iff {tp tn fp fn : ℝ}
    (htp : 0 ≤ tp) (htn : 0 ≤ tn) (htot : 0 < tp + tn + fp + fn) :
    binaryAccuracy tp tn fp fn = 0 ↔ tp = 0 ∧ tn = 0 := by
  rw [binaryAccuracy_def, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact ⟨by linarith, by linarith⟩
    · linarith
  · rintro ⟨rfl, rfl⟩
    left
    ring

/-- For nonnegative `tp, fp`, binary precision lies in `[0, 1]`. -/
theorem binaryPrecision_mem_Icc {tp fp : ℝ} (htp : 0 ≤ tp) (hfp : 0 ≤ fp) :
    binaryPrecision tp fp ∈ Set.Icc (0 : ℝ) 1 := by
  rw [binaryPrecision_def]
  refine ⟨div_nonneg htp (by linarith), ?_⟩
  by_cases hden : tp + fp = 0
  · rw [hden, div_zero]
    exact zero_le_one
  · have hpos : 0 < tp + fp := lt_of_le_of_ne (by linarith) (Ne.symm hden)
    exact (div_le_one hpos).mpr (by linarith)

/-- When `0 < tp + fp`, precision equals `1` if and only if `fp = 0`. -/
theorem binaryPrecision_eq_one_iff {tp fp : ℝ} (hpos : 0 < tp + fp) :
    binaryPrecision tp fp = 1 ↔ fp = 0 := by
  rw [binaryPrecision_def, div_eq_one_iff_eq (ne_of_gt hpos)]
  constructor <;> intro h <;> linarith

/-- For nonnegative `tp, fn`, binary recall lies in `[0, 1]`. -/
theorem binaryRecall_mem_Icc {tp fn : ℝ} (htp : 0 ≤ tp) (hfn : 0 ≤ fn) :
    binaryRecall tp fn ∈ Set.Icc (0 : ℝ) 1 := by
  simpa [binaryRecall_def, binaryPrecision_def] using binaryPrecision_mem_Icc htp hfn

/-- When `0 < tp + fn`, recall equals `1` if and only if `fn = 0`. -/
theorem binaryRecall_eq_one_iff {tp fn : ℝ} (hpos : 0 < tp + fn) :
    binaryRecall tp fn = 1 ↔ fn = 0 := by
  simpa [binaryRecall_def, binaryPrecision_def] using binaryPrecision_eq_one_iff hpos

private lemma matthews_denom_sub_sq_num (tp tn fp fn : ℝ) :
    (tp + fp) * (tp + fn) * (tn + fp) * (tn + fn) - (tp * tn - fp * fn) ^ 2 =
      (tp + tn + fp + fn) * (tp * tn * fp + tp * tn * fn + tp * fp * fn + tn * fp * fn) := by
  ring

/-- For nonnegative confusion counts, `|TP * TN - FP * FN|` is bounded above by
`√((TP + FP)(TP + FN)(TN + FP)(TN + FN))`. -/
theorem abs_num_le_sqrt_matthews_denom {tp tn fp fn : ℝ}
    (htp : 0 ≤ tp) (htn : 0 ≤ tn) (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) :
    |tp * tn - fp * fn| ≤ Real.sqrt ((tp + fp) * (tp + fn) * (tn + fp) * (tn + fn)) := by
  have hsq : (tp * tn - fp * fn) ^ 2 ≤ (tp + fp) * (tp + fn) * (tn + fp) * (tn + fn) := by
    have hdiff :
        0 ≤ (tp + tn + fp + fn) * (tp * tn * fp + tp * tn * fn + tp * fp * fn + tn * fp * fn) := by
      positivity
    linarith [matthews_denom_sub_sq_num tp tn fp fn]
  calc
    |tp * tn - fp * fn| = Real.sqrt ((tp * tn - fp * fn) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((tp + fp) * (tp + fn) * (tn + fp) * (tn + fn)) := Real.sqrt_le_sqrt hsq

/-- For nonnegative confusion counts, `|MCC| ≤ 1`. -/
theorem abs_matthewsCorrCoeff_le_one {tp tn fp fn : ℝ}
    (htp : 0 ≤ tp) (htn : 0 ≤ tn) (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) :
    |matthewsCorrCoeff tp tn fp fn| ≤ 1 := by
  rw [matthewsCorrCoeff_def, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  set d := Real.sqrt ((tp + fp) * (tp + fn) * (tn + fp) * (tn + fn))
  by_cases hd : d = 0
  · rw [hd, div_zero]
    exact zero_le_one
  · have hdpos : 0 < d := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hd)
    exact (div_le_one hdpos).mpr (abs_num_le_sqrt_matthews_denom htp htn hfp hfn)

/-- For nonnegative confusion counts, the Matthews correlation coefficient lies in `[-1, 1]`. -/
theorem matthewsCorrCoeff_mem_Icc {tp tn fp fn : ℝ}
    (htp : 0 ≤ tp) (htn : 0 ≤ tn) (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) :
    matthewsCorrCoeff tp tn fp fn ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (abs_matthewsCorrCoeff_le_one htp htn hfp hfn)

/-- A perfect binary classifier (`fp = fn = 0` with `tp > 0` and `tn > 0`) has `MCC = 1`. -/
theorem matthewsCorrCoeff_eq_one_of_perfect {tp tn : ℝ} (htp : 0 < tp) (htn : 0 < tn) :
    matthewsCorrCoeff tp tn 0 0 = 1 := by
  rw [matthewsCorrCoeff_def]
  have hprod : (tp + 0) * (tp + 0) * (tn + 0) * (tn + 0) = (tp * tn) ^ 2 := by ring
  rw [hprod, Real.sqrt_sq (le_of_lt (mul_pos htp htn))]
  have hne : tp * tn ≠ 0 := ne_of_gt (mul_pos htp htn)
  field_simp [hne]
  ring

/-- A completely inverted binary classifier (`tp = tn = 0` with `fp > 0` and `fn > 0`) has
`MCC = -1`. -/
theorem matthewsCorrCoeff_eq_neg_one_of_inverted {fp fn : ℝ} (hfp : 0 < fp) (hfn : 0 < fn) :
    matthewsCorrCoeff 0 0 fp fn = -1 := by
  rw [matthewsCorrCoeff_def]
  have hprod : (0 + fp) * (0 + fn) * (0 + fp) * (0 + fn) = (fp * fn) ^ 2 := by ring
  rw [hprod, Real.sqrt_sq (le_of_lt (mul_pos hfp hfn))]
  have hne : fp * fn ≠ 0 := ne_of_gt (mul_pos hfp hfn)
  field_simp [hne]
  ring

/-- Swapping positive and negative classes leaves `MCC` invariant. -/
theorem matthewsCorrCoeff_swap_classes (tp tn fp fn : ℝ) :
    matthewsCorrCoeff tn tp fn fp = matthewsCorrCoeff tp tn fp fn := by
  rw [matthewsCorrCoeff_def, matthewsCorrCoeff_def]
  congr 1
  · ring
  · congr 1
    ring

/-- Inverting all predicted labels negates `MCC`. -/
theorem matthewsCorrCoeff_flip_pred (tp tn fp fn : ℝ) :
    matthewsCorrCoeff fn fp tn tp = -matthewsCorrCoeff tp tn fp fn := by
  rw [matthewsCorrCoeff_def, matthewsCorrCoeff_def, ← neg_div]
  congr 1
  · ring
  · congr 1
    ring

end Bounds

/-! ### Concrete witnesses -/

section Witnesses

/-- Concrete confusion-matrix witness with `(TP, TN, FP, FN) = (3, 3, 1, 1)`: accuracy, precision,
and recall equal `3 / 4`, while `MCC = 1 / 2`. -/
theorem confusion_metrics_witness_balanced :
    binaryAccuracy 3 3 1 1 = 3 / 4 ∧
      binaryPrecision 3 1 = 3 / 4 ∧
      binaryRecall 3 1 = 3 / 4 ∧
      matthewsCorrCoeff 3 3 1 1 = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [binaryAccuracy_def]; norm_num
  · rw [binaryPrecision_def]; norm_num
  · rw [binaryRecall_def]; norm_num
  · rw [matthewsCorrCoeff_def]
    have h : ((3 : ℝ) + 1) * (3 + 1) * (3 + 1) * (3 + 1) = (16 : ℝ) ^ 2 := by norm_num
    rw [h, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16)]
    norm_num

/-- Concrete independence witness `(TP, TN, FP, FN) = (2, 2, 2, 2)`: `MCC = 0` and `AC = 1 / 2`. -/
theorem confusion_metrics_witness_chance :
    binaryAccuracy 2 2 2 2 = 1 / 2 ∧ matthewsCorrCoeff 2 2 2 2 = 0 := by
  refine ⟨?_, ?_⟩
  · rw [binaryAccuracy_def]; norm_num
  · rw [matthewsCorrCoeff_def]; norm_num

end Witnesses

end Statistics
