module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Discrete Weighted Mean, Variance, and Shifted Gaussian Integrals

Discrete finite-support weighted mean and weighted variance of $f : \iota \to \mathbb{R}$ with
respect to weights $w : \iota \to \mathbb{R}$ on `[Fintype ι]`, their algebraic API (every division
identity explicitly guarded against $\sum_i w_i = 0$), exact Steiner parallel-axis / bias–variance
decompositions, measurability and continuity on $\{\sum_i w_i \ne 0\}$, exact shifted Gaussian
Bochner and `ENNReal.ofReal` Lebesgue integrals over $\mathbb{R}$, and `Fin 2` witnesses.

## Main declarations

- `PaperLib.ProbabilityTheory.weightedMean`, `PaperLib.ProbabilityTheory.weightedVar`: discrete
  weighted mean $\bar{f}_w = (\sum_i w_i f_i) / (\sum_i w_i)$ and variance
  $\mathrm{Var}_w(f) = (\sum_i w_i (f_i - \bar{f}_w)^2) / (\sum_i w_i)$, with `_def` and
  denominator-cleared identities `mul_weightedMean`, `sum_mul_sub_weightedMean`, `mul_weightedVar`.
- `weightedMean` API: `weightedMean_const`, `weightedMean_add`, `weightedMean_sub`,
  `weightedMean_neg`, `weightedMean_const_mul`, `weightedMean_add_const`,
  `weightedMean_scale_weights`, `weightedMean_eq_of_eq_zero_of_ne`.
- `weightedVar` API: `weightedVar_nonneg`, `weightedVar_const`, `weightedVar_add_const`,
  `weightedVar_const_mul`, `weightedVar_scale_weights`, `weightedVar_eq_zero_of_eq_zero_of_ne`,
  `weightedVar_eq_weightedMean_sq_sub_sq`, `weightedVar_eq_zero_iff`,
  `weightedVar_eq_zero_iff_exists_const`, `weightedVar_pos_iff`.
- Steiner / bias–variance decompositions: `sum_mul_add_sq_eq_weightedVar`, `sum_mul_mul_add_sq`.
- Measurability & continuity: `measurable_weightedMean`, `measurable_weightedVar`,
  `measurable_weightedMean_comp`, `measurable_weightedVar_comp`, `continuousOn_weightedMean`,
  `continuousOn_weightedVar`.
- Shifted Gaussian integrals (`0 < ∑ i, w i`): `integrable_exp_neg_half_sum_mul_add_sq`,
  `integrable_exp_neg_half_sum_mul_smul_add_sq`, `integral_exp_neg_half_sum_mul_add_sq`,
  `integral_exp_neg_half_sum_mul_smul_add_sq`, `lintegral_ofReal_exp_neg_half_sum_mul_add_sq`,
  `lintegral_ofReal_exp_neg_half_sum_mul_smul_add_sq`.
- `Fin 2` witnesses: `weightedMean_finTwo_equal_weights`, `weightedVar_finTwo_equal_weights`,
  `weightedVar_finTwo_equal_weights_pos`, `weightedVar_finTwo_const`,
  `weightedMean_finTwo_singleton`, `weightedVar_finTwo_singleton`.
-/

public section

noncomputable section

open Finset MeasureTheory

namespace PaperLib.ProbabilityTheory

section Definitions

variable {ι : Type*} [Fintype ι]

/-- Discrete finite-support weighted mean $(\sum_i w_i f_i) / (\sum_i w_i)$ of `f` with respect to
weights `w`. Totalized to `0` when $\sum_i w_i = 0$; all identities explicitly guard against zero
total weight. -/
def weightedMean (w f : ι → ℝ) : ℝ :=
  (∑ i, w i * f i) / (∑ i, w i)

/-- Discrete finite-support weighted variance $(\sum_i w_i (f_i - \bar{f}_w)^2) / (\sum_i w_i)$ of
`f` with respect to weights `w`. Totalized to `0` when $\sum_i w_i = 0$; all identities explicitly
guard against zero total weight. -/
def weightedVar (w f : ι → ℝ) : ℝ :=
  (∑ i, w i * (f i - weightedMean w f) ^ 2) / (∑ i, w i)

/-- Defining formula for `PaperLib.ProbabilityTheory.weightedMean`. -/
theorem weightedMean_def (w f : ι → ℝ) :
    weightedMean w f = (∑ i, w i * f i) / (∑ i, w i) := by rfl

/-- Defining formula for `PaperLib.ProbabilityTheory.weightedVar`. -/
theorem weightedVar_def (w f : ι → ℝ) :
    weightedVar w f = (∑ i, w i * (f i - weightedMean w f) ^ 2) / (∑ i, w i) := by rfl

/-- Clearing the denominator in `PaperLib.ProbabilityTheory.weightedMean` when
$\sum_i w_i \ne 0$. -/
theorem mul_weightedMean {w : ι → ℝ} (hw : ∑ i, w i ≠ 0) (f : ι → ℝ) :
    (∑ i, w i) * weightedMean w f = ∑ i, w i * f i := by
  rw [weightedMean_def, mul_div_cancel₀ _ hw]

/-- The weighted sum of centered deviations vanishes whenever $\sum_i w_i \ne 0$. -/
theorem sum_mul_sub_weightedMean {w : ι → ℝ} (hw : ∑ i, w i ≠ 0) (f : ι → ℝ) :
    ∑ i, w i * (f i - weightedMean w f) = 0 := by
  calc
    ∑ i, w i * (f i - weightedMean w f)
        = ∑ i, (w i * f i - w i * weightedMean w f) := sum_congr rfl fun i _ ↦ by ring
    _ = (∑ i, w i * f i) - (∑ i, w i) * weightedMean w f := by rw [sum_sub_distrib, ← sum_mul]
    _ = 0 := by rw [mul_weightedMean hw f, sub_self]

/-- Clearing the denominator in `PaperLib.ProbabilityTheory.weightedVar` when $\sum_i w_i \ne 0$. -/
theorem mul_weightedVar {w : ι → ℝ} (hw : ∑ i, w i ≠ 0) (f : ι → ℝ) :
    (∑ i, w i) * weightedVar w f = ∑ i, w i * (f i - weightedMean w f) ^ 2 := by
  rw [weightedVar_def, mul_div_cancel₀ _ hw]

end Definitions

section MeanAPI

variable {ι : Type*} [Fintype ι]

/-- The weighted mean of a constant function equals that constant whenever $\sum_i w_i \ne 0$. -/
@[simp]
theorem weightedMean_const {w : ι → ℝ} (hw : ∑ i, w i ≠ 0) (c : ℝ) :
    weightedMean w (fun _ ↦ c) = c := by
  rw [weightedMean_def, ← sum_mul, mul_div_cancel_left₀ c hw]

/-- Additivity of `PaperLib.ProbabilityTheory.weightedMean` when $\sum_i w_i \ne 0$. -/
theorem weightedMean_add {w : ι → ℝ} (hw : ∑ i, w i ≠ 0) (f g : ι → ℝ) :
    weightedMean w (fun i ↦ f i + g i) = weightedMean w f + weightedMean w g := by
  apply mul_left_cancel₀ hw
  rw [mul_add, mul_weightedMean hw, mul_weightedMean hw, mul_weightedMean hw, ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by ring

/-- Subtractivity of `PaperLib.ProbabilityTheory.weightedMean` when $\sum_i w_i \ne 0$. -/
theorem weightedMean_sub {w : ι → ℝ} (hw : ∑ i, w i ≠ 0) (f g : ι → ℝ) :
    weightedMean w (fun i ↦ f i - g i) = weightedMean w f - weightedMean w g := by
  apply mul_left_cancel₀ hw
  rw [mul_sub, mul_weightedMean hw, mul_weightedMean hw, mul_weightedMean hw, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ ↦ by ring

/-- Negation property of `PaperLib.ProbabilityTheory.weightedMean` when $\sum_i w_i \ne 0$. -/
theorem weightedMean_neg {w : ι → ℝ} (hw : ∑ i, w i ≠ 0) (f : ι → ℝ) :
    weightedMean w (fun i ↦ -f i) = -weightedMean w f := by
  apply mul_left_cancel₀ hw
  rw [mul_neg, mul_weightedMean hw, mul_weightedMean hw, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ ↦ by ring

/-- Homogeneity of `PaperLib.ProbabilityTheory.weightedMean` when $\sum_i w_i \ne 0$. -/
theorem weightedMean_const_mul {w : ι → ℝ} (hw : ∑ i, w i ≠ 0) (c : ℝ) (f : ι → ℝ) :
    weightedMean w (fun i ↦ c * f i) = c * weightedMean w f := by
  apply mul_left_cancel₀ hw
  rw [mul_left_comm, mul_weightedMean hw, mul_weightedMean hw, mul_sum]
  exact sum_congr rfl fun i _ ↦ by ring

/-- Translation equivariance of `PaperLib.ProbabilityTheory.weightedMean` when
$\sum_i w_i \ne 0$. -/
theorem weightedMean_add_const {w : ι → ℝ} (hw : ∑ i, w i ≠ 0) (f : ι → ℝ) (c : ℝ) :
    weightedMean w (fun i ↦ f i + c) = weightedMean w f + c := by
  rw [weightedMean_add hw f (fun _ ↦ c), weightedMean_const hw c]

/-- Scale invariance of `PaperLib.ProbabilityTheory.weightedMean` under multiplying weights by
`a ≠ 0`. -/
theorem weightedMean_scale_weights {w : ι → ℝ} (hw : ∑ i, w i ≠ 0) {a : ℝ} (ha : a ≠ 0)
    (f : ι → ℝ) :
    weightedMean (fun i ↦ a * w i) f = weightedMean w f := by
  have haw : ∑ i, a * w i ≠ 0 := by rw [← mul_sum]; exact mul_ne_zero ha hw
  apply mul_left_cancel₀ haw
  rw [mul_weightedMean haw f, ← mul_sum, mul_assoc, mul_weightedMean hw f, mul_sum]
  exact sum_congr rfl fun i _ ↦ by ring

/-- If `w` is supported on a single index `i₀` with `w i₀ ≠ 0`, then `weightedMean w f = f i₀`. -/
theorem weightedMean_eq_of_eq_zero_of_ne {w : ι → ℝ} {i₀ : ι} (hw₀ : w i₀ ≠ 0)
    (hsupp : ∀ i, i ≠ i₀ → w i = 0) (f : ι → ℝ) :
    weightedMean w f = f i₀ := by
  have hsum_w : ∑ i, w i = w i₀ :=
    sum_eq_single i₀ (fun i _ hi ↦ hsupp i hi) (fun h ↦ absurd (mem_univ i₀) h)
  have hsum_wf : ∑ i, w i * f i = w i₀ * f i₀ :=
    sum_eq_single i₀ (fun i _ hi ↦ by rw [hsupp i hi, zero_mul]) (fun h ↦ absurd (mem_univ i₀) h)
  rw [weightedMean_def, hsum_w, hsum_wf, mul_div_cancel_left₀ _ hw₀]

end MeanAPI

section VarianceAPI

variable {ι : Type*} [Fintype ι]

/-- Nonnegativity of `PaperLib.ProbabilityTheory.weightedVar` for nonnegative weights with
$0 < \sum_i w_i$. -/
theorem weightedVar_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hZ : 0 < ∑ i, w i) (f : ι → ℝ) :
    0 ≤ weightedVar w f := by
  rw [weightedVar_def]
  exact div_nonneg (sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)) hZ.le

/-- The weighted variance of a constant function vanishes whenever $\sum_i w_i \ne 0$. -/
@[simp]
theorem weightedVar_const {w : ι → ℝ} (hw : ∑ i, w i ≠ 0) (c : ℝ) :
    weightedVar w (fun _ ↦ c) = 0 := by
  rw [weightedVar_def, weightedMean_const hw c]; simp

/-- Translation invariance of `PaperLib.ProbabilityTheory.weightedVar` whenever
$\sum_i w_i \ne 0$. -/
theorem weightedVar_add_const {w : ι → ℝ} (hw : ∑ i, w i ≠ 0) (f : ι → ℝ) (c : ℝ) :
    weightedVar w (fun i ↦ f i + c) = weightedVar w f := by
  rw [weightedVar_def, weightedVar_def, weightedMean_add_const hw f c]
  congr 1; exact sum_congr rfl fun i _ ↦ by ring

/-- Quadratic homogeneity of `PaperLib.ProbabilityTheory.weightedVar` whenever
$\sum_i w_i \ne 0$. -/
theorem weightedVar_const_mul {w : ι → ℝ} (hw : ∑ i, w i ≠ 0) (c : ℝ) (f : ι → ℝ) :
    weightedVar w (fun i ↦ c * f i) = c ^ 2 * weightedVar w f := by
  apply mul_left_cancel₀ hw
  rw [mul_left_comm, mul_weightedVar hw, mul_weightedVar hw, weightedMean_const_mul hw, mul_sum]
  exact sum_congr rfl fun i _ ↦ by ring

/-- Scale invariance of `PaperLib.ProbabilityTheory.weightedVar` under multiplying weights by
`a ≠ 0`. -/
theorem weightedVar_scale_weights {w : ι → ℝ} (hw : ∑ i, w i ≠ 0) {a : ℝ} (ha : a ≠ 0)
    (f : ι → ℝ) :
    weightedVar (fun i ↦ a * w i) f = weightedVar w f := by
  have haw : ∑ i, a * w i ≠ 0 := by rw [← mul_sum]; exact mul_ne_zero ha hw
  apply mul_left_cancel₀ haw
  rw [mul_weightedVar haw f, ← mul_sum, mul_assoc, mul_weightedVar hw f,
    weightedMean_scale_weights hw ha f, mul_sum]
  exact sum_congr rfl fun i _ ↦ by ring

/-- If `w` is supported on a single index `i₀` with `w i₀ ≠ 0`, then `weightedVar w f = 0`. -/
theorem weightedVar_eq_zero_of_eq_zero_of_ne {w : ι → ℝ} {i₀ : ι} (hw₀ : w i₀ ≠ 0)
    (hsupp : ∀ i, i ≠ i₀ → w i = 0) (f : ι → ℝ) :
    weightedVar w f = 0 := by
  have hsum_w : ∑ i, w i = w i₀ :=
    sum_eq_single i₀ (fun i _ hi ↦ hsupp i hi) (fun h ↦ absurd (mem_univ i₀) h)
  rw [weightedVar_def, weightedMean_eq_of_eq_zero_of_ne hw₀ hsupp f, hsum_w]
  have hnum : ∑ i, w i * (f i - f i₀) ^ 2 = 0 := sum_eq_zero fun i _ ↦ by
    by_cases hi : i = i₀
    · subst hi; simp
    · rw [hsupp i hi, zero_mul]
  rw [hnum, zero_div]

/-- Exact bias–variance / Steiner parallel-axis decomposition: for any real weights `w` with
$\sum_i w_i \ne 0$ and any shift $c \in \mathbb{R}$,
$\sum_i w_i (f_i + c)^2 = (\sum_i w_i) \mathrm{Var}_w(f) + (\sum_i w_i) (\bar{f}_w + c)^2$. -/
theorem sum_mul_add_sq_eq_weightedVar {w : ι → ℝ} (hw : ∑ i, w i ≠ 0) (f : ι → ℝ) (c : ℝ) :
    ∑ i, w i * (f i + c) ^ 2 =
      (∑ i, w i) * weightedVar w f + (∑ i, w i) * (weightedMean w f + c) ^ 2 := by
  have hcross : ∑ i, w i * (f i - weightedMean w f) = 0 := sum_mul_sub_weightedMean hw f
  calc
    ∑ i, w i * (f i + c) ^ 2
        = ∑ i, (w i * (f i - weightedMean w f) ^ 2 +
            2 * (weightedMean w f + c) * (w i * (f i - weightedMean w f)) +
            w i * (weightedMean w f + c) ^ 2) := sum_congr rfl fun i _ ↦ by ring
    _ = (∑ i, w i * (f i - weightedMean w f) ^ 2) +
          2 * (weightedMean w f + c) * (∑ i, w i * (f i - weightedMean w f)) +
          (∑ i, w i) * (weightedMean w f + c) ^ 2 := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
    _ = (∑ i, w i) * weightedVar w f + (∑ i, w i) * (weightedMean w f + c) ^ 2 := by
          rw [hcross, mul_zero, add_zero, mul_weightedVar hw f]

/-- Scaled bias–variance / Steiner parallel-axis decomposition for
$\sum_i w_i (\varepsilon f_i + c)^2$ whenever $\sum_i w_i \ne 0$. -/
theorem sum_mul_mul_add_sq {w : ι → ℝ} (hw : ∑ i, w i ≠ 0) (f : ι → ℝ) (ε c : ℝ) :
    ∑ i, w i * (ε * f i + c) ^ 2 =
      (∑ i, w i) * ε ^ 2 * weightedVar w f + (∑ i, w i) * (ε * weightedMean w f + c) ^ 2 := by
  have h := sum_mul_add_sq_eq_weightedVar hw (fun i ↦ ε * f i) c
  rw [weightedVar_const_mul hw ε f, weightedMean_const_mul hw ε f, ← mul_assoc] at h
  exact h

/-- Second-moment formula $\mathrm{Var}_w(f) = \overline{f^2}_w - \bar{f}_w^2$ whenever
$\sum_i w_i \ne 0$. -/
theorem weightedVar_eq_weightedMean_sq_sub_sq {w : ι → ℝ} (hw : ∑ i, w i ≠ 0) (f : ι → ℝ) :
    weightedVar w f = weightedMean w (fun i ↦ f i ^ 2) - weightedMean w f ^ 2 := by
  have h := sum_mul_add_sq_eq_weightedVar hw f 0
  simp only [add_zero] at h
  apply mul_left_cancel₀ hw
  rw [mul_sub, mul_weightedMean hw (fun i ↦ f i ^ 2)]
  linarith

/-- Vanishing criterion: for nonnegative weights with $0 < \sum_i w_i$, $\mathrm{Var}_w(f) = 0$
iff $f_i = \bar{f}_w$ whenever $w_i \ne 0$. -/
theorem weightedVar_eq_zero_iff {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hZ : 0 < ∑ i, w i) (f : ι → ℝ) :
    weightedVar w f = 0 ↔ ∀ i, w i ≠ 0 → f i = weightedMean w f := by
  rw [weightedVar_def, div_eq_zero_iff]
  simp only [hZ.ne', or_false]
  rw [sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _))]
  constructor
  · intro h i hwi
    rcases mul_eq_zero.mp (h i (mem_univ i)) with h0 | hsq
    · exact absurd h0 hwi
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h i _
    by_cases hwi : w i = 0
    · simp [hwi]
    · simp [h i hwi]

/-- Constant-on-support characterization of zero weighted variance. -/
theorem weightedVar_eq_zero_iff_exists_const {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hZ : 0 < ∑ i, w i)
    (f : ι → ℝ) :
    weightedVar w f = 0 ↔ ∃ c : ℝ, ∀ i, w i ≠ 0 → f i = c := by
  constructor
  · exact fun h ↦ ⟨weightedMean w f, (weightedVar_eq_zero_iff hw hZ f).mp h⟩
  · rintro ⟨c, hc⟩
    have hsum : ∑ i, w i * f i = (∑ i, w i) * c := by
      rw [sum_mul]
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases hwi : w i = 0
      · simp [hwi]
      · rw [hc i hwi]
    have hmean : weightedMean w f = c := by
      rw [weightedMean_def, hsum, mul_div_cancel_left₀ c hZ.ne']
    rw [weightedVar_eq_zero_iff hw hZ f, hmean]
    exact hc

/-- Strict positivity criterion for `PaperLib.ProbabilityTheory.weightedVar`. -/
theorem weightedVar_pos_iff {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hZ : 0 < ∑ i, w i) (f : ι → ℝ) :
    0 < weightedVar w f ↔ ∃ i, w i ≠ 0 ∧ f i ≠ weightedMean w f := by
  rw [lt_iff_le_and_ne, ne_comm, ne_eq, weightedVar_eq_zero_iff hw hZ f]
  simp only [weightedVar_nonneg hw hZ f, true_and]
  push Not; rfl

end VarianceAPI

section MeasurabilityAndContinuity

variable {ι : Type*} [Fintype ι]

/-- Joint measurability of `PaperLib.ProbabilityTheory.weightedMean` on
$(\iota \to \mathbb{R}) \times (\iota \to \mathbb{R})$. -/
theorem measurable_weightedMean :
    Measurable (fun p : (ι → ℝ) × (ι → ℝ) ↦ weightedMean p.1 p.2) := by
  simp_rw [weightedMean_def]
  exact (Finset.measurable_sum univ fun i _ ↦ ((measurable_pi_apply i).comp measurable_fst).mul
    ((measurable_pi_apply i).comp measurable_snd)).div
    (Finset.measurable_sum univ fun i _ ↦ (measurable_pi_apply i).comp measurable_fst)

/-- Joint measurability of `PaperLib.ProbabilityTheory.weightedVar` on
$(\iota \to \mathbb{R}) \times (\iota \to \mathbb{R})$. -/
theorem measurable_weightedVar :
    Measurable (fun p : (ι → ℝ) × (ι → ℝ) ↦ weightedVar p.1 p.2) := by
  simp_rw [weightedVar_def]
  exact (Finset.measurable_sum univ fun i _ ↦ ((measurable_pi_apply i).comp measurable_fst).mul
    ((((measurable_pi_apply i).comp measurable_snd).sub measurable_weightedMean).pow_const 2)).div
    (Finset.measurable_sum univ fun i _ ↦ (measurable_pi_apply i).comp measurable_fst)

/-- Composition measurability rule for `PaperLib.ProbabilityTheory.weightedMean`. -/
@[fun_prop]
theorem measurable_weightedMean_comp {Ω : Type*} [MeasurableSpace Ω] {w f : Ω → ι → ℝ}
    (hw : Measurable w) (hf : Measurable f) :
    Measurable (fun ω ↦ weightedMean (w ω) (f ω)) :=
  measurable_weightedMean.comp (hw.prodMk hf)

/-- Composition measurability rule for `PaperLib.ProbabilityTheory.weightedVar`. -/
@[fun_prop]
theorem measurable_weightedVar_comp {Ω : Type*} [MeasurableSpace Ω] {w f : Ω → ι → ℝ}
    (hw : Measurable w) (hf : Measurable f) :
    Measurable (fun ω ↦ weightedVar (w ω) (f ω)) :=
  measurable_weightedVar.comp (hw.prodMk hf)

/-- Joint continuity of `PaperLib.ProbabilityTheory.weightedMean` on the locus where
$\sum_i w_i \ne 0$. -/
theorem continuousOn_weightedMean :
    ContinuousOn (fun p : (ι → ℝ) × (ι → ℝ) ↦ weightedMean p.1 p.2) {p | ∑ i, p.1 i ≠ 0} := by
  simp_rw [weightedMean_def]
  exact (continuous_finsetSum univ fun i _ ↦ ((continuous_apply i).comp continuous_fst).mul
    ((continuous_apply i).comp continuous_snd)).continuousOn.div
    (continuous_finsetSum univ fun i _ ↦
      (continuous_apply i).comp continuous_fst).continuousOn fun _ hp ↦ hp

/-- Joint continuity of `PaperLib.ProbabilityTheory.weightedVar` on the locus where
$\sum_i w_i \ne 0$. -/
theorem continuousOn_weightedVar :
    ContinuousOn (fun p : (ι → ℝ) × (ι → ℝ) ↦ weightedVar p.1 p.2) {p | ∑ i, p.1 i ≠ 0} := by
  simp_rw [weightedVar_def]
  exact (continuousOn_finsetSum univ fun i _ ↦
    ((continuous_apply i).comp continuous_fst).continuousOn.mul
      ((((continuous_apply i).comp continuous_snd).continuousOn.sub
        continuousOn_weightedMean).pow 2)).div
    (continuous_finsetSum univ fun i _ ↦
      (continuous_apply i).comp continuous_fst).continuousOn fun _ hp ↦ hp

end MeasurabilityAndContinuity

section ShiftedGaussianIntegral

variable {ι : Type*} [Fintype ι]

private theorem exp_neg_half_sum_mul_add_sq_eq {w : ι → ℝ} (hw : ∑ i, w i ≠ 0) (f : ι → ℝ)
    (x : ℝ) :
    Real.exp (-(1 / 2) * ∑ i, w i * (f i + x) ^ 2) =
      Real.exp (-(∑ i, w i) / 2 * weightedVar w f) *
        Real.exp (-((∑ i, w i) / 2) * (x + weightedMean w f) ^ 2) := by
  rw [← Real.exp_add, sum_mul_add_sq_eq_weightedVar hw f x]; congr 1; ring

/-- Integrability of $x \mapsto \exp(-\frac{1}{2} \sum_i w_i (f_i + x)^2)$ on $\mathbb{R}$ whenever
$0 < \sum_i w_i$ (individual weights need not be nonnegative). -/
theorem integrable_exp_neg_half_sum_mul_add_sq {w : ι → ℝ} (hZ : 0 < ∑ i, w i) (f : ι → ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (-(1 / 2) * ∑ i, w i * (f i + x) ^ 2)) volume := by
  have hfun :
      (fun x : ℝ ↦ Real.exp (-(1 / 2) * ∑ i, w i * (f i + x) ^ 2)) =
        fun x : ℝ ↦ Real.exp (-(∑ i, w i) / 2 * weightedVar w f) *
          Real.exp (-((∑ i, w i) / 2) * (x + weightedMean w f) ^ 2) :=
    funext (exp_neg_half_sum_mul_add_sq_eq hZ.ne' f)
  rw [hfun]
  exact ((integrable_exp_neg_mul_sq (half_pos hZ)).comp_add_right (weightedMean w f)).const_mul _

/-- Integrability of $x \mapsto \exp(-\frac{1}{2} \sum_i w_i (\varepsilon f_i + x)^2)$ on
$\mathbb{R}$ whenever $0 < \sum_i w_i$. -/
theorem integrable_exp_neg_half_sum_mul_smul_add_sq {w : ι → ℝ} (hZ : 0 < ∑ i, w i)
    (f : ι → ℝ) (ε : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (-(1 / 2) * ∑ i, w i * (ε * f i + x) ^ 2)) volume :=
  integrable_exp_neg_half_sum_mul_add_sq hZ (fun i ↦ ε * f i)

/-- Exact shifted Gaussian Bochner integral over $\mathbb{R}$ whenever $0 < \sum_i w_i$. -/
theorem integral_exp_neg_half_sum_mul_add_sq {w : ι → ℝ} (hZ : 0 < ∑ i, w i) (f : ι → ℝ) :
    ∫ x : ℝ, Real.exp (-(1 / 2) * ∑ i, w i * (f i + x) ^ 2) =
      Real.sqrt (2 * Real.pi / (∑ i, w i)) * Real.exp (-(∑ i, w i) / 2 * weightedVar w f) := by
  calc
    ∫ x : ℝ, Real.exp (-(1 / 2) * ∑ i, w i * (f i + x) ^ 2)
        = ∫ x : ℝ, Real.exp (-(∑ i, w i) / 2 * weightedVar w f) *
            Real.exp (-((∑ i, w i) / 2) * (x + weightedMean w f) ^ 2) := by
          congr 1; exact funext (exp_neg_half_sum_mul_add_sq_eq hZ.ne' f)
    _ = Real.exp (-(∑ i, w i) / 2 * weightedVar w f) *
          ∫ x : ℝ, Real.exp (-((∑ i, w i) / 2) * (x + weightedMean w f) ^ 2) := by
          rw [integral_const_mul]
    _ = Real.exp (-(∑ i, w i) / 2 * weightedVar w f) *
          ∫ x : ℝ, Real.exp (-((∑ i, w i) / 2) * x ^ 2) := by
          rw [integral_add_right_eq_self
            (fun x : ℝ ↦ Real.exp (-((∑ i, w i) / 2) * x ^ 2)) (weightedMean w f)]
    _ = Real.exp (-(∑ i, w i) / 2 * weightedVar w f) *
          Real.sqrt (Real.pi / ((∑ i, w i) / 2)) := by rw [integral_gaussian]
    _ = Real.sqrt (2 * Real.pi / (∑ i, w i)) *
          Real.exp (-(∑ i, w i) / 2 * weightedVar w f) := by
          rw [mul_comm, div_div_eq_mul_div, mul_comm Real.pi 2]

/-- Exact scaled shifted Gaussian Bochner integral over $\mathbb{R}$ whenever $0 < \sum_i w_i$. -/
theorem integral_exp_neg_half_sum_mul_smul_add_sq {w : ι → ℝ} (hZ : 0 < ∑ i, w i) (f : ι → ℝ)
    (ε : ℝ) :
    ∫ x : ℝ, Real.exp (-(1 / 2) * ∑ i, w i * (ε * f i + x) ^ 2) =
      Real.sqrt (2 * Real.pi / (∑ i, w i)) *
        Real.exp (-(∑ i, w i) / 2 * ε ^ 2 * weightedVar w f) := by
  have h := integral_exp_neg_half_sum_mul_add_sq hZ (fun i ↦ ε * f i)
  rw [weightedVar_const_mul hZ.ne' ε f, ← mul_assoc] at h
  exact h

/-- `ENNReal.ofReal` Lebesgue integral companion to
`PaperLib.ProbabilityTheory.integral_exp_neg_half_sum_mul_add_sq`. -/
theorem lintegral_ofReal_exp_neg_half_sum_mul_add_sq {w : ι → ℝ} (hZ : 0 < ∑ i, w i) (f : ι → ℝ) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(1 / 2) * ∑ i, w i * (f i + x) ^ 2)) =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi / (∑ i, w i)) *
        Real.exp (-(∑ i, w i) / 2 * weightedVar w f)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_exp_neg_half_sum_mul_add_sq hZ f)
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
    integral_exp_neg_half_sum_mul_add_sq hZ f]

/-- `ENNReal.ofReal` Lebesgue integral companion to
`PaperLib.ProbabilityTheory.integral_exp_neg_half_sum_mul_smul_add_sq`. -/
theorem lintegral_ofReal_exp_neg_half_sum_mul_smul_add_sq {w : ι → ℝ} (hZ : 0 < ∑ i, w i)
    (f : ι → ℝ) (ε : ℝ) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(1 / 2) * ∑ i, w i * (ε * f i + x) ^ 2)) =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi / (∑ i, w i)) *
        Real.exp (-(∑ i, w i) / 2 * ε ^ 2 * weightedVar w f)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_exp_neg_half_sum_mul_smul_add_sq hZ f ε)
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
    integral_exp_neg_half_sum_mul_smul_add_sq hZ f ε]

end ShiftedGaussianIntegral

section Witnesses

/-- Non-vacuity witness on `Fin 2`: equal weights `![1, 1]` on `![0, 2]` have mean `1`. -/
theorem weightedMean_finTwo_equal_weights :
    weightedMean (![1, 1] : Fin 2 → ℝ) ![0, 2] = 1 := by
  rw [weightedMean_def, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num

/-- Non-vacuity witness on `Fin 2`: equal weights `![1, 1]` on `![0, 2]` have variance `1`. -/
theorem weightedVar_finTwo_equal_weights :
    weightedVar (![1, 1] : Fin 2 → ℝ) ![0, 2] = 1 := by
  rw [weightedVar_def, weightedMean_finTwo_equal_weights, Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num

/-- Non-tautology witness on `Fin 2`: `weightedVar` can be strictly positive (`1 > 0`). -/
theorem weightedVar_finTwo_equal_weights_pos :
    0 < weightedVar (![1, 1] : Fin 2 → ℝ) ![0, 2] := by
  rw [weightedVar_finTwo_equal_weights]; norm_num

/-- Witness on `Fin 2`: equal weights `![1, 1]` on `![3, 3]` have variance `0`. -/
theorem weightedVar_finTwo_const :
    weightedVar (![1, 1] : Fin 2 → ℝ) ![3, 3] = 0 := by
  have hw : ∑ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i ≠ 0 := by rw [Fin.sum_univ_two]; norm_num
  have hf : (![3, 3] : Fin 2 → ℝ) = fun _ ↦ 3 := by ext i; fin_cases i <;> rfl
  rw [hf, weightedVar_const hw 3]

/-- Witness on `Fin 2`: singleton weight `![2, 0]` on `![5, 10]` has mean `5`. -/
theorem weightedMean_finTwo_singleton :
    weightedMean (![2, 0] : Fin 2 → ℝ) ![5, 10] = 5 := by
  refine weightedMean_eq_of_eq_zero_of_ne (i₀ := 0) (by norm_num) ?_ _
  intro i hi; fin_cases i
  · exact absurd rfl hi
  · rfl

/-- Non-tautology witness on `Fin 2`: singleton weight `![2, 0]` on non-constant `![5, 10]` has
variance `0`. -/
theorem weightedVar_finTwo_singleton :
    weightedVar (![2, 0] : Fin 2 → ℝ) ![5, 10] = 0 := by
  refine weightedVar_eq_zero_of_eq_zero_of_ne (i₀ := 0) (by norm_num) ?_ _
  intro i hi; fin_cases i
  · exact absurd rfl hi
  · rfl

end Witnesses

end PaperLib.ProbabilityTheory
