module

public import PaperLib.Probability.RandomMatrixUniversality.SelfConsistentResolvent
public import PaperLib.Probability.RandomMatrixUniversality.LocalSemicircleLaw

import TauCeti.Analysis.Matrix.Resolvent.Stability

/-!
# Deterministic Semicircle Stability, Vertical Bootstrap, and Minor Resolvent Algebra

This module supplies the deterministic analytic and algebraic foundation for the edge local
semicircle law, fluctuation averaging, and Green function comparison:

1. **Quantitative semicircle Stieltjes transform estimates** on the upper half-plane `0 < z.im`:
   `‖z + m_sc(z)‖ > 1`, upper and lower bounds on `‖m_sc(z)‖` and `Im m_sc(z)` near and away from
   the spectral edges `±2`, Lipschitz continuity in `z`, strict monotonicity of
   `η ↦ ‖semicircleStabilityDenom 0 1 (E + i η)‖`, and a self-contained vertical continuity
   bootstrap lemma (`semicircle_vertical_bootstrap`).
2. **Extended principal minor resolvents** `Matrix.jMinRes A T z : Matrix n n ℂ` (vanishing on
   rows and columns in `T` and agreeing with `(A^{(T)} - z • 1)⁻¹` off `T`): Ward identity,
   off-diagonal row expansion, rank-one minor update `G^{(T)}_{ij} - G^{(Tk)}_{ij}`, Schur
   diagonal identity, inverse-diagonal rank-one update for fluctuation averaging, sharp trace
   difference bound, parameter Lipschitz stability, and the exact averaged self-consistent
   semicircle residual identity.

## Main declarations

* `ProbabilityTheory.je_norm_semiStabDenom_mono_im`,
  `ProbabilityTheory.je_sqrt_abs_sub_two_le_semiStab`,
  `ProbabilityTheory.je_im_resTrans_semi_le_div_sqrt`,
  `ProbabilityTheory.im_resolventTransform_semicircleReal_le_div_sq`,
  `ProbabilityTheory.div_le_im_resolventTransform_semicircleReal`,
  `ProbabilityTheory.je_im_resTrans_semi_le_two_sqrt`,
  `ProbabilityTheory.je_norm_resTrans_semi_sub_le`,
  `ProbabilityTheory.semicircle_vertical_bootstrap`: quantitative semicircle analysis and bootstrap.
* `Matrix.jMinRes`, `Matrix.jMinRes_empty`, `Matrix.minorRes_transpose_of_transpose_eq`,
  `Matrix.IsHermitian.sum_norm_minorRes_apply_sq`, `Matrix.IsHermitian.minorRes_offDiag_eq`,
  `Matrix.IsHermitian.minorRes_sub_insert`, `Matrix.IsHermitian.inv_minorRes_diag_eq`,
  `Matrix.IsHermitian.inv_minorRes_diag_sub_insert`,
  `Matrix.IsHermitian.norm_minorRes_trace_sub_insert_le_sharp`,
  `Matrix.IsHermitian.neg_add_mul_semicircleResidual_eq`: minor resolvent algebra.
-/

public section
noncomputable section

open Complex MeasureTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix NNReal

namespace ProbabilityTheory

/-! ### Section 1: Quantitative Semicircle Stieltjes Transform and Vertical Bootstrap -/

section SemicircleEstimates

/-- For `0 < z.im`, `(m_sc(z))⁻¹ = -(z + m_sc(z))`. -/
theorem inv_resolventTransform_semicircleReal_zero_one {z : ℂ} (hz : 0 < z.im) :
    (resolventTransform (semicircleReal 0 1) z)⁻¹ =
      -(z + resolventTransform (semicircleReal 0 1) z) := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_ne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero hz
  have hq : m * m + z * m + 1 = 0 := by
    have h := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
    rw [semicircleResidual_def] at h
    simpa [m] using h
  refine mul_right_cancel₀ hm_ne ?_
  rw [inv_mul_cancel₀ hm_ne]
  linear_combination hq

/-- For every `z` with `0 < z.im`, `1 < ‖z + m_sc(z)‖`. -/
theorem one_lt_norm_add_resolventTransform_semicircleReal {z : ℂ} (hz : 0 < z.im) :
    1 < ‖z + resolventTransform (semicircleReal 0 1) z‖ := by
  have hm_lt : ‖resolventTransform (semicircleReal 0 1) z‖ < 1 :=
    norm_resolventTransform_semicircleReal_zero_one_lt_one hz
  have hm_pos : 0 < ‖resolventTransform (semicircleReal 0 1) z‖ :=
    norm_pos_iff.mpr (resolventTransform_semicircleReal_ne_zero hz)
  have hinv : ‖z + resolventTransform (semicircleReal 0 1) z‖ =
      ‖resolventTransform (semicircleReal 0 1) z‖⁻¹ := by
    rw [← norm_neg, ← inv_resolventTransform_semicircleReal_zero_one hz, norm_inv]
  rw [hinv]
  exact one_lt_inv₀ hm_pos |>.mpr hm_lt

/-- For every `z` with `0 < z.im`, `(‖z‖ + 1)⁻¹ ≤ ‖m_sc(z)‖`. -/
theorem norm_resolventTransform_semicircleReal_ge_inv_add_one {z : ℂ} (hz : 0 < z.im) :
    (‖z‖ + 1)⁻¹ ≤ ‖resolventTransform (semicircleReal 0 1) z‖ := by
  have hm_pos : 0 < ‖resolventTransform (semicircleReal 0 1) z‖ :=
    norm_pos_iff.mpr (resolventTransform_semicircleReal_ne_zero hz)
  have hle : ‖resolventTransform (semicircleReal 0 1) z‖⁻¹ ≤ ‖z‖ + 1 := by
    rw [← norm_inv, inv_resolventTransform_semicircleReal_zero_one hz, norm_neg]
    linarith [norm_add_le z (resolventTransform (semicircleReal 0 1) z),
      norm_resolventTransform_semicircleReal_zero_one_le_one hz]
  exact (inv_le_comm₀ hm_pos (by positivity)).mp hle

/-- For `0 < z.im` and `1 < |z.re|`, `‖m_sc(z)‖ ≤ (|z.re| - 1)⁻¹`. -/
theorem norm_resolventTransform_semicircleReal_le_inv_sub_one {z : ℂ} (hz : 0 < z.im)
    (hre : 1 < |z.re|) :
    ‖resolventTransform (semicircleReal 0 1) z‖ ≤ (|z.re| - 1)⁻¹ := by
  have hm_pos : 0 < ‖resolventTransform (semicircleReal 0 1) z‖ :=
    norm_pos_iff.mpr (resolventTransform_semicircleReal_ne_zero hz)
  have hlow : |z.re| - 1 ≤ ‖z + resolventTransform (semicircleReal 0 1) z‖ := by
    have h1 : ‖z‖ - ‖resolventTransform (semicircleReal 0 1) z‖ ≤
        ‖z + resolventTransform (semicircleReal 0 1) z‖ := by
      simpa [sub_neg_eq_add] using norm_sub_norm_le z (-resolventTransform (semicircleReal 0 1) z)
    have h2 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    have h3 := norm_resolventTransform_semicircleReal_zero_one_le_one hz
    linarith
  have hinv : ‖z + resolventTransform (semicircleReal 0 1) z‖ =
      ‖resolventTransform (semicircleReal 0 1) z‖⁻¹ := by
    rw [← norm_neg, ← inv_resolventTransform_semicircleReal_zero_one hz, norm_inv]
  rw [hinv] at hlow
  exact (le_inv_comm₀ (by linarith) hm_pos).mp hlow

/-- Exact fourth-power identity for the semicircle stability denominator:
`‖semicircleStabilityDenom 0 1 z‖ ^ 4 = (z.re^2 - 4)^2 + (2 * z.re^2 + 8) * z.im^2 + z.im^4`. -/
theorem norm_semicircleStabilityDenom_zero_one_pow_four {z : ℂ} (hz : 0 < z.im) :
    ‖semicircleStabilityDenom 0 1 z‖ ^ 4 =
      (z.re ^ 2 - 4) ^ 2 + (2 * z.re ^ 2 + 8) * z.im ^ 2 + z.im ^ 4 := by
  have hsq : ‖semicircleStabilityDenom 0 1 z‖ ^ 2 = ‖z ^ 2 - 4‖ := by
    rw [← norm_pow, semicircleStabilityDenom_sq hz]; simp
  calc ‖semicircleStabilityDenom 0 1 z‖ ^ 4
      = (‖semicircleStabilityDenom 0 1 z‖ ^ 2) ^ 2 := by ring
    _ = ‖z ^ 2 - 4‖ ^ 2 := by rw [hsq]
    _ = Complex.normSq (z ^ 2 - 4) := Complex.sq_norm _
    _ = (z ^ 2 - 4).re * (z ^ 2 - 4).re + (z ^ 2 - 4).im * (z ^ 2 - 4).im :=
        Complex.normSq_apply _
    _ = (z.re ^ 2 - 4) ^ 2 + (2 * z.re ^ 2 + 8) * z.im ^ 2 + z.im ^ 4 := by
        simp [sq, mul_re, mul_im]; ring

/-- Along any vertical line `E + i η` (`η > 0`), `η ↦ ‖semicircleStabilityDenom 0 1 (E + i η)‖` is
monotonically increasing. -/
theorem je_norm_semiStabDenom_mono_im {E η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hle : η₁ ≤ η₂) :
    ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η₁ : ℂ) * I)‖ ≤
      ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η₂ : ℂ) * I)‖ := by
  have hη₂ : 0 < η₂ := hη₁.trans_le hle
  set z₁ : ℂ := (E : ℂ) + (η₁ : ℂ) * I
  set z₂ : ℂ := (E : ℂ) + (η₂ : ℂ) * I
  have hz₁_im : z₁.im = η₁ := by simp [z₁]
  have hz₂_im : z₂.im = η₂ := by simp [z₂]
  have hz₁_re : z₁.re = E := by simp [z₁]
  have hz₂_re : z₂.re = E := by simp [z₂]
  have h4 : ‖semicircleStabilityDenom 0 1 z₁‖ ^ 4 ≤ ‖semicircleStabilityDenom 0 1 z₂‖ ^ 4 := by
    rw [norm_semicircleStabilityDenom_zero_one_pow_four (hz₁_im.symm ▸ hη₁),
      norm_semicircleStabilityDenom_zero_one_pow_four (hz₂_im.symm ▸ hη₂),
      hz₁_re, hz₂_re, hz₁_im, hz₂_im]
    have hsq : η₁ ^ 2 ≤ η₂ ^ 2 := sq_le_sq' (by linarith) hle
    have h4p : η₁ ^ 4 ≤ η₂ ^ 4 := pow_le_pow_left₀ hη₁.le hle 4
    nlinarith [sq_nonneg E]
  by_contra hlt
  push Not at hlt
  have hgt : ‖semicircleStabilityDenom 0 1 z₂‖ ^ 4 < ‖semicircleStabilityDenom 0 1 z₁‖ ^ 4 :=
    pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide)
  linarith

/-- Uniform lower bound on the semicircle stability denominator across the entire upper half-plane:
`√(abs (|z.re| - 2) + z.im) ≤ ‖semicircleStabilityDenom 0 1 z‖`. -/
theorem je_sqrt_abs_sub_two_le_semiStab {z : ℂ} (hz : 0 < z.im) :
    Real.sqrt (abs (|z.re| - 2) + z.im) ≤ ‖semicircleStabilityDenom 0 1 z‖ := by
  have hsq : ‖semicircleStabilityDenom 0 1 z‖ ^ 2 = ‖z - 2‖ * ‖z + 2‖ := by
    rw [← norm_pow, semicircleStabilityDenom_sq hz, show (z - (0 : ℝ)) ^ 2 - 4 * ((1 : ℝ≥0) : ℂ) =
      (z - 2) * (z + 2) by push_cast; ring, norm_mul]
  have hprod : abs (|z.re| - 2) + z.im ≤ ‖z - 2‖ * ‖z + 2‖ := by
    have h2norm : ∀ w : ℂ, |w.re| + |w.im| ≤ 2 * ‖w‖ := fun w ↦ by
      have h1 : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
      have h2 : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
      linarith
    by_cases hre : 0 ≤ z.re
    · have hp : 2 ≤ ‖z + 2‖ := by
        have := Complex.abs_re_le_norm (z + 2)
        have hre2 : (z + 2).re = z.re + 2 := by simp
        rw [hre2, abs_of_nonneg (by linarith)] at this
        linarith
      have hm : |z.re - 2| + z.im ≤ 2 * ‖z - 2‖ := by
        have := h2norm (z - 2)
        simpa [abs_of_pos hz] using this
      rw [abs_of_nonneg hre]
      nlinarith [norm_nonneg (z - 2)]
    · push Not at hre
      have hm : 2 ≤ ‖z - 2‖ := by
        have := Complex.abs_re_le_norm (z - 2)
        have hre2 : (z - 2).re = z.re - 2 := by simp
        rw [hre2, abs_of_neg (by linarith)] at this
        linarith
      have hp : |z.re + 2| + z.im ≤ 2 * ‖z + 2‖ := by
        have := h2norm (z + 2)
        simpa [abs_of_pos hz] using this
      have habs : abs (|z.re| - 2) = |z.re + 2| := by
        rw [abs_of_neg hre, show -z.re - 2 = -(z.re + 2) by ring, abs_neg]
      rw [habs]
      nlinarith [norm_nonneg (z + 2)]
  refine (Real.sqrt_le_iff).mpr ⟨norm_nonneg _, ?_⟩
  linarith

/-- Sharp exterior upper bound on `Im m_sc(z)` to the right of the spectral edge:
for `2 < z.re` and `0 < z.im`, `Im m_sc(z) ≤ z.im / (2 * √(z.re - 2))`. -/
theorem je_im_resTrans_semi_le_div_sqrt {z : ℂ} (hre : 2 < z.re)
    (hz : 0 < z.im) :
    (resolventTransform (semicircleReal 0 1) z).im ≤ z.im / (2 * Real.sqrt (z.re - 2)) := by
  set m := resolventTransform (semicircleReal 0 1) z
  set D := semicircleStabilityDenom 0 1 z
  have hm_im : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have hD_def : D = 2 * m + z := by simp [D, semicircleStabilityDenom_def, m]
  have hD_im : D.im = 2 * m.im + z.im := by rw [hD_def]; simp
  have hD_sq : D ^ 2 = z ^ 2 - 4 := by
    have := semicircleStabilityDenom_sq (a := 0) (v := 1) hz
    simpa [D] using this
  have hsq_re : D.re ^ 2 - D.im ^ 2 = z.re ^ 2 - z.im ^ 2 - 4 := by
    have := congrArg Complex.re hD_sq
    simp only [sq, mul_re, sub_re] at this
    simpa [sq] using this
  have hsq_im : D.re * D.im = z.re * z.im := by
    have := congrArg Complex.im hD_sq
    simp only [sq, mul_im, sub_im, Complex.im_ofNat] at this
    linarith
  have hDim_gt : z.im < D.im := by linarith
  have hDim_pos : 0 < D.im := hz.trans hDim_gt
  have hDre_pos : 0 < D.re := by
    have hmul : 0 < D.re * D.im := by rw [hsq_im]; positivity
    exact (mul_pos_iff_of_pos_right hDim_pos).mp hmul
  have hDre_sq_gt : z.re ^ 2 - 4 < D.re ^ 2 := by
    have : z.im ^ 2 < D.im ^ 2 := sq_lt_sq' (by linarith) hDim_gt
    linarith
  set r : ℝ := Real.sqrt (z.re ^ 2 - 4)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
  have hr_sq : r ^ 2 = z.re ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  have hr_lt_Dre : r < D.re := by
    have : r ^ 2 < D.re ^ 2 := hr_sq.symm ▸ hDre_sq_gt
    nlinarith
  have hDim_lt : D.im < z.re * z.im / r := by
    rw [lt_div_iff₀ hr_pos]
    have : D.im * r < D.im * D.re := mul_lt_mul_of_pos_left hr_lt_Dre hDim_pos
    linarith
  have h2m_lt : 2 * m.im < z.im * (z.re - r) / r := by
    have h1 : z.re * z.im / r - z.im = z.im * (z.re - r) / r := by
      field_simp [hr_pos.ne']
    linarith
  have hr_ge : 2 * Real.sqrt (z.re - 2) ≤ r := by
    have h4 : 4 * (z.re - 2) ≤ z.re ^ 2 - 4 := by nlinarith
    calc 2 * Real.sqrt (z.re - 2)
        = Real.sqrt 4 * Real.sqrt (z.re - 2) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      _ = Real.sqrt (4 * (z.re - 2)) := (Real.sqrt_mul (by norm_num) _).symm
      _ ≤ Real.sqrt (z.re ^ 2 - 4) := Real.sqrt_le_sqrt h4
  have hconj : (z.re - r) * (z.re + r) = 4 := by nlinarith [hr_sq]
  have hsub_le : z.re - r ≤ 2 := by
    have hsum : 2 ≤ z.re + r := by linarith
    nlinarith
  have hsqrt_pos : 0 < Real.sqrt (z.re - 2) := Real.sqrt_pos.mpr (by linarith)
  have hbound : z.im * (z.re - r) / r ≤ z.im / Real.sqrt (z.re - 2) := by
    rw [div_le_div_iff₀ hr_pos hsqrt_pos]
    calc z.im * (z.re - r) * Real.sqrt (z.re - 2)
        ≤ z.im * 2 * Real.sqrt (z.re - 2) := by
          nlinarith [mul_le_mul_of_nonneg_left hsub_le hz.le]
      _ = z.im * (2 * Real.sqrt (z.re - 2)) := by ring
      _ ≤ z.im * r := mul_le_mul_of_nonneg_left hr_ge hz.le
  have hdiv2 : z.im / Real.sqrt (z.re - 2) = 2 * (z.im / (2 * Real.sqrt (z.re - 2))) := by
    field_simp [hsqrt_pos.ne']
  linarith

/-- Far-field upper bound on `Im m_sc(z)` for `2 < |z.re|` and `0 < z.im`:
`Im m_sc(z) ≤ z.im / (|z.re| - 2) ^ 2`. -/
theorem im_resolventTransform_semicircleReal_le_div_sq {z : ℂ} (hre : 2 < |z.re|)
    (hz : 0 < z.im) :
    (resolventTransform (semicircleReal 0 1) z).im ≤ z.im / (|z.re| - 2) ^ 2 := by
  rw [MeasureTheory.im_resolventTransform]
  have hden_pos : 0 < (|z.re| - 2) ^ 2 := sq_pos_of_pos (by linarith)
  have hae : ∀ᵐ x : ℝ ∂semicircleReal 0 1,
      z.im / ((x - z.re) ^ 2 + z.im ^ 2) ≤ z.im / (|z.re| - 2) ^ 2 := by
    filter_upwards [ae_mem_Icc_semicircleReal 0 1] with x hx
    have hx_le : |x| ≤ 2 := abs_le.mpr (by simpa using hx)
    have hgap : |z.re| - 2 ≤ |x - z.re| := by
      have htri := abs_sub_abs_le_abs_sub z.re x
      rw [abs_sub_comm] at htri
      linarith
    have hsq : (|z.re| - 2) ^ 2 ≤ (x - z.re) ^ 2 := by
      rw [← sq_abs (x - z.re)]
      exact pow_le_pow_left₀ (by linarith) hgap 2
    exact div_le_div_of_nonneg_left hz.le hden_pos (by nlinarith)
  have hint : Integrable (fun x : ℝ ↦ z.im / ((x - z.re) ^ 2 + z.im ^ 2)) (semicircleReal 0 1) := by
    refine (integrable_const (z.im⁻¹)).mono'
      (Continuous.aestronglyMeasurable (by
        refine continuous_const.div (by fun_prop) fun x ↦ by positivity)) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity)]
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hz]
    nlinarith [sq_nonneg (x - z.re)]
  calc ∫ x : ℝ, z.im / ((x - z.re) ^ 2 + z.im ^ 2) ∂semicircleReal 0 1
      ≤ ∫ _ : ℝ, z.im / (|z.re| - 2) ^ 2 ∂semicircleReal 0 1 :=
        integral_mono_ae hint (integrable_const _) hae
    _ = z.im / (|z.re| - 2) ^ 2 := by simp [probReal_univ]

/-- Uniform lower bound on `Im m_sc(z)` on `|z.re| ≤ E₀, 0 < z.im ≤ η₀`:
`z.im / ((E₀ + 2)^2 + η₀^2) ≤ Im m_sc(z)`. -/
theorem div_le_im_resolventTransform_semicircleReal {z : ℂ} {E₀ η₀ : ℝ}
    (hE : |z.re| ≤ E₀) (hz : 0 < z.im) (hη : z.im ≤ η₀) :
    z.im / ((E₀ + 2) ^ 2 + η₀ ^ 2) ≤ (resolventTransform (semicircleReal 0 1) z).im := by
  rw [MeasureTheory.im_resolventTransform]
  have hE0_nn : 0 ≤ E₀ := (abs_nonneg _).trans hE
  have hη0_pos : 0 < η₀ := hz.trans_le hη
  have hden_pos : 0 < (E₀ + 2) ^ 2 + η₀ ^ 2 := by positivity
  have hae : ∀ᵐ x : ℝ ∂semicircleReal 0 1,
      z.im / ((E₀ + 2) ^ 2 + η₀ ^ 2) ≤ z.im / ((x - z.re) ^ 2 + z.im ^ 2) := by
    filter_upwards [ae_mem_Icc_semicircleReal 0 1] with x hx
    have hx_le : |x| ≤ 2 := abs_le.mpr (by simpa using hx)
    have hdiff : |x - z.re| ≤ E₀ + 2 := by
      have := abs_sub x z.re
      linarith
    have hsq1 : (x - z.re) ^ 2 ≤ (E₀ + 2) ^ 2 := by
      rw [← sq_abs (x - z.re)]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    have hsq2 : z.im ^ 2 ≤ η₀ ^ 2 := pow_le_pow_left₀ hz.le hη 2
    exact div_le_div_of_nonneg_left hz.le (by positivity) (by linarith)
  have hint : Integrable (fun x : ℝ ↦ z.im / ((x - z.re) ^ 2 + z.im ^ 2)) (semicircleReal 0 1) := by
    refine (integrable_const (z.im⁻¹)).mono'
      (Continuous.aestronglyMeasurable (by
        refine continuous_const.div (by fun_prop) fun x ↦ by positivity)) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity), inv_mul_eq_div,
      le_div_iff₀ hz]
    nlinarith [sq_nonneg (x - z.re)]
  calc z.im / ((E₀ + 2) ^ 2 + η₀ ^ 2)
      = ∫ _ : ℝ, z.im / ((E₀ + 2) ^ 2 + η₀ ^ 2) ∂semicircleReal 0 1 := by simp [probReal_univ]
    _ ≤ ∫ x : ℝ, z.im / ((x - z.re) ^ 2 + z.im ^ 2) ∂semicircleReal 0 1 :=
        integral_mono_ae (integrable_const _) hint hae

/-- Near-edge upper bound on `Im m_sc(z)` for `|z.re| ≤ 3` and `0 < z.im ≤ 1`:
`Im m_sc(z) ≤ 2 * √(abs (|z.re| - 2) + z.im)`. -/
theorem je_im_resTrans_semi_le_two_sqrt {z : ℂ} (hE : |z.re| ≤ 3)
    (hz : 0 < z.im) (hη : z.im ≤ 1) :
    (resolventTransform (semicircleReal 0 1) z).im ≤
      2 * Real.sqrt (abs (|z.re| - 2) + z.im) := by
  set m := resolventTransform (semicircleReal 0 1) z
  set D := semicircleStabilityDenom 0 1 z
  have hD_im : D.im = 2 * m.im + z.im := by simp [D, semicircleStabilityDenom_def, m]
  have hm_le_D : 2 * m.im ≤ ‖D‖ := by
    have h1 : D.im ≤ ‖D‖ := (le_abs_self _).trans (Complex.abs_im_le_norm D)
    linarith
  have hD_sq : ‖D‖ ^ 2 = ‖z - 2‖ * ‖z + 2‖ := by
    rw [← norm_pow, semicircleStabilityDenom_sq hz, show (z - (0 : ℝ)) ^ 2 - 4 * ((1 : ℝ≥0) : ℂ) =
      (z - 2) * (z + 2) by push_cast; ring, norm_mul]
  have hbound : ‖z - 2‖ * ‖z + 2‖ ≤ 16 * (abs (|z.re| - 2) + z.im) := by
    have htri_norm : ∀ w : ℂ, ‖w‖ ≤ |w.re| + |w.im| := fun w ↦ by
      have h1 : w = (w.re : ℂ) + (w.im : ℂ) * I := (Complex.re_add_im w).symm
      calc ‖w‖ = ‖(w.re : ℂ) + (w.im : ℂ) * I‖ := by rw [← h1]
        _ ≤ ‖(w.re : ℂ)‖ + ‖(w.im : ℂ) * I‖ := norm_add_le _ _
        _ = |w.re| + |w.im| := by simp [Complex.norm_real]
    by_cases hre : 0 ≤ z.re
    · have hp : ‖z + 2‖ ≤ 6 := by
        have := htri_norm (z + 2)
        have hre_le : z.re ≤ 3 := (abs_le.mp hE).2
        simp only [add_re, Complex.re_ofNat, add_im, Complex.im_ofNat, add_zero,
          abs_of_pos hz] at this
        rw [abs_of_nonneg (by linarith)] at this
        linarith
      have hm : ‖z - 2‖ ≤ |z.re - 2| + z.im := by
        have := htri_norm (z - 2)
        simpa [abs_of_pos hz] using this
      rw [abs_of_nonneg hre]
      nlinarith [norm_nonneg (z - 2), norm_nonneg (z + 2)]
    · push Not at hre
      have hm : ‖z - 2‖ ≤ 6 := by
        have := htri_norm (z - 2)
        have hre_ge : -3 ≤ z.re := (abs_le.mp hE).1
        simp only [sub_re, Complex.re_ofNat, sub_im, Complex.im_ofNat, sub_zero,
          abs_of_pos hz] at this
        rw [abs_of_neg (by linarith)] at this
        linarith
      have hp : ‖z + 2‖ ≤ |z.re + 2| + z.im := by
        have := htri_norm (z + 2)
        simpa [abs_of_pos hz] using this
      have habs : abs (|z.re| - 2) = |z.re + 2| := by
        rw [abs_of_neg hre, show -z.re - 2 = -(z.re + 2) by ring, abs_neg]
      rw [habs]
      nlinarith [norm_nonneg (z - 2), norm_nonneg (z + 2)]
  have hD_le : ‖D‖ ≤ 4 * Real.sqrt (abs (|z.re| - 2) + z.im) := by
    have hsq_le : ‖D‖ ^ 2 ≤ (4 * Real.sqrt (abs (|z.re| - 2) + z.im)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hD_sq]; linarith
    nlinarith [norm_nonneg D, Real.sqrt_nonneg (abs (|z.re| - 2) + z.im)]
  linarith

/-- Lipschitz bound on `m_sc(z)` in the upper half-plane:
`‖m_sc(z) - m_sc(w)‖ ≤ ‖z - w‖ / (z.im * w.im)`. -/
theorem je_norm_resTrans_semi_sub_le {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    ‖resolventTransform (semicircleReal 0 1) z - resolventTransform (semicircleReal 0 1) w‖ ≤
      ‖z - w‖ / (z.im * w.im) := by
  have h := MeasureTheory.norm_resolventTransform_sub_le (μ := semicircleReal 0 1) hz.ne' hw.ne'
  simpa [abs_of_pos hz, abs_of_pos hw] using h

/-- Unconditional semicircle stability when the stability denominator is small:
if `‖semicircleResidual 0 1 z w‖ ≤ B` and `‖D(z)‖ ≤ 6 √B`, then `‖w - m_sc(z)‖ ≤ 7 √B`. -/
theorem semicircle_stability_small_denom {z w : ℂ} {B : ℝ} (hz : 0 < z.im)
    (hr : ‖semicircleResidual 0 1 z w‖ ≤ B)
    (hD : ‖semicircleStabilityDenom 0 1 z‖ ≤ 6 * Real.sqrt B) :
    ‖w - resolventTransform (semicircleReal 0 1) z‖ ≤ 7 * Real.sqrt B := by
  set m := resolventTransform (semicircleReal 0 1) z
  set u := semicircleUnstableRoot 0 1 z
  have hmin := min_norm_sub_semicircleReal_roots_le_sqrt (a := 0) (v := 1) zero_lt_one hz w
  simp only [NNReal.coe_one, div_one] at hmin
  have hmin_le : min ‖w - m‖ ‖w - u‖ ≤ Real.sqrt B := hmin.trans (Real.sqrt_le_sqrt hr)
  have hdiff_mu : m - u = semicircleStabilityDenom 0 1 z := by
    dsimp only [m, u]
    rw [semicircleUnstableRoot_def, semicircleStabilityDenom_def]
    simp only [NNReal.coe_one, Complex.ofReal_one, one_mul, Complex.ofReal_zero, sub_zero]
    rw [inv_resolventTransform_semicircleReal_zero_one hz]
    ring
  rcases le_total ‖w - m‖ ‖w - u‖ with h | h
  · rw [min_eq_left h] at hmin_le
    linarith [Real.sqrt_nonneg B]
  · rw [min_eq_right h] at hmin_le
    have htri : ‖w - m‖ ≤ ‖w - u‖ + ‖u - m‖ := by
      have : w - m = (w - u) + (u - m) := by ring
      rw [this]; exact norm_add_le _ _
    rw [norm_sub_rev u m, hdiff_mu] at htri
    linarith

/-- **Vertical continuity bootstrap** for the semicircle quadratic equation along `E + i η_k`:
given a decreasing sequence `η_0 ≥ η_1 ≥ ... ≥ η_K > 0` and an increasing residual bound
`0 < B_0 ≤ ... ≤ B_K`, if `w_0` starts inside the stable basin `‖w_0 - m_0‖ ≤ ‖D_0‖ / 2` and
each step change is at most `√B_{k+1}`, then for EVERY `k`:
`‖w_k - m_k‖ ≤ 7 √B_k`, and whenever `6 √B_k < ‖D_k‖`, `‖w_k - m_k‖ ≤ 2 B_k / ‖D_k‖`. -/
theorem semicircle_vertical_bootstrap {E : ℝ} {K : ℕ}
    (η : Fin (K + 1) → ℝ) (hη_pos : ∀ k, 0 < η k)
    (hη_anti : ∀ (k : ℕ) (hk : k + 1 ≤ K), η ⟨k + 1, by omega⟩ ≤ η ⟨k, by omega⟩)
    (w : Fin (K + 1) → ℂ) (B : Fin (K + 1) → ℝ)
    (hB_pos : ∀ k, 0 < B k)
    (hB_mono : ∀ (k : ℕ) (hk : k + 1 ≤ K), B ⟨k, by omega⟩ ≤ B ⟨k + 1, by omega⟩)
    (hres : ∀ k, ‖semicircleResidual 0 1 ((E : ℂ) + (η k : ℂ) * I) (w k)‖ ≤ B k)
    (hinit : ‖w ⟨0, Nat.zero_lt_succ K⟩ -
        resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η ⟨0, Nat.zero_lt_succ K⟩ : ℂ) * I)‖ ≤
      ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η ⟨0, Nat.zero_lt_succ K⟩ : ℂ) * I)‖ / 2)
    (hstep : ∀ (k : ℕ) (hk : k + 1 ≤ K),
      ‖w ⟨k + 1, by omega⟩ - w ⟨k, by omega⟩‖ +
        ‖resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η ⟨k + 1, by omega⟩ : ℂ) * I) -
          resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η ⟨k, by omega⟩ : ℂ) * I)‖ ≤
        Real.sqrt (B ⟨k + 1, by omega⟩)) :
    ∀ k : Fin (K + 1),
      (6 * Real.sqrt (B k) < ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η k : ℂ) * I)‖ →
        ‖w k - resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η k : ℂ) * I)‖ ≤
          2 * B k / ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η k : ℂ) * I)‖) ∧
      ‖w k - resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η k : ℂ) * I)‖ ≤
        7 * Real.sqrt (B k) := by
  let z : Fin (K + 1) → ℂ := fun k ↦ (E : ℂ) + (η k : ℂ) * I
  have hz_im : ∀ k, 0 < (z k).im := fun k ↦ by simpa [z] using hη_pos k
  have hlarge : ∀ (k : ℕ) (hk : k ≤ K),
      6 * Real.sqrt (B ⟨k, by omega⟩) < ‖semicircleStabilityDenom 0 1 (z ⟨k, by omega⟩)‖ →
        ‖w ⟨k, by omega⟩ - resolventTransform (semicircleReal 0 1) (z ⟨k, by omega⟩)‖ ≤
          2 * B ⟨k, by omega⟩ / ‖semicircleStabilityDenom 0 1 (z ⟨k, by omega⟩)‖ := by
    intro k
    induction k with
    | zero =>
      intro hk _
      have h1 := norm_sub_resolventTransform_semicircleReal_le_two_mul_div (a := 0) (v := 1)
        (hz_im ⟨0, Nat.zero_lt_succ K⟩) (by simpa [z] using hinit)
      refine h1.trans ?_
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hres _) (by norm_num))
        (norm_nonneg _)
    | succ k ih =>
      intro hk hD_succ
      have hk0 : k ≤ K := by omega
      let k0 : Fin (K + 1) := ⟨k, by omega⟩
      let k1 : Fin (K + 1) := ⟨k + 1, by omega⟩
      have hD_mono : ‖semicircleStabilityDenom 0 1 (z k1)‖ ≤
          ‖semicircleStabilityDenom 0 1 (z k0)‖ :=
        je_norm_semiStabDenom_mono_im (hη_pos k1) (hη_anti k hk)
      have hsqrt_mono : Real.sqrt (B k0) ≤ Real.sqrt (B k1) :=
        Real.sqrt_le_sqrt (hB_mono k hk)
      have hD_prev : 6 * Real.sqrt (B k0) < ‖semicircleStabilityDenom 0 1 (z k0)‖ := by linarith
      have hprev := ih hk0 hD_prev
      have hprev_le : ‖w k0 - resolventTransform (semicircleReal 0 1) (z k0)‖ ≤
          Real.sqrt (B k1) / 3 := by
        have hsqrt_pos : 0 < Real.sqrt (B k0) := Real.sqrt_pos.mpr (hB_pos k0)
        have h1 : 2 * B k0 / ‖semicircleStabilityDenom 0 1 (z k0)‖ ≤
            2 * B k0 / (6 * Real.sqrt (B k0)) :=
          div_le_div_of_nonneg_left (by linarith [hB_pos k0]) (by positivity) hD_prev.le
        have h2 : 2 * B k0 / (6 * Real.sqrt (B k0)) = Real.sqrt (B k0) / 3 := by
          field_simp [hsqrt_pos.ne']
          nlinarith [Real.sq_sqrt (hB_pos k0).le]
        linarith
      have htri : ‖w k1 - resolventTransform (semicircleReal 0 1) (z k1)‖ ≤
          ‖w k0 - resolventTransform (semicircleReal 0 1) (z k0)‖ +
            ‖w k1 - w k0‖ +
            ‖resolventTransform (semicircleReal 0 1) (z k1) -
              resolventTransform (semicircleReal 0 1) (z k0)‖ := by
        have hdecomp : w k1 - resolventTransform (semicircleReal 0 1) (z k1) =
            (w k0 - resolventTransform (semicircleReal 0 1) (z k0)) + (w k1 - w k0) -
              (resolventTransform (semicircleReal 0 1) (z k1) -
                resolventTransform (semicircleReal 0 1) (z k0)) := by ring
        rw [hdecomp]
        exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      have hclose : ‖w k1 - resolventTransform (semicircleReal 0 1) (z k1)‖ ≤
          ‖semicircleStabilityDenom 0 1 (z k1)‖ / 2 := by
        have hst := hstep k hk
        have hsqrt1 : 0 < Real.sqrt (B k1) := Real.sqrt_pos.mpr (hB_pos k1)
        linarith
      have hstab := norm_sub_resolventTransform_semicircleReal_le_two_mul_div (a := 0) (v := 1)
        (hz_im k1) (by simpa [z] using hclose)
      exact hstab.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hres k1) (by norm_num)) (norm_nonneg _))
  intro k
  have hk_le : k.val ≤ K := Nat.lt_succ_iff.mp k.isLt
  have h1 : 6 * Real.sqrt (B k) < ‖semicircleStabilityDenom 0 1 (z k)‖ →
      ‖w k - resolventTransform (semicircleReal 0 1) (z k)‖ ≤
        2 * B k / ‖semicircleStabilityDenom 0 1 (z k)‖ := hlarge k.val hk_le
  refine ⟨h1, ?_⟩
  by_cases hD : 6 * Real.sqrt (B k) < ‖semicircleStabilityDenom 0 1 (z k)‖
  · have h2 := h1 hD
    have hsqrt_pos : 0 < Real.sqrt (B k) := Real.sqrt_pos.mpr (hB_pos k)
    have h3 : 2 * B k / ‖semicircleStabilityDenom 0 1 (z k)‖ ≤
        2 * B k / (6 * Real.sqrt (B k)) :=
      div_le_div_of_nonneg_left (by linarith [hB_pos k]) (by positivity) hD.le
    have h4 : 2 * B k / (6 * Real.sqrt (B k)) = Real.sqrt (B k) / 3 := by
      field_simp [hsqrt_pos.ne']
      nlinarith [Real.sq_sqrt (hB_pos k).le]
    linarith
  · push Not at hD
    exact semicircle_stability_small_denom (hz_im k) (hres k) hD

end SemicircleEstimates

end ProbabilityTheory

/-! ### Section 2: Extended Principal Minor Resolvents and Resolvent Algebra -/

namespace Matrix

section MinorResolvent

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Extended principal minor resolvent `G^{(T)}(z) : Matrix n n ℂ`, agreeing with
`((A.submatrix (↑) (↑) : Matrix {a // a ∉ T} {a // a ∉ T} ℂ) - z • 1)⁻¹` off `T` and vanishing
on rows and columns in `T`. -/
def jMinRes (A : Matrix n n ℂ) (T : Finset n) (z : ℂ) : Matrix n n ℂ :=
  fun i j ↦
    if hi : i ∉ T then
      if hj : j ∉ T then
        ((A.submatrix ((↑) : {a : n // a ∉ T} → n) ((↑) : {a : n // a ∉ T} → n) - z • 1)⁻¹)
          ⟨i, hi⟩ ⟨j, hj⟩
      else 0
    else 0

/-- Definitional expansion of `Matrix.jMinRes`. -/
theorem jMinRes_def (A : Matrix n n ℂ) (T : Finset n) (z : ℂ) (i j : n) :
    jMinRes A T z i j =
      if hi : i ∉ T then
        if hj : j ∉ T then
          ((A.submatrix ((↑) : {a : n // a ∉ T} → n) ((↑) : {a : n // a ∉ T} → n) - z • 1)⁻¹)
            ⟨i, hi⟩ ⟨j, hj⟩
        else 0
      else 0 := by rfl

/-- `jMinRes A T z i j = 0` whenever `i ∈ T`. -/
theorem minorRes_apply_of_mem_left (A : Matrix n n ℂ) {T : Finset n} {z : ℂ} {i : n}
    (hi : i ∈ T) (j : n) : jMinRes A T z i j = 0 := by
  rw [jMinRes_def]; simp [hi]

/-- `jMinRes A T z i j = 0` whenever `j ∈ T`. -/
theorem minorRes_apply_of_mem_right (A : Matrix n n ℂ) {T : Finset n} {z : ℂ} (i : n) {j : n}
    (hj : j ∈ T) : jMinRes A T z i j = 0 := by
  rw [jMinRes_def]; simp [hj]

/-- Off `T`, `jMinRes A T z i j` equals the `(i, j)` entry of the minor inverse. -/
theorem minorRes_apply_of_notMem (A : Matrix n n ℂ) {T : Finset n} {z : ℂ} {i j : n}
    (hi : i ∉ T) (hj : j ∉ T) :
    jMinRes A T z i j =
      ((A.submatrix ((↑) : {a : n // a ∉ T} → n) ((↑) : {a : n // a ∉ T} → n) - z • 1)⁻¹)
        ⟨i, hi⟩ ⟨j, hj⟩ := by
  rw [jMinRes_def, dite_eq_left hi, dite_eq_left hj]

private lemma inv_submatrix_equiv_self {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂] (e : m₁ ≃ m₂) (M : Matrix m₂ m₂ ℂ) :
    (M.submatrix e e)⁻¹ = M⁻¹.submatrix e e := by
  have heq : M.submatrix e e = (Matrix.reindex e.symm e.symm) M := rfl
  have heq2 : M⁻¹.submatrix e e = (Matrix.reindex e.symm e.symm) M⁻¹ := rfl
  rw [heq, heq2, Matrix.inv_reindex]

/-- With `T = ∅`, `jMinRes A ∅ z = (A - z • 1)⁻¹`. -/
@[simp, grind =]
theorem jMinRes_empty (A : Matrix n n ℂ) (z : ℂ) :
    jMinRes A ∅ z = (A - z • 1)⁻¹ := by
  ext i j
  have hi : i ∉ (∅ : Finset n) := Finset.notMem_empty i
  have hj : j ∉ (∅ : Finset n) := Finset.notMem_empty j
  rw [minorRes_apply_of_notMem A hi hj]
  let e : {a : n // a ∉ (∅ : Finset n)} ≃ n :=
    ⟨Subtype.val, fun a ↦ ⟨a, Finset.notMem_empty a⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  have hsub : (A.submatrix ((↑) : {a : n // a ∉ (∅ : Finset n)} → n)
      ((↑) : {a : n // a ∉ (∅ : Finset n)} → n) - z • 1) = (A - z • 1).submatrix e e := by
    ext a b
    simp [e, Matrix.one_apply, Subtype.ext_iff]
  rw [hsub, inv_submatrix_equiv_self e (A - z • 1)]
  rfl

/-- If `A` is complex-symmetric (`Aᵀ = A`), then `jMinRes A T z` is also symmetric. -/
theorem minorRes_transpose_of_transpose_eq {A : Matrix n n ℂ} (hA : Aᵀ = A) (T : Finset n)
    (z : ℂ) : (jMinRes A T z)ᵀ = jMinRes A T z := by
  ext i j
  rw [Matrix.transpose_apply]
  by_cases hi : i ∉ T
  · by_cases hj : j ∉ T
    · rw [minorRes_apply_of_notMem A hj hi, minorRes_apply_of_notMem A hi hj]
      set M : Matrix {a : n // a ∉ T} {a : n // a ∉ T} ℂ :=
        A.submatrix ((↑) : {a : n // a ∉ T} → n) ((↑) : {a : n // a ∉ T} → n) - z • 1
      have hMt : Mᵀ = M := by
        ext a b
        have hab := congrFun (congrFun hA a.1) b.1
        simp only [M, Matrix.transpose_apply, Matrix.sub_apply, Matrix.submatrix_apply,
          Matrix.smul_apply, Matrix.one_apply, eq_comm] at hab ⊢
        rw [hab]
      have hinvt : (M⁻¹)ᵀ = M⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, hMt]
      exact congrFun (congrFun hinvt ⟨i, hi⟩) ⟨j, hj⟩
    · rw [minorRes_apply_of_mem_left A (not_not.mp hj),
        minorRes_apply_of_mem_right A i (not_not.mp hj)]
  · rw [minorRes_apply_of_mem_right A j (not_not.mp hi),
      minorRes_apply_of_mem_left A (not_not.mp hi)]

/-- Symmetry of entries of `jMinRes A T z` when `Aᵀ = A`. -/
theorem minorRes_apply_symm {A : Matrix n n ℂ} (hA : Aᵀ = A) (T : Finset n) (z : ℂ) (i j : n) :
    jMinRes A T z j i = jMinRes A T z i j :=
  congrFun (congrFun (minorRes_transpose_of_transpose_eq hA T z) i) j

end MinorResolvent

namespace IsHermitian

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}

/-- Entrywise norm bound `‖jMinRes A T z i j‖ ≤ |z.im|⁻¹` for Hermitian `A` and `z.im ≠ 0`. -/
theorem norm_minorRes_apply_le (hA : A.IsHermitian) (T : Finset n) {z : ℂ} (hz : z.im ≠ 0)
    (i j : n) : ‖jMinRes A T z i j‖ ≤ |z.im|⁻¹ := by
  by_cases hi : i ∉ T
  · by_cases hj : j ∉ T
    · rw [minorRes_apply_of_notMem A hi hj]
      let AT : Matrix {a : n // a ∉ T} {a : n // a ∉ T} ℂ :=
        A.submatrix ((↑) : {a : n // a ∉ T} → n) ((↑) : {a : n // a ∉ T} → n)
      have hsub : AT.IsHermitian := hA.submatrix _
      have hop := hsub.l2_opNorm_inv_sub_smul_one_le (z := z) (by simpa using hz)
      exact (Matrix.norm_apply_le_l2_opNorm (AT - z • 1)⁻¹ ⟨i, hi⟩ ⟨j, hj⟩).trans
        (by simpa using hop)
    · rw [minorRes_apply_of_mem_right A i (not_not.mp hj), norm_zero]
      exact inv_nonneg.mpr (abs_nonneg _)
  · rw [minorRes_apply_of_mem_left A (not_not.mp hi), norm_zero]
    exact inv_nonneg.mpr (abs_nonneg _)

/-- Positive imaginary part of diagonal entries of `jMinRes A T z` off `T` when `0 < z.im`. -/
theorem je_im_minorRes_diag_pos (hA : A.IsHermitian) {T : Finset n} {z : ℂ} (hz : 0 < z.im)
    {i : n} (hi : i ∉ T) : 0 < (jMinRes A T z i i).im := by
  rw [minorRes_apply_of_notMem A hi hi]
  have hsub : (A.submatrix ((↑) : {a : n // a ∉ T} → n)
      ((↑) : {a : n // a ∉ T} → n)).IsHermitian := hA.submatrix _
  exact hsub.im_inv_sub_smul_one_apply_self_pos (by simpa using hz) ⟨i, hi⟩

/-- Nonvanishing of diagonal entries of `jMinRes A T z` off `T` when `z.im ≠ 0`. -/
theorem jMinRes_diag_ne_zero (hA : A.IsHermitian) {T : Finset n} {z : ℂ} (hz : z.im ≠ 0)
    {i : n} (hi : i ∉ T) : jMinRes A T z i i ≠ 0 := by
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · have hsub : (A.submatrix ((↑) : {a : n // a ∉ T} → n)
        ((↑) : {a : n // a ∉ T} → n)).IsHermitian := hA.submatrix _
    have him := hsub.im_inv_sub_smul_one_apply_self_pos (z := conj z)
      (by simpa using neg_pos.mpr hneg) ⟨i, hi⟩
    rw [← hsub.conjTranspose_inv_sub_smul_one z, Matrix.conjTranspose_apply] at him
    rw [minorRes_apply_of_notMem A hi hi]
    intro h0; simp [h0] at him
  · exact fun h0 ↦ by have := hA.je_im_minorRes_diag_pos hpos hi; simp [h0] at this

/-- **Minor Ward identity**: for Hermitian `A`, `z.im ≠ 0`, and `i ∉ T`,
`∑ j : n, ‖jMinRes A T z i j‖ ^ 2 = (jMinRes A T z i i).im / z.im`. -/
theorem sum_norm_minorRes_apply_sq (hA : A.IsHermitian) {T : Finset n} {z : ℂ} (hz : z.im ≠ 0)
    {i : n} (hi : i ∉ T) :
    ∑ j : n, ‖jMinRes A T z i j‖ ^ 2 = (jMinRes A T z i i).im / z.im := by
  have hsub : (A.submatrix ((↑) : {a : n // a ∉ T} → n)
      ((↑) : {a : n // a ∉ T} → n)).IsHermitian := hA.submatrix _
  have hw := hsub.sum_norm_inv_sub_smul_one_apply_sq (z := z) (by simpa using hz) ⟨i, hi⟩
  rw [minorRes_apply_of_notMem A hi hi]
  calc ∑ j : n, ‖jMinRes A T z i j‖ ^ 2
      = ∑ j ∈ Finset.univ.filter (fun j : n ↦ j ∉ T), ‖jMinRes A T z i j‖ ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
        have hjT : j ∈ T := by simpa using hj
        rw [minorRes_apply_of_mem_right A i hjT, norm_zero, zero_pow two_ne_zero]
    _ = ∑ j : {a : n // a ∉ T},
          ‖((A.submatrix ((↑) : {a : n // a ∉ T} → n) ((↑) : {a : n // a ∉ T} → n) - z • 1)⁻¹)
            ⟨i, hi⟩ j‖ ^ 2 := by
        refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩)
          (fun j hj ↦ by rw [minorRes_apply_of_notMem A hi (Finset.mem_filter.mp hj).2])
    _ = _ := by simpa using hw

/-- Parameter Lipschitz bound for `jMinRes A T z`:
`‖jMinRes A T z i j - jMinRes A T w i j‖ ≤ |z.im|⁻¹ * ‖z - w‖ * |w.im|⁻¹`. -/
theorem norm_minorRes_sub_parameter_le (hA : A.IsHermitian) (T : Finset n) {z w : ℂ}
    (hz : z.im ≠ 0) (hw : w.im ≠ 0) (i j : n) :
    ‖jMinRes A T z i j - jMinRes A T w i j‖ ≤ |z.im|⁻¹ * ‖z - w‖ * |w.im|⁻¹ := by
  by_cases hi : i ∉ T
  · by_cases hj : j ∉ T
    · rw [minorRes_apply_of_notMem A hi hj, minorRes_apply_of_notMem A hi hj]
      let AT : Matrix {a : n // a ∉ T} {a : n // a ∉ T} ℂ :=
        A.submatrix ((↑) : {a : n // a ∉ T} → n) ((↑) : {a : n // a ∉ T} → n)
      have hsub : AT.IsHermitian := hA.submatrix _
      have hst := hsub.norm_inv_sub_smul_one_sub_inv_sub_smul_one_le_parameter
        (z := z) (w := w) (by simpa using hz) (by simpa using hw)
      exact (Matrix.norm_apply_le_l2_opNorm ((AT - z • 1)⁻¹ - (AT - w • 1)⁻¹)
        ⟨i, hi⟩ ⟨j, hj⟩).trans (by simpa using hst)
    · rw [minorRes_apply_of_mem_right A i (not_not.mp hj),
        minorRes_apply_of_mem_right A i (not_not.mp hj), sub_self, norm_zero]
      positivity
  · rw [minorRes_apply_of_mem_left A (not_not.mp hi),
      minorRes_apply_of_mem_left A (not_not.mp hi), sub_self, norm_zero]
    positivity

private def subInsertEquiv {T : Finset n} {k : n} (hk : k ∉ T) :
    {a : {b : n // b ∉ T} // a ≠ ⟨k, hk⟩} ≃ {a : n // a ∉ insert k T} where
  toFun x := ⟨x.1.1, fun h ↦ by
    rcases Finset.mem_insert.mp h with hxk | hT
    · exact x.2 (Subtype.ext hxk)
    · exact x.1.2 hT⟩
  invFun y := ⟨⟨y.1, fun hT ↦ y.2 (Finset.mem_insert_of_mem hT)⟩,
    fun h ↦ y.2 (Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val h)))⟩
  left_inv x := rfl
  right_inv y := rfl

private lemma minorRes_insert_eq_submatrix_inv (A : Matrix n n ℂ) {T : Finset n} {z : ℂ}
    {k : n} (hk : k ∉ T) {i j : n} (hi : i ∉ insert k T) (hj : j ∉ insert k T) :
    let AT : Matrix {b : n // b ∉ T} {b : n // b ∉ T} ℂ :=
      A.submatrix ((↑) : {b : n // b ∉ T} → n) ((↑) : {b : n // b ∉ T} → n)
    jMinRes A (insert k T) z i j =
      ((AT.submatrix ((↑) : {a : {b : n // b ∉ T} // a ≠ ⟨k, hk⟩} → {b : n // b ∉ T})
          ((↑) : {a : {b : n // b ∉ T} // a ≠ ⟨k, hk⟩} → {b : n // b ∉ T}) - z • 1)⁻¹)
        ((subInsertEquiv hk).symm ⟨i, hi⟩) ((subInsertEquiv hk).symm ⟨j, hj⟩) := by
  intro AT
  rw [minorRes_apply_of_notMem A hi hj]
  let e := subInsertEquiv hk
  have hsub : (AT.submatrix ((↑) : {a : {b : n // b ∉ T} // a ≠ ⟨k, hk⟩} → {b : n // b ∉ T})
      ((↑) : {a : {b : n // b ∉ T} // a ≠ ⟨k, hk⟩} → {b : n // b ∉ T}) - z • 1) =
      (A.submatrix ((↑) : {a : n // a ∉ insert k T} → n)
        ((↑) : {a : n // a ∉ insert k T} → n) - z • 1).submatrix e e := by
    ext a b
    simp [AT, e, subInsertEquiv, Matrix.one_apply, Subtype.ext_iff]
  rw [hsub, inv_submatrix_equiv_self e]
  simp [e]

private lemma inv_sub_smul_one_offDiag_row {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℂ} (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (i : m)
    (k : {a : m // a ≠ i}) :
    (B - z • 1)⁻¹ i k.1 = -((B - z • 1)⁻¹ i i) *
      ∑ a : {a : m // a ≠ i}, B i a.1 *
        ((B.submatrix ((↑) : {a : m // a ≠ i} → m) ((↑) : {a : m // a ≠ i} → m) -
          z • 1)⁻¹) a k := by
  let R := (B - z • 1)⁻¹
  let B' : Matrix {a : m // a ≠ i} {a : m // a ≠ i} ℂ := B.submatrix (↑) (↑)
  let R' := (B' - z • 1)⁻¹
  have hu := (isUnit_iff_isUnit_det _).mp (hB.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
  have hu' := (isUnit_iff_isUnit_det _).mp
    ((hB.submatrix ((↑) : {a : m // a ≠ i} → m)).isUnit_sub_smul_one_of_im_ne_zero
      (by simpa using hz))
  have hmul : R * (B - z • 1) = 1 := Matrix.nonsing_inv_mul _ hu
  have hmul' : (B' - z • 1) * R' = 1 := Matrix.mul_nonsing_inv _ hu'
  have hsys : (fun l : {a : m // a ≠ i} ↦ R i l.1) ᵥ* (B' - z • 1) =
      -(R i i • fun a : {a : m // a ≠ i} ↦ B i a.1) := by
    ext l
    have hl := congrFun (congrFun hmul i) l.1
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      show (1 : Matrix m m ℂ) i l.1 = 0 by simp [l.2.symm],
      show (B - z • 1) i l.1 = B i l.1 by simp [l.2.symm]] at hl
    have hbij : ∑ x ∈ Finset.univ.erase i, R i x * (B - z • 1) x l.1 =
        ∑ a : {a : m // a ≠ i}, R i a.1 * (B' - z • 1) a l := by
      refine Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_erase.mp hx).1⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun ⟨a, ha⟩ _ ↦ ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩, rfl⟩)
        (fun x hx ↦ by simp [B', Matrix.one_apply, Subtype.ext_iff])
    rw [hbij] at hl
    change ∑ a : {a : m // a ≠ i}, R i a.1 * (B' - z • 1) a l = -(R i i * B i l.1)
    linear_combination hl
  have hrow : (fun l : {a : m // a ≠ i} ↦ R i l.1) =
      -(R i i • ((fun a : {a : m // a ≠ i} ↦ B i a.1) ᵥ* R')) := by
    calc (fun l : {a : m // a ≠ i} ↦ R i l.1)
        = (fun l : {a : m // a ≠ i} ↦ R i l.1) ᵥ* ((B' - z • 1) * R') := by
          rw [hmul', vecMul_one]
      _ = ((fun l : {a : m // a ≠ i} ↦ R i l.1) ᵥ* (B' - z • 1)) ᵥ* R' :=
          (vecMul_vecMul _ _ _).symm
      _ = -(R i i • ((fun a : {a : m // a ≠ i} ↦ B i a.1) ᵥ* R')) := by
          rw [hsys, neg_vecMul, smul_vecMul]
  have hk := congrFun hrow k
  simpa [vecMul, dotProduct, R, R', B'] using hk

private lemma inv_sub_smul_one_offDiag_col {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℂ} (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (i : m)
    (j : {a : m // a ≠ i}) :
    (B - z • 1)⁻¹ j.1 i = -((B - z • 1)⁻¹ i i) *
      ∑ a : {a : m // a ≠ i},
        ((B.submatrix ((↑) : {a : m // a ≠ i} → m) ((↑) : {a : m // a ≠ i} → m) - z • 1)⁻¹) j a *
          B a.1 i := by
  let R := (B - z • 1)⁻¹
  let B' : Matrix {a : m // a ≠ i} {a : m // a ≠ i} ℂ := B.submatrix (↑) (↑)
  let R' := (B' - z • 1)⁻¹
  have hu := (isUnit_iff_isUnit_det _).mp (hB.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
  have hu' := (isUnit_iff_isUnit_det _).mp
    ((hB.submatrix ((↑) : {a : m // a ≠ i} → m)).isUnit_sub_smul_one_of_im_ne_zero
      (by simpa using hz))
  have hmul : (B - z • 1) * R = 1 := Matrix.mul_nonsing_inv _ hu
  have hmul' : R' * (B' - z • 1) = 1 := Matrix.nonsing_inv_mul _ hu'
  have hsys : (B' - z • 1) *ᵥ (fun l : {a : m // a ≠ i} ↦ R l.1 i) =
      -(R i i • fun a : {a : m // a ≠ i} ↦ B a.1 i) := by
    ext l
    have hl := congrFun (congrFun hmul l.1) i
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      show (1 : Matrix m m ℂ) l.1 i = 0 by simp [l.2],
      show (B - z • 1) l.1 i = B l.1 i by simp [l.2]] at hl
    have hbij : ∑ x ∈ Finset.univ.erase i, (B - z • 1) l.1 x * R x i =
        ∑ a : {a : m // a ≠ i}, (B' - z • 1) l a * R a.1 i := by
      refine Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_erase.mp hx).1⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun ⟨a, ha⟩ _ ↦ ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩, rfl⟩)
        (fun x hx ↦ by simp [B', Matrix.one_apply, Subtype.ext_iff])
    rw [hbij] at hl
    change ∑ a : {a : m // a ≠ i}, (B' - z • 1) l a * R a.1 i = -(R i i * B l.1 i)
    linear_combination hl
  have hcol : (fun l : {a : m // a ≠ i} ↦ R l.1 i) =
      -(R i i • (R' *ᵥ fun a : {a : m // a ≠ i} ↦ B a.1 i)) := by
    calc (fun l : {a : m // a ≠ i} ↦ R l.1 i)
        = (R' * (B' - z • 1)) *ᵥ (fun l : {a : m // a ≠ i} ↦ R l.1 i) := by
          rw [hmul', one_mulVec]
      _ = R' *ᵥ ((B' - z • 1) *ᵥ fun l : {a : m // a ≠ i} ↦ R l.1 i) :=
          (mulVec_mulVec _ _ _).symm
      _ = -(R i i • (R' *ᵥ fun a : {a : m // a ≠ i} ↦ B a.1 i)) := by
          rw [hsys, mulVec_neg, mulVec_smul]
  have hj := congrFun hcol j
  simpa [mulVec, dotProduct, R, R', B'] using hj

/-- **Off-diagonal row expansion for minor resolvents**: for Hermitian `A`, `z.im ≠ 0`, `i ∉ T`,
and `k ∉ insert i T`,
`jMinRes A T z i k = -jMinRes A T z i i * ∑ a : n, A i a * jMinRes A (insert i T) z a k`. -/
theorem minorRes_offDiag_eq (hA : A.IsHermitian) {T : Finset n} {z : ℂ} (hz : z.im ≠ 0)
    {i k : n} (hi : i ∉ T) (hk : k ∉ insert i T) :
    jMinRes A T z i k =
      -jMinRes A T z i i * ∑ a : n, A i a * jMinRes A (insert i T) z a k := by
  have hkT : k ∉ T := fun h ↦ hk (Finset.mem_insert_of_mem h)
  have hki : k ≠ i := fun h ↦ hk (Finset.mem_insert.mpr (Or.inl h))
  let AT : Matrix {b : n // b ∉ T} {b : n // b ∉ T} ℂ :=
    A.submatrix ((↑) : {b : n // b ∉ T} → n) ((↑) : {b : n // b ∉ T} → n)
  have hAT : AT.IsHermitian := hA.submatrix _
  let kSub : {x : {b : n // b ∉ T} // x ≠ ⟨i, hi⟩} :=
    ⟨⟨k, hkT⟩, fun h ↦ hki (congrArg Subtype.val h)⟩
  have hrow := inv_sub_smul_one_offDiag_row hAT hz ⟨i, hi⟩ kSub
  rw [minorRes_apply_of_notMem A hi hkT, minorRes_apply_of_notMem A hi hi]
  rw [hrow]
  congr 1
  symm
  calc ∑ a : n, A i a * jMinRes A (insert i T) z a k
      = ∑ a ∈ Finset.univ.filter (fun a : n ↦ a ∉ insert i T),
          A i a * jMinRes A (insert i T) z a k := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha ↦ ?_
        have haT : a ∈ insert i T := by
          by_contra h
          exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [minorRes_apply_of_mem_left A haT, mul_zero]
    _ = ∑ a : {x : {b : n // b ∉ T} // x ≠ ⟨i, hi⟩},
          AT ⟨i, hi⟩ a.1 * ((AT.submatrix (↑) (↑) - z • 1)⁻¹) a kSub := by
        refine Finset.sum_bij
          (fun a ha ↦ (subInsertEquiv hi).symm ⟨a, (Finset.mem_filter.mp ha).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a₁ ha₁ a₂ ha₂ h ↦ congrArg Subtype.val ((subInsertEquiv hi).symm.injective h))
          (fun b _ ↦ ⟨(subInsertEquiv hi b).1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (subInsertEquiv hi b).2⟩, by simp⟩)
          (fun a ha ↦ ?_)
        have ha_not : a ∉ insert i T := (Finset.mem_filter.mp ha).2
        rw [minorRes_insert_eq_submatrix_inv A hi ha_not hk]
        rfl

/-- **Rank-one minor resolvent update formula**: for Hermitian `A`, `z.im ≠ 0`, `k ∉ T`,
`i ∉ insert k T`, `j ∉ insert k T`,
`G^{(T)}_{ij} - G^{(Tk)}_{ij} = G^{(T)}_{ik} * G^{(T)}_{kj} / G^{(T)}_{kk}`. -/
theorem minorRes_sub_insert (hA : A.IsHermitian) {T : Finset n} {z : ℂ} (hz : z.im ≠ 0)
    {k i j : n} (hk : k ∉ T) (hi : i ∉ insert k T) (hj : j ∉ insert k T) :
    jMinRes A T z i j - jMinRes A (insert k T) z i j =
      jMinRes A T z i k * jMinRes A T z k j / jMinRes A T z k k := by
  have hiT : i ∉ T := fun h ↦ hi (Finset.mem_insert_of_mem h)
  have hjT : j ∉ T := fun h ↦ hj (Finset.mem_insert_of_mem h)
  have hik : i ≠ k := fun h ↦ hi (Finset.mem_insert.mpr (Or.inl h))
  have hjk : j ≠ k := fun h ↦ hj (Finset.mem_insert.mpr (Or.inl h))
  let AT : Matrix {b : n // b ∉ T} {b : n // b ∉ T} ℂ :=
    A.submatrix ((↑) : {b : n // b ∉ T} → n) ((↑) : {b : n // b ∉ T} → n)
  have hAT : AT.IsHermitian := hA.submatrix _
  let ii : {a : {b : n // b ∉ T} // a ≠ ⟨k, hk⟩} := (subInsertEquiv hk).symm ⟨i, hi⟩
  let jj : {a : {b : n // b ∉ T} // a ≠ ⟨k, hk⟩} := (subInsertEquiv hk).symm ⟨j, hj⟩
  have hmin := hAT.inv_sub_smul_one_apply_minor hz ⟨k, hk⟩ ii jj
  have hrow := inv_sub_smul_one_offDiag_row hAT hz ⟨k, hk⟩ jj
  have hcol := inv_sub_smul_one_offDiag_col hAT hz ⟨k, hk⟩ ii
  have hkk_ne : jMinRes A T z k k ≠ 0 := hA.jMinRes_diag_ne_zero hz hk
  rw [minorRes_apply_of_notMem A hiT hjT, minorRes_insert_eq_submatrix_inv A hk hi hj,
    minorRes_apply_of_notMem A hiT hk, minorRes_apply_of_notMem A hk hjT,
    minorRes_apply_of_notMem A hk hk]
  rw [minorRes_apply_of_notMem A hk hk] at hkk_ne
  change (AT - z • 1)⁻¹ ii.1 jj.1 -
      ((AT.submatrix (↑) (↑) - z • 1)⁻¹) ii jj =
    (AT - z • 1)⁻¹ ii.1 ⟨k, hk⟩ * (AT - z • 1)⁻¹ ⟨k, hk⟩ jj.1 / (AT - z • 1)⁻¹ ⟨k, hk⟩ ⟨k, hk⟩
  have hrow' : (AT - z • 1)⁻¹ ⟨k, hk⟩ jj.1 =
      -(AT - z • 1)⁻¹ ⟨k, hk⟩ ⟨k, hk⟩ *
        (star (fun a : {a : {b : n // b ∉ T} // a ≠ ⟨k, hk⟩} ↦ AT a.1 ⟨k, hk⟩) ᵥ*
          (AT.submatrix (↑) (↑) - z • 1)⁻¹) jj := by
    rw [hrow]; congr 1
    simp only [vecMul, dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← hAT.apply ⟨k, hk⟩ a.1]
  have hcol' : (AT - z • 1)⁻¹ ii.1 ⟨k, hk⟩ =
      -(AT - z • 1)⁻¹ ⟨k, hk⟩ ⟨k, hk⟩ *
        ((AT.submatrix (↑) (↑) - z • 1)⁻¹ *ᵥ
          fun a : {a : {b : n // b ∉ T} // a ≠ ⟨k, hk⟩} ↦ AT a.1 ⟨k, hk⟩) ii := by
    simpa [mulVec, dotProduct] using hcol
  rw [hmin, hrow', hcol']
  field_simp [hkk_ne]
  ring

/-- **Schur diagonal identity** for extended minor resolvents: for Hermitian `A`, `z.im ≠ 0`,
and `i ∉ T`,
`(jMinRes A T z i i)⁻¹ = A i i - z - ∑ a, ∑ b, A i a * jMinRes A (insert i T) z a b * A b i`. -/
theorem inv_minorRes_diag_eq (hA : A.IsHermitian) {T : Finset n} {z : ℂ} (hz : z.im ≠ 0)
    {i : n} (hi : i ∉ T) :
    (jMinRes A T z i i)⁻¹ =
      A i i - z - ∑ a : n, ∑ b : n, A i a * jMinRes A (insert i T) z a b * A b i := by
  let AT : Matrix {b : n // b ∉ T} {b : n // b ∉ T} ℂ :=
    A.submatrix ((↑) : {b : n // b ∉ T} → n) ((↑) : {b : n // b ∉ T} → n)
  have hAT : AT.IsHermitian := hA.submatrix _
  rw [minorRes_apply_of_notMem A hi hi]
  have hsch := hAT.inv_inv_sub_smul_one_apply_self (by simpa using hz) ⟨i, hi⟩
  rw [hsch]
  congr 1
  symm
  calc ∑ a : n, ∑ b : n, A i a * jMinRes A (insert i T) z a b * A b i
      = ∑ a ∈ Finset.univ.filter (fun a : n ↦ a ∉ insert i T),
          ∑ b ∈ Finset.univ.filter (fun b : n ↦ b ∉ insert i T),
            A i a * jMinRes A (insert i T) z a b * A b i := by
        symm
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha ↦ ?_).trans ?_
        · have haT : a ∈ insert i T := by
            by_contra h
            exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          exact Finset.sum_eq_zero fun b _ ↦ by rw [minorRes_apply_of_mem_left A haT]; simp
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          refine Finset.sum_subset (Finset.filter_subset _ _) fun b _ hb ↦ ?_
          have hbT : b ∈ insert i T := by
            by_contra h
            exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [minorRes_apply_of_mem_right A a hbT]; simp
    _ = ∑ a : {x : {b : n // b ∉ T} // x ≠ ⟨i, hi⟩},
          ∑ b : {x : {b : n // b ∉ T} // x ≠ ⟨i, hi⟩},
            star (AT a.1 ⟨i, hi⟩) * (((AT.submatrix (↑) (↑) - z • 1)⁻¹) a b * AT b.1 ⟨i, hi⟩) := by
        refine Finset.sum_bij (fun a ha ↦ (subInsertEquiv hi).symm ⟨a, (Finset.mem_filter.mp ha).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a₁ ha₁ a₂ ha₂ h ↦ congrArg Subtype.val ((subInsertEquiv hi).symm.injective h))
          (fun x _ ↦ ⟨(subInsertEquiv hi x).1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (subInsertEquiv hi x).2⟩, by simp⟩)
          fun a ha ↦ ?_
        have ha_not : a ∉ insert i T := (Finset.mem_filter.mp ha).2
        refine Finset.sum_bij (fun b hb ↦ (subInsertEquiv hi).symm ⟨b, (Finset.mem_filter.mp hb).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun b₁ hb₁ b₂ hb₂ h ↦ congrArg Subtype.val ((subInsertEquiv hi).symm.injective h))
          (fun y _ ↦ ⟨(subInsertEquiv hi y).1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (subInsertEquiv hi y).2⟩, by simp⟩)
          fun b hb ↦ ?_
        have hb_not : b ∉ insert i T := (Finset.mem_filter.mp hb).2
        rw [minorRes_insert_eq_submatrix_inv A hi ha_not hb_not]
        have hstar : star (AT ((subInsertEquiv hi).symm ⟨a, ha_not⟩).1 ⟨i, hi⟩) = A i a := by
          simpa [AT, subInsertEquiv] using hA.apply i a
        rw [hstar, mul_assoc]; rfl
    _ = star (fun a : {x : {b : n // b ∉ T} // x ≠ ⟨i, hi⟩} ↦ AT a.1 ⟨i, hi⟩) ⬝ᵥ
          ((AT.submatrix (↑) (↑) - z • 1)⁻¹ *ᵥ
            fun a : {x : {b : n // b ∉ T} // x ≠ ⟨i, hi⟩} ↦ AT a.1 ⟨i, hi⟩) := by
        simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]

/-- **Inverse-diagonal rank-one update** (core identity for fluctuation averaging):
for Hermitian `A`, `z.im ≠ 0`, `k ∉ T`, `i ∉ insert k T`,
`(G^{(T)}_{ii})⁻¹ - (G^{(Tk)}_{ii})⁻¹ =`
`-G^{(T)}_{ik} G^{(T)}_{ki} / (G^{(T)}_{ii} G^{(Tk)}_{ii} G^{(T)}_{kk})`. -/
theorem inv_minorRes_diag_sub_insert (hA : A.IsHermitian) {T : Finset n} {z : ℂ} (hz : z.im ≠ 0)
    {k i : n} (hk : k ∉ T) (hi : i ∉ insert k T) :
    (jMinRes A T z i i)⁻¹ - (jMinRes A (insert k T) z i i)⁻¹ =
      -(jMinRes A T z i k * jMinRes A T z k i) /
        (jMinRes A T z i i * jMinRes A (insert k T) z i i * jMinRes A T z k k) := by
  have hiT : i ∉ T := fun h ↦ hi (Finset.mem_insert_of_mem h)
  have h1 : jMinRes A T z i i ≠ 0 := hA.jMinRes_diag_ne_zero hz hiT
  have h2 : jMinRes A (insert k T) z i i ≠ 0 := hA.jMinRes_diag_ne_zero hz hi
  have h3 : jMinRes A T z k k ≠ 0 := hA.jMinRes_diag_ne_zero hz hk
  have hsub := hA.minorRes_sub_insert hz hk hi hi
  field_simp [h1, h2, h3]
  have hmul : (jMinRes A T z i i - jMinRes A (insert k T) z i i) * jMinRes A T z k k =
      jMinRes A T z i k * jMinRes A T z k i := by
    rw [hsub, div_mul_cancel₀ _ h3]
  linear_combination -hmul

private lemma sum_minorRes_diag_eq_trace (A : Matrix n n ℂ) (T : Finset n) (z : ℂ) :
    ∑ j : n, jMinRes A T z j j =
      ((A.submatrix ((↑) : {b : n // b ∉ T} → n) ((↑) : {b : n // b ∉ T} → n) -
        z • 1)⁻¹).trace := by
  rw [Matrix.trace]
  calc ∑ j : n, jMinRes A T z j j
      = ∑ j ∈ Finset.univ.filter (fun j : n ↦ j ∉ T), jMinRes A T z j j := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
        exact minorRes_apply_of_mem_left A (by simpa using hj) j
    _ = ∑ j : {b : n // b ∉ T},
          (A.submatrix ((↑) : {b : n // b ∉ T} → n) ((↑) : {b : n // b ∉ T} → n) -
            z • 1)⁻¹ j j := by
        refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩)
          fun j hj ↦ minorRes_apply_of_notMem A (Finset.mem_filter.mp hj).2
            (Finset.mem_filter.mp hj).2

private lemma sum_minorRes_insert_diag_eq_trace (A : Matrix n n ℂ) {T : Finset n} (z : ℂ)
    {i : n} (hi : i ∉ T) :
    let AT : Matrix {b : n // b ∉ T} {b : n // b ∉ T} ℂ :=
      A.submatrix ((↑) : {b : n // b ∉ T} → n) ((↑) : {b : n // b ∉ T} → n)
    ∑ j : n, jMinRes A (insert i T) z j j =
      ((AT.submatrix ((↑) : {x : {b : n // b ∉ T} // x ≠ ⟨i, hi⟩} → {b : n // b ∉ T})
        ((↑) : {x : {b : n // b ∉ T} // x ≠ ⟨i, hi⟩} → {b : n // b ∉ T}) - z • 1)⁻¹).trace := by
  intro AT
  rw [Matrix.trace]
  calc ∑ j : n, jMinRes A (insert i T) z j j
      = ∑ j ∈ Finset.univ.filter (fun j : n ↦ j ∉ insert i T),
          jMinRes A (insert i T) z j j := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
        have hjT : j ∈ insert i T := by
          by_contra h
          exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact minorRes_apply_of_mem_left A hjT j
    _ = _ := by
        refine Finset.sum_bij
          (fun j hj ↦ (subInsertEquiv hi).symm ⟨j, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a₁ ha₁ a₂ ha₂ h ↦ congrArg Subtype.val ((subInsertEquiv hi).symm.injective h))
          (fun x _ ↦ ⟨(subInsertEquiv hi x).1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (subInsertEquiv hi x).2⟩, by simp⟩)
          fun j hj ↦ minorRes_insert_eq_submatrix_inv A hi
            (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hj).2

/-- **Sharp trace-difference bound** for minor resolvents: for Hermitian `A`, `0 < z.im`, and
`i ∉ T`,
`‖∑ j, jMinRes A T z j j - ∑ j, jMinRes A (insert i T) z j j‖ ≤`
`  ‖jMinRes A T z i i‖ * (1 + (∑ a, ∑ b, A i a * G^{(iT)}_{ab} * A b i).im / z.im)`. -/
theorem norm_minorRes_trace_sub_insert_le_sharp (hA : A.IsHermitian) {T : Finset n} {z : ℂ}
    (hz : 0 < z.im) {i : n} (hi : i ∉ T) :
    ‖(∑ j : n, jMinRes A T z j j) - (∑ j : n, jMinRes A (insert i T) z j j)‖ ≤
      ‖jMinRes A T z i i‖ *
        (1 + (∑ a : n, ∑ b : n, A i a * jMinRes A (insert i T) z a b * A b i).im / z.im) := by
  let AT : Matrix {b : n // b ∉ T} {b : n // b ∉ T} ℂ :=
    A.submatrix ((↑) : {b : n // b ∉ T} → n) ((↑) : {b : n // b ∉ T} → n)
  have hAT : AT.IsHermitian := hA.submatrix _
  rw [sum_minorRes_diag_eq_trace A T z, sum_minorRes_insert_diag_eq_trace A z hi,
    hAT.trace_inv_sub_smul_one_sub_minor hz.ne' ⟨i, hi⟩, norm_mul,
    ← minorRes_apply_of_notMem A hi hi]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h1 := hAT.norm_one_add_star_dotProduct_minor_sq_le hz.ne' ⟨i, hi⟩
  have h2 := hAT.im_neg_inv_inv_sub_smul_one_apply_self hz.ne' ⟨i, hi⟩
  have hinv_eq := hA.inv_minorRes_diag_eq hz.ne' hi
  have hAii_im : (A i i).im = 0 := by simpa [Complex.conj_eq_iff_im] using hA.apply i i
  have him_eq : (-((AT - z • 1)⁻¹ ⟨i, hi⟩ ⟨i, hi⟩)⁻¹).im =
      z.im + (∑ a : n, ∑ b : n, A i a * jMinRes A (insert i T) z a b * A b i).im := by
    rw [← minorRes_apply_of_notMem A hi hi, hinv_eq]
    simp [hAii_im]; ring
  have hsum_eq : 1 + ∑ j : {x : {b : n // b ∉ T} // x ≠ ⟨i, hi⟩},
      ‖(((AT.submatrix (↑) (↑) - z • 1)⁻¹) *ᵥ
        fun a : {x : {b : n // b ∉ T} // x ≠ ⟨i, hi⟩} ↦ AT a.1 ⟨i, hi⟩) j‖ ^ 2 =
      1 + (∑ a : n, ∑ b : n, A i a * jMinRes A (insert i T) z a b * A b i).im / z.im := by
    rw [him_eq] at h2
    field_simp [hz.ne']
    linarith
  exact h1.trans_eq hsum_eq

/-- Unconditional trace-difference bound for minor resolvents:
`‖(∑ j, jMinRes A T z j j) - (∑ j, jMinRes A (insert i T) z j j)‖ ≤ z.im⁻¹`. -/
theorem norm_minorRes_trace_sub_insert_le (hA : A.IsHermitian) {T : Finset n} {z : ℂ}
    (hz : 0 < z.im) {i : n} (hi : i ∉ T) :
    ‖(∑ j : n, jMinRes A T z j j) - (∑ j : n, jMinRes A (insert i T) z j j)‖ ≤ z.im⁻¹ := by
  let AT : Matrix {b : n // b ∉ T} {b : n // b ∉ T} ℂ :=
    A.submatrix ((↑) : {b : n // b ∉ T} → n) ((↑) : {b : n // b ∉ T} → n)
  have hAT : AT.IsHermitian := hA.submatrix _
  rw [sum_minorRes_diag_eq_trace A T z, sum_minorRes_insert_diag_eq_trace A z hi]
  exact hAT.norm_trace_inv_sub_smul_one_sub_minor_le hz ⟨i, hi⟩

/-- Exact averaged self-consistent semicircle residual identity (eliminating `R i i` linearly up
to quadratic error): for Hermitian `A` on `[Nonempty n]` and `z.im ≠ 0`,
`(-z - m_A) * semicircleResidual 0 1 z m_A =`
`  (card n)⁻¹ * ∑ i, schurFluct i - (card n)⁻¹ * ∑ i, schurFluct i ^ 2 * R i i`. -/
theorem neg_add_mul_semicircleResidual_eq [Nonempty n] (hA : A.IsHermitian) {z : ℂ}
    (hz : z.im ≠ 0) :
    let mA : ℂ := ((Fintype.card n : ℂ)⁻¹) * (A - z • 1)⁻¹.trace
    (-z - mA) * ProbabilityTheory.semicircleResidual 0 1 z mA =
      ((Fintype.card n : ℂ)⁻¹) * ∑ i : n, A.schurFluctuation 1 z i -
        ((Fintype.card n : ℂ)⁻¹) *
          ∑ i : n, A.schurFluctuation 1 z i ^ 2 * (A - z • 1)⁻¹ i i := by
  intro mA
  rw [hA.semicircleResidual_normalized_trace_eq 1 hz]
  have hterm : ∀ i : n,
      (-z - mA) * (A.schurFluctuation 1 z i * (A - z • 1)⁻¹ i i) =
        A.schurFluctuation 1 z i - A.schurFluctuation 1 z i ^ 2 * (A - z • 1)⁻¹ i i := fun i ↦ by
    have hRii_ne : (A - z • 1)⁻¹ i i ≠ 0 := by
      have := hA.jMinRes_diag_ne_zero (T := ∅) hz (Finset.notMem_empty i)
      simpa using this
    have hinv : (A - z • 1)⁻¹ i i = (A.schurFluctuation 1 z i - z - mA)⁻¹ := by
      have h0 := hA.inv_sub_smul_one_apply_self_eq_schurFluctuation 1 hz i
      simpa [mA] using h0
    have h1 : (A.schurFluctuation 1 z i - z - mA) * (A - z • 1)⁻¹ i i = 1 := by
      have hne : A.schurFluctuation 1 z i - z - mA ≠ 0 := fun h0 ↦
        hRii_ne (by simpa [h0] using hinv)
      rw [hinv, mul_inv_cancel₀ hne]
    linear_combination A.schurFluctuation 1 z i * h1
  calc (-z - mA) * (((Fintype.card n : ℂ)⁻¹) *
          ∑ i : n, A.schurFluctuation 1 z i * (A - z • 1)⁻¹ i i)
      = ((Fintype.card n : ℂ)⁻¹) * ∑ i : n,
          (-z - mA) * (A.schurFluctuation 1 z i * (A - z • 1)⁻¹ i i) := by
        rw [mul_left_comm, Finset.mul_sum]
    _ = ((Fintype.card n : ℂ)⁻¹) * ∑ i : n,
          (A.schurFluctuation 1 z i - A.schurFluctuation 1 z i ^ 2 * (A - z • 1)⁻¹ i i) := by
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = _ := by rw [Finset.sum_sub_distrib, mul_sub]

/-- Decomposition of `A.schurFluctuation 1 z i` into centered fluctuation `Z_i` plus trace bias
`m_A - (card n)⁻¹ * ∑ a, jMinRes A {i} z a a`. -/
theorem schurFluctuation_eq_minorRes (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (i : n) :
    A.schurFluctuation 1 z i =
      (A i i - ((∑ a : n, ∑ b : n, A i a * jMinRes A {i} z a b * A b i) -
          ((Fintype.card n : ℂ)⁻¹) * ∑ a : n, jMinRes A {i} z a a)) +
        (((Fintype.card n : ℂ)⁻¹) * (A - z • 1)⁻¹.trace -
          ((Fintype.card n : ℂ)⁻¹) * ∑ a : n, jMinRes A {i} z a a) := by
  have h1 := hA.inv_sub_smul_one_apply_self_eq_schurFluctuation 1 hz i
  have h2 := hA.inv_minorRes_diag_eq (T := ∅) hz (Finset.notMem_empty i)
  have hins : insert i (∅ : Finset n) = {i} := rfl
  simp only [jMinRes_empty, hins] at h2
  have hinv1 : ((A - z • 1)⁻¹ i i)⁻¹ =
      A.schurFluctuation 1 z i - z - ((Fintype.card n : ℂ)⁻¹) * (A - z • 1)⁻¹.trace := by
    rw [h1, inv_inv]; simp
  linear_combination h2 - hinv1

end IsHermitian

end Matrix

end
