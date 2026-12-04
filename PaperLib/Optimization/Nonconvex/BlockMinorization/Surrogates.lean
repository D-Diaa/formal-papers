module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Matrix.Order
import PaperLib.LinearAlgebra.Matrix.Woodbury

/-!
# Analytic, Matrix, and Log-Determinant Minorization Surrogates

Reusable analytic and Hermitian matrix minorizers and majorizers for block
minorization-maximization (BMM).

## Main results

- **Scalar quadratic-over-linear minorizer**:
  `PaperLib.Optimization.div_normSq_ge_minorizer`,
  `PaperLib.Optimization.div_normSq_minorizer_self`,
  `PaperLib.Optimization.div_normSq_minorizer_eq_iff`, and real counterparts
  `PaperLib.Optimization.div_sq_ge_minorizer`,
  `PaperLib.Optimization.div_sq_minorizer_self`,
  `PaperLib.Optimization.div_sq_minorizer_eq_iff`.
- **Scalar fractional-log minorizer**:
  `PaperLib.Optimization.log_one_add_div_normSq_ge_minorizer`,
  `PaperLib.Optimization.log_one_add_div_normSq_minorizer_self`,
  `PaperLib.Optimization.log_one_add_div_normSq_aux_eq`, and
  `PaperLib.Optimization.log_one_add_div_sq_ge_minorizer`.
- **Hermitian Loewner quadratic majorizer and rank-one bound**:
  `PaperLib.Optimization.re_dotProduct_mulVec_le_majorizer`,
  `PaperLib.Optimization.re_dotProduct_mulVec_majorizer_self`,
  `PaperLib.Optimization.re_dotProduct_mulVec_majorizer_eq_iff`,
  `PaperLib.Optimization.re_trace_conjTranspose_mul_le_majorizer`,
  `PaperLib.Optimization.re_trace_conjTranspose_mul_majorizer_self`, and
  `PaperLib.Optimization.vecMulVec_self_star_le_normSq_smul_one`.
- **Matrix `logDet` minorizer & Woodbury identities**:
  `PaperLib.Optimization.woodbury_capacitance_inv_eq`,
  `PaperLib.Optimization.woodbury_inv_mul_eq`,
  `PaperLib.Optimization.logDet_one_add_conjTranspose_mul_inv_ge`,
  `PaperLib.Optimization.logDet_one_add_conjTranspose_mul_inv_self`, and
  `PaperLib.Optimization.logDet_one_add_conjTranspose_mul_inv_ge_aux`.

## References

- D. R. Hunter and K. Lange, *A Tutorial on MM Algorithms*, The American Statistician **58**
  (2004), no. 1, 30–37, DOI `10.1198/0003130042836`.
- M. Razaviyayn, M. Hong, and Z.-Q. Luo, *A Unified Convergence Analysis of Block Successive
  Minimization Methods for Nonsmooth Optimization*, SIAM Journal on Optimization **23** (2013),
  no. 2, 1126–1153, DOI `10.1137/120891009`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  DOI `10.1017/cbo9781139020411`.
-/

public section
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
namespace PaperLib.Optimization

private lemma star_self_eq_normSq (z : ℂ) : star z * z = Complex.ofReal (‖z‖ ^ 2) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]

private lemma re_star_self_eq_normSq (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [star_self_eq_normSq, Complex.ofReal_re]

private lemma re_coe (r : ℝ) : RCLike.re (Complex.ofReal r) = r := rfl

/-! ### 1. Quadratic-over-linear minorizer -/

section QuadOverLinear

/-- **Complex quadratic-over-linear minorizer.** For `z₁, w₁ : ℂ` and positive reals `z₂, w₂ > 0`,
`‖z₁‖ ^ 2 / z₂` is minorized at `(w₁, w₂)` by the real-affine function
`2 * (star w₁ * z₁).re / w₂ - ‖w₁‖ ^ 2 / w₂ ^ 2 * z₂`. -/
theorem div_normSq_ge_minorizer (z₁ w₁ : ℂ) {z₂ w₂ : ℝ} (hz₂ : 0 < z₂) (hw₂ : 0 < w₂) :
    2 * (star w₁ * z₁).re / w₂ - ‖w₁‖ ^ 2 / w₂ ^ 2 * z₂ ≤ ‖z₁‖ ^ 2 / z₂ := by
  have hexp : Complex.normSq ((w₂ : ℂ) * z₁ - (z₂ : ℂ) * w₁) =
      w₂ ^ 2 * ‖z₁‖ ^ 2 - 2 * z₂ * w₂ * (star w₁ * z₁).re + z₂ ^ 2 * ‖w₁‖ ^ 2 := by
    simp only [Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_ofReal,
      ← Complex.normSq_eq_norm_sq, Complex.star_def]
    have hre : (((w₂ : ℂ) * z₁) * starRingEnd ℂ ((z₂ : ℂ) * w₁)).re =
        z₂ * w₂ * (starRingEnd ℂ w₁ * z₁).re := by
      simp only [map_mul, Complex.conj_ofReal]
      rw [show ((w₂ : ℂ) * z₁) * ((z₂ : ℂ) * starRingEnd ℂ w₁) =
          ((z₂ * w₂ : ℝ) : ℂ) * (starRingEnd ℂ w₁ * z₁) by push_cast; ring, Complex.re_ofReal_mul]
    rw [hre]; ring
  rw [← sub_nonneg, show ‖z₁‖ ^ 2 / z₂ - (2 * (star w₁ * z₁).re / w₂ - ‖w₁‖ ^ 2 / w₂ ^ 2 * z₂) =
      Complex.normSq ((w₂ : ℂ) * z₁ - (z₂ : ℂ) * w₁) / (z₂ * w₂ ^ 2) by
    rw [hexp]; field_simp; ring]
  exact div_nonneg (Complex.normSq_nonneg _) (by positivity)

/-- Equality holds in `PaperLib.Optimization.div_normSq_ge_minorizer` at
`(z₁, z₂) = (w₁, w₂)`. -/
theorem div_normSq_minorizer_self (w₁ : ℂ) (w₂ : ℝ) :
    2 * (star w₁ * w₁).re / w₂ - ‖w₁‖ ^ 2 / w₂ ^ 2 * w₂ = ‖w₁‖ ^ 2 / w₂ := by
  rw [re_star_self_eq_normSq]
  by_cases hw₂ : w₂ = 0
  · simp [hw₂]
  · field_simp; ring

/-- Exact equality characterization for `PaperLib.Optimization.div_normSq_ge_minorizer`: equality
holds if and only if `z₁ = ((z₂ / w₂ : ℝ) : ℂ) * w₁`. -/
theorem div_normSq_minorizer_eq_iff (z₁ w₁ : ℂ) {z₂ w₂ : ℝ} (hz₂ : 0 < z₂) (hw₂ : 0 < w₂) :
    (2 * (star w₁ * z₁).re / w₂ - ‖w₁‖ ^ 2 / w₂ ^ 2 * z₂ = ‖z₁‖ ^ 2 / z₂) ↔
      z₁ = ((z₂ / w₂ : ℝ) : ℂ) * w₁ := by
  have hexp : Complex.normSq ((w₂ : ℂ) * z₁ - (z₂ : ℂ) * w₁) =
      w₂ ^ 2 * ‖z₁‖ ^ 2 - 2 * z₂ * w₂ * (star w₁ * z₁).re + z₂ ^ 2 * ‖w₁‖ ^ 2 := by
    simp only [Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_ofReal,
      ← Complex.normSq_eq_norm_sq, Complex.star_def]
    have hre : (((w₂ : ℂ) * z₁) * starRingEnd ℂ ((z₂ : ℂ) * w₁)).re =
        z₂ * w₂ * (starRingEnd ℂ w₁ * z₁).re := by
      simp only [map_mul, Complex.conj_ofReal]
      rw [show ((w₂ : ℂ) * z₁) * ((z₂ : ℂ) * starRingEnd ℂ w₁) =
          ((z₂ * w₂ : ℝ) : ℂ) * (starRingEnd ℂ w₁ * z₁) by push_cast; ring, Complex.re_ofReal_mul]
    rw [hre]; ring
  have hdiff : ‖z₁‖ ^ 2 / z₂ - (2 * (star w₁ * z₁).re / w₂ - ‖w₁‖ ^ 2 / w₂ ^ 2 * z₂) =
      Complex.normSq ((w₂ : ℂ) * z₁ - (z₂ : ℂ) * w₁) / (z₂ * w₂ ^ 2) := by
    rw [hexp]; field_simp; ring
  have hden : (z₂ * w₂ ^ 2) ≠ 0 := by positivity
  rw [eq_comm, ← sub_eq_zero, hdiff, div_eq_zero_iff, or_iff_left hden, Complex.normSq_eq_zero,
    sub_eq_zero]
  constructor
  · intro h
    calc z₁ = (w₂ : ℂ)⁻¹ * ((w₂ : ℂ) * z₁) := by
          rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hw₂.ne'), one_mul]
      _ = (w₂ : ℂ)⁻¹ * ((z₂ : ℂ) * w₁) := by rw [h]
      _ = ((z₂ / w₂ : ℝ) : ℂ) * w₁ := by push_cast; ring
  · intro h; rw [h]; push_cast
    rw [← mul_assoc, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hw₂.ne')]

/-- **Real quadratic-over-linear minorizer.** For `x₁, y₁ : ℝ` and positive reals `x₂, y₂ > 0`,
`x₁ ^ 2 / x₂` is minorized at `(y₁, y₂)` by `2 * (y₁ * x₁) / y₂ - y₁ ^ 2 / y₂ ^ 2 * x₂`. -/
theorem div_sq_ge_minorizer (x₁ y₁ : ℝ) {x₂ y₂ : ℝ} (hx₂ : 0 < x₂) (hy₂ : 0 < y₂) :
    2 * (y₁ * x₁) / y₂ - y₁ ^ 2 / y₂ ^ 2 * x₂ ≤ x₁ ^ 2 / x₂ := by
  simpa [Complex.star_def] using div_normSq_ge_minorizer (x₁ : ℂ) (y₁ : ℂ) hx₂ hy₂

/-- Equality holds in `PaperLib.Optimization.div_sq_ge_minorizer` at `(x₁, x₂) = (y₁, y₂)`. -/
theorem div_sq_minorizer_self (y₁ y₂ : ℝ) :
    2 * (y₁ * y₁) / y₂ - y₁ ^ 2 / y₂ ^ 2 * y₂ = y₁ ^ 2 / y₂ := by
  simpa [Complex.star_def] using div_normSq_minorizer_self (y₁ : ℂ) y₂

/-- Exact equality characterization for `PaperLib.Optimization.div_sq_ge_minorizer`: equality
holds if and only if `x₁ = (x₂ / y₂) * y₁`. -/
theorem div_sq_minorizer_eq_iff (x₁ y₁ : ℝ) {x₂ y₂ : ℝ} (hx₂ : 0 < x₂) (hy₂ : 0 < y₂) :
    (2 * (y₁ * x₁) / y₂ - y₁ ^ 2 / y₂ ^ 2 * x₂ = x₁ ^ 2 / x₂) ↔ x₁ = (x₂ / y₂) * y₁ := by
  have hc := div_normSq_minorizer_eq_iff (x₁ : ℂ) (y₁ : ℂ) hx₂ hy₂
  simpa [Complex.star_def, ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_inj] using hc

end QuadOverLinear

/-! ### 2. Scalar fractional-log minorizer -/

section ScalarLogMM

/-- **Scalar fractional-log minorizer.** For `x, x₀ : ℂ` and `y, y₀ : ℝ` with `0 < y` and `0 < y₀`,
`Real.log (1 + ‖x‖ ^ 2 / y)` is minorized at `(x₀, y₀)` by the real-quadratic concave surrogate
`-‖x₀‖ ^ 2 / (y₀ * (y₀ + ‖x₀‖ ^ 2)) * (y + ‖x‖ ^ 2) + 2 / y₀ * (star x₀ * x).re +
Real.log (1 + ‖x₀‖ ^ 2 / y₀) - ‖x₀‖ ^ 2 / y₀`. -/
theorem log_one_add_div_normSq_ge_minorizer (x x₀ : ℂ) {y y₀ : ℝ} (hy : 0 < y) (hy₀ : 0 < y₀) :
    -‖x₀‖ ^ 2 / (y₀ * (y₀ + ‖x₀‖ ^ 2)) * (y + ‖x‖ ^ 2) + 2 / y₀ * (star x₀ * x).re +
      Real.log (1 + ‖x₀‖ ^ 2 / y₀) - ‖x₀‖ ^ 2 / y₀ ≤
      Real.log (1 + ‖x‖ ^ 2 / y) := by
  have hyx : 0 < y + ‖x‖ ^ 2 := by positivity
  have hyx₀ : 0 < y₀ + ‖x₀‖ ^ 2 := by positivity
  set r : ℝ := (y / (y + ‖x‖ ^ 2)) / (y₀ / (y₀ + ‖x₀‖ ^ 2))
  have hr_pos : 0 < r := div_pos (div_pos hy hyx) (div_pos hy₀ hyx₀)
  have hlog_sub : Real.log (1 + ‖x‖ ^ 2 / y) - Real.log (1 + ‖x₀‖ ^ 2 / y₀) = -Real.log r := by
    rw [show 1 + ‖x‖ ^ 2 / y = (y + ‖x‖ ^ 2) / y by field_simp,
      show 1 + ‖x₀‖ ^ 2 / y₀ = (y₀ + ‖x₀‖ ^ 2) / y₀ by field_simp,
      Real.log_div hyx.ne' hy.ne', Real.log_div hyx₀.ne' hy₀.ne',
      Real.log_div (div_pos hy hyx).ne' (div_pos hy₀ hyx₀).ne',
      Real.log_div hy.ne' hyx.ne', Real.log_div hy₀.ne' hyx₀.ne']; ring
  have h1m : 1 - r ≤ -Real.log r := by linarith [Real.log_le_sub_one_of_pos hr_pos]
  rw [show 1 - r = -(‖x₀‖ ^ 2 / y₀) + ((y₀ + ‖x₀‖ ^ 2) / y₀) * (‖x‖ ^ 2 / (y + ‖x‖ ^ 2)) by
    simp only [r]; field_simp; ring, ← hlog_sub] at h1m
  have hmul :=
    mul_le_mul_of_nonneg_left (div_normSq_ge_minorizer x x₀ hyx hyx₀) (div_pos hyx₀ hy₀).le
  rw [show ((y₀ + ‖x₀‖ ^ 2) / y₀) * (2 * (star x₀ * x).re / (y₀ + ‖x₀‖ ^ 2) -
      ‖x₀‖ ^ 2 / (y₀ + ‖x₀‖ ^ 2) ^ 2 * (y + ‖x‖ ^ 2)) =
      -(‖x₀‖ ^ 2 / (y₀ * (y₀ + ‖x₀‖ ^ 2))) * (y + ‖x‖ ^ 2) + 2 / y₀ * (star x₀ * x).re by
    field_simp; ring] at hmul
  simp only [neg_div]; linarith

/-- Equality holds in `PaperLib.Optimization.log_one_add_div_normSq_ge_minorizer` at
`(x, y) = (x₀, y₀)`. -/
theorem log_one_add_div_normSq_minorizer_self (x₀ : ℂ) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    -‖x₀‖ ^ 2 / (y₀ * (y₀ + ‖x₀‖ ^ 2)) * (y₀ + ‖x₀‖ ^ 2) + 2 / y₀ * (star x₀ * x₀).re +
      Real.log (1 + ‖x₀‖ ^ 2 / y₀) - ‖x₀‖ ^ 2 / y₀ =
      Real.log (1 + ‖x₀‖ ^ 2 / y₀) := by
  have hyx₀ : (y₀ + ‖x₀‖ ^ 2) ≠ 0 := by positivity
  rw [re_star_self_eq_normSq]; field_simp; ring

/-- **Equivalent `(u₀, w₀)` quadratic auxiliary form** of the scalar fractional-log minorizer:
with `u₀ = x₀ / (y₀ + ‖x₀‖ ^ 2)` and `w₀ = 1 + ‖x₀‖ ^ 2 / y₀`, the minorizer equals
`Real.log w₀ - w₀ * (1 - 2 * (star u₀ * x).re + ‖u₀‖ ^ 2 * (y + ‖x‖ ^ 2)) + 1`. -/
theorem log_one_add_div_normSq_aux_eq (x x₀ : ℂ) {y y₀ : ℝ} (hy₀ : 0 < y₀) :
    let u₀ : ℂ := x₀ / ((y₀ + ‖x₀‖ ^ 2 : ℝ) : ℂ);
    let w₀ : ℝ := 1 + ‖x₀‖ ^ 2 / y₀;
    -‖x₀‖ ^ 2 / (y₀ * (y₀ + ‖x₀‖ ^ 2)) * (y + ‖x‖ ^ 2) + 2 / y₀ * (star x₀ * x).re +
        Real.log (1 + ‖x₀‖ ^ 2 / y₀) - ‖x₀‖ ^ 2 / y₀ =
      Real.log w₀ - w₀ * (1 - 2 * (star u₀ * x).re + ‖u₀‖ ^ 2 * (y + ‖x‖ ^ 2)) + 1 := by
  dsimp only
  have hyx₀ : y₀ + ‖x₀‖ ^ 2 ≠ 0 := by positivity
  have hu_norm : ‖x₀ / ((y₀ + ‖x₀‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 = ‖x₀‖ ^ 2 / (y₀ + ‖x₀‖ ^ 2) ^ 2 := by
    rw [norm_div, Complex.norm_of_nonneg (by positivity : 0 ≤ y₀ + ‖x₀‖ ^ 2), div_pow]
  have hu_re : (star (x₀ / ((y₀ + ‖x₀‖ ^ 2 : ℝ) : ℂ)) * x).re =
      (star x₀ * x).re / (y₀ + ‖x₀‖ ^ 2) := by
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, div_mul_eq_mul_div,
      div_eq_mul_inv, show (((y₀ + ‖x₀‖ ^ 2 : ℝ) : ℂ))⁻¹ = (((y₀ + ‖x₀‖ ^ 2)⁻¹ : ℝ) : ℂ) by
        push_cast; rfl, mul_comm, Complex.re_ofReal_mul]
    ring
  rw [hu_norm, hu_re]
  field_simp [hy₀.ne', hyx₀]
  ring

/-- Real specialization of `PaperLib.Optimization.log_one_add_div_normSq_ge_minorizer`. -/
theorem log_one_add_div_sq_ge_minorizer (x x₀ : ℝ) {y y₀ : ℝ} (hy : 0 < y) (hy₀ : 0 < y₀) :
    -x₀ ^ 2 / (y₀ * (y₀ + x₀ ^ 2)) * (y + x ^ 2) + 2 / y₀ * (x₀ * x) +
      Real.log (1 + x₀ ^ 2 / y₀) - x₀ ^ 2 / y₀ ≤
      Real.log (1 + x ^ 2 / y) := by
  simpa [Complex.star_def] using log_one_add_div_normSq_ge_minorizer (x : ℂ) (x₀ : ℂ) hy hy₀

end ScalarLogMM

/-! ### 3. Hermitian Loewner quadratic majorizer & rank-one bound -/

section LoewnerQuadMM

/-- **Hermitian Loewner quadratic majorizer (vector form).** For Hermitian `L, M : Matrix n n ℂ`
with `(M - L).PosSemidef`, the quadratic form `(star x ⬝ᵥ (L *ᵥ x)).re` is majorized at `x₀` by
`(star x ⬝ᵥ (M *ᵥ x)).re + 2 * (star x ⬝ᵥ ((L - M) *ᵥ x₀)).re + (star x₀ ⬝ᵥ ((M - L) *ᵥ x₀)).re`.
-/
theorem re_dotProduct_mulVec_le_majorizer {n : Type*} [Fintype n] {L M : Matrix n n ℂ}
    (hL : L.IsHermitian) (hM : M.IsHermitian) (hML : (M - L).PosSemidef) (x x₀ : n → ℂ) :
    (star x ⬝ᵥ (L *ᵥ x)).re ≤
      (star x ⬝ᵥ (M *ᵥ x)).re + 2 * (star x ⬝ᵥ ((L - M) *ᵥ x₀)).re +
        (star x₀ ⬝ᵥ ((M - L) *ᵥ x₀)).re := by
  have hnonneg : 0 ≤ (star (x - x₀) ⬝ᵥ ((M - L) *ᵥ (x - x₀))).re :=
    hML.re_dotProduct_nonneg (x - x₀)
  have hcross : (star x₀ ⬝ᵥ ((M - L) *ᵥ x)).re = (star x ⬝ᵥ ((M - L) *ᵥ x₀)).re := by
    have hstar : star (star x₀ ⬝ᵥ ((M - L) *ᵥ x)) = star x ⬝ᵥ ((M - L) *ᵥ x₀) := by
      rw [star_dotProduct, star_mulVec, star_star, dotProduct_mulVec, (hM.sub hL).eq]
    simpa [Complex.star_def] using congrArg Complex.re hstar
  have hexp1 : (star (x - x₀) ⬝ᵥ ((M - L) *ᵥ (x - x₀))).re =
      (star x ⬝ᵥ (M *ᵥ x)).re - (star x ⬝ᵥ (L *ᵥ x)).re +
        2 * (star x ⬝ᵥ ((L - M) *ᵥ x₀)).re + (star x₀ ⬝ᵥ ((M - L) *ᵥ x₀)).re := by
    rw [show star (x - x₀) ⬝ᵥ ((M - L) *ᵥ (x - x₀)) =
        star x ⬝ᵥ ((M - L) *ᵥ x) - star x₀ ⬝ᵥ ((M - L) *ᵥ x) -
          star x ⬝ᵥ ((M - L) *ᵥ x₀) + star x₀ ⬝ᵥ ((M - L) *ᵥ x₀) by
      simp only [star_sub, sub_dotProduct, dotProduct_sub, mulVec_sub]; ring]
    simp only [Complex.add_re, Complex.sub_re]
    rw [hcross, show (star x ⬝ᵥ ((M - L) *ᵥ x)).re =
        (star x ⬝ᵥ (M *ᵥ x)).re - (star x ⬝ᵥ (L *ᵥ x)).re by simp [sub_mulVec, dotProduct_sub],
      show (star x ⬝ᵥ ((M - L) *ᵥ x₀)).re = -(star x ⬝ᵥ ((L - M) *ᵥ x₀)).re by
        simp only [sub_mulVec, dotProduct_sub, Complex.sub_re]; ring]
    ring
  linarith

/-- Equality holds in `PaperLib.Optimization.re_dotProduct_mulVec_le_majorizer` at `x = x₀`. -/
theorem re_dotProduct_mulVec_majorizer_self {n : Type*} [Fintype n]
    (L M : Matrix n n ℂ) (x₀ : n → ℂ) :
    (star x₀ ⬝ᵥ (L *ᵥ x₀)).re =
      (star x₀ ⬝ᵥ (M *ᵥ x₀)).re + 2 * (star x₀ ⬝ᵥ ((L - M) *ᵥ x₀)).re +
        (star x₀ ⬝ᵥ ((M - L) *ᵥ x₀)).re := by
  simp only [sub_mulVec, dotProduct_sub, Complex.sub_re]; ring

/-- Exact equality characterization for
`PaperLib.Optimization.re_dotProduct_mulVec_le_majorizer`: equality holds if and only if
`(M - L) *ᵥ (x - x₀) = 0`. -/
theorem re_dotProduct_mulVec_majorizer_eq_iff {n : Type*} [Fintype n] {L M : Matrix n n ℂ}
    (hL : L.IsHermitian) (hM : M.IsHermitian) (hML : (M - L).PosSemidef) (x x₀ : n → ℂ) :
    ((star x ⬝ᵥ (L *ᵥ x)).re =
        (star x ⬝ᵥ (M *ᵥ x)).re + 2 * (star x ⬝ᵥ ((L - M) *ᵥ x₀)).re +
          (star x₀ ⬝ᵥ ((M - L) *ᵥ x₀)).re) ↔
      (M - L) *ᵥ (x - x₀) = 0 := by
  classical
  have hcross : (star x₀ ⬝ᵥ ((M - L) *ᵥ x)).re = (star x ⬝ᵥ ((M - L) *ᵥ x₀)).re := by
    have hstar : star (star x₀ ⬝ᵥ ((M - L) *ᵥ x)) = star x ⬝ᵥ ((M - L) *ᵥ x₀) := by
      rw [star_dotProduct, star_mulVec, star_star, dotProduct_mulVec, (hM.sub hL).eq]
    simpa [Complex.star_def] using congrArg Complex.re hstar
  have hexp : (star (x - x₀) ⬝ᵥ ((M - L) *ᵥ (x - x₀))).re =
      (star x ⬝ᵥ (M *ᵥ x)).re + 2 * (star x ⬝ᵥ ((L - M) *ᵥ x₀)).re +
        (star x₀ ⬝ᵥ ((M - L) *ᵥ x₀)).re - (star x ⬝ᵥ (L *ᵥ x)).re := by
    rw [show star (x - x₀) ⬝ᵥ ((M - L) *ᵥ (x - x₀)) =
        star x ⬝ᵥ ((M - L) *ᵥ x) - star x₀ ⬝ᵥ ((M - L) *ᵥ x) -
          star x ⬝ᵥ ((M - L) *ᵥ x₀) + star x₀ ⬝ᵥ ((M - L) *ᵥ x₀) by
      simp only [star_sub, sub_dotProduct, dotProduct_sub, mulVec_sub]; ring]
    simp only [Complex.add_re, Complex.sub_re]
    rw [hcross, show (star x ⬝ᵥ ((M - L) *ᵥ x)).re =
        (star x ⬝ᵥ (M *ᵥ x)).re - (star x ⬝ᵥ (L *ᵥ x)).re by simp [sub_mulVec, dotProduct_sub],
      show (star x ⬝ᵥ ((M - L) *ᵥ x₀)).re = -(star x ⬝ᵥ ((L - M) *ᵥ x₀)).re by
        simp only [sub_mulVec, dotProduct_sub, Complex.sub_re]; ring]
    ring
  rw [eq_comm, ← sub_eq_zero, ← hexp]
  set S : Matrix n n ℂ := CFC.sqrt (M - L)
  have hS : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (M - L))).isHermitian
  have hsq : S * S = M - L := CFC.sqrt_mul_sqrt_self (M - L) hML.nonneg
  have hSv_re : (star (x - x₀) ⬝ᵥ ((M - L) *ᵥ (x - x₀))).re =
      ∑ i : n, ‖(S *ᵥ (x - x₀)) i‖ ^ 2 := by
    have hS_sq : Sᴴ * S = M - L := by rw [hS.eq, hsq]
    have hmul : star (x - x₀) ⬝ᵥ ((M - L) *ᵥ (x - x₀)) =
        star (S *ᵥ (x - x₀)) ⬝ᵥ (S *ᵥ (x - x₀)) := by
      calc star (x - x₀) ⬝ᵥ ((M - L) *ᵥ (x - x₀))
          = star (x - x₀) ⬝ᵥ ((Sᴴ * S) *ᵥ (x - x₀)) := by rw [hS_sq]
        _ = (star (x - x₀) ᵥ* Sᴴ) ⬝ᵥ (S *ᵥ (x - x₀)) := by
            rw [← mulVec_mulVec, dotProduct_mulVec]
        _ = star (S *ᵥ (x - x₀)) ⬝ᵥ (S *ᵥ (x - x₀)) := by rw [← star_mulVec]
    rw [hmul]; change (∑ i : n, star ((S *ᵥ (x - x₀)) i) * (S *ᵥ (x - x₀)) i).re = _
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ re_star_self_eq_normSq _
  rw [hSv_re, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, norm_eq_zero]
  constructor
  · intro h0
    have hS0 : S *ᵥ (x - x₀) = 0 := funext h0
    calc (M - L) *ᵥ (x - x₀) = S *ᵥ (S *ᵥ (x - x₀)) := by rw [← hsq, mulVec_mulVec]
      _ = 0 := by rw [hS0, mulVec_zero]
  · intro h0 i
    have hsum0 : (star (x - x₀) ⬝ᵥ ((M - L) *ᵥ (x - x₀))).re = 0 := by
      rw [h0, dotProduct_zero, Complex.zero_re]
    rw [hSv_re, Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)] at hsum0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hsum0 i (Finset.mem_univ i)))

/-- **Hermitian Loewner quadratic majorizer (matrix trace form).** For Hermitian
`L, M : Matrix n n ℂ` with `(M - L).PosSemidef` and `X, X₀ : Matrix n d ℂ`,
`Re tr(Xᴴ L X) ≤ Re tr(Xᴴ M X) + 2 Re tr(Xᴴ (L - M) X₀) + Re tr(X₀ᴴ (M - L) X₀)`. -/
theorem re_trace_conjTranspose_mul_le_majorizer {n d : Type*} [Fintype n] [Fintype d]
    {L M : Matrix n n ℂ} (hL : L.IsHermitian) (hM : M.IsHermitian)
    (hML : (M - L).PosSemidef) (X X₀ : Matrix n d ℂ) :
    RCLike.re ((Xᴴ * L * X).trace) ≤
      RCLike.re ((Xᴴ * M * X).trace) + 2 * RCLike.re ((Xᴴ * (L - M) * X₀).trace) +
        RCLike.re ((X₀ᴴ * (M - L) * X₀).trace) := by
  have hcol : ∀ (A : Matrix n n ℂ) (P Q : Matrix n d ℂ),
      RCLike.re ((Pᴴ * A * Q).trace) =
        ∑ j : d, (star (fun i ↦ P i j) ⬝ᵥ (A *ᵥ (fun i ↦ Q i j))).re := by
    intro A P Q
    suffices h : (Pᴴ * A * Q).trace =
        ∑ j : d, star (fun i ↦ P i j) ⬝ᵥ (A *ᵥ (fun i ↦ Q i j)) by
      simpa only [RCLike.re_to_complex, Complex.re_sum] using congrArg Complex.re h
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hcol L X X, hcol M X X, hcol (L - M) X X₀, hcol (M - L) X₀ X₀, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦
    re_dotProduct_mulVec_le_majorizer hL hM hML (fun i ↦ X i j) (fun i ↦ X₀ i j)

/-- Equality holds in `PaperLib.Optimization.re_trace_conjTranspose_mul_le_majorizer` at
`X = X₀`. -/
theorem re_trace_conjTranspose_mul_majorizer_self {n d : Type*} [Fintype n] [Fintype d]
    (L M : Matrix n n ℂ) (X₀ : Matrix n d ℂ) :
    RCLike.re ((X₀ᴴ * L * X₀).trace) =
      RCLike.re ((X₀ᴴ * M * X₀).trace) + 2 * RCLike.re ((X₀ᴴ * (L - M) * X₀).trace) +
        RCLike.re ((X₀ᴴ * (M - L) * X₀).trace) := by
  rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.trace_sub,
    Matrix.trace_sub, map_sub, map_sub]
  ring

/-- **Rank-one Loewner upper bound.** For `x : n → ℂ`, the rank-one outer product
`Matrix.vecMulVec x (star x)` is bounded above in the Loewner order by
`((∑ i, ‖x i‖ ^ 2 : ℝ) • (1 : Matrix n n ℂ))`. -/
theorem vecMulVec_self_star_le_normSq_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    (x : n → ℂ) :
    ((∑ i, ‖x i‖ ^ 2 : ℝ) • (1 : Matrix n n ℂ) - Matrix.vecMulVec x (star x)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simp [Matrix.IsHermitian, Matrix.conjTranspose_vecMulVec], fun y ↦ ?_⟩
  have hy1 : star y ⬝ᵥ (((∑ i, ‖x i‖ ^ 2 : ℝ) • (1 : Matrix n n ℂ)) *ᵥ y) =
      Complex.ofReal ((∑ i, ‖x i‖ ^ 2) * (∑ i, ‖y i‖ ^ 2)) := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, RCLike.real_smul_eq_coe_mul,
      show star y ⬝ᵥ y = Complex.ofReal (∑ i, ‖y i‖ ^ 2) by
        change (∑ i, star (y i) * y i) = Complex.ofReal (∑ i, ‖y i‖ ^ 2)
        simp_rw [star_self_eq_normSq, ← Complex.ofReal_sum]]
    exact (Complex.ofReal_mul _ _).symm
  have hy2 : star y ⬝ᵥ (Matrix.vecMulVec x (star x) *ᵥ y) =
      Complex.ofReal (‖star x ⬝ᵥ y‖ ^ 2) := by
    have hmul : star y ⬝ᵥ (Matrix.vecMulVec x (star x) *ᵥ y) = (star y ⬝ᵥ x) * (star x ⬝ᵥ y) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul, show star y ⬝ᵥ x = star (star x ⬝ᵥ y) by rw [star_dotProduct, dotProduct_comm],
      Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  rw [Matrix.sub_mulVec, dotProduct_sub, hy1, hy2, ← Complex.ofReal_sub, RCLike.nonneg_iff]
  refine ⟨sub_nonneg.mpr ?_, rfl⟩
  calc ‖star x ⬝ᵥ y‖ ^ 2 = ‖∑ i, star (x i) * y i‖ ^ 2 := rfl
    _ ≤ (∑ i, ‖star (x i) * y i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ = (∑ i, ‖x i‖ * ‖y i‖) ^ 2 := by simp only [norm_mul, norm_star]
    _ ≤ (∑ i, ‖x i‖ ^ 2) * (∑ i, ‖y i‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖x i‖) (fun i ↦ ‖y i‖)

end LoewnerQuadMM

/-! ### 4. Matrix `logDet` minorizer & Woodbury identities -/

section MatrixLogDetMM

private lemma posDef_det_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) : IsUnit A.det :=
  isUnit_iff_ne_zero.mpr hA.det_pos.ne'

private lemma re_trace_mul_nonneg_of_posSemidef {n : Type*} [Fintype n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ RCLike.re ((A * B).trace) := by
  classical
  set S : Matrix n n ℂ := CFC.sqrt A
  have hS : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hsq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hSBS : (S * B * S).PosSemidef := by simpa only [hS.eq] using hB.mul_mul_conjTranspose_same S
  rw [show (A * B).trace = (S * B * S).trace by
    rw [← hsq, Matrix.mul_assoc, Matrix.trace_mul_comm S (S * B)], Matrix.trace]
  simp only [Matrix.diag_apply, map_sum]
  exact Finset.sum_nonneg fun i _ ↦ (RCLike.nonneg_iff.mp hSBS.diag_nonneg).1

private lemma re_det_pos_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) : 0 < RCLike.re A.det :=
  (RCLike.pos_iff.mp hA.det_pos).1

private lemma det_eq_ofReal_re_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) : A.det = Complex.ofReal (RCLike.re A.det) :=
  Complex.ext rfl (RCLike.pos_iff.mp hA.det_pos).2

private lemma log_re_det_inv_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) :
    Real.log (RCLike.re (A⁻¹).det) = -Real.log (RCLike.re A.det) := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  conv_lhs => rw [det_eq_ofReal_re_of_posDef hA, ← Complex.ofReal_inv, re_coe, Real.log_inv]

private lemma log_re_det_le_add_re_trace_inv_mul_sub {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    Real.log (RCLike.re B.det) ≤
      Real.log (RCLike.re A.det) + RCLike.re ((A⁻¹ * (B - A)).trace) := by
  set S : Matrix n n ℂ := CFC.sqrt A⁻¹
  have hS_unit : IsUnit S := hA.inv.isStrictlyPositive.isUnit_cfcSqrt A⁻¹
  have hS_herm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A⁻¹)).isHermitian
  set M : Matrix n n ℂ := S * B * S
  have hM : M.PosDef :=
    (by simpa only [hS_herm.eq] using hB.posSemidef.mul_mul_conjTranspose_same S :
      M.PosSemidef).posDef_iff_isUnit.mpr ((hS_unit.mul hB.isUnit).mul hS_unit)
  have hsq : S * S = A⁻¹ := CFC.sqrt_mul_sqrt_self A⁻¹ hA.inv.posSemidef.nonneg
  have hMdet : RCLike.re M.det = (RCLike.re A.det)⁻¹ * RCLike.re B.det := by
    rw [show M.det = A⁻¹.det * B.det by
      calc M.det = S.det * B.det * S.det := by simp only [M, Matrix.det_mul]
        _ = (S * S).det * B.det := by rw [Matrix.det_mul]; ring
        _ = A⁻¹.det * B.det := by rw [hsq], Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    conv_lhs => rw [det_eq_ofReal_re_of_posDef hA, det_eq_ofReal_re_of_posDef hB]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, re_coe]
  have htr_sub : RCLike.re ((A⁻¹ * (B - A)).trace) = RCLike.re M.trace - (Fintype.card n : ℝ) := by
    rw [show (A⁻¹ * (B - A)).trace = (A⁻¹ * B).trace - (Fintype.card n : ℂ) by
        rw [Matrix.mul_sub, Matrix.nonsing_inv_mul A (posDef_det_isUnit hA), Matrix.trace_sub,
          Matrix.trace_one],
      map_sub, show M.trace = (A⁻¹ * B).trace by rw [Matrix.trace_mul_cycle, hsq]]; rfl
  set μ : n → ℝ := hM.isHermitian.eigenvalues
  have hμ_pos : ∀ i, 0 < μ i := hM.eigenvalues_pos
  have hlogM : Real.log (RCLike.re M.det) ≤ RCLike.re M.trace - (Fintype.card n : ℝ) := by
    rw [show RCLike.re M.det = ∏ i, μ i by
        rw [show M.det = Complex.ofReal (∏ i, μ i) by
          rw [hM.isHermitian.det_eq_prod_eigenvalues]; push_cast; rfl, re_coe],
      show RCLike.re M.trace = ∑ i, μ i by
        rw [show M.trace = Complex.ofReal (∑ i, μ i) by
          rw [hM.isHermitian.trace_eq_sum_eigenvalues]; push_cast; rfl, re_coe],
      Real.log_prod (fun i _ ↦ (hμ_pos i).ne')]
    calc ∑ i : n, Real.log (μ i) ≤ ∑ i : n, (μ i - 1) :=
          Finset.sum_le_sum fun i _ ↦ Real.log_le_sub_one_of_pos (hμ_pos i)
      _ = (∑ i : n, μ i) - (Fintype.card n : ℝ) := by simp [Finset.sum_sub_distrib]
  rw [show Real.log (RCLike.re M.det) = Real.log (RCLike.re B.det) - Real.log (RCLike.re A.det) by
    rw [hMdet, inv_mul_eq_div,
      Real.log_div (re_det_pos_of_posDef hB).ne' (re_det_pos_of_posDef hA).ne']] at hlogM
  linarith

/-- **Capacitance Woodbury inverse identity** via `Matrix.PosDef.woodbury_inv_eq_sub`:
`(1 + Xᴴ * Y⁻¹ * X)⁻¹ = 1 - Xᴴ * (Y + X * Xᴴ)⁻¹ * X` whenever `Y.PosDef`. -/
theorem woodbury_capacitance_inv_eq {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℂ) {Y : Matrix m m ℂ} (hY : Y.PosDef) :
    (1 + Xᴴ * Y⁻¹ * X)⁻¹ = 1 - Xᴴ * (Y + X * Xᴴ)⁻¹ * X := by
  simpa only [inv_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.nonsing_inv_nonsing_inv Y (posDef_det_isUnit hY)] using
    (PosDef.one (n := n) (R := ℂ)).woodbury_inv_eq_sub hY.inv X

/-- **Woodbury push-through identity**:
`(Y + X * Xᴴ)⁻¹ * X * (1 + Xᴴ * Y⁻¹ * X) = Y⁻¹ * X` whenever `Y.PosDef`. -/
theorem woodbury_inv_mul_eq {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℂ) {Y : Matrix m m ℂ} (hY : Y.PosDef) :
    (Y + X * Xᴴ)⁻¹ * X * (1 + Xᴴ * Y⁻¹ * X) = Y⁻¹ * X := by
  have hZ : (Y + X * Xᴴ).PosDef := hY.add_posSemidef (posSemidef_self_mul_conjTranspose X)
  have hmul : X * (1 + Xᴴ * Y⁻¹ * X) = (Y + X * Xᴴ) * (Y⁻¹ * X) := by
    calc X * (1 + Xᴴ * Y⁻¹ * X) = X + X * Xᴴ * Y⁻¹ * X := by
          simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
      _ = (Y * Y⁻¹) * X + X * Xᴴ * Y⁻¹ * X := by
          rw [Matrix.mul_nonsing_inv Y (posDef_det_isUnit hY), Matrix.one_mul]
      _ = (Y + X * Xᴴ) * (Y⁻¹ * X) := by simp only [Matrix.add_mul, Matrix.mul_assoc]
  calc (Y + X * Xᴴ)⁻¹ * X * (1 + Xᴴ * Y⁻¹ * X)
      = (Y + X * Xᴴ)⁻¹ * (X * (1 + Xᴴ * Y⁻¹ * X)) := Matrix.mul_assoc _ _ _
    _ = (Y + X * Xᴴ)⁻¹ * ((Y + X * Xᴴ) * (Y⁻¹ * X)) := by rw [hmul]
    _ = ((Y + X * Xᴴ)⁻¹ * (Y + X * Xᴴ)) * (Y⁻¹ * X) := (Matrix.mul_assoc _ _ _).symm
    _ = Y⁻¹ * X := by
        rw [Matrix.nonsing_inv_mul _ (posDef_det_isUnit hZ), Matrix.one_mul]

/-- **Matrix `logDet` minorizer.** For `X, X₀ : Matrix m n ℂ` and positive-definite
`Y, Y₀ : Matrix m m ℂ`, `Real.log (RCLike.re (1 + Xᴴ * Y⁻¹ * X).det)` is minorized at `(X₀, Y₀)`
by the matrix quadratic-linear surrogate in `(X, Y)`. -/
theorem logDet_one_add_conjTranspose_mul_inv_ge {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (X X₀ : Matrix m n ℂ) {Y Y₀ : Matrix m m ℂ} (hY : Y.PosDef) (hY₀ : Y₀.PosDef) :
    -RCLike.re (((Y₀ + X₀ * X₀ᴴ)⁻¹ * X₀ * (1 + X₀ᴴ * Y₀⁻¹ * X₀) * X₀ᴴ *
        (Y₀ + X₀ * X₀ᴴ)⁻¹ * (Y + X * Xᴴ)).trace) +
      2 * RCLike.re (((1 + X₀ᴴ * Y₀⁻¹ * X₀) * X₀ᴴ * (Y₀ + X₀ * X₀ᴴ)⁻¹ * X).trace) +
      Real.log (RCLike.re (1 + X₀ᴴ * Y₀⁻¹ * X₀).det) -
      RCLike.re ((X₀ᴴ * Y₀⁻¹ * X₀).trace) ≤
      Real.log (RCLike.re (1 + Xᴴ * Y⁻¹ * X).det) := by
  set W : Matrix n n ℂ := 1 + Xᴴ * Y⁻¹ * X
  set W₀ : Matrix n n ℂ := 1 + X₀ᴴ * Y₀⁻¹ * X₀
  set Z : Matrix m m ℂ := Y + X * Xᴴ
  set Z₀ : Matrix m m ℂ := Y₀ + X₀ * X₀ᴴ
  have hW : W.PosDef := PosDef.one.add_posSemidef (hY.inv.posSemidef.conjTranspose_mul_mul_same X)
  have hW₀ : W₀.PosDef :=
    PosDef.one.add_posSemidef (hY₀.inv.posSemidef.conjTranspose_mul_mul_same X₀)
  have hZ : Z.PosDef := hY.add_posSemidef (posSemidef_self_mul_conjTranspose X)
  have hZ₀ : Z₀.PosDef := hY₀.add_posSemidef (posSemidef_self_mul_conjTranspose X₀)
  have hlog_conc := log_re_det_le_add_re_trace_inv_mul_sub hW₀.inv hW.inv
  rw [log_re_det_inv_eq hW, log_re_det_inv_eq hW₀,
    show RCLike.re ((W₀⁻¹⁻¹ * (W⁻¹ - W₀⁻¹)).trace) =
        RCLike.re ((X₀ᴴ * Y₀⁻¹ * X₀).trace) - RCLike.re ((W₀ * Xᴴ * Z⁻¹ * X).trace) by
      rw [show W₀⁻¹⁻¹ * (W⁻¹ - W₀⁻¹) = X₀ᴴ * Y₀⁻¹ * X₀ - W₀ * Xᴴ * Z⁻¹ * X by
        rw [Matrix.nonsing_inv_nonsing_inv W₀ (posDef_det_isUnit hW₀),
          woodbury_capacitance_inv_eq X hY, Matrix.mul_sub, Matrix.mul_sub,
          Matrix.mul_one, Matrix.mul_nonsing_inv W₀ (posDef_det_isUnit hW₀),
          ← show W₀ - 1 = X₀ᴴ * Y₀⁻¹ * X₀ by simp [W₀]]
        simp only [Matrix.mul_assoc]; abel, Matrix.trace_sub, map_sub]] at hlog_conc
  set Δ : Matrix m n ℂ := Z⁻¹ * X - Z₀⁻¹ * X₀
  have hquad_nonneg : 0 ≤ RCLike.re ((W₀ * (Δᴴ * Z * Δ)).trace) :=
    re_trace_mul_nonneg_of_posSemidef hW₀.posSemidef (hZ.posSemidef.conjTranspose_mul_mul_same Δ)
  have hΔ_exp : Δᴴ * Z * Δ =
      Xᴴ * Z⁻¹ * X - Xᴴ * Z₀⁻¹ * X₀ - X₀ᴴ * Z₀⁻¹ * X + X₀ᴴ * Z₀⁻¹ * Z * Z₀⁻¹ * X₀ := by
    rw [show Δᴴ = Xᴴ * Z⁻¹ - X₀ᴴ * Z₀⁻¹ by
      simp only [Δ, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hZ.inv.isHermitian.eq,
        hZ₀.inv.isHermitian.eq], Matrix.mul_assoc,
      show Z * Δ = X - Z * Z₀⁻¹ * X₀ by
        rw [Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv Z (posDef_det_isUnit hZ),
          Matrix.one_mul, Matrix.mul_assoc]]
    calc (Xᴴ * Z⁻¹ - X₀ᴴ * Z₀⁻¹) * (X - Z * Z₀⁻¹ * X₀) =
          Xᴴ * Z⁻¹ * X - Xᴴ * (Z⁻¹ * Z) * Z₀⁻¹ * X₀ - X₀ᴴ * Z₀⁻¹ * X +
            X₀ᴴ * Z₀⁻¹ * Z * Z₀⁻¹ * X₀ := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
      _ = Xᴴ * Z⁻¹ * X - Xᴴ * Z₀⁻¹ * X₀ - X₀ᴴ * Z₀⁻¹ * X +
            X₀ᴴ * Z₀⁻¹ * Z * Z₀⁻¹ * X₀ := by
          rw [Matrix.nonsing_inv_mul Z (posDef_det_isUnit hZ), Matrix.mul_one]
  have hcross_eq :
      RCLike.re ((W₀ * Xᴴ * Z₀⁻¹ * X₀).trace) = RCLike.re ((W₀ * X₀ᴴ * Z₀⁻¹ * X).trace) := by
    have htr_conj : star ((W₀ * Xᴴ * Z₀⁻¹ * X₀).trace) = (W₀ * X₀ᴴ * Z₀⁻¹ * X).trace := by
      rw [← Matrix.trace_conjTranspose, show (W₀ * Xᴴ * Z₀⁻¹ * X₀)ᴴ = X₀ᴴ * Z₀⁻¹ * X * W₀ by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          hW₀.isHermitian.eq, hZ₀.inv.isHermitian.eq, Matrix.mul_assoc], Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    simpa [Complex.star_def] using congrArg Complex.re htr_conj
  have hquad_cycle :
      (W₀ * (X₀ᴴ * Z₀⁻¹ * Z * Z₀⁻¹ * X₀)).trace = (Z₀⁻¹ * X₀ * W₀ * X₀ᴴ * Z₀⁻¹ * Z).trace := by
    calc (W₀ * (X₀ᴴ * Z₀⁻¹ * Z * Z₀⁻¹ * X₀)).trace =
          ((X₀ᴴ * Z₀⁻¹ * Z * Z₀⁻¹ * X₀) * W₀).trace := Matrix.trace_mul_comm _ _
      _ = ((X₀ᴴ * Z₀⁻¹ * Z) * (Z₀⁻¹ * X₀ * W₀)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Z₀⁻¹ * X₀ * W₀) * (X₀ᴴ * Z₀⁻¹ * Z)).trace := Matrix.trace_mul_comm _ _
      _ = (Z₀⁻¹ * X₀ * W₀ * X₀ᴴ * Z₀⁻¹ * Z).trace := by simp only [Matrix.mul_assoc]
  rw [show W₀ * (Δᴴ * Z * Δ) = W₀ * Xᴴ * Z⁻¹ * X - W₀ * Xᴴ * Z₀⁻¹ * X₀ -
      W₀ * X₀ᴴ * Z₀⁻¹ * X + W₀ * (X₀ᴴ * Z₀⁻¹ * Z * Z₀⁻¹ * X₀) by
      rw [hΔ_exp]; simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc],
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, map_add, map_sub, map_sub,
    hcross_eq, hquad_cycle] at hquad_nonneg
  linarith

/-- Equality holds in `PaperLib.Optimization.logDet_one_add_conjTranspose_mul_inv_ge` at
`(X, Y) = (X₀, Y₀)`. -/
theorem logDet_one_add_conjTranspose_mul_inv_self {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (X₀ : Matrix m n ℂ) {Y₀ : Matrix m m ℂ} (hY₀ : Y₀.PosDef) :
    -RCLike.re (((Y₀ + X₀ * X₀ᴴ)⁻¹ * X₀ * (1 + X₀ᴴ * Y₀⁻¹ * X₀) * X₀ᴴ *
        (Y₀ + X₀ * X₀ᴴ)⁻¹ * (Y₀ + X₀ * X₀ᴴ)).trace) +
      2 * RCLike.re (((1 + X₀ᴴ * Y₀⁻¹ * X₀) * X₀ᴴ * (Y₀ + X₀ * X₀ᴴ)⁻¹ * X₀).trace) +
      Real.log (RCLike.re (1 + X₀ᴴ * Y₀⁻¹ * X₀).det) -
      RCLike.re ((X₀ᴴ * Y₀⁻¹ * X₀).trace) =
      Real.log (RCLike.re (1 + X₀ᴴ * Y₀⁻¹ * X₀).det) := by
  set W₀ : Matrix n n ℂ := 1 + X₀ᴴ * Y₀⁻¹ * X₀
  set Z₀ : Matrix m m ℂ := Y₀ + X₀ * X₀ᴴ
  have hW₀ : W₀.PosDef :=
    PosDef.one.add_posSemidef (hY₀.inv.posSemidef.conjTranspose_mul_mul_same X₀)
  have hZ₀ : Z₀.PosDef := hY₀.add_posSemidef (posSemidef_self_mul_conjTranspose X₀)
  have hT_eq : W₀ * X₀ᴴ * Z₀⁻¹ * X₀ = X₀ᴴ * Y₀⁻¹ * X₀ := by
    calc W₀ * X₀ᴴ * Z₀⁻¹ * X₀ = W₀ * (X₀ᴴ * Z₀⁻¹ * X₀) := by simp only [Matrix.mul_assoc]
      _ = W₀ * (1 - W₀⁻¹) := by rw [woodbury_capacitance_inv_eq X₀ hY₀, sub_sub_cancel]
      _ = W₀ - 1 := by
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_nonsing_inv W₀ (posDef_det_isUnit hW₀)]
      _ = X₀ᴴ * Y₀⁻¹ * X₀ := by simp [W₀]
  have hfirst : (Z₀⁻¹ * X₀ * W₀ * X₀ᴴ * Z₀⁻¹ * Z₀).trace = (X₀ᴴ * Y₀⁻¹ * X₀).trace := by
    calc (Z₀⁻¹ * X₀ * W₀ * X₀ᴴ * Z₀⁻¹ * Z₀).trace =
          (Z₀⁻¹ * X₀ * W₀ * X₀ᴴ * (Z₀⁻¹ * Z₀)).trace := by simp only [Matrix.mul_assoc]
      _ = (Z₀⁻¹ * (X₀ * W₀ * X₀ᴴ)).trace := by
          rw [Matrix.nonsing_inv_mul Z₀ (posDef_det_isUnit hZ₀), Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = (X₀ * (W₀ * X₀ᴴ * Z₀⁻¹)).trace := by
          rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = (W₀ * X₀ᴴ * Z₀⁻¹ * X₀).trace := Matrix.trace_mul_comm _ _
      _ = (X₀ᴴ * Y₀⁻¹ * X₀).trace := by rw [hT_eq]
  rw [hfirst, hT_eq]; ring

/-- **Equivalent `(U₀, W₀)` form** of the matrix `logDet` minorizer: with
`W₀ = 1 + X₀ᴴ Y₀⁻¹ X₀` and `U₀ = (Y₀ + X₀ X₀ᴴ)⁻¹ X₀`, the minorizer equals
`Real.log (RCLike.re W₀.det) + d -
  RCLike.re ((W₀ * (1 - U₀ᴴ X - Xᴴ U₀ + U₀ᴴ (Y + X Xᴴ) U₀)).trace)`. -/
theorem logDet_one_add_conjTranspose_mul_inv_ge_aux {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (X X₀ : Matrix m n ℂ) (Y : Matrix m m ℂ) {Y₀ : Matrix m m ℂ} (hY₀ : Y₀.PosDef) :
    let W₀ : Matrix n n ℂ := 1 + X₀ᴴ * Y₀⁻¹ * X₀;
    let U₀ : Matrix m n ℂ := (Y₀ + X₀ * X₀ᴴ)⁻¹ * X₀;
    -RCLike.re (((Y₀ + X₀ * X₀ᴴ)⁻¹ * X₀ * (1 + X₀ᴴ * Y₀⁻¹ * X₀) * X₀ᴴ *
        (Y₀ + X₀ * X₀ᴴ)⁻¹ * (Y + X * Xᴴ)).trace) +
      2 * RCLike.re (((1 + X₀ᴴ * Y₀⁻¹ * X₀) * X₀ᴴ * (Y₀ + X₀ * X₀ᴴ)⁻¹ * X).trace) +
      Real.log (RCLike.re (1 + X₀ᴴ * Y₀⁻¹ * X₀).det) -
      RCLike.re ((X₀ᴴ * Y₀⁻¹ * X₀).trace) =
      Real.log (RCLike.re W₀.det) + (Fintype.card n : ℝ) -
        RCLike.re ((W₀ * (1 - U₀ᴴ * X - Xᴴ * U₀ + U₀ᴴ * (Y + X * Xᴴ) * U₀)).trace) := by
  intro W₀ U₀
  set Z₀ : Matrix m m ℂ := Y₀ + X₀ * X₀ᴴ
  set Z : Matrix m m ℂ := Y + X * Xᴴ
  have hZ₀ : Z₀.PosDef := hY₀.add_posSemidef (posSemidef_self_mul_conjTranspose X₀)
  have hW₀ : W₀.PosDef :=
    PosDef.one.add_posSemidef (hY₀.inv.posSemidef.conjTranspose_mul_mul_same X₀)
  have hU₀H : U₀ᴴ = X₀ᴴ * Z₀⁻¹ := by
    simp only [U₀, Z₀, Matrix.conjTranspose_mul, hZ₀.inv.isHermitian.eq]
  have hcross : RCLike.re ((W₀ * (Xᴴ * U₀)).trace) = RCLike.re ((W₀ * (U₀ᴴ * X)).trace) := by
    have htr_conj : star ((W₀ * (Xᴴ * U₀)).trace) = (W₀ * (U₀ᴴ * X)).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hW₀.isHermitian.eq, Matrix.trace_mul_comm]
    simpa [Complex.star_def] using congrArg Complex.re htr_conj
  have hquad_cycle : (W₀ * (U₀ᴴ * Z * U₀)).trace =
      (Z₀⁻¹ * X₀ * W₀ * X₀ᴴ * Z₀⁻¹ * Z).trace := by
    calc (W₀ * (U₀ᴴ * Z * U₀)).trace
        = ((U₀ᴴ * Z * U₀) * W₀).trace := Matrix.trace_mul_comm _ _
      _ = ((U₀ᴴ * Z) * (U₀ * W₀)).trace := by simp only [Matrix.mul_assoc]
      _ = ((U₀ * W₀) * (U₀ᴴ * Z)).trace := Matrix.trace_mul_comm _ _
      _ = (Z₀⁻¹ * X₀ * W₀ * X₀ᴴ * Z₀⁻¹ * Z).trace := by
          rw [hU₀H]; simp only [U₀, Z₀, Matrix.mul_assoc]
  have hW₀tr :
      RCLike.re (W₀.trace) = (Fintype.card n : ℝ) + RCLike.re ((X₀ᴴ * Y₀⁻¹ * X₀).trace) := by
    simp only [W₀, Matrix.trace_add, Matrix.trace_one, map_add]
    simp
  have hlin_cycle : (W₀ * (U₀ᴴ * X)).trace =
      ((1 + X₀ᴴ * Y₀⁻¹ * X₀) * X₀ᴴ * (Y₀ + X₀ * X₀ᴴ)⁻¹ * X).trace := by
    rw [hU₀H]; simp only [W₀, Z₀, Matrix.mul_assoc]
  rw [show W₀ * (1 - U₀ᴴ * X - Xᴴ * U₀ + U₀ᴴ * Z * U₀) =
      W₀ - W₀ * (U₀ᴴ * X) - W₀ * (Xᴴ * U₀) + W₀ * (U₀ᴴ * Z * U₀) by
      simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one],
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, map_add, map_sub, map_sub,
    hW₀tr, hcross, hlin_cycle, hquad_cycle]
  ring

end MatrixLogDetMM

/-! ### 5. Non-vacuity witness -/

section Witnesses

private lemma complex_matrix2_eq {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private lemma complex_matrix21_eq {A B : Matrix (Fin 2) (Fin 1) ℂ}
    (h0 : A 0 0 = B 0 0) (h1 : A 1 0 = B 1 0) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

/-- **Concrete `2 × 1` complex matrix `logDet` minorization witness.** For `Y₀ = diag(2, 2)`,
`X₀ = [1, i]ᵀ`, `Y = diag(1, 3)`, and `X = [2, 1 - i]ᵀ`, both `Y₀` and `Y` are positive definite,
equality `Real.log 2` holds at `(X, Y) = (X₀, Y₀)`, and at `(X, Y)` the minorizer evaluates to
`Real.log 2 - 3 / 4 < Real.log (17 / 3)`. -/
private theorem surrogates_matrix_mm_witness :
    Nontrivial (Fin 2) ∧
      let Y₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 2]
      let X₀ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![Complex.I]]
      let Y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 3]
      let X : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![2], ![1 - Complex.I]]
      Y₀.PosDef ∧ Y.PosDef ∧
        -RCLike.re (((Y₀ + X₀ * X₀ᴴ)⁻¹ * X₀ * (1 + X₀ᴴ * Y₀⁻¹ * X₀) * X₀ᴴ *
            (Y₀ + X₀ * X₀ᴴ)⁻¹ * (Y₀ + X₀ * X₀ᴴ)).trace) +
          2 * RCLike.re (((1 + X₀ᴴ * Y₀⁻¹ * X₀) * X₀ᴴ * (Y₀ + X₀ * X₀ᴴ)⁻¹ * X₀).trace) +
          Real.log (RCLike.re (1 + X₀ᴴ * Y₀⁻¹ * X₀).det) -
          RCLike.re ((X₀ᴴ * Y₀⁻¹ * X₀).trace) = Real.log 2 ∧
        -RCLike.re (((Y₀ + X₀ * X₀ᴴ)⁻¹ * X₀ * (1 + X₀ᴴ * Y₀⁻¹ * X₀) * X₀ᴴ *
            (Y₀ + X₀ * X₀ᴴ)⁻¹ * (Y + X * Xᴴ)).trace) +
          2 * RCLike.re (((1 + X₀ᴴ * Y₀⁻¹ * X₀) * X₀ᴴ * (Y₀ + X₀ * X₀ᴴ)⁻¹ * X).trace) +
          Real.log (RCLike.re (1 + X₀ᴴ * Y₀⁻¹ * X₀).det) -
          RCLike.re ((X₀ᴴ * Y₀⁻¹ * X₀).trace) = Real.log 2 - 3 / 4 ∧
        Real.log (RCLike.re (1 + Xᴴ * Y⁻¹ * X).det) = Real.log (17 / 3) := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  let Y₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 2]
  let X₀ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![Complex.I]]
  let Y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 3]
  let X : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![2], ![1 - Complex.I]]
  have hY₀ : Y₀.PosDef :=
    Matrix.PosDef.diagonal fun i ↦ by rw [RCLike.pos_iff]; fin_cases i <;> simp
  have hY : Y.PosDef :=
    Matrix.PosDef.diagonal fun i ↦ by rw [RCLike.pos_iff]; fin_cases i <;> simp
  have hconj2 : starRingEnd ℂ 2 = 2 := map_ofNat (starRingEnd ℂ) 2
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
  have hY₀inv : Y₀⁻¹ = Matrix.diagonal ![1 / 2, 1 / 2] := Matrix.inv_eq_right_inv <| by
    apply complex_matrix2_eq <;> simp [Y₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hYinv : Y⁻¹ = Matrix.diagonal ![1, 1 / 3] := Matrix.inv_eq_right_inv <| by
    apply complex_matrix2_eq <;> simp [Y, Matrix.mul_apply, Fin.sum_univ_two]
  have hZ₀inv : (Y₀ + X₀ * X₀ᴴ)⁻¹ =
      Matrix.of ![![3 / 8, Complex.I / 8], ![-Complex.I / 8, 3 / 8]] := by
    refine Matrix.inv_eq_right_inv (complex_matrix2_eq ?_ ?_ ?_ ?_)
    all_goals simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_two,
      Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one, Y₀, X₀, Complex.star_def,
      RingHom.map_one, Complex.conj_I, ite_true, ite_false, Fin.reduceEq]
    · ring_nf; simp only [Complex.I_sq]; ring
    · ring_nf
    · ring_nf; simp only [hI3]; ring
    · ring_nf; simp only [Complex.I_sq]; ring
  have hM₀ : (Y₀ + X₀ * X₀ᴴ)⁻¹ * X₀ = Matrix.of ![![1 / 4], ![Complex.I / 4]] := by
    rw [hZ₀inv]; apply complex_matrix21_eq
    · simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, X₀]; ring_nf; simp only [Complex.I_sq]; ring
    · simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, X₀]; ring_nf
  have hM₀H : X₀ᴴ * (Y₀ + X₀ * X₀ᴴ)⁻¹ = Matrix.of ![![1 / 4, -Complex.I / 4]] := by
    rw [hZ₀inv]; ext i j; fin_cases i; fin_cases j
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two,
        Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, X₀, Complex.star_def,
        RingHom.map_one, Complex.conj_I]; ring_nf; simp only [Complex.I_sq]; ring
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two,
        Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, X₀, Complex.star_def,
        RingHom.map_one, Complex.conj_I]; ring_nf
  have hW₀ : 1 + X₀ᴴ * Y₀⁻¹ * X₀ = Matrix.of ![![(2 : ℂ)]] := by
    rw [hY₀inv]; ext i j; fin_cases i; fin_cases j
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.zero_eta, Matrix.cons_val_zero,
      Matrix.cons_val_one, X₀, Complex.star_def, RingHom.map_one, Complex.conj_I, ite_true,
      ite_false, Fin.reduceEq]; ring_nf; simp only [Complex.I_sq]; ring
  have hW₀det : RCLike.re (1 + X₀ᴴ * Y₀⁻¹ * X₀).det = 2 := by rw [hW₀]; simp
  have hW : 1 + Xᴴ * Y⁻¹ * X = Matrix.of ![![(17 / 3 : ℂ)]] := by
    rw [hYinv]; ext i j; fin_cases i; fin_cases j
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.zero_eta, Matrix.cons_val_zero,
      Matrix.cons_val_one, X, Complex.star_def, RingHom.map_sub, RingHom.map_one, hconj2,
      Complex.conj_I, ite_true, ite_false, Fin.reduceEq]; ring_nf; simp only [Complex.I_sq]; ring
  have hWdet : RCLike.re (1 + Xᴴ * Y⁻¹ * X).det = 17 / 3 := by rw [hW]; simp
  refine ⟨hY₀, hY, ?_, ?_, ?_⟩
  · rw [logDet_one_add_conjTranspose_mul_inv_self X₀ hY₀, hW₀det]
  · have htrA : ((Y₀ + X₀ * X₀ᴴ)⁻¹ * X₀ * (1 + X₀ᴴ * Y₀⁻¹ * X₀) * X₀ᴴ * (Y₀ + X₀ * X₀ᴴ)⁻¹ *
        (Y + X * Xᴴ)).trace = 3 / 4 := by
      rw [show (Y₀ + X₀ * X₀ᴴ)⁻¹ * X₀ * (1 + X₀ᴴ * Y₀⁻¹ * X₀) * X₀ᴴ * (Y₀ + X₀ * X₀ᴴ)⁻¹ *
          (Y + X * Xᴴ) = ((Y₀ + X₀ * X₀ᴴ)⁻¹ * X₀) * (1 + X₀ᴴ * Y₀⁻¹ * X₀) *
          (X₀ᴴ * (Y₀ + X₀ * X₀ᴴ)⁻¹) * (Y + X * Xᴴ) by simp only [Matrix.mul_assoc], hM₀, hM₀H, hW₀]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.add_apply,
        Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.of_apply, Fin.sum_univ_two,
        Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one, Y, X, Complex.star_def,
        RingHom.map_sub, RingHom.map_one, hconj2, Complex.conj_I, ite_true, ite_false,
        Fin.reduceEq]; ring_nf; simp only [hI4]; ring
    have htrB : ((1 + X₀ᴴ * Y₀⁻¹ * X₀) * X₀ᴴ * (Y₀ + X₀ * X₀ᴴ)⁻¹ * X).trace =
        1 / 2 - Complex.I / 2 := by
      rw [show (1 + X₀ᴴ * Y₀⁻¹ * X₀) * X₀ᴴ * (Y₀ + X₀ * X₀ᴴ)⁻¹ * X =
          (1 + X₀ᴴ * Y₀⁻¹ * X₀) * (X₀ᴴ * (Y₀ + X₀ * X₀ᴴ)⁻¹) * X by simp only [Matrix.mul_assoc],
        hM₀H, hW₀]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
        Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one, X]
      ring_nf; simp only [Complex.I_sq]; ring
    have htrC : (X₀ᴴ * Y₀⁻¹ * X₀).trace = 1 := by
      rw [hY₀inv]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, X₀, Complex.star_def, RingHom.map_one,
        Complex.conj_I, ite_true, ite_false, Fin.reduceEq]; ring_nf; simp only [Complex.I_sq]; ring
    rw [htrA, htrB, htrC, hW₀det]; simp only [RCLike.re_to_complex, Complex.sub_re,
      Complex.div_ofNat_re, Complex.re_ofNat, Complex.I_re, Complex.one_re]; ring
  · rw [hWdet]

end Witnesses

end PaperLib.Optimization
