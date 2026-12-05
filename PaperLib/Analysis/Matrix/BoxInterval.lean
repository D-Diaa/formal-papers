module

public import PaperLib.Analysis.Matrix.Loewner.Kantorovich
public import PaperLib.Analysis.Matrix.MetricEquivalence
public import PaperLib.Analysis.Matrix.WeightedNorm
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Calculus.Morse.Linearization

import PaperLib.Analysis.Matrix.GeneralizedSpectrum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Symmetric Loewner Matrix Box Intervals, Householder Attainment, and Taylor Bounds

For real symmetric matrix box intervals $[H_{\mathrm{lo}}, H_{\mathrm{hi}}]$ in the Loewner
order acting on $\ell^2(\iota, \mathbb{R})$, this module develops, under standard Lean axioms,
the midpoint $\hat{H} = \frac{1}{2}(H_{\mathrm{hi}} + H_{\mathrm{lo}})$, range
$\tilde{H} = H_{\mathrm{hi}} - H_{\mathrm{lo}}$, polarization bilinear bound
$|\langle u, (H - \hat{H}) v \rangle| \le \frac{1}{2} \|u\|_{\tilde{H}} \|v\|_{\tilde{H}}$,
exact SDP extremum attainment via Householder reflection on $\tilde{H}^{1/2}$, multivariable
second-order Taylor and directional gradient mean-value theorems for `Matrix.euclideanHessian`,
positive-definite LMI and weighted-norm bridges, and a concrete non-diagonal `Fin 2` witness.

## Main declarations

- `Matrix.boxMidpoint`, `Matrix.boxRange`, symmetry, `PosSemidef`, and `Set.Icc` containment.
- `Matrix.abs_inner_le_weightedNorm_mul_of_abs_quad_le`, `Matrix.abs_inner_sub_boxMidpoint_self_le`,
  `Matrix.abs_inner_sub_boxMidpoint_le`, `Matrix.inner_le_boxMidpoint_add_of_mem_Icc`,
  `Matrix.boxMidpoint_sub_le_inner_of_mem_Icc`.
- `Matrix.boxMaxMatrix`, `Matrix.boxMinMatrix`, `Matrix.boxMaxMatrix_isSymm`,
  `Matrix.boxMinMatrix_isSymm`, `Matrix.boxMaxMatrix_mem_Icc`, `Matrix.boxMinMatrix_mem_Icc`,
  `Matrix.inner_boxMaxMatrix`, `Matrix.inner_boxMinMatrix`, `Matrix.exists_max_mem_Icc_inner_eq`,
  `Matrix.exists_min_mem_Icc_inner_eq`, `Matrix.sSup_image_Icc_inner_eq`,
  `Matrix.sInf_image_Icc_inner_eq`.
- `Matrix.euclideanHessian`, `Matrix.toEuclideanCLM_euclideanHessian`,
  `Matrix.toEuclideanLin_euclideanHessian`, `Matrix.isSymm_euclideanHessian`,
  `Matrix.euclideanHessian_apply`, `Matrix.taylor_secondOrder_hessian_eq`,
  `Matrix.taylor_secondOrder_le_of_hessian_le`, `Matrix.taylor_secondOrder_ge_of_le_hessian`,
  `Matrix.gradient_mvt_directional_hessian`, `Matrix.abs_taylor_secondOrder_sub_boxMidpoint_le`,
  `Matrix.abs_gradient_mvt_sub_boxMidpoint_le`.
- `Matrix.weightedNorm_le_sqrt_l2_opNorm_mul_norm`, `Matrix.sqrt_minEig_mul_norm_le_weightedNorm`,
  `Matrix.norm_le_sqrt_l2_opNorm_inv_mul_weightedNorm`,
  `Matrix.PosDef.abs_inner_le_weightedNorm_inv_mul_weightedNorm`,
  `Matrix.PosSemidef.abs_inner_toEuclideanLin_le_weightedNorm_mul`,
  `Matrix.PosDef.l2_opNorm_inv_le_of_smul_one_le`, `Matrix.exists_pos_minEig_mul_norm_sq_le`,
  `Matrix.PosDef.mul_mul_le_self_iff_le_inv`, `Matrix.lmi_quadratic_descent_of_mul_mul_le`.
- `Matrix.matrixInterval_witness_fin_two`.

## Source correspondence

- `\label{sec:an-matrix-boxinterval}`, `\label{def:an-matrix-boxinterval-defs}`:
  `Matrix.boxMidpoint`, `Matrix.boxRange`.
- `\label{prop:an-matrix-boxinterval-polarization}`: `Matrix.isSymm_boxMidpoint`,
  `Matrix.isSymm_boxRange`, `Matrix.boxMidpoint_add_half_boxRange`,
  `Matrix.boxMidpoint_sub_half_boxRange`, `Matrix.posSemidef_boxRange`,
  `Matrix.posSemidef_boxMidpoint`, `Matrix.boxMidpoint_mem_Icc`,
  `Matrix.sub_boxMidpoint_le_half_boxRange`, `Matrix.neg_half_boxRange_le_sub_boxMidpoint`,
  `Matrix.abs_inner_le_weightedNorm_mul_of_abs_quad_le`,
  `Matrix.abs_inner_sub_boxMidpoint_self_le`, `Matrix.abs_inner_sub_boxMidpoint_le`,
  `Matrix.inner_le_boxMidpoint_add_of_mem_Icc`, `Matrix.boxMidpoint_sub_le_inner_of_mem_Icc`.
- `\label{thm:an-matrix-boxinterval-householder}`: `Matrix.householderAlignMatrix`,
  `Matrix.boxMaxMatrix`, `Matrix.boxMinMatrix`, `Matrix.boxMaxMatrix_isSymm`,
  `Matrix.boxMinMatrix_isSymm`, `Matrix.boxMaxMatrix_mem_Icc`, `Matrix.boxMinMatrix_mem_Icc`,
  `Matrix.inner_boxMaxMatrix`, `Matrix.inner_boxMinMatrix`, `Matrix.exists_max_mem_Icc_inner_eq`,
  `Matrix.exists_min_mem_Icc_inner_eq`, `Matrix.sSup_image_Icc_inner_eq`,
  `Matrix.sInf_image_Icc_inner_eq`.
- `\label{thm:an-matrix-boxinterval-taylor}`: `Matrix.euclideanHessian`,
  `Matrix.isSymm_euclideanHessian`, `Matrix.euclideanHessian_apply`,
  `Matrix.taylor_secondOrder_hessian_eq`, `Matrix.taylor_secondOrder_le_of_hessian_le`,
  `Matrix.taylor_secondOrder_ge_of_le_hessian`, `Matrix.gradient_mvt_directional_hessian`,
  `Matrix.abs_taylor_secondOrder_sub_boxMidpoint_le`,
  `Matrix.abs_gradient_mvt_sub_boxMidpoint_le`.
- `\label{prop:an-matrix-boxinterval-lmi}`: `Matrix.weightedNorm_le_sqrt_l2_opNorm_mul_norm`,
  `Matrix.sqrt_minEig_mul_norm_le_weightedNorm`,
  `Matrix.norm_le_sqrt_l2_opNorm_inv_mul_weightedNorm`,
  `Matrix.PosDef.abs_inner_le_weightedNorm_inv_mul_weightedNorm`,
  `Matrix.PosSemidef.abs_inner_toEuclideanLin_le_weightedNorm_mul`,
  `Matrix.PosDef.l2_opNorm_inv_le_of_smul_one_le`, `Matrix.exists_pos_minEig_mul_norm_sq_le`,
  `Matrix.PosDef.mul_mul_le_self_iff_le_inv`, `Matrix.lmi_quadratic_descent_of_mul_mul_le`.
- `\label{prop:an-matrix-boxinterval-witness}`: `Matrix.matrixInterval_witness_fin_two`.
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

namespace Matrix

noncomputable section BoxInterval

/-! ### 1. Matrix Box Interval Midpoint and Range -/

section BoxIntervalBasics

variable {ι : Type*}

/-- Midpoint `(1 / 2 : ℝ) • (H_hi + H_lo)` of a matrix box interval `[H_lo, H_hi]`. -/
def boxMidpoint (H_lo H_hi : Matrix ι ι ℝ) : Matrix ι ι ℝ := (1 / 2 : ℝ) • (H_hi + H_lo)

/-- Unfolded definition of `Matrix.boxMidpoint`. -/
theorem boxMidpoint_def (H_lo H_hi : Matrix ι ι ℝ) :
    boxMidpoint H_lo H_hi = (1 / 2 : ℝ) • (H_hi + H_lo) := by rfl

/-- Range `H_hi - H_lo` of a matrix box interval `[H_lo, H_hi]`. -/
def boxRange (H_lo H_hi : Matrix ι ι ℝ) : Matrix ι ι ℝ := H_hi - H_lo

/-- Unfolded definition of `Matrix.boxRange`. -/
theorem boxRange_def (H_lo H_hi : Matrix ι ι ℝ) : boxRange H_lo H_hi = H_hi - H_lo := by rfl

@[simp, grind =]
theorem boxMidpoint_apply (H_lo H_hi : Matrix ι ι ℝ) (i j : ι) :
    boxMidpoint H_lo H_hi i j = (1 / 2 : ℝ) * (H_hi i j + H_lo i j) := by simp [boxMidpoint_def]

@[simp, grind =]
theorem boxMidpoint_self (H : Matrix ι ι ℝ) : boxMidpoint H H = H := by ext i j; simp; ring

@[simp, grind =]
theorem boxRange_apply (H_lo H_hi : Matrix ι ι ℝ) (i j : ι) :
    boxRange H_lo H_hi i j = H_hi i j - H_lo i j := by simp [boxRange_def]

@[simp, grind =]
theorem boxRange_self (H : Matrix ι ι ℝ) : boxRange H H = 0 := by ext i j; simp

@[simp, grind =]
theorem boxRange_zero (H_hi : Matrix ι ι ℝ) : boxRange 0 H_hi = H_hi := by ext i j; simp

/-- Symmetry of `boxMidpoint H_lo H_hi` when `H_lo` and `H_hi` are symmetric. -/
theorem isSymm_boxMidpoint {H_lo H_hi : Matrix ι ι ℝ} (hlo : H_lo.IsSymm) (hhi : H_hi.IsSymm) :
    (boxMidpoint H_lo H_hi).IsSymm := by
  rw [IsSymm, boxMidpoint_def, transpose_smul, transpose_add, hhi.eq, hlo.eq]

/-- Symmetry of `boxRange H_lo H_hi` when `H_lo` and `H_hi` are symmetric. -/
theorem isSymm_boxRange {H_lo H_hi : Matrix ι ι ℝ} (hlo : H_lo.IsSymm) (hhi : H_hi.IsSymm) :
    (boxRange H_lo H_hi).IsSymm := by
  rw [IsSymm, boxRange_def, transpose_sub, hhi.eq, hlo.eq]

/-- Upper endpoint identity `boxMidpoint H_lo H_hi + (1 / 2 : ℝ) • boxRange H_lo H_hi = H_hi`. -/
theorem boxMidpoint_add_half_boxRange (H_lo H_hi : Matrix ι ι ℝ) :
    boxMidpoint H_lo H_hi + (1 / 2 : ℝ) • boxRange H_lo H_hi = H_hi := by ext i j; simp; ring

/-- Lower endpoint identity `boxMidpoint H_lo H_hi - (1 / 2 : ℝ) • boxRange H_lo H_hi = H_lo`. -/
theorem boxMidpoint_sub_half_boxRange (H_lo H_hi : Matrix ι ι ℝ) :
    boxMidpoint H_lo H_hi - (1 / 2 : ℝ) • boxRange H_lo H_hi = H_lo := by ext i j; simp; ring

/-- Positive semidefiniteness of `boxRange H_lo H_hi` when `H_lo ≤ H_hi`. -/
theorem posSemidef_boxRange {H_lo H_hi : Matrix ι ι ℝ} (hle : H_lo ≤ H_hi) :
    (boxRange H_lo H_hi).PosSemidef := Matrix.le_iff.mp hle

/-- Positive semidefiniteness of `boxMidpoint H_lo H_hi` for `PosSemidef` endpoints. -/
theorem posSemidef_boxMidpoint {H_lo H_hi : Matrix ι ι ℝ} (hlo : H_lo.PosSemidef)
    (hhi : H_hi.PosSemidef) : (boxMidpoint H_lo H_hi).PosSemidef := (hhi.add hlo).smul (by norm_num)

/-- The midpoint belongs to `Set.Icc H_lo H_hi` whenever `H_lo ≤ H_hi`. -/
theorem boxMidpoint_mem_Icc {H_lo H_hi : Matrix ι ι ℝ} (hle : H_lo ≤ H_hi) :
    boxMidpoint H_lo H_hi ∈ Set.Icc H_lo H_hi := by
  have hR := (posSemidef_boxRange hle).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  exact ⟨by rw [Matrix.le_iff, show boxMidpoint H_lo H_hi - H_lo =
        (1 / 2 : ℝ) • boxRange H_lo H_hi by ext i j; simp; ring]; exact hR,
    by rw [Matrix.le_iff, show H_hi - boxMidpoint H_lo H_hi =
        (1 / 2 : ℝ) • boxRange H_lo H_hi by ext i j; simp; ring]; exact hR⟩

/-- Centered upper Loewner bound `H - boxMidpoint H_lo H_hi ≤ (1 / 2 : ℝ) • boxRange H_lo H_hi`. -/
theorem sub_boxMidpoint_le_half_boxRange {H_lo H H_hi : Matrix ι ι ℝ} (hhi : H ≤ H_hi) :
    H - boxMidpoint H_lo H_hi ≤ (1 / 2 : ℝ) • boxRange H_lo H_hi := by
  rw [Matrix.le_iff, show (1 / 2 : ℝ) • boxRange H_lo H_hi - (H - boxMidpoint H_lo H_hi) =
    H_hi - H by ext i j; simp; ring]; exact Matrix.le_iff.mp hhi

/-- Centered lower Loewner bound `-((1 / 2 : ℝ) • boxRange H_lo H_hi) ≤ H - boxMidpoint H_lo H_hi`.
-/
theorem neg_half_boxRange_le_sub_boxMidpoint {H_lo H H_hi : Matrix ι ι ℝ} (hlo : H_lo ≤ H) :
    -((1 / 2 : ℝ) • boxRange H_lo H_hi) ≤ H - boxMidpoint H_lo H_hi := by
  rw [Matrix.le_iff, show H - boxMidpoint H_lo H_hi - -((1 / 2 : ℝ) • boxRange H_lo H_hi) =
    H - H_lo by ext i j; simp; ring]; exact Matrix.le_iff.mp hlo

end BoxIntervalBasics

/-! ### 2. Symmetric Matrix-Interval Bilinear Bound via Polarization -/

section Polarization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_toEuclideanLin_eq_dot (M : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ M *ᵥ y.ofLp := by
  simpa only [toEuclideanCLM_apply] using inner_toEuclideanCLM M x y

private lemma inner_toEuclideanLin_le_of_le {A B : Matrix ι ι ℝ} (hle : A ≤ B)
    (x : EuclideanSpace ℝ ι) : ⟪x, A.toEuclideanLin x⟫_ℝ ≤ ⟪x, B.toEuclideanLin x⟫_ℝ := by
  have hq : 0 ≤ ⟪x, (B - A).toEuclideanLin x⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_dot]
    simpa only [star_trivial] using (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg x.ofLp
  rw [map_sub, LinearMap.sub_apply, inner_sub_right] at hq; linarith

private lemma abs_le_mul_of_polarization {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hpol : ∀ t : ℝ, 0 < t → c ≤ (1 / 2 : ℝ) * (t ^ 2 * a ^ 2 + t⁻¹ ^ 2 * b ^ 2)) :
    c ≤ a * b := by
  have hzero : ∀ {y z : ℝ}, (∀ t : ℝ, 0 < t → z ≤ (1 / 2 : ℝ) * (t ^ 2 * y ^ 2)) → z ≤ 0 := by
    intro y z hz; by_contra hgt; have hzpos : 0 < z := lt_of_not_ge hgt
    have hs := hz (Real.sqrt (2 * z / (y ^ 2 + 1))) (Real.sqrt_pos.mpr (by positivity))
    rw [Real.sq_sqrt (by positivity)] at hs
    have hlt : 2 * z / (y ^ 2 + 1) * y ^ 2 < 2 * z := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [sq_nonneg y]
    linarith
  by_cases ha0 : a = 0
  · subst ha0; rw [zero_mul]; exact hzero fun t ht ↦ by
      simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add, inv_pow, inv_inv] using
        hpol t⁻¹ (inv_pos.mpr ht)
  by_cases hb0 : b = 0
  · subst hb0; rw [mul_zero]; exact hzero fun t ht ↦ by
      simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero] using hpol t ht
  have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hstep := hpol (Real.sqrt (b / a)) (Real.sqrt_pos.mpr (div_pos hbpos hapos))
  rw [inv_pow, Real.sq_sqrt (div_nonneg hb ha), inv_div] at hstep
  have hid : (1 / 2 : ℝ) * (b / a * a ^ 2 + a / b * b ^ 2) = a * b := by
    field_simp [hapos.ne', hbpos.ne']; ring
  linarith

/-- **Polarization bilinear bound**: if `A` is symmetric, `R` is positive semidefinite, and
`|⟪x, A.toEuclideanLin x⟫_ℝ| ≤ ⟪x, R.toEuclideanLin x⟫_ℝ` for all `x`, then
`|⟪u, A.toEuclideanLin v⟫_ℝ| ≤ weightedNorm R u * weightedNorm R v` for all `u, v`. -/
theorem abs_inner_le_weightedNorm_mul_of_abs_quad_le {A R : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hR : R.PosSemidef)
    (hquad : ∀ x : EuclideanSpace ℝ ι, |⟪x, A.toEuclideanLin x⟫_ℝ| ≤ ⟪x, R.toEuclideanLin x⟫_ℝ)
    (u v : EuclideanSpace ℝ ι) :
    |⟪u, A.toEuclideanLin v⟫_ℝ| ≤ weightedNorm R u * weightedNorm R v := by
  refine abs_le_mul_of_polarization (weightedNorm_nonneg R u) (weightedNorm_nonneg R v)
    fun t ht ↦ ?_
  let xp := t • u + t⁻¹ • v; let xm := t • u - t⁻¹ • v
  have hcommA : ⟪v, A.toEuclideanLin u⟫_ℝ = ⟪u, A.toEuclideanLin v⟫_ℝ := by
    rw [inner_toEuclideanLin_comm_of_isSymm hA v u, real_inner_comm]
  have hcommR : ⟪v, R.toEuclideanLin u⟫_ℝ = ⟪u, R.toEuclideanLin v⟫_ℝ := by
    rw [inner_toEuclideanLin_comm hR.isHermitian v u, real_inner_comm]
  have hdiffA : ⟪xp, A.toEuclideanLin xp⟫_ℝ - ⟪xm, A.toEuclideanLin xm⟫_ℝ =
      4 * ⟪u, A.toEuclideanLin v⟫_ℝ := by
    simp only [xp, xm, map_add, map_sub, map_smul, inner_add_left, inner_sub_left,
      inner_add_right, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial, hcommA]
    linear_combination 4 * ⟪u, A.toEuclideanLin v⟫_ℝ * (mul_inv_cancel₀ ht.ne')
  have hsumR : ⟪xp, R.toEuclideanLin xp⟫_ℝ + ⟪xm, R.toEuclideanLin xm⟫_ℝ =
      2 * (t ^ 2 * weightedNorm R u ^ 2 + t⁻¹ ^ 2 * weightedNorm R v ^ 2) := by
    simp only [xp, xm, map_add, map_sub, map_smul, inner_add_left, inner_sub_left,
      inner_add_right, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial, hcommR,
      weightedNorm_sq_of_posSemidef hR]; ring
  calc |⟪u, A.toEuclideanLin v⟫_ℝ|
      = (1 / 4 : ℝ) * |⟪xp, A.toEuclideanLin xp⟫_ℝ - ⟪xm, A.toEuclideanLin xm⟫_ℝ| := by
          rw [hdiffA, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; ring
    _ ≤ (1 / 4 : ℝ) * (|⟪xp, A.toEuclideanLin xp⟫_ℝ| + |⟪xm, A.toEuclideanLin xm⟫_ℝ|) := by
          gcongr; exact abs_sub _ _
    _ ≤ (1 / 4 : ℝ) * (⟪xp, R.toEuclideanLin xp⟫_ℝ + ⟪xm, R.toEuclideanLin xm⟫_ℝ) := by
          gcongr; exacts [hquad xp, hquad xm]
    _ = (1 / 2 : ℝ) * (t ^ 2 * weightedNorm R u ^ 2 + t⁻¹ ^ 2 * weightedNorm R v ^ 2) := by
          rw [hsumR]; ring

/-- Diagonal quadratic-form bound for any matrix `H` in `[H_lo, H_hi]`. -/
theorem abs_inner_sub_boxMidpoint_self_le {H_lo H H_hi : Matrix ι ι ℝ}
    (hlo : H_lo ≤ H) (hhi : H ≤ H_hi) (x : EuclideanSpace ℝ ι) :
    |⟪x, (H - boxMidpoint H_lo H_hi).toEuclideanLin x⟫_ℝ| ≤
      (1 / 2 : ℝ) * weightedNorm (boxRange H_lo H_hi) x ^ 2 := by
  have h1 := inner_toEuclideanLin_le_of_le (sub_boxMidpoint_le_half_boxRange (H_lo := H_lo) hhi) x
  have h2 :=
    inner_toEuclideanLin_le_of_le (neg_half_boxRange_le_sub_boxMidpoint (H_hi := H_hi) hlo) x
  simp only [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, inner_neg_right,
    inner_smul_right] at h1 h2
  rw [weightedNorm_sq_of_posSemidef (posSemidef_boxRange (hlo.trans hhi)), abs_le]; exact ⟨h2, h1⟩

/-- **Symmetric matrix-interval bilinear bound (polarization)**:
for `H_lo ≤ H` and `H ≤ H_hi` and all `u v : EuclideanSpace ℝ ι`,
`|⟪u, (H - boxMidpoint H_lo H_hi).toEuclideanLin v⟫_ℝ| ≤
  (1 / 2 : ℝ) * weightedNorm (boxRange H_lo H_hi) u * weightedNorm (boxRange H_lo H_hi) v`. -/
theorem abs_inner_sub_boxMidpoint_le {H_lo H H_hi : Matrix ι ι ℝ}
    (hlo : H_lo ≤ H) (hhi : H ≤ H_hi) (u v : EuclideanSpace ℝ ι) :
    |⟪u, (H - boxMidpoint H_lo H_hi).toEuclideanLin v⟫_ℝ| ≤
      (1 / 2 : ℝ) * weightedNorm (boxRange H_lo H_hi) u * weightedNorm (boxRange H_lo H_hi) v := by
  have hR := posSemidef_boxRange (hlo.trans hhi)
  have hΔ_symm : (H - boxMidpoint H_lo H_hi).IsSymm := by
    have h1 := isHermitian_iff_isSymm.mp (Matrix.le_iff.mp hlo).isHermitian
    have h2 := isHermitian_iff_isSymm.mp (Matrix.le_iff.mp hhi).isHermitian
    rw [show H - boxMidpoint H_lo H_hi = (1 / 2 : ℝ) • ((H - H_lo) - (H_hi - H)) by
      ext i j; simp; ring, IsSymm, transpose_smul, transpose_sub, h1.eq, h2.eq]
  have hquad : ∀ x, |⟪x, (H - boxMidpoint H_lo H_hi).toEuclideanLin x⟫_ℝ| ≤
      ⟪x, ((1 / 2 : ℝ) • boxRange H_lo H_hi).toEuclideanLin x⟫_ℝ := fun x ↦ by
    have hs := abs_inner_sub_boxMidpoint_self_le hlo hhi x
    rw [weightedNorm_sq_of_posSemidef hR] at hs
    simpa only [map_smul, LinearMap.smul_apply, inner_smul_right] using hs
  have hpol :=
    abs_inner_le_weightedNorm_mul_of_abs_quad_le hΔ_symm (hR.smul (by norm_num)) hquad u v
  simp only [weightedNorm_smul_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hpol
  calc |⟪u, (H - boxMidpoint H_lo H_hi).toEuclideanLin v⟫_ℝ|
      ≤ √(1 / 2 : ℝ) * √(1 / 2 : ℝ) * weightedNorm (boxRange H_lo H_hi) u *
          weightedNorm (boxRange H_lo H_hi) v := by linarith
    _ = (1 / 2 : ℝ) * weightedNorm (boxRange H_lo H_hi) u *
          weightedNorm (boxRange H_lo H_hi) v := by rw [Real.mul_self_sqrt (by norm_num)]

/-- Upper bilinear bound for `H ∈ Set.Icc H_lo H_hi`. -/
theorem inner_le_boxMidpoint_add_of_mem_Icc {H_lo H H_hi : Matrix ι ι ℝ}
    (hH : H ∈ Set.Icc H_lo H_hi) (u v : EuclideanSpace ℝ ι) :
    ⟪u, H.toEuclideanLin v⟫_ℝ ≤ ⟪u, (boxMidpoint H_lo H_hi).toEuclideanLin v⟫_ℝ +
      (1 / 2 : ℝ) * weightedNorm (boxRange H_lo H_hi) u * weightedNorm (boxRange H_lo H_hi) v := by
  have h := (abs_le.mp (abs_inner_sub_boxMidpoint_le hH.1 hH.2 u v)).2
  rw [map_sub, LinearMap.sub_apply, inner_sub_right] at h; linarith

/-- Lower bilinear bound for `H ∈ Set.Icc H_lo H_hi`. -/
theorem boxMidpoint_sub_le_inner_of_mem_Icc {H_lo H H_hi : Matrix ι ι ℝ}
    (hH : H ∈ Set.Icc H_lo H_hi) (u v : EuclideanSpace ℝ ι) :
    ⟪u, (boxMidpoint H_lo H_hi).toEuclideanLin v⟫_ℝ -
      (1 / 2 : ℝ) * weightedNorm (boxRange H_lo H_hi) u * weightedNorm (boxRange H_lo H_hi) v ≤
      ⟪u, H.toEuclideanLin v⟫_ℝ := by
  have h := (abs_le.mp (abs_inner_sub_boxMidpoint_le hH.1 hH.2 u v)).1
  rw [map_sub, LinearMap.sub_apply, inner_sub_right] at h; linarith

end Polarization

/-! ### 3. Exact SDP Extremum Attainment via Householder Reflection -/

section SDPAttainment

section ReflectionHelpers

variable {ι : Type*} [Fintype ι]

private def householderAlignEquiv (a b : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι := by
  classical
  exact if a = 0 ∨ b = 0 then LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ ι)
    else (ℝ ∙ (‖b‖⁻¹ • b - ‖a‖⁻¹ • a))ᗮ.reflection

private lemma householderAlignEquiv_involutive (a b x : EuclideanSpace ℝ ι) :
    householderAlignEquiv a b (householderAlignEquiv a b x) = x := by
  classical
  dsimp only [householderAlignEquiv]; split_ifs; · rfl
  exact Submodule.reflection_reflection _ x

private lemma householderAlignEquiv_inner_symm (a b x y : EuclideanSpace ℝ ι) :
    ⟪householderAlignEquiv a b x, y⟫_ℝ = ⟪x, householderAlignEquiv a b y⟫_ℝ := by
  calc ⟪householderAlignEquiv a b x, y⟫_ℝ
      = ⟪householderAlignEquiv a b x,
          householderAlignEquiv a b (householderAlignEquiv a b y)⟫_ℝ := by
          rw [householderAlignEquiv_involutive]
    _ = ⟪x, householderAlignEquiv a b y⟫_ℝ :=
          (householderAlignEquiv a b).inner_map_map x _

private lemma inner_householderAlignEquiv_self (a b : EuclideanSpace ℝ ι) :
    ⟪a, householderAlignEquiv a b b⟫_ℝ = ‖a‖ * ‖b‖ := by
  classical
  dsimp only [householderAlignEquiv]; split_ifs with h
  · rcases h with rfl | rfl <;> simp
  · push Not at h; rcases h with ⟨ha, hb⟩
    have han : 0 < ‖a‖ := norm_pos_iff.mpr ha; have hbn : 0 < ‖b‖ := norm_pos_iff.mpr hb
    have hnorm : ‖‖b‖⁻¹ • b‖ = ‖‖a‖⁻¹ • a‖ := by
      simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr han.le),
        Real.norm_of_nonneg (inv_nonneg.mpr hbn.le), inv_mul_cancel₀ han.ne',
        inv_mul_cancel₀ hbn.ne']
    have hmap : (ℝ ∙ (‖b‖⁻¹ • b - ‖a‖⁻¹ • a))ᗮ.reflection b = (‖b‖ * ‖a‖⁻¹) • a := by
      calc (ℝ ∙ (‖b‖⁻¹ • b - ‖a‖⁻¹ • a))ᗮ.reflection b
          = ‖b‖ • (ℝ ∙ (‖b‖⁻¹ • b - ‖a‖⁻¹ • a))ᗮ.reflection (‖b‖⁻¹ • b) := by
              rw [← map_smul, smul_smul, mul_inv_cancel₀ hbn.ne', one_smul]
        _ = (‖b‖ * ‖a‖⁻¹) • a := by rw [Submodule.reflection_sub hnorm, smul_smul]
    rw [hmap, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [han.ne']

end ReflectionHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetric orthogonal matrix representing the Householder reflection mapping `b` into the
nonnegative ray of `a` (or the identity matrix when `a = 0` or `b = 0`). -/
protected def householderAlignMatrix (a b : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
    ((householderAlignEquiv a b).toContinuousLinearEquiv :
      EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)

private lemma toEuclideanLin_householderAlignMatrix (a b x : EuclideanSpace ℝ ι) :
    (Matrix.householderAlignMatrix a b).toEuclideanLin x = householderAlignEquiv a b x := by
  rw [Matrix.householderAlignMatrix, ← toEuclideanCLM_apply, StarAlgEquiv.apply_symm_apply]; rfl

private lemma isSymm_householderAlignMatrix (a b : EuclideanSpace ℝ ι) :
    (Matrix.householderAlignMatrix a b).IsSymm := by
  rw [← isHermitian_iff_isSymm, ← isSymmetric_toEuclideanLin_iff]
  intro x y; simp only [toEuclideanLin_householderAlignMatrix]
  exact householderAlignEquiv_inner_symm a b x y

private lemma abs_inner_householderAlignMatrix_le (a b x : EuclideanSpace ℝ ι) :
    |⟪x, (Matrix.householderAlignMatrix a b).toEuclideanLin x⟫_ℝ| ≤
      ⟪x, (1 : Matrix ι ι ℝ).toEuclideanLin x⟫_ℝ := by
  rw [toEuclideanLin_householderAlignMatrix, show (1 : Matrix ι ι ℝ).toEuclideanLin x = x by
      simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply], real_inner_self_eq_norm_sq]
  simpa only [(householderAlignEquiv a b).norm_map x, ← sq] using
    abs_real_inner_le_norm x (householderAlignEquiv a b x)

/-- Explicit symmetric matrix in `Set.Icc H_lo H_hi` maximizing `⟪u, H.toEuclideanLin v⟫_ℝ`. -/
def boxMaxMatrix (H_lo H_hi : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  let S := CFC.sqrt (boxRange H_lo H_hi)
  boxMidpoint H_lo H_hi +
    (1 / 2 : ℝ) • (S * Matrix.householderAlignMatrix (S.toEuclideanLin u) (S.toEuclideanLin v) * S)

/-- Unfolded definition of `Matrix.boxMaxMatrix`. -/
theorem boxMaxMatrix_def (H_lo H_hi : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    boxMaxMatrix H_lo H_hi u v = boxMidpoint H_lo H_hi + (1 / 2 : ℝ) •
      (CFC.sqrt (boxRange H_lo H_hi) * Matrix.householderAlignMatrix
        ((CFC.sqrt (boxRange H_lo H_hi)).toEuclideanLin u)
        ((CFC.sqrt (boxRange H_lo H_hi)).toEuclideanLin v) *
      CFC.sqrt (boxRange H_lo H_hi)) := by rfl

/-- Explicit symmetric matrix in `Set.Icc H_lo H_hi` minimizing `⟪u, H.toEuclideanLin v⟫_ℝ`. -/
def boxMinMatrix (H_lo H_hi : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  let S := CFC.sqrt (boxRange H_lo H_hi)
  boxMidpoint H_lo H_hi -
    (1 / 2 : ℝ) • (S * Matrix.householderAlignMatrix (S.toEuclideanLin u) (S.toEuclideanLin v) * S)

/-- Unfolded definition of `Matrix.boxMinMatrix`. -/
theorem boxMinMatrix_def (H_lo H_hi : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    boxMinMatrix H_lo H_hi u v = boxMidpoint H_lo H_hi - (1 / 2 : ℝ) •
      (CFC.sqrt (boxRange H_lo H_hi) * Matrix.householderAlignMatrix
        ((CFC.sqrt (boxRange H_lo H_hi)).toEuclideanLin u)
        ((CFC.sqrt (boxRange H_lo H_hi)).toEuclideanLin v) *
      CFC.sqrt (boxRange H_lo H_hi)) := by rfl

/-- Symmetry of `boxMaxMatrix H_lo H_hi u v` when `H_lo` and `H_hi` are symmetric. -/
theorem boxMaxMatrix_isSymm {H_lo H_hi : Matrix ι ι ℝ} (hlo : H_lo.IsSymm) (hhi : H_hi.IsSymm)
    (u v : EuclideanSpace ℝ ι) : (boxMaxMatrix H_lo H_hi u v).IsSymm := by
  have hS := isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (boxRange H_lo H_hi))).isHermitian
  rw [boxMaxMatrix_def, IsSymm, transpose_add, (isSymm_boxMidpoint hlo hhi).eq, transpose_smul,
    transpose_mul, transpose_mul, hS.eq, (isSymm_householderAlignMatrix _ _).eq, ← Matrix.mul_assoc]

/-- Symmetry of `boxMinMatrix H_lo H_hi u v` when `H_lo` and `H_hi` are symmetric. -/
theorem boxMinMatrix_isSymm {H_lo H_hi : Matrix ι ι ℝ} (hlo : H_lo.IsSymm) (hhi : H_hi.IsSymm)
    (u v : EuclideanSpace ℝ ι) : (boxMinMatrix H_lo H_hi u v).IsSymm := by
  have hS := isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (boxRange H_lo H_hi))).isHermitian
  rw [boxMinMatrix_def, IsSymm, transpose_sub, (isSymm_boxMidpoint hlo hhi).eq, transpose_smul,
    transpose_mul, transpose_mul, hS.eq, (isSymm_householderAlignMatrix _ _).eq, ← Matrix.mul_assoc]

private lemma boxMidpoint_add_half_sandwich_mem_Icc {H_lo H_hi Q : Matrix ι ι ℝ}
    (hle : H_lo ≤ H_hi) (hQs : Q.IsSymm)
    (hQb : ∀ x : EuclideanSpace ℝ ι,
      |⟪x, Q.toEuclideanLin x⟫_ℝ| ≤ ⟪x, (1 : Matrix ι ι ℝ).toEuclideanLin x⟫_ℝ) :
    boxMidpoint H_lo H_hi + (1 / 2 : ℝ) •
      (CFC.sqrt (boxRange H_lo H_hi) * Q * CFC.sqrt (boxRange H_lo H_hi)) ∈ Set.Icc H_lo H_hi := by
  set R := boxRange H_lo H_hi; set S := CFC.sqrt R
  have hSS := CFC.sqrt_mul_sqrt_self R (posSemidef_boxRange hle).nonneg
  have hS := isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian
  have hSH : Sᴴ = S := by rw [conjTranspose_eq_transpose_of_trivial, hS.eq]
  have hQ1 : (1 + Q).PosSemidef := by
    simpa only [sub_neg_eq_add, add_comm Q 1] using Matrix.le_iff.mp
      ((le_iff_forall_inner_toEuclideanLin_le (isHermitian_iff_isSymm.mpr isSymm_one.neg)
        (isHermitian_iff_isSymm.mpr hQs)).mpr fun x ↦ by
        rw [map_neg, LinearMap.neg_apply, inner_neg_right]; exact (abs_le.mp (hQb x)).1)
  have h1Q : (1 - Q).PosSemidef := Matrix.le_iff.mp
    ((le_iff_forall_inner_toEuclideanLin_le (isHermitian_iff_isSymm.mpr hQs) isHermitian_one).mpr
      fun x ↦ (abs_le.mp (hQb x)).2)
  exact ⟨by
      rw [Matrix.le_iff, show boxMidpoint H_lo H_hi + (1 / 2 : ℝ) • (S * Q * S) - H_lo =
          (1 / 2 : ℝ) • (Sᴴ * (1 + Q) * S) by
        rw [hSH, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hSS]; ext i j; simp [R]; ring]
      exact (hQ1.conjTranspose_mul_mul_same S).smul (by norm_num),
    by
      rw [Matrix.le_iff, show H_hi - (boxMidpoint H_lo H_hi + (1 / 2 : ℝ) • (S * Q * S)) =
          (1 / 2 : ℝ) • (Sᴴ * (1 - Q) * S) by
        rw [hSH, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hSS]; ext i j; simp [R]; ring]
      exact (h1Q.conjTranspose_mul_mul_same S).smul (by norm_num)⟩

/-- Containment `boxMaxMatrix H_lo H_hi u v ∈ Set.Icc H_lo H_hi` when `H_lo ≤ H_hi`. -/
theorem boxMaxMatrix_mem_Icc {H_lo H_hi : Matrix ι ι ℝ} (hle : H_lo ≤ H_hi)
    (u v : EuclideanSpace ℝ ι) : boxMaxMatrix H_lo H_hi u v ∈ Set.Icc H_lo H_hi :=
  boxMidpoint_add_half_sandwich_mem_Icc hle (isSymm_householderAlignMatrix _ _)
    (abs_inner_householderAlignMatrix_le _ _)

/-- Containment `boxMinMatrix H_lo H_hi u v ∈ Set.Icc H_lo H_hi` when `H_lo ≤ H_hi`. -/
theorem boxMinMatrix_mem_Icc {H_lo H_hi : Matrix ι ι ℝ} (hle : H_lo ≤ H_hi)
    (u v : EuclideanSpace ℝ ι) : boxMinMatrix H_lo H_hi u v ∈ Set.Icc H_lo H_hi := by
  rw [show boxMinMatrix H_lo H_hi u v = boxMidpoint H_lo H_hi + (1 / 2 : ℝ) •
      (CFC.sqrt (boxRange H_lo H_hi) * (-Matrix.householderAlignMatrix
        ((CFC.sqrt (boxRange H_lo H_hi)).toEuclideanLin u)
        ((CFC.sqrt (boxRange H_lo H_hi)).toEuclideanLin v)) * CFC.sqrt (boxRange H_lo H_hi)) by
    simp only [boxMinMatrix_def, Matrix.mul_neg, Matrix.neg_mul, smul_neg, sub_eq_add_neg]]
  exact boxMidpoint_add_half_sandwich_mem_Icc hle (isSymm_householderAlignMatrix _ _).neg
    fun x ↦ by simpa only [map_neg, LinearMap.neg_apply, inner_neg_right, abs_neg] using
      abs_inner_householderAlignMatrix_le _ _ x

private lemma inner_sqrt_householder_sqrt {H_lo H_hi : Matrix ι ι ℝ} (hle : H_lo ≤ H_hi)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u, (CFC.sqrt (boxRange H_lo H_hi) * Matrix.householderAlignMatrix
        ((CFC.sqrt (boxRange H_lo H_hi)).toEuclideanLin u)
        ((CFC.sqrt (boxRange H_lo H_hi)).toEuclideanLin v) *
      CFC.sqrt (boxRange H_lo H_hi)).toEuclideanLin v⟫_ℝ =
      weightedNorm (boxRange H_lo H_hi) u * weightedNorm (boxRange H_lo H_hi) v := by
  set R := boxRange H_lo H_hi; set S := CFC.sqrt R
  have hS := isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian
  have hST : Sᵀ * S = R := by
    rw [hS.eq]; exact CFC.sqrt_mul_sqrt_self R (posSemidef_boxRange hle).nonneg
  rw [mul_toEuclideanLin_apply, mul_toEuclideanLin_apply, inner_toEuclideanLin_eq_inner_transpose,
    hS.eq, toEuclideanLin_householderAlignMatrix, inner_householderAlignEquiv_self,
    ← weightedNorm_eq_norm_toEuclideanLin hST u, ← weightedNorm_eq_norm_toEuclideanLin hST v]

/-- Exact maximum attainment at `boxMaxMatrix H_lo H_hi u v`. -/
theorem inner_boxMaxMatrix {H_lo H_hi : Matrix ι ι ℝ} (hle : H_lo ≤ H_hi)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u, (boxMaxMatrix H_lo H_hi u v).toEuclideanLin v⟫_ℝ =
      ⟪u, (boxMidpoint H_lo H_hi).toEuclideanLin v⟫_ℝ + (1 / 2 : ℝ) *
        weightedNorm (boxRange H_lo H_hi) u * weightedNorm (boxRange H_lo H_hi) v := by
  rw [boxMaxMatrix_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    inner_add_right, inner_smul_right, inner_sqrt_householder_sqrt hle u v, mul_assoc]

/-- Exact minimum attainment at `boxMinMatrix H_lo H_hi u v`. -/
theorem inner_boxMinMatrix {H_lo H_hi : Matrix ι ι ℝ} (hle : H_lo ≤ H_hi)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u, (boxMinMatrix H_lo H_hi u v).toEuclideanLin v⟫_ℝ =
      ⟪u, (boxMidpoint H_lo H_hi).toEuclideanLin v⟫_ℝ - (1 / 2 : ℝ) *
        weightedNorm (boxRange H_lo H_hi) u * weightedNorm (boxRange H_lo H_hi) v := by
  rw [boxMinMatrix_def, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    inner_sub_right, inner_smul_right, inner_sqrt_householder_sqrt hle u v, mul_assoc]

/-- **Xu–Sun–Qi box SDP upper extremum attainment**: for symmetric `H_lo ≤ H_hi` and any `u, v`,
there exists symmetric `H ∈ Set.Icc H_lo H_hi` attaining the polarization upper bound. -/
theorem exists_max_mem_Icc_inner_eq {H_lo H_hi : Matrix ι ι ℝ} (hlo : H_lo.IsSymm)
    (hhi : H_hi.IsSymm) (hle : H_lo ≤ H_hi) (u v : EuclideanSpace ℝ ι) :
    ∃ H ∈ Set.Icc H_lo H_hi, H.IsSymm ∧ ⟪u, H.toEuclideanLin v⟫_ℝ =
      ⟪u, (boxMidpoint H_lo H_hi).toEuclideanLin v⟫_ℝ + (1 / 2 : ℝ) *
        weightedNorm (boxRange H_lo H_hi) u * weightedNorm (boxRange H_lo H_hi) v :=
  ⟨boxMaxMatrix H_lo H_hi u v, boxMaxMatrix_mem_Icc hle u v,
    boxMaxMatrix_isSymm hlo hhi u v, inner_boxMaxMatrix hle u v⟩

/-- **Xu–Sun–Qi box SDP lower extremum attainment**: for symmetric `H_lo ≤ H_hi` and any `u, v`,
there exists symmetric `H ∈ Set.Icc H_lo H_hi` attaining the polarization lower bound. -/
theorem exists_min_mem_Icc_inner_eq {H_lo H_hi : Matrix ι ι ℝ} (hlo : H_lo.IsSymm)
    (hhi : H_hi.IsSymm) (hle : H_lo ≤ H_hi) (u v : EuclideanSpace ℝ ι) :
    ∃ H ∈ Set.Icc H_lo H_hi, H.IsSymm ∧ ⟪u, H.toEuclideanLin v⟫_ℝ =
      ⟪u, (boxMidpoint H_lo H_hi).toEuclideanLin v⟫_ℝ - (1 / 2 : ℝ) *
        weightedNorm (boxRange H_lo H_hi) u * weightedNorm (boxRange H_lo H_hi) v :=
  ⟨boxMinMatrix H_lo H_hi u v, boxMinMatrix_mem_Icc hle u v,
    boxMinMatrix_isSymm hlo hhi u v, inner_boxMinMatrix hle u v⟩

/-- Exact `sSup` formula over `Set.Icc H_lo H_hi`. -/
theorem sSup_image_Icc_inner_eq {H_lo H_hi : Matrix ι ι ℝ} (hle : H_lo ≤ H_hi)
    (u v : EuclideanSpace ℝ ι) :
    sSup ((fun H : Matrix ι ι ℝ ↦ ⟪u, H.toEuclideanLin v⟫_ℝ) '' Set.Icc H_lo H_hi) =
      ⟪u, (boxMidpoint H_lo H_hi).toEuclideanLin v⟫_ℝ + (1 / 2 : ℝ) *
        weightedNorm (boxRange H_lo H_hi) u * weightedNorm (boxRange H_lo H_hi) v :=
  IsGreatest.csSup_eq ⟨⟨boxMaxMatrix H_lo H_hi u v, boxMaxMatrix_mem_Icc hle u v,
    inner_boxMaxMatrix hle u v⟩,
    fun _ ⟨_, hH, hr⟩ ↦ hr ▸ inner_le_boxMidpoint_add_of_mem_Icc hH u v⟩

/-- Exact `sInf` formula over `Set.Icc H_lo H_hi`. -/
theorem sInf_image_Icc_inner_eq {H_lo H_hi : Matrix ι ι ℝ} (hle : H_lo ≤ H_hi)
    (u v : EuclideanSpace ℝ ι) :
    sInf ((fun H : Matrix ι ι ℝ ↦ ⟪u, H.toEuclideanLin v⟫_ℝ) '' Set.Icc H_lo H_hi) =
      ⟪u, (boxMidpoint H_lo H_hi).toEuclideanLin v⟫_ℝ - (1 / 2 : ℝ) *
        weightedNorm (boxRange H_lo H_hi) u * weightedNorm (boxRange H_lo H_hi) v :=
  IsLeast.csInf_eq ⟨⟨boxMinMatrix H_lo H_hi u v, boxMinMatrix_mem_Icc hle u v,
    inner_boxMinMatrix hle u v⟩,
    fun _ ⟨_, hH, hr⟩ ↦ hr ▸ boxMidpoint_sub_le_inner_of_mem_Icc hH u v⟩

end SDPAttainment

/-! ### 4. Euclidean Hessian Matrix, Second-Order Taylor Theorem, and Directional Gradient MVT -/

section HessianTaylor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix representation of `TauCeti.hessianOperator J y` on `EuclideanSpace ℝ ι`. -/
def euclideanHessian (J : EuclideanSpace ℝ ι → ℝ) (y : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (TauCeti.hessianOperator J y)

/-- Unfolded definition of `Matrix.euclideanHessian`. -/
theorem euclideanHessian_def (J : EuclideanSpace ℝ ι → ℝ) (y : EuclideanSpace ℝ ι) :
    euclideanHessian J y =
      (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (TauCeti.hessianOperator J y) := by rfl

@[simp, grind =]
theorem toEuclideanCLM_euclideanHessian (J : EuclideanSpace ℝ ι → ℝ) (y : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (euclideanHessian J y) = TauCeti.hessianOperator J y := by
  rw [euclideanHessian_def, StarAlgEquiv.apply_symm_apply]

@[simp, grind =]
theorem toEuclideanLin_euclideanHessian (J : EuclideanSpace ℝ ι → ℝ) (y : EuclideanSpace ℝ ι) :
    (euclideanHessian J y).toEuclideanLin =
      (TauCeti.hessianOperator J y : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) := by
  ext v; rw [← toEuclideanCLM_apply, toEuclideanCLM_euclideanHessian]; rfl

/-- Symmetry of `euclideanHessian J y` when `J` is `C²` at `y`. -/
theorem isSymm_euclideanHessian {J : EuclideanSpace ℝ ι → ℝ} {y : EuclideanSpace ℝ ι}
    (hJ : ContDiffAt ℝ 2 J y) : (euclideanHessian J y).IsSymm := by
  rw [← isHermitian_iff_isSymm, ← isSymmetric_toEuclideanLin_iff, toEuclideanLin_euclideanHessian]
  exact hJ.isSelfAdjoint_hessianOperator.isSymmetric

/-- Coordinate entry formula for `euclideanHessian J y` when `J` is `C²` at `y`. -/
theorem euclideanHessian_apply {J : EuclideanSpace ℝ ι → ℝ} {y : EuclideanSpace ℝ ι}
    (hJ : ContDiffAt ℝ 2 J y) (i j : ι) :
    euclideanHessian J y i j =
      fderiv ℝ (fderiv ℝ J) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hcol : (euclideanHessian J y).toEuclideanLin (EuclideanSpace.single j 1) i =
      euclideanHessian J y i j := by
    rw [← toEuclideanCLM_apply, toEuclideanCLM_apply_apply]; simp [EuclideanSpace.single]
  rw [← hcol, toEuclideanLin_euclideanHessian]; exact TauCeti.hessianOperator_single_apply hJ i j

/-- **Exact second-order multivariable Taylor theorem with Euclidean Hessian remainder**. -/
theorem taylor_secondOrder_hessian_eq {J : EuclideanSpace ℝ ι → ℝ} (hJ : ContDiff ℝ 2 J)
    (y₀ Δy : EuclideanSpace ℝ ι) :
    ∃ μ ∈ Set.Ioo (0 : ℝ) 1,
      J (y₀ + Δy) - J y₀ - ⟪gradient J y₀, Δy⟫_ℝ =
        (1 / 2 : ℝ) * ⟪Δy, (euclideanHessian J (y₀ + μ • Δy)).toEuclideanLin Δy⟫_ℝ := by
  let γ : ℝ → EuclideanSpace ℝ ι := fun t ↦ y₀ + t • Δy; let φ : ℝ → ℝ := J ∘ γ
  have hγ_smooth : ContDiff ℝ 2 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  obtain ⟨μ, hμ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := φ) (x₀ := 0)
    (x := 1) (n := 1) zero_ne_one (hJ.comp hγ_smooth).contDiffOn
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ Δy t := fun t ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const Δy).const_add y₀
  have hφ_deriv0 : HasDerivAt φ ⟪gradient J y₀, Δy⟫_ℝ 0 := by
    simpa only [γ, zero_smul, add_zero, inner_gradient_left] using
      ((hJ.differentiable (by norm_num) (γ 0)).hasFDerivAt).comp_hasDerivAt 0 (hγ_deriv 0)
  have htaylor : taylorWithinEval φ 1 (Set.uIcc 0 1) 0 1 = J y₀ + ⟪gradient J y₀, Δy⟫_ℝ := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
    have h1 : iteratedDerivWithin 1 φ (Set.uIcc 0 1) 0 = deriv φ 0 := by
      rw [Set.uIcc_of_le zero_le_one, iteratedDerivWithin_one]
      exact hφ_deriv0.differentiableAt.derivWithin ((uniqueDiffOn_Icc zero_lt_one) 0 (by simp))
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, sub_zero, pow_zero, mul_one,
      iteratedDerivWithin_zero, Nat.factorial_one, pow_one, smul_eq_mul, h1, hφ_deriv0.deriv]
    simp [φ, γ]
  have hγ_deriv2 : iteratedDeriv 2 γ μ = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv γ = fun _ ↦ Δy from funext fun t ↦ (hγ_deriv t).deriv, deriv_const']
  have hφ_deriv2 : iteratedDeriv 2 φ μ = ⟪Δy, (euclideanHessian J (γ μ)).toEuclideanLin Δy⟫_ℝ := by
    rw [TauCeti.iteratedDeriv_two_comp hJ.contDiffAt hγ_smooth.contDiffAt, (hγ_deriv μ).deriv,
      hγ_deriv2, map_zero, add_zero, ← TauCeti.inner_hessianOperator_left, real_inner_comm,
      ← toEuclideanCLM_euclideanHessian, toEuclideanCLM_apply]
  refine ⟨μ, by rwa [Set.uIoo_of_le zero_le_one] at hμ, ?_⟩
  rw [htaylor, hφ_deriv2, sub_zero, one_pow, mul_one, Nat.factorial_two, Nat.cast_ofNat] at hrem
  simp only [φ, γ, one_smul, Function.comp_apply] at hrem; linarith

/-- Second-order Taylor upper bound from `∀ y, euclideanHessian J y ≤ H_hi`. -/
theorem taylor_secondOrder_le_of_hessian_le {J : EuclideanSpace ℝ ι → ℝ} (hJ : ContDiff ℝ 2 J)
    {H_hi : Matrix ι ι ℝ} (hle : ∀ y, euclideanHessian J y ≤ H_hi)
    (y₀ Δy : EuclideanSpace ℝ ι) :
    J (y₀ + Δy) - J y₀ - ⟪gradient J y₀, Δy⟫_ℝ ≤
      (1 / 2 : ℝ) * ⟪Δy, H_hi.toEuclideanLin Δy⟫_ℝ := by
  obtain ⟨μ, -, hμ⟩ := taylor_secondOrder_hessian_eq hJ y₀ Δy
  linarith [inner_toEuclideanLin_le_of_le (hle (y₀ + μ • Δy)) Δy]

/-- Second-order Taylor lower bound from `∀ y, H_lo ≤ euclideanHessian J y`. -/
theorem taylor_secondOrder_ge_of_le_hessian {J : EuclideanSpace ℝ ι → ℝ} (hJ : ContDiff ℝ 2 J)
    {H_lo : Matrix ι ι ℝ} (hle : ∀ y, H_lo ≤ euclideanHessian J y)
    (y₀ Δy : EuclideanSpace ℝ ι) :
    (1 / 2 : ℝ) * ⟪Δy, H_lo.toEuclideanLin Δy⟫_ℝ ≤
      J (y₀ + Δy) - J y₀ - ⟪gradient J y₀, Δy⟫_ℝ := by
  obtain ⟨μ, -, hμ⟩ := taylor_secondOrder_hessian_eq hJ y₀ Δy
  linarith [inner_toEuclideanLin_le_of_le (hle (y₀ + μ • Δy)) Δy]

/-- **Directional gradient Mean Value Theorem**: for `ContDiff ℝ 2 J` and `y₀ y₁ Δy`, there exists
`μ ∈ Set.Ioo (0 : ℝ) 1` such that `⟪Δy, gradient J y₁ - gradient J y₀⟫_ℝ =
  ⟪Δy, (euclideanHessian J (y₀ + μ • (y₁ - y₀))).toEuclideanLin (y₁ - y₀)⟫_ℝ`. -/
theorem gradient_mvt_directional_hessian {J : EuclideanSpace ℝ ι → ℝ} (hJ : ContDiff ℝ 2 J)
    (y₀ y₁ Δy : EuclideanSpace ℝ ι) :
    ∃ μ ∈ Set.Ioo (0 : ℝ) 1,
      ⟪Δy, gradient J y₁ - gradient J y₀⟫_ℝ =
        ⟪Δy, (euclideanHessian J (y₀ + μ • (y₁ - y₀))).toEuclideanLin (y₁ - y₀)⟫_ℝ := by
  let γ : ℝ → EuclideanSpace ℝ ι := fun t ↦ y₀ + t • (y₁ - y₀)
  let ψ : ℝ → ℝ := fun t ↦ ⟪Δy, gradient J (γ t)⟫_ℝ
  let ψ' : ℝ → ℝ := fun t ↦ ⟪Δy, (euclideanHessian J (γ t)).toEuclideanLin (y₁ - y₀)⟫_ℝ
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (y₁ - y₀) t := fun t ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (y₁ - y₀)).const_add y₀
  have hψ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := fun t _ ↦ by
    simpa only [ψ, ψ', inner_zero_left, add_zero, ← toEuclideanCLM_euclideanHessian,
      toEuclideanCLM_apply] using
      (hasDerivAt_const t Δy).inner ℝ (hJ.contDiffAt.hasDerivAt_gradient_comp (hγ_deriv t))
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) := Continuous.continuousOn <|
    continuous_const.inner ((hJ.continuous_gradient (by norm_num)).comp
      (continuous_const.add (continuous_id.smul continuous_const)))
  obtain ⟨μ, hμ, hslope⟩ := exists_hasDerivAt_eq_slope ψ ψ' zero_lt_one hψ_cont hψ_deriv
  rw [show ψ 1 = ⟪Δy, gradient J y₁⟫_ℝ by simp [ψ, γ],
    show ψ 0 = ⟪Δy, gradient J y₀⟫_ℝ by simp [ψ, γ], sub_zero, div_one, ← inner_sub_right] at hslope
  exact ⟨μ, hμ, hslope.symm⟩

/-- Centered second-order Taylor error bound for `ContDiff ℝ 2 J` with
`H_lo ≤ euclideanHessian J y ≤ H_hi`. -/
theorem abs_taylor_secondOrder_sub_boxMidpoint_le {J : EuclideanSpace ℝ ι → ℝ} (hJ : ContDiff ℝ 2 J)
    {H_lo H_hi : Matrix ι ι ℝ} (hlo : ∀ y, H_lo ≤ euclideanHessian J y)
    (hhi : ∀ y, euclideanHessian J y ≤ H_hi) (y₀ Δy : EuclideanSpace ℝ ι) :
    |J (y₀ + Δy) - J y₀ - ⟪gradient J y₀, Δy⟫_ℝ -
        (1 / 2 : ℝ) * ⟪Δy, (boxMidpoint H_lo H_hi).toEuclideanLin Δy⟫_ℝ| ≤
      (1 / 4 : ℝ) * weightedNorm (boxRange H_lo H_hi) Δy ^ 2 := by
  obtain ⟨μ, -, hμ⟩ := taylor_secondOrder_hessian_eq hJ y₀ Δy
  have hsub := abs_inner_sub_boxMidpoint_self_le (hlo (y₀ + μ • Δy)) (hhi (y₀ + μ • Δy)) Δy
  rw [map_sub, LinearMap.sub_apply, inner_sub_right] at hsub
  rw [show J (y₀ + Δy) - J y₀ - ⟪gradient J y₀, Δy⟫_ℝ -
      (1 / 2 : ℝ) * ⟪Δy, (boxMidpoint H_lo H_hi).toEuclideanLin Δy⟫_ℝ =
      (1 / 2 : ℝ) * (⟪Δy, (euclideanHessian J (y₀ + μ • Δy)).toEuclideanLin Δy⟫_ℝ -
        ⟪Δy, (boxMidpoint H_lo H_hi).toEuclideanLin Δy⟫_ℝ) by rw [hμ]; ring,
    abs_mul, abs_of_pos (by norm_num)]; linarith

/-- Centered directional gradient MVT bound for `ContDiff ℝ 2 J` with
`H_lo ≤ euclideanHessian J y ≤ H_hi`. -/
theorem abs_gradient_mvt_sub_boxMidpoint_le {J : EuclideanSpace ℝ ι → ℝ} (hJ : ContDiff ℝ 2 J)
    {H_lo H_hi : Matrix ι ι ℝ} (hlo : ∀ y, H_lo ≤ euclideanHessian J y)
    (hhi : ∀ y, euclideanHessian J y ≤ H_hi) (y₀ y₁ Δy : EuclideanSpace ℝ ι) :
    |⟪Δy, gradient J y₁ - gradient J y₀ - (boxMidpoint H_lo H_hi).toEuclideanLin (y₁ - y₀)⟫_ℝ| ≤
      (1 / 2 : ℝ) * weightedNorm (boxRange H_lo H_hi) Δy *
        weightedNorm (boxRange H_lo H_hi) (y₁ - y₀) := by
  obtain ⟨μ, -, hμ⟩ := gradient_mvt_directional_hessian hJ y₀ y₁ Δy
  rw [show ⟪Δy, gradient J y₁ - gradient J y₀ -
        (boxMidpoint H_lo H_hi).toEuclideanLin (y₁ - y₀)⟫_ℝ =
      ⟪Δy, (euclideanHessian J (y₀ + μ • (y₁ - y₀)) - boxMidpoint H_lo H_hi).toEuclideanLin
        (y₁ - y₀)⟫_ℝ by
      rw [inner_sub_right, hμ, ← inner_sub_right, ← LinearMap.sub_apply, ← map_sub]]
  exact abs_inner_sub_boxMidpoint_le (hlo (y₀ + μ • (y₁ - y₀))) (hhi (y₀ + μ • (y₁ - y₀))) Δy _

end HessianTaylor

/-! ### 5. Positive-Definite LMI and Weighted-Norm / Operator-Norm Bridges -/

section LMIBridges

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Upper Euclidean weighted-norm bridge `weightedNorm M x ≤ √‖M‖ * ‖x‖` for `M.PosSemidef`. -/
theorem weightedNorm_le_sqrt_l2_opNorm_mul_norm {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (x : EuclideanSpace ℝ ι) : weightedNorm M x ≤ √‖M‖ * ‖x‖ := by
  simpa only [Real.sqrt_sq (weightedNorm_nonneg M x), Real.sqrt_mul (norm_nonneg M),
    Real.sqrt_sq (norm_nonneg x)] using
    Real.sqrt_le_sqrt (weightedNorm_sq_le_l2_opNorm_mul_norm_sq hM x)

/-- Lower Rayleigh weighted-norm bridge `√(minEig M) * ‖x‖ ≤ weightedNorm M x` for
`M.PosSemidef` on a nonempty index type. -/
theorem sqrt_minEig_mul_norm_le_weightedNorm [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (x : EuclideanSpace ℝ ι) : √(minEig M) * ‖x‖ ≤ weightedNorm M x := by
  have hmin_nn : 0 ≤ minEig M := by
    rw [← minEig_zero (ι := ι)]
    exact minEig_le_minEig_of_le isHermitian_zero hM.isHermitian
      (Matrix.nonneg_iff_posSemidef.mpr hM)
  simpa only [Real.sqrt_mul hmin_nn, Real.sqrt_sq (norm_nonneg x),
    Real.sqrt_sq (weightedNorm_nonneg M x)] using
    Real.sqrt_le_sqrt (minEig_mul_norm_sq_le_weightedNorm_sq hM x)

/-- Lower Euclidean norm bridge `‖x‖ ≤ √‖M⁻¹‖ * weightedNorm M x` for `M.PosDef`. -/
theorem norm_le_sqrt_l2_opNorm_inv_mul_weightedNorm {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (x : EuclideanSpace ℝ ι) : ‖x‖ ≤ √‖M⁻¹‖ * weightedNorm M x := by
  simpa only [Real.sqrt_sq (norm_nonneg x), Real.sqrt_mul (norm_nonneg M⁻¹),
    Real.sqrt_sq (weightedNorm_nonneg M x)] using
    Real.sqrt_le_sqrt (norm_sq_le_l2_opNorm_inv_mul_weightedNorm_sq hM x)

/-- Weighted Cauchy–Schwarz inequality on `EuclideanSpace ℝ ι` for `W.PosDef`. -/
theorem PosDef.abs_inner_le_weightedNorm_inv_mul_weightedNorm {W : Matrix ι ι ℝ} (hW : W.PosDef)
    (u v : EuclideanSpace ℝ ι) : |⟪u, v⟫_ℝ| ≤ weightedNorm W⁻¹ u * weightedNorm W v := by
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
    WithLp.toLp_ofLp] using
    PaperLib.Matrix.PosDef.abs_dotProduct_le_weightedNorm_inv_mul_weightedNorm hW u.ofLp v.ofLp

/-- Weighted Cauchy–Schwarz inequality for the quadratic pairing of `W.PosSemidef`. -/
theorem PosSemidef.abs_inner_toEuclideanLin_le_weightedNorm_mul {W : Matrix ι ι ℝ}
    (hW : W.PosSemidef) (u v : EuclideanSpace ℝ ι) :
    |⟪u, W.toEuclideanLin v⟫_ℝ| ≤ weightedNorm W u * weightedNorm W v := by
  set S := CFC.sqrt W
  have hS := isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)).isHermitian
  have hST : Sᵀ * S = W := by rw [hS.eq]; exact CFC.sqrt_mul_sqrt_self W hW.nonneg
  rw [show ⟪u, W.toEuclideanLin v⟫_ℝ = ⟪S.toEuclideanLin u, S.toEuclideanLin v⟫_ℝ by
      rw [← CFC.sqrt_mul_sqrt_self W hW.nonneg, mul_toEuclideanLin_apply,
        inner_toEuclideanLin_eq_inner_transpose, hS.eq],
    weightedNorm_eq_norm_toEuclideanLin hST u, weightedNorm_eq_norm_toEuclideanLin hST v]
  exact abs_real_inner_le_norm _ _

/-- Operator norm inverse bound `‖M⁻¹‖ ≤ c⁻¹` from `c • 1 ≤ M` (`0 < c`) for `M.PosDef`. -/
theorem PosDef.l2_opNorm_inv_le_of_smul_one_le {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {c : ℝ} (hc : 0 < c) (hle : c • (1 : Matrix ι ι ℝ) ≤ M) : ‖M⁻¹‖ ≤ c⁻¹ := by
  by_cases hne : Nonempty ι
  · rw [l2_opNorm_inv_eq_inv_minEig hM]
    exact inv_anti₀ hc ((le_minEig_iff_smul_one_le hM.isHermitian).mpr hle)
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    rw [Subsingleton.elim M⁻¹ 0, norm_zero]; exact inv_nonneg.mpr hc.le

/-- Existence of a strictly positive coercivity constant `c > 0` satisfying
`c * ‖x‖ ^ 2 ≤ weightedNorm M x ^ 2` for all `x : EuclideanSpace ℝ ι` whenever `M.PosDef`. -/
theorem exists_pos_minEig_mul_norm_sq_le {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∃ c > 0, ∀ x : EuclideanSpace ℝ ι, c * ‖x‖ ^ 2 ≤ weightedNorm M x ^ 2 := by
  by_cases hne : Nonempty ι
  · exact ⟨minEig M, minEig_pos hM, fun x ↦ minEig_mul_norm_sq_le_weightedNorm_sq hM.posSemidef x⟩
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    exact ⟨1, zero_lt_one, fun x ↦ by
      rw [Subsingleton.elim x 0, norm_zero, weightedNorm_zero]; norm_num⟩

/-- Quadratic congruence equivalence `K * M * K ≤ K ↔ M ≤ K⁻¹` for `K.PosDef`. -/
theorem PosDef.mul_mul_le_self_iff_le_inv {K : Matrix ι ι ℝ} (hK : K.PosDef) (M : Matrix ι ι ℝ) :
    K * M * K ≤ K ↔ M ≤ K⁻¹ := by
  have hKunit : IsUnit K.det := (isUnit_iff_isUnit_det K).mp hK.isUnit
  have hcongr : K - K * M * K = Kᴴ * (K⁻¹ - M) * K := by
    rw [hK.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc K K⁻¹ K,
      nonsing_inv_mul K hKunit, Matrix.mul_one]
  have hcongr_inv : K⁻¹ - M = (K⁻¹)ᴴ * (K - K * M * K) * K⁻¹ := by
    rw [hK.inv.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul K hKunit,
      Matrix.one_mul, Matrix.mul_assoc K⁻¹ (K * M * K) K⁻¹, Matrix.mul_assoc (K * M) K K⁻¹,
      mul_nonsing_inv K hKunit, Matrix.mul_one, ← Matrix.mul_assoc K⁻¹ K M,
      nonsing_inv_mul K hKunit, Matrix.one_mul]
  rw [Matrix.le_iff, Matrix.le_iff]
  exact ⟨fun h ↦ hcongr_inv ▸ h.conjTranspose_mul_mul_same K⁻¹,
    fun h ↦ hcongr ▸ h.conjTranspose_mul_mul_same K⟩

/-- Quadratic Lyapunov descent consequence of `K * M * K ≤ K`. -/
theorem lmi_quadratic_descent_of_mul_mul_le {K M : Matrix ι ι ℝ} (hle : K * M * K ≤ K)
    (v : EuclideanSpace ℝ ι) :
    -⟪v, K.toEuclideanLin v⟫_ℝ + (1 / 2 : ℝ) * ⟪v, (K * M * K).toEuclideanLin v⟫_ℝ ≤
      -(1 / 2 : ℝ) * ⟪v, K.toEuclideanLin v⟫_ℝ := by
  linarith [inner_toEuclideanLin_le_of_le hle v]

end LMIBridges

/-! ### 6. Concrete Non-Vacuity and Sharpness Witness on `Fin 2` -/

section Witness

open scoped Matrix.Norms.L2Operator

/-- Concrete non-diagonal, indefinite `Fin 2` non-vacuity and sharpness witness. -/
theorem matrixInterval_witness_fin_two :
    let H_lo : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -2]
    let H_hi : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![5, 2]
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 1], ![1, 0]]
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let J : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (1 / 2 : ℝ) * ⟪y, H.toEuclideanLin y⟫_ℝ
    let K : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 4, 1]
    Nontrivial (Fin 2) ∧ H_lo.IsSymm ∧ H_hi.IsSymm ∧ H.IsSymm ∧ H_lo ≤ H ∧ H ≤ H_hi ∧
      boxMidpoint H_lo H_hi = diagonal ![3, 0] ∧ boxRange H_lo H_hi = diagonal ![4, 4] ∧
      |⟪u, (H - boxMidpoint H_lo H_hi).toEuclideanLin v⟫_ℝ| = 1 ∧
      (1 / 2 : ℝ) * weightedNorm (boxRange H_lo H_hi) u *
        weightedNorm (boxRange H_lo H_hi) v = 2 ∧
      boxMaxMatrix H_lo H_hi u v ∈ Set.Icc H_lo H_hi ∧
      boxMinMatrix H_lo H_hi u v ∈ Set.Icc H_lo H_hi ∧
      sSup ((fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ ⟪u, A.toEuclideanLin v⟫_ℝ) ''
        Set.Icc H_lo H_hi) = 2 ∧
      sInf ((fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ ⟪u, A.toEuclideanLin v⟫_ℝ) ''
        Set.Icc H_lo H_hi) = -2 ∧
      ContDiff ℝ 2 J ∧ (∀ y, euclideanHessian J y = H) ∧
      K.PosDef ∧ minEig K = 1 / 4 ∧ ‖K⁻¹‖ = 4 := by
  intro H_lo H_hi H u v J K
  have hlo_symm : H_lo.IsSymm := isSymm_diagonal _
  have hhi_symm : H_hi.IsSymm := isSymm_diagonal _
  have hH_symm : H.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hle_lo : H_lo ≤ H := Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_iff_isSymm.mpr (by rw [IsSymm, transpose_sub, hH_symm.eq, hlo_symm.eq]),
      fun x ↦ by rw [star_trivial, show x ⬝ᵥ (H - H_lo) *ᵥ x = (x 0 + x 1) ^ 2 +
        (x 0 ^ 2 + x 1 ^ 2) by simp [H, H_lo, dotProduct, mulVec, Fin.sum_univ_two]; ring]
                 exact add_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))⟩
  have hle_hi : H ≤ H_hi := Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_iff_isSymm.mpr (by rw [IsSymm, transpose_sub, hhi_symm.eq, hH_symm.eq]),
      fun x ↦ by rw [star_trivial, show x ⬝ᵥ (H_hi - H) *ᵥ x = (x 0 - x 1) ^ 2 +
        (x 0 ^ 2 + x 1 ^ 2) by simp [H, H_hi, dotProduct, mulVec, Fin.sum_univ_two]; ring]
                 exact add_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))⟩
  have hmid : boxMidpoint H_lo H_hi = diagonal ![3, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H_lo, H_hi]; norm_num
  have hrng : boxRange H_lo H_hi = diagonal ![4, 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H_lo, H_hi] <;> norm_num
  have hwn : ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ = 1 →
      weightedNorm (boxRange H_lo H_hi) w = 2 := fun w hw ↦ by
    rw [show boxRange H_lo H_hi = (4 : ℝ) • 1 by
        rw [hrng]; ext i j; fin_cases i <;> fin_cases j <;> simp,
      weightedNorm_smul_pos (by norm_num), weightedNorm_one, hw, mul_one,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hwu := hwn u (by simp [u, PiLp.norm_single])
  have hwv := hwn v (by simp [v, PiLp.norm_single])
  have huv_mid : ⟪u, (boxMidpoint H_lo H_hi).toEuclideanLin v⟫_ℝ = 0 := by
    rw [hmid, inner_toEuclideanLin_eq_dot]; simp [u, v, dotProduct, mulVec_diagonal]
  have huv_diff : |⟪u, (H - boxMidpoint H_lo H_hi).toEuclideanLin v⟫_ℝ| = 1 := by
    rw [map_sub, LinearMap.sub_apply, inner_sub_right, huv_mid, sub_zero,
      inner_toEuclideanLin_eq_dot,
      show u.ofLp ⬝ᵥ H *ᵥ v.ofLp = 1 by simp [H, u, v, dotProduct, mulVec]]; norm_num
  have hJ_fderiv : ∀ y, fderiv ℝ J y =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) (H.toEuclideanLin y) := fun y ↦ by
    refine HasFDerivAt.fderiv ((((hasFDerivAt_id y).inner ℝ
      (toEuclideanCLM (𝕜 := ℝ) H).hasFDerivAt).const_mul (1 / 2 : ℝ)).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ ?_))
    rw [smul_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply]
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, id_eq,
      toEuclideanCLM_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    linarith [inner_toEuclideanLin_comm_of_isSymm hH_symm w y,
      real_inner_comm (H.toEuclideanLin y) w, real_inner_comm (H.toEuclideanLin w) y]
  have hJ_hess : ∀ y, euclideanHessian J y = H := fun y ↦ by
    have hgrad : gradient J = H.toEuclideanLin := funext fun z ↦
      (InnerProductSpace.toDual ℝ _).injective (by rw [toDual_gradient, hJ_fderiv z])
    apply EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℝ))
    rw [toEuclideanCLM_euclideanHessian, ← TauCeti.fderiv_gradient, hgrad]
    exact (toEuclideanCLM (𝕜 := ℝ) H).hasFDerivAt.fderiv
  have hK : K.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hK_min : minEig K = 1 / 4 := by
    rw [minEig_diagonal]; exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2)))
      (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> norm_num)
  refine ⟨inferInstance, hlo_symm, hhi_symm, hH_symm, hle_lo, hle_hi, hmid, hrng, huv_diff,
    by rw [hwu, hwv]; norm_num, boxMaxMatrix_mem_Icc (hle_lo.trans hle_hi) u v,
    boxMinMatrix_mem_Icc (hle_lo.trans hle_hi) u v,
    by rw [sSup_image_Icc_inner_eq (hle_lo.trans hle_hi) u v, huv_mid, hwu, hwv]; norm_num,
    by rw [sInf_image_Icc_inner_eq (hle_lo.trans hle_hi) u v, huv_mid, hwu, hwv]; norm_num,
    contDiff_const.mul (contDiff_id.inner ℝ (toEuclideanCLM (𝕜 := ℝ) H).contDiff), hJ_hess,
    hK, hK_min, by rw [l2_opNorm_inv_eq_inv_minEig hK, hK_min]; norm_num⟩

end Witness

end BoxInterval

end Matrix
