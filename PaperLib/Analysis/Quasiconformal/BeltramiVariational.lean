module

public import PaperLib.Analysis.CoronaCauchyBeltrami.MeasurableRiemann.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Beltrami Dilatation Matrices, LSQC Energies, Disk Projection, and Inverse Dilatations

Variational, matrix-analytic, and inversion infrastructure for planar quasiconformal mappings and
the Beltrami equation `∂_{\bar z} f = μ ∂_z f` on `ℂ`: Beltrami dilatation matrices `A(μ)`,
Cauchy–Green Jacobian characterizations, pointwise and integral LSQC Dirichlet and free-boundary
energies, radial disk projection `P_k`, local-inverse Wirtinger calculus and Beltrami norm
invariance, affine Beltrami inverse formulas, and positive/negative non-vacuity witnesses.

## Main declarations

- **Beltrami dilatation matrix**: `Complex.beltramiDilatationMatrix`,
  `Complex.beltramiDilatationMatrix_posDef`, `Complex.beltramiDilatationMatrix_inv`,
  `Complex.beltramiDilatationQuadForm`.
- **Jacobian matrix & Cauchy–Green characterization**: `Complex.fderivJacobianMatrix2`,
  `Complex.det_fderivJacobianMatrix2`, `Complex.fderivJacobianMatrix2_transpose_mul_self_eq_iff`,
  `Complex.fderivJacobianMatrix2_mul_beltramiDilatationMatrix_mul_transpose_eq_iff`.
- **Variational LSQC energies**: `Complex.lsqcDirichletDensity`, `Complex.lsqcFreeDensity`,
  `Complex.lsqcDirichletEnergy`, `Complex.lsqcFreeEnergy`,
  `Complex.lsqcFreeEnergy_eq_integral_residual`, `Complex.lsqcFreeEnergy_eq_zero_iff`.
- **Beltrami disk projection**: `Complex.beltramiProjPointwise`, `Complex.beltramiProj`,
  `Complex.lipschitzWith_beltramiProjPointwise`, `Complex.isGlobalBeltramiCoeff_beltramiProj`,
  `Complex.integral_norm_sub_beltramiProj_sq_le`.
- **Inverse Wirtinger calculus & dilatation invariance**: `Complex.inverseWirtingerDeriv`,
  `Complex.inverseWirtingerDerivBar`, `Complex.inverseBeltramiCoeff`,
  `Complex.complexJacobian_mul_inv_eq_one`, `Complex.beltramiCoeff_inv_eq`,
  `Complex.norm_beltramiCoeff_inv_eq`, `Complex.maximalDilatation_beltramiCoeff_inv_eq`.
-/

@[expose] public section

namespace Complex

open Set Metric Filter MeasureTheory Matrix
open scoped ComplexConjugate Topology

/-! ### 1. Beltrami dilatation matrix -/

section BeltramiDilatationMatrix

/-- The symmetric `2 × 2` real Beltrami dilatation matrix `A(μ)` associated with `μ ∈ ℂ`. -/
noncomputable def beltramiDilatationMatrix (μ : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => ((1 - μ.re) ^ 2 + μ.im ^ 2) / (1 - ‖μ‖ ^ 2)
    | 0, 1 | 1, 0 => (-2 * μ.im) / (1 - ‖μ‖ ^ 2)
    | 1, 1 => ((1 + μ.re) ^ 2 + μ.im ^ 2) / (1 - ‖μ‖ ^ 2)

lemma beltramiDilatationMatrix_def (μ : ℂ) :
    beltramiDilatationMatrix μ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => ((1 - μ.re) ^ 2 + μ.im ^ 2) / (1 - ‖μ‖ ^ 2)
      | 0, 1 | 1, 0 => (-2 * μ.im) / (1 - ‖μ‖ ^ 2)
      | 1, 1 => ((1 + μ.re) ^ 2 + μ.im ^ 2) / (1 - ‖μ‖ ^ 2) := rfl

@[simp, grind =] lemma beltramiDilatationMatrix_apply_00 (μ : ℂ) :
    beltramiDilatationMatrix μ 0 0 = ((1 - μ.re) ^ 2 + μ.im ^ 2) / (1 - ‖μ‖ ^ 2) := rfl

@[simp, grind =] lemma beltramiDilatationMatrix_apply_01 (μ : ℂ) :
    beltramiDilatationMatrix μ 0 1 = (-2 * μ.im) / (1 - ‖μ‖ ^ 2) := rfl

@[simp, grind =] lemma beltramiDilatationMatrix_apply_10 (μ : ℂ) :
    beltramiDilatationMatrix μ 1 0 = (-2 * μ.im) / (1 - ‖μ‖ ^ 2) := rfl

@[simp, grind =] lemma beltramiDilatationMatrix_apply_11 (μ : ℂ) :
    beltramiDilatationMatrix μ 1 1 = ((1 + μ.re) ^ 2 + μ.im ^ 2) / (1 - ‖μ‖ ^ 2) := rfl

private lemma norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma one_sub_norm_sq_ne_zero {μ : ℂ} (hμ : ‖μ‖ ≠ 1) : 1 - ‖μ‖ ^ 2 ≠ 0 :=
  fun h ↦ hμ ((sq_eq_sq₀ (norm_nonneg μ) zero_le_one).mp (by linarith : ‖μ‖ ^ 2 = 1 ^ 2))

private lemma one_sub_norm_sq_pos {μ : ℂ} (hμ : ‖μ‖ < 1) : 0 < 1 - ‖μ‖ ^ 2 := by
  nlinarith [norm_nonneg μ]

/-- At `μ = 0`, the Beltrami dilatation matrix equals the identity matrix. -/
@[simp, grind =] theorem beltramiDilatationMatrix_zero : beltramiDilatationMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Symmetry of the Beltrami dilatation matrix: `A(μ)ᵀ = A(μ)`. -/
@[simp, grind =] theorem beltramiDilatationMatrix_transpose (μ : ℂ) :
    (beltramiDilatationMatrix μ)ᵀ = beltramiDilatationMatrix μ := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The real Beltrami dilatation matrix `A(μ)` is Hermitian (symmetric). -/
theorem isHermitian_beltramiDilatationMatrix (μ : ℂ) :
    (beltramiDilatationMatrix μ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact beltramiDilatationMatrix_transpose μ

/-- Trace formula `tr A(μ) = 2 * (1 + ‖μ‖^2) / (1 - ‖μ‖^2)`. -/
theorem trace_beltramiDilatationMatrix (μ : ℂ) :
    (beltramiDilatationMatrix μ).trace = 2 * (1 + ‖μ‖ ^ 2) / (1 - ‖μ‖ ^ 2) := by
  rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply,
    beltramiDilatationMatrix_apply_00, beltramiDilatationMatrix_apply_11, ← add_div,
    norm_sq_eq_re_sq_add_im_sq μ]; ring

/-- Unit determinant of `A(μ)` whenever `‖μ‖ ≠ 1`. -/
theorem det_beltramiDilatationMatrix {μ : ℂ} (hμ : ‖μ‖ ≠ 1) :
    (beltramiDilatationMatrix μ).det = 1 := by
  have hd := one_sub_norm_sq_ne_zero hμ
  rw [Matrix.det_fin_two, beltramiDilatationMatrix_apply_00, beltramiDilatationMatrix_apply_11,
    beltramiDilatationMatrix_apply_01, beltramiDilatationMatrix_apply_10]
  field_simp [hd]; rw [norm_sq_eq_re_sq_add_im_sq μ]; ring

/-- Product identity `A(μ) * A(-μ) = 1` whenever `‖μ‖ ≠ 1`. -/
theorem beltramiDilatationMatrix_mul_neg {μ : ℂ} (hμ : ‖μ‖ ≠ 1) :
    beltramiDilatationMatrix μ * beltramiDilatationMatrix (-μ) = 1 := by
  have hd := one_sub_norm_sq_ne_zero hμ; have hns := norm_sq_eq_re_sq_add_im_sq μ
  ext i j; revert i j; rw [Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    beltramiDilatationMatrix_apply_00, beltramiDilatationMatrix_apply_01,
    beltramiDilatationMatrix_apply_10, beltramiDilatationMatrix_apply_11, neg_re, neg_im,
    norm_neg, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
    not_false_eq_true]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> (field_simp [hd]; rw [hns]; ring)

/-- Explicit inverse formula `A(μ)⁻¹ = A(-μ)` whenever `‖μ‖ ≠ 1`. -/
theorem beltramiDilatationMatrix_inv {μ : ℂ} (hμ : ‖μ‖ ≠ 1) :
    (beltramiDilatationMatrix μ)⁻¹ = beltramiDilatationMatrix (-μ) :=
  Matrix.inv_eq_right_inv (beltramiDilatationMatrix_mul_neg hμ)

/-- Quadratic form `q_μ(x) = xᵀ A(μ) x` associated with `beltramiDilatationMatrix μ`. -/
noncomputable def beltramiDilatationQuadForm (μ : ℂ) (x : Fin 2 → ℝ) : ℝ :=
  dotProduct x (beltramiDilatationMatrix μ *ᵥ x)

lemma beltramiDilatationQuadForm_def (μ : ℂ) (x : Fin 2 → ℝ) :
    beltramiDilatationQuadForm μ x = dotProduct x (beltramiDilatationMatrix μ *ᵥ x) := rfl

/-- Coordinate expansion of the Beltrami quadratic form `xᵀ A(μ) x`. -/
theorem beltramiDilatationQuadForm_eq (μ : ℂ) (x : Fin 2 → ℝ) :
    beltramiDilatationQuadForm μ x =
      (((1 - μ.re) ^ 2 + μ.im ^ 2) * x 0 ^ 2 - 4 * μ.im * x 0 * x 1 +
        ((1 + μ.re) ^ 2 + μ.im ^ 2) * x 1 ^ 2) / (1 - ‖μ‖ ^ 2) := by
  simp only [beltramiDilatationQuadForm_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    beltramiDilatationMatrix_apply_00, beltramiDilatationMatrix_apply_01,
    beltramiDilatationMatrix_apply_10, beltramiDilatationMatrix_apply_11]; ring

/-- Exact complex-vector identity `xᵀ A(μ) x = ‖w - μ * conj w‖^2 / (1 - ‖μ‖^2)`. -/
theorem beltramiDilatationQuadForm_eq_norm_sq_div (μ : ℂ) (x : Fin 2 → ℝ) :
    beltramiDilatationQuadForm μ x =
      ‖(x 0 : ℂ) + I * (x 1 : ℂ) - μ * conj ((x 0 : ℂ) + I * (x 1 : ℂ))‖ ^ 2 /
        (1 - ‖μ‖ ^ 2) := by
  rw [beltramiDilatationQuadForm_eq]; congr 1; rw [norm_sq_eq_re_sq_add_im_sq]
  simp only [map_add, map_mul, conj_ofReal, conj_I, sub_re, add_re, ofReal_re, mul_re, I_re,
    I_im, ofReal_im, sub_im, add_im, mul_im, neg_re, neg_im]; ring

/-- Lower Rayleigh bound for `beltramiDilatationQuadForm` when `‖μ‖ < 1`. -/
theorem le_beltramiDilatationQuadForm {μ : ℂ} (hμ : ‖μ‖ < 1) (x : Fin 2 → ℝ) :
    (1 - ‖μ‖) / (1 + ‖μ‖) * (x 0 ^ 2 + x 1 ^ 2) ≤ beltramiDilatationQuadForm μ x := by
  set w : ℂ := (x 0 : ℂ) + I * (x 1 : ℂ)
  have hw2 : ‖w‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by rw [norm_sq_eq_re_sq_add_im_sq]; simp [w]
  have htri : (1 - ‖μ‖) * ‖w‖ ≤ ‖w - μ * conj w‖ := by
    have h := norm_sub_norm_le w (μ * conj w); rw [norm_mul, norm_conj] at h; linarith
  have hsq : ((1 - ‖μ‖) * ‖w‖) ^ 2 ≤ ‖w - μ * conj w‖ ^ 2 :=
    sq_le_sq' (by nlinarith [norm_nonneg w, norm_nonneg (w - μ * conj w)]) htri
  rw [beltramiDilatationQuadForm_eq_norm_sq_div, ← hw2, le_div_iff₀ (one_sub_norm_sq_pos hμ)]
  have heq : (1 - ‖μ‖) / (1 + ‖μ‖) * ‖w‖ ^ 2 * (1 - ‖μ‖ ^ 2) = ((1 - ‖μ‖) * ‖w‖) ^ 2 := by
    rw [show 1 - ‖μ‖ ^ 2 = (1 - ‖μ‖) * (1 + ‖μ‖) by ring]
    field_simp [(by linarith [norm_nonneg μ] : (1 + ‖μ‖) ≠ 0)]
  rwa [heq]

/-- Upper Rayleigh bound for `beltramiDilatationQuadForm` when `‖μ‖ < 1`. -/
theorem beltramiDilatationQuadForm_le {μ : ℂ} (hμ : ‖μ‖ < 1) (x : Fin 2 → ℝ) :
    beltramiDilatationQuadForm μ x ≤ (1 + ‖μ‖) / (1 - ‖μ‖) * (x 0 ^ 2 + x 1 ^ 2) := by
  set w : ℂ := (x 0 : ℂ) + I * (x 1 : ℂ)
  have hw2 : ‖w‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by rw [norm_sq_eq_re_sq_add_im_sq]; simp [w]
  have htri : ‖w - μ * conj w‖ ≤ (1 + ‖μ‖) * ‖w‖ := by
    have h := norm_sub_le w (μ * conj w); rw [norm_mul, norm_conj] at h; linarith
  have hsq : ‖w - μ * conj w‖ ^ 2 ≤ ((1 + ‖μ‖) * ‖w‖) ^ 2 :=
    sq_le_sq' (by nlinarith [norm_nonneg w, norm_nonneg (w - μ * conj w)]) htri
  rw [beltramiDilatationQuadForm_eq_norm_sq_div, ← hw2, div_le_iff₀ (one_sub_norm_sq_pos hμ)]
  have heq : (1 + ‖μ‖) / (1 - ‖μ‖) * ‖w‖ ^ 2 * (1 - ‖μ‖ ^ 2) = ((1 + ‖μ‖) * ‖w‖) ^ 2 := by
    rw [show 1 - ‖μ‖ ^ 2 = (1 - ‖μ‖) * (1 + ‖μ‖) by ring]
    field_simp [(sub_pos.mpr hμ).ne']
  rwa [heq]

/-- Lower Rayleigh bound in terms of `maximalDilatation ‖μ‖`. -/
theorem inv_maximalDilatation_mul_le_beltramiDilatationQuadForm {μ : ℂ} (hμ : ‖μ‖ < 1)
    (x : Fin 2 → ℝ) :
    (maximalDilatation ‖μ‖)⁻¹ * (x 0 ^ 2 + x 1 ^ 2) ≤ beltramiDilatationQuadForm μ x := by
  rw [maximalDilatation_def, inv_div]; exact le_beltramiDilatationQuadForm hμ x

/-- Upper Rayleigh bound in terms of `maximalDilatation ‖μ‖`. -/
theorem beltramiDilatationQuadForm_le_maximalDilatation_mul {μ : ℂ} (hμ : ‖μ‖ < 1)
    (x : Fin 2 → ℝ) :
    beltramiDilatationQuadForm μ x ≤ maximalDilatation ‖μ‖ * (x 0 ^ 2 + x 1 ^ 2) := by
  rw [maximalDilatation_def]; exact beltramiDilatationQuadForm_le hμ x

/-- Positive definiteness of the Beltrami dilatation matrix `A(μ)` whenever `‖μ‖ < 1`. -/
theorem beltramiDilatationMatrix_posDef {μ : ℂ} (hμ : ‖μ‖ < 1) :
    (beltramiDilatationMatrix μ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_beltramiDilatationMatrix μ) fun x hx ↦ ?_
  rw [star_trivial]; change 0 < beltramiDilatationQuadForm μ x
  have hxpos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    by_contra hle; push Not at hle
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    apply hx; ext i; fin_cases i <;> simp [hx0, hx1]
  exact lt_of_lt_of_le (mul_pos (div_pos (sub_pos.mpr hμ) (by linarith [norm_nonneg μ])) hxpos)
    (le_beltramiDilatationQuadForm hμ x)

end BeltramiDilatationMatrix

/-! ### 2. Real Jacobian matrix, LSQC densities, and Cauchy–Green characterization -/

section RealJacobianAndLSQC

/-- The real `2 × 2` Jacobian matrix `Df(z)` of `f : ℂ → ℂ` at `z` in the basis `(1, i)`. -/
noncomputable def fderivJacobianMatrix2 (f : ℂ → ℂ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (fderiv ℝ f z 1).re | 0, 1 => (fderiv ℝ f z I).re
    | 1, 0 => (fderiv ℝ f z 1).im | 1, 1 => (fderiv ℝ f z I).im

lemma fderivJacobianMatrix2_def (f : ℂ → ℂ) (z : ℂ) :
    fderivJacobianMatrix2 f z = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (fderiv ℝ f z 1).re | 0, 1 => (fderiv ℝ f z I).re
      | 1, 0 => (fderiv ℝ f z 1).im | 1, 1 => (fderiv ℝ f z I).im := rfl

@[simp, grind =] lemma fderivJacobianMatrix2_apply_00 (f : ℂ → ℂ) (z : ℂ) :
    fderivJacobianMatrix2 f z 0 0 = (fderiv ℝ f z 1).re := rfl

@[simp, grind =] lemma fderivJacobianMatrix2_apply_01 (f : ℂ → ℂ) (z : ℂ) :
    fderivJacobianMatrix2 f z 0 1 = (fderiv ℝ f z I).re := rfl

@[simp, grind =] lemma fderivJacobianMatrix2_apply_10 (f : ℂ → ℂ) (z : ℂ) :
    fderivJacobianMatrix2 f z 1 0 = (fderiv ℝ f z 1).im := rfl

@[simp, grind =] lemma fderivJacobianMatrix2_apply_11 (f : ℂ → ℂ) (z : ℂ) :
    fderivJacobianMatrix2 f z 1 1 = (fderiv ℝ f z I).im := rfl

/-- The determinant of `fderivJacobianMatrix2 f z` equals `complexJacobian f z`. -/
theorem det_fderivJacobianMatrix2 (f : ℂ → ℂ) (z : ℂ) :
    (fderivJacobianMatrix2 f z).det = complexJacobian f z := by
  rw [Matrix.det_fin_two, fderivJacobianMatrix2_apply_00, fderivJacobianMatrix2_apply_11,
    fderivJacobianMatrix2_apply_01, fderivJacobianMatrix2_apply_10, complexJacobian_apply,
    planarWirtingerDeriv_eq_fderiv, planarWirtingerDerivBar_eq_fderiv,
    norm_sq_eq_re_sq_add_im_sq, norm_sq_eq_re_sq_add_im_sq]
  simp only [mul_re, mul_im, sub_re, sub_im, add_re, add_im, I_re, I_im, inv_re, inv_im,
    re_ofNat, im_ofNat, normSq_ofNat]; ring

/-- The pointwise least-squares quasiconformal (LSQC) Dirichlet energy density. -/
noncomputable def lsqcDirichletDensity (μ f : ℂ → ℂ) (z : ℂ) : ℝ :=
  (1 / 2) * (beltramiDilatationQuadForm (μ z) (fderivJacobianMatrix2 f z 0) +
    beltramiDilatationQuadForm (μ z) (fderivJacobianMatrix2 f z 1))

lemma lsqcDirichletDensity_def (μ f : ℂ → ℂ) :
    lsqcDirichletDensity μ f = fun z ↦
      (1 / 2) * (beltramiDilatationQuadForm (μ z) (fderivJacobianMatrix2 f z 0) +
        beltramiDilatationQuadForm (μ z) (fderivJacobianMatrix2 f z 1)) := rfl

@[grind =] lemma lsqcDirichletDensity_apply (μ f : ℂ → ℂ) (z : ℂ) :
    lsqcDirichletDensity μ f z =
      (1 / 2) * (beltramiDilatationQuadForm (μ z) (fderivJacobianMatrix2 f z 0) +
        beltramiDilatationQuadForm (μ z) (fderivJacobianMatrix2 f z 1)) := rfl

/-- Matrix-trace formula `lsqcDirichletDensity μ f z = (1 / 2) * tr(Df(z) A(μ z) Df(z)ᵀ)`. -/
theorem lsqcDirichletDensity_eq_half_trace (μ f : ℂ → ℂ) (z : ℂ) :
    lsqcDirichletDensity μ f z =
      (1 / 2) * (fderivJacobianMatrix2 f z * beltramiDilatationMatrix (μ z) *
        (fderivJacobianMatrix2 f z)ᵀ).trace := by
  simp only [lsqcDirichletDensity_apply, beltramiDilatationQuadForm_def, dotProduct,
    Matrix.mulVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two]; ring

/-- The pointwise free-boundary LSQC energy density `e_Dir(μ, f; z) - J_f(z)`. -/
noncomputable def lsqcFreeDensity (μ f : ℂ → ℂ) (z : ℂ) : ℝ :=
  lsqcDirichletDensity μ f z - complexJacobian f z

lemma lsqcFreeDensity_def (μ f : ℂ → ℂ) :
    lsqcFreeDensity μ f = fun z ↦ lsqcDirichletDensity μ f z - complexJacobian f z := rfl

@[grind =] lemma lsqcFreeDensity_apply (μ f : ℂ → ℂ) (z : ℂ) :
    lsqcFreeDensity μ f z = lsqcDirichletDensity μ f z - complexJacobian f z := rfl

/-- Exact pointwise Beltrami residual identity for `‖μ z‖ ≠ 1`:
`lsqcFreeDensity μ f z = (2 / (1 - ‖μ z‖^2)) * ‖∂_{\bar z} f(z) - μ z ∂_z f(z)‖^2`. -/
theorem lsqcFreeDensity_eq {μ f : ℂ → ℂ} {z : ℂ} (hμ : ‖μ z‖ ≠ 1) :
    lsqcFreeDensity μ f z =
      (2 / (1 - ‖μ z‖ ^ 2)) *
        ‖planarWirtingerDerivBar f z - μ z * planarWirtingerDeriv f z‖ ^ 2 := by
  have hd := one_sub_norm_sq_ne_zero hμ; have hns := norm_sq_eq_re_sq_add_im_sq (μ z)
  rw [lsqcFreeDensity_apply, lsqcDirichletDensity_apply, beltramiDilatationQuadForm_eq,
    beltramiDilatationQuadForm_eq, ← det_fderivJacobianMatrix2, Matrix.det_fin_two,
    norm_sq_eq_re_sq_add_im_sq (planarWirtingerDerivBar f z - μ z * planarWirtingerDeriv f z),
    planarWirtingerDeriv_eq_fderiv, planarWirtingerDerivBar_eq_fderiv]
  simp only [fderivJacobianMatrix2_apply_00, fderivJacobianMatrix2_apply_01,
    fderivJacobianMatrix2_apply_10, fderivJacobianMatrix2_apply_11, sub_re, sub_im, mul_re,
    mul_im, add_re, add_im, I_re, I_im, inv_re, inv_im, re_ofNat, im_ofNat, normSq_ofNat]
  field_simp [hd]; rw [hns]; ring

/-- Nonnegativity of `lsqcFreeDensity μ f z` whenever `‖μ z‖ < 1`. -/
theorem lsqcFreeDensity_nonneg {μ f : ℂ → ℂ} {z : ℂ} (hμ : ‖μ z‖ < 1) :
    0 ≤ lsqcFreeDensity μ f z := by
  rw [lsqcFreeDensity_eq hμ.ne]
  exact mul_nonneg (div_nonneg (by norm_num) (one_sub_norm_sq_pos hμ).le) (sq_nonneg _)

/-- Pointwise Dirichlet–Jacobian dominance `J_f(z) ≤ e_Dir(μ, f; z)` for `‖μ z‖ < 1`. -/
theorem complexJacobian_le_lsqcDirichletDensity {μ f : ℂ → ℂ} {z : ℂ} (hμ : ‖μ z‖ < 1) :
    complexJacobian f z ≤ lsqcDirichletDensity μ f z :=
  sub_nonneg.mp (lsqcFreeDensity_nonneg hμ)

/-- Zero-density characterization: for `‖μ z‖ < 1`, `lsqcFreeDensity μ f z = 0` iff
`planarWirtingerDerivBar f z = μ z * planarWirtingerDeriv f z`. -/
theorem lsqcFreeDensity_eq_zero_iff {μ f : ℂ → ℂ} {z : ℂ} (hμ : ‖μ z‖ < 1) :
    lsqcFreeDensity μ f z = 0 ↔
      planarWirtingerDerivBar f z = μ z * planarWirtingerDeriv f z := by
  rw [lsqcFreeDensity_eq hμ.ne, mul_eq_zero]
  simp [(div_pos two_pos (one_sub_norm_sq_pos hμ)).ne', sub_eq_zero]

/-- Vanishing of `lsqcFreeDensity` on `affineBeltramiMap c` whenever `‖c‖ ≠ 1`. -/
theorem lsqcFreeDensity_affineBeltramiMap {c : ℂ} (hc : ‖c‖ ≠ 1) (z : ℂ) :
    lsqcFreeDensity (fun _ ↦ c) (affineBeltramiMap c) z = 0 := by
  rw [lsqcFreeDensity_eq hc, planarWirtingerDerivBar_affineBeltramiMap_eq_mul, sub_self,
    norm_zero, zero_pow two_ne_zero, mul_zero]

private lemma beltrami_fderiv_decomp {f : ℂ → ℂ} {μ z : ℂ}
    (hbel : planarWirtingerDerivBar f z = μ * planarWirtingerDeriv f z) :
    fderiv ℝ f z 1 = planarWirtingerDeriv f z + μ * planarWirtingerDeriv f z ∧
      fderiv ℝ f z I = I * (planarWirtingerDeriv f z - μ * planarWirtingerDeriv f z) ∧
      complexJacobian f z = (1 - ‖μ‖ ^ 2) * ‖planarWirtingerDeriv f z‖ ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar, hbel, map_one,
      mul_one, mul_one]
  · rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar, hbel, conj_I]; ring
  · rw [complexJacobian_apply, hbel, norm_mul, mul_pow]; ring

/-- Right Cauchy–Green characterization of the pointwise Beltrami equation: for `‖μ‖ < 1`,
`∂_{\bar z} f(z) = μ * ∂_z f(z)` iff `Df(z)ᵀ Df(z) = J_f(z) • A(-μ)`. -/
theorem fderivJacobianMatrix2_transpose_mul_self_eq_iff {f : ℂ → ℂ} {μ z : ℂ} (hμ : ‖μ‖ < 1) :
    planarWirtingerDerivBar f z = μ * planarWirtingerDeriv f z ↔
      (fderivJacobianMatrix2 f z)ᵀ * fderivJacobianMatrix2 f z =
        complexJacobian f z • beltramiDilatationMatrix (-μ) := by
  constructor
  · intro hbel; obtain ⟨h1, hI, hJ⟩ := beltrami_fderiv_decomp hbel
    have hd : 1 - (μ.re ^ 2 + μ.im ^ 2) ≠ 0 :=
      (norm_sq_eq_re_sq_add_im_sq μ) ▸ one_sub_norm_sq_ne_zero hμ.ne
    ext i j; revert i j; rw [Fin.forall_fin_two]
    simp only [Fin.forall_fin_two, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      smul_eq_mul, Fin.sum_univ_two, fderivJacobianMatrix2_apply_00,
      fderivJacobianMatrix2_apply_01, fderivJacobianMatrix2_apply_10,
      fderivJacobianMatrix2_apply_11, beltramiDilatationMatrix_apply_00,
      beltramiDilatationMatrix_apply_01, beltramiDilatationMatrix_apply_10,
      beltramiDilatationMatrix_apply_11, h1, hI, hJ, neg_re, neg_im, norm_neg, add_re, add_im,
      sub_re, sub_im, mul_re, mul_im, I_re, I_im, norm_sq_eq_re_sq_add_im_sq]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> (field_simp [hd]; ring)
  · intro hmat
    have hneg : beltramiDilatationMatrix (-μ) * beltramiDilatationMatrix μ = 1 := by
      simpa using beltramiDilatationMatrix_mul_neg (μ := -μ) (by simpa using hμ.ne)
    have htr : (fderivJacobianMatrix2 f z * beltramiDilatationMatrix μ *
        (fderivJacobianMatrix2 f z)ᵀ).trace = 2 * complexJacobian f z := by
      rw [Matrix.trace_mul_comm (fderivJacobianMatrix2 f z * beltramiDilatationMatrix μ)
        (fderivJacobianMatrix2 f z)ᵀ, ← Matrix.mul_assoc, hmat, Matrix.smul_mul, hneg,
        Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]; simp [smul_eq_mul, mul_comm]
    refine (lsqcFreeDensity_eq_zero_iff (μ := fun _ ↦ μ) hμ).mp ?_
    rw [lsqcFreeDensity_apply, lsqcDirichletDensity_eq_half_trace, htr]; ring

/-- Left Cauchy–Green characterization of the pointwise Beltrami equation: for `‖μ‖ < 1`,
`∂_{\bar z} f(z) = μ * ∂_z f(z)` iff `Df(z) A(μ) Df(z)ᵀ = J_f(z) • 1`. -/
theorem fderivJacobianMatrix2_mul_beltramiDilatationMatrix_mul_transpose_eq_iff {f : ℂ → ℂ}
    {μ z : ℂ} (hμ : ‖μ‖ < 1) :
    planarWirtingerDerivBar f z = μ * planarWirtingerDeriv f z ↔
      fderivJacobianMatrix2 f z * beltramiDilatationMatrix μ * (fderivJacobianMatrix2 f z)ᵀ =
        complexJacobian f z • 1 := by
  constructor
  · intro hbel; set M := fderivJacobianMatrix2 f z
    by_cases hJ0 : complexJacobian f z = 0
    · obtain ⟨h1, hI, hJ⟩ := beltrami_fderiv_decomp hbel
      have ha0 : planarWirtingerDeriv f z = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
        (mul_eq_zero.mp (hJ.symm.trans hJ0)).resolve_left (one_sub_norm_sq_pos hμ).ne'
      have hM0 : M = 0 := by
        ext i j; revert i j; rw [Fin.forall_fin_two]; simp [M, Fin.forall_fin_two, h1, hI, ha0]
      simp [hM0, hJ0]
    · have hright := (fderivJacobianMatrix2_transpose_mul_self_eq_iff hμ).mp hbel
      have hMT : IsUnit Mᵀ.det := by
        rw [Matrix.det_transpose, det_fderivJacobianMatrix2]; exact isUnit_iff_ne_zero.mpr hJ0
      have hneg : beltramiDilatationMatrix (-μ) * beltramiDilatationMatrix μ = 1 := by
        simpa using beltramiDilatationMatrix_mul_neg (μ := -μ) (by simpa using hμ.ne)
      calc M * beltramiDilatationMatrix μ * Mᵀ
          = (1 * M) * beltramiDilatationMatrix μ * Mᵀ := by rw [Matrix.one_mul]
        _ = ((Mᵀ⁻¹ * Mᵀ) * M) * beltramiDilatationMatrix μ * Mᵀ := by
            rw [Matrix.nonsing_inv_mul _ hMT]
        _ = Mᵀ⁻¹ * (Mᵀ * M * beltramiDilatationMatrix μ) * Mᵀ := by simp only [Matrix.mul_assoc]
        _ = Mᵀ⁻¹ * (complexJacobian f z • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Mᵀ := by
            rw [hright, Matrix.smul_mul, hneg]
        _ = complexJacobian f z • 1 := by
            rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hMT]
  · intro hmat
    have htr : (fderivJacobianMatrix2 f z * beltramiDilatationMatrix μ *
        (fderivJacobianMatrix2 f z)ᵀ).trace = 2 * complexJacobian f z := by
      rw [hmat, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]; simp [smul_eq_mul, mul_comm]
    refine (lsqcFreeDensity_eq_zero_iff (μ := fun _ ↦ μ) hμ).mp ?_
    rw [lsqcFreeDensity_apply, lsqcDirichletDensity_eq_half_trace, htr]; ring

/-- Under the Beltrami equation with `‖μ‖ < 1`, `0 < J_f(z)` iff `∂_z f(z) ≠ 0`. -/
theorem complexJacobian_pos_iff_of_beltrami {f : ℂ → ℂ} {μ z : ℂ} (hμ : ‖μ‖ < 1)
    (hbel : planarWirtingerDerivBar f z = μ * planarWirtingerDeriv f z) :
    0 < complexJacobian f z ↔ planarWirtingerDeriv f z ≠ 0 := by
  rw [(beltrami_fderiv_decomp hbel).2.2,
    mul_pos_iff_of_pos_left (one_sub_norm_sq_pos hμ), sq_pos_iff, norm_ne_zero_iff]

/-- The integral LSQC Dirichlet energy `∫ z in Ω, lsqcDirichletDensity μ f z`. -/
noncomputable def lsqcDirichletEnergy (Ω : Set ℂ) (μ f : ℂ → ℂ) : ℝ :=
  ∫ z in Ω, lsqcDirichletDensity μ f z

lemma lsqcDirichletEnergy_def (Ω : Set ℂ) (μ f : ℂ → ℂ) :
    lsqcDirichletEnergy Ω μ f = ∫ z in Ω, lsqcDirichletDensity μ f z := rfl

/-- The integral free-boundary LSQC energy `∫ z in Ω, lsqcFreeDensity μ f z`. -/
noncomputable def lsqcFreeEnergy (Ω : Set ℂ) (μ f : ℂ → ℂ) : ℝ :=
  ∫ z in Ω, lsqcFreeDensity μ f z

lemma lsqcFreeEnergy_def (Ω : Set ℂ) (μ f : ℂ → ℂ) :
    lsqcFreeEnergy Ω μ f = ∫ z in Ω, lsqcFreeDensity μ f z := rfl

/-- Decomposition `lsqcFreeEnergy Ω μ f = lsqcDirichletEnergy Ω μ f - ∫ z in Ω, J_f(z)`. -/
theorem lsqcFreeEnergy_eq_sub {Ω : Set ℂ} {μ f : ℂ → ℂ}
    (hdir : IntegrableOn (lsqcDirichletDensity μ f) Ω volume)
    (hjac : IntegrableOn (complexJacobian f) Ω volume) :
    lsqcFreeEnergy Ω μ f = lsqcDirichletEnergy Ω μ f - ∫ z in Ω, complexJacobian f z :=
  integral_sub hdir hjac

/-- Integral residual identity on `Ω` when `‖μ z‖ ≠ 1` almost everywhere on `Ω`. -/
theorem lsqcFreeEnergy_eq_integral_residual {Ω : Set ℂ} {μ f : ℂ → ℂ}
    (hμ : ∀ᵐ z ∂volume.restrict Ω, ‖μ z‖ ≠ 1) :
    lsqcFreeEnergy Ω μ f =
      ∫ z in Ω, (2 / (1 - ‖μ z‖ ^ 2)) *
        ‖planarWirtingerDerivBar f z - μ z * planarWirtingerDeriv f z‖ ^ 2 :=
  integral_congr_ae (hμ.mono fun _ hz ↦ lsqcFreeDensity_eq hz)

/-- Nonnegativity of `lsqcFreeEnergy Ω μ f` when `‖μ z‖ < 1` almost everywhere on `Ω`. -/
theorem lsqcFreeEnergy_nonneg {Ω : Set ℂ} {μ f : ℂ → ℂ}
    (hμ : ∀ᵐ z ∂volume.restrict Ω, ‖μ z‖ < 1) : 0 ≤ lsqcFreeEnergy Ω μ f :=
  integral_nonneg_of_ae (hμ.mono fun _ hz ↦ lsqcFreeDensity_nonneg hz)

/-- Global variational characterization: under integrability of `lsqcFreeDensity μ f` on `Ω` and
`‖μ z‖ < 1` a.e., `lsqcFreeEnergy Ω μ f = 0` iff `f` solves the Beltrami equation a.e. on `Ω`. -/
theorem lsqcFreeEnergy_eq_zero_iff {Ω : Set ℂ} {μ f : ℂ → ℂ}
    (hint : IntegrableOn (lsqcFreeDensity μ f) Ω volume)
    (hμ : ∀ᵐ z ∂volume.restrict Ω, ‖μ z‖ < 1) :
    lsqcFreeEnergy Ω μ f = 0 ↔
      ∀ᵐ z ∂volume.restrict Ω,
        planarWirtingerDerivBar f z = μ z * planarWirtingerDeriv f z := by
  have hnn : 0 ≤ᵐ[volume.restrict Ω] lsqcFreeDensity μ f :=
    hμ.mono fun _ hz ↦ lsqcFreeDensity_nonneg hz
  rw [lsqcFreeEnergy_def, integral_eq_zero_iff_of_nonneg_ae hnn hint]
  refine ⟨fun h0 ↦ ?_, fun hb ↦ ?_⟩
  · filter_upwards [hμ, h0] with z hz h using (lsqcFreeDensity_eq_zero_iff hz).mp h
  · filter_upwards [hμ, hb] with z hz h using (lsqcFreeDensity_eq_zero_iff hz).mpr h

/-- Every affine Beltrami map `affineBeltramiMap c` (`‖c‖ ≠ 1`) has zero LSQC free energy. -/
theorem lsqcFreeEnergy_affineBeltramiMap (Ω : Set ℂ) {c : ℂ} (hc : ‖c‖ ≠ 1) :
    lsqcFreeEnergy Ω (fun _ ↦ c) (affineBeltramiMap c) = 0 := by
  rw [lsqcFreeEnergy_def]; simp [lsqcFreeDensity_affineBeltramiMap hc]

end RealJacobianAndLSQC

/-! ### 3. Beltrami disk projection -/

section BeltramiDiskProjection

/-- Pointwise radial projection `P_k : ℂ → ℂ` onto `{w ∈ ℂ | ‖w‖ ≤ k}`. -/
noncomputable def beltramiProjPointwise (k : ℝ) (w : ℂ) : ℂ :=
  if ‖w‖ ≤ k then w else ((k / ‖w‖ : ℝ) : ℂ) * w

lemma beltramiProjPointwise_def (k : ℝ) (w : ℂ) :
    beltramiProjPointwise k w = if ‖w‖ ≤ k then w else ((k / ‖w‖ : ℝ) : ℂ) * w := rfl

/-- Pointwise disk projection applied to a complex dilatation field `μ : ℂ → ℂ`. -/
noncomputable def beltramiProj (k : ℝ) (μ : ℂ → ℂ) (z : ℂ) : ℂ := beltramiProjPointwise k (μ z)

lemma beltramiProj_def (k : ℝ) (μ : ℂ → ℂ) :
    beltramiProj k μ = fun z ↦ beltramiProjPointwise k (μ z) := rfl

@[simp, grind =] lemma beltramiProj_apply (k : ℝ) (μ : ℂ → ℂ) (z : ℂ) :
    beltramiProj k μ z = beltramiProjPointwise k (μ z) := rfl

@[simp, grind =] lemma beltramiProjPointwise_of_norm_le {k : ℝ} {w : ℂ} (hw : ‖w‖ ≤ k) :
    beltramiProjPointwise k w = w := by simp [beltramiProjPointwise_def, hw]

lemma beltramiProjPointwise_of_lt_norm {k : ℝ} {w : ℂ} (hw : k < ‖w‖) :
    beltramiProjPointwise k w = ((k / ‖w‖ : ℝ) : ℂ) * w := by
  simp [beltramiProjPointwise_def, not_le.mpr hw]

lemma beltramiProjPointwise_zero {k : ℝ} (hk : 0 ≤ k) : beltramiProjPointwise k 0 = 0 :=
  beltramiProjPointwise_of_norm_le (by simpa using hk)

/-- Exact norm formula `‖beltramiProjPointwise k w‖ = min ‖w‖ k` for `0 ≤ k`. -/
theorem norm_beltramiProjPointwise_eq_min {k : ℝ} (hk : 0 ≤ k) (w : ℂ) :
    ‖beltramiProjPointwise k w‖ = min ‖w‖ k := by
  by_cases hw : ‖w‖ ≤ k
  · rw [beltramiProjPointwise_of_norm_le hw, min_eq_left hw]
  · have hlt : k < ‖w‖ := not_le.mp hw; have hwpos : 0 < ‖w‖ := hk.trans_lt hlt
    rw [beltramiProjPointwise_of_lt_norm hlt, norm_mul, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hk hwpos.le), div_mul_cancel₀ k hwpos.ne', min_eq_right hlt.le]

/-- For `0 ≤ k`, the projected point satisfies `‖beltramiProjPointwise k w‖ ≤ k`. -/
theorem norm_beltramiProjPointwise_le {k : ℝ} (hk : 0 ≤ k) (w : ℂ) :
    ‖beltramiProjPointwise k w‖ ≤ k :=
  (norm_beltramiProjPointwise_eq_min hk w).trans_le (min_le_right _ _)

/-- For `0 ≤ k`, radial projection does not increase modulus. -/
theorem norm_beltramiProjPointwise_le_norm {k : ℝ} (hk : 0 ≤ k) (w : ℂ) :
    ‖beltramiProjPointwise k w‖ ≤ ‖w‖ :=
  (norm_beltramiProjPointwise_eq_min hk w).trans_le (min_le_left _ _)

/-- Idempotence of the Beltrami disk projection for `0 ≤ k`. -/
theorem beltramiProjPointwise_idem {k : ℝ} (hk : 0 ≤ k) (w : ℂ) :
    beltramiProjPointwise k (beltramiProjPointwise k w) = beltramiProjPointwise k w :=
  beltramiProjPointwise_of_norm_le (norm_beltramiProjPointwise_le hk w)

private lemma re_sub_proj_mul_conj_proj_sub_nonneg {k : ℝ} (hk : 0 ≤ k) (w : ℂ) {v : ℂ}
    (hv : ‖v‖ ≤ k) :
    0 ≤ ((w - beltramiProjPointwise k w) * conj (beltramiProjPointwise k w - v)).re := by
  by_cases hw : ‖w‖ ≤ k
  · simp [beltramiProjPointwise_of_norm_le hw]
  · have hlt : k < ‖w‖ := not_le.mp hw; have hwpos : 0 < ‖w‖ := hk.trans_lt hlt
    have hp := beltramiProjPointwise_of_lt_norm hlt
    have hwp : w - beltramiProjPointwise k w = (((1 - k / ‖w‖ : ℝ) : ℂ)) * w := by
      rw [hp, ofReal_sub, ofReal_one]; ring
    rw [hwp, mul_assoc, re_ofReal_mul]
    refine mul_nonneg (sub_nonneg.mpr ((div_le_one hwpos).mpr hlt.le)) ?_
    simp only [map_sub, mul_sub, sub_re, sub_nonneg]
    have hwp_re : (w * conj (beltramiProjPointwise k w)).re = k * ‖w‖ := by
      rw [hp, map_mul, conj_ofReal,
        show w * (((k / ‖w‖ : ℝ) : ℂ) * conj w) = ((k / ‖w‖ : ℝ) : ℂ) * (w * conj w) by ring,
        mul_conj, normSq_eq_norm_sq, re_ofReal_mul, ofReal_re]; field_simp [hwpos.ne']
    rw [hwp_re]; exact (re_le_norm _).trans <| by
      rw [norm_mul, norm_conj, mul_comm]; exact mul_le_mul_of_nonneg_right hv (norm_nonneg w)

/-- Pythagorean variational inequality for projection onto `{v | ‖v‖ ≤ k}` (`0 ≤ k`). -/
theorem norm_sub_beltramiProjPointwise_sq_add_le {k : ℝ} (hk : 0 ≤ k) (w : ℂ) {v : ℂ}
    (hv : ‖v‖ ≤ k) :
    ‖w - beltramiProjPointwise k w‖ ^ 2 + ‖beltramiProjPointwise k w - v‖ ^ 2 ≤ ‖w - v‖ ^ 2 := by
  set p := beltramiProjPointwise k w
  have hexp : ‖w - v‖ ^ 2 = ‖w - p‖ ^ 2 + ‖p - v‖ ^ 2 + 2 * ((w - p) * conj (p - v)).re := by
    rw [norm_sq_eq_re_sq_add_im_sq, norm_sq_eq_re_sq_add_im_sq, norm_sq_eq_re_sq_add_im_sq]
    simp only [mul_re, sub_re, sub_im, conj_re, conj_im]; ring
  linarith [re_sub_proj_mul_conj_proj_sub_nonneg hk w hv]

/-- Nearest-point optimality: for `0 ≤ k` and `‖v‖ ≤ k`, `‖w - P_k w‖ ≤ ‖w - v‖`. -/
theorem norm_sub_beltramiProjPointwise_le {k : ℝ} (hk : 0 ≤ k) (w : ℂ) {v : ℂ} (hv : ‖v‖ ≤ k) :
    ‖w - beltramiProjPointwise k w‖ ≤ ‖w - v‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    linarith [norm_sub_beltramiProjPointwise_sq_add_le hk w hv,
      sq_nonneg ‖beltramiProjPointwise k w - v‖]

/-- Strict uniqueness of the nearest point in the closed disk `‖v‖ ≤ k` (`0 ≤ k`). -/
theorem norm_sub_beltramiProjPointwise_lt {k : ℝ} (hk : 0 ≤ k) (w : ℂ) {v : ℂ} (hv : ‖v‖ ≤ k)
    (hne : v ≠ beltramiProjPointwise k w) : ‖w - beltramiProjPointwise k w‖ < ‖w - v‖ := by
  have hpos : 0 < ‖beltramiProjPointwise k w - v‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    linarith [norm_sub_beltramiProjPointwise_sq_add_le hk w hv]

/-- `1`-Lipschitz nonexpansiveness of the Beltrami disk projection for `0 ≤ k`. -/
theorem norm_beltramiProjPointwise_sub_le {k : ℝ} (hk : 0 ≤ k) (w₁ w₂ : ℂ) :
    ‖beltramiProjPointwise k w₁ - beltramiProjPointwise k w₂‖ ≤ ‖w₁ - w₂‖ := by
  set p₁ := beltramiProjPointwise k w₁; set p₂ := beltramiProjPointwise k w₂
  by_cases h : p₁ = p₂
  · simp [h]
  · have h1 := re_sub_proj_mul_conj_proj_sub_nonneg hk w₁ (norm_beltramiProjPointwise_le hk w₂)
    have h2 := re_sub_proj_mul_conj_proj_sub_nonneg hk w₂ (norm_beltramiProjPointwise_le hk w₁)
    have hid : ((w₁ - w₂) * conj (p₁ - p₂)).re - ‖p₁ - p₂‖ ^ 2 =
        ((w₁ - p₁) * conj (p₁ - p₂)).re + ((w₂ - p₂) * conj (p₂ - p₁)).re := by
      rw [norm_sq_eq_re_sq_add_im_sq]; simp only [mul_re, sub_re, sub_im, conj_re, conj_im]; ring
    have hcs : ((w₁ - w₂) * conj (p₁ - p₂)).re ≤ ‖w₁ - w₂‖ * ‖p₁ - p₂‖ :=
      (re_le_norm _).trans_eq (by rw [norm_mul, norm_conj])
    have hppos : 0 < ‖p₁ - p₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    nlinarith [sq_nonneg ‖p₁ - p₂‖]

/-- Bundled `LipschitzWith 1` nonexpansiveness of `beltramiProjPointwise k` for `0 ≤ k`. -/
theorem lipschitzWith_beltramiProjPointwise {k : ℝ} (hk : 0 ≤ k) :
    LipschitzWith 1 (beltramiProjPointwise k) :=
  LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
    simpa [dist_eq_norm] using norm_beltramiProjPointwise_sub_le hk w₁ w₂

/-- Continuity of `beltramiProjPointwise k` for `0 ≤ k`. -/
theorem continuous_beltramiProjPointwise {k : ℝ} (hk : 0 ≤ k) :
    Continuous (beltramiProjPointwise k) := (lipschitzWith_beltramiProjPointwise hk).continuous

/-- Borel measurability of `beltramiProjPointwise k` for every `k : ℝ`. -/
theorem measurable_beltramiProjPointwise (k : ℝ) : Measurable (beltramiProjPointwise k) := by
  unfold beltramiProjPointwise
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id
    ((Complex.measurable_ofReal.comp (measurable_const.div measurable_norm)).mul measurable_id)

/-- Pointwise disk projection sends a.e. strongly measurable `μ` to `IsGlobalBeltramiCoeff k`. -/
theorem isGlobalBeltramiCoeff_beltramiProj {k : ℝ} {μ : ℂ → ℂ} (hk : IsBeltramiCoeff k)
    (hμ : AEStronglyMeasurable μ volume) : IsGlobalBeltramiCoeff k (beltramiProj k μ) :=
  ⟨hk, (continuous_beltramiProjPointwise hk.nonneg).comp_aestronglyMeasurable hμ,
    Eventually.of_forall fun z ↦ norm_beltramiProjPointwise_le hk.nonneg (μ z)⟩

/-- `L^2(Ω)` nearest-point optimality of `beltramiProj k μ`. -/
theorem integral_norm_sub_beltramiProj_sq_le {Ω : Set ℂ} {k : ℝ} {μ ν : ℂ → ℂ} (hk : 0 ≤ k)
    (hμ : AEStronglyMeasurable μ (volume.restrict Ω))
    (hν : ∀ᵐ z ∂volume.restrict Ω, ‖ν z‖ ≤ k)
    (hint : IntegrableOn (fun z ↦ ‖μ z - ν z‖ ^ 2) Ω volume) :
    ∫ z in Ω, ‖μ z - beltramiProj k μ z‖ ^ 2 ≤ ∫ z in Ω, ‖μ z - ν z‖ ^ 2 := by
  have hmeas :=
    (hμ.sub ((continuous_beltramiProjPointwise hk).comp_aestronglyMeasurable hμ)).norm.pow 2
  have hle : ∀ᵐ z ∂volume.restrict Ω, ‖μ z - beltramiProj k μ z‖ ^ 2 ≤ ‖μ z - ν z‖ ^ 2 :=
    hν.mono fun _ hz ↦
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_sub_beltramiProjPointwise_le hk _ hz)
  exact integral_mono_ae (hint.mono' hmeas (hle.mono fun _ hz ↦ by
    rwa [Real.norm_of_nonneg (sq_nonneg _)])) hint hle

/-- `L^2(Ω)` energy contraction of `beltramiProj k μ`. -/
theorem integral_norm_beltramiProj_sq_le {Ω : Set ℂ} {k : ℝ} {μ : ℂ → ℂ} (hk : 0 ≤ k)
    (hμ : AEStronglyMeasurable μ (volume.restrict Ω))
    (hint : IntegrableOn (fun z ↦ ‖μ z‖ ^ 2) Ω volume) :
    ∫ z in Ω, ‖beltramiProj k μ z‖ ^ 2 ≤ ∫ z in Ω, ‖μ z‖ ^ 2 := by
  have hmeas := ((continuous_beltramiProjPointwise hk).comp_aestronglyMeasurable hμ).norm.pow 2
  have hle : ∀ᵐ z ∂volume.restrict Ω, ‖beltramiProj k μ z‖ ^ 2 ≤ ‖μ z‖ ^ 2 :=
    Eventually.of_forall fun z ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (norm_beltramiProjPointwise_le_norm hk (μ z))
  exact integral_mono_ae (hint.mono' hmeas (hle.mono fun _ hz ↦ by
    rwa [Real.norm_of_nonneg (sq_nonneg _)])) hint hle

end BeltramiDiskProjection

/-! ### 4. Inverse Wirtinger derivatives and Beltrami norm invariance -/

section InverseWirtingerCalculus

/-- Algebraic inverse holomorphic Wirtinger derivative `conj a / (‖a‖^2 - ‖b‖^2)`. -/
noncomputable def inverseWirtingerDeriv (a b : ℂ) : ℂ := conj a / (‖a‖ ^ 2 - ‖b‖ ^ 2)

lemma inverseWirtingerDeriv_def (a b : ℂ) :
    inverseWirtingerDeriv a b = conj a / (‖a‖ ^ 2 - ‖b‖ ^ 2) := rfl

/-- Algebraic inverse antiholomorphic Wirtinger derivative `-b / (‖a‖^2 - ‖b‖^2)`. -/
noncomputable def inverseWirtingerDerivBar (a b : ℂ) : ℂ := -b / (‖a‖ ^ 2 - ‖b‖ ^ 2)

lemma inverseWirtingerDerivBar_def (a b : ℂ) :
    inverseWirtingerDerivBar a b = -b / (‖a‖ ^ 2 - ‖b‖ ^ 2) := rfl

/-- Algebraic inverse Beltrami coefficient `-(b / conj a)`. -/
noncomputable def inverseBeltramiCoeff (a b : ℂ) : ℂ := -(b / conj a)

lemma inverseBeltramiCoeff_def (a b : ℂ) : inverseBeltramiCoeff a b = -(b / conj a) := rfl

/-- The modulus of `inverseBeltramiCoeff a b` equals `‖b / a‖`. -/
@[simp, grind =] theorem norm_inverseBeltramiCoeff_eq (a b : ℂ) :
    ‖inverseBeltramiCoeff a b‖ = ‖b / a‖ := by
  rw [inverseBeltramiCoeff_def, norm_neg, norm_div, norm_conj, norm_div]

/-- Whenever `‖b‖ < ‖a‖`, `‖inverseBeltramiCoeff a b‖` satisfies `IsBeltramiCoeff`. -/
theorem isBeltramiCoeff_norm_inverseBeltramiCoeff {a b : ℂ} (h : ‖b‖ < ‖a‖) :
    IsBeltramiCoeff ‖inverseBeltramiCoeff a b‖ := by
  rw [isBeltramiCoeff_iff, norm_inverseBeltramiCoeff_eq, norm_div]
  exact ⟨div_nonneg (norm_nonneg b) (norm_nonneg a),
    (div_lt_one ((norm_nonneg b).trans_lt h)).mpr h⟩

private lemma wirtinger_inv_system {f g : ℂ → ℂ} {z : ℂ} (hinv : g ∘ f =ᶠ[𝓝 z] id)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g (f z)) :
    let a := planarWirtingerDeriv f z; let b := planarWirtingerDerivBar f z
    let A := planarWirtingerDeriv g (f z); let B := planarWirtingerDerivBar g (f z)
    ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) ≠ 0 ∧ A * ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) = conj a ∧
      B * ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) = -b := by
  dsimp only; set a := planarWirtingerDeriv f z; set b := planarWirtingerDerivBar f z
  set A := planarWirtingerDeriv g (f z); set B := planarWirtingerDerivBar g (f z)
  have h1 : A * a + B * conj b = 1 := by
    have hc := planarWirtingerDeriv_comp hg hf
    rw [hinv.planarWirtingerDeriv, planarWirtingerDeriv_id'] at hc; exact hc.symm
  have h2 : A * b + B * conj a = 0 := by
    have hc := planarWirtingerDerivBar_comp hg hf
    rw [hinv.planarWirtingerDerivBar, planarWirtingerDerivBar_id'] at hc; exact hc.symm
  have haa : a * conj a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by rw [mul_conj, normSq_eq_norm_sq]
  have hbb : b * conj b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by rw [mul_conj, normSq_eq_norm_sq]
  have hA : A * ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) = conj a := by
    rw [ofReal_sub, ← haa, ← hbb]
    calc A * (a * conj a - b * conj b)
        = (A * a + B * conj b) * conj a - (A * b + B * conj a) * conj b := by ring
      _ = conj a := by rw [h1, h2]; ring
  have hB : B * ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) = -b := by
    rw [ofReal_sub, ← haa, ← hbb]
    calc B * (a * conj a - b * conj b)
        = (A * b + B * conj a) * a - (A * a + B * conj b) * b := by ring
      _ = -b := by rw [h1, h2]; ring
  refine ⟨fun h0 ↦ ?_, hA, hB⟩; rw [h0, mul_zero] at hA hB
  have ha0 : a = 0 := by simpa using congrArg conj hA.symm
  rw [ha0, neg_eq_zero.mp hB.symm] at h1; simp at h1

/-- Holomorphic Wirtinger derivative of a local inverse. -/
theorem planarWirtingerDeriv_inv_eq {f g : ℂ → ℂ} {z : ℂ} (hinv : g ∘ f =ᶠ[𝓝 z] id)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g (f z)) :
    planarWirtingerDeriv g (f z) =
      inverseWirtingerDeriv (planarWirtingerDeriv f z) (planarWirtingerDerivBar f z) := by
  obtain ⟨hJ, hA, _⟩ := wirtinger_inv_system hinv hf hg; rw [inverseWirtingerDeriv_def]
  exact eq_div_of_mul_eq (by simpa [ofReal_sub, ofReal_pow] using hJ)
    (by simpa [ofReal_sub, ofReal_pow] using hA)

/-- Antiholomorphic Wirtinger derivative of a local inverse. -/
theorem planarWirtingerDerivBar_inv_eq {f g : ℂ → ℂ} {z : ℂ} (hinv : g ∘ f =ᶠ[𝓝 z] id)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g (f z)) :
    planarWirtingerDerivBar g (f z) =
      inverseWirtingerDerivBar (planarWirtingerDeriv f z) (planarWirtingerDerivBar f z) := by
  obtain ⟨hJ, _, hB⟩ := wirtinger_inv_system hinv hf hg; rw [inverseWirtingerDerivBar_def]
  exact eq_div_of_mul_eq (by simpa [ofReal_sub, ofReal_pow] using hJ)
    (by simpa [ofReal_sub, ofReal_pow] using hB)

/-- Multiplicative inverse law `complexJacobian f z * complexJacobian g (f z) = 1`. -/
theorem complexJacobian_mul_inv_eq_one {f g : ℂ → ℂ} {z : ℂ} (hinv : g ∘ f =ᶠ[𝓝 z] id)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g (f z)) :
    complexJacobian f z * complexJacobian g (f z) = 1 := by
  obtain ⟨hJ, _, _⟩ := wirtinger_inv_system hinv hf hg
  have hJr : complexJacobian f z ≠ 0 :=
    fun h0 ↦ hJ (by rw [complexJacobian_apply] at h0; exact_mod_cast h0)
  have hcast : ((‖planarWirtingerDeriv f z‖ : ℂ) ^ 2 -
      (‖planarWirtingerDerivBar f z‖ : ℂ) ^ 2) = (complexJacobian f z : ℂ) := by
    rw [complexJacobian_apply]; push_cast; rfl
  rw [complexJacobian_apply (f := g), planarWirtingerDeriv_inv_eq hinv hf hg,
    planarWirtingerDerivBar_inv_eq hinv hf hg, inverseWirtingerDeriv_def,
    inverseWirtingerDerivBar_def, hcast, norm_div, norm_div, norm_conj, norm_neg,
    norm_real, Real.norm_eq_abs, div_pow, div_pow, sq_abs, ← sub_div, ← complexJacobian_apply]
  field_simp [hJr]

/-- Exact Beltrami coefficient of a local inverse (guarded by `∂_z f(z) ≠ 0`). -/
theorem beltramiCoeff_inv_eq {f g : ℂ → ℂ} {z : ℂ} (hinv : g ∘ f =ᶠ[𝓝 z] id)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g (f z))
    (hdz : planarWirtingerDeriv f z ≠ 0) :
    planarWirtingerDeriv g (f z) ≠ 0 ∧
      beltramiCoeff g (f z) =
        inverseBeltramiCoeff (planarWirtingerDeriv f z) (planarWirtingerDerivBar f z) := by
  obtain ⟨hJ, _, _⟩ := wirtinger_inv_system hinv hf hg
  have hJ' : ((‖planarWirtingerDeriv f z‖ : ℂ) ^ 2 -
      (‖planarWirtingerDerivBar f z‖ : ℂ) ^ 2) ≠ 0 := by simpa [ofReal_sub, ofReal_pow] using hJ
  have hdz_g : planarWirtingerDeriv g (f z) ≠ 0 := by
    rw [planarWirtingerDeriv_inv_eq hinv hf hg, inverseWirtingerDeriv_def]
    exact div_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hdz) hJ'
  refine ⟨hdz_g, ?_⟩
  rw [beltramiCoeff_apply, planarWirtingerDeriv_inv_eq hinv hf hg,
    planarWirtingerDerivBar_inv_eq hinv hf hg, inverseWirtingerDeriv_def,
    inverseWirtingerDerivBar_def, inverseBeltramiCoeff_def,
    div_div_div_cancel_right₀ hJ', neg_div]

/-- Beltrami modulus invariance under local inversion (guarded by `∂_z f(z) ≠ 0`). -/
theorem norm_beltramiCoeff_inv_eq {f g : ℂ → ℂ} {z : ℂ} (hinv : g ∘ f =ᶠ[𝓝 z] id)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g (f z))
    (hdz : planarWirtingerDeriv f z ≠ 0) :
    planarWirtingerDeriv g (f z) ≠ 0 ∧ ‖beltramiCoeff g (f z)‖ = ‖beltramiCoeff f z‖ := by
  obtain ⟨hdz_g, hμ⟩ := beltramiCoeff_inv_eq hinv hf hg hdz
  exact ⟨hdz_g, by rw [hμ, norm_inverseBeltramiCoeff_eq, beltramiCoeff_apply]⟩

/-- Orientation-preserving maximal dilatation invariance under local inversion (`J_f(z) > 0`). -/
theorem maximalDilatation_beltramiCoeff_inv_eq {f g : ℂ → ℂ} {z : ℂ}
    (hinv : g ∘ f =ᶠ[𝓝 z] id) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g (f z))
    (hJ : 0 < complexJacobian f z) :
    0 < complexJacobian g (f z) ∧ ‖beltramiCoeff g (f z)‖ < 1 ∧
      maximalDilatation ‖beltramiCoeff g (f z)‖ = maximalDilatation ‖beltramiCoeff f z‖ := by
  have hJg : 0 < complexJacobian g (f z) := by
    have hmul := complexJacobian_mul_inv_eq_one hinv hf hg
    exact pos_of_mul_pos_right (by linarith) hJ.le
  have hlt : ‖planarWirtingerDerivBar f z‖ < ‖planarWirtingerDeriv f z‖ := by
    rw [complexJacobian_apply] at hJ
    nlinarith [norm_nonneg (planarWirtingerDeriv f z), norm_nonneg (planarWirtingerDerivBar f z)]
  have hdz : planarWirtingerDeriv f z ≠ 0 :=
    norm_pos_iff.mp ((norm_nonneg (planarWirtingerDerivBar f z)).trans_lt hlt)
  have hnorm_eq := (norm_beltramiCoeff_inv_eq hinv hf hg hdz).2
  have hμ_lt : ‖beltramiCoeff g (f z)‖ < 1 := by
    rw [hnorm_eq, beltramiCoeff_apply, norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hdz)).mpr hlt
  exact ⟨hJg, hμ_lt, by rw [hnorm_eq]⟩

/-- Real differentiability of `(affineBeltramiHomeomorph c hc).symm` everywhere on `ℂ`. -/
theorem differentiable_affineBeltramiHomeomorph_symm (c : ℂ) (hc : ‖c‖ < 1) :
    Differentiable ℝ (affineBeltramiHomeomorph c hc).symm := by
  rw [show ⇑(affineBeltramiHomeomorph c hc).symm = fun w : ℂ ↦
      (1 - ‖c‖ ^ 2)⁻¹ • ((1 + c) * w - c * conj ((1 + c) * w)) from
    funext (affineBeltramiHomeomorph_symm_apply c hc)]
  have h1 : Differentiable ℝ (fun w : ℂ ↦ (1 + c) * w) :=
    ((differentiable_const (1 + c)).mul (differentiable_id (𝕜 := ℂ))).restrictScalars ℝ
  have h2 : Differentiable ℝ (fun w : ℂ ↦ c * conj ((1 + c) * w)) :=
    ((differentiable_const c).mul (differentiable_id (𝕜 := ℂ))).restrictScalars ℝ |>.comp
      (conjCLE.toContinuousLinearMap.differentiable.comp h1)
  exact (h1.sub h2).const_smul (1 - ‖c‖ ^ 2)⁻¹

/-- Beltrami coefficient of `affineBeltramiHomeomorph c hc` equals `c` everywhere on `ℂ`. -/
theorem beltramiCoeff_affineBeltramiHomeomorph {c : ℂ} (hc : ‖c‖ < 1) (z : ℂ) :
    beltramiCoeff (affineBeltramiHomeomorph c hc) z = c := by
  have hcoe : ⇑(affineBeltramiHomeomorph c hc) = affineBeltramiMap c :=
    funext (affineBeltramiHomeomorph_apply c hc)
  have h1c : 1 + c ≠ 0 := fun h ↦ by simp [eq_neg_of_add_eq_zero_right h] at hc
  rw [beltramiCoeff_apply, hcoe, planarWirtingerDerivBar_affineBeltramiMap,
    planarWirtingerDeriv_affineBeltramiMap]; field_simp [h1c]

private lemma affineBeltrami_symm_setup {c : ℂ} (hc : ‖c‖ < 1) (w : ℂ) :
    1 + c ≠ 0 ∧ conj (1 + c) ≠ 0 ∧ ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 ∧
      ((‖(1 + c)⁻¹‖ : ℂ) ^ 2 - (‖c / (1 + c)‖ : ℂ) ^ 2) =
        ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) / ((1 + c) * conj (1 + c)) ∧
      planarWirtingerDeriv (affineBeltramiHomeomorph c hc).symm w =
        inverseWirtingerDeriv (1 + c)⁻¹ (c / (1 + c)) ∧
      planarWirtingerDerivBar (affineBeltramiHomeomorph c hc).symm w =
        inverseWirtingerDerivBar (1 + c)⁻¹ (c / (1 + c)) := by
  have h1c : 1 + c ≠ 0 := fun h ↦ by simp [eq_neg_of_add_eq_zero_right h] at hc
  have h1c_conj : conj (1 + c) ≠ 0 := fun h0 ↦ h1c (by simpa using congrArg conj h0)
  have hden : ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (one_sub_norm_sq_pos hc).ne'
  have hreal : ‖(1 + c)⁻¹‖ ^ 2 - ‖c / (1 + c)‖ ^ 2 = (1 - ‖c‖ ^ 2) / ‖1 + c‖ ^ 2 := by
    rw [norm_inv, norm_div, inv_pow, div_pow]; ring
  let h := affineBeltramiHomeomorph c hc
  have hcoe : (h : ℂ → ℂ) = affineBeltramiMap c := funext (affineBeltramiHomeomorph_apply c hc)
  have hinv : (h.symm : ℂ → ℂ) ∘ (h : ℂ → ℂ) =ᶠ[𝓝 (h.symm w)] id :=
    Eventually.of_forall h.symm_apply_apply
  have hf := hcoe ▸ (differentiable_affineBeltramiMap c) (h.symm w)
  have hg := differentiable_affineBeltramiHomeomorph_symm c hc (h (h.symm w))
  refine ⟨h1c, h1c_conj, hden, ?_, ?_, ?_⟩
  · rw [show ((‖(1 + c)⁻¹‖ : ℂ) ^ 2 - (‖c / (1 + c)‖ : ℂ) ^ 2) =
      ((‖(1 + c)⁻¹‖ ^ 2 - ‖c / (1 + c)‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      hreal, ofReal_div, mul_conj, normSq_eq_norm_sq, ofReal_pow]
  · simpa [h.apply_symm_apply w, hcoe, planarWirtingerDeriv_affineBeltramiMap,
      planarWirtingerDerivBar_affineBeltramiMap] using planarWirtingerDeriv_inv_eq hinv hf hg
  · simpa [h.apply_symm_apply w, hcoe, planarWirtingerDeriv_affineBeltramiMap,
      planarWirtingerDerivBar_affineBeltramiMap] using planarWirtingerDerivBar_inv_eq hinv hf hg

/-- Holomorphic Wirtinger derivative of `(affineBeltramiHomeomorph c hc).symm` at `w ∈ ℂ`. -/
theorem planarWirtingerDeriv_affineBeltramiHomeomorph_symm {c : ℂ} (hc : ‖c‖ < 1) (w : ℂ) :
    planarWirtingerDeriv (affineBeltramiHomeomorph c hc).symm w =
      (1 + c) / ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨h1c, h1c_conj, hden, hsimp, heq, _⟩ := affineBeltrami_symm_setup hc w
  rw [heq, inverseWirtingerDeriv_def, map_inv₀, hsimp]; field_simp [h1c, h1c_conj, hden]

/-- Antiholomorphic Wirtinger derivative of `(affineBeltramiHomeomorph c hc).symm`. -/
theorem planarWirtingerDerivBar_affineBeltramiHomeomorph_symm {c : ℂ} (hc : ‖c‖ < 1) (w : ℂ) :
    planarWirtingerDerivBar (affineBeltramiHomeomorph c hc).symm w =
      -(c * conj (1 + c)) / ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨h1c, h1c_conj, hden, hsimp, _, heq⟩ := affineBeltrami_symm_setup hc w
  rw [heq, inverseWirtingerDerivBar_def, hsimp]; field_simp [h1c, h1c_conj, hden]

/-- Beltrami coefficient of `(affineBeltramiHomeomorph c hc).symm` at `w ∈ ℂ`. -/
theorem beltramiCoeff_affineBeltramiHomeomorph_symm {c : ℂ} (hc : ‖c‖ < 1) (w : ℂ) :
    beltramiCoeff (affineBeltramiHomeomorph c hc).symm w = -(c * conj (1 + c) / (1 + c)) := by
  have hden : ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (one_sub_norm_sq_pos hc).ne'
  rw [beltramiCoeff_apply, planarWirtingerDerivBar_affineBeltramiHomeomorph_symm hc w,
    planarWirtingerDeriv_affineBeltramiHomeomorph_symm hc w, div_div_div_cancel_right₀ hden,
    neg_div]

/-- Exact modulus `‖beltramiCoeff (affineBeltramiHomeomorph c hc).symm w‖ = ‖c‖`. -/
theorem norm_beltramiCoeff_affineBeltramiHomeomorph_symm {c : ℂ} (hc : ‖c‖ < 1) (w : ℂ) :
    ‖beltramiCoeff (affineBeltramiHomeomorph c hc).symm w‖ = ‖c‖ := by
  have h1c : ‖1 + c‖ ≠ 0 :=
    norm_ne_zero_iff.mpr fun h ↦ by simp [eq_neg_of_add_eq_zero_right h] at hc
  rw [beltramiCoeff_affineBeltramiHomeomorph_symm hc w, norm_neg, norm_div, norm_mul, norm_conj,
    mul_div_cancel_right₀ _ h1c]

end InverseWirtingerCalculus

/-! ### 5. Positive and negative non-vacuity witnesses -/

section Witnesses

/-- Positive witness: `beltramiDilatationMatrix (1 / 2)` is positive definite. -/
theorem beltramiDilatationMatrix_half_posDef : (beltramiDilatationMatrix (1 / 2 : ℂ)).PosDef :=
  beltramiDilatationMatrix_posDef (by norm_num)

/-- Negative witness: `beltramiDilatationMatrix 2` is not positive definite. -/
theorem not_beltramiDilatationMatrix_two_posDef : ¬ (beltramiDilatationMatrix (2 : ℂ)).PosDef := by
  intro hpos; have h00 : 0 < beltramiDilatationMatrix (2 : ℂ) 0 0 := hpos.diag_pos
  rw [beltramiDilatationMatrix_apply_00] at h00; norm_num at h00

/-- Positive witness: `affineBeltramiMap (1 / 2)` has zero free-boundary LSQC density. -/
theorem lsqcFreeDensity_affineBeltramiMap_half (z : ℂ) :
    lsqcFreeDensity (fun _ ↦ (1 / 2 : ℂ)) (affineBeltramiMap (1 / 2 : ℂ)) z = 0 :=
  lsqcFreeDensity_affineBeltramiMap (by norm_num) z

/-- Positive witness: `affineBeltramiMap (1 / 2)` has zero free-boundary LSQC energy. -/
theorem lsqcFreeEnergy_affineBeltramiMap_half (Ω : Set ℂ) :
    lsqcFreeEnergy Ω (fun _ ↦ (1 / 2 : ℂ)) (affineBeltramiMap (1 / 2 : ℂ)) = 0 :=
  lsqcFreeEnergy_affineBeltramiMap Ω (by norm_num)

/-- Positive witness: the inverse of `affineBeltramiHomeomorph (1 / 2)` has norm `1 / 2`. -/
theorem norm_beltramiCoeff_affineBeltramiHomeomorph_half_symm (w : ℂ) :
    ‖beltramiCoeff (affineBeltramiHomeomorph (1 / 2 : ℂ) (by norm_num)).symm w‖ = 1 / 2 := by
  rw [norm_beltramiCoeff_affineBeltramiHomeomorph_symm]; norm_num

/-- Negative witness: complex conjugation has free-boundary LSQC density `2` at `μ = 0`. -/
theorem lsqcFreeDensity_zero_conj (z : ℂ) :
    lsqcFreeDensity (fun _ ↦ 0) (starRingEnd ℂ) z = 2 := by
  rw [lsqcFreeDensity_eq (by norm_num : ‖(0 : ℂ)‖ ≠ 1), planarWirtingerDerivBar_conj,
    planarWirtingerDeriv_conj]; norm_num

/-- Negative witness: complex conjugation has nonzero free-boundary LSQC density at `μ = 0`. -/
theorem lsqcFreeDensity_zero_conj_ne_zero (z : ℂ) :
    lsqcFreeDensity (fun _ ↦ 0) (starRingEnd ℂ) z ≠ 0 := by
  rw [lsqcFreeDensity_zero_conj]; norm_num

/-- Active witness: `beltramiProjPointwise (1 / 2) 2 = 1 / 2`. -/
theorem beltramiProjPointwise_half_two :
    beltramiProjPointwise (1 / 2 : ℝ) (2 : ℂ) = (1 / 2 : ℂ) := by
  rw [beltramiProjPointwise_of_lt_norm (by norm_num : (1 / 2 : ℝ) < ‖(2 : ℂ)‖)]; norm_num

/-- Negative witness: `beltramiProjPointwise (1 / 2)` strictly moves `2`. -/
theorem beltramiProjPointwise_half_two_ne :
    beltramiProjPointwise (1 / 2 : ℝ) (2 : ℂ) ≠ (2 : ℂ) := by
  rw [beltramiProjPointwise_half_two]; norm_num

end Witnesses

end Complex
