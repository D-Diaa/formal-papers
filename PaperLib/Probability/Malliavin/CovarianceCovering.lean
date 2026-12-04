module

public import PaperLib.Probability.Malliavin.DensityRegularity.CameronMartin
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.PosDef

/-!
# Hilbert-Space Malliavin Covariance Matrices, Ellipticity, and Covering Vector Fields

This module develops abstract Hilbert-space Malliavin covariance (Gram) matrices, uniformly
elliptic covariance matrices with sharp inverse and Frobenius-norm perturbation bounds, canonical
minimum-norm covering vector fields in Hilbert spaces and Bochner $L^2(\Omega; H)$ spaces, the
Cameron–Martin Hilbert space $L^2([0, T]; \mathbb{R}^d)$, and concrete finite-dimensional
witnesses.

## Main declarations

- `ProbabilityTheory.malliavinCovMatrix`, `ProbabilityTheory.posSemidef_malliavinCovMatrix`,
  `ProbabilityTheory.posDef_malliavinCovMatrix_iff_linearIndependent`,
  `ProbabilityTheory.malliavinCovMatrix_coordPartial_eq_malliavinMatrix`: abstract Hilbert-space
  Malliavin covariance (Gram) matrix, symmetry, positive semidefiniteness, linear-independence
  characterization of positive definiteness, and bridge to finite-dimensional coordinate partial
  derivatives.
- `ProbabilityTheory.IsUniformlyEllipticCov`,
  `ProbabilityTheory.IsUniformlyEllipticCov.norm_inv_mulVec_le`,
  `ProbabilityTheory.IsUniformlyEllipticCov.inv_diag_le`,
  `ProbabilityTheory.IsUniformlyEllipticCov.frobenius_norm_inv_mul_le`,
  `ProbabilityTheory.IsUniformlyEllipticCov.frobenius_norm_mul_inv_le`,
  `ProbabilityTheory.IsUniformlyEllipticCov.frobenius_norm_inv_le`,
  `ProbabilityTheory.IsUniformlyEllipticCov.frobenius_norm_inv_sub_inv_le`: uniformly elliptic
  symmetric covariance matrices and sharp inverse, diagonal, and Frobenius-norm bounds.
- `ProbabilityTheory.IsCoveringField`, `ProbabilityTheory.coveringVectorField`,
  `ProbabilityTheory.isCoveringField_coveringVectorField`,
  `ProbabilityTheory.norm_sq_eq_coveringVectorField_add_sub`,
  `ProbabilityTheory.integral_norm_sq_eq_coveringVectorField_add_sub`,
  `ProbabilityTheory.ae_eq_coveringVectorField_of_integral_norm_sq_le`,
  `ProbabilityTheory.cameronMartinL2`: covering vector fields, Pythagorean variational
  decomposition, almost-sure $L^2$-norm minimality and uniqueness, and the Cameron–Martin
  Hilbert space $L^2([0, T]; \mathbb{R}^d)$.
- `ProbabilityTheory.exists_nonorthogonal_uniformlyElliptic_coveringVectorField_fin_two`,
  `ProbabilityTheory.exists_nonorthogonal_coveringVectorField_strict_min_fin_three`,
  `ProbabilityTheory.exists_nonunique_coveringField_fin_one`: non-orthogonal positive witnesses
  and non-uniqueness sharpness counterexample.
-/

public section

noncomputable section

open MeasureTheory Matrix
open scoped InnerProductSpace

namespace ProbabilityTheory

section MalliavinCovMatrix

/-- Abstract Hilbert-space Malliavin covariance (Gram) matrix
$\Gamma_{DF} \in \mathrm{M}_\iota(\mathbb{R})$ of an indexed family $DF : \iota \to H$, with
entries $(\Gamma_{DF})_{j, k} = \langle DF_j, DF_k \rangle_H$. -/
def malliavinCovMatrix {H ι : Type*} [Inner ℝ H] (DF : ι → H) : Matrix ι ι ℝ :=
  Matrix.of fun j k ↦ ⟪DF j, DF k⟫_ℝ

/-- Definitional expansion of `malliavinCovMatrix`. -/
lemma malliavinCovMatrix_def {H ι : Type*} [Inner ℝ H] (DF : ι → H) :
    malliavinCovMatrix DF = Matrix.of fun j k ↦ ⟪DF j, DF k⟫_ℝ := by rfl

/-- Entrywise evaluation of `malliavinCovMatrix`. -/
@[simp, grind =] lemma malliavinCovMatrix_apply {H ι : Type*} [Inner ℝ H]
    (DF : ι → H) (j k : ι) : malliavinCovMatrix DF j k = ⟪DF j, DF k⟫_ℝ := by rfl

private lemma malliavinCovMatrix_eq_gram {H ι : Type*} [Inner ℝ H] (DF : ι → H) :
    malliavinCovMatrix DF = Matrix.gram ℝ DF := rfl

/-- Symmetry $\Gamma_{DF}^{\mathsf{T}} = \Gamma_{DF}$ of `ProbabilityTheory.malliavinCovMatrix`.
-/
@[simp] theorem transpose_malliavinCovMatrix {H ι : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (DF : ι → H) :
    (malliavinCovMatrix DF)ᵀ = malliavinCovMatrix DF := by
  ext j k
  simp only [Matrix.transpose_apply, malliavinCovMatrix_apply, real_inner_comm]

/-- `ProbabilityTheory.malliavinCovMatrix` is symmetric (`Matrix.IsSymm`). -/
theorem isSymm_malliavinCovMatrix {H ι : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (DF : ι → H) : (malliavinCovMatrix DF).IsSymm :=
  transpose_malliavinCovMatrix DF

/-- `ProbabilityTheory.malliavinCovMatrix` is Hermitian (`Matrix.IsHermitian`). -/
theorem isHermitian_malliavinCovMatrix {H ι : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (DF : ι → H) : (malliavinCovMatrix DF).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_malliavinCovMatrix DF)

/-- Quadratic form identity
$\xi^{\star} \cdot \Gamma_{DF} \xi = \|\sum_{j \in \iota} \xi_j\,DF_j\|_H^2$. -/
theorem star_dotProduct_malliavinCovMatrix_mulVec {H ι : Type*} [Fintype ι]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (DF : ι → H) (ξ : ι → ℝ) :
    star ξ ⬝ᵥ (malliavinCovMatrix DF *ᵥ ξ) = ‖∑ j : ι, ξ j • DF j‖ ^ 2 := by
  rw [malliavinCovMatrix_eq_gram, Matrix.star_dotProduct_gram_mulVec, real_inner_self_eq_norm_sq]

/-- Quadratic form identity
$\xi \cdot \Gamma_{DF} \xi = \|\sum_{j \in \iota} \xi_j\,DF_j\|_H^2$. -/
theorem dotProduct_malliavinCovMatrix_mulVec {H ι : Type*} [Fintype ι]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (DF : ι → H) (ξ : ι → ℝ) :
    ξ ⬝ᵥ (malliavinCovMatrix DF *ᵥ ξ) = ‖∑ j : ι, ξ j • DF j‖ ^ 2 := by
  simpa only [star_trivial] using star_dotProduct_malliavinCovMatrix_mulVec DF ξ

/-- Positive semidefiniteness of `ProbabilityTheory.malliavinCovMatrix`. -/
theorem posSemidef_malliavinCovMatrix {H ι : Type*} [Finite ι] [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (DF : ι → H) : (malliavinCovMatrix DF).PosSemidef := by
  rw [malliavinCovMatrix_eq_gram]
  exact Matrix.posSemidef_gram ℝ DF

/-- Determinant nonnegativity $0 \le \det \Gamma_{DF}$ of
`ProbabilityTheory.malliavinCovMatrix`. -/
theorem det_malliavinCovMatrix_nonneg {H ι : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (DF : ι → H) :
    0 ≤ (malliavinCovMatrix DF).det :=
  (posSemidef_malliavinCovMatrix DF).det_nonneg

/-- Positive definiteness characterization: $\Gamma_{DF}$ is positive definite if and only if
$DF : \iota \to H$ is linearly independent over $\mathbb{R}$. -/
theorem posDef_malliavinCovMatrix_iff_linearIndependent {H ι : Type*} [Finite ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (DF : ι → H) :
    (malliavinCovMatrix DF).PosDef ↔ LinearIndependent ℝ DF := by
  rw [malliavinCovMatrix_eq_gram]
  exact Matrix.posDef_gram_iff_linearIndependent

/-- Bridge identifying the Hilbert-space Malliavin covariance matrix of coordinate partial
derivatives in $\ell^2(\iota')$ with `ProbabilityTheory.malliavinMatrix`. -/
theorem malliavinCovMatrix_coordPartial_eq_malliavinMatrix {ι' ι : Type*}
    [Fintype ι'] [DecidableEq ι'] (F : (ι' → ℝ) → ι → ℝ) (x : ι' → ℝ) :
    malliavinCovMatrix
        (fun j ↦ WithLp.toLp 2 fun i : ι' ↦ coordPartial i (fun y ↦ F y j) x) =
      malliavinMatrix F x := by
  ext j k
  simp [malliavinCovMatrix_apply, malliavinMatrix_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, mul_comm]

end MalliavinCovMatrix

section UniformEllipticity

/-- Uniform ellipticity predicate for a real covariance matrix $A \in \mathrm{M}_\iota(\mathbb{R})$
with ellipticity constant $c > 0$: $A$ is symmetric and $\xi^{\mathsf{T}} A \xi \ge c\,\|\xi\|_2^2$
for all $\xi \in \mathbb{R}^\iota$. -/
def IsUniformlyEllipticCov {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (c : ℝ) : Prop :=
  0 < c ∧ A.IsSymm ∧ ∀ ξ : ι → ℝ, c * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A *ᵥ ξ)

/-- Definitional expansion of `IsUniformlyEllipticCov A c`. -/
lemma isUniformlyEllipticCov_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (c : ℝ) :
    IsUniformlyEllipticCov A c =
      (0 < c ∧ A.IsSymm ∧ ∀ ξ : ι → ℝ, c * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A *ᵥ ξ)) := by rfl

/-- Characterization of `IsUniformlyEllipticCov`. -/
@[simp, grind =] lemma isUniformlyEllipticCov_iff {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (c : ℝ) :
    IsUniformlyEllipticCov A c ↔
      0 < c ∧ A.IsSymm ∧ ∀ ξ : ι → ℝ, c * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A *ᵥ ξ) := Iff.rfl

/-- Strict positivity $0 < c$ of the ellipticity constant. -/
theorem IsUniformlyEllipticCov.pos {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {c : ℝ}
    (hA : IsUniformlyEllipticCov A c) : 0 < c := hA.1

/-- Symmetry $A^{\mathsf{T}} = A$ of a uniformly elliptic covariance matrix. -/
theorem IsUniformlyEllipticCov.isSymm {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {c : ℝ}
    (hA : IsUniformlyEllipticCov A c) : A.IsSymm := hA.2.1

/-- Quadratic form lower bound $c\,(\xi \cdot \xi) \le \xi \cdot A\xi$. -/
theorem IsUniformlyEllipticCov.elliptic {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {c : ℝ}
    (hA : IsUniformlyEllipticCov A c) (ξ : ι → ℝ) : c * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A *ᵥ ξ) := hA.2.2 ξ

private lemma dotProduct_self_eq_norm_sq_toLp {ι : Type*} [Fintype ι] (ξ : ι → ℝ) :
    ξ ⬝ᵥ ξ = ‖WithLp.toLp 2 ξ‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

private lemma dotProduct_eq_inner_toLp {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    u ⬝ᵥ v = ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- A uniformly elliptic covariance matrix is positive definite. -/
theorem IsUniformlyEllipticCov.posDef {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {c : ℝ}
    (hA : IsUniformlyEllipticCov A c) : A.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hA.isSymm) fun ξ hξ ↦ ?_
  have hlp : WithLp.toLp 2 ξ ≠ 0 := by
    intro hzero
    exact hξ (funext fun i ↦ congrArg (fun z : EuclideanSpace ℝ ι ↦ z i) hzero)
  have hsq : 0 < ξ ⬝ᵥ ξ := by
    rw [dotProduct_self_eq_norm_sq_toLp]
    exact sq_pos_of_pos (norm_pos_iff.mpr hlp)
  rw [star_trivial]
  exact (mul_pos hA.pos hsq).trans_le (hA.elliptic ξ)

/-- A uniformly elliptic covariance matrix is a unit in the matrix ring. -/
theorem IsUniformlyEllipticCov.isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {c : ℝ} (hA : IsUniformlyEllipticCov A c) : IsUnit A :=
  hA.posDef.isUnit

/-- The determinant of a uniformly elliptic covariance matrix is a unit. -/
theorem IsUniformlyEllipticCov.isUnit_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {c : ℝ} (hA : IsUniformlyEllipticCov A c) : IsUnit A.det :=
  (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit

/-- The determinant of a uniformly elliptic covariance matrix is strictly positive. -/
theorem IsUniformlyEllipticCov.det_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {c : ℝ} (hA : IsUniformlyEllipticCov A c) : 0 < A.det :=
  hA.posDef.det_pos

/-- The inverse of a uniformly elliptic covariance matrix is positive definite. -/
theorem IsUniformlyEllipticCov.posDef_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {c : ℝ} (hA : IsUniformlyEllipticCov A c) : A⁻¹.PosDef :=
  hA.posDef.inv

/-- The inverse of a uniformly elliptic covariance matrix is symmetric. -/
theorem IsUniformlyEllipticCov.isSymm_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {c : ℝ} (hA : IsUniformlyEllipticCov A c) : A⁻¹.IsSymm := by
  change A⁻¹ᵀ = A⁻¹
  rw [Matrix.transpose_nonsing_inv, hA.isSymm.eq]

/-- Right inverse identity $A A^{-1} = I$ for a uniformly elliptic covariance matrix. -/
theorem IsUniformlyEllipticCov.mul_inv_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {c : ℝ} (hA : IsUniformlyEllipticCov A c) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A hA.isUnit_det

/-- Left inverse identity $A^{-1} A = I$ for a uniformly elliptic covariance matrix. -/
theorem IsUniformlyEllipticCov.inv_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {c : ℝ} (hA : IsUniformlyEllipticCov A c) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A hA.isUnit_det

/-- Sharp Euclidean operator-norm bound $\|A^{-1} v\|_2 \le c^{-1} \|v\|_2$ for a uniformly
elliptic covariance matrix. -/
theorem IsUniformlyEllipticCov.norm_inv_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {c : ℝ} (hA : IsUniformlyEllipticCov A c) (v : ι → ℝ) :
    ‖WithLp.toLp 2 (A⁻¹ *ᵥ v)‖ ≤ c⁻¹ * ‖WithLp.toLp 2 v‖ := by
  set ξ : ι → ℝ := A⁻¹ *ᵥ v
  have hAξ : A *ᵥ ξ = v := by
    dsimp only [ξ]
    rw [Matrix.mulVec_mulVec, hA.mul_inv_self, Matrix.one_mulVec]
  have h1 : c * ‖WithLp.toLp 2 ξ‖ ^ 2 ≤ ‖WithLp.toLp 2 ξ‖ * ‖WithLp.toLp 2 v‖ := by
    calc c * ‖WithLp.toLp 2 ξ‖ ^ 2
        = c * (ξ ⬝ᵥ ξ) := by rw [dotProduct_self_eq_norm_sq_toLp]
      _ ≤ ξ ⬝ᵥ (A *ᵥ ξ) := hA.elliptic ξ
      _ = ξ ⬝ᵥ v := by rw [hAξ]
      _ = ⟪WithLp.toLp 2 ξ, WithLp.toLp 2 v⟫_ℝ := dotProduct_eq_inner_toLp ξ v
      _ ≤ ‖WithLp.toLp 2 ξ‖ * ‖WithLp.toLp 2 v‖ := real_inner_le_norm _ _
  by_cases hzero : ‖WithLp.toLp 2 ξ‖ = 0
  · rw [hzero]
    exact mul_nonneg (inv_nonneg.mpr hA.pos.le) (norm_nonneg _)
  · have hpos : 0 < ‖WithLp.toLp 2 ξ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    have h2 : c * ‖WithLp.toLp 2 ξ‖ ≤ ‖WithLp.toLp 2 v‖ := by
      have h1' : ‖WithLp.toLp 2 ξ‖ * (c * ‖WithLp.toLp 2 ξ‖) ≤
          ‖WithLp.toLp 2 ξ‖ * ‖WithLp.toLp 2 v‖ := by linarith [h1]
      exact le_of_mul_le_mul_left h1' hpos
    calc ‖WithLp.toLp 2 ξ‖
        = c⁻¹ * (c * ‖WithLp.toLp 2 ξ‖) := by rw [inv_mul_cancel_left₀ hA.pos.ne']
      _ ≤ c⁻¹ * ‖WithLp.toLp 2 v‖ := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hA.pos.le)

/-- Strict positivity $0 < (A^{-1})_{j, j}$ of the diagonal entries of the inverse of a
uniformly elliptic covariance matrix. -/
theorem IsUniformlyEllipticCov.inv_diag_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {c : ℝ} (hA : IsUniformlyEllipticCov A c) (j : ι) : 0 < A⁻¹ j j :=
  hA.posDef_inv.diag_pos

/-- Sharp diagonal upper bound $(A^{-1})_{j, j} \le c^{-1}$ for a uniformly elliptic covariance
matrix. -/
theorem IsUniformlyEllipticCov.inv_diag_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {c : ℝ} (hA : IsUniformlyEllipticCov A c) (j : ι) : A⁻¹ j j ≤ c⁻¹ := by
  let e : ι → ℝ := Pi.single j 1
  have hcol : (A⁻¹ *ᵥ e) j = A⁻¹ j j := by
    simp [Matrix.mulVec, dotProduct, e, Pi.single_apply]
  have he_norm : ‖WithLp.toLp 2 e‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e, Pi.single_apply]
  have hle := hA.norm_inv_mulVec_le e
  rw [he_norm, mul_one] at hle
  have hpt : |(A⁻¹ *ᵥ e) j| ≤ ‖WithLp.toLp 2 (A⁻¹ *ᵥ e)‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 (A⁻¹ *ᵥ e)) j
  rw [hcol] at hpt
  exact (le_abs_self (A⁻¹ j j)).trans (hpt.trans hle)

section FrobeniusBounds

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_eq_sum_col {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) : ‖M‖ ^ 2 = ∑ k : κ, ‖WithLp.toLp 2 (fun i : ι ↦ M i k)‖ ^ 2 := by
  have hnn : 0 ≤ ∑ i : ι, ∑ k : κ, ‖M i k‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [Matrix.frobenius_norm_def, ← Real.rpow_two, ← Real.rpow_mul hnn]
  simp only [one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one, Real.rpow_two]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]

/-- Sharp left-multiplication Frobenius-norm bound $\|A^{-1} M\|_F \le c^{-1} \|M\|_F$ for a
uniformly elliptic covariance matrix. -/
theorem IsUniformlyEllipticCov.frobenius_norm_inv_mul_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {A : Matrix ι ι ℝ} {c : ℝ} (hA : IsUniformlyEllipticCov A c)
    (M : Matrix ι κ ℝ) : ‖A⁻¹ * M‖ ≤ c⁻¹ * ‖M‖ := by
  have hc_nonneg : 0 ≤ c⁻¹ := inv_nonneg.mpr hA.pos.le
  have hsq : ‖A⁻¹ * M‖ ^ 2 ≤ (c⁻¹ * ‖M‖) ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_col (A⁻¹ * M), mul_pow, frobenius_norm_sq_eq_sum_col M,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hcol : (fun i : ι ↦ (A⁻¹ * M) i k) = A⁻¹ *ᵥ (fun j : ι ↦ M j k) := by
      ext i
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hcol, ← mul_pow]
    have h1 := norm_nonneg (WithLp.toLp 2 (A⁻¹ *ᵥ fun j ↦ M j k))
    have h2 := norm_nonneg (WithLp.toLp 2 (fun j : ι ↦ M j k))
    exact sq_le_sq' (by linarith [mul_nonneg hc_nonneg h2]) (hA.norm_inv_mulVec_le fun j ↦ M j k)
  nlinarith [norm_nonneg (A⁻¹ * M), mul_nonneg hc_nonneg (norm_nonneg M)]

/-- Sharp right-multiplication Frobenius-norm bound $\|M A^{-1}\|_F \le c^{-1} \|M\|_F$ for a
uniformly elliptic covariance matrix. -/
theorem IsUniformlyEllipticCov.frobenius_norm_mul_inv_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {A : Matrix ι ι ℝ} {c : ℝ} (hA : IsUniformlyEllipticCov A c)
    (M : Matrix κ ι ℝ) : ‖M * A⁻¹‖ ≤ c⁻¹ * ‖M‖ := by
  calc ‖M * A⁻¹‖
      = ‖(M * A⁻¹)ᵀ‖ := (Matrix.frobenius_norm_transpose (M * A⁻¹)).symm
    _ = ‖A⁻¹ * Mᵀ‖ := by rw [Matrix.transpose_mul, hA.isSymm_inv.eq]
    _ ≤ c⁻¹ * ‖Mᵀ‖ := hA.frobenius_norm_inv_mul_le Mᵀ
    _ = c⁻¹ * ‖M‖ := by rw [Matrix.frobenius_norm_transpose]

/-- Frobenius-norm bound $\|A^{-1}\|_F \le \sqrt{|\iota|}\,c^{-1}$ for a uniformly elliptic
covariance matrix. -/
theorem IsUniformlyEllipticCov.frobenius_norm_inv_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {c : ℝ} (hA : IsUniformlyEllipticCov A c) :
    ‖A⁻¹‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * c⁻¹ := by
  have hone : ‖(1 : Matrix ι ι ℝ)‖ = Real.sqrt (Fintype.card ι : ℝ) := by
    have h := congrArg (fun x : NNReal ↦ (x : ℝ)) (Matrix.frobenius_nnNorm_one (n := ι) (α := ℝ))
    simpa [NNReal.sqrt_eq_rpow, Real.sqrt_eq_rpow] using h
  calc ‖A⁻¹‖
      = ‖A⁻¹ * (1 : Matrix ι ι ℝ)‖ := by rw [Matrix.mul_one]
    _ ≤ c⁻¹ * ‖(1 : Matrix ι ι ℝ)‖ := hA.frobenius_norm_inv_mul_le (1 : Matrix ι ι ℝ)
    _ = Real.sqrt (Fintype.card ι : ℝ) * c⁻¹ := by rw [hone, mul_comm]

/-- Quantitative resolvent stability in the Frobenius norm: for two uniformly elliptic covariance
matrices $A, B$ with common ellipticity constant $c > 0$,
$\|A^{-1} - B^{-1}\|_F \le c^{-2}\,\|A - B\|_F$. -/
theorem IsUniformlyEllipticCov.frobenius_norm_inv_sub_inv_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A B : Matrix ι ι ℝ} {c : ℝ} (hA : IsUniformlyEllipticCov A c)
    (hB : IsUniformlyEllipticCov B c) : ‖A⁻¹ - B⁻¹‖ ≤ c⁻¹ ^ 2 * ‖A - B‖ := by
  have hid : A⁻¹ - B⁻¹ = A⁻¹ * ((B - A) * B⁻¹) := by
    calc A⁻¹ - B⁻¹
        = A⁻¹ * 1 - 1 * B⁻¹ := by rw [Matrix.mul_one, Matrix.one_mul]
      _ = A⁻¹ * (B * B⁻¹) - (A⁻¹ * A) * B⁻¹ := by rw [hB.mul_inv_self, hA.inv_mul_self]
      _ = A⁻¹ * ((B - A) * B⁻¹) := by rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  calc ‖A⁻¹ - B⁻¹‖
      = ‖A⁻¹ * ((B - A) * B⁻¹)‖ := by rw [hid]
    _ ≤ c⁻¹ * ‖(B - A) * B⁻¹‖ := hA.frobenius_norm_inv_mul_le ((B - A) * B⁻¹)
    _ ≤ c⁻¹ * (c⁻¹ * ‖B - A‖) :=
        mul_le_mul_of_nonneg_left (hB.frobenius_norm_mul_inv_le (B - A)) (inv_nonneg.mpr hA.pos.le)
    _ = c⁻¹ ^ 2 * ‖A - B‖ := by rw [← mul_assoc, ← sq, norm_sub_rev]

end FrobeniusBounds

end UniformEllipticity

section CoveringFields

/-- Covering vector field predicate: a family $v : \iota \to H$ is a covering field for
$DF : \iota \to H$ if $\langle DF_j, v_k \rangle_H = \delta_{j, k}$ for all $j, k \in \iota$. -/
def IsCoveringField {H ι : Type*} [DecidableEq ι] [Inner ℝ H]
    (DF v : ι → H) : Prop :=
  ∀ j k : ι, ⟪DF j, v k⟫_ℝ = if j = k then 1 else 0

/-- Definitional expansion of `IsCoveringField DF`. -/
lemma isCoveringField_def {H ι : Type*} [DecidableEq ι] [Inner ℝ H] (DF : ι → H) :
    IsCoveringField DF = fun v ↦ ∀ j k : ι, ⟪DF j, v k⟫_ℝ = if j = k then 1 else 0 := by rfl

/-- Characterization of `IsCoveringField`. -/
@[simp, grind =] lemma isCoveringField_iff {H ι : Type*} [DecidableEq ι] [Inner ℝ H]
    (DF v : ι → H) :
    IsCoveringField DF v ↔ ∀ j k : ι, ⟪DF j, v k⟫_ℝ = if j = k then 1 else 0 := Iff.rfl

/-- Canonical covering vector field
$u_k = \sum_{i \in \iota} (\Gamma_{DF}^{-1})_{k, i}\,DF_i$ associated with an indexed family
$DF : \iota \to H$. -/
def coveringVectorField {H ι : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (DF : ι → H) (k : ι) : H :=
  ∑ i : ι, (malliavinCovMatrix DF)⁻¹ k i • DF i

/-- Definitional expansion of `coveringVectorField DF`. -/
lemma coveringVectorField_def {H ι : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (DF : ι → H) :
    coveringVectorField DF = fun k ↦ ∑ i : ι, (malliavinCovMatrix DF)⁻¹ k i • DF i := by rfl

/-- Pointwise evaluation of `coveringVectorField`. -/
@[simp, grind =] lemma coveringVectorField_apply {H ι : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (DF : ι → H) (k : ι) :
    coveringVectorField DF k = ∑ i : ι, (malliavinCovMatrix DF)⁻¹ k i • DF i := by rfl

private lemma transpose_inv_malliavinCovMatrix {H ι : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (DF : ι → H) :
    (malliavinCovMatrix DF)⁻¹ᵀ = (malliavinCovMatrix DF)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, transpose_malliavinCovMatrix]

/-- When $\det \Gamma_{DF}$ is a unit, the canonical `ProbabilityTheory.coveringVectorField`
satisfies `ProbabilityTheory.IsCoveringField`. -/
theorem isCoveringField_coveringVectorField {H ι : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] {DF : ι → H}
    (hdet : IsUnit (malliavinCovMatrix DF).det) :
    IsCoveringField DF (coveringVectorField DF) := by
  intro j k
  rw [coveringVectorField_apply, inner_sum]
  have hmul := congrArg (fun M : Matrix ι ι ℝ ↦ M j k)
    (Matrix.mul_nonsing_inv (malliavinCovMatrix DF) hdet)
  have hsymm : ∀ i : ι, (malliavinCovMatrix DF)⁻¹ k i = (malliavinCovMatrix DF)⁻¹ i k := fun i ↦ by
    have ht := congrArg (fun M : Matrix ι ι ℝ ↦ M i k) (transpose_inv_malliavinCovMatrix DF)
    simpa [Matrix.transpose_apply] using ht
  simpa [inner_smul_right, malliavinCovMatrix_apply, hsymm, Matrix.mul_apply, Matrix.one_apply,
    mul_comm] using hmul

/-- Inner product of canonical covering vectors:
$\langle u_j, u_k \rangle_H = (\Gamma_{DF}^{-1})_{j, k}$. -/
theorem inner_coveringVectorField_eq {H ι : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] {DF : ι → H}
    (hdet : IsUnit (malliavinCovMatrix DF).det) (j k : ι) :
    ⟪coveringVectorField DF j, coveringVectorField DF k⟫_ℝ = (malliavinCovMatrix DF)⁻¹ j k := by
  have hcov := isCoveringField_coveringVectorField hdet
  nth_rw 1 [coveringVectorField_apply]
  rw [sum_inner]
  calc ∑ i : ι, ⟪(malliavinCovMatrix DF)⁻¹ j i • DF i, coveringVectorField DF k⟫_ℝ
      = ∑ i : ι, (malliavinCovMatrix DF)⁻¹ j i * (if i = k then 1 else 0) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left, hcov i k]
    _ = (malliavinCovMatrix DF)⁻¹ j k := by simp

/-- Squared Hilbert norm of a canonical covering vector:
$\|u_k\|_H^2 = (\Gamma_{DF}^{-1})_{k, k}$. -/
theorem norm_sq_coveringVectorField_eq {H ι : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] {DF : ι → H}
    (hdet : IsUnit (malliavinCovMatrix DF).det) (k : ι) :
    ‖coveringVectorField DF k‖ ^ 2 = (malliavinCovMatrix DF)⁻¹ k k := by
  rw [← real_inner_self_eq_norm_sq, inner_coveringVectorField_eq hdet k k]

/-- Variational Pythagorean identity for covering fields in $H$:
$\|v_k\|_H^2 = \|u_k\|_H^2 + \|v_k - u_k\|_H^2$ for every covering field $v$ of $DF$. -/
theorem norm_sq_eq_coveringVectorField_add_sub {H ι : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] {DF v : ι → H}
    (hdet : IsUnit (malliavinCovMatrix DF).det) (hv : IsCoveringField DF v) (k : ι) :
    ‖v k‖ ^ 2 =
      ‖coveringVectorField DF k‖ ^ 2 + ‖v k - coveringVectorField DF k‖ ^ 2 := by
  have hcov := isCoveringField_coveringVectorField hdet
  have horth : ⟪coveringVectorField DF k, v k - coveringVectorField DF k⟫_ℝ = 0 := by
    nth_rw 1 [coveringVectorField_apply]
    rw [sum_inner]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, inner_sub_right, hv i k, hcov i k, sub_self, mul_zero]
  have hadd : v k = coveringVectorField DF k + (v k - coveringVectorField DF k) := by abel
  calc ‖v k‖ ^ 2
      = ‖coveringVectorField DF k + (v k - coveringVectorField DF k)‖ ^ 2 := by rw [← hadd]
    _ = ‖coveringVectorField DF k‖ ^ 2 +
          2 * ⟪coveringVectorField DF k, v k - coveringVectorField DF k⟫_ℝ +
          ‖v k - coveringVectorField DF k‖ ^ 2 := norm_add_sq_real _ _
    _ = ‖coveringVectorField DF k‖ ^ 2 + ‖v k - coveringVectorField DF k‖ ^ 2 := by
        rw [horth, mul_zero, add_zero]

/-- Pointwise norm minimality of `ProbabilityTheory.coveringVectorField` among all covering
fields of $DF$. -/
theorem norm_sq_coveringVectorField_le {H ι : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] {DF v : ι → H}
    (hdet : IsUnit (malliavinCovMatrix DF).det) (hv : IsCoveringField DF v) (k : ι) :
    ‖coveringVectorField DF k‖ ^ 2 ≤ ‖v k‖ ^ 2 := by
  rw [norm_sq_eq_coveringVectorField_add_sub hdet hv k]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Strict norm minimality of `ProbabilityTheory.coveringVectorField` against any distinct
covering vector in $H$. -/
theorem norm_sq_coveringVectorField_lt {H ι : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {DF v : ι → H}
    (hdet : IsUnit (malliavinCovMatrix DF).det) (hv : IsCoveringField DF v)
    {k : ι} (hne : v k ≠ coveringVectorField DF k) :
    ‖coveringVectorField DF k‖ ^ 2 < ‖v k‖ ^ 2 := by
  rw [norm_sq_eq_coveringVectorField_add_sub hdet hv k]
  exact lt_add_of_pos_right _ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))

/-- Uniqueness of minimum-norm covering fields in $H$: if $v$ covers $DF$ and
$\|v_k\|_H^2 \le \|u_k\|_H^2$, then $v_k = u_k$. -/
theorem eq_coveringVectorField_of_isCoveringField_of_norm_sq_le {H ι : Type*} [Fintype ι]
    [DecidableEq ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H] {DF v : ι → H}
    (hdet : IsUnit (malliavinCovMatrix DF).det) (hv : IsCoveringField DF v) {k : ι}
    (hle : ‖v k‖ ^ 2 ≤ ‖coveringVectorField DF k‖ ^ 2) :
    v k = coveringVectorField DF k := by
  by_contra hne
  exact not_lt_of_ge hle (norm_sq_coveringVectorField_lt hdet hv hne)

/-- Stochastic $L^2(\Omega; H)$ Pythagorean identity for covering fields:
$\int \|v_k(\omega)\|_H^2\,dP(\omega) = \int \|u_k(\omega)\|_H^2\,dP(\omega) +
\int \|v_k(\omega) - u_k(\omega)\|_H^2\,dP(\omega)$. -/
theorem integral_norm_sq_eq_coveringVectorField_add_sub {Ω H ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {DF v : ι → Ω → H} {k : ι}
    (hdet : ∀ᵐ ω ∂P, IsUnit (malliavinCovMatrix fun j ↦ DF j ω).det)
    (hv : ∀ᵐ ω ∂P, IsCoveringField (fun j ↦ DF j ω) (fun m ↦ v m ω))
    (hvk : MemLp (v k) 2 P)
    (huk : MemLp (fun ω ↦ coveringVectorField (fun j ↦ DF j ω) k) 2 P) :
    ∫ ω, ‖v k ω‖ ^ 2 ∂P =
      ∫ ω, ‖coveringVectorField (fun j ↦ DF j ω) k‖ ^ 2 ∂P +
        ∫ ω, ‖v k ω - coveringVectorField (fun j ↦ DF j ω) k‖ ^ 2 ∂P := by
  let u : Ω → H := fun ω ↦ coveringVectorField (fun j ↦ DF j ω) k
  have hdiff : MemLp (fun ω ↦ v k ω - u ω) 2 P := hvk.sub huk
  have hiu : Integrable (fun ω ↦ ‖u ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm huk.aestronglyMeasurable).mp huk
  have hidiff : Integrable (fun ω ↦ ‖v k ω - u ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hdiff.aestronglyMeasurable).mp hdiff
  have hae : (fun ω ↦ ‖v k ω‖ ^ 2) =ᵐ[P] fun ω ↦ ‖u ω‖ ^ 2 + ‖v k ω - u ω‖ ^ 2 := by
    filter_upwards [hdet, hv] with ω hdetω hvω
    exact norm_sq_eq_coveringVectorField_add_sub hdetω hvω k
  rw [integral_congr_ae hae, integral_add hiu hidiff]

/-- Stochastic $L^2(\Omega; H)$ norm minimality of the canonical covering field. -/
theorem integral_norm_sq_coveringVectorField_le {Ω H ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {DF v : ι → Ω → H} {k : ι}
    (hdet : ∀ᵐ ω ∂P, IsUnit (malliavinCovMatrix fun j ↦ DF j ω).det)
    (hv : ∀ᵐ ω ∂P, IsCoveringField (fun j ↦ DF j ω) (fun m ↦ v m ω))
    (hvk : MemLp (v k) 2 P)
    (huk : MemLp (fun ω ↦ coveringVectorField (fun j ↦ DF j ω) k) 2 P) :
    ∫ ω, ‖coveringVectorField (fun j ↦ DF j ω) k‖ ^ 2 ∂P ≤ ∫ ω, ‖v k ω‖ ^ 2 ∂P := by
  rw [integral_norm_sq_eq_coveringVectorField_add_sub hdet hv hvk huk]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Almost-everywhere uniqueness of minimum-$L^2$-norm stochastic covering fields: any
square-integrable covering field $v$ satisfying
$\int \|v_k\|_H^2\,dP \le \int \|u_k\|_H^2\,dP$ agrees $P$-almost everywhere with $u_k$. -/
theorem ae_eq_coveringVectorField_of_integral_norm_sq_le {Ω H ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {DF v : ι → Ω → H} {k : ι}
    (hdet : ∀ᵐ ω ∂P, IsUnit (malliavinCovMatrix fun j ↦ DF j ω).det)
    (hv : ∀ᵐ ω ∂P, IsCoveringField (fun j ↦ DF j ω) (fun m ↦ v m ω))
    (hvk : MemLp (v k) 2 P)
    (huk : MemLp (fun ω ↦ coveringVectorField (fun j ↦ DF j ω) k) 2 P)
    (hle : ∫ ω, ‖v k ω‖ ^ 2 ∂P ≤ ∫ ω, ‖coveringVectorField (fun j ↦ DF j ω) k‖ ^ 2 ∂P) :
    v k =ᵐ[P] fun ω ↦ coveringVectorField (fun j ↦ DF j ω) k := by
  let u : Ω → H := fun ω ↦ coveringVectorField (fun j ↦ DF j ω) k
  have hdiff : MemLp (fun ω ↦ v k ω - u ω) 2 P := hvk.sub huk
  have hidiff : Integrable (fun ω ↦ ‖v k ω - u ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hdiff.aestronglyMeasurable).mp hdiff
  have hint_eq : ∫ ω, ‖v k ω - u ω‖ ^ 2 ∂P = 0 := by
    have hsplit := integral_norm_sq_eq_coveringVectorField_add_sub hdet hv hvk huk
    have hnonneg : 0 ≤ ∫ ω, ‖v k ω - u ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    linarith
  have hae_zero : (fun ω ↦ ‖v k ω - u ω‖ ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      hidiff).mp hint_eq
  filter_upwards [hae_zero] with ω hω
  have hn : ‖v k ω - u ω‖ = 0 := sq_eq_zero_iff.mp hω
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

/-- Cameron–Martin $L^2([0, T]; \mathbb{R}^d)$ Hilbert space of square-integrable paths on
$[0, T]$ with values in $\mathbb{R}^d$. -/
abbrev cameronMartinL2 (T : ℝ) (d : ℕ) : Type :=
  ℝ →₂[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)] (EuclideanSpace ℝ (Fin d))

/-- Integral formula for the inner product on `ProbabilityTheory.cameronMartinL2`. -/
theorem cameronMartinL2_inner_eq {T : ℝ} {d : ℕ} (u v : cameronMartinL2 T d) :
    ⟪u, v⟫_ℝ = ∫ t in Set.Icc (0 : ℝ) T, ⟪u t, v t⟫_ℝ :=
  MeasureTheory.L2.inner_def u v

/-- Integral formula for the squared norm on `ProbabilityTheory.cameronMartinL2`. -/
theorem cameronMartinL2_norm_sq_eq {T : ℝ} {d : ℕ} (u : cameronMartinL2 T d) :
    ‖u‖ ^ 2 = ∫ t in Set.Icc (0 : ℝ) T, ‖u t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, cameronMartinL2_inner_eq]
  simp_rw [real_inner_self_eq_norm_sq]

end CoveringFields

section Witnesses

/-- Positive witness in $\mathbb{R}^2$: there exists a non-orthogonal linearly independent pair
$DF : \mathrm{Fin}\ 2 \to \mathbb{R}^2$ whose Malliavin covariance matrix is uniformly elliptic
with constant $1/3$, whose canonical covering vector field covers $DF$, and whose squared norms
are minimal among all covering fields of $DF$. -/
theorem exists_nonorthogonal_uniformlyElliptic_coveringVectorField_fin_two :
    ∃ DF : Fin 2 → EuclideanSpace ℝ (Fin 2),
      ⟪DF 0, DF 1⟫_ℝ ≠ 0 ∧ LinearIndependent ℝ DF ∧
        IsUniformlyEllipticCov (malliavinCovMatrix DF) (1 / 3) ∧
        IsCoveringField DF (coveringVectorField DF) ∧
        ∀ v : Fin 2 → EuclideanSpace ℝ (Fin 2), IsCoveringField DF v →
          ∀ k : Fin 2, ‖coveringVectorField DF k‖ ^ 2 ≤ ‖v k‖ ^ 2 := by
  let DF : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1]]
  have hinner : ⟪DF 0, DF 1⟫_ℝ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [DF, dotProduct, Fin.sum_univ_two]
  have hell : IsUniformlyEllipticCov (malliavinCovMatrix DF) (1 / 3) := by
    refine ⟨by norm_num, isSymm_malliavinCovMatrix DF, fun ξ ↦ ?_⟩
    have h00 : malliavinCovMatrix DF 0 0 = 1 := by
      rw [malliavinCovMatrix_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp [DF, dotProduct, Fin.sum_univ_two]
    have h01 : malliavinCovMatrix DF 0 1 = 1 := hinner
    have h10 : malliavinCovMatrix DF 1 0 = 1 := by
      rw [malliavinCovMatrix_apply, real_inner_comm]; exact hinner
    have h11 : malliavinCovMatrix DF 1 1 = 2 := by
      rw [malliavinCovMatrix_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp [DF, dotProduct, Fin.sum_univ_two]
      norm_num
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h00, h01, h10, h11]
    nlinarith [sq_nonneg (2 * ξ 0 + 3 * ξ 1), sq_nonneg (ξ 1)]
  have hli : LinearIndependent ℝ DF :=
    (posDef_malliavinCovMatrix_iff_linearIndependent DF).mp hell.posDef
  refine ⟨DF, by rw [hinner]; norm_num, hli, hell,
    isCoveringField_coveringVectorField hell.isUnit_det, fun v hv k ↦
    norm_sq_coveringVectorField_le hell.isUnit_det hv k⟩

/-- Positive witness in $\mathbb{R}^3$ with strict orthogonal perturbation: there exist a
non-orthogonal linearly independent pair $DF : \mathrm{Fin}\ 2 \to \mathbb{R}^3$ with uniformly
elliptic covariance matrix and an explicit distinct covering field $v$ obtained by adding a
nonzero orthogonal vector, satisfying $\|u_0\|^2 < \|v_0\|^2$. -/
theorem exists_nonorthogonal_coveringVectorField_strict_min_fin_three :
    ∃ DF v : Fin 2 → EuclideanSpace ℝ (Fin 3),
      ⟪DF 0, DF 1⟫_ℝ ≠ 0 ∧ LinearIndependent ℝ DF ∧
        IsUniformlyEllipticCov (malliavinCovMatrix DF) (1 / 3) ∧
        IsCoveringField DF (coveringVectorField DF) ∧ IsCoveringField DF v ∧
        v 0 ≠ coveringVectorField DF 0 ∧ ‖coveringVectorField DF 0‖ ^ 2 < ‖v 0‖ ^ 2 := by
  let DF : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
    ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![1, 1, 0]]
  have hinner : ⟪DF 0, DF 1⟫_ℝ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [DF, dotProduct, Fin.sum_univ_three]
  have hell : IsUniformlyEllipticCov (malliavinCovMatrix DF) (1 / 3) := by
    refine ⟨by norm_num, isSymm_malliavinCovMatrix DF, fun ξ ↦ ?_⟩
    have h00 : malliavinCovMatrix DF 0 0 = 1 := by
      rw [malliavinCovMatrix_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp [DF, dotProduct, Fin.sum_univ_three]
    have h01 : malliavinCovMatrix DF 0 1 = 1 := hinner
    have h10 : malliavinCovMatrix DF 1 0 = 1 := by
      rw [malliavinCovMatrix_apply, real_inner_comm]; exact hinner
    have h11 : malliavinCovMatrix DF 1 1 = 2 := by
      rw [malliavinCovMatrix_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp [DF, dotProduct, Fin.sum_univ_three]
      norm_num
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h00, h01, h10, h11]
    nlinarith [sq_nonneg (2 * ξ 0 + 3 * ξ 1), sq_nonneg (ξ 1)]
  have hli : LinearIndependent ℝ DF :=
    (posDef_malliavinCovMatrix_iff_linearIndependent DF).mp hell.posDef
  have hcov : IsCoveringField DF (coveringVectorField DF) :=
    isCoveringField_coveringVectorField hell.isUnit_det
  let e3 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have he3_ne : e3 ≠ 0 := by
    intro hzero
    have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) hzero
    simp [e3] at h2
  have he3_orth : ∀ j : Fin 2, ⟪DF j, e3⟫_ℝ = 0 := fun j ↦ by
    fin_cases j <;>
      simp [DF, e3, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  let v : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
    ![coveringVectorField DF 0 + e3, coveringVectorField DF 1]
  have hv_cov : IsCoveringField DF v := by
    intro j k
    fin_cases k
    · change ⟪DF j, coveringVectorField DF 0 + e3⟫_ℝ = if j = 0 then 1 else 0
      rw [inner_add_right, he3_orth j, add_zero]
      exact hcov j 0
    · change ⟪DF j, coveringVectorField DF 1⟫_ℝ = if j = 1 then 1 else 0
      exact hcov j 1
  have hv_ne : v 0 ≠ coveringVectorField DF 0 := by
    change coveringVectorField DF 0 + e3 ≠ coveringVectorField DF 0
    simpa using he3_ne
  exact ⟨DF, v, by rw [hinner]; norm_num, hli, hell, hcov, hv_cov, hv_ne,
    norm_sq_coveringVectorField_lt hell.isUnit_det hv_cov hv_ne⟩

/-- Sharpness counterexample for non-uniqueness of covering fields: in $\mathbb{R}^2$ with
index set $\mathrm{Fin}\ 1$ and $DF_0 = (1, 0)$, both $u_0 = (1, 0)$ and $v_0 = (1, 1)$ are
covering fields of $DF$, and $\|u_0\|^2 < \|v_0\|^2$. -/
theorem exists_nonunique_coveringField_fin_one :
    ∃ DF v : Fin 1 → EuclideanSpace ℝ (Fin 2),
      IsUniformlyEllipticCov (malliavinCovMatrix DF) 1 ∧
        IsCoveringField DF (coveringVectorField DF) ∧ IsCoveringField DF v ∧
        v ≠ coveringVectorField DF ∧ ‖coveringVectorField DF 0‖ ^ 2 < ‖v 0‖ ^ 2 := by
  let DF : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 0]]
  let v : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 1]]
  have hell : IsUniformlyEllipticCov (malliavinCovMatrix DF) 1 := by
    refine ⟨one_pos, isSymm_malliavinCovMatrix DF, fun ξ ↦ ?_⟩
    have h00 : malliavinCovMatrix DF 0 0 = 1 := by
      rw [malliavinCovMatrix_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp [DF, dotProduct, Fin.sum_univ_two]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, h00, one_mul, le_refl]
  have hcov : IsCoveringField DF (coveringVectorField DF) :=
    isCoveringField_coveringVectorField hell.isUnit_det
  have hv_cov : IsCoveringField DF v := by
    intro j k
    fin_cases j
    fin_cases k
    simp [DF, v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hne0 : v 0 ≠ coveringVectorField DF 0 := by
    intro heq
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪WithLp.toLp 2 ![0, 1], z⟫_ℝ) heq
    have hleft : ⟪WithLp.toLp 2 ![0, 1], v 0⟫_ℝ = 1 := by
      simp [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    have hright : ⟪WithLp.toLp 2 ![0, 1], coveringVectorField DF 0⟫_ℝ = 0 := by
      rw [coveringVectorField_apply, Fin.sum_univ_one, inner_smul_right]
      have horth : ⟪WithLp.toLp 2 ![0, 1], DF 0⟫_ℝ = 0 := by
        simp [DF, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      rw [horth, mul_zero]
    linarith
  have hv_ne : v ≠ coveringVectorField DF := fun h ↦ hne0 (congrFun h 0)
  exact ⟨DF, v, hell, hcov, hv_cov, hv_ne,
    norm_sq_coveringVectorField_lt hell.isUnit_det hv_cov hne0⟩

end Witnesses

end ProbabilityTheory
