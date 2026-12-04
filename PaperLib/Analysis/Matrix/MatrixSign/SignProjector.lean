module

public import PaperLib.Analysis.Matrix.MatrixShrinkage
public import PaperLib.Analysis.Matrix.MatrixSign.PolarFactor
public import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD

import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Spectral Sign Projectors, Shifted-Gram Soft-Thresholding, and Polar Truncated SVD

This module develops spectral sign projectors `PaperLib.Matrix.posSignProj` and
`PaperLib.Matrix.negSignProj` built from `PaperLib.Matrix.polarFactor`, shifted-Gram polar
intertwining, unconditional shifted-Gram polar representations of `Matrix.singularValueThreshold`
(including rank-deficient matrices and singular values equal to the threshold), shifted-Gram polar
formulas for `Matrix.truncSvdProj` and `Matrix.truncSvdTol`, and spectral-gap polar formulas for
`Matrix.truncatedSVD`.

## Main definitions

* `PaperLib.Matrix.posSignProj`, `PaperLib.Matrix.negSignProj`: positive and negative matrix sign
  projectors $\frac{1}{2}(I_n \pm \mathrm{polar}(B))$.

## Main results

* `PaperLib.Matrix.posSignProj_def`, `PaperLib.Matrix.negSignProj_def`,
  `PaperLib.Matrix.posSignProj_add_negSignProj`, `PaperLib.Matrix.posSignProj_sub_negSignProj`,
  `PaperLib.Matrix.posSignProj_diagonal_ofReal`, `PaperLib.Matrix.posSignProj_diagonal_real`,
  `PaperLib.Matrix.negSignProj_diagonal_ofReal`, `PaperLib.Matrix.negSignProj_diagonal_real`:
  definitional expansions, resolution of the identity, and diagonal evaluations.
* `PaperLib.Matrix.IsHermitian.posSignProj_eq_cfc`,
  `PaperLib.Matrix.IsHermitian.negSignProj_eq_cfc`, `PaperLib.Matrix.IsSymm.posSignProj_eq_cfc`,
  `PaperLib.Matrix.IsSymm.negSignProj_eq_cfc`,
  `PaperLib.Matrix.IsHermitian.isHermitian_posSignProj`,
  `PaperLib.Matrix.IsHermitian.isHermitian_negSignProj`,
  `PaperLib.Matrix.IsSymm.isSymm_posSignProj`, `PaperLib.Matrix.IsSymm.isSymm_negSignProj`,
  `PaperLib.Matrix.IsHermitian.mul_posSignProj`, `PaperLib.Matrix.IsHermitian.mul_negSignProj`,
  `PaperLib.Matrix.IsHermitian.posSignProj_sq_of_isUnit`,
  `PaperLib.Matrix.IsHermitian.negSignProj_sq_of_isUnit`,
  `PaperLib.Matrix.IsHermitian.posSignProj_mul_negSignProj_of_isUnit`,
  `PaperLib.Matrix.IsHermitian.negSignProj_mul_posSignProj_of_isUnit`: Hermitian
  functional-calculus identities, modulus absorption, and complementary orthogonal-projection laws
  on nonsingular Hermitian matrices.
* `PaperLib.Matrix.mul_polarFactor_conjTranspose_mul_self_sub_smul`,
  `PaperLib.Matrix.mul_polarFactor_transpose_mul_self_sub_smul`: unconditional intertwining
  between right and left shifted Gram polar factors.
* `PaperLib.Matrix.singularValueThreshold_eq_svd_polar_right`,
  `PaperLib.Matrix.singularValueThreshold_eq_svd_polar_left`,
  `PaperLib.Matrix.singularValueThreshold_eq_polarFactor_right`,
  `PaperLib.Matrix.singularValueThreshold_eq_polarFactor_left`,
  `PaperLib.Matrix.singularValueThreshold_eq_sub_polarFactor_mul_posSignProj`,
  `PaperLib.Matrix.singularValueThreshold_eq_posSignProj_mul_sub_polarFactor`: unconditional right
  and left shifted-Gram polar representations of singular-value soft-thresholding.
* `PaperLib.Matrix.notMem_posSingularValueSet_iff_sq_notMem_spectrum`,
  `PaperLib.Matrix.posSignProj_conjTranspose_mul_self_sub_sq_eq_truncSvdProj`,
  `PaperLib.Matrix.truncSvdTol_eq_polarFactor_right`,
  `PaperLib.Matrix.truncSvdTol_eq_polarFactor_left`,
  `PaperLib.Matrix.posSignProj_conjTranspose_mul_self_sub_sq_eq_truncSvdProj_of_notMem_spectrum`,
  `PaperLib.Matrix.truncSvdTol_eq_polarFactor_right_of_notMem_spectrum`,
  `PaperLib.Matrix.truncSvdTol_eq_polarFactor_left_of_notMem_spectrum`: shifted-Gram polar formulas
  for tolerance-truncated SVD away from positive singular values.
* `PaperLib.Matrix.truncatedSVD_eq_polarFactor_right`,
  `PaperLib.Matrix.truncatedSVD_eq_polarFactor_left`,
  `PaperLib.Matrix.truncatedSVD_eq_polarFactor_transpose_right`,
  `PaperLib.Matrix.truncatedSVD_eq_polarFactor_transpose_left`,
  `PaperLib.Matrix.truncatedSVD_zero_eq_polarFactor_right`,
  `PaperLib.Matrix.truncatedSVD_zero_eq_polarFactor_left`: spectral-gap polar formulas for
  `Matrix.truncatedSVD`.
* `PaperLib.Matrix.posSignProj_diag_two_neg_three_fin_two`: explicit `Fin 2` indefinite symmetric
  witness.

## References

* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008,
  DOI `10.1137/1.9780898717778`.
* C. Kenney and A. J. Laub, *Rational Iterative Methods for the Matrix Sign Function*, SIAM J.
  Matrix Anal. Appl. 12 (1991), no. 2, 273–291, DOI `10.1137/0612020`.
* Z. Bai and J. Demmel, *Using the Matrix Sign Function to Compute Invariant Subspaces*, SIAM J.
  Matrix Anal. Appl. 19 (1998), no. 1, 205–225, DOI `10.1137/s0895479896297719`.
* D. S. Watkins, *Fundamentals of Matrix Computations*, 2nd ed., Wiley, 2002,
  DOI `10.1002/0471249718`.
-/

public section

open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Spectral Sign Projectors `posSignProj` and `negSignProj` -/

section SignProjectors

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The positive matrix sign projector $P_+(B) := \frac{1}{2}(I_n + \mathrm{polar}(B))$. -/
noncomputable def posSignProj (B : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  (2 : 𝕜)⁻¹ • (1 + polarFactor B)

/-- The negative matrix sign projector $P_-(B) := \frac{1}{2}(I_n - \mathrm{polar}(B))$. -/
noncomputable def negSignProj (B : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  (2 : 𝕜)⁻¹ • (1 - polarFactor B)

/-- Definitional expansion of `PaperLib.Matrix.posSignProj`. -/
theorem posSignProj_def (B : Matrix n n 𝕜) :
    posSignProj B = (2 : 𝕜)⁻¹ • (1 + polarFactor B) := by
  rfl

/-- Definitional expansion of `PaperLib.Matrix.negSignProj`. -/
theorem negSignProj_def (B : Matrix n n 𝕜) :
    negSignProj B = (2 : 𝕜)⁻¹ • (1 - polarFactor B) := by
  rfl

/-- Resolution of the identity `posSignProj B + negSignProj B = 1`. -/
@[simp, grind =]
theorem posSignProj_add_negSignProj (B : Matrix n n 𝕜) :
    posSignProj B + negSignProj B = 1 := by
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  rw [posSignProj_def, negSignProj_def]
  ext i j
  simp only [_root_.Matrix.add_apply, _root_.Matrix.sub_apply, _root_.Matrix.smul_apply,
    smul_eq_mul]
  calc
    (2 : 𝕜)⁻¹ * ((1 : Matrix n n 𝕜) i j + polarFactor B i j) +
        (2 : 𝕜)⁻¹ * ((1 : Matrix n n 𝕜) i j - polarFactor B i j)
        = ((2 : 𝕜)⁻¹ * 2) * (1 : Matrix n n 𝕜) i j := by ring
    _ = (1 : Matrix n n 𝕜) i j := by rw [inv_mul_cancel₀ h2, one_mul]

/-- Difference identity `posSignProj B - negSignProj B = polarFactor B`. -/
theorem posSignProj_sub_negSignProj (B : Matrix n n 𝕜) :
    posSignProj B - negSignProj B = polarFactor B := by
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  rw [posSignProj_def, negSignProj_def]
  ext i j
  simp only [_root_.Matrix.add_apply, _root_.Matrix.sub_apply, _root_.Matrix.smul_apply,
    smul_eq_mul]
  calc
    (2 : 𝕜)⁻¹ * ((1 : Matrix n n 𝕜) i j + polarFactor B i j) -
        (2 : 𝕜)⁻¹ * ((1 : Matrix n n 𝕜) i j - polarFactor B i j)
        = ((2 : 𝕜)⁻¹ * 2) * polarFactor B i j := by ring
    _ = polarFactor B i j := by rw [inv_mul_cancel₀ h2, one_mul]

/-- Positive sign projector of a real-diagonal matrix over `𝕜`. -/
@[simp]
theorem posSignProj_diagonal_ofReal (d : n → ℝ) :
    posSignProj (diagonal (fun i ↦ (d i : 𝕜))) =
      diagonal (fun i ↦ (((1 + Real.sign (d i)) / 2 : ℝ) : 𝕜)) := by
  rw [posSignProj_def, polarFactor_diagonal_ofReal, ← diagonal_one, diagonal_add,
    ← diagonal_smul]
  congr 1
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- Positive sign projector of a real diagonal matrix `diagonal d`. -/
@[simp, grind =]
theorem posSignProj_diagonal_real (d : n → ℝ) :
    posSignProj (diagonal d) = diagonal (fun i ↦ (1 + Real.sign (d i)) / 2) :=
  posSignProj_diagonal_ofReal (𝕜 := ℝ) d

/-- Negative sign projector of a real-diagonal matrix over `𝕜`. -/
@[simp]
theorem negSignProj_diagonal_ofReal (d : n → ℝ) :
    negSignProj (diagonal (fun i ↦ (d i : 𝕜))) =
      diagonal (fun i ↦ (((1 - Real.sign (d i)) / 2 : ℝ) : 𝕜)) := by
  rw [negSignProj_def, polarFactor_diagonal_ofReal, ← diagonal_one, diagonal_sub,
    ← diagonal_smul]
  congr 1
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- Negative sign projector of a real diagonal matrix `diagonal d`. -/
@[simp, grind =]
theorem negSignProj_diagonal_real (d : n → ℝ) :
    negSignProj (diagonal d) = diagonal (fun i ↦ (1 - Real.sign (d i)) / 2) :=
  negSignProj_diagonal_ofReal (𝕜 := ℝ) d

/-- For a Hermitian matrix `B`, `posSignProj B` equals `cfc (fun t ↦ (1 + Real.sign t) / 2) B`. -/
theorem IsHermitian.posSignProj_eq_cfc {B : Matrix n n 𝕜} (hB : B.IsHermitian) :
    posSignProj B = cfc (fun t : ℝ ↦ (1 + Real.sign t) / 2) B := by
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ B) :=
    B.finite_real_spectrum.continuousOn f
  have hrew : (fun t : ℝ ↦ (1 + Real.sign t) / 2) = fun t ↦ (2 : ℝ)⁻¹ * (1 + Real.sign t) := by
    funext t
    ring
  rw [hrew, cfc_const_mul (2 : ℝ)⁻¹ (fun t : ℝ ↦ 1 + Real.sign t) B (hcont _),
    cfc_add B (fun _ : ℝ ↦ (1 : ℝ)) Real.sign (hcont _) (hcont _),
    cfc_const_one (R := ℝ) (a := B), ← IsHermitian.polarFactor_eq_cfc_sign hB, posSignProj_def,
    RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  push_cast
  rfl

/-- For a Hermitian matrix `B`, `negSignProj B` equals `cfc (fun t ↦ (1 - Real.sign t) / 2) B`. -/
theorem IsHermitian.negSignProj_eq_cfc {B : Matrix n n 𝕜} (hB : B.IsHermitian) :
    negSignProj B = cfc (fun t : ℝ ↦ (1 - Real.sign t) / 2) B := by
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ B) :=
    B.finite_real_spectrum.continuousOn f
  have hrew : (fun t : ℝ ↦ (1 - Real.sign t) / 2) = fun t ↦ (2 : ℝ)⁻¹ * (1 - Real.sign t) := by
    funext t
    ring
  rw [hrew, cfc_const_mul (2 : ℝ)⁻¹ (fun t : ℝ ↦ 1 - Real.sign t) B (hcont _),
    cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) Real.sign B (hcont _) (hcont _),
    cfc_const_one (R := ℝ) (a := B), ← IsHermitian.polarFactor_eq_cfc_sign hB, negSignProj_def,
    RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  push_cast
  rfl

/-- For a real symmetric matrix `B`, `posSignProj B` equals
`cfc (fun t ↦ (1 + Real.sign t) / 2) B`. -/
theorem IsSymm.posSignProj_eq_cfc {B : Matrix n n ℝ} (hB : B.IsSymm) :
    posSignProj B = cfc (fun t : ℝ ↦ (1 + Real.sign t) / 2) B := by
  have hB' : B.IsHermitian := by
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact IsHermitian.posSignProj_eq_cfc hB'

/-- For a real symmetric matrix `B`, `negSignProj B` equals
`cfc (fun t ↦ (1 - Real.sign t) / 2) B`. -/
theorem IsSymm.negSignProj_eq_cfc {B : Matrix n n ℝ} (hB : B.IsSymm) :
    negSignProj B = cfc (fun t : ℝ ↦ (1 - Real.sign t) / 2) B := by
  have hB' : B.IsHermitian := by
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact IsHermitian.negSignProj_eq_cfc hB'

/-- For a Hermitian matrix `B`, `posSignProj B` is Hermitian. -/
theorem IsHermitian.isHermitian_posSignProj {B : Matrix n n 𝕜} (hB : B.IsHermitian) :
    (posSignProj B).IsHermitian := by
  rw [IsHermitian.posSignProj_eq_cfc hB]
  exact isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ B)

/-- For a Hermitian matrix `B`, `negSignProj B` is Hermitian. -/
theorem IsHermitian.isHermitian_negSignProj {B : Matrix n n 𝕜} (hB : B.IsHermitian) :
    (negSignProj B).IsHermitian := by
  rw [IsHermitian.negSignProj_eq_cfc hB]
  exact isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ B)

/-- For a real symmetric matrix `B`, `posSignProj B` is symmetric. -/
theorem IsSymm.isSymm_posSignProj {B : Matrix n n ℝ} (hB : B.IsSymm) :
    (posSignProj B).IsSymm := by
  have hB' : B.IsHermitian := by
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  have hres := IsHermitian.isHermitian_posSignProj hB'
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at hres

/-- For a real symmetric matrix `B`, `negSignProj B` is symmetric. -/
theorem IsSymm.isSymm_negSignProj {B : Matrix n n ℝ} (hB : B.IsSymm) :
    (negSignProj B).IsSymm := by
  have hB' : B.IsHermitian := by
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  have hres := IsHermitian.isHermitian_negSignProj hB'
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at hres

/-- Modulus identity on `posSignProj`: for Hermitian `B`,
`B * posSignProj B = cfc abs B * posSignProj B`. -/
theorem IsHermitian.mul_posSignProj {B : Matrix n n 𝕜} (hB : B.IsHermitian) :
    B * posSignProj B = cfc (abs : ℝ → ℝ) B * posSignProj B := by
  rw [posSignProj_def, _root_.Matrix.mul_smul, _root_.Matrix.mul_smul, _root_.Matrix.mul_add,
    _root_.Matrix.mul_add, _root_.Matrix.mul_one, _root_.Matrix.mul_one,
    IsHermitian.mul_polarFactor_eq_cfc_abs hB, IsHermitian.cfc_abs_mul_polarFactor hB, add_comm]

/-- Modulus identity on `negSignProj`: for Hermitian `B`,
`B * negSignProj B = -(cfc abs B * negSignProj B)`. -/
theorem IsHermitian.mul_negSignProj {B : Matrix n n 𝕜} (hB : B.IsHermitian) :
    B * negSignProj B = -(cfc (abs : ℝ → ℝ) B * negSignProj B) := by
  rw [negSignProj_def, _root_.Matrix.mul_smul, _root_.Matrix.mul_smul, _root_.Matrix.mul_sub,
    _root_.Matrix.mul_sub, _root_.Matrix.mul_one, _root_.Matrix.mul_one,
    IsHermitian.mul_polarFactor_eq_cfc_abs hB, IsHermitian.cfc_abs_mul_polarFactor hB,
    ← smul_neg, neg_sub]

/-- For a nonsingular Hermitian matrix `B`, `posSignProj B` is idempotent. -/
theorem IsHermitian.posSignProj_sq_of_isUnit {B : Matrix n n 𝕜} (hB : B.IsHermitian)
    (hu : IsUnit B) :
    posSignProj B ^ 2 = posSignProj B := by
  have hP2 : polarFactor B * polarFactor B = 1 := by
    simpa only [sq] using IsHermitian.polarFactor_sq_of_isUnit hB hu
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  rw [sq, posSignProj_def, _root_.Matrix.smul_mul, _root_.Matrix.mul_smul, smul_smul]
  have hexp :
      (1 + polarFactor B) * (1 + polarFactor B) = (2 : 𝕜) • (1 + polarFactor B) := by
    simp only [_root_.Matrix.add_mul, _root_.Matrix.mul_add, _root_.Matrix.mul_one,
      _root_.Matrix.one_mul, hP2, two_smul]
    abel
  rw [hexp, smul_smul, mul_assoc, inv_mul_cancel₀ h2, mul_one]

/-- For a nonsingular Hermitian matrix `B`, `negSignProj B` is idempotent. -/
theorem IsHermitian.negSignProj_sq_of_isUnit {B : Matrix n n 𝕜} (hB : B.IsHermitian)
    (hu : IsUnit B) :
    negSignProj B ^ 2 = negSignProj B := by
  have hP2 : polarFactor B * polarFactor B = 1 := by
    simpa only [sq] using IsHermitian.polarFactor_sq_of_isUnit hB hu
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  rw [sq, negSignProj_def, _root_.Matrix.smul_mul, _root_.Matrix.mul_smul, smul_smul]
  have hexp :
      (1 - polarFactor B) * (1 - polarFactor B) = (2 : 𝕜) • (1 - polarFactor B) := by
    simp only [_root_.Matrix.sub_mul, _root_.Matrix.mul_sub, _root_.Matrix.mul_one,
      _root_.Matrix.one_mul, hP2, two_smul]
    abel
  rw [hexp, smul_smul, mul_assoc, inv_mul_cancel₀ h2, mul_one]

/-- For a nonsingular Hermitian matrix `B`, `posSignProj B * negSignProj B = 0`. -/
theorem IsHermitian.posSignProj_mul_negSignProj_of_isUnit {B : Matrix n n 𝕜} (hB : B.IsHermitian)
    (hu : IsUnit B) :
    posSignProj B * negSignProj B = 0 := by
  have hP2 : polarFactor B * polarFactor B = 1 := by
    simpa only [sq] using IsHermitian.polarFactor_sq_of_isUnit hB hu
  rw [posSignProj_def, negSignProj_def, _root_.Matrix.smul_mul, _root_.Matrix.mul_smul, smul_smul]
  have hexp : (1 + polarFactor B) * (1 - polarFactor B) = 0 := by
    simp only [_root_.Matrix.add_mul, _root_.Matrix.mul_sub, _root_.Matrix.mul_one,
      _root_.Matrix.one_mul, hP2]
    abel
  rw [hexp, smul_zero]

/-- For a nonsingular Hermitian matrix `B`, `negSignProj B * posSignProj B = 0`. -/
theorem IsHermitian.negSignProj_mul_posSignProj_of_isUnit {B : Matrix n n 𝕜} (hB : B.IsHermitian)
    (hu : IsUnit B) :
    negSignProj B * posSignProj B = 0 := by
  have hP2 : polarFactor B * polarFactor B = 1 := by
    simpa only [sq] using IsHermitian.polarFactor_sq_of_isUnit hB hu
  rw [posSignProj_def, negSignProj_def, _root_.Matrix.smul_mul, _root_.Matrix.mul_smul, smul_smul]
  have hexp : (1 - polarFactor B) * (1 + polarFactor B) = 0 := by
    simp only [_root_.Matrix.sub_mul, _root_.Matrix.mul_add, _root_.Matrix.mul_one,
      _root_.Matrix.one_mul, hP2]
    abel
  rw [hexp, smul_zero]

end SignProjectors

/-! ### 2. Unconditional Shifted-Gram Polar Intertwining -/

section ShiftedGramIntertwining

private lemma isHermitian_sub_ofReal_smul_one {𝕜 p : Type*} [RCLike 𝕜] [DecidableEq p]
    {M : Matrix p p 𝕜} (hM : M.IsHermitian) (c : ℝ) :
    (M - (c : 𝕜) • (1 : Matrix p p 𝕜)).IsHermitian := by
  have hc : ((c : 𝕜) • (1 : Matrix p p 𝕜)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_one, RCLike.star_def, RCLike.conj_ofReal]
  exact hM.sub hc

/-- **Shifted-Gram polar factor intertwining**: for any rectangular matrix `A : Matrix m n 𝕜` and
any real shift `c : ℝ`,
`A * polarFactor (Aᴴ * A - (c : 𝕜) • 1) = polarFactor (A * Aᴴ - (c : 𝕜) • 1) * A`. -/
theorem mul_polarFactor_conjTranspose_mul_self_sub_smul {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n 𝕜) (c : ℝ) :
    A * polarFactor (Aᴴ * A - (c : 𝕜) • 1) =
      polarFactor (A * Aᴴ - (c : 𝕜) • 1) * A := by
  have hML : (A * Aᴴ - (c : 𝕜) • (1 : Matrix m m 𝕜)).IsHermitian :=
    isHermitian_sub_ofReal_smul_one (isHermitian_mul_conjTranspose_self A) c
  have hMR : (Aᴴ * A - (c : 𝕜) • (1 : Matrix n n 𝕜)).IsHermitian :=
    isHermitian_sub_ofReal_smul_one (isHermitian_conjTranspose_mul_self A) c
  have hinter :
      (A * Aᴴ - (c : 𝕜) • (1 : Matrix m m 𝕜)) * A =
        A * (Aᴴ * A - (c : 𝕜) • (1 : Matrix n n 𝕜)) := by
    rw [_root_.Matrix.sub_mul, _root_.Matrix.mul_sub, _root_.Matrix.smul_mul,
      _root_.Matrix.mul_smul, _root_.Matrix.one_mul, _root_.Matrix.mul_one,
      _root_.Matrix.mul_assoc]
  rw [IsHermitian.polarFactor_eq_cfc_sign hMR, IsHermitian.polarFactor_eq_cfc_sign hML]
  exact (hML.cfc_mul_eq_mul_cfc hMR hinter Real.sign).symm

/-- Real specialization of shifted-Gram polar factor intertwining:
`A * polarFactor (Aᵀ * A - c • 1) = polarFactor (A * Aᵀ - c • 1) * A`. -/
theorem mul_polarFactor_transpose_mul_self_sub_smul {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) (c : ℝ) :
    A * polarFactor (Aᵀ * A - c • 1) = polarFactor (A * Aᵀ - c • 1) * A := by
  simpa only [conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq] using
    mul_polarFactor_conjTranspose_mul_self_sub_smul A c

end ShiftedGramIntertwining

/-! ### 3. Unconditional Shifted-Gram Polar Formulas for `Matrix.singularValueThreshold` -/

section SoftThresholding

private lemma half_sub_mul_one_add_sign_sq_sub {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) :
    (2 : ℝ)⁻¹ * ((σ - τ) * (1 + Real.sign (σ ^ 2 - τ ^ 2))) = max (σ - τ) 0 := by
  obtain hlt | rfl | hgt := lt_trichotomy σ τ
  · have hneg : σ ^ 2 - τ ^ 2 < 0 := by nlinarith
    rw [Real.sign_of_neg hneg, max_eq_right (sub_nonpos.mpr hlt.le)]
    ring
  · simp
  · have hpos : 0 < σ ^ 2 - τ ^ 2 := by nlinarith
    rw [Real.sign_of_pos hpos, max_eq_left (sub_nonneg.mpr hgt.le)]
    ring

private lemma isSymm_transpose_mul_self_sub_smul {m n : Type*} [Fintype m] [DecidableEq n]
    (A : Matrix m n ℝ) (c : ℝ) :
    (Aᵀ * A - c • (1 : Matrix n n ℝ)).IsSymm := by
  have hHer : (Aᴴ * A - (c : ℝ) • (1 : Matrix n n ℝ)).IsHermitian :=
    isHermitian_sub_ofReal_smul_one (isHermitian_conjTranspose_mul_self A) c
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial,
    conjTranspose_eq_transpose_of_trivial] at hHer

/-- **Unconditional compact-SVD right-Gram polar formula for `Matrix.singularValueThreshold`**:
for any compact orthonormal SVD `A = U * diagonal σ * Vᵀ` (`Uᵀ * U = 1`, `Vᵀ * V = 1`, `0 ≤ σ k`,
including when some `σ k = 0` or `σ k = τ`) and any `0 ≤ τ`,
`singularValueThreshold τ A = (1 / 2) • (A + A * S_R) - (τ / 2) • (U * Vᵀ + (U * Vᵀ) * S_R)`
where `S_R = polarFactor (Aᵀ * A - τ ^ 2 • 1)`. -/
theorem singularValueThreshold_eq_svd_polar_right {m n r : Type*} [Fintype m] [Fintype n]
    [Fintype r] [DecidableEq n] [DecidableEq r] {A : Matrix m n ℝ} {U : Matrix m r ℝ}
    {V : Matrix n r ℝ} {σ : r → ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hσ : ∀ k, 0 ≤ σ k) (hA : A = U * diagonal σ * Vᵀ) {τ : ℝ} (hτ : 0 ≤ τ) :
    singularValueThreshold τ A =
      (2 : ℝ)⁻¹ • (A + A * polarFactor (Aᵀ * A - τ ^ 2 • 1)) -
        (τ / 2) • (U * Vᵀ + (U * Vᵀ) * polarFactor (Aᵀ * A - τ ^ 2 • 1)) := by
  let MR : Matrix n n ℝ := Aᵀ * A - τ ^ 2 • 1
  let DR : Matrix r r ℝ := diagonal (fun k ↦ σ k ^ 2 - τ ^ 2)
  have hMR_symm : MR.IsSymm := isSymm_transpose_mul_self_sub_smul A (τ ^ 2)
  have hMR_herm : MR.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hMR_symm
  have hDR_herm : DR.IsHermitian := by
    dsimp only [IsHermitian, DR]
    rw [conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
  have hgram : Aᵀ * A = V * diagonal (fun k ↦ σ k ^ 2) * Vᵀ := by
    rw [hA, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
    calc
      V * (diagonal σ * Uᵀ) * (U * diagonal σ * Vᵀ)
          = V * diagonal σ * (Uᵀ * U) * diagonal σ * Vᵀ := by simp only [_root_.Matrix.mul_assoc]
      _ = V * (diagonal σ * diagonal σ) * Vᵀ := by
            rw [hU, _root_.Matrix.mul_one]; simp only [_root_.Matrix.mul_assoc]
      _ = V * diagonal (fun k ↦ σ k ^ 2) * Vᵀ := by
            rw [diagonal_mul_diagonal]
            congr 3; funext k; exact (sq (σ k)).symm
  have hinter : MR * V = V * DR := by
    dsimp only [MR, DR]
    rw [_root_.Matrix.sub_mul, hgram, _root_.Matrix.mul_assoc, hV, _root_.Matrix.mul_one,
      _root_.Matrix.smul_mul, _root_.Matrix.one_mul]
    have hVsmul : τ ^ 2 • V = V * (τ ^ 2 • (1 : Matrix r r ℝ)) := by
      rw [_root_.Matrix.mul_smul, _root_.Matrix.mul_one]
    rw [hVsmul, ← _root_.Matrix.mul_sub]
    congr 1
    have h1 : τ ^ 2 • (1 : Matrix r r ℝ) = diagonal (fun _ : r ↦ τ ^ 2) := by
      rw [← diagonal_one, ← diagonal_smul]
      congr 1; funext _; simp
    rw [h1, diagonal_sub]
  have hSR_V : polarFactor MR * V = V * diagonal (fun k ↦ Real.sign (σ k ^ 2 - τ ^ 2)) := by
    rw [IsHermitian.polarFactor_eq_cfc_sign hMR_herm,
      hMR_herm.cfc_mul_eq_mul_cfc hDR_herm hinter Real.sign,
      ← IsHermitian.polarFactor_eq_cfc_sign hDR_herm, polarFactor_diagonal_real]
  have hVt_SR : Vᵀ * polarFactor MR = diagonal (fun k ↦ Real.sign (σ k ^ 2 - τ ^ 2)) * Vᵀ := by
    have htr := congrArg _root_.Matrix.transpose hSR_V
    rw [transpose_mul, transpose_mul, (IsSymm.isSymm_polarFactor hMR_symm).eq,
      diagonal_transpose] at htr
    exact htr
  have hsub_UV : A - τ • (U * Vᵀ) = U * diagonal (fun k ↦ σ k - τ) * Vᵀ := by
    have hτUV : τ • (U * Vᵀ) = U * diagonal (fun _ : r ↦ τ) * Vᵀ := by
      have hdiag : diagonal (fun _ : r ↦ τ) = τ • (1 : Matrix r r ℝ) := by
        rw [← diagonal_one, ← diagonal_smul]
        congr 1; funext _; simp
      rw [hdiag, _root_.Matrix.mul_smul, _root_.Matrix.mul_one, _root_.Matrix.smul_mul]
    rw [hA, hτUV, ← _root_.Matrix.sub_mul, ← _root_.Matrix.mul_sub, diagonal_sub]
  have hfact :
      (2 : ℝ)⁻¹ • (A + A * polarFactor MR) -
          (τ / 2) • (U * Vᵀ + (U * Vᵀ) * polarFactor MR) =
        (2 : ℝ)⁻¹ • ((A - τ • (U * Vᵀ)) * (1 + polarFactor MR)) := by
    have hdiv : τ / 2 = (2 : ℝ)⁻¹ * τ := by ring
    rw [hdiv, mul_smul, ← smul_sub]
    congr 1
    rw [_root_.Matrix.sub_mul, _root_.Matrix.mul_add, _root_.Matrix.mul_one,
      _root_.Matrix.smul_mul, _root_.Matrix.mul_add, _root_.Matrix.mul_one]
  rw [singularValueThreshold_eq_of_svd hU hV hσ hA hτ]
  change _ =
    (2 : ℝ)⁻¹ • (A + A * polarFactor MR) - (τ / 2) • (U * Vᵀ + (U * Vᵀ) * polarFactor MR)
  rw [hfact, hsub_UV, _root_.Matrix.mul_add, _root_.Matrix.mul_one,
    _root_.Matrix.mul_assoc (U * diagonal _) Vᵀ, hVt_SR,
    ← _root_.Matrix.mul_assoc (U * diagonal _) (diagonal _) Vᵀ,
    _root_.Matrix.mul_assoc U (diagonal _) (diagonal _), diagonal_mul_diagonal,
    ← _root_.Matrix.add_mul, ← _root_.Matrix.mul_add, diagonal_add, ← _root_.Matrix.smul_mul,
    ← _root_.Matrix.mul_smul U, ← diagonal_smul]
  congr 2
  rw [diagonal_eq_diagonal_iff]
  intro k
  rw [nonnegVecShrinkage_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hlin :
      σ k - τ + (σ k - τ) * Real.sign (σ k ^ 2 - τ ^ 2) =
        (σ k - τ) * (1 + Real.sign (σ k ^ 2 - τ ^ 2)) := by ring
  rw [hlin, half_sub_mul_one_add_sign_sq_sub (hσ k) hτ]

/-- **Unconditional compact-SVD left-Gram polar formula for `Matrix.singularValueThreshold`**:
for any compact orthonormal SVD `A = U * diagonal σ * Vᵀ` (`Uᵀ * U = 1`, `Vᵀ * V = 1`, `0 ≤ σ k`)
and any `0 ≤ τ`,
`singularValueThreshold τ A = (1 / 2) • (A + S_L * A) - (τ / 2) • (U * Vᵀ + S_L * (U * Vᵀ))`
where `S_L = polarFactor (A * Aᵀ - τ ^ 2 • 1)`. -/
theorem singularValueThreshold_eq_svd_polar_left {m n r : Type*} [Fintype m] [Fintype n]
    [Fintype r] [DecidableEq m] [DecidableEq n] [DecidableEq r] {A : Matrix m n ℝ}
    {U : Matrix m r ℝ} {V : Matrix n r ℝ} {σ : r → ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hσ : ∀ k, 0 ≤ σ k) (hA : A = U * diagonal σ * Vᵀ) {τ : ℝ} (hτ : 0 ≤ τ) :
    singularValueThreshold τ A =
      (2 : ℝ)⁻¹ • (A + polarFactor (A * Aᵀ - τ ^ 2 • 1) * A) -
        (τ / 2) • (U * Vᵀ + polarFactor (A * Aᵀ - τ ^ 2 • 1) * (U * Vᵀ)) := by
  have hAt : Aᵀ = V * diagonal σ * Uᵀ := by
    conv_lhs => rw [hA]
    rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
      _root_.Matrix.mul_assoc]
  have hdual := congrArg _root_.Matrix.transpose
    (singularValueThreshold_eq_svd_polar_right hV hU hσ hAt hτ)
  have hSL_symm : (polarFactor (A * Aᵀ - τ ^ 2 • (1 : Matrix m m ℝ))).IsSymm :=
    IsSymm.isSymm_polarFactor (isSymm_transpose_mul_self_sub_smul Aᵀ (τ ^ 2))
  simp only [← singularValueThreshold_transpose, transpose_transpose, transpose_sub,
    transpose_smul, transpose_add, transpose_mul] at hdual
  rw [hSL_symm.eq] at hdual
  exact hdual

/-- **Unconditional right-Gram polar formula for `Matrix.singularValueThreshold`**: for every
`A : Matrix m n ℝ` and `0 ≤ τ` (including when `τ` is a singular value of `A` or `A` is
rank-deficient),
`singularValueThreshold τ A = (1 / 2) • (A + A * S_R) - (τ / 2) • (P + P * S_R)` where
`P = polarFactor A` and `S_R = polarFactor (Aᵀ * A - τ ^ 2 • 1)`. -/
theorem singularValueThreshold_eq_polarFactor_right {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    singularValueThreshold τ A =
      (2 : ℝ)⁻¹ • (A + A * polarFactor (Aᵀ * A - τ ^ 2 • 1)) -
        (τ / 2) • (polarFactor A + polarFactor A * polarFactor (Aᵀ * A - τ ^ 2 • 1)) := by
  obtain ⟨U, V, σ, hU, hV, hσ, hA⟩ := exists_compactSVD_pos A
  rw [polarFactor_eq_mul_transpose_of_real_svd_pos hU hV hσ hA]
  exact singularValueThreshold_eq_svd_polar_right hU hV (fun k ↦ (hσ k).le) hA hτ

/-- **Unconditional left-Gram polar formula for `Matrix.singularValueThreshold`**: for every
`A : Matrix m n ℝ` and `0 ≤ τ`,
`singularValueThreshold τ A = (1 / 2) • (A + S_L * A) - (τ / 2) • (P + S_L * P)` where
`P = polarFactor A` and `S_L = polarFactor (A * Aᵀ - τ ^ 2 • 1)`. -/
theorem singularValueThreshold_eq_polarFactor_left {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    singularValueThreshold τ A =
      (2 : ℝ)⁻¹ • (A + polarFactor (A * Aᵀ - τ ^ 2 • 1) * A) -
        (τ / 2) • (polarFactor A + polarFactor (A * Aᵀ - τ ^ 2 • 1) * polarFactor A) := by
  have hdual := congrArg _root_.Matrix.transpose (singularValueThreshold_eq_polarFactor_right Aᵀ hτ)
  have hSL_symm : (polarFactor (A * Aᵀ - τ ^ 2 • (1 : Matrix m m ℝ))).IsSymm :=
    IsSymm.isSymm_polarFactor (isSymm_transpose_mul_self_sub_smul Aᵀ (τ ^ 2))
  simp only [← singularValueThreshold_transpose, polarFactor_transpose, transpose_transpose,
    transpose_sub, transpose_smul, transpose_add, transpose_mul] at hdual
  rw [hSL_symm.eq] at hdual
  exact hdual

/-- Factored right `posSignProj` representation of `Matrix.singularValueThreshold` for `0 ≤ τ`:
`singularValueThreshold τ A = (A - τ • polarFactor A) * posSignProj (Aᵀ * A - τ ^ 2 • 1)`. -/
theorem singularValueThreshold_eq_sub_polarFactor_mul_posSignProj {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    singularValueThreshold τ A =
      (A - τ • polarFactor A) * posSignProj (Aᵀ * A - τ ^ 2 • 1) := by
  have hdiv : τ / 2 = (2 : ℝ)⁻¹ * τ := by ring
  rw [singularValueThreshold_eq_polarFactor_right A hτ, posSignProj_def, _root_.Matrix.mul_smul,
    _root_.Matrix.sub_mul, _root_.Matrix.mul_add, _root_.Matrix.mul_one, _root_.Matrix.smul_mul,
    _root_.Matrix.mul_add, _root_.Matrix.mul_one, smul_sub, smul_smul, hdiv]

/-- Factored left `posSignProj` representation of `Matrix.singularValueThreshold` for `0 ≤ τ`:
`singularValueThreshold τ A = posSignProj (A * Aᵀ - τ ^ 2 • 1) * (A - τ • polarFactor A)`. -/
theorem singularValueThreshold_eq_posSignProj_mul_sub_polarFactor {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    singularValueThreshold τ A =
      posSignProj (A * Aᵀ - τ ^ 2 • 1) * (A - τ • polarFactor A) := by
  have hdiv : τ / 2 = (2 : ℝ)⁻¹ * τ := by ring
  rw [singularValueThreshold_eq_polarFactor_left A hτ, posSignProj_def, _root_.Matrix.smul_mul,
    _root_.Matrix.mul_sub, _root_.Matrix.add_mul, _root_.Matrix.one_mul, _root_.Matrix.mul_smul,
    _root_.Matrix.add_mul, _root_.Matrix.one_mul, smul_sub, smul_smul, hdiv]

end SoftThresholding

/-! ### 4. Shifted-Gram Polar Formulas for `Matrix.truncSvdProj` and `Matrix.truncSvdTol` -/

section TruncSvdPolar

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- For `0 < τ`, `τ` is not a positive singular value of `A` if and only if `τ ^ 2` does not lie
in the real spectrum of `Aᴴ * A`. -/
theorem notMem_posSingularValueSet_iff_sq_notMem_spectrum {A : Matrix m n 𝕜} {τ : ℝ}
    (hτ : 0 < τ) :
    τ ∉ A.posSingularValueSet ↔ τ ^ 2 ∉ spectrum ℝ (Aᴴ * A) :=
  not_congr (A.mem_posSingularValueSet_iff_sq_mem_spectrum hτ)

/-- If `0 < τ` and `τ ^ 2 ∉ spectrum ℝ (Aᴴ * A)`, the positive sign projector of the shifted Gram
matrix `Aᴴ * A - τ ^ 2 • 1` equals the right singular spectral projector `A.truncSvdProj τ`. -/
theorem posSignProj_conjTranspose_mul_self_sub_sq_eq_truncSvdProj_of_notMem_spectrum
    {A : Matrix m n 𝕜} {τ : ℝ} (hτ : 0 < τ) (hspec : τ ^ 2 ∉ spectrum ℝ (Aᴴ * A)) :
    posSignProj (Aᴴ * A - ((τ ^ 2 : ℝ) : 𝕜) • 1) = A.truncSvdProj τ := by
  let G : Matrix n n 𝕜 := Aᴴ * A
  have hGp : G.PosSemidef := posSemidef_conjTranspose_mul_self A
  have hG : G.IsHermitian := hGp.isHermitian
  have hM : (G - ((τ ^ 2 : ℝ) : 𝕜) • (1 : Matrix n n 𝕜)).IsHermitian :=
    isHermitian_sub_ofReal_smul_one hG (τ ^ 2)
  have hshift_cfc :
      cfc (fun s : ℝ ↦ s - τ ^ 2) G = G - ((τ ^ 2 : ℝ) : 𝕜) • (1 : Matrix n n 𝕜) := by
    rw [cfc_sub (fun s : ℝ ↦ s) (fun _ : ℝ ↦ τ ^ 2) G
        (G.finite_real_spectrum.continuousOn _) (G.finite_real_spectrum.continuousOn _),
      cfc_id' ℝ G hG.isSelfAdjoint, cfc_const (τ ^ 2) G hG.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  let φ : ℝ → ℝ := fun t ↦ (1 + Real.sign t) / 2
  have hcomp :
      cfc φ (G - ((τ ^ 2 : ℝ) : 𝕜) • (1 : Matrix n n 𝕜)) =
        cfc (fun s : ℝ ↦ φ (s - τ ^ 2)) G := by
    rw [← hshift_cfc]
    exact (cfc_comp' φ (fun s : ℝ ↦ s - τ ^ 2) G
      ((G.finite_real_spectrum.image _).continuousOn _)
      (G.finite_real_spectrum.continuousOn _) hG.isSelfAdjoint).symm
  change posSignProj (G - ((τ ^ 2 : ℝ) : 𝕜) • (1 : Matrix n n 𝕜)) = A.truncSvdProj τ
  rw [IsHermitian.posSignProj_eq_cfc hM, hcomp, truncSvdProj_def]
  refine cfc_congr fun s hs ↦ ?_
  have hs_ne : s ≠ τ ^ 2 := fun heq ↦ hspec (heq ▸ hs)
  rw [max_eq_left hτ.le]
  dsimp only [φ]
  rcases lt_or_gt_of_ne hs_ne with hlt | hgt
  · have hneg : s - τ ^ 2 < 0 := sub_neg.mpr hlt
    have hnot : ¬ (0 < s ∧ τ ^ 2 ≤ s) := fun h ↦ not_lt_of_ge h.2 hlt
    rw [Real.sign_of_neg hneg, ite_eq_right hnot]
    norm_num
  · have hpos : 0 < s - τ ^ 2 := sub_pos.mpr hgt
    have hs_pos : 0 < s := lt_trans (sq_pos_of_pos hτ) hgt
    have hcond : 0 < s ∧ τ ^ 2 ≤ s := ⟨hs_pos, hgt.le⟩
    rw [Real.sign_of_pos hpos, ite_eq_left hcond]
    norm_num

/-- **Shifted-Gram sign-projector formula for `Matrix.truncSvdProj`**: if `0 < τ` and
`τ ∉ A.posSingularValueSet`, then
`posSignProj (Aᴴ * A - τ ^ 2 • 1) = A.truncSvdProj τ`. -/
theorem posSignProj_conjTranspose_mul_self_sub_sq_eq_truncSvdProj {A : Matrix m n 𝕜} {τ : ℝ}
    (hτ : 0 < τ) (hnot : τ ∉ A.posSingularValueSet) :
    posSignProj (Aᴴ * A - ((τ ^ 2 : ℝ) : 𝕜) • 1) = A.truncSvdProj τ :=
  posSignProj_conjTranspose_mul_self_sub_sq_eq_truncSvdProj_of_notMem_spectrum hτ
    ((notMem_posSingularValueSet_iff_sq_notMem_spectrum hτ).mp hnot)

/-- **Right-Gram polar formula for `Matrix.truncSvdTol`**: if `0 < τ` and
`τ ∉ A.posSingularValueSet`, then
`A.truncSvdTol τ = (2 : 𝕜)⁻¹ • (A + A * polarFactor (Aᴴ * A - τ ^ 2 • 1))`. -/
theorem truncSvdTol_eq_polarFactor_right {A : Matrix m n 𝕜} {τ : ℝ}
    (hτ : 0 < τ) (hnot : τ ∉ A.posSingularValueSet) :
    A.truncSvdTol τ =
      (2 : 𝕜)⁻¹ • (A + A * polarFactor (Aᴴ * A - ((τ ^ 2 : ℝ) : 𝕜) • 1)) := by
  rw [truncSvdTol_def, ← posSignProj_conjTranspose_mul_self_sub_sq_eq_truncSvdProj hτ hnot,
    posSignProj_def, _root_.Matrix.mul_smul, _root_.Matrix.mul_add, _root_.Matrix.mul_one]

/-- **Left-Gram polar formula for `Matrix.truncSvdTol`**: if `0 < τ` and
`τ ∉ A.posSingularValueSet`, then
`A.truncSvdTol τ = (2 : 𝕜)⁻¹ • (A + polarFactor (A * Aᴴ - τ ^ 2 • 1) * A)`. -/
theorem truncSvdTol_eq_polarFactor_left [DecidableEq m] {A : Matrix m n 𝕜} {τ : ℝ}
    (hτ : 0 < τ) (hnot : τ ∉ A.posSingularValueSet) :
    A.truncSvdTol τ =
      (2 : 𝕜)⁻¹ • (A + polarFactor (A * Aᴴ - ((τ ^ 2 : ℝ) : 𝕜) • 1) * A) := by
  rw [truncSvdTol_eq_polarFactor_right hτ hnot, mul_polarFactor_conjTranspose_mul_self_sub_smul]

/-- Right-Gram polar formula for `Matrix.truncSvdTol` under `τ ^ 2 ∉ spectrum ℝ (Aᴴ * A)`. -/
theorem truncSvdTol_eq_polarFactor_right_of_notMem_spectrum {A : Matrix m n 𝕜} {τ : ℝ}
    (hτ : 0 < τ) (hspec : τ ^ 2 ∉ spectrum ℝ (Aᴴ * A)) :
    A.truncSvdTol τ =
      (2 : 𝕜)⁻¹ • (A + A * polarFactor (Aᴴ * A - ((τ ^ 2 : ℝ) : 𝕜) • 1)) :=
  truncSvdTol_eq_polarFactor_right hτ
    ((notMem_posSingularValueSet_iff_sq_notMem_spectrum hτ).mpr hspec)

/-- Left-Gram polar formula for `Matrix.truncSvdTol` under `τ ^ 2 ∉ spectrum ℝ (Aᴴ * A)`. -/
theorem truncSvdTol_eq_polarFactor_left_of_notMem_spectrum [DecidableEq m] {A : Matrix m n 𝕜}
    {τ : ℝ} (hτ : 0 < τ) (hspec : τ ^ 2 ∉ spectrum ℝ (Aᴴ * A)) :
    A.truncSvdTol τ =
      (2 : 𝕜)⁻¹ • (A + polarFactor (A * Aᴴ - ((τ ^ 2 : ℝ) : 𝕜) • 1) * A) :=
  truncSvdTol_eq_polarFactor_left hτ
    ((notMem_posSingularValueSet_iff_sq_notMem_spectrum hτ).mpr hspec)

end TruncSvdPolar

/-! ### 5. Spectral-Gap Polar Formulas for `Matrix.truncatedSVD` -/

section SpectralGapTruncatedSVD

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

private lemma notMem_posSingularValueSet_of_gap {A : Matrix m n 𝕜} {r : ℕ} {τ : ℝ}
    (hr : 1 ≤ r) (hlo : (toEuclideanLin A).singularValues r < τ)
    (hhi : τ < (toEuclideanLin A).singularValues (r - 1)) :
    τ ∉ A.posSingularValueSet := by
  rintro ⟨_, i, rfl⟩
  by_cases hir : i < r
  · have hle : i ≤ r - 1 := by omega
    exact not_lt_of_ge ((toEuclideanLin A).singularValues_antitone hle) hhi
  · have hge : r ≤ i := not_lt.mp hir
    exact not_lt_of_ge ((toEuclideanLin A).singularValues_antitone hge) hlo

/-- **Spectral-gap right-Gram polar formula for `Matrix.truncatedSVD`**: whenever `1 ≤ r` and
`σ_r(A) < τ < σ_{r - 1}(A)`,
`A.truncatedSVD r = (2 : 𝕜)⁻¹ • (A + A * polarFactor (Aᴴ * A - τ ^ 2 • 1))`. -/
theorem truncatedSVD_eq_polarFactor_right (A : Matrix m n 𝕜) {r : ℕ} {τ : ℝ}
    (hr : 1 ≤ r) (hlo : (toEuclideanLin A).singularValues r < τ)
    (hhi : τ < (toEuclideanLin A).singularValues (r - 1)) :
    A.truncatedSVD r =
      (2 : 𝕜)⁻¹ • (A + A * polarFactor (Aᴴ * A - ((τ ^ 2 : ℝ) : 𝕜) • 1)) := by
  have hτ : 0 < τ := lt_of_le_of_lt ((toEuclideanLin A).singularValues_nonneg r) hlo
  have hnot : τ ∉ A.posSingularValueSet := notMem_posSingularValueSet_of_gap hr hlo hhi
  have hge : ∀ i : ℕ, i < r → τ ≤ (toEuclideanLin A).singularValues i := fun i hi ↦ by
    have hle : i ≤ r - 1 := by omega
    exact hhi.le.trans ((toEuclideanLin A).singularValues_antitone hle)
  rw [← A.truncSvdTol_eq_truncatedSVD hge hlo, truncSvdTol_eq_polarFactor_right hτ hnot]

/-- **Spectral-gap left-Gram polar formula for `Matrix.truncatedSVD`**: whenever `1 ≤ r` and
`σ_r(A) < τ < σ_{r - 1}(A)`,
`A.truncatedSVD r = (2 : 𝕜)⁻¹ • (A + polarFactor (A * Aᴴ - τ ^ 2 • 1) * A)`. -/
theorem truncatedSVD_eq_polarFactor_left [DecidableEq m] (A : Matrix m n 𝕜) {r : ℕ} {τ : ℝ}
    (hr : 1 ≤ r) (hlo : (toEuclideanLin A).singularValues r < τ)
    (hhi : τ < (toEuclideanLin A).singularValues (r - 1)) :
    A.truncatedSVD r =
      (2 : 𝕜)⁻¹ • (A + polarFactor (A * Aᴴ - ((τ ^ 2 : ℝ) : 𝕜) • 1) * A) := by
  rw [truncatedSVD_eq_polarFactor_right A hr hlo hhi,
    mul_polarFactor_conjTranspose_mul_self_sub_smul]

/-- Real right-Gram polar formula for `Matrix.truncatedSVD` across a strict singular-value gap. -/
theorem truncatedSVD_eq_polarFactor_transpose_right (A : Matrix m n ℝ) {r : ℕ} {τ : ℝ}
    (hr : 1 ≤ r) (hlo : (toEuclideanLin A).singularValues r < τ)
    (hhi : τ < (toEuclideanLin A).singularValues (r - 1)) :
    A.truncatedSVD r = (2 : ℝ)⁻¹ • (A + A * polarFactor (Aᵀ * A - τ ^ 2 • 1)) := by
  simpa only [conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq] using
    truncatedSVD_eq_polarFactor_right A hr hlo hhi

/-- Real left-Gram polar formula for `Matrix.truncatedSVD` across a strict singular-value gap. -/
theorem truncatedSVD_eq_polarFactor_transpose_left [DecidableEq m] (A : Matrix m n ℝ) {r : ℕ}
    {τ : ℝ} (hr : 1 ≤ r) (hlo : (toEuclideanLin A).singularValues r < τ)
    (hhi : τ < (toEuclideanLin A).singularValues (r - 1)) :
    A.truncatedSVD r = (2 : ℝ)⁻¹ • (A + polarFactor (A * Aᵀ - τ ^ 2 • 1) * A) := by
  simpa only [conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq] using
    truncatedSVD_eq_polarFactor_left A hr hlo hhi

/-- Zero-rank polar formula for `Matrix.truncatedSVD 0` whenever `σ_0(A) < τ`. -/
theorem truncatedSVD_zero_eq_polarFactor_right (A : Matrix m n 𝕜) {τ : ℝ}
    (hlo : (toEuclideanLin A).singularValues 0 < τ) :
    A.truncatedSVD 0 =
      (2 : 𝕜)⁻¹ • (A + A * polarFactor (Aᴴ * A - ((τ ^ 2 : ℝ) : 𝕜) • 1)) := by
  have hτ : 0 < τ := lt_of_le_of_lt ((toEuclideanLin A).singularValues_nonneg 0) hlo
  have hnot : τ ∉ A.posSingularValueSet := by
    rintro ⟨_, i, rfl⟩
    exact not_lt_of_ge ((toEuclideanLin A).singularValues_antitone (Nat.zero_le i)) hlo
  rw [← A.truncSvdTol_eq_truncatedSVD (fun _ hi ↦ absurd hi (Nat.not_lt_zero _)) hlo,
    truncSvdTol_eq_polarFactor_right hτ hnot]

/-- Zero-rank left-Gram polar formula for `Matrix.truncatedSVD 0` whenever `σ_0(A) < τ`. -/
theorem truncatedSVD_zero_eq_polarFactor_left [DecidableEq m] (A : Matrix m n 𝕜) {τ : ℝ}
    (hlo : (toEuclideanLin A).singularValues 0 < τ) :
    A.truncatedSVD 0 =
      (2 : 𝕜)⁻¹ • (A + polarFactor (A * Aᴴ - ((τ ^ 2 : ℝ) : 𝕜) • 1) * A) := by
  rw [truncatedSVD_zero_eq_polarFactor_right A hlo,
    mul_polarFactor_conjTranspose_mul_self_sub_smul]

end SpectralGapTruncatedSVD

/-! ### 6. Indefinite `Fin 2` Witness for `posSignProj` -/

section Witness

/-- On `2 × 2` real matrices, the indefinite symmetric matrix `diagonal ![2, -3]` has positive
sign projector `diagonal ![1, 0]`. -/
theorem posSignProj_diag_two_neg_three_fin_two :
    posSignProj (diagonal ![2, (-3 : ℝ)]) = diagonal ![1, (0 : ℝ)] := by
  rw [posSignProj_diagonal_real]
  congr 1
  ext i
  fin_cases i
  · simp [Real.sign_of_pos (by norm_num : (0 : ℝ) < 2)]
  · simp [Real.sign_of_neg (by norm_num : (-3 : ℝ) < 0)]

end Witness

end PaperLib.Matrix
