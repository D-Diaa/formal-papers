module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.SymplecticGroup

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The Free Metaplectic Transformation on Euclidean Space

This module develops the classical free metaplectic transformation (FMT), also known as the
$N$-dimensional non-separable linear canonical transform, on `EuclideanSpace ℝ ι` associated with a
free symplectic matrix `M : Matrix.symplecticGroup ι ℝ` whose upper-right block `B` is invertible
(`det B ≠ 0`), following Folland (*Harmonic Analysis in Phase Space*, 1989), de Gosson (*Symplectic
Geometry and Quantum Mechanics*, 2006), and Healy–Kutay–Ozaktas–Sheridan (*Linear Canonical
Transforms*, 2016).

## Main declarations

* **Symplectic block identities and free symplectic matrices** (`namespace Fourier`):
  `Fourier.IsFreeSymplectic`, `Fourier.isFreeSymplectic_iff`, `Fourier.IsFreeSymplectic.inv`,
  `Fourier.symplecticGroup_fromBlocks_mem_iff_row`, `Fourier.symplecticGroup_inv_eq_fromBlocks`,
  `Fourier.symplecticGroup_inv_toBlocks₁₁`, `Fourier.symplecticGroup_inv_toBlocks₁₂`,
  `Fourier.symplecticGroup_inv_toBlocks₂₁`, `Fourier.symplecticGroup_inv_toBlocks₂₂`,
  `Fourier.isSymm_inv_mul_blockA`, `Fourier.isSymm_blockD_mul_inv`,
  `Fourier.inner_toEuclideanLin_transpose`.
* **Linear change of variables on `EuclideanSpace ℝ ι`**:
  `Fourier.integral_comp_toEuclideanLin`, `Fourier.integral_comp_inv_toEuclideanLin`,
  `Fourier.integrable_comp_toEuclideanLin_iff`.
* **Free metaplectic kernel and transform**:
  `Fourier.chirpFactor`, `Fourier.freeMetaplecticKernel`, `Fourier.freeMetaplecticTransform`,
  `Fourier.norm_freeMetaplecticKernel`, `Fourier.freeMetaplecticKernel_inv`,
  `Fourier.freeMetaplecticTransform_eq_fourier`, `Fourier.freeMetaplecticTransform_add`,
  `Fourier.freeMetaplecticTransform_const_smul`, `Fourier.norm_freeMetaplecticTransform_le`,
  `Fourier.continuous_freeMetaplecticTransform`,
  `Fourier.integrable_freeMetaplecticTransform_iff_fourier`.
* **Inversion theorem**:
  `Fourier.freeMetaplecticTransform_inv_left`, `Fourier.freeMetaplecticTransform_inv_left_eq`,
  `Fourier.freeMetaplecticTransform_inv_right`, `Fourier.freeMetaplecticTransform_inv_right_eq`.
* **Standard symplectic specializations**:
  `Fourier.fourierSymplectic`, `Fourier.freeMetaplecticTransform_fourierSymplectic`,
  `Fourier.freeMetaplecticTransform_fourierSymplectic_inv`,
  `Fourier.diagonalSymplectic`, `Fourier.frftSymplectic`, `Fourier.fresnelSymplectic`.
* **Non-vacuity witnesses**:
  `Fourier.freeMetaplecticTransform_fourierSymplectic_gaussian`,
  `Fourier.fresnelShearSymplectic`, `Fourier.freeMetaplecticTransform_fresnelShear_chirpGaussian`.
-/

public section
noncomputable section

open Matrix MeasureTheory Complex
open scoped FourierTransform InnerProductSpace

namespace Fourier

section SymplecticBlocks

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Row-block characterization of membership in `Matrix.symplecticGroup ι ℝ`:
`fromBlocks A B C D ∈ Sp(2N, ℝ)` iff `A Bᵀ = B Aᵀ`, `C Dᵀ = D Cᵀ`, and `A Dᵀ - B Cᵀ = 1`. -/
theorem symplecticGroup_fromBlocks_mem_iff_row {A B C D : Matrix ι ι ℝ} :
    fromBlocks A B C D ∈ symplecticGroup ι ℝ ↔
      A * Bᵀ = B * Aᵀ ∧ C * Dᵀ = D * Cᵀ ∧ A * Dᵀ - B * Cᵀ = 1 := by
  rw [SymplecticGroup.mem_iff, J, fromBlocks_multiply, fromBlocks_transpose, fromBlocks_multiply]
  simp only [mul_zero, mul_one, mul_neg, zero_add, add_zero, neg_mul, ← sub_eq_add_neg,
    fromBlocks_inj, sub_eq_zero]
  constructor
  · rintro ⟨h1, h2, _, h4⟩
    refine ⟨h1.symm, h4.symm, ?_⟩
    have h2' : B * Cᵀ - A * Dᵀ = -1 := by simpa [sub_eq_add_neg] using h2
    have := congrArg Neg.neg h2'
    simpa [neg_sub] using this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1.symm, ?_, ?_, h2.symm⟩
    · have := congrArg Neg.neg h3
      simpa [neg_sub, sub_eq_add_neg] using this
    · have h3t := congrArg Matrix.transpose h3
      simpa [transpose_sub, transpose_mul, transpose_one] using h3t

/-- Block decomposition of the inverse of a symplectic matrix:
`M⁻¹ = fromBlocks M₂₂ᵀ (-M₁₂ᵀ) (-M₂₁ᵀ) M₁₁ᵀ`. -/
theorem symplecticGroup_inv_eq_fromBlocks (M : symplecticGroup ι ℝ) :
    (↑M⁻¹ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) =
      fromBlocks ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₂₂ᵀ
        (-((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂ᵀ)
        (-((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₂₁ᵀ)
        ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₁ᵀ := by
  have hM : (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) =
      fromBlocks (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).toBlocks₁₁
        (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).toBlocks₁₂
        (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).toBlocks₂₁
        (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).toBlocks₂₂ :=
    (fromBlocks_toBlocks _).symm
  rw [SymplecticGroup.coe_inv, hM, J, fromBlocks_neg, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply]
  simp

/-- Upper-left block of `M⁻¹` for a symplectic matrix `M`: `(M⁻¹)₁₁ = M₂₂ᵀ`. -/
@[scoped simp]
theorem symplecticGroup_inv_toBlocks₁₁ (M : symplecticGroup ι ℝ) :
    ((↑M⁻¹ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₁ =
      ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₂₂ᵀ := by
  rw [symplecticGroup_inv_eq_fromBlocks]; simp

/-- Upper-right block of `M⁻¹` for a symplectic matrix `M`: `(M⁻¹)₁₂ = -M₁₂ᵀ`. -/
@[scoped simp]
theorem symplecticGroup_inv_toBlocks₁₂ (M : symplecticGroup ι ℝ) :
    ((↑M⁻¹ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂ =
      -((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂ᵀ := by
  rw [symplecticGroup_inv_eq_fromBlocks]; simp

/-- Lower-left block of `M⁻¹` for a symplectic matrix `M`: `(M⁻¹)₂₁ = -M₂₁ᵀ`. -/
@[scoped simp]
theorem symplecticGroup_inv_toBlocks₂₁ (M : symplecticGroup ι ℝ) :
    ((↑M⁻¹ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₂₁ =
      -((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₂₁ᵀ := by
  rw [symplecticGroup_inv_eq_fromBlocks]; simp

/-- Lower-right block of `M⁻¹` for a symplectic matrix `M`: `(M⁻¹)₂₂ = M₁₁ᵀ`. -/
@[scoped simp]
theorem symplecticGroup_inv_toBlocks₂₂ (M : symplecticGroup ι ℝ) :
    ((↑M⁻¹ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₂₂ =
      ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₁ᵀ := by
  rw [symplecticGroup_inv_eq_fromBlocks]; simp

/-- A symplectic matrix `M = [[A, B], [C, D]]` is *free* when its upper-right block `B` is
invertible (`det B ≠ 0`). -/
def IsFreeSymplectic (M : symplecticGroup ι ℝ) : Prop :=
  ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂.det ≠ 0

/-- Unfolding characterization of `Fourier.IsFreeSymplectic`. -/
@[simp]
theorem isFreeSymplectic_iff (M : symplecticGroup ι ℝ) :
    IsFreeSymplectic M ↔ ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂.det ≠ 0 := by
  rfl

/-- The upper-right block of a free symplectic matrix has unit determinant. -/
theorem IsFreeSymplectic.isUnit_det {M : symplecticGroup ι ℝ} (hM : IsFreeSymplectic M) :
    IsUnit ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂.det :=
  isUnit_iff_ne_zero.mpr hM

/-- The inverse of a free symplectic matrix is again free symplectic. -/
theorem IsFreeSymplectic.inv {M : symplecticGroup ι ℝ} (hM : IsFreeSymplectic M) :
    IsFreeSymplectic M⁻¹ := by
  rw [isFreeSymplectic_iff, symplecticGroup_inv_toBlocks₁₂, det_neg, det_transpose]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hM

/-- For a free symplectic matrix `M = [[A, B], [C, D]]`, the matrix `B⁻¹ * A` is symmetric,
i.e. `(B⁻¹ * A)ᵀ = B⁻¹ * A` (equivalently `Aᵀ * B⁻¹ᵀ = B⁻¹ * A`). -/
theorem isSymm_inv_mul_blockA {M : symplecticGroup ι ℝ} (hM : IsFreeSymplectic M) :
    (((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂⁻¹ *
      ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₁)ᵀ =
      ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂⁻¹ *
        ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₁ := by
  set A := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₁
  set B := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂
  set C := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₂₁
  set D := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₂₂
  have hmem : fromBlocks A B C D ∈ symplecticGroup ι ℝ := by
    rw [fromBlocks_toBlocks]; exact M.2
  have hAB : A * Bᵀ = B * Aᵀ := (symplecticGroup_fromBlocks_mem_iff_row.mp hmem).1
  have huB : IsUnit B.det := hM.isUnit_det
  have huBT : IsUnit Bᵀ.det := by rwa [det_transpose]
  rw [transpose_mul, transpose_nonsing_inv]
  calc
    Aᵀ * Bᵀ⁻¹ = (B⁻¹ * B) * (Aᵀ * Bᵀ⁻¹) := by rw [nonsing_inv_mul _ huB, Matrix.one_mul]
    _ = B⁻¹ * (B * Aᵀ) * Bᵀ⁻¹ := by simp only [Matrix.mul_assoc]
    _ = B⁻¹ * (A * Bᵀ) * Bᵀ⁻¹ := by rw [← hAB]
    _ = B⁻¹ * A * (Bᵀ * Bᵀ⁻¹) := by simp only [Matrix.mul_assoc]
    _ = B⁻¹ * A := by rw [mul_nonsing_inv _ huBT, Matrix.mul_one]

/-- For a free symplectic matrix `M = [[A, B], [C, D]]`, the matrix `D * B⁻¹` is symmetric,
i.e. `(D * B⁻¹)ᵀ = D * B⁻¹` (equivalently `B⁻¹ᵀ * Dᵀ = D * B⁻¹`). -/
theorem isSymm_blockD_mul_inv {M : symplecticGroup ι ℝ} (hM : IsFreeSymplectic M) :
    (((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₂₂ *
      ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂⁻¹)ᵀ =
      ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₂₂ *
        ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂⁻¹ := by
  set A := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₁
  set B := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂
  set C := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₂₁
  set D := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₂₂
  have hmem : fromBlocks A B C D ∈ symplecticGroup ι ℝ := by
    rw [fromBlocks_toBlocks]; exact M.2
  have hBD : Bᵀ * D = Dᵀ * B := (SymplecticGroup.fromBlocks_mem_iff.mp hmem).2.1
  have huB : IsUnit B.det := hM.isUnit_det
  have huBT : IsUnit Bᵀ.det := by rwa [det_transpose]
  rw [transpose_mul, transpose_nonsing_inv]
  calc
    Bᵀ⁻¹ * Dᵀ = (Bᵀ⁻¹ * Dᵀ) * (B * B⁻¹) := by rw [mul_nonsing_inv _ huB, Matrix.mul_one]
    _ = Bᵀ⁻¹ * (Dᵀ * B) * B⁻¹ := by simp only [Matrix.mul_assoc]
    _ = Bᵀ⁻¹ * (Bᵀ * D) * B⁻¹ := by rw [← hBD]
    _ = (Bᵀ⁻¹ * Bᵀ) * (D * B⁻¹) := by simp only [Matrix.mul_assoc]
    _ = D * B⁻¹ := by rw [nonsing_inv_mul _ huBT, Matrix.one_mul]

/-- Adjoint identity for real matrix actions on `EuclideanSpace ℝ ι`:
`⟪t, P.toEuclideanLin u⟫_ℝ = ⟪u, Pᵀ.toEuclideanLin t⟫_ℝ`. -/
theorem inner_toEuclideanLin_transpose (P : Matrix ι ι ℝ) (t u : EuclideanSpace ℝ ι) :
    ⟪t, P.toEuclideanLin u⟫_ℝ = ⟪u, Pᵀ.toEuclideanLin t⟫_ℝ := by
  have hadj : Pᵀ.toEuclideanLin = P.toEuclideanLin.adjoint := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint P
  rw [hadj, LinearMap.adjoint_inner_right, real_inner_comm]

end SymplecticBlocks

section LinearChangeOfVariables

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma det_toEuclideanLin (P : Matrix ι ι ℝ) :
    LinearMap.det P.toEuclideanLin = P.det := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

private lemma toEuclideanLin_one (u : EuclideanSpace ℝ ι) :
    (1 : Matrix ι ι ℝ).toEuclideanLin u = u := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  ext i
  simp

private lemma toEuclideanLin_mul (P Q : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) :
    (P * Q).toEuclideanLin u = P.toEuclideanLin (Q.toEuclideanLin u) := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.toLpLin_apply, Matrix.toLpLin_apply]
  ext i
  simp [Matrix.mulVec_mulVec]

private def toEuclideanLinearEquiv {P : Matrix ι ι ℝ} (hP : P.det ≠ 0) :
    EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ ι where
  toLinearMap := P.toEuclideanLin
  invFun := P⁻¹.toEuclideanLin
  left_inv x := by
    change P⁻¹.toEuclideanLin (P.toEuclideanLin x) = x
    rw [← toEuclideanLin_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hP), toEuclideanLin_one]
  right_inv x := by
    change P.toEuclideanLin (P⁻¹.toEuclideanLin x) = x
    rw [← toEuclideanLin_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP), toEuclideanLin_one]

/-- Change of variables in Bochner integration on `EuclideanSpace ℝ ι` under an invertible matrix
`P`: `∫ x, h (P.toEuclideanLin x) = |P.det|⁻¹ • ∫ y, h y`. -/
theorem integral_comp_toEuclideanLin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Matrix ι ι ℝ} (hP : P.det ≠ 0) (h : EuclideanSpace ℝ ι → E) :
    ∫ x : EuclideanSpace ℝ ι, h (P.toEuclideanLin x) =
      |P.det|⁻¹ • ∫ y : EuclideanSpace ℝ ι, h y := by
  have hlin : LinearMap.det P.toEuclideanLin ≠ 0 := by rwa [det_toEuclideanLin]
  let eC : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι :=
    (toEuclideanLinearEquiv hP).toContinuousLinearEquiv
  have hfun : (eC : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) = P.toEuclideanLin := rfl
  have hmap : Measure.map eC volume = ENNReal.ofReal |P.det|⁻¹ • volume := by
    rw [hfun]
    have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar
      (volume : Measure (EuclideanSpace ℝ ι)) hlin
    simpa [det_toEuclideanLin, abs_inv] using hm
  calc
    ∫ x, h (P.toEuclideanLin x) = ∫ x, h (eC x) := rfl
    _ = ∫ y, h y ∂(Measure.map eC volume) :=
      (integral_map_equiv eC.toHomeomorph.toMeasurableEquiv h).symm
    _ = |P.det|⁻¹ • ∫ y, h y := by
      rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _))]

/-- Change of variables in Bochner integration on `EuclideanSpace ℝ ι` under `P⁻¹`:
`∫ x, h (P⁻¹.toEuclideanLin x) = |P.det| • ∫ y, h y`. -/
theorem integral_comp_inv_toEuclideanLin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Matrix ι ι ℝ} (hP : P.det ≠ 0) (h : EuclideanSpace ℝ ι → E) :
    ∫ x : EuclideanSpace ℝ ι, h (P⁻¹.toEuclideanLin x) =
      |P.det| • ∫ y : EuclideanSpace ℝ ι, h y := by
  have hPinv : P⁻¹.det ≠ 0 := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hP
  rw [integral_comp_toEuclideanLin hPinv, det_nonsing_inv, Ring.inverse_eq_inv', abs_inv, inv_inv]

/-- Precomposition by an invertible linear matrix action preserves Lebesgue integrability on
`EuclideanSpace ℝ ι`. -/
theorem integrable_comp_toEuclideanLin_iff {E : Type*} [NormedAddCommGroup E]
    {P : Matrix ι ι ℝ} (hP : P.det ≠ 0) (h : EuclideanSpace ℝ ι → E) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ h (P.toEuclideanLin x)) ↔ Integrable h := by
  have hlin : LinearMap.det P.toEuclideanLin ≠ 0 := by rwa [det_toEuclideanLin]
  let eC : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι :=
    (toEuclideanLinearEquiv hP).toContinuousLinearEquiv
  have hfun : (eC : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) = P.toEuclideanLin := rfl
  have hmap : Measure.map eC volume = ENNReal.ofReal |P.det|⁻¹ • volume := by
    rw [hfun]
    have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar
      (volume : Measure (EuclideanSpace ℝ ι)) hlin
    simpa [det_toEuclideanLin, abs_inv] using hm
  have hpos : ENNReal.ofReal |P.det|⁻¹ ≠ 0 := by
    simp [abs_pos.mpr hP]
  calc
    Integrable (fun x ↦ h (P.toEuclideanLin x)) ↔
        Integrable (h ∘ eC.toHomeomorph.toMeasurableEquiv) := Iff.rfl
    _ ↔ Integrable h (Measure.map eC volume) :=
      (integrable_map_equiv eC.toHomeomorph.toMeasurableEquiv h).symm
    _ ↔ Integrable h := by
      rw [hmap, integrable_smul_measure hpos ENNReal.ofReal_ne_top]

end LinearChangeOfVariables

section Transform

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Quadratic chirp factor `x ↦ exp (π i ⟪x, P x⟫)` associated with a real matrix `P`. -/
def chirpFactor (P : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I * (⟪x, P.toEuclideanLin x⟫_ℝ : ℂ))

/-- Definitional formula for `Fourier.chirpFactor`. -/
theorem chirpFactor_def (P : Matrix ι ι ℝ) :
    chirpFactor P =
      fun x ↦ Complex.exp ((Real.pi : ℂ) * Complex.I * (⟪x, P.toEuclideanLin x⟫_ℝ : ℂ)) := by
  rfl

/-- Evaluation of `Fourier.chirpFactor`. -/
theorem chirpFactor_apply (P : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    chirpFactor P x =
      Complex.exp ((Real.pi : ℂ) * Complex.I * (⟪x, P.toEuclideanLin x⟫_ℝ : ℂ)) := by
  rfl

/-- Every quadratic chirp factor has unit complex modulus. -/
@[simp]
theorem norm_chirpFactor (P : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    ‖chirpFactor P x‖ = 1 := by
  rw [chirpFactor_apply, show (Real.pi : ℂ) * Complex.I * (⟪x, P.toEuclideanLin x⟫_ℝ : ℂ) =
      ((Real.pi * ⟪x, P.toEuclideanLin x⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The quadratic chirp factor for the zero matrix is identically `1`. -/
@[simp]
theorem chirpFactor_zero (x : EuclideanSpace ℝ ι) : chirpFactor (0 : Matrix ι ι ℝ) x = 1 := by
  simp [chirpFactor_apply]

/-- Negating the matrix conjugates (and inverts) the quadratic chirp factor. -/
@[simp]
theorem chirpFactor_neg (P : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    chirpFactor (-P) x = (chirpFactor P x)⁻¹ := by
  rw [chirpFactor_apply, chirpFactor_apply, ← Complex.exp_neg]
  congr 1
  simp only [map_neg, LinearMap.neg_apply, inner_neg_right, ofReal_neg]
  ring

/-- Product of two chirp factors with opposite matrices equals `1`. -/
theorem chirpFactor_mul_neg (P : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    chirpFactor P x * chirpFactor (-P) x = 1 := by
  rw [chirpFactor_neg, chirpFactor_apply, mul_inv_cancel₀ (Complex.exp_ne_zero _)]

/-- Product of two chirp factors with opposite matrices (negated first) equals `1`. -/
theorem chirpFactor_neg_mul (P : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    chirpFactor (-P) x * chirpFactor P x = 1 := by
  rw [mul_comm, chirpFactor_mul_neg]

/-- Continuity of the quadratic chirp factor `chirpFactor P`. -/
theorem continuous_chirpFactor (P : Matrix ι ι ℝ) : Continuous (chirpFactor P) := by
  rw [chirpFactor_def]
  have hlin : Continuous (fun x : EuclideanSpace ℝ ι ↦ P.toEuclideanLin x) :=
    P.toEuclideanLin.continuous_of_finiteDimensional
  have hinner : Continuous (fun x : EuclideanSpace ℝ ι ↦ ⟪x, P.toEuclideanLin x⟫_ℝ) :=
    continuous_id.inner hlin
  fun_prop

/-- Multiplying a function by a quadratic chirp factor preserves Lebesgue integrability. -/
theorem integrable_mul_chirpFactor_iff (P : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℂ) :
    Integrable (fun x ↦ f x * chirpFactor P x) ↔ Integrable f := by
  constructor
  · intro hf
    have hmeas : AEStronglyMeasurable f volume :=
      (hf.aestronglyMeasurable.mul (continuous_chirpFactor (-P)).aestronglyMeasurable).congr
        (Filter.Eventually.of_forall fun x ↦ by
          change f x * chirpFactor P x * chirpFactor (-P) x = f x
          rw [mul_assoc, chirpFactor_mul_neg, mul_one])
    refine hf.norm.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, norm_chirpFactor, mul_one]
  · intro hf
    refine hf.norm.mono' (hf.aestronglyMeasurable.mul
      (continuous_chirpFactor P).aestronglyMeasurable) (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, norm_chirpFactor, mul_one]

/-- The free metaplectic integral kernel `K_M(t, u)` associated with a symplectic matrix
`M = [[A, B], [C, D]]`:
`K_M(t, u) = |det B|^{-1/2} exp(π i (⟪u, D B⁻¹ u⟫ + ⟪t, B⁻¹ A t⟫) - 2π i ⟪t, B⁻¹ u⟫)`. -/
def freeMetaplecticKernel (M : symplecticGroup ι ℝ) (t u : EuclideanSpace ℝ ι) : ℂ :=
  let A := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₁
  let B := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂
  let D := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₂₂
  ((Real.sqrt |B.det| : ℝ) : ℂ)⁻¹ *
    Complex.exp ((Real.pi : ℂ) * Complex.I *
      ((⟪u, (D * B⁻¹).toEuclideanLin u⟫_ℝ : ℂ) + (⟪t, (B⁻¹ * A).toEuclideanLin t⟫_ℝ : ℂ)) -
      2 * (Real.pi : ℂ) * Complex.I * (⟪t, B⁻¹.toEuclideanLin u⟫_ℝ : ℂ))

/-- Definitional formula for `Fourier.freeMetaplecticKernel`. -/
theorem freeMetaplecticKernel_def (M : symplecticGroup ι ℝ) :
    freeMetaplecticKernel M = fun t u ↦
      let A := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₁
      let B := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂
      let D := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₂₂
      ((Real.sqrt |B.det| : ℝ) : ℂ)⁻¹ *
        Complex.exp ((Real.pi : ℂ) * Complex.I *
          ((⟪u, (D * B⁻¹).toEuclideanLin u⟫_ℝ : ℂ) + (⟪t, (B⁻¹ * A).toEuclideanLin t⟫_ℝ : ℂ)) -
          2 * (Real.pi : ℂ) * Complex.I * (⟪t, B⁻¹.toEuclideanLin u⟫_ℝ : ℂ)) := by
  rfl

/-- Evaluation of `Fourier.freeMetaplecticKernel`. -/
@[simp]
theorem freeMetaplecticKernel_apply (M : symplecticGroup ι ℝ) (t u : EuclideanSpace ℝ ι) :
    freeMetaplecticKernel M t u =
      ((Real.sqrt |((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂.det| : ℝ) : ℂ)⁻¹ *
        Complex.exp ((Real.pi : ℂ) * Complex.I *
          ((⟪u, (((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₂₂ *
              ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂⁻¹).toEuclideanLin u⟫_ℝ : ℂ) +
            (⟪t, (((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂⁻¹ *
              ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₁).toEuclideanLin t⟫_ℝ : ℂ)) -
          2 * (Real.pi : ℂ) * Complex.I *
            (⟪t, ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂⁻¹.toEuclideanLin u⟫_ℝ : ℂ)) := by
  rfl

/-- Complex modulus of `freeMetaplecticKernel M t u` equals `(Real.sqrt |det B|)⁻¹`. -/
theorem norm_freeMetaplecticKernel (M : symplecticGroup ι ℝ) (t u : EuclideanSpace ℝ ι) :
    ‖freeMetaplecticKernel M t u‖ =
      (Real.sqrt |((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂.det|)⁻¹ := by
  set A := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₁
  set B := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂
  set D := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₂₂
  rw [freeMetaplecticKernel_apply, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  set r : ℝ :=
    Real.pi * (⟪u, (D * B⁻¹).toEuclideanLin u⟫_ℝ + ⟪t, (B⁻¹ * A).toEuclideanLin t⟫_ℝ) -
      2 * Real.pi * ⟪t, B⁻¹.toEuclideanLin u⟫_ℝ
  have hexp :
      (Real.pi : ℂ) * Complex.I *
        ((⟪u, (D * B⁻¹).toEuclideanLin u⟫_ℝ : ℂ) + (⟪t, (B⁻¹ * A).toEuclideanLin t⟫_ℝ : ℂ)) -
        2 * (Real.pi : ℂ) * Complex.I * (⟪t, B⁻¹.toEuclideanLin u⟫_ℝ : ℂ) =
      (r : ℂ) * Complex.I := by
    simp only [r]
    push_cast
    ring
  change (Real.sqrt |B.det|)⁻¹ * ‖Complex.exp _‖ = (Real.sqrt |B.det|)⁻¹
  rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The inverse free metaplectic kernel is the complex conjugate transpose of the forward kernel:
`K_{M⁻¹}(u, t) = conj (K_M(t, u))`. -/
theorem freeMetaplecticKernel_inv {M : symplecticGroup ι ℝ} (hM : IsFreeSymplectic M)
    (u t : EuclideanSpace ℝ ι) :
    freeMetaplecticKernel M⁻¹ u t = starRingEnd ℂ (freeMetaplecticKernel M t u) := by
  set A := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₁
  set B := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂
  set D := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₂₂
  have hdet : |(-Bᵀ).det| = |B.det| := by
    rw [det_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, det_transpose]
  have hinv_neg : (-Bᵀ)⁻¹ = -B⁻¹ᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← transpose_mul, nonsing_inv_mul _ hM.isUnit_det,
      transpose_one]
  have hsymmA : Aᵀ * B⁻¹ᵀ = B⁻¹ * A := by
    have h := isSymm_inv_mul_blockA hM
    simpa [A, B, transpose_mul] using h
  have hsymmD : B⁻¹ᵀ * Dᵀ = D * B⁻¹ := by
    have h := isSymm_blockD_mul_inv hM
    simpa [B, D, transpose_mul] using h
  have h1 : Aᵀ * (-Bᵀ)⁻¹ = -(B⁻¹ * A) := by
    rw [hinv_neg, Matrix.mul_neg, hsymmA]
  have h2 : (-Bᵀ)⁻¹ * Dᵀ = -(D * B⁻¹) := by
    rw [hinv_neg, Matrix.neg_mul, hsymmD]
  have h3 : ⟪u, (-Bᵀ)⁻¹.toEuclideanLin t⟫_ℝ = -⟪t, B⁻¹.toEuclideanLin u⟫_ℝ := by
    rw [hinv_neg, map_neg, LinearMap.neg_apply, inner_neg_right,
      ← inner_toEuclideanLin_transpose B⁻¹ t u]
  rw [freeMetaplecticKernel_apply, freeMetaplecticKernel_apply,
    symplecticGroup_inv_toBlocks₁₁, symplecticGroup_inv_toBlocks₁₂,
    symplecticGroup_inv_toBlocks₂₂]
  change ((Real.sqrt |(-Bᵀ).det| : ℝ) : ℂ)⁻¹ *
      Complex.exp ((Real.pi : ℂ) * Complex.I *
        ((⟪t, (Aᵀ * (-Bᵀ)⁻¹).toEuclideanLin t⟫_ℝ : ℂ) +
          (⟪u, ((-Bᵀ)⁻¹ * Dᵀ).toEuclideanLin u⟫_ℝ : ℂ)) -
        2 * (Real.pi : ℂ) * Complex.I * (⟪u, (-Bᵀ)⁻¹.toEuclideanLin t⟫_ℝ : ℂ)) =
    starRingEnd ℂ (((Real.sqrt |B.det| : ℝ) : ℂ)⁻¹ *
      Complex.exp ((Real.pi : ℂ) * Complex.I *
        ((⟪u, (D * B⁻¹).toEuclideanLin u⟫_ℝ : ℂ) + (⟪t, (B⁻¹ * A).toEuclideanLin t⟫_ℝ : ℂ)) -
        2 * (Real.pi : ℂ) * Complex.I * (⟪t, B⁻¹.toEuclideanLin u⟫_ℝ : ℂ)))
  rw [hdet, h1, h2, h3, map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 1
  congr 1
  simp only [map_neg, LinearMap.neg_apply, inner_neg_right, ofReal_neg, map_sub, map_mul, map_add,
    Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

/-- The free metaplectic transformation `L_M[f](u) = ∫ t, f(t) * K_M(t, u) dt` on
`EuclideanSpace ℝ ι`. -/
def freeMetaplecticTransform (M : symplecticGroup ι ℝ) (f : EuclideanSpace ℝ ι → ℂ)
    (u : EuclideanSpace ℝ ι) : ℂ :=
  ∫ t : EuclideanSpace ℝ ι, f t * freeMetaplecticKernel M t u

/-- Definitional formula for `Fourier.freeMetaplecticTransform`. -/
theorem freeMetaplecticTransform_def (M : symplecticGroup ι ℝ) (f : EuclideanSpace ℝ ι → ℂ) :
    freeMetaplecticTransform M f =
      fun u ↦ ∫ t : EuclideanSpace ℝ ι, f t * freeMetaplecticKernel M t u := by
  rfl

/-- Evaluation of `Fourier.freeMetaplecticTransform`. -/
theorem freeMetaplecticTransform_apply (M : symplecticGroup ι ℝ) (f : EuclideanSpace ℝ ι → ℂ)
    (u : EuclideanSpace ℝ ι) :
    freeMetaplecticTransform M f u =
      ∫ t : EuclideanSpace ℝ ι, f t * freeMetaplecticKernel M t u := by
  rfl

/-- Exact reduction of the free metaplectic transform to the Euclidean Fourier transform `𝓕`:
`L_M[f](u) = |det B|^{-1/2} * chirp(D B⁻¹, u) * 𝓕 (t ↦ f t * chirp(B⁻¹ A, t)) (B⁻¹ u)`. -/
theorem freeMetaplecticTransform_eq_fourier (M : symplecticGroup ι ℝ)
    (f : EuclideanSpace ℝ ι → ℂ) (u : EuclideanSpace ℝ ι) :
    freeMetaplecticTransform M f u =
      ((Real.sqrt |((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂.det| : ℝ) : ℂ)⁻¹ *
        chirpFactor (((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₂₂ *
          ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂⁻¹) u *
        𝓕 (fun t ↦ f t * chirpFactor (((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂⁻¹ *
          ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₁) t)
          (((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂⁻¹.toEuclideanLin u) := by
  set A := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₁
  set B := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂
  set D := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₂₂
  rw [freeMetaplecticTransform_apply, Real.fourier_eq', ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [freeMetaplecticKernel_apply, chirpFactor_apply, smul_eq_mul]
  change f t * (((Real.sqrt |B.det| : ℝ) : ℂ)⁻¹ *
      Complex.exp ((Real.pi : ℂ) * Complex.I *
        ((⟪u, (D * B⁻¹).toEuclideanLin u⟫_ℝ : ℂ) + (⟪t, (B⁻¹ * A).toEuclideanLin t⟫_ℝ : ℂ)) -
        2 * (Real.pi : ℂ) * Complex.I * (⟪t, B⁻¹.toEuclideanLin u⟫_ℝ : ℂ))) =
    ((Real.sqrt |B.det| : ℝ) : ℂ)⁻¹ *
      Complex.exp ((Real.pi : ℂ) * Complex.I * (⟪u, (D * B⁻¹).toEuclideanLin u⟫_ℝ : ℂ)) *
      (Complex.exp (((-2 * Real.pi * ⟪t, B⁻¹.toEuclideanLin u⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        (f t * Complex.exp ((Real.pi : ℂ) * Complex.I * (⟪t, (B⁻¹ * A).toEuclideanLin t⟫_ℝ : ℂ))))
  have h1 :
      ((Real.sqrt |B.det| : ℝ) : ℂ)⁻¹ *
        Complex.exp ((Real.pi : ℂ) * Complex.I * (⟪u, (D * B⁻¹).toEuclideanLin u⟫_ℝ : ℂ)) *
        (Complex.exp (((-2 * Real.pi * ⟪t, B⁻¹.toEuclideanLin u⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          (f t * Complex.exp ((Real.pi : ℂ) * Complex.I *
            (⟪t, (B⁻¹ * A).toEuclideanLin t⟫_ℝ : ℂ)))) =
      f t * (((Real.sqrt |B.det| : ℝ) : ℂ)⁻¹ *
        (Complex.exp ((Real.pi : ℂ) * Complex.I * (⟪u, (D * B⁻¹).toEuclideanLin u⟫_ℝ : ℂ)) *
          Complex.exp ((Real.pi : ℂ) * Complex.I * (⟪t, (B⁻¹ * A).toEuclideanLin t⟫_ℝ : ℂ)) *
          Complex.exp (((-2 * Real.pi * ⟪t, B⁻¹.toEuclideanLin u⟫_ℝ : ℝ) : ℂ) * Complex.I))) := by
    ring
  rw [h1, ← Complex.exp_add, ← Complex.exp_add]
  congr 3
  push_cast
  ring

/-- Almost-everywhere congruence for `freeMetaplecticTransform`. -/
theorem freeMetaplecticTransform_congr_ae (M : symplecticGroup ι ℝ)
    {f g : EuclideanSpace ℝ ι → ℂ} (hfg : f =ᵐ[volume] g) (u : EuclideanSpace ℝ ι) :
    freeMetaplecticTransform M f u = freeMetaplecticTransform M g u := by
  simp only [freeMetaplecticTransform_apply]
  refine integral_congr_ae ?_
  filter_upwards [hfg] with t ht
  rw [ht]

/-- Zero input maps to zero under `freeMetaplecticTransform`. -/
@[simp]
theorem freeMetaplecticTransform_zero (M : symplecticGroup ι ℝ) (u : EuclideanSpace ℝ ι) :
    freeMetaplecticTransform M 0 u = 0 := by
  simp [freeMetaplecticTransform_apply]

/-- Additivity of `freeMetaplecticTransform` on integrable functions. -/
theorem freeMetaplecticTransform_add (M : symplecticGroup ι ℝ) {f g : EuclideanSpace ℝ ι → ℂ}
    (hf : Integrable f) (hg : Integrable g) (u : EuclideanSpace ℝ ι) :
    freeMetaplecticTransform M (f + g) u =
      freeMetaplecticTransform M f u + freeMetaplecticTransform M g u := by
  set A := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₁
  set B := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂
  rw [freeMetaplecticTransform_eq_fourier, freeMetaplecticTransform_eq_fourier,
    freeMetaplecticTransform_eq_fourier, ← mul_add]
  congr 1
  have h1 : Integrable (fun t ↦ f t * chirpFactor (B⁻¹ * A) t) :=
    (integrable_mul_chirpFactor_iff (B⁻¹ * A) f).mpr hf
  have h2 : Integrable (fun t ↦ g t * chirpFactor (B⁻¹ * A) t) :=
    (integrable_mul_chirpFactor_iff (B⁻¹ * A) g).mpr hg
  have hadd := VectorFourier.fourierIntegral_add (L := innerₗ (EuclideanSpace ℝ ι))
    Real.continuous_fourierChar continuous_inner h1 h2
  have hfg : (fun t ↦ (f + g) t * chirpFactor (B⁻¹ * A) t) =
      (fun t ↦ f t * chirpFactor (B⁻¹ * A) t) + (fun t ↦ g t * chirpFactor (B⁻¹ * A) t) := by
    ext t; simp [add_mul]
  change 𝓕 (fun t ↦ (f + g) t * chirpFactor (B⁻¹ * A) t) (B⁻¹.toEuclideanLin u) =
    𝓕 (fun t ↦ f t * chirpFactor (B⁻¹ * A) t) (B⁻¹.toEuclideanLin u) +
    𝓕 (fun t ↦ g t * chirpFactor (B⁻¹ * A) t) (B⁻¹.toEuclideanLin u)
  rw [hfg]
  exact congrFun hadd (B⁻¹.toEuclideanLin u)

/-- Scalar homogeneity of `freeMetaplecticTransform`. -/
theorem freeMetaplecticTransform_const_smul (M : symplecticGroup ι ℝ) (c : ℂ)
    (f : EuclideanSpace ℝ ι → ℂ) (u : EuclideanSpace ℝ ι) :
    freeMetaplecticTransform M (c • f) u = c * freeMetaplecticTransform M f u := by
  simp only [freeMetaplecticTransform_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
    integral_const_mul]

/-- Uniform `L¹ → L^∞` bound for `freeMetaplecticTransform`. -/
theorem norm_freeMetaplecticTransform_le (M : symplecticGroup ι ℝ) (f : EuclideanSpace ℝ ι → ℂ)
    (u : EuclideanSpace ℝ ι) :
    ‖freeMetaplecticTransform M f u‖ ≤
      (Real.sqrt |((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂.det|)⁻¹ *
        ∫ t : EuclideanSpace ℝ ι, ‖f t‖ := by
  set A := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₁
  set B := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂
  rw [freeMetaplecticTransform_eq_fourier, norm_mul, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_chirpFactor, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  calc
    ‖𝓕 (fun t ↦ f t * chirpFactor (B⁻¹ * A) t) (B⁻¹.toEuclideanLin u)‖
      ≤ ∫ t, ‖f t * chirpFactor (B⁻¹ * A) t‖ := Real.norm_fourier_le_integral_norm _ _
    _ = ∫ t, ‖f t‖ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [norm_mul, norm_chirpFactor, mul_one]

/-- Continuity of `freeMetaplecticTransform M f` whenever `f` is integrable. -/
theorem continuous_freeMetaplecticTransform (M : symplecticGroup ι ℝ)
    {f : EuclideanSpace ℝ ι → ℂ} (hf : Integrable f) :
    Continuous (freeMetaplecticTransform M f) := by
  set A := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₁
  set B := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂
  set D := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₂₂
  have heq : freeMetaplecticTransform M f = fun u ↦
      ((Real.sqrt |B.det| : ℝ) : ℂ)⁻¹ * chirpFactor (D * B⁻¹) u *
        𝓕 (fun t ↦ f t * chirpFactor (B⁻¹ * A) t) (B⁻¹.toEuclideanLin u) :=
    funext (freeMetaplecticTransform_eq_fourier M f)
  rw [heq]
  have h1 : Integrable (fun t ↦ f t * chirpFactor (B⁻¹ * A) t) :=
    (integrable_mul_chirpFactor_iff (B⁻¹ * A) f).mpr hf
  have hFcont : Continuous (𝓕 (fun t ↦ f t * chirpFactor (B⁻¹ * A) t)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner h1
  have hBcont : Continuous (fun u : EuclideanSpace ℝ ι ↦ B⁻¹.toEuclideanLin u) :=
    LinearMap.continuous_of_finiteDimensional _
  exact (continuous_const.mul (continuous_chirpFactor _)).mul (hFcont.comp hBcont)

/-- Integrability of `freeMetaplecticTransform M f` is equivalent to integrability of the Fourier
transform of the chirped signal `t ↦ f t * chirpFactor (B⁻¹ * A) t`. -/
theorem integrable_freeMetaplecticTransform_iff_fourier {M : symplecticGroup ι ℝ}
    (hM : IsFreeSymplectic M) (f : EuclideanSpace ℝ ι → ℂ) :
    Integrable (freeMetaplecticTransform M f) ↔
      Integrable (𝓕 (fun t ↦ f t * chirpFactor (((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂⁻¹ *
        ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₁) t)) := by
  set A := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₁
  set B := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂
  set D := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₂₂
  set g : EuclideanSpace ℝ ι → ℂ := fun t ↦ f t * chirpFactor (B⁻¹ * A) t
  have hBdet : B.det ≠ 0 := hM
  have hBinv : B⁻¹.det ≠ 0 := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hBdet
  have hc : IsUnit (((Real.sqrt |B.det| : ℝ) : ℂ)⁻¹) :=
    isUnit_iff_ne_zero.mpr (by simp [hBdet])
  have heq : freeMetaplecticTransform M f = fun u ↦
      ((Real.sqrt |B.det| : ℝ) : ℂ)⁻¹ *
        (𝓕 g (B⁻¹.toEuclideanLin u) * chirpFactor (D * B⁻¹) u) := by
    ext u
    rw [freeMetaplecticTransform_eq_fourier]
    ring
  rw [heq, integrable_const_mul_iff hc, integrable_mul_chirpFactor_iff (D * B⁻¹)
      (fun u ↦ 𝓕 g (B⁻¹.toEuclideanLin u)),
    integrable_comp_toEuclideanLin_iff hBinv (𝓕 g)]

/-- Pointwise **FMT Inversion Theorem**: if `M` is free symplectic, `f` and `L_M[f]` are integrable,
and `f` is continuous at `t`, then `L_{M⁻¹}[L_M[f]](t) = f(t)`. -/
theorem freeMetaplecticTransform_inv_left {M : symplecticGroup ι ℝ} (hM : IsFreeSymplectic M)
    {f : EuclideanSpace ℝ ι → ℂ} (hf : Integrable f)
    (hFf : Integrable (freeMetaplecticTransform M f)) {t : EuclideanSpace ℝ ι}
    (hfc : ContinuousAt f t) :
    freeMetaplecticTransform M⁻¹ (freeMetaplecticTransform M f) t = f t := by
  set A := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₁
  set B := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂
  set D := ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₂₂
  set g : EuclideanSpace ℝ ι → ℂ := fun x ↦ f x * chirpFactor (B⁻¹ * A) x
  have hg : Integrable g := (integrable_mul_chirpFactor_iff (B⁻¹ * A) f).mpr hf
  have hFg : Integrable (𝓕 g) := (integrable_freeMetaplecticTransform_iff_fourier hM f).mp hFf
  have hgc : ContinuousAt g t := hfc.mul (continuous_chirpFactor (B⁻¹ * A)).continuousAt
  have hinv : 𝓕⁻ (𝓕 g) t = g t := hg.fourierInv_fourier_eq hFg hgc
  have hstep : freeMetaplecticTransform M⁻¹ (freeMetaplecticTransform M f) t =
      chirpFactor (-(B⁻¹ * A)) t * 𝓕⁻ (𝓕 g) t := by
    rw [freeMetaplecticTransform_apply]
    have hcongr : ∀ u : EuclideanSpace ℝ ι,
        freeMetaplecticTransform M f u * freeMetaplecticKernel M⁻¹ u t =
          ((|B.det| : ℝ) : ℂ)⁻¹ * chirpFactor (-(B⁻¹ * A)) t *
            (Complex.exp (((2 * Real.pi * ⟪B⁻¹.toEuclideanLin u, t⟫_ℝ : ℝ) : ℂ) * Complex.I) *
              𝓕 g (B⁻¹.toEuclideanLin u)) := by
      intro u
      rw [freeMetaplecticKernel_inv hM, freeMetaplecticTransform_eq_fourier,
        freeMetaplecticKernel_apply]
      change ((Real.sqrt |B.det| : ℝ) : ℂ)⁻¹ * chirpFactor (D * B⁻¹) u *
            𝓕 g (B⁻¹.toEuclideanLin u) *
          starRingEnd ℂ (((Real.sqrt |B.det| : ℝ) : ℂ)⁻¹ *
            Complex.exp ((Real.pi : ℂ) * Complex.I *
              ((⟪u, (D * B⁻¹).toEuclideanLin u⟫_ℝ : ℂ) +
                (⟪t, (B⁻¹ * A).toEuclideanLin t⟫_ℝ : ℂ)) -
              2 * (Real.pi : ℂ) * Complex.I * (⟪t, B⁻¹.toEuclideanLin u⟫_ℝ : ℂ))) =
        ((|B.det| : ℝ) : ℂ)⁻¹ * chirpFactor (-(B⁻¹ * A)) t *
          (Complex.exp (((2 * Real.pi * ⟪B⁻¹.toEuclideanLin u, t⟫_ℝ : ℝ) : ℂ) * Complex.I) *
            𝓕 g (B⁻¹.toEuclideanLin u))
      simp only [map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj, map_sub, map_add,
        Complex.conj_I, map_ofNat, chirpFactor_apply, map_neg, LinearMap.neg_apply,
        inner_neg_right, ofReal_neg]
      have hsq : ((Real.sqrt |B.det| : ℝ) : ℂ)⁻¹ * ((Real.sqrt |B.det| : ℝ) : ℂ)⁻¹ =
          ((|B.det| : ℝ) : ℂ)⁻¹ := by
        rw [← mul_inv, ← ofReal_mul, Real.mul_self_sqrt (abs_nonneg _)]
      calc
        ((Real.sqrt |B.det| : ℝ) : ℂ)⁻¹ *
            Complex.exp ((Real.pi : ℂ) * Complex.I * (⟪u, (D * B⁻¹).toEuclideanLin u⟫_ℝ : ℂ)) *
            𝓕 g (B⁻¹.toEuclideanLin u) *
            (((Real.sqrt |B.det| : ℝ) : ℂ)⁻¹ *
              Complex.exp ((Real.pi : ℂ) * -Complex.I *
                ((⟪u, (D * B⁻¹).toEuclideanLin u⟫_ℝ : ℂ) +
                  (⟪t, (B⁻¹ * A).toEuclideanLin t⟫_ℝ : ℂ)) -
                2 * (Real.pi : ℂ) * -Complex.I * (⟪t, B⁻¹.toEuclideanLin u⟫_ℝ : ℂ)))
          = (((Real.sqrt |B.det| : ℝ) : ℂ)⁻¹ * ((Real.sqrt |B.det| : ℝ) : ℂ)⁻¹) *
              (Complex.exp ((Real.pi : ℂ) * Complex.I * (⟪u, (D * B⁻¹).toEuclideanLin u⟫_ℝ : ℂ)) *
                Complex.exp ((Real.pi : ℂ) * -Complex.I *
                  ((⟪u, (D * B⁻¹).toEuclideanLin u⟫_ℝ : ℂ) +
                    (⟪t, (B⁻¹ * A).toEuclideanLin t⟫_ℝ : ℂ)) -
                  2 * (Real.pi : ℂ) * -Complex.I * (⟪t, B⁻¹.toEuclideanLin u⟫_ℝ : ℂ))) *
              𝓕 g (B⁻¹.toEuclideanLin u) := by ring
        _ = ((|B.det| : ℝ) : ℂ)⁻¹ *
              (Complex.exp ((Real.pi : ℂ) * Complex.I * -(⟪t, (B⁻¹ * A).toEuclideanLin t⟫_ℝ : ℂ)) *
                Complex.exp (((2 * Real.pi * ⟪B⁻¹.toEuclideanLin u, t⟫_ℝ : ℝ) : ℂ) * Complex.I)) *
              𝓕 g (B⁻¹.toEuclideanLin u) := by
            rw [hsq, ← Complex.exp_add, ← Complex.exp_add]
            congr 3
            rw [real_inner_comm (B⁻¹.toEuclideanLin u) t]
            push_cast
            ring
        _ = ((|B.det| : ℝ) : ℂ)⁻¹ *
              Complex.exp ((Real.pi : ℂ) * Complex.I * -(⟪t, (B⁻¹ * A).toEuclideanLin t⟫_ℝ : ℂ)) *
              (Complex.exp (((2 * Real.pi * ⟪B⁻¹.toEuclideanLin u, t⟫_ℝ : ℝ) : ℂ) * Complex.I) *
                𝓕 g (B⁻¹.toEuclideanLin u)) := by ring
    simp_rw [hcongr]
    rw [integral_const_mul,
      integral_comp_inv_toEuclideanLin hM (fun v ↦
        Complex.exp (((2 * Real.pi * ⟪v, t⟫_ℝ : ℝ) : ℂ) * Complex.I) * 𝓕 g v)]
    have hdet_ne : ((|B.det| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (abs_pos.mpr hM).ne'
    have hcancel : ((|B.det| : ℝ) : ℂ)⁻¹ * chirpFactor (-(B⁻¹ * A)) t * ((|B.det| : ℝ) : ℂ) =
        chirpFactor (-(B⁻¹ * A)) t := by
      field_simp [hdet_ne]
    rw [Complex.real_smul, ← mul_assoc, hcancel, Real.fourierInv_eq']
    simp only [smul_eq_mul]
  rw [hstep, hinv]
  simp only [g]
  rw [mul_left_comm, chirpFactor_neg_mul, mul_one]

/-- Global **FMT Inversion Theorem** for continuous signals: `L_{M⁻¹}[L_M[f]] = f`. -/
theorem freeMetaplecticTransform_inv_left_eq {M : symplecticGroup ι ℝ} (hM : IsFreeSymplectic M)
    {f : EuclideanSpace ℝ ι → ℂ} (hfc : Continuous f) (hf : Integrable f)
    (hFf : Integrable (freeMetaplecticTransform M f)) :
    freeMetaplecticTransform M⁻¹ (freeMetaplecticTransform M f) = f :=
  funext fun _ ↦ freeMetaplecticTransform_inv_left hM hf hFf hfc.continuousAt

/-- Dual pointwise **FMT Inversion Theorem**: `L_M[L_{M⁻¹}[F]](u) = F(u)`. -/
theorem freeMetaplecticTransform_inv_right {M : symplecticGroup ι ℝ} (hM : IsFreeSymplectic M)
    {F : EuclideanSpace ℝ ι → ℂ} (hF : Integrable F)
    (hIF : Integrable (freeMetaplecticTransform M⁻¹ F)) {u : EuclideanSpace ℝ ι}
    (hFc : ContinuousAt F u) :
    freeMetaplecticTransform M (freeMetaplecticTransform M⁻¹ F) u = F u := by
  have h := freeMetaplecticTransform_inv_left hM.inv hF hIF hFc
  simpa only [inv_inv] using h

/-- Global dual **FMT Inversion Theorem**: `L_M[L_{M⁻¹}[F]] = F`. -/
theorem freeMetaplecticTransform_inv_right_eq {M : symplecticGroup ι ℝ} (hM : IsFreeSymplectic M)
    {F : EuclideanSpace ℝ ι → ℂ} (hFc : Continuous F) (hF : Integrable F)
    (hIF : Integrable (freeMetaplecticTransform M⁻¹ F)) :
    freeMetaplecticTransform M (freeMetaplecticTransform M⁻¹ F) = F :=
  funext fun _ ↦ freeMetaplecticTransform_inv_right hM hF hIF hFc.continuousAt

end Transform

section Specializations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The symplectic matrix `[[0, I], [-I, 0]]` corresponding to the classical `N`-dimensional
Fourier transform. -/
def fourierSymplectic : symplecticGroup ι ℝ :=
  ⟨fromBlocks 0 1 (-1) 0, symplecticGroup_fromBlocks_mem_iff_row.mpr (by simp)⟩

/-- Definitional formula for `Fourier.fourierSymplectic`. -/
theorem fourierSymplectic_def :
    (fourierSymplectic (ι := ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) = fromBlocks 0 1 (-1) 0 := by
  rfl

@[simp]
theorem fourierSymplectic_toBlocks₁₁ :
    ((fourierSymplectic (ι := ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₁ = 0 := by
  simp [fourierSymplectic_def]

@[simp]
theorem fourierSymplectic_toBlocks₁₂ :
    ((fourierSymplectic (ι := ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂ = 1 := by
  simp [fourierSymplectic_def]

@[simp]
theorem fourierSymplectic_toBlocks₂₁ :
    ((fourierSymplectic (ι := ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₂₁ = -1 := by
  simp [fourierSymplectic_def]

@[simp]
theorem fourierSymplectic_toBlocks₂₂ :
    ((fourierSymplectic (ι := ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₂₂ = 0 := by
  simp [fourierSymplectic_def]

/-- `fourierSymplectic` is always free symplectic (`det I = 1 ≠ 0`). -/
theorem isFreeSymplectic_fourierSymplectic :
    IsFreeSymplectic (fourierSymplectic (ι := ι)) := by
  simp [isFreeSymplectic_iff]

/-- The free metaplectic transform for `fourierSymplectic` coincides identically with the
classical Euclidean Fourier transform `𝓕`. -/
theorem freeMetaplecticTransform_fourierSymplectic (f : EuclideanSpace ℝ ι → ℂ)
    (u : EuclideanSpace ℝ ι) :
    freeMetaplecticTransform fourierSymplectic f u = 𝓕 f u := by
  rw [freeMetaplecticTransform_eq_fourier]
  simp only [fourierSymplectic_toBlocks₁₁, fourierSymplectic_toBlocks₁₂,
    fourierSymplectic_toBlocks₂₂, det_one, abs_one, Real.sqrt_one, ofReal_one, inv_one, one_mul,
    chirpFactor_zero, mul_one, toEuclideanLin_one]

/-- The inverse free metaplectic transform for `fourierSymplectic` coincides identically with the
classical inverse Euclidean Fourier transform `𝓕⁻`. -/
theorem freeMetaplecticTransform_fourierSymplectic_inv (F : EuclideanSpace ℝ ι → ℂ)
    (t : EuclideanSpace ℝ ι) :
    freeMetaplecticTransform fourierSymplectic⁻¹ F t = 𝓕⁻ F t := by
  rw [freeMetaplecticTransform_apply, Real.fourierInv_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [freeMetaplecticKernel_inv isFreeSymplectic_fourierSymplectic, freeMetaplecticKernel_apply]
  simp only [fourierSymplectic_toBlocks₁₁, fourierSymplectic_toBlocks₁₂,
    fourierSymplectic_toBlocks₂₂, det_one, abs_one, Real.sqrt_one, ofReal_one, inv_one, one_mul,
    Matrix.zero_mul, map_zero, LinearMap.zero_apply, inner_zero_right, ofReal_zero, add_zero,
    toEuclideanLin_one, smul_eq_mul, mul_comm (F u)]
  rw [← Complex.exp_conj]
  congr 2
  simp only [map_sub, map_mul, map_zero, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  rw [real_inner_comm]
  push_cast
  ring

/-- Separable diagonal symplectic matrix `[[diag a, diag b], [diag c, diag d]]` associated with the
separable `N`-dimensional linear canonical transform, given `a i * d i - b i * c i = 1`. -/
def diagonalSymplectic (a b c d : ι → ℝ) (h : ∀ i, a i * d i - b i * c i = 1) :
    symplecticGroup ι ℝ :=
  ⟨fromBlocks (diagonal a) (diagonal b) (diagonal c) (diagonal d), by
    rw [symplecticGroup_fromBlocks_mem_iff_row]
    refine ⟨?_, ?_, ?_⟩
    · rw [diagonal_transpose, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; ext i; ring
    · rw [diagonal_transpose, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; ext i; ring
    · rw [diagonal_transpose, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal]
      ext i j
      change diagonal (fun k ↦ a k * d k) i j - diagonal (fun k ↦ b k * c k) i j =
        (1 : Matrix ι ι ℝ) i j
      simp only [diagonal_apply, Matrix.one_apply]
      split_ifs with hij
      · subst hij; exact h i
      · ring⟩

/-- Definitional formula for `Fourier.diagonalSymplectic`. -/
theorem diagonalSymplectic_def (a b c d : ι → ℝ) (h : ∀ i, a i * d i - b i * c i = 1) :
    (diagonalSymplectic a b c d h : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) =
      fromBlocks (diagonal a) (diagonal b) (diagonal c) (diagonal d) := by
  rfl

@[simp]
theorem diagonalSymplectic_toBlocks₁₁ (a b c d : ι → ℝ) (h : ∀ i, a i * d i - b i * c i = 1) :
    ((diagonalSymplectic a b c d h : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₁ = diagonal a := by
  simp [diagonalSymplectic_def]

@[simp]
theorem diagonalSymplectic_toBlocks₁₂ (a b c d : ι → ℝ) (h : ∀ i, a i * d i - b i * c i = 1) :
    ((diagonalSymplectic a b c d h : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂ = diagonal b := by
  simp [diagonalSymplectic_def]

@[simp]
theorem diagonalSymplectic_toBlocks₂₁ (a b c d : ι → ℝ) (h : ∀ i, a i * d i - b i * c i = 1) :
    ((diagonalSymplectic a b c d h : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₂₁ = diagonal c := by
  simp [diagonalSymplectic_def]

@[simp]
theorem diagonalSymplectic_toBlocks₂₂ (a b c d : ι → ℝ) (h : ∀ i, a i * d i - b i * c i = 1) :
    ((diagonalSymplectic a b c d h : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₂₂ = diagonal d := by
  simp [diagonalSymplectic_def]

/-- A diagonal symplectic matrix is free iff every diagonal entry of `B` is nonzero. -/
theorem isFreeSymplectic_diagonalSymplectic_iff (a b c d : ι → ℝ)
    (h : ∀ i, a i * d i - b i * c i = 1) :
    IsFreeSymplectic (diagonalSymplectic a b c d h) ↔ ∀ i, b i ≠ 0 := by
  simp [isFreeSymplectic_iff, det_diagonal, Finset.prod_ne_zero_iff]

/-- Separable fractional Fourier transform symplectic matrix
`A = D = diag(cos αᵢ)`, `B = -C = diag(sin αᵢ)`. -/
def frftSymplectic (α : ι → ℝ) : symplecticGroup ι ℝ :=
  diagonalSymplectic (fun i ↦ Real.cos (α i)) (fun i ↦ Real.sin (α i))
    (fun i ↦ -Real.sin (α i)) (fun i ↦ Real.cos (α i))
    (fun i ↦ by
      have := Real.cos_sq_add_sin_sq (α i)
      linarith)

/-- Definitional formula for `Fourier.frftSymplectic`. -/
theorem frftSymplectic_def (α : ι → ℝ) :
    (frftSymplectic α : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) =
      fromBlocks (diagonal (fun i ↦ Real.cos (α i))) (diagonal (fun i ↦ Real.sin (α i)))
        (diagonal (fun i ↦ -Real.sin (α i))) (diagonal (fun i ↦ Real.cos (α i))) := by
  rfl

/-- `frftSymplectic α` is free iff `sin (α i) ≠ 0` for every coordinate `i`. -/
theorem isFreeSymplectic_frftSymplectic_iff (α : ι → ℝ) :
    IsFreeSymplectic (frftSymplectic α) ↔ ∀ i, Real.sin (α i) ≠ 0 :=
  isFreeSymplectic_diagonalSymplectic_iff _ _ _ _ _

/-- Separable Fresnel transform symplectic matrix `A = D = I`, `B = diag b`, `C = 0`. -/
def fresnelSymplectic (b : ι → ℝ) : symplecticGroup ι ℝ :=
  diagonalSymplectic (fun _ ↦ 1) b (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ by ring)

/-- Definitional formula for `Fourier.fresnelSymplectic`. -/
theorem fresnelSymplectic_def (b : ι → ℝ) :
    (fresnelSymplectic b : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) =
      fromBlocks (diagonal (fun _ ↦ 1)) (diagonal b) (diagonal (fun _ ↦ 0))
        (diagonal (fun _ ↦ 1)) := by
  rfl

/-- `fresnelSymplectic b` is free iff `b i ≠ 0` for every coordinate `i`. -/
theorem isFreeSymplectic_fresnelSymplectic_iff (b : ι → ℝ) :
    IsFreeSymplectic (fresnelSymplectic b) ↔ ∀ i, b i ≠ 0 :=
  isFreeSymplectic_diagonalSymplectic_iff _ _ _ _ _

end Specializations

section Witnesses

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Non-vacuity witness (Fourier specialization): the standard Gaussian `x ↦ exp (-π ‖x‖²)` is a
fixed point of `freeMetaplecticTransform fourierSymplectic`. -/
theorem freeMetaplecticTransform_fourierSymplectic_gaussian (u : EuclideanSpace ℝ ι) :
    freeMetaplecticTransform fourierSymplectic
      (fun x : EuclideanSpace ℝ ι ↦ Complex.exp (-(Real.pi : ℂ) * (‖x‖ ^ 2 : ℂ))) u =
      Complex.exp (-(Real.pi : ℂ) * (‖u‖ ^ 2 : ℂ)) := by
  rw [freeMetaplecticTransform_fourierSymplectic]
  have hpi : 0 < (Real.pi : ℂ).re := by simp [Real.pi_pos]
  have hg := fourier_gaussian_innerProductSpace (V := EuclideanSpace ℝ ι) hpi u
  have hdiv : (Real.pi : ℂ) / (Real.pi : ℂ) = 1 := div_self (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpow : -((Real.pi : ℂ) ^ 2) * (‖u‖ ^ 2 : ℂ) / (Real.pi : ℂ) =
      -(Real.pi : ℂ) * (‖u‖ ^ 2 : ℂ) := by
    have hne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hne]
  simpa only [hdiv, one_cpow, one_mul, hpow, ofReal_pow] using hg

/-- Non-Fourier symplectic shear matrix `[[I, I], [-I, 0]]` with `B⁻¹ A = I` and `D = 0`. -/
def fresnelShearSymplectic : symplecticGroup ι ℝ :=
  diagonalSymplectic (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ -1) (fun _ ↦ 0) (fun _ ↦ by ring)

/-- Definitional formula for `Fourier.fresnelShearSymplectic`. -/
theorem fresnelShearSymplectic_def :
    (fresnelShearSymplectic (ι := ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) =
      fromBlocks (diagonal (fun _ ↦ 1)) (diagonal (fun _ ↦ 1))
        (diagonal (fun _ ↦ -1)) (diagonal (fun _ ↦ 0)) := by
  rfl

@[simp]
theorem fresnelShearSymplectic_toBlocks₁₁ :
    ((fresnelShearSymplectic (ι := ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₁ = 1 := by
  simp [fresnelShearSymplectic_def, Matrix.diagonal_one]

@[simp]
theorem fresnelShearSymplectic_toBlocks₁₂ :
    ((fresnelShearSymplectic (ι := ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₁₂ = 1 := by
  simp [fresnelShearSymplectic_def, Matrix.diagonal_one]

@[simp]
theorem fresnelShearSymplectic_toBlocks₂₁ :
    ((fresnelShearSymplectic (ι := ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₂₁ = -1 := by
  simp [fresnelShearSymplectic_def, ← Matrix.diagonal_neg, Matrix.diagonal_one]

@[simp]
theorem fresnelShearSymplectic_toBlocks₂₂ :
    ((fresnelShearSymplectic (ι := ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).toBlocks₂₂ = 0 := by
  simp [fresnelShearSymplectic_def]

/-- `fresnelShearSymplectic` is free symplectic. -/
theorem isFreeSymplectic_fresnelShearSymplectic :
    IsFreeSymplectic (fresnelShearSymplectic (ι := ι)) := by
  simp [isFreeSymplectic_iff]

/-- Non-vacuity witness for a non-Fourier free symplectic matrix: for `M = [[I, I], [-I, 0]]`,
the chirped Gaussian `x ↦ exp (-π (1 + i) ‖x‖²)` transforms to the real Gaussian `exp (-π ‖u‖²)`. -/
theorem freeMetaplecticTransform_fresnelShear_chirpGaussian (u : EuclideanSpace ℝ ι) :
    freeMetaplecticTransform fresnelShearSymplectic
      (fun x : EuclideanSpace ℝ ι ↦
        Complex.exp (-(Real.pi : ℂ) * (1 + Complex.I) * (‖x‖ ^ 2 : ℂ))) u =
      Complex.exp (-(Real.pi : ℂ) * (‖u‖ ^ 2 : ℂ)) := by
  rw [freeMetaplecticTransform_eq_fourier]
  simp only [fresnelShearSymplectic_toBlocks₁₁, fresnelShearSymplectic_toBlocks₁₂,
    fresnelShearSymplectic_toBlocks₂₂, det_one, abs_one, Real.sqrt_one, ofReal_one, inv_one,
    one_mul, chirpFactor_zero, Matrix.mul_one, toEuclideanLin_one]
  have hcongr : (fun t : EuclideanSpace ℝ ι ↦
      Complex.exp (-(Real.pi : ℂ) * (1 + Complex.I) * (‖t‖ ^ 2 : ℂ)) * chirpFactor 1 t) =
      fun t : EuclideanSpace ℝ ι ↦ Complex.exp (-(Real.pi : ℂ) * (‖t‖ ^ 2 : ℂ)) := by
    ext t
    rw [chirpFactor_apply, ← Complex.exp_add]
    congr 1
    simp only [toEuclideanLin_one, real_inner_self_eq_norm_sq, ofReal_pow]
    ring
  rw [hcongr]
  have hpi : 0 < (Real.pi : ℂ).re := by simp [Real.pi_pos]
  have hg := fourier_gaussian_innerProductSpace (V := EuclideanSpace ℝ ι) hpi u
  have hdiv : (Real.pi : ℂ) / (Real.pi : ℂ) = 1 := div_self (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpow : -((Real.pi : ℂ) ^ 2) * (‖u‖ ^ 2 : ℂ) / (Real.pi : ℂ) =
      -(Real.pi : ℂ) * (‖u‖ ^ 2 : ℂ) := by
    have hne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hne]
  simpa only [hdiv, one_cpow, one_mul, hpow, ofReal_pow] using hg

end Witnesses

end Fourier
