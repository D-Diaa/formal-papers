module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Notay Saddle-Point Operators, Positive Definiteness, and Exact Block Inverse

Algebraic definitions, positive-definite block structure, strict accretivity, and exact inverse
formulas for Notay-preconditioned Hermitian $2 \times 2$ block saddle-point matrices:

1. **Weighted and diagonal two-grid approximation properties
   (`PaperLib.Matrix.SatisfiesWeightedApproxProp`, `PaperLib.Matrix.SatisfiesDiagApproxProp`)**:
   quadratic-form coarse-space approximation bounds with monotonicity under positive-semidefinite
   operators and scalar-identity specialization `D = (c : ℂ) • 1`.
2. **Damped post-smoothed two-grid operators and Notay triangular factors
   (`PaperLib.Matrix.weightedTwoGridMatrix`, `PaperLib.Matrix.diagTwoGridMatrix`,
   `PaperLib.Matrix.notaySaddlePointMatrix`, `PaperLib.Matrix.notayLowerFactor`,
   `PaperLib.Matrix.notayUpperFactor`, `PaperLib.Matrix.notayTransformedMatrix`,
   `PaperLib.Matrix.notayPrimalPrecond`, `PaperLib.Matrix.notayStabilizedBlock`,
   `PaperLib.Matrix.saddleSchurComplement`, `PaperLib.Matrix.notayGammaA`,
   `PaperLib.Matrix.notayEta`)**: involutive lower factor, invertible upper factor, explicit
   Petrov–Galerkin expansion, and Notay's five-branch convergence factor.
3. **Block expansion, strict accretivity, and exact inverse of the Notay operator**: unconditional
   $2 \times 2$ block formula, diagonal-part decoupling, Loewner lower bounds for the primal
   preconditioner $M_\alpha$ and inverse Schur complement $S^{-1}$, positive definiteness of
   $M_\alpha$, $S$, and $\widehat{C}_\alpha$, skew-Hermitian off-diagonal cancellation for
   $\mathrm{Re}\,\langle z, \widehat{\mathcal{A}}_\alpha z \rangle$, nonsingularity of
   $\widehat{\mathcal{A}}_\alpha$ and its Petrov–Galerkin coarse matrix, and the exact block
   inverse formula with primal quadratic-form lower bound.

## Main definitions

- `PaperLib.Matrix.SatisfiesWeightedApproxProp`, `PaperLib.Matrix.SatisfiesDiagApproxProp`
- `PaperLib.Matrix.weightedTwoGridMatrix`, `PaperLib.Matrix.diagTwoGridMatrix`
- `PaperLib.Matrix.notaySaddlePointMatrix`, `PaperLib.Matrix.notayLowerFactor`,
  `PaperLib.Matrix.notayUpperFactor`, `PaperLib.Matrix.notayTransformedMatrix`
- `PaperLib.Matrix.notayPrimalPrecond`, `PaperLib.Matrix.notayStabilizedBlock`,
  `PaperLib.Matrix.saddleSchurComplement`
- `PaperLib.Matrix.notayGammaA`, `PaperLib.Matrix.notayEta`

## Main results

- Approximation properties: `PaperLib.Matrix.SatisfiesWeightedApproxProp.mono`,
  `PaperLib.Matrix.satisfiesWeightedApproxProp_one_iff`,
  `PaperLib.Matrix.satisfiesWeightedApproxProp_smul_one_iff`,
  `PaperLib.Matrix.satisfiesDiagApproxProp_iff_of_diagPart_eq`.
- Two-grid and Notay operators: `PaperLib.Matrix.weightedTwoGridMatrix_eq`,
  `PaperLib.Matrix.diagTwoGridMatrix_eq_weightedTwoGridMatrix_of_diagPart_eq`,
  `PaperLib.Matrix.isHermitian_notaySaddlePointMatrix`,
  `PaperLib.Matrix.notayLowerFactor_mul_self`, `PaperLib.Matrix.inv_notayLowerFactor`,
  `PaperLib.Matrix.notayUpperFactor_mul_neg`, `PaperLib.Matrix.inv_notayUpperFactor`,
  `PaperLib.Matrix.isHermitian_notayPrimalPrecond`,
  `PaperLib.Matrix.isHermitian_notayStabilizedBlock`,
  `PaperLib.Matrix.isHermitian_saddleSchurComplement`, `PaperLib.Matrix.notayGammaA_pos`.
- Block structure, accretivity, and inverse: `PaperLib.Matrix.diagPart_fromBlocks`,
  `PaperLib.Matrix.PosDef.diagPart`, `PaperLib.Matrix.PosDef.fromBlocks_diag_complex`,
  `PaperLib.Matrix.notayTransformedMatrix_eq_fromBlocks`,
  `PaperLib.Matrix.diagPart_notayTransformedMatrix`,
  `PaperLib.Matrix.quadForm_le_of_smul_one`, `PaperLib.Matrix.notayPrimalPrecond_quadForm_ge`,
  `PaperLib.Matrix.posDef_notayPrimalPrecond`, `PaperLib.Matrix.posDef_saddleSchurComplement`,
  `PaperLib.Matrix.posDef_notayStabilizedBlock`,
  `PaperLib.Matrix.inv_saddleSchurComplement_quadForm_ge`,
  `PaperLib.Matrix.re_dotProduct_notayTransformedMatrix`,
  `PaperLib.Matrix.re_dotProduct_notayTransformedMatrix_pos`,
  `PaperLib.Matrix.isUnit_notayTransformedMatrix`,
  `PaperLib.Matrix.isUnit_amgCoarseMatrix_notayTransformedMatrix`,
  `PaperLib.Matrix.inv_notayTransformedMatrix`,
  `PaperLib.Matrix.inv_notayTransformedMatrix_primal_quadForm_ge`.

## References

- Y. Notay, *A New Analysis of Block Preconditioners for Saddle Point Problems*,
  SIAM J. Matrix Anal. Appl. (2014), DOI `10.1137/130911962`.
- Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003,
  DOI `10.1137/1.9780898718003`.
- G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed.,
  Johns Hopkins University Press, 2013, DOI `10.56021/9781421407944`.
-/

public section

open scoped ComplexOrder Matrix.Norms.L2Operator

open _root_.Matrix

namespace PaperLib.Matrix

/-! ### A. Weighted and diagonal two-grid approximation property -/

section ApproxProp
variable {I J : Type*} [Fintype I] [Fintype J]

/-- The pair `(X, P)` satisfies the `D`-weighted two-grid approximation property with constant `κ`
if for every `u : I → ℂ` there exists `v : J → ℂ` such that
`Re ⟨u - P v, D (u - P v)⟩ ≤ κ * Re ⟨u, X u⟩`. -/
def SatisfiesWeightedApproxProp (X D : Matrix I I ℂ) (P : Matrix I J ℂ) (κ : ℝ) : Prop :=
  ∀ u : I → ℂ, ∃ v : J → ℂ,
    (star (u - P *ᵥ v) ⬝ᵥ (D *ᵥ (u - P *ᵥ v))).re ≤ κ * (star u ⬝ᵥ (X *ᵥ u)).re

/-- Definitional unfolding of `PaperLib.Matrix.SatisfiesWeightedApproxProp`. -/
theorem satisfiesWeightedApproxProp_def (X D : Matrix I I ℂ) (P : Matrix I J ℂ) (κ : ℝ) :
    SatisfiesWeightedApproxProp X D P κ ↔
      ∀ u : I → ℂ, ∃ v : J → ℂ,
        (star (u - P *ᵥ v) ⬝ᵥ (D *ᵥ (u - P *ᵥ v))).re ≤ κ * (star u ⬝ᵥ (X *ᵥ u)).re := Iff.rfl

@[grind =] theorem satisfiesWeightedApproxProp_iff {X D : Matrix I I ℂ}
    {P : Matrix I J ℂ} {κ : ℝ} :
    SatisfiesWeightedApproxProp X D P κ ↔
      ∀ u : I → ℂ, ∃ v : J → ℂ,
        (star (u - P *ᵥ v) ⬝ᵥ (D *ᵥ (u - P *ᵥ v))).re ≤ κ * (star u ⬝ᵥ (X *ᵥ u)).re := Iff.rfl

/-- **Monotonicity of the weighted approximation constant**: when `X` is positive semidefinite and
`κ ≤ κ'`, the `D`-weighted approximation property transfers from `κ` to `κ'`. -/
theorem SatisfiesWeightedApproxProp.mono {X D : Matrix I I ℂ} {P : Matrix I J ℂ} {κ κ' : ℝ}
    (h : SatisfiesWeightedApproxProp X D P κ) (hX : X.PosSemidef) (hκ : κ ≤ κ') :
    SatisfiesWeightedApproxProp X D P κ' := fun u ↦ by
  obtain ⟨v, hv⟩ := h u
  have hnn : 0 ≤ (star u ⬝ᵥ (X *ᵥ u)).re :=
    (Complex.nonneg_iff.mp (hX.dotProduct_mulVec_nonneg u)).1
  exact ⟨v, hv.trans (mul_le_mul_of_nonneg_right hκ hnn)⟩

section DecidableEqI
variable [DecidableEq I]

/-- Identity-weighted specialization of `PaperLib.Matrix.SatisfiesWeightedApproxProp`. -/
theorem satisfiesWeightedApproxProp_one_iff (X : Matrix I I ℂ) (P : Matrix I J ℂ) (κ : ℝ) :
    SatisfiesWeightedApproxProp X 1 P κ ↔
      ∀ u : I → ℂ, ∃ v : J → ℂ,
        (star (u - P *ᵥ v) ⬝ᵥ (u - P *ᵥ v)).re ≤ κ * (star u ⬝ᵥ (X *ᵥ u)).re := by
  simp only [satisfiesWeightedApproxProp_iff, one_mulVec]

/-- Scalar-identity specialization of `PaperLib.Matrix.SatisfiesWeightedApproxProp` for
`D = (c : ℂ) • 1`. -/
theorem satisfiesWeightedApproxProp_smul_one_iff (X : Matrix I I ℂ) (P : Matrix I J ℂ)
    (c κ : ℝ) :
    SatisfiesWeightedApproxProp X ((c : ℂ) • 1) P κ ↔
      ∀ u : I → ℂ, ∃ v : J → ℂ,
        c * (star (u - P *ᵥ v) ⬝ᵥ (u - P *ᵥ v)).re ≤ κ * (star u ⬝ᵥ (X *ᵥ u)).re := by
  simp only [satisfiesWeightedApproxProp_iff, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul, Complex.re_ofReal_mul]

/-- The pair `(X, P)` satisfies the classical diagonal two-grid approximation property with
constant `κ` if it satisfies the `X.diagPart`-weighted two-grid approximation property with
constant `κ`. -/
def SatisfiesDiagApproxProp (X : Matrix I I ℂ) (P : Matrix I J ℂ) (κ : ℝ) : Prop :=
  SatisfiesWeightedApproxProp X X.diagPart P κ

/-- Definitional unfolding of `PaperLib.Matrix.SatisfiesDiagApproxProp`. -/
theorem satisfiesDiagApproxProp_def (X : Matrix I I ℂ) (P : Matrix I J ℂ) (κ : ℝ) :
    SatisfiesDiagApproxProp X P κ ↔ SatisfiesWeightedApproxProp X X.diagPart P κ := Iff.rfl

@[simp, grind =] theorem satisfiesDiagApproxProp_iff {X : Matrix I I ℂ} {P : Matrix I J ℂ}
    {κ : ℝ} :
    SatisfiesDiagApproxProp X P κ ↔ SatisfiesWeightedApproxProp X X.diagPart P κ := Iff.rfl

/-- Rewriting `PaperLib.Matrix.SatisfiesDiagApproxProp` when `X.diagPart = D`. -/
theorem satisfiesDiagApproxProp_iff_of_diagPart_eq {X D : Matrix I I ℂ} (hD : X.diagPart = D)
    (P : Matrix I J ℂ) (κ : ℝ) :
    SatisfiesDiagApproxProp X P κ ↔ SatisfiesWeightedApproxProp X D P κ := by
  rw [satisfiesDiagApproxProp_def, hD]

end DecidableEqI
end ApproxProp

/-! ### B. Damped two-grid matrix, saddle-point matrix, and Notay factors -/

section TwoGridDefs
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The `D`-damped post-smoothed Petrov–Galerkin two-grid error propagation matrix
`(1 - (ω : ℂ) • (D⁻¹ * X)) * amgErrorPropagation Pᴴ X P`. -/
noncomputable def weightedTwoGridMatrix (D X : Matrix I I ℂ) (P : Matrix I J ℂ) (ω : ℝ) :
    Matrix I I ℂ :=
  (1 - (ω : ℂ) • (D⁻¹ * X)) * amgErrorPropagation Pᴴ X P

/-- Definitional formula for `PaperLib.Matrix.weightedTwoGridMatrix`. -/
theorem weightedTwoGridMatrix_def (D X : Matrix I I ℂ) (P : Matrix I J ℂ) (ω : ℝ) :
    weightedTwoGridMatrix D X P ω =
      (1 - (ω : ℂ) • (D⁻¹ * X)) * amgErrorPropagation Pᴴ X P := by rfl

/-- Explicit matrix formula `(1 - ω D⁻¹ X)(1 - P (Pᴴ X P)⁻¹ Pᴴ X)` for
`PaperLib.Matrix.weightedTwoGridMatrix`. -/
theorem weightedTwoGridMatrix_eq (D X : Matrix I I ℂ) (P : Matrix I J ℂ) (ω : ℝ) :
    weightedTwoGridMatrix D X P ω =
      (1 - (ω : ℂ) • (D⁻¹ * X)) * (1 - P * (Pᴴ * X * P)⁻¹ * Pᴴ * X) := by
  rw [weightedTwoGridMatrix_def, amgErrorPropagation_def, amgCoarseCorrection_def,
    amgCoarseMatrix_def]

@[simp, grind =] theorem weightedTwoGridMatrix_zero_omega (D X : Matrix I I ℂ)
    (P : Matrix I J ℂ) :
    weightedTwoGridMatrix D X P 0 = amgErrorPropagation Pᴴ X P := by
  simp [weightedTwoGridMatrix_def]

/-- The damped-Jacobi post-smoothed two-grid matrix `weightedTwoGridMatrix X.diagPart X P ω`. -/
noncomputable def diagTwoGridMatrix (X : Matrix I I ℂ) (P : Matrix I J ℂ) (ω : ℝ) :
    Matrix I I ℂ :=
  weightedTwoGridMatrix X.diagPart X P ω

/-- Definitional formula for `PaperLib.Matrix.diagTwoGridMatrix`. -/
theorem diagTwoGridMatrix_def (X : Matrix I I ℂ) (P : Matrix I J ℂ) (ω : ℝ) :
    diagTwoGridMatrix X P ω = weightedTwoGridMatrix X.diagPart X P ω := by rfl

/-- When `X.diagPart = D`, `diagTwoGridMatrix X P ω` agrees with `weightedTwoGridMatrix D X P ω`. -/
theorem diagTwoGridMatrix_eq_weightedTwoGridMatrix_of_diagPart_eq {X D : Matrix I I ℂ}
    (hD : X.diagPart = D) (P : Matrix I J ℂ) (ω : ℝ) :
    diagTwoGridMatrix X P ω = weightedTwoGridMatrix D X P ω := by
  rw [diagTwoGridMatrix_def, hD]

@[simp, grind =] theorem diagTwoGridMatrix_zero_omega (X : Matrix I I ℂ) (P : Matrix I J ℂ) :
    diagTwoGridMatrix X P 0 = amgErrorPropagation Pᴴ X P := by
  simp [diagTwoGridMatrix_def]

end TwoGridDefs

section SaddleAndNotayDefs
variable {I₁ I₂ : Type*}

/-- The Hermitian $2 \times 2$ block saddle-point matrix `fromBlocks A Bᴴ B (-C)`. -/
def notaySaddlePointMatrix (A : Matrix I₁ I₁ ℂ) (B : Matrix I₂ I₁ ℂ) (C : Matrix I₂ I₂ ℂ) :
    Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) ℂ :=
  fromBlocks A Bᴴ B (-C)

/-- Definitional formula for `PaperLib.Matrix.notaySaddlePointMatrix`. -/
theorem notaySaddlePointMatrix_def (A : Matrix I₁ I₁ ℂ) (B : Matrix I₂ I₁ ℂ)
    (C : Matrix I₂ I₂ ℂ) :
    notaySaddlePointMatrix A B C = fromBlocks A Bᴴ B (-C) := by rfl

/-- If `A` and `C` are Hermitian, then `notaySaddlePointMatrix A B C` is Hermitian. -/
theorem isHermitian_notaySaddlePointMatrix {A : Matrix I₁ I₁ ℂ} {C : Matrix I₂ I₂ ℂ}
    (hA : A.IsHermitian) (hC : C.IsHermitian) (B : Matrix I₂ I₁ ℂ) :
    (notaySaddlePointMatrix A B C).IsHermitian := by
  rw [IsHermitian, notaySaddlePointMatrix_def, fromBlocks_conjTranspose, hA.eq, conjTranspose_neg,
    hC.eq, conjTranspose_conjTranspose]

section FactorsNoFintypeI2
variable [Fintype I₁] [DecidableEq I₁] [DecidableEq I₂]

/-- Notay's lower block-triangular involutive factor
`fromBlocks 1 0 ((α : ℂ) • (B * D_A⁻¹)) (-1)`. -/
noncomputable def notayLowerFactor (D_A : Matrix I₁ I₁ ℂ) (B : Matrix I₂ I₁ ℂ) (α : ℝ) :
    Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) ℂ :=
  fromBlocks 1 0 ((α : ℂ) • (B * D_A⁻¹)) (-1)

/-- Definitional formula for `PaperLib.Matrix.notayLowerFactor`. -/
theorem notayLowerFactor_def (D_A : Matrix I₁ I₁ ℂ) (B : Matrix I₂ I₁ ℂ) (α : ℝ) :
    notayLowerFactor D_A B α = fromBlocks 1 0 ((α : ℂ) • (B * D_A⁻¹)) (-1) := by rfl

/-- Notay's upper block-unitriangular factor `fromBlocks 1 (-((α : ℂ) • (D_A⁻¹ * Bᴴ))) 0 1`. -/
noncomputable def notayUpperFactor (D_A : Matrix I₁ I₁ ℂ) (B : Matrix I₂ I₁ ℂ) (α : ℝ) :
    Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) ℂ :=
  fromBlocks 1 (-((α : ℂ) • (D_A⁻¹ * Bᴴ))) 0 1

/-- Definitional formula for `PaperLib.Matrix.notayUpperFactor`. -/
theorem notayUpperFactor_def (D_A : Matrix I₁ I₁ ℂ) (B : Matrix I₂ I₁ ℂ) (α : ℝ) :
    notayUpperFactor D_A B α = fromBlocks 1 (-((α : ℂ) • (D_A⁻¹ * Bᴴ))) 0 1 := by rfl

@[simp, grind =] theorem notayUpperFactor_zero (D_A : Matrix I₁ I₁ ℂ) (B : Matrix I₂ I₁ ℂ) :
    notayUpperFactor D_A B 0 = 1 := by
  simp [notayUpperFactor_def, fromBlocks_one]

end FactorsNoFintypeI2

section FactorsMul
variable [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]

@[simp, grind =] theorem notayLowerFactor_mul_self (D_A : Matrix I₁ I₁ ℂ) (B : Matrix I₂ I₁ ℂ)
    (α : ℝ) :
    notayLowerFactor D_A B α * notayLowerFactor D_A B α = 1 := by
  rw [notayLowerFactor_def, fromBlocks_multiply]
  simp [fromBlocks_one]

/-- `notayLowerFactor D_A B α` is always invertible (in fact an involution). -/
theorem isUnit_notayLowerFactor (D_A : Matrix I₁ I₁ ℂ) (B : Matrix I₂ I₁ ℂ) (α : ℝ) :
    IsUnit (notayLowerFactor D_A B α) :=
  isUnit_iff_exists_inv.mpr ⟨notayLowerFactor D_A B α, notayLowerFactor_mul_self D_A B α⟩

@[simp, grind =] theorem inv_notayLowerFactor (D_A : Matrix I₁ I₁ ℂ) (B : Matrix I₂ I₁ ℂ)
    (α : ℝ) :
    (notayLowerFactor D_A B α)⁻¹ = notayLowerFactor D_A B α :=
  Matrix.inv_eq_right_inv (notayLowerFactor_mul_self D_A B α)

/-- `notayUpperFactor` satisfies `U_α * U_{-α} = 1`. -/
theorem notayUpperFactor_mul_neg (D_A : Matrix I₁ I₁ ℂ) (B : Matrix I₂ I₁ ℂ) (α : ℝ) :
    notayUpperFactor D_A B α * notayUpperFactor D_A B (-α) = 1 := by
  rw [notayUpperFactor_def, notayUpperFactor_def, fromBlocks_multiply]
  simp [fromBlocks_one]

/-- `notayUpperFactor D_A B α` is always invertible with inverse `notayUpperFactor D_A B (-α)`. -/
theorem isUnit_notayUpperFactor (D_A : Matrix I₁ I₁ ℂ) (B : Matrix I₂ I₁ ℂ) (α : ℝ) :
    IsUnit (notayUpperFactor D_A B α) :=
  isUnit_iff_exists_inv.mpr ⟨notayUpperFactor D_A B (-α), notayUpperFactor_mul_neg D_A B α⟩

@[simp, grind =] theorem inv_notayUpperFactor (D_A : Matrix I₁ I₁ ℂ) (B : Matrix I₂ I₁ ℂ)
    (α : ℝ) :
    (notayUpperFactor D_A B α)⁻¹ = notayUpperFactor D_A B (-α) :=
  Matrix.inv_eq_right_inv (notayUpperFactor_mul_neg D_A B α)

/-- Notay's transformed saddle-point operator `L_α * notaySaddlePointMatrix A B C * U_α`. -/
noncomputable def notayTransformedMatrix (A D_A : Matrix I₁ I₁ ℂ) (B : Matrix I₂ I₁ ℂ)
    (C : Matrix I₂ I₂ ℂ) (α : ℝ) : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) ℂ :=
  notayLowerFactor D_A B α * notaySaddlePointMatrix A B C * notayUpperFactor D_A B α

/-- Definitional formula for `PaperLib.Matrix.notayTransformedMatrix`. -/
theorem notayTransformedMatrix_def (A D_A : Matrix I₁ I₁ ℂ) (B : Matrix I₂ I₁ ℂ)
    (C : Matrix I₂ I₂ ℂ) (α : ℝ) :
    notayTransformedMatrix A D_A B C α =
      notayLowerFactor D_A B α * notaySaddlePointMatrix A B C * notayUpperFactor D_A B α := by rfl

end FactorsMul

section PrimalAndPressureBlocks
variable [Fintype I₁] [DecidableEq I₁]

/-- Notay's primal preconditioner block
`M_α = (2 * α : ℂ) • D_A⁻¹ - (α ^ 2 : ℂ) • (D_A⁻¹ * A * D_A⁻¹)`. -/
noncomputable def notayPrimalPrecond (A D_A : Matrix I₁ I₁ ℂ) (α : ℝ) : Matrix I₁ I₁ ℂ :=
  ((2 * α : ℝ) : ℂ) • D_A⁻¹ - ((α ^ 2 : ℝ) : ℂ) • (D_A⁻¹ * A * D_A⁻¹)

/-- Definitional formula for `PaperLib.Matrix.notayPrimalPrecond`. -/
theorem notayPrimalPrecond_def (A D_A : Matrix I₁ I₁ ℂ) (α : ℝ) :
    notayPrimalPrecond A D_A α =
      ((2 * α : ℝ) : ℂ) • D_A⁻¹ - ((α ^ 2 : ℝ) : ℂ) • (D_A⁻¹ * A * D_A⁻¹) := by rfl

@[simp, grind =] theorem notayPrimalPrecond_zero (A D_A : Matrix I₁ I₁ ℂ) :
    notayPrimalPrecond A D_A 0 = 0 := by
  simp [notayPrimalPrecond_def]

/-- If `A` and `D_A` are Hermitian, then `notayPrimalPrecond A D_A α` is Hermitian. -/
theorem isHermitian_notayPrimalPrecond {A D_A : Matrix I₁ I₁ ℂ} (hA : A.IsHermitian)
    (hDA : D_A.IsHermitian) (α : ℝ) : (notayPrimalPrecond A D_A α).IsHermitian := by
  rw [IsHermitian, notayPrimalPrecond_def, conjTranspose_sub, conjTranspose_smul,
    conjTranspose_smul, hDA.inv.eq, conjTranspose_mul, conjTranspose_mul, hDA.inv.eq, hA.eq,
    Matrix.mul_assoc, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]

/-- Notay's stabilized pressure block `C + B * notayPrimalPrecond A D_A α * Bᴴ`. -/
noncomputable def notayStabilizedBlock (A D_A : Matrix I₁ I₁ ℂ) (B : Matrix I₂ I₁ ℂ)
    (C : Matrix I₂ I₂ ℂ) (α : ℝ) : Matrix I₂ I₂ ℂ :=
  C + B * notayPrimalPrecond A D_A α * Bᴴ

/-- Definitional formula for `PaperLib.Matrix.notayStabilizedBlock`. -/
theorem notayStabilizedBlock_def (A D_A : Matrix I₁ I₁ ℂ) (B : Matrix I₂ I₁ ℂ)
    (C : Matrix I₂ I₂ ℂ) (α : ℝ) :
    notayStabilizedBlock A D_A B C α = C + B * notayPrimalPrecond A D_A α * Bᴴ := by rfl

@[simp, grind =] theorem notayStabilizedBlock_zero (A D_A : Matrix I₁ I₁ ℂ)
    (B : Matrix I₂ I₁ ℂ) (C : Matrix I₂ I₂ ℂ) :
    notayStabilizedBlock A D_A B C 0 = C := by
  simp [notayStabilizedBlock_def]

/-- If `A`, `D_A`, and `C` are Hermitian, then `notayStabilizedBlock A D_A B C α` is Hermitian. -/
theorem isHermitian_notayStabilizedBlock {A D_A : Matrix I₁ I₁ ℂ} {C : Matrix I₂ I₂ ℂ}
    (hA : A.IsHermitian) (hDA : D_A.IsHermitian) (hC : C.IsHermitian) (B : Matrix I₂ I₁ ℂ)
    (α : ℝ) :
    (notayStabilizedBlock A D_A B C α).IsHermitian := by
  rw [notayStabilizedBlock_def]
  exact hC.add (isHermitian_mul_mul_conjTranspose B (isHermitian_notayPrimalPrecond hA hDA α))

/-- The exact saddle-point pressure Schur complement `S = C + B * A⁻¹ * Bᴴ`. -/
noncomputable def saddleSchurComplement (A : Matrix I₁ I₁ ℂ) (B : Matrix I₂ I₁ ℂ)
    (C : Matrix I₂ I₂ ℂ) : Matrix I₂ I₂ ℂ :=
  C + B * A⁻¹ * Bᴴ

/-- Definitional formula for `PaperLib.Matrix.saddleSchurComplement`. -/
theorem saddleSchurComplement_def (A : Matrix I₁ I₁ ℂ) (B : Matrix I₂ I₁ ℂ)
    (C : Matrix I₂ I₂ ℂ) :
    saddleSchurComplement A B C = C + B * A⁻¹ * Bᴴ := by rfl

/-- If `A` and `C` are Hermitian, then `saddleSchurComplement A B C` is Hermitian. -/
theorem isHermitian_saddleSchurComplement {A : Matrix I₁ I₁ ℂ} {C : Matrix I₂ I₂ ℂ}
    (hA : A.IsHermitian) (hC : C.IsHermitian) (B : Matrix I₂ I₁ ℂ) :
    (saddleSchurComplement A B C).IsHermitian := by
  rw [saddleSchurComplement_def]
  exact hC.add (isHermitian_mul_mul_conjTranspose B hA.inv)

end PrimalAndPressureBlocks
end SaddleAndNotayDefs

section ScalarRateParameters

/-- Notay's effective primal inverse Loewner constant `γ̂_A = (α * (2 - α * μ_A))⁻¹`. -/
noncomputable def notayGammaA (α μ_A : ℝ) : ℝ :=
  (α * (2 - α * μ_A))⁻¹

/-- Definitional formula for `PaperLib.Matrix.notayGammaA`. -/
theorem notayGammaA_def (α μ_A : ℝ) :
    notayGammaA α μ_A = (α * (2 - α * μ_A))⁻¹ := by rfl

/-- For `0 < α` and `α * μ_A < 2`, `notayGammaA α μ_A` is strictly positive. -/
theorem notayGammaA_pos {α μ_A : ℝ} (hα : 0 < α) (hαμ : α * μ_A < 2) :
    0 < notayGammaA α μ_A :=
  inv_pos.mpr (mul_pos hα (sub_pos.mpr hαμ))

/-- Notay's five-branch two-grid spectral convergence factor `η(ω)`. -/
noncomputable def notayEta (κ_A κ_C γ_A γ_C ω : ℝ) : ℝ :=
  let γ_tilde := 2 * γ_A * γ_C / (γ_A + γ_C)
  let κ_tilde := 2 * κ_A * κ_C / (κ_A + κ_C)
  max (max (max (max (1 - ω / κ_A) (1 - ω / κ_C)) (ω * γ_A - 1)) (ω * γ_C - 1))
    (Real.sqrt (max 0 (1 - ω * (2 - ω * γ_tilde) / κ_tilde)))

/-- Definitional formula for `PaperLib.Matrix.notayEta`. -/
theorem notayEta_def (κ_A κ_C γ_A γ_C ω : ℝ) :
    notayEta κ_A κ_C γ_A γ_C ω =
      let γ_tilde := 2 * γ_A * γ_C / (γ_A + γ_C)
      let κ_tilde := 2 * κ_A * κ_C / (κ_A + κ_C)
      max (max (max (max (1 - ω / κ_A) (1 - ω / κ_C)) (ω * γ_A - 1)) (ω * γ_C - 1))
        (Real.sqrt (max 0 (1 - ω * (2 - ω * γ_tilde) / κ_tilde))) := by rfl

@[simp, grind =] theorem notayEta_zero_omega (κ_A κ_C γ_A γ_C : ℝ) :
    notayEta κ_A κ_C γ_A γ_C 0 = 1 := by
  simp [notayEta_def]

end ScalarRateParameters

/-! ### C. Block structure, strict accretivity, and exact inverse of the Notay operator -/

section DiagPartBlocks

/-- The diagonal part of a $2 \times 2$ block matrix decouples across the diagonal blocks. -/
@[simp, grind =] theorem diagPart_fromBlocks {I₁ I₂ R : Type*} [DecidableEq I₁] [DecidableEq I₂]
    [Zero R] (X₁₁ : Matrix I₁ I₁ R) (X₁₂ : Matrix I₁ I₂ R) (X₂₁ : Matrix I₂ I₁ R)
    (X₂₂ : Matrix I₂ I₂ R) :
    (fromBlocks X₁₁ X₁₂ X₂₁ X₂₂).diagPart = fromBlocks X₁₁.diagPart 0 0 X₂₂.diagPart := by
  ext (i₁ | i₂) (j₁ | j₂)
  · by_cases h : i₁ = j₁
    · subst h; simp
    · have hne : (Sum.inl i₁ : I₁ ⊕ I₂) ≠ Sum.inl j₁ := fun hEq ↦ h (Sum.inl.inj hEq)
      simp [h, hne]
  · simp
  · simp
  · by_cases h : i₂ = j₂
    · subst h; simp
    · have hne : (Sum.inr i₂ : I₁ ⊕ I₂) ≠ Sum.inr j₂ := fun hEq ↦ h (Sum.inr.inj hEq)
      simp [h, hne]

/-- The diagonal part of a Hermitian positive-definite complex matrix is positive definite. -/
theorem PosDef.diagPart {I : Type*} [Finite I] [DecidableEq I] {X : Matrix I I ℂ}
    (hX : X.PosDef) : X.diagPart.PosDef := by
  have := Fintype.ofFinite I
  rw [diagPart_def]
  exact PosDef.diagonal fun _ ↦ hX.diag_pos

/-- Block-diagonal combination of two Hermitian positive-definite matrices is positive definite. -/
theorem PosDef.fromBlocks_diag_complex {I₁ I₂ : Type*} [Finite I₁] [Finite I₂]
    {D₁ : Matrix I₁ I₁ ℂ} {D₂ : Matrix I₂ I₂ ℂ} (h₁ : D₁.PosDef) (h₂ : D₂.PosDef) :
    (fromBlocks D₁ 0 0 D₂).PosDef := by
  have := Fintype.ofFinite I₁
  have := Fintype.ofFinite I₂
  have hHerm : (fromBlocks D₁ 0 0 D₂).IsHermitian := by
    rw [IsHermitian, fromBlocks_conjTranspose, conjTranspose_zero, h₁.isHermitian.eq,
      h₂.isHermitian.eq]
    simp only [conjTranspose_zero]
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun z hz ↦ ?_⟩
  rw [← Sum.elim_comp_inl_inr z, fromBlocks_mulVec, dotProduct_block]
  have hsum : (Sum.elim (D₁ *ᵥ ((Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr)) ∘ Sum.inl) +
        (0 : Matrix I₁ I₂ ℂ) *ᵥ ((Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr)) ∘ Sum.inr))
      ((0 : Matrix I₂ I₁ ℂ) *ᵥ ((Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr)) ∘ Sum.inl) +
        D₂ *ᵥ ((Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr)) ∘ Sum.inr))) =
      Sum.elim (D₁ *ᵥ (z ∘ Sum.inl)) (D₂ *ᵥ (z ∘ Sum.inr)) := by
    ext (i | j)
    · simp
    · simp
  rw [hsum]
  have hs₁ : (star (Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr))) ∘ Sum.inl = star (z ∘ Sum.inl) := rfl
  have hs₂ : (star (Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr))) ∘ Sum.inr = star (z ∘ Sum.inr) := rfl
  have hc₁ : (Sum.elim (D₁ *ᵥ (z ∘ Sum.inl)) (D₂ *ᵥ (z ∘ Sum.inr))) ∘ Sum.inl =
      D₁ *ᵥ (z ∘ Sum.inl) := rfl
  have hc₂ : (Sum.elim (D₁ *ᵥ (z ∘ Sum.inl)) (D₂ *ᵥ (z ∘ Sum.inr))) ∘ Sum.inr =
      D₂ *ᵥ (z ∘ Sum.inr) := rfl
  rw [hs₁, hs₂, hc₁, hc₂]
  have hnn₁ := h₁.posSemidef.dotProduct_mulVec_nonneg (z ∘ Sum.inl)
  have hnn₂ := h₂.posSemidef.dotProduct_mulVec_nonneg (z ∘ Sum.inr)
  by_cases hz₁ : z ∘ Sum.inl = 0
  · have hz₂ : z ∘ Sum.inr ≠ 0 := fun hz₂ ↦ hz <| by
      rw [← Sum.elim_comp_inl_inr z, hz₁, hz₂]; ext (_ | _) <;> rfl
    exact add_pos_of_nonneg_of_pos hnn₁ (h₂.dotProduct_mulVec_pos hz₂)
  · exact add_pos_of_pos_of_nonneg (h₁.dotProduct_mulVec_pos hz₁) hnn₂

end DiagPartBlocks

section BlockExpansion
variable {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]

/-- **Unconditional $2 \times 2$ block expansion of `PaperLib.Matrix.notayTransformedMatrix`**:
holds for arbitrary complex blocks without positivity or invertibility hypotheses. -/
theorem notayTransformedMatrix_eq_fromBlocks (A D_A : Matrix I₁ I₁ ℂ) (B : Matrix I₂ I₁ ℂ)
    (C : Matrix I₂ I₂ ℂ) (α : ℝ) :
    notayTransformedMatrix A D_A B C α =
      fromBlocks A ((1 - (α : ℂ) • (A * D_A⁻¹)) * Bᴴ)
        (-(B * (1 - (α : ℂ) • (D_A⁻¹ * A)))) (notayStabilizedBlock A D_A B C α) := by
  rw [notayTransformedMatrix_def, notayLowerFactor_def, notaySaddlePointMatrix_def,
    notayUpperFactor_def, fromBlocks_multiply, fromBlocks_multiply, notayStabilizedBlock_def,
    notayPrimalPrecond_def]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    neg_one_mul, neg_neg, Matrix.mul_neg, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub]
  rw [fromBlocks_inj]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [Matrix.smul_mul, Matrix.mul_assoc]; abel
  · have hneg : (-1 : Matrix I₂ I₂ ℂ) * B = -B := by simp
    rw [Matrix.smul_mul, Matrix.mul_assoc B D_A⁻¹ A, hneg, neg_sub, sub_eq_add_neg, add_comm]
  · have h2 : ((2 * α : ℝ) : ℂ) = (α : ℂ) + (α : ℂ) := by push_cast; ring
    have hsq : ((α ^ 2 : ℝ) : ℂ) = (α : ℂ) * (α : ℂ) := by push_cast; ring
    rw [h2, hsq, add_smul]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, neg_mul, one_mul,
      smul_add, smul_neg, smul_smul]
    abel

/-- Diagonal part of `PaperLib.Matrix.notayTransformedMatrix`. -/
@[simp, grind =] theorem diagPart_notayTransformedMatrix (A D_A : Matrix I₁ I₁ ℂ)
    (B : Matrix I₂ I₁ ℂ) (C : Matrix I₂ I₂ ℂ) (α : ℝ) :
    (notayTransformedMatrix A D_A B C α).diagPart =
      fromBlocks A.diagPart 0 0 (notayStabilizedBlock A D_A B C α).diagPart := by
  rw [notayTransformedMatrix_eq_fromBlocks, diagPart_fromBlocks]

end BlockExpansion

section HermitianQuadFormHelpers
variable {I : Type*} [Fintype I]

/-- Imaginary part of `⟨x, M x⟩` vanishes when `M` is Hermitian. -/
theorem star_dotProduct_mulVec_self_im_eq_zero {M : Matrix I I ℂ} (hM : M.IsHermitian)
    (x : I → ℂ) : (star x ⬝ᵥ (M *ᵥ x)).im = 0 := by
  have hconj : star (star x ⬝ᵥ (M *ᵥ x)) = star x ⬝ᵥ (M *ᵥ x) := by
    calc star (star x ⬝ᵥ (M *ᵥ x))
      _ = star (M *ᵥ x) ⬝ᵥ x := by rw [star_dotProduct, dotProduct_comm, star_star]
      _ = (star x ᵥ* Mᴴ) ⬝ᵥ x := by rw [star_mulVec]
      _ = (star x ᵥ* M) ⬝ᵥ x := by rw [hM.eq]
      _ = star x ⬝ᵥ (M *ᵥ x) := (dotProduct_mulVec _ _ _).symm
  exact Complex.conj_eq_iff_im.mp hconj

private lemma coe_re_star_dotProduct_mulVec_self {M : Matrix I I ℂ} (hM : M.IsHermitian)
    (x : I → ℂ) : ((star x ⬝ᵥ (M *ᵥ x)).re : ℂ) = star x ⬝ᵥ (M *ᵥ x) :=
  Complex.ext rfl (star_dotProduct_mulVec_self_im_eq_zero hM x).symm

/-- Nonnegativity of `Re ⟨x, M x⟩` when `M` is Hermitian positive semidefinite. -/
theorem re_star_dotProduct_nonneg {M : Matrix I I ℂ} (hM : M.PosSemidef) (x : I → ℂ) :
    0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re :=
  (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg x)).1

/-- Strict positivity of `Re ⟨x, M x⟩` for `x ≠ 0` when `M` is Hermitian positive definite. -/
theorem re_star_dotProduct_pos {M : Matrix I I ℂ} (hM : M.PosDef) {x : I → ℂ}
    (hx : x ≠ 0) : 0 < (star x ⬝ᵥ (M *ᵥ x)).re :=
  (Complex.pos_iff.mp (hM.dotProduct_mulVec_pos hx)).1

/-- **Cauchy–Schwarz inequality for positive-semidefinite complex matrices**:
`‖star u ⬝ᵥ (M *ᵥ v)‖ ^ 2 ≤ Re ⟨u, M u⟩ * Re ⟨v, M v⟩`. -/
theorem norm_sq_dotProduct_mulVec_le {M : Matrix I I ℂ} (hM : M.PosSemidef)
    (u v : I → ℂ) :
    ‖star u ⬝ᵥ (M *ᵥ v)‖ ^ 2 ≤
      (star u ⬝ᵥ (M *ᵥ u)).re * (star v ⬝ᵥ (M *ᵥ v)).re := by
  set z : ℂ := star u ⬝ᵥ (M *ᵥ v)
  set a : ℝ := (star u ⬝ᵥ (M *ᵥ u)).re
  set b : ℝ := (star v ⬝ᵥ (M *ᵥ v)).re
  have ha : 0 ≤ a := re_star_dotProduct_nonneg hM u
  have hb : 0 ≤ b := re_star_dotProduct_nonneg hM v
  have hquad : ∀ c : ℂ, 0 ≤ a + 2 * (c * z).re + ‖c‖ ^ 2 * b := fun c ↦ by
    have hnn := re_star_dotProduct_nonneg hM (u + c • v)
    have hexp : star (u + c • v) ⬝ᵥ (M *ᵥ (u + c • v)) =
        star u ⬝ᵥ (M *ᵥ u) + c * z + star (c * z) + (star c * c) * (star v ⬝ᵥ (M *ᵥ v)) := by
      have hvu : star v ⬝ᵥ (M *ᵥ u) = star z := by
        dsimp only [z]
        calc star v ⬝ᵥ (M *ᵥ u)
          _ = (star v ᵥ* M) ⬝ᵥ u := dotProduct_mulVec _ _ _
          _ = (star v ᵥ* Mᴴ) ⬝ᵥ u := by rw [hM.isHermitian.eq]
          _ = star (M *ᵥ v) ⬝ᵥ u := by rw [← star_mulVec]
          _ = star (star u ⬝ᵥ (M *ᵥ v)) := by
                rw [dotProduct_comm, star_dotProduct, dotProduct_comm, star_star]
      rw [star_add, star_smul, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
        dotProduct_add, dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hvu, star_mul']
      ring
    have hcc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']
      push_cast; rfl
    have hre : (star (u + c • v) ⬝ᵥ (M *ᵥ (u + c • v))).re =
        a + 2 * (c * z).re + ‖c‖ ^ 2 * b := by
      rw [hexp, ← coe_re_star_dotProduct_mulVec_self hM.isHermitian v, hcc]
      simp only [Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.star_def,
        Complex.conj_re]
      ring
    linarith
  rcases eq_or_lt_of_le hb with hb0 | hb_pos
  · rw [← hb0, mul_zero]
    by_contra hz_pos
    have hz_ne : z ≠ 0 := fun hz0 ↦ hz_pos (by simp [hz0])
    have hzn : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz_ne)
    let t : ℝ := (a + 1) / (2 * ‖z‖ ^ 2)
    have hinst := hquad (-((t : ℂ) * star z))
    have hcz : (-((t : ℂ) * star z) * z).re = -(t * ‖z‖ ^ 2) := by
      have hsz : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul']
        push_cast; rfl
      rw [neg_mul, mul_assoc, hsz, ← Complex.ofReal_mul, Complex.neg_re, Complex.ofReal_re]
    rw [← hb0, mul_zero, add_zero, hcz] at hinst
    have hcancel : 2 * -(t * ‖z‖ ^ 2) = -(a + 1) := by
      dsimp only [t]; field_simp [hzn.ne']
    linarith
  · have hinst := hquad (-(((b⁻¹ : ℝ) : ℂ) * star z))
    have hcz : (-(((b⁻¹ : ℝ) : ℂ) * star z) * z).re = -(b⁻¹ * ‖z‖ ^ 2) := by
      have hsz : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul']
        push_cast; rfl
      rw [neg_mul, mul_assoc, hsz, ← Complex.ofReal_mul, Complex.neg_re, Complex.ofReal_re]
    have hcn : ‖-(((b⁻¹ : ℝ) : ℂ) * star z)‖ ^ 2 = b⁻¹ ^ 2 * ‖z‖ ^ 2 := by
      rw [norm_neg, norm_mul, Complex.norm_real, norm_star, Real.norm_of_nonneg (inv_nonneg.mpr hb),
        mul_pow]
    rw [hcz, hcn] at hinst
    have hsimp : a + 2 * -(b⁻¹ * ‖z‖ ^ 2) + b⁻¹ ^ 2 * ‖z‖ ^ 2 * b = a - b⁻¹ * ‖z‖ ^ 2 := by
      have hne : b ≠ 0 := hb_pos.ne'
      field_simp; ring
    rw [hsimp] at hinst
    have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.mp hinst) hb
    rw [← mul_assoc, mul_inv_cancel₀ hb_pos.ne', one_mul] at hmul
    exact hmul.trans (mul_comm b a).le

/-- Real Cauchy–Schwarz inequality for positive-semidefinite complex matrices:
`(Re ⟨u, M v⟩) ^ 2 ≤ Re ⟨u, M u⟩ * Re ⟨v, M v⟩`. -/
theorem re_sq_dotProduct_mulVec_le {M : Matrix I I ℂ} (hM : M.PosSemidef)
    (u v : I → ℂ) :
    ((star u ⬝ᵥ (M *ᵥ v)).re) ^ 2 ≤
      (star u ⬝ᵥ (M *ᵥ u)).re * (star v ⬝ᵥ (M *ᵥ v)).re := by
  have hle : |(star u ⬝ᵥ (M *ᵥ v)).re| ≤ ‖star u ⬝ᵥ (M *ᵥ v)‖ := Complex.abs_re_le_norm _
  have hsq : ((star u ⬝ᵥ (M *ᵥ v)).re) ^ 2 ≤ ‖star u ⬝ᵥ (M *ᵥ v)‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  exact hsq.trans (norm_sq_dotProduct_mulVec_le hM u v)

/-- General inverse quadratic-form lower bound: if `S` and `D` are Hermitian positive definite and
`⟨q, S q⟩ ≤ γ ⟨q, D q⟩` with `0 < γ`, then `γ⁻¹ ⟨y, D⁻¹ y⟩ ≤ ⟨y, S⁻¹ y⟩`. -/
theorem inv_quadForm_ge_of_quadForm_le [DecidableEq I] {S D : Matrix I I ℂ}
    (hS : S.PosDef) (hD : D.PosDef) {γ : ℝ} (hγ : 0 < γ)
    (hle : ∀ q : I → ℂ, (star q ⬝ᵥ (S *ᵥ q)).re ≤ γ * (star q ⬝ᵥ (D *ᵥ q)).re)
    (y : I → ℂ) :
    γ⁻¹ * (star y ⬝ᵥ (D⁻¹ *ᵥ y)).re ≤ (star y ⬝ᵥ (S⁻¹ *ᵥ y)).re := by
  by_cases hy : y = 0
  · subst hy; simp
  · set q : I → ℂ := S⁻¹ *ᵥ y
    set p : I → ℂ := D⁻¹ *ᵥ y
    have hSq : S *ᵥ q = y := by
      dsimp only [q]
      rw [mulVec_mulVec, mul_nonsing_inv S (S.isUnit_iff_isUnit_det.mp hS.isUnit), one_mulVec]
    have hDp : D *ᵥ p = y := by
      dsimp only [p]
      rw [mulVec_mulVec, mul_nonsing_inv D (D.isUnit_iff_isUnit_det.mp hD.isUnit), one_mulVec]
    have hpSq : star p ⬝ᵥ (S *ᵥ q) = star y ⬝ᵥ (D⁻¹ *ᵥ y) := by
      calc star p ⬝ᵥ (S *ᵥ q)
        _ = star p ⬝ᵥ y := by rw [hSq]
        _ = (star y ᵥ* D⁻¹) ⬝ᵥ y := by
              have hstar : star p = star y ᵥ* D⁻¹ := by
                dsimp only [p]; rw [star_mulVec, hD.inv.isHermitian.eq]
              rw [hstar]
        _ = star y ⬝ᵥ (D⁻¹ *ᵥ y) := (dotProduct_mulVec _ _ _).symm
    have hpDp : star p ⬝ᵥ (D *ᵥ p) = star y ⬝ᵥ (D⁻¹ *ᵥ y) := by
      calc star p ⬝ᵥ (D *ᵥ p)
        _ = star p ⬝ᵥ y := by rw [hDp]
        _ = (star y ᵥ* D⁻¹) ⬝ᵥ y := by
              have hstar : star p = star y ᵥ* D⁻¹ := by
                dsimp only [p]; rw [star_mulVec, hD.inv.isHermitian.eq]
              rw [hstar]
        _ = star y ⬝ᵥ (D⁻¹ *ᵥ y) := (dotProduct_mulVec _ _ _).symm
    have hqSq : star q ⬝ᵥ (S *ᵥ q) = star y ⬝ᵥ (S⁻¹ *ᵥ y) := by
      calc star q ⬝ᵥ (S *ᵥ q)
        _ = star q ⬝ᵥ y := by rw [hSq]
        _ = (star y ᵥ* S⁻¹) ⬝ᵥ y := by
              have hstar : star q = star y ᵥ* S⁻¹ := by
                dsimp only [q]; rw [star_mulVec, hS.inv.isHermitian.eq]
              rw [hstar]
        _ = star y ⬝ᵥ (S⁻¹ *ᵥ y) := (dotProduct_mulVec _ _ _).symm
    have hcs := re_sq_dotProduct_mulVec_le hS.posSemidef p q
    rw [hpSq, hqSq] at hcs
    have hpS_le : (star p ⬝ᵥ (S *ᵥ p)).re ≤ γ * (star y ⬝ᵥ (D⁻¹ *ᵥ y)).re := by
      simpa [hpDp] using hle p
    have hprod_le :
        (star p ⬝ᵥ (S *ᵥ p)).re * (star y ⬝ᵥ (S⁻¹ *ᵥ y)).re ≤
          (γ * (star y ⬝ᵥ (D⁻¹ *ᵥ y)).re) * (star y ⬝ᵥ (S⁻¹ *ᵥ y)).re :=
      mul_le_mul_of_nonneg_right hpS_le (re_star_dotProduct_nonneg hS.inv.posSemidef y)
    have hDinv_pos : 0 < (star y ⬝ᵥ (D⁻¹ *ᵥ y)).re := re_star_dotProduct_pos hD.inv hy
    have hsq_le : (star y ⬝ᵥ (D⁻¹ *ᵥ y)).re * (star y ⬝ᵥ (D⁻¹ *ᵥ y)).re ≤
        (star y ⬝ᵥ (D⁻¹ *ᵥ y)).re * (γ * (star y ⬝ᵥ (S⁻¹ *ᵥ y)).re) := by
      calc (star y ⬝ᵥ (D⁻¹ *ᵥ y)).re * (star y ⬝ᵥ (D⁻¹ *ᵥ y)).re
        _ = (star y ⬝ᵥ (D⁻¹ *ᵥ y)).re ^ 2 := (sq _).symm
        _ ≤ (γ * (star y ⬝ᵥ (D⁻¹ *ᵥ y)).re) * (star y ⬝ᵥ (S⁻¹ *ᵥ y)).re := hcs.trans hprod_le
        _ = (star y ⬝ᵥ (D⁻¹ *ᵥ y)).re * (γ * (star y ⬝ᵥ (S⁻¹ *ᵥ y)).re) := by ring
    exact (inv_mul_le_iff₀ hγ).mpr (le_of_mul_le_mul_left hsq_le hDinv_pos)

end HermitianQuadFormHelpers

section PropNotayPosDefInv
variable {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁]

/-- **Operator-norm quadratic-form bound for scalar-identity diagonal preconditioning**: when
`0 < c` and `D_A = (c : ℂ) • 1`, `Re ⟨x, A x⟩ ≤ ‖D_A⁻¹ * A‖ * Re ⟨x, D_A x⟩` for every
`x : I₁ → ℂ`. -/
theorem quadForm_le_of_smul_one {A D_A : Matrix I₁ I₁ ℂ} {c : ℝ} (hc : 0 < c)
    (hDA : D_A = (c : ℂ) • 1) (x : I₁ → ℂ) :
    (star x ⬝ᵥ (A *ᵥ x)).re ≤ ‖D_A⁻¹ * A‖ * (star x ⬝ᵥ (D_A *ᵥ x)).re := by
  have hDA_mul : D_A * (((c⁻¹ : ℝ) : ℂ) • (1 : Matrix I₁ I₁ ℂ)) = 1 := by
    rw [hDA, smul_mul_smul_comm, Matrix.one_mul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne',
      Complex.ofReal_one, one_smul]
  have hDA_inv : D_A⁻¹ = ((c⁻¹ : ℝ) : ℂ) • 1 := Matrix.inv_eq_right_inv hDA_mul
  have hAx : A *ᵥ x = (c : ℂ) • ((D_A⁻¹ * A) *ᵥ x) := by
    rw [hDA_inv, smul_one_mul, smul_mulVec, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_smul]
  let xE : EuclideanSpace ℂ I₁ := WithLp.toLp 2 x
  let yE : EuclideanSpace ℂ I₁ := (D_A⁻¹ * A).toEuclideanLin xE
  have hinner : @inner ℂ (EuclideanSpace ℂ I₁) _ xE yE = star x ⬝ᵥ ((D_A⁻¹ * A) *ᵥ x) := by
    rw [PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply]
    change yE.ofLp i * starRingEnd ℂ (xE.ofLp i) = star (x i) * ((D_A⁻¹ * A) *ᵥ x) i
    rw [mul_comm]
    rfl
  have hre_le : (star x ⬝ᵥ ((D_A⁻¹ * A) *ᵥ x)).re ≤ ‖D_A⁻¹ * A‖ * ‖xE‖ ^ 2 := by
    calc (star x ⬝ᵥ ((D_A⁻¹ * A) *ᵥ x)).re
      _ ≤ ‖star x ⬝ᵥ ((D_A⁻¹ * A) *ᵥ x)‖ := Complex.re_le_norm _
      _ = ‖@inner ℂ (EuclideanSpace ℂ I₁) _ xE yE‖ := by rw [hinner]
      _ ≤ ‖xE‖ * ‖yE‖ := norm_inner_le_norm xE yE
      _ ≤ ‖xE‖ * (‖D_A⁻¹ * A‖ * ‖xE‖) :=
            mul_le_mul_of_nonneg_left ((D_A⁻¹ * A).l2_opNorm_mulVec xE) (norm_nonneg xE)
      _ = ‖D_A⁻¹ * A‖ * ‖xE‖ ^ 2 := by ring
  have hnorm_sq : ‖xE‖ ^ 2 = (star x ⬝ᵥ x).re := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : star (x i) * x i = ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']
      push_cast; rfl
    change ‖xE i‖ ^ 2 = (star (x i) * x i).re
    rw [hmul, Complex.ofReal_re]
  have hDAx : (star x ⬝ᵥ (D_A *ᵥ x)).re = c * ‖xE‖ ^ 2 := by
    rw [hDA, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
      hnorm_sq]
  rw [hAx, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, hDAx]
  calc c * (star x ⬝ᵥ ((D_A⁻¹ * A) *ᵥ x)).re
    _ ≤ c * (‖D_A⁻¹ * A‖ * ‖xE‖ ^ 2) := mul_le_mul_of_nonneg_left hre_le hc.le
    _ = ‖D_A⁻¹ * A‖ * (c * ‖xE‖ ^ 2) := by ring

/-- **Loewner lower bound for `PaperLib.Matrix.notayPrimalPrecond`**:
`(notayGammaA α μ_A)⁻¹ * Re ⟨y, D_A⁻¹ y⟩ ≤ Re ⟨y, M_α y⟩`. -/
theorem notayPrimalPrecond_quadForm_ge {A D_A : Matrix I₁ I₁ ℂ} {α μ_A : ℝ}
    (hDA : D_A.PosDef) (hA_le : ∀ x : I₁ → ℂ, (star x ⬝ᵥ (A *ᵥ x)).re ≤
      μ_A * (star x ⬝ᵥ (D_A *ᵥ x)).re)
    (y : I₁ → ℂ) :
    (notayGammaA α μ_A)⁻¹ * (star y ⬝ᵥ (D_A⁻¹ *ᵥ y)).re ≤
      (star y ⬝ᵥ (notayPrimalPrecond A D_A α *ᵥ y)).re := by
  set x : I₁ → ℂ := D_A⁻¹ *ᵥ y
  have hDAx : D_A *ᵥ x = y := by
    dsimp only [x]
    rw [mulVec_mulVec, mul_nonsing_inv D_A (D_A.isUnit_iff_isUnit_det.mp hDA.isUnit), one_mulVec]
  have hyDA : star y ⬝ᵥ (D_A⁻¹ *ᵥ y) = star x ⬝ᵥ (D_A *ᵥ x) := by
    calc star y ⬝ᵥ (D_A⁻¹ *ᵥ y)
      _ = star (D_A *ᵥ x) ⬝ᵥ x := by rw [hDAx]
      _ = (star x ᵥ* D_A) ⬝ᵥ x := by rw [star_mulVec, hDA.isHermitian.eq]
      _ = star x ⬝ᵥ (D_A *ᵥ x) := (dotProduct_mulVec (star x) D_A x).symm
  have hyADA : star y ⬝ᵥ ((D_A⁻¹ * A * D_A⁻¹) *ᵥ y) = star x ⬝ᵥ (A *ᵥ x) := by
    calc star y ⬝ᵥ ((D_A⁻¹ * A * D_A⁻¹) *ᵥ y)
      _ = star y ⬝ᵥ ((D_A⁻¹ * A) *ᵥ x) := by
            dsimp only [x]; rw [← mulVec_mulVec]
      _ = star y ⬝ᵥ (D_A⁻¹ *ᵥ (A *ᵥ x)) := by rw [← mulVec_mulVec]
      _ = (star y ᵥ* D_A⁻¹) ⬝ᵥ (A *ᵥ x) := dotProduct_mulVec (star y) D_A⁻¹ (A *ᵥ x)
      _ = star x ⬝ᵥ (A *ᵥ x) := by
            have hstar : star y ᵥ* D_A⁻¹ = star x := by
              rw [show star y ᵥ* D_A⁻¹ = star y ᵥ* D_A⁻¹ᴴ from by rw [hDA.inv.isHermitian.eq],
                ← star_mulVec D_A⁻¹ y]
            rw [hstar]
  rw [notayPrimalPrecond_def, sub_mulVec, smul_mulVec, smul_mulVec, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hyDA, hyADA,
    Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, notayGammaA_def, inv_inv]
  have hsq : 0 ≤ α ^ 2 := sq_nonneg α
  nlinarith [hA_le x, mul_le_mul_of_nonneg_left (hA_le x) hsq]

/-- **Positive definiteness of `PaperLib.Matrix.notayPrimalPrecond`**: for `0 < α` and
`α * μ_A < 2`, `notayPrimalPrecond A D_A α` is Hermitian positive definite. -/
theorem posDef_notayPrimalPrecond {A D_A : Matrix I₁ I₁ ℂ} {α μ_A : ℝ}
    (hA : A.PosDef) (hDA : D_A.PosDef) (hα : 0 < α) (hαμ : α * μ_A < 2)
    (hA_le : ∀ x : I₁ → ℂ, (star x ⬝ᵥ (A *ᵥ x)).re ≤ μ_A * (star x ⬝ᵥ (D_A *ᵥ x)).re) :
    (notayPrimalPrecond A D_A α).PosDef := by
  have hHerm := isHermitian_notayPrimalPrecond hA.isHermitian hDA.isHermitian α
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun y hy ↦ ?_⟩
  rw [Complex.pos_iff]
  refine ⟨?_, (star_dotProduct_mulVec_self_im_eq_zero hHerm y).symm⟩
  have hγ_inv_pos : 0 < (notayGammaA α μ_A)⁻¹ := inv_pos.mpr (notayGammaA_pos hα hαμ)
  exact lt_of_lt_of_le (mul_pos hγ_inv_pos (re_star_dotProduct_pos hDA.inv hy))
    (notayPrimalPrecond_quadForm_ge hDA hA_le y)

section WithFintypeI2
variable [Fintype I₂]

omit [DecidableEq I₁] in
private lemma posDef_add_mul_mul_conjTranspose {M : Matrix I₁ I₁ ℂ} {B : Matrix I₂ I₁ ℂ}
    {C : Matrix I₂ I₂ ℂ} (hM : M.PosDef) (hC : C.PosSemidef)
    (hBC : ∀ q : I₂ → ℂ, Bᴴ *ᵥ q = 0 → C *ᵥ q = 0 → q = 0) :
    (C + B * M * Bᴴ).PosDef := by
  have hHerm : (C + B * M * Bᴴ).IsHermitian :=
    hC.isHermitian.add (isHermitian_mul_mul_conjTranspose B hM.isHermitian)
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun q hq ↦ ?_⟩
  have hsum : star q ⬝ᵥ ((C + B * M * Bᴴ) *ᵥ q) =
      star q ⬝ᵥ (C *ᵥ q) + star (Bᴴ *ᵥ q) ⬝ᵥ (M *ᵥ (Bᴴ *ᵥ q)) := by
    rw [add_mulVec, dotProduct_add]
    congr 1
    calc star q ⬝ᵥ ((B * M * Bᴴ) *ᵥ q)
      _ = star q ⬝ᵥ ((B * M) *ᵥ (Bᴴ *ᵥ q)) := by rw [← mulVec_mulVec]
      _ = star q ⬝ᵥ (B *ᵥ (M *ᵥ (Bᴴ *ᵥ q))) := by rw [← mulVec_mulVec]
      _ = (star q ᵥ* B) ⬝ᵥ (M *ᵥ (Bᴴ *ᵥ q)) := dotProduct_mulVec _ _ _
      _ = star (Bᴴ *ᵥ q) ⬝ᵥ (M *ᵥ (Bᴴ *ᵥ q)) := by
            rw [show star q ᵥ* B = star (Bᴴ *ᵥ q) by
              rw [star_mulVec, conjTranspose_conjTranspose]]
  rw [hsum]
  have hC_nn := hC.dotProduct_mulVec_nonneg q
  have hM_nn := hM.posSemidef.dotProduct_mulVec_nonneg (Bᴴ *ᵥ q)
  by_cases hBq : Bᴴ *ᵥ q = 0
  · have hCq_ne : C *ᵥ q ≠ 0 := fun hCq ↦ hq (hBC q hBq hCq)
    have hCq_pos : 0 < star q ⬝ᵥ (C *ᵥ q) :=
      lt_of_le_of_ne hC_nn (fun h0 ↦ hCq_ne (hC.dotProduct_mulVec_zero_iff.mp h0.symm))
    exact add_pos_of_pos_of_nonneg hCq_pos hM_nn
  · exact add_pos_of_nonneg_of_pos hC_nn (hM.dotProduct_mulVec_pos hBq)

/-- **Positive definiteness of `PaperLib.Matrix.saddleSchurComplement`**: when `A` is positive
definite, `C` is positive semidefinite, and `ker(Bᴴ) ∩ ker(C) = {0}`, `C + B * A⁻¹ * Bᴴ` is
positive definite. -/
theorem posDef_saddleSchurComplement {A : Matrix I₁ I₁ ℂ} {B : Matrix I₂ I₁ ℂ}
    {C : Matrix I₂ I₂ ℂ} (hA : A.PosDef) (hC : C.PosSemidef)
    (hBC : ∀ q : I₂ → ℂ, Bᴴ *ᵥ q = 0 → C *ᵥ q = 0 → q = 0) :
    (saddleSchurComplement A B C).PosDef := by
  rw [saddleSchurComplement_def]
  exact posDef_add_mul_mul_conjTranspose hA.inv hC hBC

/-- **Positive definiteness of `PaperLib.Matrix.notayStabilizedBlock`**: under Notay's scaling
condition `0 < α` and `α * μ_A < 2`, `notayStabilizedBlock A D_A B C α` is Hermitian positive
definite. -/
theorem posDef_notayStabilizedBlock {A D_A : Matrix I₁ I₁ ℂ} {B : Matrix I₂ I₁ ℂ}
    {C : Matrix I₂ I₂ ℂ} {α μ_A : ℝ} (hA : A.PosDef) (hDA : D_A.PosDef) (hC : C.PosSemidef)
    (hBC : ∀ q : I₂ → ℂ, Bᴴ *ᵥ q = 0 → C *ᵥ q = 0 → q = 0) (hα : 0 < α) (hαμ : α * μ_A < 2)
    (hA_le : ∀ x : I₁ → ℂ, (star x ⬝ᵥ (A *ᵥ x)).re ≤ μ_A * (star x ⬝ᵥ (D_A *ᵥ x)).re) :
    (notayStabilizedBlock A D_A B C α).PosDef := by
  rw [notayStabilizedBlock_def]
  exact posDef_add_mul_mul_conjTranspose (posDef_notayPrimalPrecond hA hDA hα hαμ hA_le) hC hBC

section WithDecidableEqI2
variable [DecidableEq I₂]

/-- **Inverse Schur-complement Loewner lower bound**: if `⟨q, S q⟩ ≤ γ_C ⟨q, D_C q⟩` with
`0 < γ_C`, then `γ_C⁻¹ ⟨y₂, D_C⁻¹ y₂⟩ ≤ ⟨y₂, S⁻¹ y₂⟩`. -/
theorem inv_saddleSchurComplement_quadForm_ge {A : Matrix I₁ I₁ ℂ} {B : Matrix I₂ I₁ ℂ}
    {C D_C : Matrix I₂ I₂ ℂ} {γ_C : ℝ} (hA : A.PosDef) (hC : C.PosSemidef)
    (hBC : ∀ q : I₂ → ℂ, Bᴴ *ᵥ q = 0 → C *ᵥ q = 0 → q = 0) (hDC : D_C.PosDef)
    (hγC : 0 < γ_C)
    (hS_le : ∀ q : I₂ → ℂ, (star q ⬝ᵥ (saddleSchurComplement A B C *ᵥ q)).re ≤
      γ_C * (star q ⬝ᵥ (D_C *ᵥ q)).re)
    (y₂ : I₂ → ℂ) :
    γ_C⁻¹ * (star y₂ ⬝ᵥ (D_C⁻¹ *ᵥ y₂)).re ≤
      (star y₂ ⬝ᵥ ((saddleSchurComplement A B C)⁻¹ *ᵥ y₂)).re :=
  inv_quadForm_ge_of_quadForm_le (posDef_saddleSchurComplement hA hC hBC) hDC hγC hS_le y₂

/-- **Skew-Hermitian off-diagonal cancellation for `PaperLib.Matrix.notayTransformedMatrix`**:
whenever `A` and `D_A` are Hermitian, the real part of the quadratic form of
`notayTransformedMatrix` decouples into the sum of its diagonal block quadratic forms. -/
theorem re_dotProduct_notayTransformedMatrix {A D_A : Matrix I₁ I₁ ℂ} (hA : A.IsHermitian)
    (hDA : D_A.IsHermitian) (B : Matrix I₂ I₁ ℂ) (C : Matrix I₂ I₂ ℂ) (α : ℝ)
    (z : I₁ ⊕ I₂ → ℂ) :
    (star z ⬝ᵥ (notayTransformedMatrix A D_A B C α *ᵥ z)).re =
      (star (z ∘ Sum.inl) ⬝ᵥ (A *ᵥ (z ∘ Sum.inl))).re +
        (star (z ∘ Sum.inr) ⬝ᵥ (notayStabilizedBlock A D_A B C α *ᵥ (z ∘ Sum.inr))).re := by
  set z₁ : I₁ → ℂ := z ∘ Sum.inl
  set z₂ : I₂ → ℂ := z ∘ Sum.inr
  set G : Matrix I₁ I₂ ℂ := (1 - (α : ℂ) • (A * D_A⁻¹)) * Bᴴ
  have hG_adj : Gᴴ = B * (1 - (α : ℂ) • (D_A⁻¹ * A)) := by
    dsimp only [G]
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_sub, conjTranspose_one,
      conjTranspose_smul, conjTranspose_mul, hDA.inv.eq, hA.eq, Complex.star_def,
      Complex.conj_ofReal]
  have hz : z = Sum.elim z₁ z₂ := (Sum.elim_comp_inl_inr z).symm
  conv_lhs => rw [hz, notayTransformedMatrix_eq_fromBlocks]
  rw [show ((1 - (α : ℂ) • (A * D_A⁻¹)) * Bᴴ) = G from rfl,
    show -(B * (1 - (α : ℂ) • (D_A⁻¹ * A))) = -Gᴴ by rw [hG_adj],
    fromBlocks_mulVec, dotProduct_block]
  have hs₁ : (star (Sum.elim z₁ z₂)) ∘ Sum.inl = star z₁ := rfl
  have hs₂ : (star (Sum.elim z₁ z₂)) ∘ Sum.inr = star z₂ := rfl
  have h1 : (Sum.elim (A *ᵥ (Sum.elim z₁ z₂ ∘ Sum.inl) + G *ᵥ (Sum.elim z₁ z₂ ∘ Sum.inr))
      ((-Gᴴ) *ᵥ (Sum.elim z₁ z₂ ∘ Sum.inl) +
        notayStabilizedBlock A D_A B C α *ᵥ (Sum.elim z₁ z₂ ∘ Sum.inr))) ∘ Sum.inl =
      A *ᵥ z₁ + G *ᵥ z₂ := rfl
  have h2 : (Sum.elim (A *ᵥ (Sum.elim z₁ z₂ ∘ Sum.inl) + G *ᵥ (Sum.elim z₁ z₂ ∘ Sum.inr))
      ((-Gᴴ) *ᵥ (Sum.elim z₁ z₂ ∘ Sum.inl) +
        notayStabilizedBlock A D_A B C α *ᵥ (Sum.elim z₁ z₂ ∘ Sum.inr))) ∘ Sum.inr =
      (-Gᴴ) *ᵥ z₁ + notayStabilizedBlock A D_A B C α *ᵥ z₂ := rfl
  rw [hs₁, hs₂, h1, h2, dotProduct_add, dotProduct_add, neg_mulVec, dotProduct_neg]
  have hskew : star z₂ ⬝ᵥ (Gᴴ *ᵥ z₁) = star (star z₁ ⬝ᵥ (G *ᵥ z₂)) := by
    calc star z₂ ⬝ᵥ (Gᴴ *ᵥ z₁)
      _ = (star z₂ ᵥ* Gᴴ) ⬝ᵥ z₁ := dotProduct_mulVec _ _ _
      _ = star (G *ᵥ z₂) ⬝ᵥ z₁ := by rw [← star_mulVec]
      _ = star (star z₁ ⬝ᵥ (G *ᵥ z₂)) := by
            rw [dotProduct_comm, star_dotProduct, dotProduct_comm, star_star]
  rw [hskew]
  simp only [Complex.add_re, Complex.neg_re, Complex.star_def, Complex.conj_re]
  ring

/-- **Strict accretivity of `PaperLib.Matrix.notayTransformedMatrix`**: for every nonzero vector
`z : I₁ ⊕ I₂ → ℂ`, `0 < Re ⟨z, Â_α z⟩`. -/
theorem re_dotProduct_notayTransformedMatrix_pos {A D_A : Matrix I₁ I₁ ℂ} {B : Matrix I₂ I₁ ℂ}
    {C : Matrix I₂ I₂ ℂ} {α μ_A : ℝ} (hA : A.PosDef) (hDA : D_A.PosDef) (hC : C.PosSemidef)
    (hBC : ∀ q : I₂ → ℂ, Bᴴ *ᵥ q = 0 → C *ᵥ q = 0 → q = 0) (hα : 0 < α) (hαμ : α * μ_A < 2)
    (hA_le : ∀ x : I₁ → ℂ, (star x ⬝ᵥ (A *ᵥ x)).re ≤ μ_A * (star x ⬝ᵥ (D_A *ᵥ x)).re)
    {z : I₁ ⊕ I₂ → ℂ} (hz : z ≠ 0) :
    0 < (star z ⬝ᵥ (notayTransformedMatrix A D_A B C α *ᵥ z)).re := by
  have hChat := posDef_notayStabilizedBlock hA hDA hC hBC hα hαμ hA_le
  rw [re_dotProduct_notayTransformedMatrix hA.isHermitian hDA.isHermitian]
  by_cases hz₁ : z ∘ Sum.inl = 0
  · have hz₂ : z ∘ Sum.inr ≠ 0 := fun hz₂ ↦ hz <| by
      rw [← Sum.elim_comp_inl_inr z, hz₁, hz₂]; ext (_ | _) <;> rfl
    exact add_pos_of_nonneg_of_pos (re_star_dotProduct_nonneg hA.posSemidef _)
      (re_star_dotProduct_pos hChat hz₂)
  · exact add_pos_of_pos_of_nonneg (re_star_dotProduct_pos hA hz₁)
      (re_star_dotProduct_nonneg hChat.posSemidef _)

/-- Invertibility criterion via strict accretivity of the complex quadratic form. -/
theorem isUnit_of_re_dotProduct_pos {I : Type*} [Fintype I] [DecidableEq I]
    {X : Matrix I I ℂ} (hpos : ∀ z : I → ℂ, z ≠ 0 → 0 < (star z ⬝ᵥ (X *ᵥ z)).re) :
    IsUnit X := by
  refine Matrix.mulVec_injective_iff_isUnit.mp fun u v huv ↦ ?_
  by_contra hne
  have hsub : X *ᵥ (u - v) = 0 := by rw [mulVec_sub, huv, sub_self]
  have hlt := hpos (u - v) (sub_ne_zero.mpr hne)
  rw [hsub, dotProduct_zero, Complex.zero_re] at hlt
  exact lt_irrefl 0 hlt

/-- **Invertibility of `PaperLib.Matrix.notayTransformedMatrix`** under Notay's positivity
conditions. -/
theorem isUnit_notayTransformedMatrix {A D_A : Matrix I₁ I₁ ℂ} {B : Matrix I₂ I₁ ℂ}
    {C : Matrix I₂ I₂ ℂ} {α μ_A : ℝ} (hA : A.PosDef) (hDA : D_A.PosDef) (hC : C.PosSemidef)
    (hBC : ∀ q : I₂ → ℂ, Bᴴ *ᵥ q = 0 → C *ᵥ q = 0 → q = 0) (hα : 0 < α) (hαμ : α * μ_A < 2)
    (hA_le : ∀ x : I₁ → ℂ, (star x ⬝ᵥ (A *ᵥ x)).re ≤ μ_A * (star x ⬝ᵥ (D_A *ᵥ x)).re) :
    IsUnit (notayTransformedMatrix A D_A B C α) :=
  isUnit_of_re_dotProduct_pos fun _ hz ↦
    re_dotProduct_notayTransformedMatrix_pos hA hDA hC hBC hα hαμ hA_le hz

/-- **Invertibility of the Petrov–Galerkin coarse Notay matrix**: for any full-column-rank
prolongations `P_A` and `P_C`, the coarse operator
`amgCoarseMatrix (fromBlocks P_A 0 0 P_C)ᴴ (notayTransformedMatrix A D_A B C α)
(fromBlocks P_A 0 0 P_C)` is invertible. -/
theorem isUnit_amgCoarseMatrix_notayTransformedMatrix {J₁ J₂ : Type*} [Fintype J₁]
    [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂] {A D_A : Matrix I₁ I₁ ℂ}
    {B : Matrix I₂ I₁ ℂ} {C : Matrix I₂ I₂ ℂ} {α μ_A : ℝ} {P_A : Matrix I₁ J₁ ℂ}
    {P_C : Matrix I₂ J₂ ℂ} (hA : A.PosDef) (hDA : D_A.PosDef) (hC : C.PosSemidef)
    (hBC : ∀ q : I₂ → ℂ, Bᴴ *ᵥ q = 0 → C *ᵥ q = 0 → q = 0) (hα : 0 < α) (hαμ : α * μ_A < 2)
    (hA_le : ∀ x : I₁ → ℂ, (star x ⬝ᵥ (A *ᵥ x)).re ≤ μ_A * (star x ⬝ᵥ (D_A *ᵥ x)).re)
    (hPA : Function.Injective P_A.mulVec) (hPC : Function.Injective P_C.mulVec) :
    IsUnit (amgCoarseMatrix (fromBlocks P_A 0 0 P_C)ᴴ
      (notayTransformedMatrix A D_A B C α) (fromBlocks P_A 0 0 P_C)) := by
  set P : Matrix (I₁ ⊕ I₂) (J₁ ⊕ J₂) ℂ := fromBlocks P_A 0 0 P_C
  set X : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) ℂ := notayTransformedMatrix A D_A B C α
  refine isUnit_of_re_dotProduct_pos fun w hw ↦ ?_
  have hPw_ne : P *ᵥ w ≠ 0 := fun hPw ↦ hw <| by
    have hsum : P *ᵥ Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = 0 := by
      rwa [Sum.elim_comp_inl_inr]
    rw [fromBlocks_mulVec] at hsum
    simp only [zero_mulVec, add_zero, zero_add] at hsum
    have hw₁ : w ∘ Sum.inl = 0 := hPA <| by
      simpa [mulVec_zero] using congr_arg (· ∘ Sum.inl) hsum
    have hw₂ : w ∘ Sum.inr = 0 := hPC <| by
      simpa [mulVec_zero] using congr_arg (· ∘ Sum.inr) hsum
    rw [← Sum.elim_comp_inl_inr w, hw₁, hw₂]; ext (_ | _) <;> rfl
  have hquad : star w ⬝ᵥ (amgCoarseMatrix Pᴴ X P *ᵥ w) = star (P *ᵥ w) ⬝ᵥ (X *ᵥ (P *ᵥ w)) := by
    calc star w ⬝ᵥ (amgCoarseMatrix Pᴴ X P *ᵥ w)
      _ = star w ⬝ᵥ ((Pᴴ * X * P) *ᵥ w) := by rw [amgCoarseMatrix_def]
      _ = star w ⬝ᵥ ((Pᴴ * X) *ᵥ (P *ᵥ w)) := by rw [← mulVec_mulVec]
      _ = star w ⬝ᵥ (Pᴴ *ᵥ (X *ᵥ (P *ᵥ w))) := by rw [← mulVec_mulVec]
      _ = (star w ᵥ* Pᴴ) ⬝ᵥ (X *ᵥ (P *ᵥ w)) := dotProduct_mulVec _ _ _
      _ = star (P *ᵥ w) ⬝ᵥ (X *ᵥ (P *ᵥ w)) := by
            rw [← star_mulVec P w]
  rw [hquad]
  exact re_dotProduct_notayTransformedMatrix_pos hA hDA hC hBC hα hαμ hA_le hPw_ne

private lemma inv_sub_mul_mul_eq_notayPrimalPrecond {A D_A : Matrix I₁ I₁ ℂ}
    (hA : IsUnit A) (α : ℝ) :
    let W := (α : ℂ) • D_A⁻¹ - A⁻¹
    A⁻¹ - W * A * W = notayPrimalPrecond A D_A α := by
  dsimp only
  have hA_mul : A * A⁻¹ = 1 := mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA)
  have hA_inv : A⁻¹ * A = 1 := nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA)
  have h2 : ((2 * α : ℝ) : ℂ) = (α : ℂ) + (α : ℂ) := by push_cast; ring
  have hsq : ((α ^ 2 : ℝ) : ℂ) = (α : ℂ) * (α : ℂ) := by push_cast; ring
  rw [notayPrimalPrecond_def, h2, hsq, add_smul]
  simp only [Matrix.sub_mul, Matrix.mul_sub, smul_mul_assoc, Matrix.mul_smul,
    Matrix.mul_assoc, hA_mul, Matrix.mul_one]
  rw [← Matrix.mul_assoc A⁻¹ A, hA_inv, Matrix.one_mul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

omit [Fintype I₂] [DecidableEq I₂] in
/-- Relates `notayStabilizedBlock` to `saddleSchurComplement` minus a quadratic `W A W` term. -/
theorem notayStabilizedBlock_eq_saddleSchurComplement_sub {A D_A : Matrix I₁ I₁ ℂ}
    (hA : IsUnit A) (B : Matrix I₂ I₁ ℂ) (C : Matrix I₂ I₂ ℂ) (α : ℝ) :
    let W := (α : ℂ) • D_A⁻¹ - A⁻¹
    notayStabilizedBlock A D_A B C α = saddleSchurComplement A B C - B * W * A * W * Bᴴ := by
  dsimp only
  rw [notayStabilizedBlock_def, ← inv_sub_mul_mul_eq_notayPrimalPrecond hA α,
    saddleSchurComplement_def]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

/-- **Exact $2 \times 2$ block inverse formula for `PaperLib.Matrix.notayTransformedMatrix`**. -/
theorem inv_notayTransformedMatrix {A D_A : Matrix I₁ I₁ ℂ} {B : Matrix I₂ I₁ ℂ}
    {C : Matrix I₂ I₂ ℂ} (α : ℝ) (hA : A.PosDef) (hC : C.PosSemidef)
    (hBC : ∀ q : I₂ → ℂ, Bᴴ *ᵥ q = 0 → C *ᵥ q = 0 → q = 0) :
    (notayTransformedMatrix A D_A B C α)⁻¹ =
      let W := (α : ℂ) • D_A⁻¹ - A⁻¹
      let S := saddleSchurComplement A B C
      fromBlocks (A⁻¹ - W * Bᴴ * S⁻¹ * B * W) (W * Bᴴ * S⁻¹) (-S⁻¹ * B * W) S⁻¹ := by
  dsimp only
  set W : Matrix I₁ I₁ ℂ := (α : ℂ) • D_A⁻¹ - A⁻¹
  set S : Matrix I₂ I₂ ℂ := saddleSchurComplement A B C
  have hS_pos : S.PosDef := posDef_saddleSchurComplement hA hC hBC
  have hA_mul : A * A⁻¹ = 1 := mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA.isUnit)
  have hA_inv : A⁻¹ * A = 1 := nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA.isUnit)
  have hS_mul : S * S⁻¹ = 1 := mul_nonsing_inv S (S.isUnit_iff_isUnit_det.mp hS_pos.isUnit)
  have hAW : (1 - (α : ℂ) • (A * D_A⁻¹)) * Bᴴ = -(A * W * Bᴴ) := by
    dsimp only [W]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, neg_sub]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hmul : (A * (A⁻¹ * Bᴴ)) i j = Bᴴ i j := by
      rw [← Matrix.mul_assoc, hA_mul, Matrix.one_mul]
    rw [hmul]
  have hWA : -(B * (1 - (α : ℂ) • (D_A⁻¹ * A))) = B * W * A := by
    dsimp only [W]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
    symm
    calc B * ((α : ℂ) • D_A⁻¹ - A⁻¹) * A
      _ = (B * ((α : ℂ) • D_A⁻¹) - B * A⁻¹) * A := by rw [Matrix.mul_sub]
      _ = B * ((α : ℂ) • D_A⁻¹) * A - B * A⁻¹ * A := by rw [Matrix.sub_mul]
      _ = (α : ℂ) • (B * (D_A⁻¹ * A)) - B := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc B D_A⁻¹ A,
              Matrix.mul_assoc B A⁻¹ A, hA_inv, Matrix.mul_one]
      _ = -(B - (α : ℂ) • (B * (D_A⁻¹ * A))) := by abel
  refine Matrix.inv_eq_right_inv ?_
  rw [notayTransformedMatrix_eq_fromBlocks, hAW, hWA,
    notayStabilizedBlock_eq_saddleSchurComplement_sub hA.isUnit B C α]
  change fromBlocks A (-(A * W * Bᴴ)) (B * W * A) (S - B * W * A * W * Bᴴ) *
      fromBlocks (A⁻¹ - W * Bᴴ * S⁻¹ * B * W) (W * Bᴴ * S⁻¹) (-S⁻¹ * B * W) S⁻¹ = 1
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.mul_sub, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, hA_mul]
    abel
  · simp only [Matrix.neg_mul, Matrix.mul_assoc]
    abel
  · simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    have h1 : B * (W * (A * A⁻¹)) = B * W := by
      rw [hA_mul, Matrix.mul_one]
    have h2 : S * (S⁻¹ * (B * W)) = B * W := by
      rw [← Matrix.mul_assoc, hS_mul, Matrix.one_mul]
    rw [h1, h2]
    abel
  · simp only [Matrix.sub_mul, Matrix.mul_assoc, hS_mul]
    abel

/-- **Primal block inverse Loewner lower bound**: for the `(1, 1)` block
`A⁻¹ - W * Bᴴ * S⁻¹ * B * W` of `(notayTransformedMatrix A D_A B C α)⁻¹`,
`(notayGammaA α μ_A)⁻¹ ⟨y₁, D_A⁻¹ y₁⟩ ≤ ⟨y₁, (A⁻¹ - W Bᴴ S⁻¹ B W) y₁⟩`. -/
theorem inv_notayTransformedMatrix_primal_quadForm_ge {A D_A : Matrix I₁ I₁ ℂ}
    {B : Matrix I₂ I₁ ℂ} {C : Matrix I₂ I₂ ℂ} {α μ_A : ℝ}
    (hA : A.PosDef) (hDA : D_A.PosDef) (hC : C.PosSemidef)
    (hBC : ∀ q : I₂ → ℂ, Bᴴ *ᵥ q = 0 → C *ᵥ q = 0 → q = 0)
    (hA_le : ∀ x : I₁ → ℂ, (star x ⬝ᵥ (A *ᵥ x)).re ≤ μ_A * (star x ⬝ᵥ (D_A *ᵥ x)).re)
    (y₁ : I₁ → ℂ) :
    let W := (α : ℂ) • D_A⁻¹ - A⁻¹
    let S := saddleSchurComplement A B C
    (notayGammaA α μ_A)⁻¹ * (star y₁ ⬝ᵥ (D_A⁻¹ *ᵥ y₁)).re ≤
      (star y₁ ⬝ᵥ ((A⁻¹ - W * Bᴴ * S⁻¹ * B * W) *ᵥ y₁)).re := by
  dsimp only
  set W : Matrix I₁ I₁ ℂ := (α : ℂ) • D_A⁻¹ - A⁻¹
  set S : Matrix I₂ I₂ ℂ := saddleSchurComplement A B C
  have hS_pos : S.PosDef := posDef_saddleSchurComplement hA hC hBC
  have hA_mul : A * A⁻¹ = 1 := mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA.isUnit)
  have hS_mul : S * S⁻¹ = 1 := mul_nonsing_inv S (S.isUnit_iff_isUnit_det.mp hS_pos.isUnit)
  have hW_herm : W.IsHermitian := by
    dsimp only [W]
    rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, hDA.inv.isHermitian.eq,
      hA.inv.isHermitian.eq, Complex.star_def, Complex.conj_ofReal]
  have hBSB_le : ∀ u : I₁ → ℂ,
      (star u ⬝ᵥ ((Bᴴ * S⁻¹ * B) *ᵥ u)).re ≤ (star u ⬝ᵥ (A *ᵥ u)).re := fun u ↦ by
    set v : I₂ → ℂ := S⁻¹ *ᵥ (B *ᵥ u)
    have hSv : S *ᵥ v = B *ᵥ u := by
      dsimp only [v]; rw [mulVec_mulVec, hS_mul, one_mulVec]
    have huBSBu : star u ⬝ᵥ ((Bᴴ * S⁻¹ * B) *ᵥ u) = star (B *ᵥ u) ⬝ᵥ v := by
      calc star u ⬝ᵥ ((Bᴴ * S⁻¹ * B) *ᵥ u)
        _ = star u ⬝ᵥ ((Bᴴ * S⁻¹) *ᵥ (B *ᵥ u)) := by rw [← mulVec_mulVec]
        _ = star u ⬝ᵥ (Bᴴ *ᵥ v) := by dsimp only [v]; rw [← mulVec_mulVec]
        _ = (star u ᵥ* Bᴴ) ⬝ᵥ v := dotProduct_mulVec (star u) Bᴴ v
        _ = star (B *ᵥ u) ⬝ᵥ v := by rw [← star_mulVec]
    have hvSv : star v ⬝ᵥ (S *ᵥ v) = star u ⬝ᵥ ((Bᴴ * S⁻¹ * B) *ᵥ u) := by
      rw [hSv, huBSBu]; dsimp only [v]
      have hstar : star (S⁻¹ *ᵥ (B *ᵥ u)) = star (B *ᵥ u) ᵥ* S⁻¹ := by
        rw [star_mulVec, hS_pos.inv.isHermitian.eq]
      rw [hstar, ← dotProduct_mulVec]
    have hvBABv : star v ⬝ᵥ ((B * A⁻¹ * Bᴴ) *ᵥ v) = star (Bᴴ *ᵥ v) ⬝ᵥ (A⁻¹ *ᵥ (Bᴴ *ᵥ v)) := by
      calc star v ⬝ᵥ ((B * A⁻¹ * Bᴴ) *ᵥ v)
        _ = star v ⬝ᵥ ((B * A⁻¹) *ᵥ (Bᴴ *ᵥ v)) := by rw [← mulVec_mulVec]
        _ = star v ⬝ᵥ (B *ᵥ (A⁻¹ *ᵥ (Bᴴ *ᵥ v))) := by rw [← mulVec_mulVec]
        _ = (star v ᵥ* B) ⬝ᵥ (A⁻¹ *ᵥ (Bᴴ *ᵥ v)) := dotProduct_mulVec (star v) B _
        _ = star (Bᴴ *ᵥ v) ⬝ᵥ (A⁻¹ *ᵥ (Bᴴ *ᵥ v)) := by
              have hstar : star v ᵥ* B = star (Bᴴ *ᵥ v) := by
                have hB : Bᴴᴴ = B := conjTranspose_conjTranspose B
                calc star v ᵥ* B = star v ᵥ* Bᴴᴴ := by rw [hB]
                  _ = star (Bᴴ *ᵥ v) := (star_mulVec Bᴴ v).symm
              rw [hstar]
    have hCv_nn : 0 ≤ (star v ⬝ᵥ (C *ᵥ v)).re := re_star_dotProduct_nonneg hC v
    have hC_eq : C = S - B * A⁻¹ * Bᴴ := by
      dsimp only [S]; rw [saddleSchurComplement_def]; abel
    have hAinv_le : (star (Bᴴ *ᵥ v) ⬝ᵥ (A⁻¹ *ᵥ (Bᴴ *ᵥ v))).re ≤
        (star u ⬝ᵥ ((Bᴴ * S⁻¹ * B) *ᵥ u)).re := by
      rw [hC_eq, sub_mulVec, dotProduct_sub, hvSv, hvBABv, Complex.sub_re] at hCv_nn
      linarith
    have huBv : star u ⬝ᵥ (A *ᵥ (A⁻¹ *ᵥ (Bᴴ *ᵥ v))) = star u ⬝ᵥ ((Bᴴ * S⁻¹ * B) *ᵥ u) := by
      calc star u ⬝ᵥ (A *ᵥ (A⁻¹ *ᵥ (Bᴴ *ᵥ v)))
        _ = star u ⬝ᵥ ((A * A⁻¹) *ᵥ (Bᴴ *ᵥ v)) := by rw [← mulVec_mulVec]
        _ = star u ⬝ᵥ (Bᴴ *ᵥ v) := by rw [hA_mul, one_mulVec]
        _ = (star u ᵥ* Bᴴ) ⬝ᵥ v := dotProduct_mulVec (star u) Bᴴ v
        _ = star (B *ᵥ u) ⬝ᵥ v := by rw [← star_mulVec]
        _ = star u ⬝ᵥ ((Bᴴ * S⁻¹ * B) *ᵥ u) := huBSBu.symm
    have hAq : star (A⁻¹ *ᵥ (Bᴴ *ᵥ v)) ⬝ᵥ (A *ᵥ (A⁻¹ *ᵥ (Bᴴ *ᵥ v))) =
        star (Bᴴ *ᵥ v) ⬝ᵥ (A⁻¹ *ᵥ (Bᴴ *ᵥ v)) := by
      calc star (A⁻¹ *ᵥ (Bᴴ *ᵥ v)) ⬝ᵥ (A *ᵥ (A⁻¹ *ᵥ (Bᴴ *ᵥ v)))
        _ = star (A⁻¹ *ᵥ (Bᴴ *ᵥ v)) ⬝ᵥ ((A * A⁻¹) *ᵥ (Bᴴ *ᵥ v)) := by rw [← mulVec_mulVec]
        _ = star (A⁻¹ *ᵥ (Bᴴ *ᵥ v)) ⬝ᵥ (Bᴴ *ᵥ v) := by rw [hA_mul, one_mulVec]
        _ = (star (Bᴴ *ᵥ v) ᵥ* A⁻¹) ⬝ᵥ (Bᴴ *ᵥ v) := by
              have hstar : star (A⁻¹ *ᵥ (Bᴴ *ᵥ v)) = star (Bᴴ *ᵥ v) ᵥ* A⁻¹ := by
                rw [star_mulVec, hA.inv.isHermitian.eq]
              rw [hstar]
        _ = star (Bᴴ *ᵥ v) ⬝ᵥ (A⁻¹ *ᵥ (Bᴴ *ᵥ v)) := (dotProduct_mulVec _ _ _).symm
    have hcs := re_sq_dotProduct_mulVec_le hA.posSemidef u (A⁻¹ *ᵥ (Bᴴ *ᵥ v))
    rw [huBv, hAq] at hcs
    have hBSB_nn : 0 ≤ (star u ⬝ᵥ ((Bᴴ * S⁻¹ * B) *ᵥ u)).re := by
      rw [huBSBu]
      exact re_star_dotProduct_nonneg hS_pos.inv.posSemidef (B *ᵥ u)
    rcases eq_or_lt_of_le hBSB_nn with h0 | hpos
    · rw [← h0]; exact re_star_dotProduct_nonneg hA.posSemidef u
    · have hprod := mul_le_mul_of_nonneg_left hAinv_le (re_star_dotProduct_nonneg hA.posSemidef u)
      have hsq : (star u ⬝ᵥ ((Bᴴ * S⁻¹ * B) *ᵥ u)).re *
            (star u ⬝ᵥ ((Bᴴ * S⁻¹ * B) *ᵥ u)).re ≤
          (star u ⬝ᵥ ((Bᴴ * S⁻¹ * B) *ᵥ u)).re * (star u ⬝ᵥ (A *ᵥ u)).re := by
        calc (star u ⬝ᵥ ((Bᴴ * S⁻¹ * B) *ᵥ u)).re *
              (star u ⬝ᵥ ((Bᴴ * S⁻¹ * B) *ᵥ u)).re
          _ = (star u ⬝ᵥ ((Bᴴ * S⁻¹ * B) *ᵥ u)).re ^ 2 := (sq _).symm
          _ ≤ (star u ⬝ᵥ (A *ᵥ u)).re * (star u ⬝ᵥ ((Bᴴ * S⁻¹ * B) *ᵥ u)).re := hcs.trans hprod
          _ = (star u ⬝ᵥ ((Bᴴ * S⁻¹ * B) *ᵥ u)).re * (star u ⬝ᵥ (A *ᵥ u)).re := by ring
      exact le_of_mul_le_mul_left hsq hpos
  have hW_quad_BSB : star y₁ ⬝ᵥ ((W * Bᴴ * S⁻¹ * B * W) *ᵥ y₁) =
      star (W *ᵥ y₁) ⬝ᵥ ((Bᴴ * S⁻¹ * B) *ᵥ (W *ᵥ y₁)) := by
    calc star y₁ ⬝ᵥ ((W * Bᴴ * S⁻¹ * B * W) *ᵥ y₁)
      _ = star y₁ ⬝ᵥ ((W * (Bᴴ * S⁻¹ * B * W)) *ᵥ y₁) := by simp only [Matrix.mul_assoc]
      _ = star y₁ ⬝ᵥ (W *ᵥ ((Bᴴ * S⁻¹ * B * W) *ᵥ y₁)) := by rw [mulVec_mulVec]
      _ = (star y₁ ᵥ* W) ⬝ᵥ ((Bᴴ * S⁻¹ * B * W) *ᵥ y₁) := dotProduct_mulVec (star y₁) W _
      _ = star (W *ᵥ y₁) ⬝ᵥ ((Bᴴ * S⁻¹ * B * W) *ᵥ y₁) := by rw [star_mulVec, hW_herm.eq]
      _ = star (W *ᵥ y₁) ⬝ᵥ ((Bᴴ * S⁻¹ * B) *ᵥ (W *ᵥ y₁)) := by rw [mulVec_mulVec]
  have hW_quad_A : star y₁ ⬝ᵥ ((W * A * W) *ᵥ y₁) = star (W *ᵥ y₁) ⬝ᵥ (A *ᵥ (W *ᵥ y₁)) := by
    calc star y₁ ⬝ᵥ ((W * A * W) *ᵥ y₁)
      _ = star y₁ ⬝ᵥ (W *ᵥ ((A * W) *ᵥ y₁)) := by rw [Matrix.mul_assoc, mulVec_mulVec]
      _ = (star y₁ ᵥ* W) ⬝ᵥ ((A * W) *ᵥ y₁) := dotProduct_mulVec (star y₁) W _
      _ = star (W *ᵥ y₁) ⬝ᵥ ((A * W) *ᵥ y₁) := by rw [star_mulVec, hW_herm.eq]
      _ = star (W *ᵥ y₁) ⬝ᵥ (A *ᵥ (W *ᵥ y₁)) := by rw [mulVec_mulVec]
  have hM_eq := inv_sub_mul_mul_eq_notayPrimalPrecond hA.isUnit α (D_A := D_A)
  dsimp only at hM_eq
  have hge_M : (star y₁ ⬝ᵥ (notayPrimalPrecond A D_A α *ᵥ y₁)).re ≤
      (star y₁ ⬝ᵥ ((A⁻¹ - W * Bᴴ * S⁻¹ * B * W) *ᵥ y₁)).re := by
    rw [← hM_eq, sub_mulVec, sub_mulVec, dotProduct_sub, dotProduct_sub, hW_quad_BSB, hW_quad_A,
      Complex.sub_re, Complex.sub_re]
    linarith [hBSB_le (W *ᵥ y₁)]
  exact (notayPrimalPrecond_quadForm_ge hDA hA_le y₁).trans hge_M

end WithDecidableEqI2
end WithFintypeI2
end PropNotayPosDefInv

end PaperLib.Matrix
