module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Tactic.NoncommRing

/-!
# Hermitian Symplectic Groups, Tube Domains, and the Siegel Maximal Parabolic

Foundational complex-analytic and algebraic structures for Hermitian modular forms and Siegel
Eisenstein series on the quasi-split unitary group $\mathrm{U}(n, n)$:

1. Block projections `(A_g, B_g, C_g, D_g)` on `Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ` and the
   skew-Hermitian symplectic matrix $J_n$, including `det_hermitianSymplecticJ` via Steinberg's
   triangular factorization.
2. The unitary symplectic predicate `IsUnitarySymplectic`, symplectic adjoint inverse
   `hermitianSymplecticInv`, block characterization, dual conjugate-transpose symmetry, and the
   group carrier `unitarySymplecticSubgroup` inside `GL (Fin n ⊕ Fin n) ℂ`.
3. The Siegel maximal parabolic subgroup `IsSiegelParabolic` with Hermitian translation unipotent
   radical `siegelUnipotent`, Levi factor `siegelLevi`, Levi conjugation action, and unique
   Levi-unipotent factorization.
4. The Hermitian upper half-space `InHermitianHalfSpace` and `HermitianHalfSpace`, invertibility of
   the automorphy denominator `C Z + D`, fractional linear action `moebiusAction`, cocycle and
   group action laws, bounded symmetric domain `cayleyTransform`, concrete witnesses, and Shilov
   boundary sharpness counterexamples.

All results are proved under standard Lean axioms.

## Main declarations

- `UnitaryShimura.HermitianSiegelFourier.hermitianSymplecticJ`
- `UnitaryShimura.HermitianSiegelFourier.IsUnitarySymplectic`
- `UnitaryShimura.HermitianSiegelFourier.unitarySymplecticSubgroup`
- `UnitaryShimura.HermitianSiegelFourier.siegelUnipotent`
- `UnitaryShimura.HermitianSiegelFourier.siegelLevi`
- `UnitaryShimura.HermitianSiegelFourier.IsSiegelParabolic`
- `UnitaryShimura.HermitianSiegelFourier.hermitianImagPart`
- `UnitaryShimura.HermitianSiegelFourier.InHermitianHalfSpace`
- `UnitaryShimura.HermitianSiegelFourier.HermitianHalfSpace`
- `UnitaryShimura.HermitianSiegelFourier.cayleyDenom`
- `UnitaryShimura.HermitianSiegelFourier.moebiusAction`
- `UnitaryShimura.HermitianSiegelFourier.isUnit_cayleyDenom`
- `UnitaryShimura.HermitianSiegelFourier.hermitianImagPart_moebiusAction`
- `UnitaryShimura.HermitianSiegelFourier.inHermitianHalfSpace_moebiusAction`
- `UnitaryShimura.HermitianSiegelFourier.cayleyTransform`
- `UnitaryShimura.HermitianSiegelFourier.one_sub_conjTranspose_mul_cayleyTransform_posDef`
- `UnitaryShimura.HermitianSiegelFourier.shilovBoundary_cayleyDenom_not_isUnit`

## Source correspondence

- G. Shimura (1997), *Euler Products and Eisenstein Series*, CBMS Regional Conference Series in
  Mathematics 93, AMS, Chapter 18 (`\label{sec:hsf-tube-domain-parabolic}`).
- S. S. Kudla and S. Rallis (1988), *On the Weil-Siegel formula*, *J. Reine Angew. Math.* 387,
  1-68, Section 1.
-/

@[expose] public section
noncomputable section

namespace UnitaryShimura.HermitianSiegelFourier

open Complex Matrix
open scoped ComplexOrder

/-! ### 1. Block Projections and the Skew-Hermitian Symplectic Form -/

/-- Upper-left `n × n` block `A_g` of a `(Fin n ⊕ Fin n)` complex block matrix. -/
def upperLeftBlock {n : ℕ} (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  g.toBlocks₁₁

/-- Upper-right `n × n` block `B_g` of a `(Fin n ⊕ Fin n)` complex block matrix. -/
def upperRightBlock {n : ℕ} (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  g.toBlocks₁₂

/-- Lower-left `n × n` block `C_g` of a `(Fin n ⊕ Fin n)` complex block matrix. -/
def lowerLeftBlock {n : ℕ} (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  g.toBlocks₂₁

/-- Lower-right `n × n` block `D_g` of a `(Fin n ⊕ Fin n)` complex block matrix. -/
def lowerRightBlock {n : ℕ} (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  g.toBlocks₂₂

@[scoped simp]
theorem upperLeftBlock_fromBlocks {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    upperLeftBlock (Matrix.fromBlocks A B C D) = A :=
  rfl

@[scoped simp]
theorem upperRightBlock_fromBlocks {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    upperRightBlock (Matrix.fromBlocks A B C D) = B :=
  rfl

@[scoped simp]
theorem lowerLeftBlock_fromBlocks {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    lowerLeftBlock (Matrix.fromBlocks A B C D) = C :=
  rfl

@[scoped simp]
theorem lowerRightBlock_fromBlocks {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    lowerRightBlock (Matrix.fromBlocks A B C D) = D :=
  rfl

/-- Every `(Fin n ⊕ Fin n)` matrix equals `fromBlocks` of its four canonical `n × n` blocks. -/
theorem fromBlocks_blocks {n : ℕ} (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    Matrix.fromBlocks (upperLeftBlock g) (upperRightBlock g)
      (lowerLeftBlock g) (lowerRightBlock g) = g :=
  Matrix.fromBlocks_toBlocks g

@[scoped simp]
theorem upperLeftBlock_one (n : ℕ) :
    upperLeftBlock (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) = 1 := by
  rw [← Matrix.fromBlocks_one]
  rfl

@[scoped simp]
theorem upperRightBlock_one (n : ℕ) :
    upperRightBlock (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) = 0 := by
  rw [← Matrix.fromBlocks_one]
  rfl

@[scoped simp]
theorem lowerLeftBlock_one (n : ℕ) :
    lowerLeftBlock (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) = 0 := by
  rw [← Matrix.fromBlocks_one]
  rfl

@[scoped simp]
theorem lowerRightBlock_one (n : ℕ) :
    lowerRightBlock (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) = 1 := by
  rw [← Matrix.fromBlocks_one]
  rfl

/-- Standard skew-Hermitian symplectic matrix `J_n = [[0, I_n], [-I_n, 0]]`. -/
def hermitianSymplecticJ (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks 0 1 (-1) 0

theorem hermitianSymplecticJ_def (n : ℕ) :
    hermitianSymplecticJ n = Matrix.fromBlocks 0 1 (-1) 0 :=
  rfl

@[scoped simp]
theorem upperLeftBlock_hermitianSymplecticJ (n : ℕ) :
    upperLeftBlock (hermitianSymplecticJ n) = 0 :=
  rfl

@[scoped simp]
theorem upperRightBlock_hermitianSymplecticJ (n : ℕ) :
    upperRightBlock (hermitianSymplecticJ n) = 1 :=
  rfl

@[scoped simp]
theorem lowerLeftBlock_hermitianSymplecticJ (n : ℕ) :
    lowerLeftBlock (hermitianSymplecticJ n) = -1 :=
  rfl

@[scoped simp]
theorem lowerRightBlock_hermitianSymplecticJ (n : ℕ) :
    lowerRightBlock (hermitianSymplecticJ n) = 0 :=
  rfl

/-- The symplectic matrix `J_n` is skew-Hermitian: `J_nᴴ = -J_n`. -/
@[scoped simp]
theorem hermitianSymplecticJ_conjTranspose (n : ℕ) :
    (hermitianSymplecticJ n)ᴴ = -hermitianSymplecticJ n := by
  rw [hermitianSymplecticJ_def, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_neg]
  simp

/-- The square of `J_n` is `-1`. -/
@[scoped simp]
theorem hermitianSymplecticJ_mul_self (n : ℕ) :
    hermitianSymplecticJ n * hermitianSymplecticJ n = -1 := by
  rw [hermitianSymplecticJ_def, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one,
    Matrix.fromBlocks_neg]
  simp

/-- The matrix `J_n` is unitary: `J_nᴴ * J_n = 1`. -/
theorem hermitianSymplecticJ_conjTranspose_mul_self (n : ℕ) :
    (hermitianSymplecticJ n)ᴴ * hermitianSymplecticJ n = 1 := by
  rw [hermitianSymplecticJ_conjTranspose, neg_mul, hermitianSymplecticJ_mul_self, neg_neg]

/-- Elementary Steinberg triangular factorization gives `det J_n = 1` for every `n`. -/
@[scoped simp]
theorem det_hermitianSymplecticJ (n : ℕ) :
    (hermitianSymplecticJ n).det = 1 := by
  let U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := Matrix.fromBlocks 1 1 0 1
  let L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := Matrix.fromBlocks 1 0 (-1) 1
  have hfact : U * L * U = hermitianSymplecticJ n := by
    simp only [U, L, hermitianSymplecticJ_def, Matrix.fromBlocks_multiply]
    simp
  have hU : U.det = 1 := by
    simp [U]
  have hL : L.det = 1 := by
    simp [L]
  rw [← hfact, Matrix.det_mul, Matrix.det_mul, hU, hL]
  ring

/-! ### 2. The Unitary Symplectic Group `U(n, n)` -/

/-- A `(2n × 2n)` matrix `g` is unitary symplectic of signature `(n, n)` if `gᴴ J_n g = J_n`. -/
def IsUnitarySymplectic (n : ℕ) (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) : Prop :=
  gᴴ * hermitianSymplecticJ n * g = hermitianSymplecticJ n

theorem isUnitarySymplectic_iff (n : ℕ) (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    IsUnitarySymplectic n g ↔ gᴴ * hermitianSymplecticJ n * g = hermitianSymplecticJ n :=
  Iff.rfl

/-- The identity matrix belongs to `U(n, n)`. -/
@[scoped simp]
theorem isUnitarySymplectic_one (n : ℕ) :
    IsUnitarySymplectic n (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) := by
  simp [IsUnitarySymplectic]

/-- The symplectic form `J_n` itself belongs to `U(n, n)`. -/
theorem isUnitarySymplectic_hermitianSymplecticJ (n : ℕ) :
    IsUnitarySymplectic n (hermitianSymplecticJ n) := by
  rw [IsUnitarySymplectic, hermitianSymplecticJ_conjTranspose_mul_self, one_mul]

/-- The negated symplectic form `-J_n` belongs to `U(n, n)`. -/
theorem isUnitarySymplectic_neg_hermitianSymplecticJ (n : ℕ) :
    IsUnitarySymplectic n (-hermitianSymplecticJ n) := by
  rw [IsUnitarySymplectic, Matrix.conjTranspose_neg]
  calc
    -(hermitianSymplecticJ n)ᴴ * hermitianSymplecticJ n * -hermitianSymplecticJ n
        = (hermitianSymplecticJ n)ᴴ * hermitianSymplecticJ n * hermitianSymplecticJ n := by
          noncomm_ring
    _ = hermitianSymplecticJ n := by
          rw [hermitianSymplecticJ_conjTranspose_mul_self, one_mul]

/-- `IsUnitarySymplectic` is closed under matrix multiplication. -/
theorem IsUnitarySymplectic.mul {n : ℕ}
    {g₁ g₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hg₁ : IsUnitarySymplectic n g₁) (hg₂ : IsUnitarySymplectic n g₂) :
    IsUnitarySymplectic n (g₁ * g₂) := by
  rw [IsUnitarySymplectic, Matrix.conjTranspose_mul]
  calc
    g₂ᴴ * g₁ᴴ * hermitianSymplecticJ n * (g₁ * g₂)
        = g₂ᴴ * (g₁ᴴ * hermitianSymplecticJ n * g₁) * g₂ := by
          simp only [Matrix.mul_assoc]
    _ = g₂ᴴ * hermitianSymplecticJ n * g₂ := by rw [hg₁]
    _ = hermitianSymplecticJ n := hg₂

/-- Block characterization of `g = [[A, B], [C, D]] ∈ U(n, n)`. -/
theorem isUnitarySymplectic_fromBlocks_iff {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    IsUnitarySymplectic n (Matrix.fromBlocks A B C D) ↔
      Aᴴ * C = Cᴴ * A ∧ Bᴴ * D = Dᴴ * B ∧ Aᴴ * D - Cᴴ * B = 1 := by
  rw [IsUnitarySymplectic, hermitianSymplecticJ_def, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
  simp only [mul_zero, zero_add, mul_one, mul_neg, add_zero]
  constructor
  · rintro ⟨h11, h12, _, h22⟩
    refine ⟨?_, ?_, ?_⟩
    · calc
        Aᴴ * C = (-Cᴴ * A + Aᴴ * C) + Cᴴ * A := by noncomm_ring
        _ = Cᴴ * A := by rw [h11, zero_add]
    · calc
        Bᴴ * D = (-Dᴴ * B + Bᴴ * D) + Dᴴ * B := by noncomm_ring
        _ = Dᴴ * B := by rw [h22, zero_add]
    · calc
        Aᴴ * D - Cᴴ * B = -Cᴴ * B + Aᴴ * D := by noncomm_ring
        _ = 1 := h12
  · rintro ⟨hAC, hBD, hAD⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc
        -Cᴴ * A + Aᴴ * C = Aᴴ * C - Cᴴ * A := by noncomm_ring
        _ = 0 := sub_eq_zero.mpr hAC
    · calc
        -Cᴴ * B + Aᴴ * D = Aᴴ * D - Cᴴ * B := by noncomm_ring
        _ = 1 := hAD
    · have hconj : (Aᴴ * D - Cᴴ * B)ᴴ = (1 : Matrix (Fin n) (Fin n) ℂ)ᴴ :=
        congrArg Matrix.conjTranspose hAD
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one] at hconj
      calc
        -Dᴴ * A + Bᴴ * C = -(Dᴴ * A - Bᴴ * C) := by noncomm_ring
        _ = -1 := by rw [hconj]
    · calc
        -Dᴴ * B + Bᴴ * D = Bᴴ * D - Dᴴ * B := by noncomm_ring
        _ = 0 := sub_eq_zero.mpr hBD

/-- Symplectic adjoint `g^♮ = -J_n gᴴ J_n`, providing the explicit inverse on `U(n, n)`. -/
def hermitianSymplecticInv {n : ℕ} (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  -(hermitianSymplecticJ n * gᴴ * hermitianSymplecticJ n)

/-- Explicit block formula `[[Dᴴ, -Bᴴ], [-Cᴴ, Aᴴ]]` for the symplectic adjoint. -/
theorem hermitianSymplecticInv_fromBlocks {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    hermitianSymplecticInv (Matrix.fromBlocks A B C D) =
      Matrix.fromBlocks Dᴴ (-Bᴴ) (-Cᴴ) Aᴴ := by
  simp [hermitianSymplecticInv, hermitianSymplecticJ_def, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]

@[scoped simp]
theorem hermitianSymplecticInv_one (n : ℕ) :
    hermitianSymplecticInv (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) = 1 := by
  rw [← Matrix.fromBlocks_one, hermitianSymplecticInv_fromBlocks]
  simp [Matrix.fromBlocks_one]

@[scoped simp]
theorem hermitianSymplecticInv_hermitianSymplecticJ (n : ℕ) :
    hermitianSymplecticInv (hermitianSymplecticJ n) = -hermitianSymplecticJ n := by
  rw [hermitianSymplecticJ_def, hermitianSymplecticInv_fromBlocks, Matrix.fromBlocks_neg]
  simp

/-- Left-inverse law `g^♮ * g = 1` for every `g ∈ U(n, n)`. -/
theorem hermitianSymplecticInv_mul_self {n : ℕ}
    {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ} (hg : IsUnitarySymplectic n g) :
    hermitianSymplecticInv g * g = 1 := by
  calc
    hermitianSymplecticInv g * g
        = -(hermitianSymplecticJ n * (gᴴ * hermitianSymplecticJ n * g)) := by
          simp [hermitianSymplecticInv, Matrix.mul_assoc]
    _ = -(hermitianSymplecticJ n * hermitianSymplecticJ n) := by rw [hg]
    _ = 1 := by simp

/-- Right-inverse law `g * g^♮ = 1` for every `g ∈ U(n, n)`. -/
theorem mul_hermitianSymplecticInv_self {n : ℕ}
    {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ} (hg : IsUnitarySymplectic n g) :
    g * hermitianSymplecticInv g = 1 :=
  mul_eq_one_comm.mp (hermitianSymplecticInv_mul_self hg)

/-- Every `g ∈ U(n, n)` is invertible as a matrix. -/
theorem IsUnitarySymplectic.isUnit {n : ℕ}
    {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ} (hg : IsUnitarySymplectic n g) :
    IsUnit g :=
  ⟨⟨g, hermitianSymplecticInv g, mul_hermitianSymplecticInv_self hg,
      hermitianSymplecticInv_mul_self hg⟩, rfl⟩

/-- Nonsingular matrix inverse of `g ∈ U(n, n)` coincides with `hermitianSymplecticInv g`. -/
theorem IsUnitarySymplectic.inv_eq {n : ℕ}
    {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ} (hg : IsUnitarySymplectic n g) :
    g⁻¹ = hermitianSymplecticInv g :=
  Matrix.inv_eq_left_inv (hermitianSymplecticInv_mul_self hg)

/-- `U(n, n)` is stable under conjugate transposition: `g ∈ U(n, n) → gᴴ ∈ U(n, n)`. -/
theorem isUnitarySymplectic_conjTranspose {n : ℕ}
    {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ} (hg : IsUnitarySymplectic n g) :
    IsUnitarySymplectic n gᴴ := by
  rw [IsUnitarySymplectic, Matrix.conjTranspose_conjTranspose]
  have hr : g * hermitianSymplecticInv g = 1 := mul_hermitianSymplecticInv_self hg
  have hmul : (g * hermitianSymplecticInv g) * hermitianSymplecticJ n =
      hermitianSymplecticJ n := by
    rw [hr, one_mul]
  calc
    g * hermitianSymplecticJ n * gᴴ
        = -(g * (hermitianSymplecticJ n * gᴴ *
            (hermitianSymplecticJ n * hermitianSymplecticJ n))) := by
          rw [hermitianSymplecticJ_mul_self, mul_neg_one, neg_mul_eq_mul_neg, neg_neg,
            Matrix.mul_assoc]
    _ = (g * hermitianSymplecticInv g) * hermitianSymplecticJ n := by
          simp [hermitianSymplecticInv, Matrix.mul_assoc]
    _ = hermitianSymplecticJ n := hmul

/-- Symplectic adjoint preserves `U(n, n)`. -/
theorem IsUnitarySymplectic.hermitianSymplecticInv_mem {n : ℕ}
    {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ} (hg : IsUnitarySymplectic n g) :
    IsUnitarySymplectic n (hermitianSymplecticInv g) := by
  have heq : hermitianSymplecticInv g =
      (-hermitianSymplecticJ n) * gᴴ * hermitianSymplecticJ n := by
    simp [hermitianSymplecticInv]
  rw [heq]
  exact ((isUnitarySymplectic_neg_hermitianSymplecticJ n).mul
    (isUnitarySymplectic_conjTranspose hg)).mul (isUnitarySymplectic_hermitianSymplecticJ n)

/-- Dual block relations `A Bᴴ = B Aᴴ`, `C Dᴴ = D Cᴴ`, and `A Dᴴ - B Cᴴ = 1` for `g ∈ U(n, n)`. -/
theorem IsUnitarySymplectic.dual_block_relations {n : ℕ}
    {A B C D : Matrix (Fin n) (Fin n) ℂ}
    (hg : IsUnitarySymplectic n (Matrix.fromBlocks A B C D)) :
    A * Bᴴ = B * Aᴴ ∧ C * Dᴴ = D * Cᴴ ∧ A * Dᴴ - B * Cᴴ = 1 := by
  have hct := isUnitarySymplectic_conjTranspose hg
  rw [Matrix.fromBlocks_conjTranspose, isUnitarySymplectic_fromBlocks_iff] at hct
  simpa using hct

/-- Group inverse in `GL (Fin n ⊕ Fin n) ℂ` preserves `IsUnitarySymplectic`. -/
theorem IsUnitarySymplectic.units_inv {n : ℕ} {g : GL (Fin n ⊕ Fin n) ℂ}
    (hg : IsUnitarySymplectic n g.val) : IsUnitarySymplectic n (g⁻¹).val := by
  have heq : (g⁻¹).val = hermitianSymplecticInv g.val :=
    (left_inv_eq_right_inv (hermitianSymplecticInv_mul_self hg) g.val_inv).symm
  rw [heq]
  exact hg.hermitianSymplecticInv_mem

/-- The unitary symplectic group `U(n, n)` as a subgroup of `GL (Fin n ⊕ Fin n) ℂ`. -/
def unitarySymplecticSubgroup (n : ℕ) : Subgroup (GL (Fin n ⊕ Fin n) ℂ) where
  carrier := {g | IsUnitarySymplectic n g.val}
  mul_mem' hg₁ hg₂ := hg₁.mul hg₂
  one_mem' := isUnitarySymplectic_one n
  inv_mem' hg := hg.units_inv

/-- Canonical lift of `J_n` to an element of `unitarySymplecticSubgroup n`. -/
def symplecticJGroupElem (n : ℕ) : unitarySymplecticSubgroup n :=
  ⟨⟨hermitianSymplecticJ n, -hermitianSymplecticJ n,
      by rw [mul_neg, hermitianSymplecticJ_mul_self, neg_neg],
      by rw [neg_mul, hermitianSymplecticJ_mul_self, neg_neg]⟩,
    isUnitarySymplectic_hermitianSymplecticJ n⟩

/-! ### 3. The Siegel Maximal Parabolic Subgroup `P_n = M_n N_n` -/

/-- Siegel unipotent translation matrix `n(X) = [[I_n, X], [0, I_n]]`. -/
def siegelUnipotent (n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks 1 X 0 1

theorem siegelUnipotent_def (n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    siegelUnipotent n X = Matrix.fromBlocks 1 X 0 1 :=
  rfl

/-- Siegel Levi matrix `m(A) = [[A, 0], [0, (A⁻¹)ᴴ]]` for `A ∈ GL_n(ℂ)`. -/
def siegelLevi (n : ℕ) (A : GL (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks (A : Matrix (Fin n) (Fin n) ℂ) 0 0
    (((A⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ))ᴴ

theorem siegelLevi_def (n : ℕ) (A : GL (Fin n) ℂ) :
    siegelLevi n A = Matrix.fromBlocks (A : Matrix (Fin n) (Fin n) ℂ) 0 0
      (((A⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ))ᴴ :=
  rfl

/-- Maximal Siegel parabolic membership: `p ∈ U(n, n)` with `C_p = 0`. -/
def IsSiegelParabolic (n : ℕ) (p : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) : Prop :=
  IsUnitarySymplectic n p ∧ lowerLeftBlock p = 0

theorem isSiegelParabolic_iff (n : ℕ) (p : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    IsSiegelParabolic n p ↔ IsUnitarySymplectic n p ∧ lowerLeftBlock p = 0 :=
  Iff.rfl

@[scoped simp]
theorem siegelUnipotent_zero (n : ℕ) :
    siegelUnipotent n 0 = 1 := by
  simp [siegelUnipotent, Matrix.fromBlocks_one]

@[scoped simp]
theorem siegelUnipotent_mul {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) :
    siegelUnipotent n X * siegelUnipotent n Y = siegelUnipotent n (X + Y) := by
  simp [siegelUnipotent, Matrix.fromBlocks_multiply, add_comm]

@[scoped simp]
theorem det_siegelUnipotent {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    (siegelUnipotent n X).det = 1 := by
  simp [siegelUnipotent]

/-- `n(X) ∈ U(n, n)` if and only if `X` is Hermitian (`Xᴴ = X`). -/
@[scoped simp]
theorem isUnitarySymplectic_siegelUnipotent_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    IsUnitarySymplectic n (siegelUnipotent n X) ↔ X.IsHermitian := by
  rw [siegelUnipotent, isUnitarySymplectic_fromBlocks_iff]
  simp [Matrix.IsHermitian]

/-- Every Hermitian matrix `X` gives a Siegel parabolic translation `n(X) ∈ P_n`. -/
theorem isSiegelParabolic_siegelUnipotent {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X.IsHermitian) : IsSiegelParabolic n (siegelUnipotent n X) :=
  ⟨(isUnitarySymplectic_siegelUnipotent_iff X).mpr hX, rfl⟩

/-- Concrete identity unipotent lift in `unitarySymplecticSubgroup n` (second producer). -/
def siegelUnipotentOneGroupElem (n : ℕ) : unitarySymplecticSubgroup n :=
  ⟨⟨siegelUnipotent n 1, siegelUnipotent n (-1),
      by simp,
      by simp⟩,
    (isUnitarySymplectic_siegelUnipotent_iff 1).mpr Matrix.isHermitian_one⟩

@[scoped simp]
theorem siegelLevi_one (n : ℕ) :
    siegelLevi n 1 = 1 := by
  simp [siegelLevi, Matrix.fromBlocks_one]

theorem siegelLevi_mul {n : ℕ} (A₁ A₂ : GL (Fin n) ℂ) :
    siegelLevi n (A₁ * A₂) = siegelLevi n A₁ * siegelLevi n A₂ := by
  simp [siegelLevi, Matrix.fromBlocks_multiply, _root_.mul_inv_rev, Matrix.conjTranspose_mul]

/-- Every Levi element `m(A)` belongs to the Siegel parabolic `P_n`. -/
theorem isSiegelParabolic_siegelLevi {n : ℕ} (A : GL (Fin n) ℂ) :
    IsSiegelParabolic n (siegelLevi n A) := by
  refine ⟨?_, rfl⟩
  rw [siegelLevi, isUnitarySymplectic_fromBlocks_iff]
  refine ⟨by simp, by simp, ?_⟩
  simp only [mul_zero, sub_zero, ← Matrix.conjTranspose_mul]
  have hmul : ((A⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
      (A : Matrix (Fin n) (Fin n) ℂ) = 1 := A.inv_mul
  rw [hmul, Matrix.conjTranspose_one]

/-- Concrete identity parabolic witness `1 ∈ P_n`. -/
theorem isSiegelParabolic_one (n : ℕ) :
    IsSiegelParabolic n (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :=
  ⟨isUnitarySymplectic_one n, lowerLeftBlock_one n⟩

/-- Concrete unit-translation parabolic witness `n(1) ∈ P_n`. -/
theorem isSiegelParabolic_siegelUnipotent_one (n : ℕ) :
    IsSiegelParabolic n (siegelUnipotent n 1) :=
  isSiegelParabolic_siegelUnipotent Matrix.isHermitian_one

/-- `P_n` is closed under multiplication. -/
theorem IsSiegelParabolic.mul {n : ℕ}
    {p₁ p₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hp₁ : IsSiegelParabolic n p₁) (hp₂ : IsSiegelParabolic n p₂) :
    IsSiegelParabolic n (p₁ * p₂) := by
  refine ⟨hp₁.1.mul hp₂.1, ?_⟩
  rw [← fromBlocks_blocks p₁, ← fromBlocks_blocks p₂, hp₁.2, hp₂.2,
    Matrix.fromBlocks_multiply]
  simp

/-- Levi conjugation on the unipotent radical: `m(A) n(X) m(A⁻¹) = n(A X Aᴴ)`. -/
theorem siegelLevi_conj_siegelUnipotent {n : ℕ} (A : GL (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    siegelLevi n A * siegelUnipotent n X * siegelLevi n A⁻¹ =
      siegelUnipotent n ((A : Matrix (Fin n) (Fin n) ℂ) * X *
        (A : Matrix (Fin n) (Fin n) ℂ)ᴴ) := by
  have hAA : (A : Matrix (Fin n) (Fin n) ℂ) *
      ((A⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1 := A.mul_inv
  have hinvA : (((A⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ))ᴴ *
      (A : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hAA, Matrix.conjTranspose_one]
  simp only [siegelLevi, siegelUnipotent, inv_inv, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · simp [Matrix.mul_assoc]
  · simp
  · simpa using hinvA

/-- Levi--unipotent decomposition `p = m(A) n(X)` for every `p ∈ P_n`. -/
theorem exists_levi_mul_unipotent_of_isSiegelParabolic {n : ℕ}
    {p : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ} (hp : IsSiegelParabolic n p) :
    ∃ (A : GL (Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ),
      X.IsHermitian ∧ p = siegelLevi n A * siegelUnipotent n X := by
  have hp_eq : p = Matrix.fromBlocks (upperLeftBlock p) (upperRightBlock p)
      0 (lowerRightBlock p) := by
    conv_lhs => rw [← fromBlocks_blocks p, hp.2]
  set A₀ := upperLeftBlock p
  set B₀ := upperRightBlock p
  set D₀ := lowerRightBlock p
  have hp' : IsUnitarySymplectic n (Matrix.fromBlocks A₀ B₀ 0 D₀) := hp_eq ▸ hp.1
  rw [isUnitarySymplectic_fromBlocks_iff] at hp'
  rcases hp' with ⟨_, hBD, hAD⟩
  simp only [conjTranspose_zero, zero_mul, sub_zero] at hAD
  have hDA : D₀ᴴ * A₀ = 1 := by
    have hc := congrArg Matrix.conjTranspose hAD
    simpa using hc
  have hAD' : A₀ * D₀ᴴ = 1 := mul_eq_one_comm.mp hDA
  let A : GL (Fin n) ℂ := ⟨A₀, D₀ᴴ, hAD', hDA⟩
  have hAinv : ((A⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = D₀ᴴ := rfl
  let X : Matrix (Fin n) (Fin n) ℂ := D₀ᴴ * B₀
  have hX : X.IsHermitian := by
    change (D₀ᴴ * B₀)ᴴ = D₀ᴴ * B₀
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hBD]
  refine ⟨A, X, hX, ?_⟩
  rw [hp_eq]
  simp only [siegelLevi, siegelUnipotent, Matrix.fromBlocks_multiply]
  have hAX : (A : Matrix (Fin n) (Fin n) ℂ) * X = B₀ := by
    change A₀ * (D₀ᴴ * B₀) = B₀
    rw [← Matrix.mul_assoc, hAD', one_mul]
  rw [hAinv, Matrix.conjTranspose_conjTranspose, hAX]
  simp [A]

/-! ### 4. The Hermitian Upper Half-Space `ℋ_n` and Fractional Linear Action -/

/-- Hermitian real part `Re_H(Z) = (1 / 2) • (Z + Zᴴ)` of an `n × n` complex matrix. -/
def hermitianRealPart {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ((2 : ℂ)⁻¹) • (Z + Zᴴ)

/-- Hermitian imaginary part `Im_H(Z) = (-I / 2) • (Z - Zᴴ) = (1 / (2 i)) (Z - Zᴴ)`. -/
def hermitianImagPart {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (-I * (2 : ℂ)⁻¹) • (Z - Zᴴ)

/-- `Re_H(Z)` is Hermitian for every `Z ∈ M_n(ℂ)`. -/
theorem isHermitian_hermitianRealPart {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) :
    (hermitianRealPart Z).IsHermitian := by
  change (hermitianRealPart Z)ᴴ = hermitianRealPart Z
  rw [hermitianRealPart, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, add_comm]
  simp

/-- `Im_H(Z)` is Hermitian for every `Z ∈ M_n(ℂ)`. -/
theorem isHermitian_hermitianImagPart {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) :
    (hermitianImagPart Z).IsHermitian := by
  change (hermitianImagPart Z)ᴴ = hermitianImagPart Z
  rw [hermitianImagPart, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose]
  have hstar : star (-I * (2 : ℂ)⁻¹) = I * (2 : ℂ)⁻¹ := by
    simp [Complex.conj_I]
  rw [hstar, ← neg_sub, smul_neg]
  simp [neg_mul]

/-- Canonical Cartesian decomposition `Z = Re_H(Z) + I • Im_H(Z)`. -/
theorem eq_realPart_add_I_smul_imagPart {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) :
    hermitianRealPart Z + I • hermitianImagPart Z = Z := by
  rw [hermitianRealPart, hermitianImagPart, smul_smul]
  have hI2 : I * (-I * (2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    calc
      I * (-I * (2 : ℂ)⁻¹) = -(I * I) * (2 : ℂ)⁻¹ := by ring
      _ = (2 : ℂ)⁻¹ := by simp
  rw [hI2]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

@[scoped simp]
theorem hermitianRealPart_zero (n : ℕ) :
    hermitianRealPart (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
  simp [hermitianRealPart]

@[scoped simp]
theorem hermitianImagPart_zero (n : ℕ) :
    hermitianImagPart (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
  simp [hermitianImagPart]

/-- For Hermitian `X` and `Y`, `Re_H(X + I • Y) = X`. -/
theorem hermitianRealPart_tubePoint {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    hermitianRealPart (X + I • Y) = X := by
  have hstarI : star (I : ℂ) = -I := by
    simp [Complex.conj_I]
  rw [hermitianRealPart, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hstarI,
    hX.eq, hY.eq]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- For Hermitian `X` and `Y`, `Im_H(X + I • Y) = Y`. -/
theorem hermitianImagPart_tubePoint {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    hermitianImagPart (X + I • Y) = Y := by
  have hstarI : star (I : ℂ) = -I := by
    simp [Complex.conj_I]
  rw [hermitianImagPart, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hstarI,
    hX.eq, hY.eq]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
  calc
    -I * (2 : ℂ)⁻¹ * (X i j + I * Y i j - (X i j + -I * Y i j))
        = (-I * I) * Y i j := by ring
    _ = Y i j := by simp

@[scoped simp]
theorem hermitianImagPart_I_one (n : ℕ) :
    hermitianImagPart (I • (1 : Matrix (Fin n) (Fin n) ℂ)) = 1 := by
  simpa using hermitianImagPart_tubePoint (X := 0) (Y := 1)
    Matrix.isHermitian_zero Matrix.isHermitian_one

/-- Membership in the Hermitian upper half-space `ℋ_n`: `Im_H(Z)` is positive definite. -/
def InHermitianHalfSpace (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (hermitianImagPart Z).PosDef

theorem inHermitianHalfSpace_iff (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ) :
    InHermitianHalfSpace n Z ↔ (hermitianImagPart Z).PosDef :=
  Iff.rfl

/-- Structure packaging a point of the Hermitian upper half-space `ℋ_n`. -/
@[ext]
structure HermitianHalfSpace (n : ℕ) where
  /-- Underlying `n × n` complex matrix. -/
  val : Matrix (Fin n) (Fin n) ℂ
  /-- Positive definiteness of the Hermitian imaginary part. -/
  imag_posDef : InHermitianHalfSpace n val

/-- For Hermitian `X` and positive-definite `Y`, `X + I • Y ∈ ℋ_n`. -/
theorem inHermitianHalfSpace_tubePoint {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℂ}
    (hX : X.IsHermitian) (hY : Y.PosDef) :
    InHermitianHalfSpace n (X + I • Y) := by
  rw [InHermitianHalfSpace, hermitianImagPart_tubePoint hX hY.isHermitian]
  exact hY

/-- The origin base point `i I_n` lies in `ℋ_n`. -/
theorem inHermitianHalfSpace_I_one (n : ℕ) :
    InHermitianHalfSpace n (I • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  rw [InHermitianHalfSpace, hermitianImagPart_I_one]
  exact Matrix.PosDef.one

/-- The scaled base point `2 i I_n` lies in `ℋ_n` (second concrete producer). -/
theorem inHermitianHalfSpace_two_I_one (n : ℕ) :
    InHermitianHalfSpace n (I • (2 : Matrix (Fin n) (Fin n) ℂ)) := by
  simpa using inHermitianHalfSpace_tubePoint (X := (0 : Matrix (Fin n) (Fin n) ℂ))
    (Y := (2 : Matrix (Fin n) (Fin n) ℂ)) Matrix.isHermitian_zero (Matrix.PosDef.ofNat 2)

/-- Canonical base point `i I_n` in `HermitianHalfSpace n`. -/
def basePointHalfSpace (n : ℕ) : HermitianHalfSpace n :=
  ⟨I • (1 : Matrix (Fin n) (Fin n) ℂ), inHermitianHalfSpace_I_one n⟩

/-- Scaled base point `2 i I_n` in `HermitianHalfSpace n` (second unconditional producer). -/
def scaledBasePointHalfSpace (n : ℕ) : HermitianHalfSpace n :=
  ⟨I • (2 : Matrix (Fin n) (Fin n) ℂ), inHermitianHalfSpace_two_I_one n⟩

/-- Translated base point `I_n + i I_n` in `HermitianHalfSpace n` (third unconditional producer). -/
def translatedBasePointHalfSpace (n : ℕ) : HermitianHalfSpace n :=
  ⟨1 + I • (1 : Matrix (Fin n) (Fin n) ℂ),
    inHermitianHalfSpace_tubePoint Matrix.isHermitian_one Matrix.PosDef.one⟩

/-- Automorphy denominator `j(g, Z) = C_g Z + D_g`. -/
def cayleyDenom {n : ℕ} (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (Z : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  lowerLeftBlock g * Z + lowerRightBlock g

theorem cayleyDenom_def {n : ℕ} (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (Z : Matrix (Fin n) (Fin n) ℂ) :
    cayleyDenom g Z = lowerLeftBlock g * Z + lowerRightBlock g :=
  rfl

/-- Fractional linear (Möbius) action `g · Z = (A_g Z + B_g)(C_g Z + D_g)⁻¹`. -/
def moebiusAction {n : ℕ} (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (Z : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (upperLeftBlock g * Z + upperRightBlock g) * (cayleyDenom g Z)⁻¹

theorem moebiusAction_def {n : ℕ} (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (Z : Matrix (Fin n) (Fin n) ℂ) :
    moebiusAction g Z = (upperLeftBlock g * Z + upperRightBlock g) * (cayleyDenom g Z)⁻¹ :=
  rfl

@[scoped simp]
theorem cayleyDenom_one {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) :
    cayleyDenom 1 Z = 1 := by
  simp [cayleyDenom]

@[scoped simp]
theorem moebiusAction_one {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) :
    moebiusAction 1 Z = Z := by
  simp [moebiusAction]

/-- Key quadratic identity `(Z v)ᴴ v - vᴴ (Z v) = -2 i (vᴴ Im_H(Z) v)`. -/
private lemma star_mulVec_sub_dotProduct_imagPart {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ)
    (v : Fin n → ℂ) :
    star (Z *ᵥ v) ⬝ᵥ v - star v ⬝ᵥ (Z *ᵥ v) =
      (-2 * I) * (star v ⬝ᵥ (hermitianImagPart Z *ᵥ v)) := by
  have hZ : Z - Zᴴ = (2 * I) • hermitianImagPart Z := by
    rw [hermitianImagPart, smul_smul]
    have h1 : 2 * I * (-I * (2 : ℂ)⁻¹) = (1 : ℂ) := by
      calc
        2 * I * (-I * (2 : ℂ)⁻¹) = -(I * I) := by ring
        _ = 1 := by simp
    rw [h1, one_smul]
  have hlhs : star (Z *ᵥ v) ⬝ᵥ v = star v ⬝ᵥ (Zᴴ *ᵥ v) := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]
  calc
    star (Z *ᵥ v) ⬝ᵥ v - star v ⬝ᵥ (Z *ᵥ v)
        = star v ⬝ᵥ (Zᴴ *ᵥ v) - star v ⬝ᵥ (Z *ᵥ v) := by rw [hlhs]
    _ = -(star v ⬝ᵥ ((Z - Zᴴ) *ᵥ v)) := by
          rw [Matrix.sub_mulVec, dotProduct_sub]
          ring
    _ = (-2 * I) * (star v ⬝ᵥ (hermitianImagPart Z *ᵥ v)) := by
          rw [hZ, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
          ring

/-- Star dot-product formula on `(Fin n ⊕ Fin n)` block vectors. -/
private lemma star_sumElim_dotProduct {n : ℕ} (a₁ b₁ a₂ b₂ : Fin n → ℂ) :
    star (Sum.elim a₁ b₁) ⬝ᵥ Sum.elim a₂ b₂ = star a₁ ⬝ᵥ a₂ + star b₁ ⬝ᵥ b₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- For every `g ∈ U(n, n)` and `Z ∈ ℋ_n`, the automorphy denominator `C_g Z + D_g` is
invertible. -/
theorem isUnit_cayleyDenom {n : ℕ} {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    {Z : Matrix (Fin n) (Fin n) ℂ}
    (hg : IsUnitarySymplectic n g) (hZ : InHermitianHalfSpace n Z) :
    IsUnit (cayleyDenom g Z) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v₁ v₂ hv
  have hv0 : cayleyDenom g Z *ᵥ (v₁ - v₂) = 0 := by
    rw [Matrix.mulVec_sub, hv, sub_self]
  set v := v₁ - v₂
  suffices hzero : v = 0 by
    exact sub_eq_zero.mp hzero
  by_contra hv_ne
  let u : Fin n ⊕ Fin n → ℂ := Sum.elim (Z *ᵥ v) v
  have hgu : g *ᵥ u = Sum.elim ((upperLeftBlock g * Z + upperRightBlock g) *ᵥ v) 0 := by
    conv_lhs => rw [← fromBlocks_blocks g]
    rw [Matrix.fromBlocks_mulVec]
    simp only [u, Sum.elim_comp_inl, Sum.elim_comp_inr]
    congr 1
    · rw [Matrix.add_mulVec, Matrix.mulVec_mulVec]
    · calc
        lowerLeftBlock g *ᵥ (Z *ᵥ v) + lowerRightBlock g *ᵥ v
            = cayleyDenom g Z *ᵥ v := by
              rw [cayleyDenom, Matrix.add_mulVec, Matrix.mulVec_mulVec]
        _ = 0 := hv0
  have hpair_gu : star (g *ᵥ u) ⬝ᵥ (hermitianSymplecticJ n *ᵥ (g *ᵥ u)) = 0 := by
    rw [hgu, hermitianSymplecticJ_def, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [star_sumElim_dotProduct]
    simp
  have hpair_u : star (g *ᵥ u) ⬝ᵥ (hermitianSymplecticJ n *ᵥ (g *ᵥ u)) =
      star u ⬝ᵥ (hermitianSymplecticJ n *ᵥ u) := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hg, ← Matrix.dotProduct_mulVec]
  have hu_expand : star u ⬝ᵥ (hermitianSymplecticJ n *ᵥ u) =
      star (Z *ᵥ v) ⬝ᵥ v - star v ⬝ᵥ (Z *ᵥ v) := by
    simp only [u, hermitianSymplecticJ_def, Matrix.fromBlocks_mulVec,
      Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [star_sumElim_dotProduct]
    simp [Matrix.neg_mulVec, dotProduct_neg, sub_eq_add_neg]
  have him_zero : (-2 * I) * (star v ⬝ᵥ (hermitianImagPart Z *ᵥ v)) = 0 := by
    rw [← star_mulVec_sub_dotProduct_imagPart, ← hu_expand, ← hpair_u, hpair_gu]
  have h2I : (-2 * I : ℂ) ≠ 0 := by
    simp [I_ne_zero]
  have hdot0 : star v ⬝ᵥ (hermitianImagPart Z *ᵥ v) = 0 :=
    (mul_eq_zero.mp him_zero).resolve_left h2I
  exact (hZ.dotProduct_mulVec_pos hv_ne).ne' hdot0

/-- Non-vanishing of `det(C_g Z + D_g)` for `g ∈ U(n, n)` and `Z ∈ ℋ_n`. -/
theorem det_cayleyDenom_ne_zero {n : ℕ} {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    {Z : Matrix (Fin n) (Fin n) ℂ}
    (hg : IsUnitarySymplectic n g) (hZ : InHermitianHalfSpace n Z) :
    (cayleyDenom g Z).det ≠ 0 :=
  isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det (cayleyDenom g Z)).mp (isUnit_cayleyDenom hg hZ))

/-- Fundamental Hermitian imaginary-part transformation formula on `ℋ_n`. -/
theorem hermitianImagPart_moebiusAction {n : ℕ}
    {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (hg : IsUnitarySymplectic n g) (hZ : InHermitianHalfSpace n Z) :
    hermitianImagPart (moebiusAction g Z) =
      ((cayleyDenom g Z)⁻¹)ᴴ * hermitianImagPart Z * (cayleyDenom g Z)⁻¹ := by
  have hblk := fromBlocks_blocks g
  set A := upperLeftBlock g
  set B := upperRightBlock g
  set C := lowerLeftBlock g
  set D := lowerRightBlock g
  have hg' : IsUnitarySymplectic n (Matrix.fromBlocks A B C D) := hblk.symm ▸ hg
  rcases (isUnitarySymplectic_fromBlocks_iff A B C D).mp hg' with ⟨hAC, hBD, hAD⟩
  have hDC : Dᴴ * A - Bᴴ * C = 1 := by
    have hc := congrArg Matrix.conjTranspose hAD
    simpa using hc
  set P := A * Z + B
  set Q := cayleyDenom g Z
  have hQdet : IsUnit Q.det :=
    (Matrix.isUnit_iff_isUnit_det Q).mp (isUnit_cayleyDenom hg hZ)
  have hQQinv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQdet
  have hQP_diff : Qᴴ * P - Pᴴ * Q = Z - Zᴴ := by
    have hQdef : Q = C * Z + D := rfl
    rw [hQdef]
    simp only [P, Matrix.conjTranspose_add, Matrix.conjTranspose_mul]
    calc
      (Zᴴ * Cᴴ + Dᴴ) * (A * Z + B) - (Zᴴ * Aᴴ + Bᴴ) * (C * Z + D)
          = Zᴴ * (Cᴴ * A - Aᴴ * C) * Z - Zᴴ * (Aᴴ * D - Cᴴ * B) +
              (Dᴴ * A - Bᴴ * C) * Z + (Dᴴ * B - Bᴴ * D) := by
            noncomm_ring
      _ = Z - Zᴴ := by
            rw [sub_eq_zero.mpr hAC.symm, hAD, hDC, sub_eq_zero.mpr hBD.symm]
            noncomm_ring
  have hW_diff : moebiusAction g Z - (moebiusAction g Z)ᴴ =
      (Q⁻¹)ᴴ * (Z - Zᴴ) * Q⁻¹ := by
    change P * Q⁻¹ - (P * Q⁻¹)ᴴ = (Q⁻¹)ᴴ * (Z - Zᴴ) * Q⁻¹
    rw [Matrix.conjTranspose_mul, ← hQP_diff, Matrix.mul_sub, Matrix.sub_mul]
    have h1 : (Q⁻¹)ᴴ * (Qᴴ * P) * Q⁻¹ = P * Q⁻¹ := by
      have hct : (Q⁻¹)ᴴ * Qᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, hQQinv, Matrix.conjTranspose_one]
      calc
        (Q⁻¹)ᴴ * (Qᴴ * P) * Q⁻¹ = ((Q⁻¹)ᴴ * Qᴴ) * P * Q⁻¹ := by
          simp only [Matrix.mul_assoc]
        _ = P * Q⁻¹ := by rw [hct, one_mul]
    have h2 : (Q⁻¹)ᴴ * (Pᴴ * Q) * Q⁻¹ = (Q⁻¹)ᴴ * Pᴴ := by
      calc
        (Q⁻¹)ᴴ * (Pᴴ * Q) * Q⁻¹ = (Q⁻¹)ᴴ * Pᴴ * (Q * Q⁻¹) := by
          simp only [Matrix.mul_assoc]
        _ = (Q⁻¹)ᴴ * Pᴴ := by rw [hQQinv, mul_one]
    rw [h1, h2]
  simp only [hermitianImagPart, hW_diff, Matrix.smul_mul, Matrix.mul_smul]

/-- The fractional linear action of `U(n, n)` preserves the Hermitian upper half-space `ℋ_n`. -/
theorem inHermitianHalfSpace_moebiusAction {n : ℕ}
    {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (hg : IsUnitarySymplectic n g) (hZ : InHermitianHalfSpace n Z) :
    InHermitianHalfSpace n (moebiusAction g Z) := by
  rw [InHermitianHalfSpace, hermitianImagPart_moebiusAction hg hZ]
  have hQinv : IsUnit (cayleyDenom g Z)⁻¹ :=
    Matrix.isUnit_nonsing_inv_iff.mpr (isUnit_cayleyDenom hg hZ)
  exact (hQinv.posDef_star_left_conjugate_iff).mpr hZ

/-- Automorphy factor cocycle identity `j(g₁ g₂, Z) = j(g₁, g₂ · Z) j(g₂, Z)`. -/
theorem cayleyDenom_mul {n : ℕ}
    {g₁ g₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (hg₂ : IsUnitarySymplectic n g₂) (hZ : InHermitianHalfSpace n Z) :
    cayleyDenom (g₁ * g₂) Z = cayleyDenom g₁ (moebiusAction g₂ Z) * cayleyDenom g₂ Z := by
  set Q₂ := lowerLeftBlock g₂ * Z + lowerRightBlock g₂
  have hQ₂det : IsUnit Q₂.det :=
    (Matrix.isUnit_iff_isUnit_det Q₂).mp (isUnit_cayleyDenom hg₂ hZ)
  have hinv : Q₂⁻¹ * Q₂ = 1 := Matrix.nonsing_inv_mul Q₂ hQ₂det
  conv_lhs => rw [← fromBlocks_blocks g₁, ← fromBlocks_blocks g₂, Matrix.fromBlocks_multiply]
  simp only [cayleyDenom, moebiusAction, lowerLeftBlock_fromBlocks, lowerRightBlock_fromBlocks]
  change (lowerLeftBlock g₁ * upperLeftBlock g₂ + lowerRightBlock g₁ * lowerLeftBlock g₂) * Z +
      (lowerLeftBlock g₁ * upperRightBlock g₂ + lowerRightBlock g₁ * lowerRightBlock g₂) =
    (lowerLeftBlock g₁ * ((upperLeftBlock g₂ * Z + upperRightBlock g₂) * Q₂⁻¹) +
      lowerRightBlock g₁) * Q₂
  calc
    (lowerLeftBlock g₁ * upperLeftBlock g₂ + lowerRightBlock g₁ * lowerLeftBlock g₂) * Z +
        (lowerLeftBlock g₁ * upperRightBlock g₂ + lowerRightBlock g₁ * lowerRightBlock g₂)
        = lowerLeftBlock g₁ * (upperLeftBlock g₂ * Z + upperRightBlock g₂) * 1 +
            lowerRightBlock g₁ * Q₂ := by
          simp only [Q₂]
          noncomm_ring
    _ = lowerLeftBlock g₁ * (upperLeftBlock g₂ * Z + upperRightBlock g₂) * (Q₂⁻¹ * Q₂) +
          lowerRightBlock g₁ * Q₂ := by
          rw [hinv]
    _ = (lowerLeftBlock g₁ * ((upperLeftBlock g₂ * Z + upperRightBlock g₂) * Q₂⁻¹) +
          lowerRightBlock g₁) * Q₂ := by
          noncomm_ring

/-- Group action law `(g₁ g₂) · Z = g₁ · (g₂ · Z)` on `ℋ_n`. -/
theorem moebiusAction_mul {n : ℕ}
    (g₁ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    {g₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (hg₂ : IsUnitarySymplectic n g₂) (hZ : InHermitianHalfSpace n Z) :
    moebiusAction (g₁ * g₂) Z = moebiusAction g₁ (moebiusAction g₂ Z) := by
  set Q₂ := cayleyDenom g₂ Z
  have hQ₂det : IsUnit Q₂.det :=
    (Matrix.isUnit_iff_isUnit_det Q₂).mp (isUnit_cayleyDenom hg₂ hZ)
  have hinv : Q₂⁻¹ * Q₂ = 1 := Matrix.nonsing_inv_mul Q₂ hQ₂det
  have hcancel : Q₂ * Q₂⁻¹ = 1 := Matrix.mul_nonsing_inv Q₂ hQ₂det
  have hmul_inv : (cayleyDenom g₁ (moebiusAction g₂ Z) * Q₂)⁻¹ =
      Q₂⁻¹ * (cayleyDenom g₁ (moebiusAction g₂ Z))⁻¹ :=
    Matrix.mul_inv_rev (cayleyDenom g₁ (moebiusAction g₂ Z)) Q₂
  have hnum : upperLeftBlock (g₁ * g₂) * Z + upperRightBlock (g₁ * g₂) =
      (upperLeftBlock g₁ * moebiusAction g₂ Z + upperRightBlock g₁) * Q₂ := by
    conv_lhs => rw [← fromBlocks_blocks g₁, ← fromBlocks_blocks g₂, Matrix.fromBlocks_multiply]
    simp only [upperLeftBlock_fromBlocks, upperRightBlock_fromBlocks]
    calc
      (upperLeftBlock g₁ * upperLeftBlock g₂ + upperRightBlock g₁ * lowerLeftBlock g₂) * Z +
          (upperLeftBlock g₁ * upperRightBlock g₂ + upperRightBlock g₁ * lowerRightBlock g₂)
          = upperLeftBlock g₁ * (upperLeftBlock g₂ * Z + upperRightBlock g₂) * 1 +
              upperRightBlock g₁ * Q₂ := by
            simp only [Q₂, cayleyDenom]
            noncomm_ring
      _ = upperLeftBlock g₁ * (upperLeftBlock g₂ * Z + upperRightBlock g₂) * (Q₂⁻¹ * Q₂) +
              upperRightBlock g₁ * Q₂ := by
            rw [hinv]
      _ = (upperLeftBlock g₁ * moebiusAction g₂ Z + upperRightBlock g₁) * Q₂ := by
            simp only [moebiusAction, Q₂]
            noncomm_ring
  rw [moebiusAction, cayleyDenom_mul hg₂ hZ, hnum]
  change (upperLeftBlock g₁ * moebiusAction g₂ Z + upperRightBlock g₁) * Q₂ *
      (cayleyDenom g₁ (moebiusAction g₂ Z) * Q₂)⁻¹ =
    moebiusAction g₁ (moebiusAction g₂ Z)
  rw [hmul_inv]
  calc
    (upperLeftBlock g₁ * moebiusAction g₂ Z + upperRightBlock g₁) * Q₂ *
        (Q₂⁻¹ * (cayleyDenom g₁ (moebiusAction g₂ Z))⁻¹)
        = (upperLeftBlock g₁ * moebiusAction g₂ Z + upperRightBlock g₁) *
            (Q₂ * Q₂⁻¹) * (cayleyDenom g₁ (moebiusAction g₂ Z))⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = (upperLeftBlock g₁ * moebiusAction g₂ Z + upperRightBlock g₁) *
            (cayleyDenom g₁ (moebiusAction g₂ Z))⁻¹ := by
          rw [hcancel, mul_one]
    _ = moebiusAction g₁ (moebiusAction g₂ Z) := rfl

/-! ### 5. Parabolic Congruence, Symplectic Inversion, and Bounded Cayley Domain -/

/-- Unipotent translation acts by `n(X) · Z = Z + X`. -/
@[scoped simp]
theorem moebiusAction_siegelUnipotent {n : ℕ} (X Z : Matrix (Fin n) (Fin n) ℂ) :
    moebiusAction (siegelUnipotent n X) Z = Z + X := by
  simp [moebiusAction, cayleyDenom, siegelUnipotent]

/-- Levi element acts by Hermitian congruence `m(A) · Z = A Z Aᴴ`. -/
theorem moebiusAction_siegelLevi {n : ℕ} (A : GL (Fin n) ℂ) (Z : Matrix (Fin n) (Fin n) ℂ) :
    moebiusAction (siegelLevi n A) Z =
      (A : Matrix (Fin n) (Fin n) ℂ) * Z * (A : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  set D := (((A⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ))ᴴ
  have hinv : D⁻¹ = (A : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    have hmul : D * (A : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
      simp only [D, ← Matrix.conjTranspose_mul]
      have hAA : (A : Matrix (Fin n) (Fin n) ℂ) *
          ((A⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1 := A.mul_inv
      rw [hAA, Matrix.conjTranspose_one]
    exact Matrix.inv_eq_right_inv hmul
  rw [moebiusAction, cayleyDenom, siegelLevi, upperLeftBlock_fromBlocks,
    upperRightBlock_fromBlocks, lowerLeftBlock_fromBlocks, lowerRightBlock_fromBlocks,
    zero_mul, zero_add, add_zero]
  change (A : Matrix (Fin n) (Fin n) ℂ) * Z * D⁻¹ =
    (A : Matrix (Fin n) (Fin n) ℂ) * Z * (A : Matrix (Fin n) (Fin n) ℂ)ᴴ
  rw [hinv]

/-- Every point `Z ∈ ℋ_n` is invertible (`det Z ≠ 0`). -/
theorem isUnit_of_inHermitianHalfSpace {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (hZ : InHermitianHalfSpace n Z) : IsUnit Z := by
  have hJ := isUnit_cayleyDenom (isUnitarySymplectic_hermitianSymplecticJ n) hZ
  simp only [cayleyDenom, hermitianSymplecticJ_def, lowerLeftBlock_fromBlocks,
    lowerRightBlock_fromBlocks, neg_one_mul, add_zero] at hJ
  obtain ⟨u, hu⟩ := hJ
  refine ⟨-u, ?_⟩
  rw [Units.val_neg, hu, neg_neg]

/-- On `ℋ_n`, `J_n` acts by negative matrix inversion `J_n · Z = -Z⁻¹`. -/
theorem moebiusAction_hermitianSymplecticJ {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (hZ : InHermitianHalfSpace n Z) :
    moebiusAction (hermitianSymplecticJ n) Z = -Z⁻¹ := by
  have hZdet : IsUnit Z.det :=
    (Matrix.isUnit_iff_isUnit_det Z).mp (isUnit_of_inHermitianHalfSpace hZ)
  have hneginv : (-Z)⁻¹ = -Z⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [neg_mul_neg]
    exact Matrix.mul_nonsing_inv Z hZdet
  simp [moebiusAction, cayleyDenom, hermitianSymplecticJ_def, hneginv]

/-- For `Z ∈ ℋ_n`, the Cayley denominator `Z + i I_n` is invertible. -/
theorem isUnit_add_I_one_of_inHermitianHalfSpace {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (hZ : InHermitianHalfSpace n Z) :
    IsUnit (Z + I • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  have hstarI : star (I : ℂ) = -I := by
    simp [Complex.conj_I]
  have him : hermitianImagPart (Z + I • (1 : Matrix (Fin n) (Fin n) ℂ)) =
      hermitianImagPart Z + 1 := by
    rw [hermitianImagPart, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hstarI]
    ext i j
    simp only [hermitianImagPart, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    calc
      -I * (2 : ℂ)⁻¹ * (Z i j + I * (1 : Matrix (Fin n) (Fin n) ℂ) i j -
          ((Zᴴ) i j + -I * (1 : Matrix (Fin n) (Fin n) ℂ) i j))
          = -I * (2 : ℂ)⁻¹ * (Z i j - (Zᴴ) i j) +
              (-(I * I)) * (1 : Matrix (Fin n) (Fin n) ℂ) i j := by ring
      _ = -I * (2 : ℂ)⁻¹ * (Z i j - (Zᴴ) i j) + (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
            simp
  have hpos : InHermitianHalfSpace n (Z + I • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [InHermitianHalfSpace, him]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (hZ.isHermitian.add Matrix.isHermitian_one) (fun x hx => ?_)
    rw [Matrix.add_mulVec, dotProduct_add]
    exact add_pos (hZ.dotProduct_mulVec_pos hx) (Matrix.PosDef.one.dotProduct_mulVec_pos hx)
  exact isUnit_of_inHermitianHalfSpace hpos

/-- Bounded symmetric domain Cayley transform `W(Z) = (Z - i I_n)(Z + i I_n)⁻¹`. -/
def cayleyTransform {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (Z - I • (1 : Matrix (Fin n) (Fin n) ℂ)) * (Z + I • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹

@[scoped simp]
theorem cayleyTransform_I_one (n : ℕ) :
    cayleyTransform (I • (1 : Matrix (Fin n) (Fin n) ℂ)) = 0 := by
  simp [cayleyTransform]

/-- For `Z ∈ ℋ_n`, the Cayley defect `I_n - W(Z)ᴴ W(Z)` is Hermitian positive definite. -/
theorem one_sub_conjTranspose_mul_cayleyTransform_posDef {n : ℕ}
    {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : InHermitianHalfSpace n Z) :
    (1 - (cayleyTransform Z)ᴴ * cayleyTransform Z).PosDef := by
  set Q := Z + I • (1 : Matrix (Fin n) (Fin n) ℂ)
  set P := Z - I • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hQ : IsUnit Q := isUnit_add_I_one_of_inHermitianHalfSpace hZ
  have hQinv : IsUnit Q⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hQ
  have hQdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  have hQQinv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQdet
  have hstarI : star (I : ℂ) = -I := by
    simp [Complex.conj_I]
  have hQct : Qᴴ = Zᴴ - I • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    simp [Q, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hstarI, sub_eq_add_neg]
  have hPct : Pᴴ = Zᴴ + I • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    simp [P, Matrix.conjTranspose_smul, hstarI, sub_eq_add_neg]
  have hdiff : Qᴴ * Q - Pᴴ * P = (4 : ℂ) • hermitianImagPart Z := by
    rw [hQct, hPct]
    simp only [Q, P, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
    ext i j
    simp only [hermitianImagPart, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have hct : (Q⁻¹)ᴴ * Qᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hQQinv, Matrix.conjTranspose_one]
  have hid : 1 - (cayleyTransform Z)ᴴ * cayleyTransform Z =
      (Q⁻¹)ᴴ * ((4 : ℂ) • hermitianImagPart Z) * Q⁻¹ := by
    have hcay : cayleyTransform Z = P * Q⁻¹ := rfl
    rw [hcay, Matrix.conjTranspose_mul, ← hdiff]
    calc
      1 - ((Q⁻¹)ᴴ * Pᴴ) * (P * Q⁻¹)
          = ((Q⁻¹)ᴴ * Qᴴ) * (Q * Q⁻¹) - ((Q⁻¹)ᴴ * Pᴴ) * (P * Q⁻¹) := by
            rw [hct, hQQinv, mul_one]
      _ = (Q⁻¹)ᴴ * (Qᴴ * Q - Pᴴ * P) * Q⁻¹ := by noncomm_ring
  rw [hid]
  have h4pos : ((4 : ℂ) • hermitianImagPart Z).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ (fun x hx => ?_)
    · change ((4 : ℂ) • hermitianImagPart Z)ᴴ = (4 : ℂ) • hermitianImagPart Z
      rw [Matrix.conjTranspose_smul, hZ.isHermitian.eq]
      simp
    · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_pos (by norm_num) (hZ.dotProduct_mulVec_pos hx)
  exact (hQinv.posDef_star_left_conjugate_iff).mpr h4pos

/-! ### 6. Sharpness Counterexample on the Shilov Boundary -/

/-- **Sharpness counterexample**: On the Shilov boundary `Z₀ = 0` of `ℋ_{n+1}`, `Im_H(Z₀) = 0` is
Hermitian positive semidefinite and `J_{n+1} ∈ U(n+1, n+1)`, yet `j(J_{n+1}, 0) = 0` is not
invertible (`det j(J_{n+1}, 0) = 0`). Thus strict positive definiteness `Im_H(Z) > 0` cannot be
weakened to positive semidefiniteness `Im_H(Z) ≥ 0`. -/
theorem shilovBoundary_cayleyDenom_not_isUnit (n : ℕ) :
    (hermitianImagPart (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)).PosSemidef ∧
      IsUnitarySymplectic (n + 1) (hermitianSymplecticJ (n + 1)) ∧
      ¬ IsUnit (cayleyDenom (hermitianSymplecticJ (n + 1)) 0) := by
  refine ⟨?_, isUnitarySymplectic_hermitianSymplecticJ (n + 1), ?_⟩
  · rw [hermitianImagPart_zero]
    exact Matrix.PosSemidef.zero
  · simp [cayleyDenom]

end UnitaryShimura.HermitianSiegelFourier
