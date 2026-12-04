/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.OptimalFactorizationsSymplectic.SymplecticShear
public import PaperLib.Analysis.Metaplectic.TimeFrequencyShift
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Analysis.Matrix.SimultaneousSymmDiag
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Symplectic Group Factorizations and Real Orthogonal Unitary SVD

This module develops the block calculus of elementary symplectic matrices (`Matrix.symplecticDiag`
and `Matrix.symplecticUnitary`), the four-factor decomposition of free symplectic matrices, the
Führ–Rzeszotnik real orthogonal singular value decomposition of complex unitary matrices, and the
unique positive-definite pre-Iwasawa factorization of `Matrix.symplecticGroup ι ℝ`.

## Main declarations

* Elementary symplectic generators (`Matrix`): `Matrix.symplecticDiag`, `Matrix.symplecticUnitary`,
  `Matrix.symplecticDiag_mem_symplecticGroup`,
  `Matrix.mem_symplecticGroup_fromBlocks_zero_offDiag_iff`,
  `Matrix.symplecticDiag_mul`, `Matrix.symplecticDiag_inv`,
  `Matrix.symplecticDiag_mul_lowerSymplecticShear_mul_transpose`,
  `Matrix.stdSymplecticMatrix_mul_symplecticDiag`, `Matrix.symplecticUnitary_mul`,
  `Matrix.symplecticUnitary_conjTranspose`, `Matrix.symplecticUnitary_mem_symplecticGroup_iff`,
  `Matrix.symplecticUnitary_mem_orthogonalGroup`, `Matrix.symplecticUnitary_of_real`,
  `Matrix.symplecticUnitary_I_smul_one`.
* Free symplectic factorization (`Matrix`):
  `Matrix.fromBlocks_eq_stdSymplecticMatrix_mul_lowerSymplecticShear`,
  `Matrix.free_symplectic_factorization`.
* Real orthogonal SVD of complex unitary matrices (`Matrix`):
  `Matrix.exists_orthogonalGroup_mul_diagonal_mul_transpose_of_mem_unitaryGroup`.
* Pre-Iwasawa factorization (`Metaplectic`): `Metaplectic.exists_preIwasawa_factorization`,
  `Metaplectic.preIwasawa_not_unique_of_isSymm_fin_one`.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder Matrix RealInnerProductSpace

namespace Matrix

/-! ### 1. Symplectic Dilations and Symplectic Unitary Rotations -/

section SymplecticDiag

variable {l R : Type*} [Fintype l] [DecidableEq l] [CommRing R]

/-- Block-diagonal symplectic dilation `D_L = fromBlocks L 0 0 (L⁻¹)ᵀ`. -/
def symplecticDiag (L : Matrix l l R) : Matrix (l ⊕ l) (l ⊕ l) R :=
  fromBlocks L 0 0 L⁻¹ᵀ

theorem symplecticDiag_def (L : Matrix l l R) :
    symplecticDiag L = fromBlocks L 0 0 L⁻¹ᵀ := rfl

@[simp, grind =]
theorem toBlocks₁₁_symplecticDiag (L : Matrix l l R) : (symplecticDiag L).toBlocks₁₁ = L := rfl

@[simp, grind =]
theorem toBlocks₁₂_symplecticDiag (L : Matrix l l R) : (symplecticDiag L).toBlocks₁₂ = 0 := rfl

@[simp, grind =]
theorem toBlocks₂₁_symplecticDiag (L : Matrix l l R) : (symplecticDiag L).toBlocks₂₁ = 0 := rfl

@[simp, grind =]
theorem toBlocks₂₂_symplecticDiag (L : Matrix l l R) : (symplecticDiag L).toBlocks₂₂ = L⁻¹ᵀ := rfl

@[simp]
theorem symplecticDiag_one : symplecticDiag (1 : Matrix l l R) = 1 := by
  simp [symplecticDiag, fromBlocks_one]

theorem symplecticDiag_mul {L₁ L₂ : Matrix l l R} (h₁ : IsUnit L₁.det) (h₂ : IsUnit L₂.det) :
    symplecticDiag L₁ * symplecticDiag L₂ = symplecticDiag (L₁ * L₂) := by
  have hinv_prod : (L₁ * L₂)⁻¹ = L₂⁻¹ * L₁⁻¹ := by
    refine inv_eq_left_inv ?_
    calc (L₂⁻¹ * L₁⁻¹) * (L₁ * L₂) = L₂⁻¹ * (L₁⁻¹ * L₁) * L₂ := by simp only [Matrix.mul_assoc]
      _ = L₂⁻¹ * L₂ := by rw [nonsing_inv_mul L₁ h₁, mul_one]
      _ = 1 := nonsing_inv_mul L₂ h₂
  simp only [symplecticDiag, fromBlocks_multiply, mul_zero, add_zero, zero_mul, zero_add]
  congr 1
  rw [hinv_prod, transpose_mul]

theorem symplecticDiag_inv {L : Matrix l l R} (hL : IsUnit L.det) :
    (symplecticDiag L)⁻¹ = symplecticDiag L⁻¹ := by
  have hLinv_det : IsUnit L⁻¹.det := isUnit_det_of_left_inverse (mul_nonsing_inv L hL)
  refine inv_eq_left_inv ?_
  rw [symplecticDiag_mul hLinv_det hL, nonsing_inv_mul L hL, symplecticDiag_one]

theorem transpose_symplecticDiag (L : Matrix l l R) :
    (symplecticDiag L)ᵀ = fromBlocks Lᵀ 0 0 L⁻¹ := by
  simp [symplecticDiag, fromBlocks_transpose]

/-- Every invertible `L` induces a symplectic dilation `symplecticDiag L ∈ symplecticGroup l R`. -/
theorem symplecticDiag_mem_symplecticGroup {L : Matrix l l R} (hL : IsUnit L.det) :
    symplecticDiag L ∈ symplecticGroup l R := by
  refine SymplecticGroup.fromBlocks_diagonal_mem ?_
  rw [← transpose_mul, nonsing_inv_mul L hL, transpose_one]

/-- Characterization of block-diagonal symplectic matrices: `fromBlocks A 0 0 D` is symplectic
iff `IsUnit A.det` and `D = A⁻¹ᵀ`. -/
theorem mem_symplecticGroup_fromBlocks_zero_offDiag_iff (A D : Matrix l l R) :
    fromBlocks A 0 0 D ∈ symplecticGroup l R ↔ IsUnit A.det ∧ D = A⁻¹ᵀ := by
  rw [SymplecticGroup.fromBlocks_mem_iff]
  simp only [mul_zero, transpose_zero, sub_zero]
  constructor
  · intro hAD
    have hDA : Dᵀ * A = 1 := by simpa [transpose_mul] using congrArg transpose hAD.2.2
    have huDet : IsUnit A.det := isUnit_det_of_left_inverse hDA
    refine ⟨huDet, ?_⟩
    have hD : Dᵀ = A⁻¹ := (inv_eq_left_inv hDA).symm
    simpa using congrArg transpose hD
  · rintro ⟨huDet, rfl⟩
    refine ⟨by simp, by simp, ?_⟩
    rw [← transpose_mul, nonsing_inv_mul A huDet, transpose_one]

/-- Conjugation of a lower symplectic shear by an orthogonal symplectic dilation:
`D_W L_Q D_{Wᵀ} = L_{W Q Wᵀ}` for `W ∈ orthogonalGroup l R`. -/
theorem symplecticDiag_mul_lowerSymplecticShear_mul_transpose
    {W : Matrix l l R} (hW : W ∈ orthogonalGroup l R) (Q : Matrix l l R) :
    symplecticDiag W * lowerSymplecticShear Q * symplecticDiag Wᵀ =
      lowerSymplecticShear (W * Q * Wᵀ) := by
  have hWWt : W * Wᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hW
  have hWtW : Wᵀ * W = 1 := (mem_orthogonalGroup_iff' _ _).mp hW
  have hWinv : W⁻¹ = Wᵀ := inv_eq_left_inv hWtW
  have hWtinv : Wᵀ⁻¹ = W := inv_eq_left_inv hWWt
  rw [symplecticDiag, symplecticDiag, hWinv, hWtinv, transpose_transpose,
    lowerSymplecticShear_def, lowerSymplecticShear_def]
  simp [fromBlocks_multiply, hWWt, Matrix.mul_assoc]

end SymplecticDiag

section SymplecticDiagReal

variable {l : Type*} [Fintype l] [DecidableEq l]

/-- Interaction of `stdSymplecticMatrix l` with real symplectic dilations:
`𝒥_l D_L = D_{L⁻ᵀ} 𝒥_l`. -/
theorem stdSymplecticMatrix_mul_symplecticDiag {L : Matrix l l ℝ} (hL : IsUnit L.det) :
    Metaplectic.stdSymplecticMatrix l * symplecticDiag L =
      symplecticDiag L⁻¹ᵀ * Metaplectic.stdSymplecticMatrix l := by
  have ht : L⁻¹ * L = 1 := nonsing_inv_mul L hL
  have hinv : L⁻¹ᵀ⁻¹ᵀ = L := by
    rw [inv_eq_left_inv (by rw [← transpose_mul, ht, transpose_one]), transpose_transpose]
  rw [Metaplectic.stdSymplecticMatrix_eq_fromBlocks, symplecticDiag, symplecticDiag, hinv]
  simp [fromBlocks_multiply]

end SymplecticDiagReal

section SymplecticUnitary

/-- Symplectic rotation matrix `R_U = fromBlocks (Re U) (Im U) (-Im U) (Re U)` associated with
a complex square matrix `U : Matrix l l ℂ`. -/
def symplecticUnitary {l : Type*} (U : Matrix l l ℂ) : Matrix (l ⊕ l) (l ⊕ l) ℝ :=
  fromBlocks (U.map Complex.re) (U.map Complex.im) (-(U.map Complex.im)) (U.map Complex.re)

theorem symplecticUnitary_def {l : Type*} (U : Matrix l l ℂ) :
    symplecticUnitary U =
      fromBlocks (U.map Complex.re) (U.map Complex.im) (-(U.map Complex.im)) (U.map Complex.re) :=
  rfl

@[simp, grind =]
theorem toBlocks₁₁_symplecticUnitary {l : Type*} (U : Matrix l l ℂ) :
    (symplecticUnitary U).toBlocks₁₁ = U.map Complex.re := rfl

@[simp, grind =]
theorem toBlocks₁₂_symplecticUnitary {l : Type*} (U : Matrix l l ℂ) :
    (symplecticUnitary U).toBlocks₁₂ = U.map Complex.im := rfl

@[simp, grind =]
theorem toBlocks₂₁_symplecticUnitary {l : Type*} (U : Matrix l l ℂ) :
    (symplecticUnitary U).toBlocks₂₁ = -(U.map Complex.im) := rfl

@[simp, grind =]
theorem toBlocks₂₂_symplecticUnitary {l : Type*} (U : Matrix l l ℂ) :
    (symplecticUnitary U).toBlocks₂₂ = U.map Complex.re := rfl

@[simp]
theorem symplecticUnitary_one {l : Type*} [DecidableEq l] :
    symplecticUnitary (1 : Matrix l l ℂ) = 1 := by
  have hre : (1 : Matrix l l ℂ).map Complex.re = (1 : Matrix l l ℝ) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have him : (1 : Matrix l l ℂ).map Complex.im = (0 : Matrix l l ℝ) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  simp [symplecticUnitary, hre, him, fromBlocks_one]

/-- The conjugate transpose `Uᴴ` maps under `symplecticUnitary` to the transpose `(R_U)ᵀ`. -/
theorem symplecticUnitary_conjTranspose {l : Type*} (U : Matrix l l ℂ) :
    symplecticUnitary Uᴴ = (symplecticUnitary U)ᵀ := by
  have hre : Uᴴ.map Complex.re = (U.map Complex.re)ᵀ := by ext i j; simp
  have him : Uᴴ.map Complex.im = -(U.map Complex.im)ᵀ := by ext i j; simp
  simp [symplecticUnitary, hre, him, fromBlocks_transpose]

/-- For a real orthogonal matrix `W`, `R_W = D_W`. -/
theorem symplecticUnitary_of_real {l : Type*} [Fintype l] [DecidableEq l]
    {W : Matrix l l ℝ} (hW : W ∈ orthogonalGroup l ℝ) :
    symplecticUnitary (W.map Complex.ofReal) = symplecticDiag W := by
  have hWtW : Wᵀ * W = 1 := (mem_orthogonalGroup_iff' _ _).mp hW
  have hWinv : W⁻¹ = Wᵀ := inv_eq_left_inv hWtW
  have hre : (W.map Complex.ofReal).map Complex.re = W := by ext i j; simp
  have him : (W.map Complex.ofReal).map Complex.im = 0 := by ext i j; simp
  simp [symplecticUnitary, symplecticDiag, hre, him, hWinv]

/-- Multiplication by `i • 1` corresponds under `symplecticUnitary` to `stdSymplecticMatrix l`. -/
theorem symplecticUnitary_I_smul_one {l : Type*} [DecidableEq l] :
    symplecticUnitary (Complex.I • (1 : Matrix l l ℂ)) = Metaplectic.stdSymplecticMatrix l := by
  have hre : (Complex.I • (1 : Matrix l l ℂ)).map Complex.re = (0 : Matrix l l ℝ) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have him : (Complex.I • (1 : Matrix l l ℂ)).map Complex.im = (1 : Matrix l l ℝ) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [symplecticUnitary, hre, him, Metaplectic.stdSymplecticMatrix_eq_fromBlocks]

/-- Multiplicativity `R_{U₁ U₂} = R_{U₁} R_{U₂}`. -/
theorem symplecticUnitary_mul {l : Type*} [Fintype l] (U₁ U₂ : Matrix l l ℂ) :
    symplecticUnitary (U₁ * U₂) = symplecticUnitary U₁ * symplecticUnitary U₂ := by
  have hre : (U₁ * U₂).map Complex.re =
      U₁.map Complex.re * U₂.map Complex.re - U₁.map Complex.im * U₂.map Complex.im := by
    ext i j
    simp [Matrix.mul_apply, Complex.mul_re, Finset.sum_sub_distrib]
  have him : (U₁ * U₂).map Complex.im =
      U₁.map Complex.re * U₂.map Complex.im + U₁.map Complex.im * U₂.map Complex.re := by
    ext i j
    simp [Matrix.mul_apply, Complex.mul_im, Finset.sum_add_distrib]
  simp only [symplecticUnitary, fromBlocks_multiply, hre, him]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [sub_eq_add_neg, add_comm]

section Fintype

variable {l : Type*} [Fintype l] [DecidableEq l]

/-- A complex matrix `U` is unitary if and only if `symplecticUnitary U` is symplectic. -/
theorem symplecticUnitary_mem_symplecticGroup_iff (U : Matrix l l ℂ) :
    symplecticUnitary U ∈ symplecticGroup l ℝ ↔ U ∈ unitaryGroup l ℂ := by
  rw [symplecticUnitary_def, SymplecticGroup.fromBlocks_mem_iff, mem_unitaryGroup_iff',
    star_eq_conjTranspose]
  have hre : (Uᴴ * U).map Complex.re =
      (U.map Complex.re)ᵀ * U.map Complex.re + (U.map Complex.im)ᵀ * U.map Complex.im := by
    ext i j
    simp [Matrix.mul_apply, Complex.mul_re, sub_eq_add_neg, Finset.sum_add_distrib]
  have him : (Uᴴ * U).map Complex.im =
      (U.map Complex.re)ᵀ * U.map Complex.im - (U.map Complex.im)ᵀ * U.map Complex.re := by
    ext i j
    simp [Matrix.mul_apply, Complex.mul_im, sub_eq_add_neg, Finset.sum_add_distrib,
      add_comm, mul_comm]
  constructor
  · rintro ⟨h1, _, h3⟩
    have hre1 : (Uᴴ * U).map Complex.re = (1 : Matrix l l ℝ) := by
      rw [hre]; simpa [sub_eq_add_neg, add_comm] using h3
    have him0 : (Uᴴ * U).map Complex.im = (0 : Matrix l l ℝ) := by
      rw [him, sub_eq_zero]
      have h1' :
          (U.map Complex.im)ᵀ * U.map Complex.re = (U.map Complex.re)ᵀ * U.map Complex.im := by
        simpa using congrArg transpose h1
      exact h1'.symm
    ext i j
    apply Complex.ext
    · have h1ij := congrFun (congrFun hre1 i) j
      by_cases hij : i = j
      · subst hij; simpa using h1ij
      · simpa [hij] using h1ij
    · have h0ij := congrFun (congrFun him0 i) j
      by_cases hij : i = j
      · subst hij; simpa using h0ij
      · simpa [hij] using h0ij
  · intro hU
    have hre1 : (U.map Complex.re)ᵀ * U.map Complex.re + (U.map Complex.im)ᵀ * U.map Complex.im =
        (1 : Matrix l l ℝ) := by
      rw [← hre, hU]
      ext i j; by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have him0 : (U.map Complex.re)ᵀ * U.map Complex.im - (U.map Complex.im)ᵀ * U.map Complex.re =
        (0 : Matrix l l ℝ) := by
      rw [← him, hU]
      ext i j; by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have hcomm : (U.map Complex.re)ᵀ * U.map Complex.im = (U.map Complex.im)ᵀ * U.map Complex.re :=
      sub_eq_zero.mp him0
    refine ⟨?_, ?_, ?_⟩
    · simpa [transpose_mul] using congrArg transpose hcomm.symm
    · simpa [transpose_mul] using congrArg transpose hcomm
    · simpa [sub_eq_add_neg, add_comm] using hre1

/-- Every unitary matrix `U ∈ unitaryGroup l ℂ` maps into `symplecticGroup l ℝ`. -/
theorem symplecticUnitary_mem_symplecticGroup {U : Matrix l l ℂ} (hU : U ∈ unitaryGroup l ℂ) :
    symplecticUnitary U ∈ symplecticGroup l ℝ :=
  (symplecticUnitary_mem_symplecticGroup_iff U).mpr hU

/-- Every unitary matrix `U ∈ unitaryGroup l ℂ` maps into `orthogonalGroup (l ⊕ l) ℝ`. -/
theorem symplecticUnitary_mem_orthogonalGroup {U : Matrix l l ℂ} (hU : U ∈ unitaryGroup l ℂ) :
    symplecticUnitary U ∈ orthogonalGroup (l ⊕ l) ℝ := by
  rw [mem_orthogonalGroup_iff', ← symplecticUnitary_conjTranspose, ← symplecticUnitary_mul,
    ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hU, symplecticUnitary_one]

end Fintype

end SymplecticUnitary

/-! ### 2. Four-Factor Decomposition of Free Symplectic Matrices -/

section FreeSymplectic

variable {l R : Type*} [Fintype l] [DecidableEq l] [CommRing R]

/-- Block representation `fromBlocks P 1 (-1) 0 = (-J_l) L_P`. -/
theorem fromBlocks_eq_stdSymplecticMatrix_mul_lowerSymplecticShear (P : Matrix l l R) :
    fromBlocks P 1 (-1) 0 = (-Matrix.J l R) * lowerSymplecticShear P := by
  rw [Matrix.J, fromBlocks_neg, neg_zero, neg_neg, lowerSymplecticShear_def]
  simp [fromBlocks_multiply]

/-- **Four-factor decomposition of free symplectic matrices**: if `M ∈ symplecticGroup l R` has
invertible upper-right block `M.toBlocks₁₂`, then `M.toBlocks₂₂ * M.toBlocks₁₂⁻¹` and
`M.toBlocks₁₂⁻¹ * M.toBlocks₁₁` are symmetric and
`M = L_{M₂₂ M₁₂⁻¹} D_{M₁₂} (-J_l) L_{M₁₂⁻¹ M₁₁}`. -/
theorem free_symplectic_factorization {M : Matrix (l ⊕ l) (l ⊕ l) R}
    (hM : M ∈ symplecticGroup l R) (hB : IsUnit M.toBlocks₁₂.det) :
    (M.toBlocks₂₂ * M.toBlocks₁₂⁻¹).IsSymm ∧
      (M.toBlocks₁₂⁻¹ * M.toBlocks₁₁).IsSymm ∧
      M = lowerSymplecticShear (M.toBlocks₂₂ * M.toBlocks₁₂⁻¹) *
        symplecticDiag M.toBlocks₁₂ * (-Matrix.J l R) *
        lowerSymplecticShear (M.toBlocks₁₂⁻¹ * M.toBlocks₁₁) := by
  set A := M.toBlocks₁₁
  set B := M.toBlocks₁₂
  set C := M.toBlocks₂₁
  set D := M.toBlocks₂₂
  let Jneg : Matrix (l ⊕ l) (l ⊕ l) R := -Matrix.J l R
  have hJneg_blocks : Jneg = fromBlocks 0 1 (-1) 0 := by
    simp [Jneg, Matrix.J, fromBlocks_neg]
  have hJneg_mem : Jneg ∈ symplecticGroup l R :=
    SymplecticGroup.neg_mem (SymplecticGroup.J_mem l R)
  let N : Matrix (l ⊕ l) (l ⊕ l) R := M * Jneg
  have hN_mem : N ∈ symplecticGroup l R := Submonoid.mul_mem _ hM hJneg_mem
  have hN_eq : N = fromBlocks (-B) A (-D) C := by
    dsimp only [N]
    conv_lhs => rw [← M.fromBlocks_toBlocks]
    rw [hJneg_blocks]
    simp [A, B, C, D, fromBlocks_multiply]
  have hN11 : N.toBlocks₁₁ = -B := by rw [hN_eq]; rfl
  have hN12 : N.toBlocks₁₂ = A := by rw [hN_eq]; rfl
  have hN21 : N.toBlocks₂₁ = -D := by rw [hN_eq]; rfl
  have hN22 : N.toBlocks₂₂ = C := by rw [hN_eq]; rfl
  have hright : N.toBlocks₁₁ * (-B⁻¹) = 1 := by
    rw [hN11, neg_mul_neg, mul_nonsing_inv B hB]
  obtain ⟨hSymm1, hSymm2, hC_eq⟩ :=
    SymplecticGroup.symm_and_toBlocks₂₂_of_mem_symplecticGroup hN_mem hright
  rw [hN21, neg_mul_neg] at hSymm1
  rw [hN12, neg_mul] at hSymm2
  have hSymm2' : (B⁻¹ * A).IsSymm := by simpa using hSymm2.neg
  rw [hN22, hN21, hN11, hN12, neg_mul_neg, neg_mul, transpose_neg] at hC_eq
  have hC_simp : C = D * B⁻¹ * A - B⁻¹ᵀ := by
    have h1 : D * B⁻¹ * (-B) * -(B⁻¹ * A) = D * B⁻¹ * A := by
      calc D * B⁻¹ * (-B) * -(B⁻¹ * A)
          = D * (B⁻¹ * B) * (B⁻¹ * A) := by simp [Matrix.mul_assoc]
        _ = D * (B⁻¹ * A) := by rw [nonsing_inv_mul B hB, mul_one]
        _ = D * B⁻¹ * A := by simp only [Matrix.mul_assoc]
    rw [h1, ← sub_eq_add_neg] at hC_eq
    exact hC_eq
  refine ⟨hSymm1, hSymm2', ?_⟩
  change M = lowerSymplecticShear (D * B⁻¹) * symplecticDiag B * Jneg *
    lowerSymplecticShear (B⁻¹ * A)
  rw [lowerSymplecticShear_def, symplecticDiag_def, hJneg_blocks, lowerSymplecticShear_def]
  simp only [fromBlocks_multiply, mul_zero, add_zero, zero_mul, zero_add, mul_one, one_mul,
    mul_neg, neg_zero]
  have h_b11 : B * (B⁻¹ * A) = A := by
    rw [← Matrix.mul_assoc, mul_nonsing_inv B hB, one_mul]
  have h_b21 : -B⁻¹ᵀ + D * B⁻¹ * B * (B⁻¹ * A) = C := by
    rw [Matrix.mul_assoc (D * B⁻¹) B (B⁻¹ * A), h_b11, add_comm, ← sub_eq_add_neg, hC_simp]
  have h_b22 : D * B⁻¹ * B = D := by
    rw [Matrix.mul_assoc, nonsing_inv_mul B hB, mul_one]
  rw [h_b11, h_b21, h_b22]
  exact M.fromBlocks_toBlocks.symm

end FreeSymplectic

/-! ### 3. Real Orthogonal Singular Value Decomposition of Unitary Matrices -/

section UnitaryRealSVD

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma unitary_real_imag_relations {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    let A := U.map Complex.re
    let B := U.map Complex.im
    Aᵀ * A + Bᵀ * B = 1 ∧ Aᵀ * B = Bᵀ * A ∧ A * Aᵀ + B * Bᵀ = 1 ∧ A * Bᵀ = B * Aᵀ := by
  intro A B
  have h1 : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have h2 : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  have hre1 : (Uᴴ * U).map Complex.re = Aᵀ * A + Bᵀ * B := by
    ext i j; simp [A, B, Matrix.mul_apply, Complex.mul_re, sub_eq_add_neg, Finset.sum_add_distrib]
  have him1 : (Uᴴ * U).map Complex.im = Aᵀ * B - Bᵀ * A := by
    ext i j
    simp [A, B, Matrix.mul_apply, Complex.mul_im, sub_eq_add_neg, Finset.sum_add_distrib,
      add_comm, mul_comm]
  have hre2 : (U * Uᴴ).map Complex.re = A * Aᵀ + B * Bᵀ := by
    ext i j; simp [A, B, Matrix.mul_apply, Complex.mul_re, sub_eq_add_neg, Finset.sum_add_distrib]
  have him2 : (U * Uᴴ).map Complex.im = B * Aᵀ - A * Bᵀ := by
    ext i j
    simp [A, B, Matrix.mul_apply, Complex.mul_im, sub_eq_add_neg, Finset.sum_add_distrib,
      add_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1r := congrArg (fun M : Matrix ι ι ℂ ↦ M.map Complex.re) h1
    rw [hre1] at h1r
    refine h1r.trans ?_
    ext i j; simp [Matrix.one_apply, apply_ite Complex.re]
  · refine sub_eq_zero.mp ?_
    have h1i := congrArg (fun M : Matrix ι ι ℂ ↦ M.map Complex.im) h1
    rw [him1] at h1i
    refine h1i.trans ?_
    ext i j; simp [Matrix.one_apply, apply_ite Complex.im]
  · have h2r := congrArg (fun M : Matrix ι ι ℂ ↦ M.map Complex.re) h2
    rw [hre2] at h2r
    refine h2r.trans ?_
    ext i j; simp [Matrix.one_apply, apply_ite Complex.re]
  · refine (sub_eq_zero.mp ?_).symm
    have h2i := congrArg (fun M : Matrix ι ι ℂ ↦ M.map Complex.im) h2
    rw [him2] at h2i
    refine h2i.trans ?_
    ext i j; simp [Matrix.one_apply, apply_ite Complex.im]

/-- **Führ–Rzeszotnik real orthogonal SVD of complex unitary matrices**: every unitary matrix
`U ∈ unitaryGroup ι ℂ` factors as `W * diagonal d * Vᵀ` with `W, V ∈ orthogonalGroup ι ℝ` and
`‖d i‖ = 1` for all `i : ι`. -/
theorem exists_orthogonalGroup_mul_diagonal_mul_transpose_of_mem_unitaryGroup
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    ∃ (W V : Matrix ι ι ℝ) (d : ι → ℂ),
      W ∈ orthogonalGroup ι ℝ ∧ V ∈ orthogonalGroup ι ℝ ∧ (∀ i, ‖d i‖ = 1) ∧
        U = W.map Complex.ofReal * diagonal d * (V.map Complex.ofReal)ᵀ := by
  let A : Matrix ι ι ℝ := U.map Complex.re
  let B : Matrix ι ι ℝ := U.map Complex.im
  obtain ⟨hAtA_BtB, hAtB_symm, _, hABt_symm⟩ := unitary_real_imag_relations hU
  let S₁ : Matrix ι ι ℝ := Aᵀ * A
  let S₂ : Matrix ι ι ℝ := Aᵀ * B
  have hS₁ : S₁.IsSymm := by simp [S₁, IsSymm, transpose_mul]
  have hS₂ : S₂.IsSymm := by simpa [S₂, IsSymm, transpose_mul] using hAtB_symm.symm
  have hBtB_eq : Bᵀ * B = 1 - S₁ := eq_sub_of_add_eq' hAtA_BtB
  have hS₁S₂_sq : S₁ * (1 - S₁) = S₂ * S₂ := by
    calc S₁ * (1 - S₁) = Aᵀ * A * (Bᵀ * B) := by rw [hBtB_eq]
      _ = Aᵀ * (A * Bᵀ) * B := by simp only [Matrix.mul_assoc]
      _ = Aᵀ * (B * Aᵀ) * B := by rw [hABt_symm]
      _ = S₂ * S₂ := by simp only [S₂, Matrix.mul_assoc]
  have hcomm : Commute S₁ S₂ := by
    rw [commute_iff_eq]
    calc S₁ * S₂ = (1 - Bᵀ * B) * (Aᵀ * B) := by
          rw [show S₁ = 1 - Bᵀ * B from eq_sub_of_add_eq hAtA_BtB]
      _ = Aᵀ * B - Bᵀ * (B * Aᵀ) * B := by
          rw [sub_mul, one_mul]; simp only [Matrix.mul_assoc]
      _ = Aᵀ * B - Bᵀ * (A * Bᵀ) * B := by rw [hABt_symm]
      _ = (Aᵀ * B) * (1 - Bᵀ * B) := by
          rw [mul_sub, mul_one, ← Matrix.mul_assoc Bᵀ A Bᵀ, ← hAtB_symm, Matrix.mul_assoc]
      _ = S₂ * S₁ := by
          rw [show S₁ = 1 - Bᵀ * B from eq_sub_of_add_eq hAtA_BtB]
  let ℱ : Set (Matrix ι ι ℝ) := {S₁, S₂}
  have hℱ_symm : ∀ M ∈ ℱ, M.IsSymm := by
    rintro M (rfl | rfl)
    · exact hS₁
    · exact hS₂
  have hℱ_comm : ℱ.Pairwise Commute := by
    rintro M₁ (rfl | rfl) M₂ (rfl | rfl) hne
    · exact absurd rfl hne
    · exact hcomm
    · exact hcomm.symm
    · exact absurd rfl hne
  obtain ⟨V, hV, hdiag⟩ :=
    exists_mem_orthogonalGroup_forall_diagonal_of_isSymm_commute hℱ_symm hℱ_comm
  obtain ⟨α, hα⟩ := hdiag S₁ (by simp [ℱ])
  obtain ⟨β, hβ⟩ := hdiag S₂ (by simp [ℱ])
  have hVVt : V * Vᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hV
  have hVtV : Vᵀ * V = 1 := (mem_orthogonalGroup_iff' _ _).mp hV
  let A' : Matrix ι ι ℝ := A * V
  let B' : Matrix ι ι ℝ := B * V
  have hA'tA' : A'ᵀ * A' = diagonal α := by
    calc A'ᵀ * A' = Vᵀ * S₁ * V := by simp [A', S₁, transpose_mul, Matrix.mul_assoc]
      _ = diagonal α := hα
  have hA'tB' : A'ᵀ * B' = diagonal β := by
    calc A'ᵀ * B' = Vᵀ * S₂ * V := by simp [A', B', S₂, transpose_mul, Matrix.mul_assoc]
      _ = diagonal β := hβ
  have hB'tA' : B'ᵀ * A' = diagonal β := by
    calc B'ᵀ * A' = (A'ᵀ * B')ᵀ := by simp [transpose_mul]
      _ = diagonal β := by rw [hA'tB', diagonal_transpose]
  have hB'tB' : B'ᵀ * B' = diagonal (fun j ↦ 1 - α j) := by
    calc B'ᵀ * B' = Vᵀ * (Bᵀ * B) * V := by simp [B', transpose_mul, Matrix.mul_assoc]
      _ = Vᵀ * (1 - S₁) * V := by rw [hBtB_eq]
      _ = Vᵀ * V - Vᵀ * S₁ * V := by rw [mul_sub, sub_mul, mul_one]
      _ = 1 - diagonal α := by rw [hVtV, hα]
      _ = diagonal (fun j ↦ 1 - α j) := by
          ext i j; by_cases hij : i = j <;> simp [hij]
  have hrel : ∀ j : ι, α j * (1 - α j) = β j ^ 2 := by
    intro j
    have hprod : diagonal α * diagonal (fun k ↦ 1 - α k) = diagonal β * diagonal β := by
      calc diagonal α * diagonal (fun k ↦ 1 - α k)
          = (Vᵀ * S₁ * V) * (Vᵀ * (1 - S₁) * V) := by
            rw [← hα, ← hB'tB', ← hBtB_eq]
            simp [B', transpose_mul, Matrix.mul_assoc]
        _ = Vᵀ * (S₁ * (V * Vᵀ) * (1 - S₁)) * V := by simp only [Matrix.mul_assoc]
        _ = Vᵀ * (S₂ * S₂) * V := by rw [hVVt, mul_one, hS₁S₂_sq]
        _ = Vᵀ * (S₂ * (V * Vᵀ) * S₂) * V := by rw [hVVt, mul_one]
        _ = (Vᵀ * S₂ * V) * (Vᵀ * S₂ * V) := by simp only [Matrix.mul_assoc]
        _ = diagonal β * diagonal β := by rw [hβ]
    have hj := congrFun (congrFun hprod j) j
    simpa [sq] using hj
  have hα_nonneg : ∀ j : ι, 0 ≤ α j := fun j ↦ by
    have hj := congrFun (congrFun hA'tA' j) j
    simp only [Matrix.mul_apply, transpose_apply, diagonal_apply_eq] at hj
    rw [← hj]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have h1α_nonneg : ∀ j : ι, 0 ≤ 1 - α j := fun j ↦ by
    have hj := congrFun (congrFun hB'tB' j) j
    simp only [Matrix.mul_apply, transpose_apply, diagonal_apply_eq] at hj
    rw [← hj]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  let dr : ι → ℝ := fun j ↦ Real.sqrt (α j)
  let di : ι → ℝ := fun j ↦ if 0 < α j then β j / Real.sqrt (α j) else 1
  let d : ι → ℂ := fun j ↦ (dr j : ℂ) + Complex.I * (di j : ℂ)
  let W : Matrix ι ι ℝ := Matrix.of fun i j ↦
    if 0 < α j then (Real.sqrt (α j))⁻¹ * A' i j else B' i j
  have hd_norm : ∀ j : ι, ‖d j‖ = 1 := by
    intro j
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, Complex.sq_norm, Complex.normSq_apply]
    simp only [d, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, one_mul, add_zero,
      zero_add]
    by_cases hpos : 0 < α j
    · simp only [dr, di, hpos, ↓reduceIte]
      have hsq : Real.sqrt (α j) * Real.sqrt (α j) = α j := Real.mul_self_sqrt (hα_nonneg j)
      have hα0 : α j ≠ 0 := hpos.ne'
      calc Real.sqrt (α j) * Real.sqrt (α j) +
              (β j / Real.sqrt (α j)) * (β j / Real.sqrt (α j))
          = α j + β j ^ 2 / α j := by
            rw [hsq, div_mul_div_comm, hsq, sq]
        _ = α j + (1 - α j) := by
            rw [← hrel j, mul_div_cancel_left₀ _ hα0]
        _ = 1 := add_sub_cancel _ _
    · have hα0 : α j = 0 := le_antisymm (not_lt.mp hpos) (hα_nonneg j)
      simp [dr, di, hα0]
  have hW_dr : W * diagonal dr = A' := by
    ext i j
    simp only [Matrix.mul_diagonal, W, of_apply, dr]
    by_cases hpos : 0 < α j
    · simp only [hpos, ↓reduceIte]
      have hs0 : Real.sqrt (α j) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      calc (Real.sqrt (α j))⁻¹ * A' i j * Real.sqrt (α j)
          = ((Real.sqrt (α j))⁻¹ * Real.sqrt (α j)) * A' i j := by ring
        _ = A' i j := by rw [inv_mul_cancel₀ hs0, one_mul]
    · have hα0 : α j = 0 := le_antisymm (not_lt.mp hpos) (hα_nonneg j)
      have hsum0 : ∑ k : ι, A' k j * A' k j = 0 := by
        have hj := congrFun (congrFun hA'tA' j) j
        simpa [Matrix.mul_apply, hα0] using hj
      have hA'ij : A' i j = 0 := by
        have hsq0 : A' i j * A' i j = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ mul_self_nonneg _)).mp hsum0 i
            (Finset.mem_univ i)
        exact mul_self_eq_zero.mp hsq0
      simp [hα0, hA'ij]
  have hW_di : W * diagonal di = B' := by
    ext i j
    simp only [Matrix.mul_diagonal, W, of_apply, di]
    by_cases hpos : 0 < α j
    · simp only [hpos, ↓reduceIte]
      have hα0 : α j ≠ 0 := hpos.ne'
      have hsq : Real.sqrt (α j) * Real.sqrt (α j) = α j := Real.mul_self_sqrt (hα_nonneg j)
      have hdiff_sum :
          ∑ k : ι, (B' k j - (β j / α j) * A' k j) ^ 2 = 0 := by
        have hAA : ∑ k : ι, A' k j * A' k j = α j := by
          have hj := congrFun (congrFun hA'tA' j) j
          simpa [Matrix.mul_apply] using hj
        have hAB : ∑ k : ι, A' k j * B' k j = β j := by
          have hj := congrFun (congrFun hA'tB' j) j
          simpa [Matrix.mul_apply] using hj
        have hBB : ∑ k : ι, B' k j * B' k j = 1 - α j := by
          have hj := congrFun (congrFun hB'tB' j) j
          simpa [Matrix.mul_apply] using hj
        have hexp :
            ∑ k : ι, (B' k j - (β j / α j) * A' k j) ^ 2 =
              (∑ k : ι, B' k j * B' k j) - 2 * (β j / α j) * (∑ k : ι, A' k j * B' k j) +
                (β j / α j) ^ 2 * (∑ k : ι, A' k j * A' k j) := by
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        rw [hexp, hBB, hAB, hAA]
        have hrelj := hrel j
        field_simp [hα0]
        linarith
      have hterm0 : (B' i j - (β j / α j) * A' i j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _)).mp hdiff_sum i
          (Finset.mem_univ i)
      have hBij : B' i j = (β j / α j) * A' i j := sub_eq_zero.mp (sq_eq_zero_iff.mp hterm0)
      calc (Real.sqrt (α j))⁻¹ * A' i j * (β j / Real.sqrt (α j))
          = ((Real.sqrt (α j))⁻¹ * (Real.sqrt (α j))⁻¹) * β j * A' i j := by
            rw [div_eq_mul_inv]; ring
        _ = (α j)⁻¹ * β j * A' i j := by rw [← mul_inv, hsq]
        _ = (β j / α j) * A' i j := by rw [div_eq_mul_inv]; ring
        _ = B' i j := hBij.symm
    · simp [hpos]
  have hW_orth : W ∈ orthogonalGroup ι ℝ := by
    rw [mem_orthogonalGroup_iff']
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hAA : ∑ i : ι, A' i j * A' i k = if j = k then α j else 0 := by
      have hjk := congrFun (congrFun hA'tA' j) k
      simpa [Matrix.mul_apply, diagonal_apply] using hjk
    have hAB : ∑ i : ι, A' i j * B' i k = if j = k then β j else 0 := by
      have hjk := congrFun (congrFun hA'tB' j) k
      simpa [Matrix.mul_apply, diagonal_apply] using hjk
    have hBA : ∑ i : ι, B' i j * A' i k = if j = k then β j else 0 := by
      have hjk := congrFun (congrFun hB'tA' j) k
      simpa [Matrix.mul_apply, diagonal_apply] using hjk
    have hBB : ∑ i : ι, B' i j * B' i k = if j = k then 1 - α j else 0 := by
      have hjk := congrFun (congrFun hB'tB' j) k
      simpa [Matrix.mul_apply, diagonal_apply] using hjk
    by_cases hjk : j = k
    · subst hjk
      simp only [transpose_apply, W, of_apply, ↓reduceIte]
      by_cases hpos : 0 < α j
      · simp only [hpos, ↓reduceIte]
        have hsq : Real.sqrt (α j) * Real.sqrt (α j) = α j := Real.mul_self_sqrt (hα_nonneg j)
        have hsum :
            ∑ i : ι, ((Real.sqrt (α j))⁻¹ * A' i j) * ((Real.sqrt (α j))⁻¹ * A' i j) =
              (α j)⁻¹ * ∑ i : ι, A' i j * A' i j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hinv : (Real.sqrt (α j))⁻¹ * (Real.sqrt (α j))⁻¹ = (α j)⁻¹ := by
            rw [← mul_inv, hsq]
          calc ((Real.sqrt (α j))⁻¹ * A' i j) * ((Real.sqrt (α j))⁻¹ * A' i j)
              = ((Real.sqrt (α j))⁻¹ * (Real.sqrt (α j))⁻¹) * (A' i j * A' i j) := by ring
            _ = (α j)⁻¹ * (A' i j * A' i j) := by rw [hinv]
        rw [hsum, hAA]
        simp [hpos.ne']
      · have hα0 : α j = 0 := le_antisymm (not_lt.mp hpos) (hα_nonneg j)
        simp only [hpos, ↓reduceIte]
        rw [hBB]
        simp [hα0]
    · simp only [transpose_apply, W, of_apply, hjk, ↓reduceIte]
      by_cases hj : 0 < α j <;> by_cases hk : 0 < α k
      · simp only [hj, hk, ↓reduceIte]
        have hsum :
            ∑ i : ι, ((Real.sqrt (α j))⁻¹ * A' i j) * ((Real.sqrt (α k))⁻¹ * A' i k) =
              ((Real.sqrt (α j))⁻¹ * (Real.sqrt (α k))⁻¹) * ∑ i : ι, A' i j * A' i k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsum, hAA]; simp [hjk]
      · simp only [hj, hk, ↓reduceIte]
        have hsum :
            ∑ i : ι, ((Real.sqrt (α j))⁻¹ * A' i j) * B' i k =
              (Real.sqrt (α j))⁻¹ * ∑ i : ι, A' i j * B' i k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsum, hAB]; simp [hjk]
      · simp only [hj, hk, ↓reduceIte]
        have hsum :
            ∑ i : ι, B' i j * ((Real.sqrt (α k))⁻¹ * A' i k) =
              (Real.sqrt (α k))⁻¹ * ∑ i : ι, B' i j * A' i k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsum, hBA]; simp [hjk]
      · simp only [hj, hk, ↓reduceIte]
        rw [hBB]; simp [hjk]
  refine ⟨W, V, d, hW_orth, hV, hd_norm, ?_⟩
  have hUV : U * V.map Complex.ofReal = W.map Complex.ofReal * diagonal d := by
    ext i j
    have hre_lhs : (U * V.map Complex.ofReal) i j =
        Complex.ofReal (A' i j) + Complex.I * Complex.ofReal (B' i j) := by
      simp only [A', B', A, B, Matrix.mul_apply, Matrix.map_apply]
      apply Complex.ext
      · simp [Complex.mul_re]
      · simp [Complex.mul_im]
    rw [hre_lhs, ← hW_dr, ← hW_di]
    simp only [Matrix.mul_diagonal, Matrix.map_apply, d, mul_add]
    push_cast
    ring
  have hV_prod : V.map Complex.ofReal * (V.map Complex.ofReal)ᵀ = 1 := by
    ext i j
    have hVij := congrFun (congrFun hVVt i) j
    by_cases hij : i = j
    · subst hij
      simpa [Matrix.mul_apply, Complex.ofReal_sum] using congrArg Complex.ofReal hVij
    · simpa [hij, Matrix.mul_apply, Complex.ofReal_sum] using congrArg Complex.ofReal hVij
  calc U = U * (V.map Complex.ofReal * (V.map Complex.ofReal)ᵀ) := by rw [hV_prod, mul_one]
    _ = (U * V.map Complex.ofReal) * (V.map Complex.ofReal)ᵀ := by rw [Matrix.mul_assoc]
    _ = W.map Complex.ofReal * diagonal d * (V.map Complex.ofReal)ᵀ := by rw [hUV]

end UnitaryRealSVD

end Matrix

/-! ### 4. Unique Positive-Definite Pre-Iwasawa Factorization -/

namespace Metaplectic

section PreIwasawa

variable {ι : Type*} [Fintype ι]

private lemma posDef_eq_of_sq_eq {L₁ L₂ : Matrix ι ι ℝ} (h₁ : L₁.PosDef) (h₂ : L₂.PosDef)
    (hsq : L₁ * L₁ = L₂ * L₂) : L₁ = L₂ := by
  classical
  let D : Matrix ι ι ℝ := L₁ - L₂
  have hD_symm : D.IsSymm := h₁.1.sub h₂.1
  have hD_herm : D.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hD_symm
  have hanti : D * L₁ + L₂ * D = 0 := by
    calc D * L₁ + L₂ * D = (L₁ * L₁ - L₂ * L₁) + (L₂ * L₁ - L₂ * L₂) := by
          simp [D, sub_mul, mul_sub]
      _ = L₁ * L₁ - L₂ * L₂ := by abel
      _ = 0 := sub_eq_zero.mpr hsq
  suffices hD0 : D = 0 from sub_eq_zero.mp hD0
  rw [← hD_herm.eigenvalues_eq_zero_iff]
  ext i
  let v : ι → ℝ := (hD_herm.eigenvectorBasis i).ofLp
  have hv_ne : v ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.mpr (hD_herm.eigenvectorBasis.orthonormal.ne_zero i)
  have hv_eig : D *ᵥ v = hD_herm.eigenvalues i • v := hD_herm.mulVec_eigenvectorBasis i
  have hquad : v ⬝ᵥ ((D * L₁ + L₂ * D) *ᵥ v) =
      hD_herm.eigenvalues i * (v ⬝ᵥ (L₁ *ᵥ v) + v ⬝ᵥ (L₂ *ᵥ v)) := by
    rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hv_eig, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    have hDv : v ⬝ᵥ (D *ᵥ (L₁ *ᵥ v)) = hD_herm.eigenvalues i * (v ⬝ᵥ (L₁ *ᵥ v)) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hD_symm.eq, hv_eig,
        smul_dotProduct, smul_eq_mul]
    rw [hDv]
    ring
  rw [hanti, Matrix.zero_mulVec, dotProduct_zero] at hquad
  have hpos_sum : 0 < v ⬝ᵥ (L₁ *ᵥ v) + v ⬝ᵥ (L₂ *ᵥ v) := by
    have hp1 : 0 < v ⬝ᵥ (L₁ *ᵥ v) := by simpa using h₁.dotProduct_mulVec_pos hv_ne
    have hp2 : 0 < v ⬝ᵥ (L₂ *ᵥ v) := by simpa using h₂.dotProduct_mulVec_pos hv_ne
    exact add_pos hp1 hp2
  exact (mul_eq_zero.mp hquad.symm).resolve_right hpos_sum.ne'

private lemma exists_posDef_sqrt_of_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∃ L : Matrix ι ι ℝ, L.PosDef ∧ L * L = M := by
  classical
  have hM_herm : M.IsHermitian := hM.1
  let W_M : Matrix ι ι ℝ := hM_herm.eigenvectorUnitary
  let μ : ι → ℝ := hM_herm.eigenvalues
  have hμ_pos : ∀ i, 0 < μ i := fun i ↦ hM.eigenvalues_pos i
  have hW_orth : W_M ∈ Matrix.orthogonalGroup ι ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    have hu := Unitary.coe_star_mul_self hM_herm.eigenvectorUnitary
    simpa [W_M, Matrix.star_eq_conjTranspose] using hu
  have hWt_mul_W : W_Mᵀ * W_M = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hW_orth
  have hM_spec : M = W_M * Matrix.diagonal μ * W_Mᵀ := by
    have hs := hM_herm.spectral_theorem
    simpa [W_M, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hs
  let L : Matrix ι ι ℝ := W_M * Matrix.diagonal (fun i ↦ Real.sqrt (μ i)) * W_Mᵀ
  have hL_symm : L.IsSymm := by
    simp [L, Matrix.IsSymm, Matrix.transpose_mul, Matrix.mul_assoc]
  have hL_posDef : L.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hL_symm) fun x hx ↦ ?_
    let y : ι → ℝ := W_Mᵀ *ᵥ x
    have hy_ne : y ≠ 0 := by
      intro hy0
      have hx0 : x = 0 := by
        calc x = (W_M * W_Mᵀ) *ᵥ x := by
              rw [(Matrix.mem_orthogonalGroup_iff _ _).mp hW_orth, Matrix.one_mulVec]
          _ = W_M *ᵥ y := by rw [← Matrix.mulVec_mulVec]
          _ = 0 := by rw [hy0, Matrix.mulVec_zero]
      exact hx hx0
    have hq : x ⬝ᵥ (L *ᵥ x) = ∑ i : ι, Real.sqrt (μ i) * (y i * y i) := by
      have h1 : L *ᵥ x = W_M *ᵥ (Matrix.diagonal (fun i ↦ Real.sqrt (μ i)) *ᵥ y) := by
        dsimp only [L, y]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose W_M x]
      simp only [y, dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [star_trivial, hq]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy_ne
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · exact mul_nonneg (Real.sqrt_nonneg _) (mul_self_nonneg _)
    · exact mul_pos (Real.sqrt_pos.mpr (hμ_pos i₀)) (mul_self_pos.mpr hi₀)
  refine ⟨L, hL_posDef, ?_⟩
  have hdiag_sq :
      Matrix.diagonal (fun i ↦ Real.sqrt (μ i)) *
        Matrix.diagonal (fun i ↦ Real.sqrt (μ i)) = Matrix.diagonal μ := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Real.mul_self_sqrt (hμ_pos i).le]
    · simp [hij]
  calc L * L = W_M * (Matrix.diagonal (fun i ↦ Real.sqrt (μ i)) * (W_Mᵀ * W_M) *
          Matrix.diagonal (fun i ↦ Real.sqrt (μ i))) * W_Mᵀ := by
        simp only [L, Matrix.mul_assoc]
    _ = W_M * (Matrix.diagonal (fun i ↦ Real.sqrt (μ i)) *
          Matrix.diagonal (fun i ↦ Real.sqrt (μ i))) * W_Mᵀ := by rw [hWt_mul_W, mul_one]
    _ = W_M * Matrix.diagonal μ * W_Mᵀ := by rw [hdiag_sq]
    _ = M := hM_spec.symm

private lemma symplectic_right_block_relations [DecidableEq ι] {A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    (hA : A ∈ Matrix.symplecticGroup ι ℝ) :
    let A₁₁ := A.toBlocks₁₁
    let A₁₂ := A.toBlocks₁₂
    let A₂₁ := A.toBlocks₂₁
    let A₂₂ := A.toBlocks₂₂
    A₁₁ * A₁₂ᵀ = A₁₂ * A₁₁ᵀ ∧
      A₁₁ * A₂₂ᵀ - A₁₂ * A₂₁ᵀ = 1 ∧
      A₂₁ * A₂₂ᵀ = A₂₂ * A₂₁ᵀ := by
  intro A₁₁ A₁₂ A₂₁ A₂₂
  have hsymp : A * Matrix.J ι ℝ * Aᵀ = Matrix.J ι ℝ := SymplecticGroup.mem_iff.mp hA
  have hprod : A * Matrix.J ι ℝ * Aᵀ =
      Matrix.fromBlocks (A₁₂ * A₁₁ᵀ - A₁₁ * A₁₂ᵀ) (A₁₂ * A₂₁ᵀ - A₁₁ * A₂₂ᵀ)
        (A₂₂ * A₁₁ᵀ - A₂₁ * A₁₂ᵀ) (A₂₂ * A₂₁ᵀ - A₂₁ * A₂₂ᵀ) := by
    conv_lhs => rw [← A.fromBlocks_toBlocks]
    rw [Matrix.J, Matrix.fromBlocks_transpose]
    simp [A₁₁, A₁₂, A₂₁, A₂₂, Matrix.fromBlocks_multiply, sub_eq_add_neg, add_comm]
  rw [hprod, Matrix.J] at hsymp
  refine ⟨?_, ?_, ?_⟩
  · have h11 := congrArg Matrix.toBlocks₁₁ hsymp
    simp only [Matrix.toBlocks_fromBlocks₁₁] at h11
    exact (sub_eq_zero.mp h11).symm
  · have h12 := congrArg Matrix.toBlocks₁₂ hsymp
    simp only [Matrix.toBlocks_fromBlocks₁₂] at h12
    have hneg := congrArg Neg.neg h12
    simpa [neg_sub] using hneg
  · have h22 := congrArg Matrix.toBlocks₂₂ hsymp
    simp only [Matrix.toBlocks_fromBlocks₂₂] at h22
    exact (sub_eq_zero.mp h22).symm

/-- **Unique positive-definite pre-Iwasawa factorization**: every real symplectic matrix
`A : Matrix.symplecticGroup ι ℝ` admits a unique decomposition
`A = L_Q * D_L * R_U` with `Q` real symmetric, `L` real symmetric positive definite, and
`U ∈ Matrix.unitaryGroup ι ℂ`. -/
theorem exists_preIwasawa_factorization [DecidableEq ι] (A : Matrix.symplecticGroup ι ℝ) :
    ∃! p : Matrix ι ι ℝ × Matrix ι ι ℝ × Matrix ι ι ℂ,
      p.1.IsSymm ∧ p.2.1.PosDef ∧ p.2.2 ∈ Matrix.unitaryGroup ι ℂ ∧
        A.1 = Matrix.lowerSymplecticShear p.1 * Matrix.symplecticDiag p.2.1 *
          Matrix.symplecticUnitary p.2.2 := by
  set A₁₁ := A.1.toBlocks₁₁
  set A₁₂ := A.1.toBlocks₁₂
  set A₂₁ := A.1.toBlocks₂₁
  set A₂₂ := A.1.toBlocks₂₂
  obtain ⟨h11_12, h11_22, _⟩ := symplectic_right_block_relations A.2
  have hleft_blocks := SymplecticGroup.fromBlocks_mem_iff.mp (A.1.fromBlocks_toBlocks.symm ▸ A.2)
  have h11_21 : A₁₁ᵀ * A₂₁ = A₂₁ᵀ * A₁₁ := hleft_blocks.1
  have h12_22 : A₁₂ᵀ * A₂₂ = A₂₂ᵀ * A₁₂ := hleft_blocks.2.1
  have h11_22_left : A₁₁ᵀ * A₂₂ - A₂₁ᵀ * A₁₂ = 1 := hleft_blocks.2.2
  let M : Matrix ι ι ℝ := A₁₁ * A₁₁ᵀ + A₁₂ * A₁₂ᵀ
  have hM_symm : M.IsSymm := by
    simp [M, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul]
  have hM_posDef : M.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hM_symm) fun x hx ↦ ?_
    have hq_term (B : Matrix ι ι ℝ) : x ⬝ᵥ ((B * Bᵀ) *ᵥ x) = (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose B x]
    have hq : x ⬝ᵥ (M *ᵥ x) =
        (A₁₁ᵀ *ᵥ x) ⬝ᵥ (A₁₁ᵀ *ᵥ x) + (A₁₂ᵀ *ᵥ x) ⬝ᵥ (A₁₂ᵀ *ᵥ x) := by
      simp only [M, Matrix.add_mulVec, dotProduct_add, hq_term]
    rw [star_trivial, hq]
    have hn1 : 0 ≤ (A₁₁ᵀ *ᵥ x) ⬝ᵥ (A₁₁ᵀ *ᵥ x) := dotProduct_self_star_nonneg _
    have hn2 : 0 ≤ (A₁₂ᵀ *ᵥ x) ⬝ᵥ (A₁₂ᵀ *ᵥ x) := dotProduct_self_star_nonneg _
    by_contra hle
    push Not at hle
    have h01 : (A₁₁ᵀ *ᵥ x) ⬝ᵥ (A₁₁ᵀ *ᵥ x) = 0 := le_antisymm (by linarith) hn1
    have h02 : (A₁₂ᵀ *ᵥ x) ⬝ᵥ (A₁₂ᵀ *ᵥ x) = 0 := le_antisymm (by linarith) hn2
    have hv1 : A₁₁ᵀ *ᵥ x = 0 := dotProduct_self_star_eq_zero.mp (by simpa using h01)
    have hv2 : A₁₂ᵀ *ᵥ x = 0 := dotProduct_self_star_eq_zero.mp (by simpa using h02)
    have hx0 : x = 0 := by
      have hid : (A₂₂ * A₁₁ᵀ - A₂₁ * A₁₂ᵀ) *ᵥ x = x := by
        have ht := congrArg Matrix.transpose h11_22
        simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.transpose_one] at ht
        rw [ht, Matrix.one_mulVec]
      rw [← hid, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hv1, hv2, Matrix.mulVec_zero]
      simp
    exact hx hx0
  obtain ⟨L, hL_posDef, hL_sq⟩ := exists_posDef_sqrt_of_posDef hM_posDef
  have hL_symm : L.IsSymm := hL_posDef.1
  have hL_det : IsUnit L.det := isUnit_iff_ne_zero.mpr hL_posDef.det_pos.ne'
  have hM_det : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_posDef.det_pos.ne'
  have hLinv_symm : L⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hL_symm.eq]
  have hMinv_eq : M⁻¹ = L⁻¹ * L⁻¹ := by
    rw [← hL_sq]
    refine Matrix.inv_eq_left_inv ?_
    calc (L⁻¹ * L⁻¹) * (L * L) = L⁻¹ * ((L⁻¹ * L) * L) := by simp only [Matrix.mul_assoc]
      _ = L⁻¹ * (1 * L) := by rw [Matrix.nonsing_inv_mul L hL_det]
      _ = L⁻¹ * L := by rw [one_mul]
      _ = 1 := Matrix.nonsing_inv_mul L hL_det
  let X : Matrix ι ι ℝ := L⁻¹ * A₁₁
  let Y : Matrix ι ι ℝ := L⁻¹ * A₁₂
  let U : Matrix ι ι ℂ := X.map Complex.ofReal + Complex.I • Y.map Complex.ofReal
  have hU_re : U.map Complex.re = X := by ext i j; simp [U]
  have hU_im : U.map Complex.im = Y := by ext i j; simp [U]
  have hXXt_YYt : X * Xᵀ + Y * Yᵀ = 1 := by
    calc X * Xᵀ + Y * Yᵀ = L⁻¹ * M * L⁻¹ᵀ := by
          simp only [X, Y, M, Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_assoc]
      _ = L⁻¹ * (L * L) * L⁻¹ := by rw [hL_sq, hLinv_symm.eq]
      _ = (L⁻¹ * L) * (L * L⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul L hL_det, Matrix.mul_nonsing_inv L hL_det, mul_one]
  have hXYt_YXt : X * Yᵀ = Y * Xᵀ := by
    calc X * Yᵀ = L⁻¹ * (A₁₁ * A₁₂ᵀ) * L⁻¹ᵀ := by
          simp only [X, Y, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = L⁻¹ * (A₁₂ * A₁₁ᵀ) * L⁻¹ᵀ := by rw [h11_12]
      _ = Y * Xᵀ := by simp only [X, Y, Matrix.transpose_mul, Matrix.mul_assoc]
  have hU_unitary : U ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hre : (U * Uᴴ).map Complex.re = X * Xᵀ + Y * Yᵀ := by
      ext i j; simp [U, Matrix.mul_apply, Complex.mul_re, sub_eq_add_neg, Finset.sum_add_distrib]
    have him : (U * Uᴴ).map Complex.im = Y * Xᵀ - X * Yᵀ := by
      ext i j
      simp [U, Matrix.mul_apply, Complex.mul_im, sub_eq_add_neg, Finset.sum_add_distrib,
        add_comm]
    ext i j
    apply Complex.ext
    · have h1 := congrFun (congrFun (hre.trans hXXt_YYt) i) j
      by_cases hij : i = j
      · subst hij; simpa using h1
      · simpa [hij] using h1
    · have h0 := congrFun (congrFun (him.trans (sub_eq_zero.mpr hXYt_YXt.symm)) i) j
      by_cases hij : i = j
      · subst hij; simpa using h0
      · simpa [hij] using h0
  let N_Q : Matrix ι ι ℝ := A₂₁ * A₁₁ᵀ + A₂₂ * A₁₂ᵀ
  have hN_Q_comm : M * N_Q = N_Qᵀ * M := by
    have h11_22_add : A₁₁ᵀ * A₂₂ = 1 + A₂₁ᵀ * A₁₂ := sub_eq_iff_eq_add.mp h11_22_left
    have h12_21_sub : A₁₂ᵀ * A₂₁ = A₂₂ᵀ * A₁₁ - 1 := by
      have ht := congrArg Matrix.transpose h11_22_left
      simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_one] at ht
      exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp ht).symm
    have hN_Qt : N_Qᵀ = A₁₁ * A₂₁ᵀ + A₁₂ * A₂₂ᵀ := by
      simp [N_Q, Matrix.transpose_add, Matrix.transpose_mul]
    calc M * N_Q
        = A₁₁ * (A₁₁ᵀ * A₂₁) * A₁₁ᵀ + A₁₁ * (A₁₁ᵀ * A₂₂) * A₁₂ᵀ +
            A₁₂ * (A₁₂ᵀ * A₂₁) * A₁₁ᵀ + A₁₂ * (A₁₂ᵀ * A₂₂) * A₁₂ᵀ := by
          simp only [M, N_Q, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
          abel
      _ = A₁₁ * (A₂₁ᵀ * A₁₁) * A₁₁ᵀ + A₁₁ * (1 + A₂₁ᵀ * A₁₂) * A₁₂ᵀ +
            A₁₂ * (A₂₂ᵀ * A₁₁ - 1) * A₁₁ᵀ + A₁₂ * (A₂₂ᵀ * A₁₂) * A₁₂ᵀ := by
          rw [h11_21, h11_22_add, h12_21_sub, h12_22]
      _ = (A₁₁ * A₂₁ᵀ + A₁₂ * A₂₂ᵀ) * (A₁₁ * A₁₁ᵀ + A₁₂ * A₁₂ᵀ) +
            (A₁₁ * A₁₂ᵀ - A₁₂ * A₁₁ᵀ) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.mul_one, Matrix.mul_assoc]
          abel
      _ = N_Qᵀ * M := by rw [hN_Qt, h11_12, sub_self, add_zero]
  let Q : Matrix ι ι ℝ := N_Q * M⁻¹
  have hQ_symm : Q.IsSymm := by
    rw [Matrix.IsSymm]
    calc Qᵀ = M⁻¹ᵀ * N_Qᵀ := by simp [Q, Matrix.transpose_mul]
      _ = M⁻¹ * (N_Qᵀ * M) * M⁻¹ := by
          rw [Matrix.transpose_nonsing_inv, hM_symm.eq,
            ← mul_one (M⁻¹ * N_Qᵀ), ← Matrix.mul_nonsing_inv M hM_det,
            Matrix.mul_assoc M⁻¹ N_Qᵀ (M * M⁻¹),
            ← Matrix.mul_assoc N_Qᵀ M M⁻¹, ← Matrix.mul_assoc M⁻¹ (N_Qᵀ * M) M⁻¹]
      _ = M⁻¹ * (M * N_Q) * M⁻¹ := by rw [← hN_Q_comm]
      _ = N_Q * M⁻¹ := by
          rw [← Matrix.mul_assoc M⁻¹ M N_Q, Matrix.nonsing_inv_mul M hM_det, one_mul]
  have hQ_A21 : Q * A₁₁ - M⁻¹ * A₁₂ = A₂₁ := by
    have hN_Qt : N_Qᵀ = A₁₁ * A₂₁ᵀ + A₁₂ * A₂₂ᵀ := by
      simp [N_Q, Matrix.transpose_add, Matrix.transpose_mul]
    have h11_22_t : A₂₂ᵀ * A₁₁ - A₁₂ᵀ * A₂₁ = 1 := by
      have ht := congrArg Matrix.transpose h11_22_left
      simpa [Matrix.transpose_sub, Matrix.transpose_mul] using ht
    have hMQ : M * Q = N_Qᵀ := by
      calc M * Q = (M * N_Q) * M⁻¹ := by simp only [Q, Matrix.mul_assoc]
        _ = N_Qᵀ * (M * M⁻¹) := by rw [hN_Q_comm, Matrix.mul_assoc]
        _ = N_Qᵀ := by rw [Matrix.mul_nonsing_inv M hM_det, mul_one]
    have hM_lhs : M * (Q * A₁₁ - M⁻¹ * A₁₂) = M * A₂₁ := by
      calc M * (Q * A₁₁ - M⁻¹ * A₁₂)
          = (M * Q) * A₁₁ - (M * M⁻¹) * A₁₂ := by
            rw [Matrix.mul_sub, Matrix.mul_assoc M Q A₁₁, Matrix.mul_assoc M M⁻¹ A₁₂]
        _ = (A₁₁ * A₂₁ᵀ + A₁₂ * A₂₂ᵀ) * A₁₁ - A₁₂ := by
            rw [hMQ, Matrix.mul_nonsing_inv M hM_det, one_mul, hN_Qt]
        _ = A₁₁ * (A₁₁ᵀ * A₂₁) + A₁₂ * (A₂₂ᵀ * A₁₁) - A₁₂ := by
            rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← h11_21]
        _ = A₁₁ * (A₁₁ᵀ * A₂₁) + A₁₂ * (1 + A₁₂ᵀ * A₂₁) - A₁₂ := by
            rw [sub_eq_iff_eq_add.mp h11_22_t]
        _ = (A₁₁ * A₁₁ᵀ + A₁₂ * A₁₂ᵀ) * A₂₁ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
            abel
        _ = M * A₂₁ := rfl
    calc Q * A₁₁ - M⁻¹ * A₁₂ = M⁻¹ * (M * (Q * A₁₁ - M⁻¹ * A₁₂)) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul M hM_det, one_mul]
      _ = M⁻¹ * (M * A₂₁) := by rw [hM_lhs]
      _ = A₂₁ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul M hM_det, one_mul]
  have hQ_A22 : Q * A₁₂ + M⁻¹ * A₁₁ = A₂₂ := by
    have hN_Qt : N_Qᵀ = A₁₁ * A₂₁ᵀ + A₁₂ * A₂₂ᵀ := by
      simp [N_Q, Matrix.transpose_add, Matrix.transpose_mul]
    have hMQ : M * Q = N_Qᵀ := by
      calc M * Q = (M * N_Q) * M⁻¹ := by simp only [Q, Matrix.mul_assoc]
        _ = N_Qᵀ * (M * M⁻¹) := by rw [hN_Q_comm, Matrix.mul_assoc]
        _ = N_Qᵀ := by rw [Matrix.mul_nonsing_inv M hM_det, mul_one]
    have hM_lhs : M * (Q * A₁₂ + M⁻¹ * A₁₁) = M * A₂₂ := by
      calc M * (Q * A₁₂ + M⁻¹ * A₁₁)
          = (M * Q) * A₁₂ + (M * M⁻¹) * A₁₁ := by
            rw [Matrix.mul_add, Matrix.mul_assoc M Q A₁₂, Matrix.mul_assoc M M⁻¹ A₁₁]
        _ = (A₁₁ * A₂₁ᵀ + A₁₂ * A₂₂ᵀ) * A₁₂ + A₁₁ := by
            rw [hMQ, Matrix.mul_nonsing_inv M hM_det, one_mul, hN_Qt]
        _ = A₁₁ * (A₂₁ᵀ * A₁₂) + A₁₂ * (A₁₂ᵀ * A₂₂) + A₁₁ := by
            rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← h12_22]
        _ = A₁₁ * (A₁₁ᵀ * A₂₂ - 1) + A₁₂ * (A₁₂ᵀ * A₂₂) + A₁₁ := by
            rw [eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp h11_22_left).symm]
        _ = (A₁₁ * A₁₁ᵀ + A₁₂ * A₁₂ᵀ) * A₂₂ := by
            simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
            abel
        _ = M * A₂₂ := rfl
    calc Q * A₁₂ + M⁻¹ * A₁₁ = M⁻¹ * (M * (Q * A₁₂ + M⁻¹ * A₁₁)) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul M hM_det, one_mul]
      _ = M⁻¹ * (M * A₂₂) := by rw [hM_lhs]
      _ = A₂₂ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul M hM_det, one_mul]
  have hfac : A.1 = Matrix.lowerSymplecticShear Q * Matrix.symplecticDiag L *
      Matrix.symplecticUnitary U := by
    rw [Matrix.lowerSymplecticShear_def, Matrix.symplecticDiag_def, Matrix.symplecticUnitary_def,
      hU_re, hU_im]
    simp only [Matrix.fromBlocks_multiply, mul_zero, add_zero, zero_mul, zero_add,
      one_mul, mul_neg, neg_zero]
    have hLX : L * X = A₁₁ := by
      dsimp only [X]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv L hL_det, one_mul]
    have hLY : L * Y = A₁₂ := by
      dsimp only [Y]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv L hL_det, one_mul]
    have hLinvtY : L⁻¹ᵀ * Y = M⁻¹ * A₁₂ := by
      dsimp only [Y]; rw [hLinv_symm.eq, ← Matrix.mul_assoc, ← hMinv_eq]
    have hLinvtX : L⁻¹ᵀ * X = M⁻¹ * A₁₁ := by
      dsimp only [X]; rw [hLinv_symm.eq, ← Matrix.mul_assoc, ← hMinv_eq]
    rw [Matrix.mul_assoc Q L X, Matrix.mul_assoc Q L Y, hLX, hLY, hLinvtY, hLinvtX,
      ← sub_eq_add_neg (Q * A₁₁), hQ_A21, hQ_A22]
    exact A.1.fromBlocks_toBlocks.symm
  refine ⟨(Q, L, U), ⟨hQ_symm, hL_posDef, hU_unitary, hfac⟩, ?_⟩
  rintro ⟨Q', L', U'⟩ ⟨hQ'_symm, hL'_posDef, hU'_unitary, hfac'⟩
  dsimp only at hQ'_symm hL'_posDef hU'_unitary hfac'
  let X' := U'.map Complex.re
  let Y' := U'.map Complex.im
  have hblocks' :
      A₁₁ = L' * X' ∧ A₁₂ = L' * Y' := by
    have hprod := hfac'
    rw [Matrix.lowerSymplecticShear_def, Matrix.symplecticDiag_def,
      Matrix.symplecticUnitary_def] at hprod
    simp only [Matrix.fromBlocks_multiply, mul_zero, add_zero, zero_mul, zero_add,
      one_mul, mul_neg, neg_zero] at hprod
    exact ⟨congrArg Matrix.toBlocks₁₁ hprod, congrArg Matrix.toBlocks₁₂ hprod⟩
  have hU'_id : X' * X'ᵀ + Y' * Y'ᵀ = 1 := by
    have hUU' : U' * U'ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU'_unitary
    have hre : (U' * U'ᴴ).map Complex.re = X' * X'ᵀ + Y' * Y'ᵀ := by
      ext i j
      simp [X', Y', Matrix.mul_apply, Complex.mul_re, sub_eq_add_neg, Finset.sum_add_distrib]
    rw [← hre, hUU']
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hL'_sq : L' * L' = M := by
    calc L' * L' = L' * L'ᵀ := by rw [(Matrix.isHermitian_iff_isSymm.mp hL'_posDef.1).eq]
      _ = L' * (X' * X'ᵀ + Y' * Y'ᵀ) * L'ᵀ := by rw [hU'_id, mul_one]
      _ = (L' * X') * (L' * X')ᵀ + (L' * Y') * (L' * Y')ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = M := by rw [← hblocks'.1, ← hblocks'.2]
  have hLL' : L' = L := posDef_eq_of_sq_eq hL'_posDef hL_posDef (hL'_sq.trans hL_sq.symm)
  subst L'
  have hXX' : X' = X := by
    calc X' = L⁻¹ * (L * X') := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul L hL_det, one_mul]
      _ = X := by rw [← hblocks'.1]
  have hYY' : Y' = Y := by
    calc Y' = L⁻¹ * (L * Y') := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul L hL_det, one_mul]
      _ = Y := by rw [← hblocks'.2]
  have hUU' : U' = U := by
    ext i j
    apply Complex.ext
    · have h1 := congrFun (congrFun hXX' i) j
      simpa [X', ← hU_re] using h1
    · have h1 := congrFun (congrFun hYY' i) j
      simpa [Y', ← hU_im] using h1
  subst U'
  have hQQ' : Q' = Q := by
    have hLinv_det : IsUnit L⁻¹.det :=
      Matrix.isUnit_det_of_left_inverse (Matrix.mul_nonsing_inv L hL_det)
    have hD_unit : IsUnit (Matrix.symplecticDiag L) := by
      refine ⟨⟨Matrix.symplecticDiag L, Matrix.symplecticDiag L⁻¹, ?_, ?_⟩, rfl⟩
      · rw [Matrix.symplecticDiag_mul hL_det hLinv_det,
          Matrix.mul_nonsing_inv L hL_det, Matrix.symplecticDiag_one]
      · rw [Matrix.symplecticDiag_mul hLinv_det hL_det,
          Matrix.nonsing_inv_mul L hL_det, Matrix.symplecticDiag_one]
    have hR_unit : IsUnit (Matrix.symplecticUnitary U) := by
      refine ⟨⟨Matrix.symplecticUnitary U, (Matrix.symplecticUnitary U)ᵀ, ?_, ?_⟩, rfl⟩
      · exact (Matrix.mem_orthogonalGroup_iff _ _).mp
          (Matrix.symplecticUnitary_mem_orthogonalGroup hU_unitary)
      · exact (Matrix.mem_orthogonalGroup_iff' _ _).mp
          (Matrix.symplecticUnitary_mem_orthogonalGroup hU_unitary)
    have hshear_eq : Matrix.lowerSymplecticShear Q' = Matrix.lowerSymplecticShear Q := by
      have h1 := hfac'.symm.trans hfac
      rw [Matrix.mul_assoc, Matrix.mul_assoc] at h1
      exact (hD_unit.mul hR_unit).mul_right_cancel h1
    exact Matrix.lowerSymplecticShear_inj.mp hshear_eq
  subst hQQ'
  rfl

/-- Concrete non-uniqueness witness on `Fin 1`: when `L` is only required to be symmetric
invertible rather than positive definite, `1 = L_0 D_1 R_1 = L_0 D_{-1} R_{-1}` yields two
distinct pre-Iwasawa triples. -/
theorem preIwasawa_not_unique_of_isSymm_fin_one :
    let L₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let L₂ : Matrix (Fin 1) (Fin 1) ℝ := -1
    let U₁ : Matrix (Fin 1) (Fin 1) ℂ := 1
    let U₂ : Matrix (Fin 1) (Fin 1) ℂ := -1
    L₁.IsSymm ∧ IsUnit L₁.det ∧ U₁ ∈ Matrix.unitaryGroup (Fin 1) ℂ ∧
      L₂.IsSymm ∧ IsUnit L₂.det ∧ U₂ ∈ Matrix.unitaryGroup (Fin 1) ℂ ∧
      L₁ ≠ L₂ ∧
      Matrix.lowerSymplecticShear (0 : Matrix (Fin 1) (Fin 1) ℝ) *
        Matrix.symplecticDiag L₁ * Matrix.symplecticUnitary U₁ = 1 ∧
      Matrix.lowerSymplecticShear (0 : Matrix (Fin 1) (Fin 1) ℝ) *
        Matrix.symplecticDiag L₂ * Matrix.symplecticUnitary U₂ = 1 := by
  intro L₁ L₂ U₁ U₂
  have hL₂_det : IsUnit L₂.det := by
    simp [L₂]
  have hU₁ : U₁ ∈ Matrix.unitaryGroup (Fin 1) ℂ := Submonoid.one_mem _
  have hU₂ : U₂ ∈ Matrix.unitaryGroup (Fin 1) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']; simp [U₂]
  have hne : L₁ ≠ L₂ := by
    intro h
    have h0 := congrFun (congrFun h 0) 0
    simp only [L₁, L₂, Matrix.one_apply_eq, Matrix.neg_apply] at h0
    norm_num at h0
  have hD₂ : Matrix.symplecticDiag L₂ = -1 := by
    have hinv : L₂⁻¹ = -1 := Matrix.inv_eq_left_inv (by simp [L₂])
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.symplecticDiag, L₂, hinv, Matrix.one_apply]
  have hR₂ : Matrix.symplecticUnitary U₂ = -1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.symplecticUnitary, U₂, Matrix.one_apply, apply_ite Complex.re,
        apply_ite Complex.im]
  refine ⟨Matrix.isSymm_one, by simp [L₁], hU₁,
    Matrix.isSymm_one.neg, hL₂_det, hU₂, hne, ?_, ?_⟩
  · simp [L₁, U₁]
  · rw [Matrix.lowerSymplecticShear_zero, one_mul, hD₂, hR₂, neg_mul_neg, mul_one]

end PreIwasawa

end Metaplectic

end
end
