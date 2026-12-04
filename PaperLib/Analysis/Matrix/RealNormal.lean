/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.DetHyperbolaProjection
public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.LinearAlgebra.QuadraticForm.IndefiniteQuadratic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Matrix.Block

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Normal

/-!
# Real Normal Matrices: Symmetric-Part Rayleigh Bounds and Orthogonal Block-Diagonalization

For finite real matrices `A : Matrix ι ι ℝ`, this module establishes the quadratic-form equivalence
with `Matrix.symmPart A`, the two-sided Rayleigh quotient sandwich via the eigenvalues of
`symmPart A`, skew-symmetric quadratic-form vanishing, the identification of the eigenvalues of
`symmPart A` with the real parts of the complex eigenvalues of `A` when `A` is normal
(`IsStarNormal A`), and the orthogonal real-normal canonical block-diagonalization into $2 \times 2$
rotation-scaling blocks `Matrix.realNormalBlock a b` (`0 < b`) and $1 \times 1$ real blocks.

## Main declarations

- **Symmetric-part Rayleigh sandwich & skew-symmetry**:
  `Matrix.symmPart_isHermitian`, `Matrix.inner_toEuclideanLin_symmPart_self`,
  `Matrix.eigenvalues₀_last_symmPart_mul_norm_sq_le_inner_toEuclideanLin`,
  `Matrix.inner_toEuclideanLin_le_eigenvalues₀_zero_symmPart_mul_norm_sq`,
  `Matrix.symmPart_eq_zero_of_skewSymmetric`,
  `Matrix.inner_toEuclideanLin_self_eq_zero_of_skewSymmetric`.
- **Spectrum of `symmPart` for real normal matrices**:
  `Matrix.IsStarNormal.map_eigenvalues₀_symmPart`,
  `Matrix.IsStarNormal.eigenvalues₀_zero_symmPart_mem_re_roots`,
  `Matrix.IsStarNormal.re_le_eigenvalues₀_zero_symmPart`,
  `Matrix.IsStarNormal.eigenvalues₀_last_symmPart_mem_re_roots`,
  `Matrix.IsStarNormal.eigenvalues₀_last_symmPart_le_re`.
- **Canonical real-normal blocks & orthogonal block-diagonalization**:
  `Matrix.realNormalBlock`, `Matrix.realNormalCanonical`, `Matrix.realNormalEquiv`,
  `Matrix.IsStarNormal.exists_mem_orthogonalGroup_blockDiagonal`,
  `Matrix.IsStarNormal.exists_orthonormalBasis_blockDiagonal`.
- **Non-vacuity and sharpness witnesses**:
  `Matrix.realNormal_fin_two_rotation_witness`, `Matrix.realNormal_fin_three_witness`,
  `Matrix.not_isStarNormal_shear_sharpness`.
-/

@[expose] public section

open Polynomial
open scoped InnerProductSpace Matrix ComplexConjugate

namespace Matrix

/-! ### 1. Symmetric-Part Quadratic Form, Rayleigh Sandwich, and Skew-Symmetry -/

section SymmPartRayleigh

variable {ι : Type*}

theorem symmPart_eq_zero_of_skewSymmetric {A : Matrix ι ι ℝ} (hA : Aᵀ = -A) :
    symmPart A = 0 := by
  ext i j
  have hij : A j i = -A i j := by
    simpa [transpose_apply, Matrix.neg_apply] using congrFun (congrFun hA i) j
  simp [symmPart_apply, hij]

variable [Fintype ι] [DecidableEq ι]

private lemma inner_toEuclideanLin_transpose (A : Matrix ι ι ℝ)
    (x y : EuclideanSpace ℝ ι) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
  have hadj := LinearMap.adjoint_inner_right A.toEuclideanLin x y
  have h1 : Aᵀ.toEuclideanLin y = (LinearMap.adjoint A.toEuclideanLin) y := by
    rw [← h, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [h1, ← hadj]

private lemma toEuclideanLin_inner_left_eq (A : Matrix ι ι ℝ)
    (x y : EuclideanSpace ℝ ι) :
    ⟪x, A.toEuclideanLin y⟫_ℝ = ⟪Aᵀ.toEuclideanLin x, y⟫_ℝ := by
  calc ⟪x, A.toEuclideanLin y⟫_ℝ = ⟪A.toEuclideanLin y, x⟫_ℝ := real_inner_comm _ _
    _ = ⟪y, Aᵀ.toEuclideanLin x⟫_ℝ := inner_toEuclideanLin_transpose A y x
    _ = ⟪Aᵀ.toEuclideanLin x, y⟫_ℝ := real_inner_comm _ _

/-- The quadratic form of `symmPart A` agrees with the quadratic form of `A`:
`⟪x, (symmPart A).toEuclideanLin x⟫_ℝ = ⟪x, A.toEuclideanLin x⟫_ℝ`. -/
theorem inner_toEuclideanLin_symmPart_self (A : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    ⟪x, (symmPart A).toEuclideanLin x⟫_ℝ = ⟪x, A.toEuclideanLin x⟫_ℝ := by
  have hmap : (symmPart A).toEuclideanLin x =
      (1 / 2 : ℝ) • (A.toEuclideanLin x + Aᵀ.toEuclideanLin x) := by
    rw [symmPart_def]
    simp [Matrix.toEuclideanLin, map_add, map_smul]
  have htrans : ⟪x, Aᵀ.toEuclideanLin x⟫_ℝ = ⟪x, A.toEuclideanLin x⟫_ℝ := by
    rw [← inner_toEuclideanLin_transpose A x x, real_inner_comm]
  rw [hmap, inner_smul_right, inner_add_right, htrans]
  ring

/-- Every real skew-symmetric matrix (`Aᵀ = -A`) has vanishing quadratic form
`⟪x, A.toEuclideanLin x⟫_ℝ = 0`. -/
theorem inner_toEuclideanLin_self_eq_zero_of_skewSymmetric {A : Matrix ι ι ℝ}
    (hA : Aᵀ = -A) (x : EuclideanSpace ℝ ι) :
    ⟪x, A.toEuclideanLin x⟫_ℝ = 0 := by
  rw [← inner_toEuclideanLin_symmPart_self A x, symmPart_eq_zero_of_skewSymmetric hA]
  simp

variable [Nonempty ι]

/-- **Lower Rayleigh quotient bound for general real matrices via `symmPart`**:
`λ_min(symmPart A) * ‖x‖ ^ 2 ≤ ⟪x, A.toEuclideanLin x⟫_ℝ`. -/
theorem eigenvalues₀_last_symmPart_mul_norm_sq_le_inner_toEuclideanLin
    (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (symmPart_isHermitian A).eigenvalues₀
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ * ‖x‖ ^ 2 ≤
      ⟪x, A.toEuclideanLin x⟫_ℝ := by
  rw [← inner_toEuclideanLin_symmPart_self A x]
  exact (symmPart_isHermitian A).eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin x

/-- **Upper Rayleigh quotient bound for general real matrices via `symmPart`**:
`⟪x, A.toEuclideanLin x⟫_ℝ ≤ λ_max(symmPart A) * ‖x‖ ^ 2`. -/
theorem inner_toEuclideanLin_le_eigenvalues₀_zero_symmPart_mul_norm_sq
    (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    ⟪x, A.toEuclideanLin x⟫_ℝ ≤
      (symmPart_isHermitian A).eigenvalues₀ ⟨0, Fintype.card_pos⟩ * ‖x‖ ^ 2 := by
  rw [← inner_toEuclideanLin_symmPart_self A x]
  exact (symmPart_isHermitian A).inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq x

end SymmPartRayleigh

/-! ### 2. Eigenvalues of `symmPart A` for Real Normal Matrices -/

section NormalSymmPartSpectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma isStarNormal_map_ofReal (A : Matrix ι ι ℝ) (hA : IsStarNormal A) :
    IsStarNormal (A.map Complex.ofReal) := by
  rw [isStarNormal_iff, commute_iff_eq]
  have hreal : star A * A = A * star A := (isStarNormal_iff A).mp hA
  have hstar : star (A.map Complex.ofReal) = (star A).map Complex.ofReal := by ext i j; simp
  have hmul (X Y : Matrix ι ι ℝ) :
      (X.map Complex.ofReal) * (Y.map Complex.ofReal) = (X * Y).map Complex.ofReal :=
    (Matrix.map_mul (f := Complex.ofRealHom)).symm
  rw [hstar, hmul, hmul, hreal]

omit [DecidableEq ι] in
private lemma prod_X_sub_C_roots_univ {𝕜 : Type*} [Field 𝕜] (f : ι → 𝕜) :
    (∏ i : ι, (X - C (f i))).roots = Finset.univ.val.map f := by
  classical
  have hprod : (∏ i : ι, (X - C (f i))) =
      ((Finset.univ.val.map f).map fun a ↦ X - C a).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  rw [hprod, roots_multiset_prod_X_sub_C]

private lemma star_diagonal_eq {n : Type*} [DecidableEq n] (d : n → ℂ) :
    star (diagonal d) = diagonal (fun i ↦ star (d i)) := by
  ext i j
  rw [star_eq_conjTranspose, conjTranspose_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [diagonal_apply_ne _ (Ne.symm hij), diagonal_apply_ne _ hij, star_zero]

/-- For a real normal matrix `A`, the eigenvalues of `symmPart A` (counted with multiplicity)
equal the real parts of the complex characteristic roots of `A.map Complex.ofReal`. -/
theorem IsStarNormal.map_eigenvalues₀_symmPart (A : Matrix ι ι ℝ) [hA : IsStarNormal A] :
    Finset.univ.val.map (symmPart_isHermitian A).eigenvalues₀ =
      (A.map Complex.ofReal).charpoly.roots.map Complex.re := by
  have : IsStarNormal (A.map Complex.ofReal) := isStarNormal_map_ofReal A hA
  obtain ⟨U, hU, d, hd⟩ := exists_mem_unitaryGroup_star_mul_mul_eq_diagonal (A.map Complex.ofReal)
  have hU_right : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  have hA_conj : (A.map Complex.ofReal).charpoly = ∏ i : ι, (X - C (d i)) := by
    rw [← charpoly_diagonal d, ← hd, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU_right,
      Matrix.one_mul]
  have hd_conj : star U * (Aᵀ).map Complex.ofReal * U = diagonal (fun i ↦ star (d i)) := by
    have hmap : star (A.map Complex.ofReal) = (Aᵀ).map Complex.ofReal := by ext i j; simp
    have h1 : star U * (star (A.map Complex.ofReal) * U) = star (diagonal d) := by
      simpa [star_mul, Matrix.mul_assoc] using congrArg star hd
    simpa [hmap, star_diagonal_eq, Matrix.mul_assoc] using h1
  have hsym_conj : star U * (symmPart A).map Complex.ofReal * U =
      diagonal (fun i ↦ ((d i).re : ℂ)) := by
    have hmap : (symmPart A).map Complex.ofReal =
        (1 / 2 : ℂ) • (A.map Complex.ofReal + (Aᵀ).map Complex.ofReal) := by
      ext i j; simp [symmPart_apply]
    rw [hmap, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hd, hd_conj]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.add_apply, diagonal_apply_eq, smul_eq_mul]
      conv_lhs => rw [← Complex.re_add_im (d i)]
      simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    · rw [Matrix.smul_apply, Matrix.add_apply, diagonal_apply_ne _ hij, diagonal_apply_ne _ hij,
        diagonal_apply_ne _ hij, add_zero, smul_zero]
  have hsym_char : ((symmPart A).map Complex.ofReal).charpoly =
      ∏ i : ι, (X - C ((d i).re : ℂ)) := by
    rw [← charpoly_diagonal (fun i ↦ ((d i).re : ℂ)), ← hsym_conj,
      Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU_right, Matrix.one_mul]
  have hroots_sym_C : ((symmPart A).map Complex.ofReal).charpoly.roots =
      Finset.univ.val.map (fun i ↦ ((d i).re : ℂ)) := by
    rw [hsym_char, prod_X_sub_C_roots_univ]
  have hsym_map_poly : ((symmPart A).map Complex.ofReal).charpoly =
      (symmPart A).charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map (symmPart A) Complex.ofRealHom
  have hroots_real :
      (Finset.univ.val.map (symmPart_isHermitian A).eigenvalues₀).map Complex.ofReal =
        (Finset.univ.val.map (fun i ↦ (d i).re)).map Complex.ofReal := by
    have hleft : (Finset.univ.val.map (symmPart_isHermitian A).eigenvalues₀).map Complex.ofReal =
        (symmPart A).charpoly.roots.map Complex.ofRealHom := by
      rw [Multiset.map_map, (symmPart_isHermitian A).roots_charpoly_eq_eigenvalues₀,
        Multiset.map_map]
      rfl
    rw [hleft, ← (symmPart_isHermitian A).splits_charpoly.roots_map Complex.ofRealHom,
      ← hsym_map_poly, hroots_sym_C, Multiset.map_map]
    rfl
  have hmult : Finset.univ.val.map (symmPart_isHermitian A).eigenvalues₀ =
      Finset.univ.val.map (fun i ↦ (d i).re) :=
    Multiset.map_injective Complex.ofReal_injective hroots_real
  rw [hmult, hA_conj, prod_X_sub_C_roots_univ, Multiset.map_map]
  rfl

section Nonempty

variable [Nonempty ι]

/-- For a real normal matrix `A`, `λ_max(symmPart A)` equals the real part of some complex
characteristic root of `A.map Complex.ofReal`. -/
theorem IsStarNormal.eigenvalues₀_zero_symmPart_mem_re_roots (A : Matrix ι ι ℝ) [IsStarNormal A] :
    ∃ μ ∈ (A.map Complex.ofReal).charpoly.roots,
      (symmPart_isHermitian A).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = μ.re := by
  have hmem : (symmPart_isHermitian A).eigenvalues₀ ⟨0, Fintype.card_pos⟩ ∈
      Finset.univ.val.map (symmPart_isHermitian A).eigenvalues₀ :=
    Multiset.mem_map.mpr
      ⟨⟨0, Fintype.card_pos⟩, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
  rw [IsStarNormal.map_eigenvalues₀_symmPart A, Multiset.mem_map] at hmem
  obtain ⟨μ, hμ, hre⟩ := hmem
  exact ⟨μ, hμ, hre.symm⟩

/-- For a real normal matrix `A`, every complex characteristic root `μ` of `A.map Complex.ofReal`
satisfies `μ.re ≤ λ_max(symmPart A)`. -/
theorem IsStarNormal.re_le_eigenvalues₀_zero_symmPart (A : Matrix ι ι ℝ) [IsStarNormal A]
    {μ : ℂ} (hμ : μ ∈ (A.map Complex.ofReal).charpoly.roots) :
    μ.re ≤ (symmPart_isHermitian A).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  have hmem : μ.re ∈ Finset.univ.val.map (symmPart_isHermitian A).eigenvalues₀ := by
    rw [IsStarNormal.map_eigenvalues₀_symmPart A]
    exact Multiset.mem_map.mpr ⟨μ, hμ, rfl⟩
  obtain ⟨k, -, hk⟩ := Multiset.mem_map.mp hmem
  rw [← hk]
  exact (symmPart_isHermitian A).eigenvalues₀_antitone (Fin.zero_le k)

/-- For a real normal matrix `A`, `λ_min(symmPart A)` equals the real part of some complex
characteristic root of `A.map Complex.ofReal`. -/
theorem IsStarNormal.eigenvalues₀_last_symmPart_mem_re_roots (A : Matrix ι ι ℝ) [IsStarNormal A] :
    ∃ μ ∈ (A.map Complex.ofReal).charpoly.roots,
      (symmPart_isHermitian A).eigenvalues₀
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = μ.re := by
  have hmem : (symmPart_isHermitian A).eigenvalues₀
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ∈
      Finset.univ.val.map (symmPart_isHermitian A).eigenvalues₀ :=
    Multiset.mem_map.mpr
      ⟨⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩,
        Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
  rw [IsStarNormal.map_eigenvalues₀_symmPart A, Multiset.mem_map] at hmem
  obtain ⟨μ, hμ, hre⟩ := hmem
  exact ⟨μ, hμ, hre.symm⟩

/-- For a real normal matrix `A`, every complex characteristic root `μ` of `A.map Complex.ofReal`
satisfies `λ_min(symmPart A) ≤ μ.re`. -/
theorem IsStarNormal.eigenvalues₀_last_symmPart_le_re (A : Matrix ι ι ℝ) [IsStarNormal A]
    {μ : ℂ} (hμ : μ ∈ (A.map Complex.ofReal).charpoly.roots) :
    (symmPart_isHermitian A).eigenvalues₀
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤ μ.re := by
  have hmem : μ.re ∈ Finset.univ.val.map (symmPart_isHermitian A).eigenvalues₀ := by
    rw [IsStarNormal.map_eigenvalues₀_symmPart A]
    exact Multiset.mem_map.mpr ⟨μ, hμ, rfl⟩
  obtain ⟨k, -, hk⟩ := Multiset.mem_map.mp hmem
  rw [← hk]
  exact (symmPart_isHermitian A).eigenvalues₀_antitone
    (Fin.le_def.mpr (Nat.le_sub_one_of_lt k.isLt))

end Nonempty

end NormalSymmPartSpectrum

/-! ### 3. Canonical Real-Normal Blocks and Orthogonal Block-Diagonalization -/

section RealNormalCanonical

/-- The canonical $2 \times 2$ real normal block $\begin{pmatrix} a & -b \\ b & a \end{pmatrix}$. -/
def realNormalBlock (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![a, -b], ![b, a]]

/-- Definitional expansion of `Matrix.realNormalBlock`. -/
theorem realNormalBlock_def (a b : ℝ) :
    realNormalBlock a b = Matrix.of ![![a, -b], ![b, a]] := rfl

@[simp, grind =]
theorem realNormalBlock_zero_zero (a b : ℝ) : realNormalBlock a b 0 0 = a := rfl

@[simp, grind =]
theorem realNormalBlock_zero_one (a b : ℝ) : realNormalBlock a b 0 1 = -b := rfl

@[simp, grind =]
theorem realNormalBlock_one_zero (a b : ℝ) : realNormalBlock a b 1 0 = b := rfl

@[simp, grind =]
theorem realNormalBlock_one_one (a b : ℝ) : realNormalBlock a b 1 1 = a := rfl

/-- The transpose of `realNormalBlock a b` is `realNormalBlock a (-b)`. -/
@[simp]
theorem realNormalBlock_transpose (a b : ℝ) :
    (realNormalBlock a b)ᵀ = realNormalBlock a (-b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Every `realNormalBlock a b` is normal (`IsStarNormal`). -/
theorem isStarNormal_realNormalBlock (a b : ℝ) : IsStarNormal (realNormalBlock a b) := by
  rw [isStarNormal_iff, commute_iff_eq]
  change (realNormalBlock a b)ᵀ * realNormalBlock a b = realNormalBlock a b * (realNormalBlock a b)ᵀ
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The symmetric part of `realNormalBlock a b` is `a • 1`. -/
@[simp]
theorem symmPart_realNormalBlock (a b : ℝ) :
    symmPart (realNormalBlock a b) = a • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symmPart_apply] <;> ring

/-- The characteristic polynomial of `(realNormalBlock a b).map Complex.ofReal` factors as
`(X - C (a + b * I)) * (X - C (a - b * I))`. -/
theorem charpoly_realNormalBlock_complex (a b : ℝ) :
    ((realNormalBlock a b).map Complex.ofReal).charpoly =
      (X - C ((a : ℂ) + (b : ℂ) * Complex.I)) * (X - C ((a : ℂ) - (b : ℂ) * Complex.I)) := by
  rw [charpoly_fin_two]
  have htr : ((realNormalBlock a b).map Complex.ofReal).trace = 2 * (a : ℂ) := by
    simp [Matrix.trace, Fin.sum_univ_two]; ring
  have hdet : ((realNormalBlock a b).map Complex.ofReal).det = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
    simp [Matrix.det_fin_two]; ring
  have hprod : C ((a : ℂ) + (b : ℂ) * Complex.I) * C ((a : ℂ) - (b : ℂ) * Complex.I) =
      C ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) := by
    rw [← map_mul]; congr 1; ring_nf; rw [Complex.I_sq]; ring
  have hsum : C ((a : ℂ) + (b : ℂ) * Complex.I) + C ((a : ℂ) - (b : ℂ) * Complex.I) =
      C (2 * (a : ℂ)) := by
    rw [← map_add]; congr 1; ring
  rw [htr, hdet, ← hprod, ← hsum]
  ring

/-- The complex eigenvalues of `realNormalBlock a b` are `a + b * I` and `a - b * I`. -/
theorem roots_charpoly_realNormalBlock_complex (a b : ℝ) :
    ((realNormalBlock a b).map Complex.ofReal).charpoly.roots =
      {(a : ℂ) + (b : ℂ) * Complex.I, (a : ℂ) - (b : ℂ) * Complex.I} := by
  rw [charpoly_realNormalBlock_complex,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C, roots_X_sub_C]
  rfl

/-- Canonical block-diagonal real normal form on `(Fin 2 × Fin l) ⊕ Fin m` with `l`
$2 \times 2$ blocks `realNormalBlock (a k) (b k)` and `m` $1 \times 1$ entries `μ j`. -/
def realNormalCanonical (l m : ℕ) (a b : Fin l → ℝ) (μ : Fin m → ℝ) :
    Matrix ((Fin 2 × Fin l) ⊕ Fin m) ((Fin 2 × Fin l) ⊕ Fin m) ℝ :=
  fromBlocks (blockDiagonal fun k ↦ realNormalBlock (a k) (b k)) 0 0 (diagonal μ)

/-- Definitional expansion of `Matrix.realNormalCanonical`. -/
theorem realNormalCanonical_def (l m : ℕ) (a b : Fin l → ℝ) (μ : Fin m → ℝ) :
    realNormalCanonical l m a b μ =
      fromBlocks (blockDiagonal fun k ↦ realNormalBlock (a k) (b k)) 0 0 (diagonal μ) := rfl

@[simp]
theorem realNormalCanonical_inl_inl (l m : ℕ) (a b : Fin l → ℝ) (μ : Fin m → ℝ)
    (i₁ i₂ : Fin 2) (k₁ k₂ : Fin l) :
    realNormalCanonical l m a b μ (Sum.inl (i₁, k₁)) (Sum.inl (i₂, k₂)) =
      if k₁ = k₂ then realNormalBlock (a k₁) (b k₁) i₁ i₂ else 0 := by
  rw [realNormalCanonical_def, fromBlocks_apply₁₁, blockDiagonal_apply']

@[simp]
theorem realNormalCanonical_inl_inr (l m : ℕ) (a b : Fin l → ℝ) (μ : Fin m → ℝ)
    (p : Fin 2 × Fin l) (j : Fin m) :
    realNormalCanonical l m a b μ (Sum.inl p) (Sum.inr j) = 0 := rfl

@[simp]
theorem realNormalCanonical_inr_inl (l m : ℕ) (a b : Fin l → ℝ) (μ : Fin m → ℝ)
    (j : Fin m) (p : Fin 2 × Fin l) :
    realNormalCanonical l m a b μ (Sum.inr j) (Sum.inl p) = 0 := rfl

@[simp]
theorem realNormalCanonical_inr_inr (l m : ℕ) (a b : Fin l → ℝ) (μ : Fin m → ℝ)
    (j₁ j₂ : Fin m) :
    realNormalCanonical l m a b μ (Sum.inr j₁) (Sum.inr j₂) =
      if j₁ = j₂ then μ j₁ else 0 := by
  rw [realNormalCanonical_def, fromBlocks_apply₂₂, diagonal_apply]

/-- Canonical index equivalence `(Fin 2 × Fin l) ⊕ Fin (n - 2 * l) ≃ Fin n` when `2 * l ≤ n`. -/
def realNormalEquiv (n l : ℕ) (hl : 2 * l ≤ n) :
    (Fin 2 × Fin l) ⊕ Fin (n - 2 * l) ≃ Fin n :=
  (finProdFinEquiv.sumCongr (Equiv.refl (Fin (n - 2 * l)))).trans
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hl)))

/-- Definitional expansion of `Matrix.realNormalEquiv`. -/
theorem realNormalEquiv_def (n l : ℕ) (hl : 2 * l ≤ n) :
    realNormalEquiv n l hl =
      (finProdFinEquiv.sumCongr (Equiv.refl (Fin (n - 2 * l)))).trans
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hl))) := rfl

/-- Complex characteristic roots of `Matrix.realNormalCanonical l m a b μ`. -/
theorem roots_charpoly_realNormalCanonical_complex (l m : ℕ) (a b : Fin l → ℝ) (μ : Fin m → ℝ) :
    ((realNormalCanonical l m a b μ).map Complex.ofReal).charpoly.roots =
      (Finset.univ.val.map fun k : Fin l ↦ (a k : ℂ) + (b k : ℂ) * Complex.I) +
      (Finset.univ.val.map fun k : Fin l ↦ (a k : ℂ) - (b k : ℂ) * Complex.I) +
      Finset.univ.val.map (fun j : Fin m ↦ (μ j : ℂ)) := by
  have hmap : (realNormalCanonical l m a b μ).map Complex.ofReal =
      fromBlocks (blockDiagonal fun k ↦ (realNormalBlock (a k) (b k)).map Complex.ofReal) 0 0
        (diagonal fun j ↦ (μ j : ℂ)) := by
    rw [realNormalCanonical_def, fromBlocks_map]
    simp [blockDiagonal_map]
  have hchar : ((realNormalCanonical l m a b μ).map Complex.ofReal).charpoly =
      (blockDiagonal fun k ↦ (realNormalBlock (a k) (b k)).map Complex.ofReal).charpoly *
        (diagonal fun j ↦ (μ j : ℂ)).charpoly := by
    rw [hmap, charpoly_fromBlocks_zero₂₁]
  have hblock_char :
      (blockDiagonal fun k ↦ (realNormalBlock (a k) (b k)).map Complex.ofReal).charpoly =
        ∏ k : Fin l, ((realNormalBlock (a k) (b k)).map Complex.ofReal).charpoly := by
    let e : (Σ _ : Fin l, Fin 2) ≃ (Fin 2 × Fin l) :=
      (Equiv.sigmaEquivProd (Fin l) (Fin 2)).trans (Equiv.prodComm (Fin l) (Fin 2))
    let D' : Matrix (Σ _ : Fin l, Fin 2) (Σ _ : Fin l, Fin 2) ℂ :=
      blockDiagonal' fun k ↦ (realNormalBlock (a k) (b k)).map Complex.ofReal
    have hre : (blockDiagonal fun k ↦ (realNormalBlock (a k) (b k)).map Complex.ofReal) =
        reindex e e D' := by
      ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
      by_cases hk : k₁ = k₂
      · subst hk; simp [e, D']
      · simp [e, D', blockDiagonal_apply_ne _ _ _ hk, blockDiagonal'_apply_ne _ _ _ hk]
    rw [hre, charpoly_reindex]
    have hbt : D'.BlockTriangular Sigma.fst := by
      rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ hk
      exact blockDiagonal'_apply_ne
        (fun k ↦ (realNormalBlock (a k) (b k)).map Complex.ofReal) i₁ i₂
        (ne_of_gt (show k₂ < k₁ from hk))
    rw [hbt.charpoly]
    have himg : Finset.univ.image (Sigma.fst : (Σ _ : Fin l, Fin 2) → Fin l) = Finset.univ := by
      ext k; simp
    rw [himg]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    let ek : {x : Σ _ : Fin l, Fin 2 // x.1 = k} ≃ Fin 2 :=
      { toFun := fun ⟨⟨_, i⟩, _⟩ ↦ i
        invFun := fun i ↦ ⟨⟨k, i⟩, rfl⟩
        left_inv := fun ⟨⟨_, _⟩, hk⟩ ↦ by subst hk; rfl
        right_inv := fun _ ↦ rfl }
    have hsq : D'.toSquareBlock Sigma.fst k =
        reindex ek.symm ek.symm ((realNormalBlock (a k) (b k)).map Complex.ofReal) := by
      ext ⟨⟨k₁, i₁⟩, hk₁⟩ ⟨⟨k₂, i₂⟩, hk₂⟩
      dsimp at hk₁ hk₂
      cases hk₁
      cases hk₂
      simp [D', ek, toSquareBlock_def]
    rw [hsq, charpoly_reindex]
  rw [hchar, hblock_char, charpoly_diagonal]
  have hne1 : (∏ k : Fin l, ((realNormalBlock (a k) (b k)).map Complex.ofReal).charpoly) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ (charpoly_monic _).ne_zero
  have hne2 : (∏ j : Fin m, (X - C (μ j : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ X_sub_C_ne_zero _
  have hroots_b : (∏ k : Fin l, ((realNormalBlock (a k) (b k)).map Complex.ofReal).charpoly).roots =
      ∑ k : Fin l, ((realNormalBlock (a k) (b k)).map Complex.ofReal).charpoly.roots :=
    Polynomial.roots_prod _ Finset.univ hne1
  rw [roots_mul (mul_ne_zero hne1 hne2), hroots_b, prod_X_sub_C_roots_univ]
  have hsum : (∑ k : Fin l, ((realNormalBlock (a k) (b k)).map Complex.ofReal).charpoly.roots) =
      (Finset.univ.val.map fun k : Fin l ↦ (a k : ℂ) + (b k : ℂ) * Complex.I) +
      (Finset.univ.val.map fun k : Fin l ↦ (a k : ℂ) - (b k : ℂ) * Complex.I) := by
    simp_rw [roots_charpoly_realNormalBlock_complex]
    induction Finset.univ (α := Fin l) using Finset.induction with
    | empty => simp
    | @insert k s hks ih =>
      rw [Finset.sum_insert hks, Finset.insert_val_of_notMem hks]
      simp only [Multiset.map_cons]
      rw [ih]
      have hpair : ({(a k : ℂ) + (b k : ℂ) * Complex.I, (a k : ℂ) - (b k : ℂ) * Complex.I} :
          Multiset ℂ) = {(a k : ℂ) + (b k : ℂ) * Complex.I} +
          {(a k : ℂ) - (b k : ℂ) * Complex.I} := by
        rw [Multiset.insert_eq_cons, Multiset.singleton_add]
      rw [hpair, ← Multiset.singleton_add ((a k : ℂ) + (b k : ℂ) * Complex.I),
        ← Multiset.singleton_add ((a k : ℂ) - (b k : ℂ) * Complex.I)]
      abel
  rw [hsum]

end RealNormalCanonical

section RealNormalBlockDiag

private lemma isStarNormal_conj_orthogonal {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ orthogonalGroup (Fin d) ℝ) {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsStarNormal A) :
    IsStarNormal (Qᵀ * A * Q) := by
  rw [isStarNormal_iff, commute_iff_eq]
  have hQQt : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hQ
  have hstar_conj : star (Qᵀ * A * Q) = Qᵀ * star A * Q := by
    change (Qᵀ * A * Q)ᵀ = Qᵀ * Aᵀ * Q
    simp [transpose_mul, Matrix.mul_assoc]
  have hreal : star A * A = A * star A := (isStarNormal_iff A).mp hA
  rw [hstar_conj]
  calc (Qᵀ * star A * Q) * (Qᵀ * A * Q)
      = Qᵀ * (star A * (Q * Qᵀ) * A) * Q := by simp only [Matrix.mul_assoc]
    _ = Qᵀ * (star A * A) * Q := by rw [hQQt, Matrix.mul_one]
    _ = Qᵀ * (A * star A) * Q := by rw [hreal]
    _ = Qᵀ * (A * (Q * Qᵀ) * star A) * Q := by rw [hQQt, Matrix.mul_one]
    _ = (Qᵀ * A * Q) * (Qᵀ * star A * Q) := by simp only [Matrix.mul_assoc]

private lemma isStarNormal_submatrix {α β : Type*} [Fintype α] [Fintype β] (e : β ≃ α)
    {B : Matrix α α ℝ} (hB : IsStarNormal B) :
    IsStarNormal (B.submatrix e e) := by
  classical
  rw [isStarNormal_iff, commute_iff_eq]
  have h1 := congrArg (fun M : Matrix α α ℝ ↦ M.submatrix e e) ((isStarNormal_iff B).mp hB)
  simp only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h1 ⊢
  have hmul_sub (X Y : Matrix α α ℝ) :
      (X * Y).submatrix e e = X.submatrix e e * Y.submatrix e e :=
    (Matrix.reindexRingEquiv ℝ e.symm).map_mul X Y
  have htr : (B.submatrix e e)ᵀ = Bᵀ.submatrix e e := rfl
  rw [htr, ← hmul_sub Bᵀ B, ← hmul_sub B Bᵀ]
  exact h1

private lemma isStarNormal_of_fromBlocks_zero {n m : ℕ}
    {B₁ : Matrix (Fin n) (Fin n) ℝ} {B₂ : Matrix (Fin m) (Fin m) ℝ}
    (hB : IsStarNormal (fromBlocks B₁ 0 0 B₂)) : IsStarNormal B₂ := by
  rw [isStarNormal_iff, commute_iff_eq] at hB ⊢
  change (fromBlocks B₁ 0 0 B₂)ᵀ * fromBlocks B₁ 0 0 B₂ =
    fromBlocks B₁ 0 0 B₂ * (fromBlocks B₁ 0 0 B₂)ᵀ at hB
  rw [fromBlocks_transpose, transpose_zero, fromBlocks_multiply, fromBlocks_multiply] at hB
  simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    congrArg toBlocks₂₂ hB

private lemma permMatrix_mem_orthogonalGroup {n : ℕ} (σ : Fin n ≃ Fin n) :
    (Matrix.of fun i j : Fin n ↦ if σ.symm i = j then (1 : ℝ) else 0) ∈
      orthogonalGroup (Fin n) ℝ := by
  rw [mem_orthogonalGroup_iff]
  ext i j; simp only [Matrix.mul_apply, transpose_apply, of_apply]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp [Matrix.one_apply, eq_comm, σ.symm.apply_eq_iff_eq]
  · intro k _ hk; simp [Ne.symm hk]
  · intro hk; exact absurd (Finset.mem_univ (σ.symm i)) hk

private lemma permMatrix_conj_eq_reindex {n : ℕ} (σ : Fin n ≃ Fin n)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    let P := Matrix.of fun i j : Fin n ↦ if σ.symm i = j then (1 : ℝ) else 0
    Pᵀ * M * P = reindex σ.symm σ.symm M := by
  intro P; ext i j
  simp only [Matrix.mul_apply, transpose_apply, P, of_apply, reindex_apply, submatrix_apply,
    Equiv.symm_symm]
  rw [Finset.sum_eq_single (σ j)]
  · simp only [Equiv.symm_apply_apply, ↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (σ i)]
    · simp
    · intro k _ hk; simp [show σ.symm k ≠ i from fun h ↦ hk (by rw [← h, Equiv.apply_symm_apply])]
    · intro hk; exact absurd (Finset.mem_univ (σ i)) hk
  · intro k _ hk; simp [show σ.symm k ≠ j from fun h ↦ hk (by rw [← h, Equiv.apply_symm_apply])]
  · intro hk; exact absurd (Finset.mem_univ (σ j)) hk

private lemma reindex_fromBlocks_one_mem_orthogonalGroup {k d n : ℕ}
    (ek : Fin k ⊕ Fin d ≃ Fin n) {Q₂ : Matrix (Fin d) (Fin d) ℝ}
    (hQ₂ : Q₂ ∈ orthogonalGroup (Fin d) ℝ) :
    reindex ek ek (fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 0 Q₂) ∈
      orthogonalGroup (Fin n) ℝ := by
  set Q_ext := reindex ek ek (fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 0 Q₂)
  rw [mem_orthogonalGroup_iff]
  have hQ_ext_t : Q_extᵀ = reindex ek ek (fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 0 Q₂ᵀ) := by
    ext p q
    rcases hp : ek.symm p with x | x <;> rcases hq : ek.symm q with y | y <;>
      simp [Q_ext, hp, hq, Matrix.one_apply, eq_comm]
  rw [hQ_ext_t]
  change (Matrix.reindexRingEquiv ℝ ek) (fromBlocks 1 0 0 Q₂) *
      (Matrix.reindexRingEquiv ℝ ek) (fromBlocks 1 0 0 Q₂ᵀ) = 1
  rw [← map_mul, fromBlocks_multiply, (mem_orthogonalGroup_iff _ _).mp hQ₂]
  simp [fromBlocks_one]

private lemma submatrix_conj_reindex_fromBlocks_one {k d n : ℕ}
    (ek : Fin k ⊕ Fin d ≃ Fin n) {B : Matrix (Fin n) (Fin n) ℝ}
    {B₁ : Matrix (Fin k) (Fin k) ℝ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hB_blocks : B.submatrix ek ek = fromBlocks B₁ 0 0 M)
    (Q₂ : Matrix (Fin d) (Fin d) ℝ) :
    let Q_ext := reindex ek ek (fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 0 Q₂)
    (Q_extᵀ * B * Q_ext).submatrix ek ek = fromBlocks B₁ 0 0 (Q₂ᵀ * M * Q₂) := by
  intro Q_ext
  have hconj : (Q_extᵀ * B * Q_ext).submatrix ek ek =
      Q_extᵀ.submatrix ek ek * B.submatrix ek ek * Q_ext.submatrix ek ek := by
    change (Matrix.reindexRingEquiv ℝ ek.symm) (Q_extᵀ * B * Q_ext) = _
    rw [map_mul, map_mul]; rfl
  have hQ_sub : Q_ext.submatrix ek ek = fromBlocks 1 0 0 Q₂ := by ext p q; simp [Q_ext]
  have hQt_sub : Q_extᵀ.submatrix ek ek = fromBlocks 1 0 0 Q₂ᵀ := by
    ext (p | p) (q | q) <;> simp [Q_ext, Matrix.one_apply, eq_comm]
  rw [hconj, hQ_sub, hQt_sub, hB_blocks, fromBlocks_multiply, fromBlocks_multiply]
  simp [Matrix.mul_assoc]

private lemma basis_toMatrix_mem_orthogonalGroup {n : ℕ}
    (basis : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix basis.toBasis ∈
      orthogonalGroup (Fin n) ℝ := by
  have hU := (EuclideanSpace.basisFun (Fin n) ℝ).toMatrix_orthonormalBasis_mem_unitary basis
  rw [mem_orthogonalGroup_iff]; rw [mem_unitaryGroup_iff] at hU; exact hU

private lemma basis_conj_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (basis : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (i j : Fin n) :
    let Q := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix basis.toBasis
    (Qᵀ * A * Q) i j = ⟪basis i, A.toEuclideanLin (basis j)⟫_ℝ := by
  intro Q
  have hQ_apply (r s : Fin n) : Q r s = (basis s).ofLp r := by
    simp [Q, Module.Basis.toMatrix_apply]
  rw [show Qᵀ * A * Q = Qᵀ * (A * Q) from Matrix.mul_assoc _ _ _, Matrix.mul_apply,
    PiLp.inner_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [transpose_apply, hQ_apply, Matrix.mul_apply, RCLike.inner_apply, RCLike.conj_to_real]
  have hlin : (A.toEuclideanLin (basis j)).ofLp r =
      ∑ c : Fin n, A r c * (basis j).ofLp c := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVec, dotProduct]
  have hsum : ∑ c : Fin n, A r c * Q c j = ∑ c : Fin n, A r c * (basis j).ofLp c :=
    Finset.sum_congr rfl fun c _ ↦ by rw [hQ_apply]
  rw [hlin, hsum, mul_comm]

private lemma unitary_eigendata {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsStarNormal A)
    (hn_pos : 0 < n) :
    ∃ (ζ : ℂ) (w : Fin n → ℂ), w ≠ 0 ∧
      A.map Complex.ofReal *ᵥ w = ζ • w ∧
      Aᵀ.map Complex.ofReal *ᵥ w = star ζ • w := by
  have : IsStarNormal (A.map Complex.ofReal) := isStarNormal_map_ofReal A hA
  obtain ⟨V, hV, d, hd⟩ := exists_mem_unitaryGroup_star_mul_mul_eq_diagonal (A.map Complex.ofReal)
  have hV_left : star V * V = 1 := mem_unitaryGroup_iff'.mp hV
  have hV_right : V * star V = 1 := mem_unitaryGroup_iff.mp hV
  let i₀ : Fin n := ⟨0, hn_pos⟩
  let w : Fin n → ℂ := fun i ↦ V i i₀
  have hw_ne : w ≠ 0 := by
    intro hw0
    have h1 : (star V * V) i₀ i₀ = 1 := by rw [hV_left, one_apply_eq]
    have hsum0 : ∑ k : Fin n, (star V) i₀ k * V k i₀ = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [show V k i₀ = 0 from congrFun hw0 k, mul_zero]
    rw [Matrix.mul_apply, hsum0] at h1
    exact zero_ne_one h1
  have hAV : A.map Complex.ofReal * V = V * diagonal d := by
    calc A.map Complex.ofReal * V
        = (V * star V) * A.map Complex.ofReal * V := by rw [hV_right, Matrix.one_mul]
      _ = V * (star V * A.map Complex.ofReal * V) := by simp only [Matrix.mul_assoc]
      _ = V * diagonal d := by rw [hd]
  have hAw : A.map Complex.ofReal *ᵥ w = d i₀ • w := by
    ext i
    have h := congrFun (congrFun hAV i) i₀
    rw [Matrix.mul_apply, Matrix.mul_apply] at h
    have hR : ∑ j : Fin n, V i j * diagonal d j i₀ = V i i₀ * d i₀ := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hj; simp [diagonal_apply_ne _ hj]
      · intro hj; exact absurd (Finset.mem_univ i₀) hj
    rw [hR] at h; simpa [mulVec, dotProduct, w, mul_comm] using h
  have hATw : Aᵀ.map Complex.ofReal *ᵥ w = star (d i₀) • w := by
    have hstar : star V * Aᵀ.map Complex.ofReal * V = diagonal (fun j ↦ star (d j)) := by
      have hmap : star (A.map Complex.ofReal) = (Aᵀ).map Complex.ofReal := by ext p q; simp
      have h1 : star V * (star (A.map Complex.ofReal) * V) = star (diagonal d) := by
        simpa [star_mul, Matrix.mul_assoc] using congrArg star hd
      simpa [hmap, star_diagonal_eq, Matrix.mul_assoc] using h1
    have hATV : Aᵀ.map Complex.ofReal * V = V * diagonal (fun j ↦ star (d j)) := by
      calc Aᵀ.map Complex.ofReal * V
          = (V * star V) * Aᵀ.map Complex.ofReal * V := by rw [hV_right, Matrix.one_mul]
        _ = V * (star V * Aᵀ.map Complex.ofReal * V) := by simp only [Matrix.mul_assoc]
        _ = V * diagonal (fun j ↦ star (d j)) := by rw [hstar]
    ext i
    have h := congrFun (congrFun hATV i) i₀
    rw [Matrix.mul_apply, Matrix.mul_apply] at h
    have hR : ∑ j : Fin n, V i j * diagonal (fun k ↦ star (d k)) j i₀ =
        V i i₀ * star (d i₀) := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hj; simp [diagonal_apply_ne _ hj]
      · intro hj; exact absurd (Finset.mem_univ i₀) hj
    rw [hR] at h; simpa [mulVec, dotProduct, w, mul_comm] using h
  exact ⟨d i₀, w, hw_ne, hAw, hATw⟩

private lemma realNormal_case_real_root {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsStarNormal A)
    (hn_pos : 0 < n) (ζ : ℂ) (w : Fin n → ℂ) (hw_ne : w ≠ 0)
    (hAw : A.map Complex.ofReal *ᵥ w = ζ • w) (hATw : Aᵀ.map Complex.ofReal *ᵥ w = star ζ • w)
    (him : ζ.im = 0)
    (ih : ∀ m < n, ∀ (M : Matrix (Fin m) (Fin m) ℝ), IsStarNormal M →
      ∃ (l : ℕ) (hl : 2 * l ≤ m) (a b : Fin l → ℝ) (μ : Fin (m - 2 * l) → ℝ)
        (U : Matrix (Fin m) (Fin m) ℝ),
        U ∈ orthogonalGroup (Fin m) ℝ ∧ (∀ k : Fin l, 0 < b k) ∧
        Uᵀ * M * U = reindex (realNormalEquiv m l hl) (realNormalEquiv m l hl)
          (realNormalCanonical l (m - 2 * l) a b μ)) :
    ∃ (l : ℕ) (hl : 2 * l ≤ n) (a b : Fin l → ℝ) (μ : Fin (n - 2 * l) → ℝ)
      (U : Matrix (Fin n) (Fin n) ℝ),
      U ∈ orthogonalGroup (Fin n) ℝ ∧ (∀ k : Fin l, 0 < b k) ∧
      Uᵀ * A * U = reindex (realNormalEquiv n l hl) (realNormalEquiv n l hl)
        (realNormalCanonical l (n - 2 * l) a b μ) := by
  let i₀ : Fin n := ⟨0, hn_pos⟩
  let μ₀ : ℝ := ζ.re
  have hd_eq : ζ = (μ₀ : ℂ) := Complex.ext rfl him
  have hsd_eq : star ζ = (μ₀ : ℂ) := by rw [hd_eq, Complex.star_def, Complex.conj_ofReal]
  have hx_eig : A *ᵥ (fun i ↦ (w i).re) = μ₀ • (fun i ↦ (w i).re) := by
    ext i; simpa [mulVec, dotProduct, hd_eq] using congrArg Complex.re (congrFun hAw i)
  have hx_teig : Aᵀ *ᵥ (fun i ↦ (w i).re) = μ₀ • (fun i ↦ (w i).re) := by
    ext i; simpa [mulVec, dotProduct, hsd_eq] using congrArg Complex.re (congrFun hATw i)
  have hy_eig : A *ᵥ (fun i ↦ (w i).im) = μ₀ • (fun i ↦ (w i).im) := by
    ext i; simpa [mulVec, dotProduct, hd_eq] using congrArg Complex.im (congrFun hAw i)
  have hy_teig : Aᵀ *ᵥ (fun i ↦ (w i).im) = μ₀ • (fun i ↦ (w i).im) := by
    ext i; simpa [mulVec, dotProduct, hsd_eq] using congrArg Complex.im (congrFun hATw i)
  have hreal_vec : ∃ v₀ : Fin n → ℝ, v₀ ≠ 0 ∧ A *ᵥ v₀ = μ₀ • v₀ ∧ Aᵀ *ᵥ v₀ = μ₀ • v₀ := by
    by_cases hx0 : (fun i ↦ (w i).re) = 0
    · refine ⟨fun i ↦ (w i).im, fun hy0 ↦ hw_ne ?_, hy_eig, hy_teig⟩
      ext i; exact Complex.ext (congrFun hx0 i) (congrFun hy0 i)
    · exact ⟨fun i ↦ (w i).re, hx0, hx_eig, hx_teig⟩
  obtain ⟨v₀, hv₀_ne, hv₀_eig, hv₀_teig⟩ := hreal_vec
  let u₀_raw : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v₀
  let u₀ : EuclideanSpace ℝ (Fin n) := (‖u₀_raw‖⁻¹ : ℝ) • u₀_raw
  have hu₀_raw_ne : u₀_raw ≠ 0 := fun h ↦ hv₀_ne (congrArg WithLp.ofLp h)
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀_raw_ne)]
  have hAu₀ : A.toEuclideanLin u₀ = μ₀ • u₀ := by
    ext i
    have hmul : A *ᵥ u₀.ofLp = μ₀ • u₀.ofLp := by
      change A *ᵥ (‖u₀_raw‖⁻¹ • v₀) = μ₀ • (‖u₀_raw‖⁻¹ • v₀)
      rw [mulVec_smul, hv₀_eig, smul_comm]
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrFun hmul i
  have hATu₀ : Aᵀ.toEuclideanLin u₀ = μ₀ • u₀ := by
    ext i
    have hmul : Aᵀ *ᵥ u₀.ofLp = μ₀ • u₀.ofLp := by
      change Aᵀ *ᵥ (‖u₀_raw‖⁻¹ • v₀) = μ₀ • (‖u₀_raw‖⁻¹ • v₀)
      rw [mulVec_smul, hv₀_teig, smul_comm]
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrFun hmul i
  have horth : Orthonormal ℝ (({i₀} : Set (Fin n)).domRestrict fun _ ↦ u₀) := by
    rw [orthonormal_iff_ite]; rintro ⟨a, ha⟩ ⟨b, hb⟩; subst ha hb
    simp [inner_self_eq_norm_sq_to_K, hu₀_norm]
  obtain ⟨basis, hbasis⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace])
  have hb0 : basis i₀ = u₀ := hbasis i₀ (Set.mem_singleton i₀)
  let Q₁ : Matrix (Fin n) (Fin n) ℝ :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix basis.toBasis
  have hQ₁ : Q₁ ∈ orthogonalGroup (Fin n) ℝ := basis_toMatrix_mem_orthogonalGroup basis
  let B : Matrix (Fin n) (Fin n) ℝ := Q₁ᵀ * A * Q₁
  have hB_entry (i j : Fin n) : B i j = ⟪basis i, A.toEuclideanLin (basis j)⟫_ℝ :=
    basis_conj_entry A basis i j
  have hB_col0 (i : Fin n) : B i i₀ = if i = i₀ then μ₀ else 0 := by
    rw [hB_entry, hb0, hAu₀, real_inner_smul_right]
    by_cases hi : i = i₀
    · subst hi; rw [hb0, real_inner_self_eq_norm_sq, hu₀_norm]; simp
    · rw [← hb0, basis.orthonormal.2 hi]; simp [hi]
  have hB_row0 (j : Fin n) : B i₀ j = if j = i₀ then μ₀ else 0 := by
    rw [hB_entry, hb0, toEuclideanLin_inner_left_eq A u₀ (basis j), hATu₀,
      real_inner_smul_left, ← hb0]
    by_cases hj : j = i₀
    · subst hj; rw [hb0, real_inner_self_eq_norm_sq, hu₀_norm]; simp
    · rw [basis.orthonormal.2 (Ne.symm hj)]; simp [hj]
  obtain ⟨d_rem, hd_rem⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
  have hd_add : 1 + d_rem = n := by omega
  let e1 : Fin 1 ⊕ Fin d_rem ≃ Fin n := finSumFinEquiv.trans (finCongr hd_add)
  have he1_inl (k : Fin 1) : e1 (Sum.inl k) = i₀ := by ext; simp [e1, i₀, Fin.eq_zero k]
  let M₁ : Matrix (Fin d_rem) (Fin d_rem) ℝ := B.submatrix (e1 ∘ Sum.inr) (e1 ∘ Sum.inr)
  have hB_blocks : B.submatrix e1 e1 = fromBlocks (diagonal fun _ : Fin 1 ↦ μ₀) 0 0 M₁ := by
    ext (a₁ | a₁) (a₂ | a₂)
    · simp [he1_inl, hB_col0, Fin.eq_zero a₁, Fin.eq_zero a₂]
    · simp [he1_inl, hB_row0, show e1 (Sum.inr a₂) ≠ i₀ from by
        rw [← he1_inl 0]; exact e1.injective.ne (by simp)]
    · simp [he1_inl, hB_col0, show e1 (Sum.inr a₁) ≠ i₀ from by
        rw [← he1_inl 0]; exact e1.injective.ne (by simp)]
    · rfl
  have hM₁_norm : IsStarNormal M₁ := by
    have hBre_norm : IsStarNormal (B.submatrix e1 e1) :=
      isStarNormal_submatrix e1 (isStarNormal_conj_orthogonal hQ₁ hA)
    rw [hB_blocks] at hBre_norm
    exact isStarNormal_of_fromBlocks_zero hBre_norm
  obtain ⟨l, hl, a, b, μ', Q₂, hQ₂, hb_pos, hQ₂_eq⟩ := ih d_rem (by omega) M₁ hM₁_norm
  have hl' : 2 * l ≤ n := by omega
  let Q_ext : Matrix (Fin n) (Fin n) ℝ :=
    reindex e1 e1 (fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 Q₂)
  have hQ_ext : Q_ext ∈ orthogonalGroup (Fin n) ℝ :=
    reindex_fromBlocks_one_mem_orthogonalGroup e1 hQ₂
  have hBA_ext : (Q_extᵀ * B * Q_ext).submatrix e1 e1 =
      fromBlocks (diagonal fun _ : Fin 1 ↦ μ₀) 0 0 (Q₂ᵀ * M₁ * Q₂) :=
    submatrix_conj_reindex_fromBlocks_one e1 hB_blocks Q₂
  let e_swap : Fin 1 ⊕ ((Fin 2 × Fin l) ⊕ Fin (d_rem - 2 * l)) ≃
      (Fin 2 × Fin l) ⊕ (Fin 1 ⊕ Fin (d_rem - 2 * l)) :=
    (Equiv.sumAssoc (Fin 1) (Fin 2 × Fin l) (Fin (d_rem - 2 * l))).symm.trans
      (((Equiv.sumComm (Fin 1) (Fin 2 × Fin l)).sumCongr (Equiv.refl _)).trans
        (Equiv.sumAssoc (Fin 2 × Fin l) (Fin 1) (Fin (d_rem - 2 * l))))
  let e_tail : Fin 1 ⊕ Fin (d_rem - 2 * l) ≃ Fin (n - 2 * l) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let e_mid : (Fin 2 × Fin l) ⊕ (Fin 1 ⊕ Fin (d_rem - 2 * l)) ≃ Fin n :=
    ((Equiv.refl (Fin 2 × Fin l)).sumCongr e_tail).trans (realNormalEquiv n l hl')
  let e_src : Fin 1 ⊕ ((Fin 2 × Fin l) ⊕ Fin (d_rem - 2 * l)) ≃ Fin n :=
    ((Equiv.refl (Fin 1)).sumCongr (realNormalEquiv d_rem l hl)).trans e1
  let σ : Fin n ≃ Fin n := e_mid.symm.trans (e_swap.symm.trans e_src)
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ if σ.symm i = j then 1 else 0
  let μ : Fin (n - 2 * l) → ℝ := Sum.elim (fun _ ↦ μ₀) μ' ∘ e_tail.symm
  refine ⟨l, hl', a, b, μ, Q₁ * Q_ext * P,
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hQ₁ hQ_ext) (permMatrix_mem_orthogonalGroup σ),
    hb_pos, ?_⟩
  rw [show (Q₁ * Q_ext * P)ᵀ * A * (Q₁ * Q_ext * P) = Pᵀ * (Q_extᵀ * B * Q_ext) * P by
    simp only [B, transpose_mul, Matrix.mul_assoc]]
  rw [permMatrix_conj_eq_reindex]
  have hLHS_sub :
      (reindex σ.symm σ.symm (Q_extᵀ * B * Q_ext)).submatrix e_mid e_mid =
        ((Q_extᵀ * B * Q_ext).submatrix e_src e_src).submatrix e_swap.symm e_swap.symm := by
    ext x y; simp [reindex_apply, σ]
  have hRHS_sub :
      (reindex (realNormalEquiv n l hl') (realNormalEquiv n l hl')
        (realNormalCanonical l (n - 2 * l) a b μ)).submatrix e_mid e_mid =
        (realNormalCanonical l (n - 2 * l) a b μ).submatrix
          ((Equiv.refl (Fin 2 × Fin l)).sumCongr e_tail)
          ((Equiv.refl (Fin 2 × Fin l)).sumCongr e_tail) := by
    ext x y; simp [reindex_apply, e_mid]
  have h_eq_sub :
      (reindex σ.symm σ.symm (Q_extᵀ * B * Q_ext)).submatrix e_mid e_mid =
        (reindex (realNormalEquiv n l hl') (realNormalEquiv n l hl')
          (realNormalCanonical l (n - 2 * l) a b μ)).submatrix e_mid e_mid := by
    rw [hLHS_sub, hRHS_sub]
    have hsrc_eval : (Q_extᵀ * B * Q_ext).submatrix e_src e_src =
        fromBlocks (diagonal fun _ : Fin 1 ↦ μ₀) 0 0
          (realNormalCanonical l (d_rem - 2 * l) a b μ') := by
      ext (x₁ | x₁) (x₂ | x₂)
      · simpa [e_src, hBA_ext] using congrFun (congrFun hBA_ext (Sum.inl x₁)) (Sum.inl x₂)
      · simpa [e_src, hBA_ext] using
          congrFun (congrFun hBA_ext (Sum.inl x₁)) (Sum.inr (realNormalEquiv d_rem l hl x₂))
      · simpa [e_src, hBA_ext] using
          congrFun (congrFun hBA_ext (Sum.inr (realNormalEquiv d_rem l hl x₁))) (Sum.inl x₂)
      · simpa [e_src, hQ₂_eq] using
          congrFun (congrFun hBA_ext (Sum.inr (realNormalEquiv d_rem l hl x₁)))
            (Sum.inr (realNormalEquiv d_rem l hl x₂))
    rw [hsrc_eval]
    ext (p₁ | (z₁ | t₁)) (p₂ | (z₂ | t₂)) <;>
      simp [e_swap, μ, realNormalCanonical_def, diagonal_apply, Fin.eq_zero]
  exact (Matrix.submatrix_injective e_mid.surjective e_mid.surjective) h_eq_sub

private lemma realNormal_case_complex_pair {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsStarNormal A) (hn_pos : 0 < n) (ζ : ℂ) (w : Fin n → ℂ) (hw_ne : w ≠ 0)
    (hAw : A.map Complex.ofReal *ᵥ w = ζ • w) (hATw : Aᵀ.map Complex.ofReal *ᵥ w = star ζ • w)
    (him : ζ.im ≠ 0)
    (ih : ∀ m < n, ∀ (M : Matrix (Fin m) (Fin m) ℝ), IsStarNormal M →
      ∃ (l : ℕ) (hl : 2 * l ≤ m) (a b : Fin l → ℝ) (μ : Fin (m - 2 * l) → ℝ)
        (U : Matrix (Fin m) (Fin m) ℝ),
        U ∈ orthogonalGroup (Fin m) ℝ ∧ (∀ k : Fin l, 0 < b k) ∧
        Uᵀ * M * U = reindex (realNormalEquiv m l hl) (realNormalEquiv m l hl)
          (realNormalCanonical l (m - 2 * l) a b μ)) :
    ∃ (l : ℕ) (hl : 2 * l ≤ n) (a b : Fin l → ℝ) (μ : Fin (n - 2 * l) → ℝ)
      (U : Matrix (Fin n) (Fin n) ℝ),
      U ∈ orthogonalGroup (Fin n) ℝ ∧ (∀ k : Fin l, 0 < b k) ∧
      Uᵀ * A * U = reindex (realNormalEquiv n l hl) (realNormalEquiv n l hl)
        (realNormalCanonical l (n - 2 * l) a b μ) := by
  let i₀ : Fin n := ⟨0, hn_pos⟩
  let z : ℂ := if 0 < ζ.im then ζ else star ζ
  let w' : Fin n → ℂ := if 0 < ζ.im then w else star ∘ w
  have hzb : 0 < z.im := by
    dsimp [z]
    split_ifs with h
    · exact h
    · simp only [Complex.conj_im]
      exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) him)
  have hw'_ne : w' ≠ 0 := by
    dsimp [w']
    split_ifs with h
    · exact hw_ne
    · intro h0; apply hw_ne; ext i; simpa using congrArg star (congrFun h0 i)
  have hAw' : A.map Complex.ofReal *ᵥ w' = z • w' := by
    dsimp [z, w']; split_ifs with h
    · exact hAw
    · ext i; simpa [mulVec, dotProduct, mul_comm] using congrArg star (congrFun hAw i)
  have hATw' : Aᵀ.map Complex.ofReal *ᵥ w' = star z • w' := by
    dsimp [z, w']; split_ifs with h
    · exact hATw
    · ext i; simpa [mulVec, dotProduct, mul_comm] using congrArg star (congrFun hATw i)
  let a₀ : ℝ := z.re
  let b₀ : ℝ := z.im
  have hz_eq : z = (a₀ : ℂ) + (b₀ : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have hsz_eq : star z = (a₀ : ℂ) - (b₀ : ℂ) * Complex.I := by
    rw [hz_eq, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I]; ring
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ (w' i).re)
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ (w' i).im)
  have hre_mul_sum (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
      (∑ j : Fin n, (M i j : ℂ) * w' j).re = ∑ j : Fin n, M i j * (w' j).re := by
    rw [Complex.re_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp
  have him_mul_sum (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
      (∑ j : Fin n, (M i j : ℂ) * w' j).im = ∑ j : Fin n, M i j * (w' j).im := by
    rw [Complex.im_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp
  have hAx : A.toEuclideanLin x = a₀ • x - b₀ • y := by
    ext i
    have h := congrArg Complex.re (congrFun hAw' i)
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Complex.mul_re] at h
    rw [hre_mul_sum A i, hz_eq] at h
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.add_im, Complex.mul_im, mul_zero, sub_zero, add_zero, mul_one] at h
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVec, dotProduct, x, y, sub_eq_add_neg]
      using h
  have hAy : A.toEuclideanLin y = b₀ • x + a₀ • y := by
    ext i
    have h := congrArg Complex.im (congrFun hAw' i)
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Complex.mul_im] at h
    rw [him_mul_sum A i, hz_eq] at h
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.add_im, Complex.mul_im, mul_zero, sub_zero, add_zero, mul_one] at h
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVec, dotProduct, x, y,
      add_comm, mul_comm] using h
  have hATx : Aᵀ.toEuclideanLin x = a₀ • x + b₀ • y := by
    ext i
    have h := congrArg Complex.re (congrFun hATw' i)
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Complex.mul_re] at h
    rw [hre_mul_sum Aᵀ i, hsz_eq] at h
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.sub_im, Complex.mul_im, mul_zero, sub_zero, add_zero, mul_one,
      zero_sub, neg_mul] at h
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVec, dotProduct, x, y, sub_neg_eq_add]
      using h
  have hATy : Aᵀ.toEuclideanLin y = -b₀ • x + a₀ • y := by
    ext i
    have h := congrArg Complex.im (congrFun hATw' i)
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Complex.mul_im] at h
    rw [him_mul_sum Aᵀ i, hsz_eq] at h
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.sub_im, Complex.mul_im, mul_zero, sub_zero, add_zero, mul_one,
      zero_sub] at h
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVec, dotProduct, x, y, sub_eq_add_neg,
      add_comm] using h
  have hxy_inner : ⟪x, y⟫_ℝ = 0 := by
    have h12 : ⟪x, A.toEuclideanLin x⟫_ℝ = ⟪Aᵀ.toEuclideanLin x, x⟫_ℝ :=
      toEuclideanLin_inner_left_eq A x x
    rw [hAx, inner_sub_right, inner_smul_right, inner_smul_right, hATx, inner_add_left,
      inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
      real_inner_comm x y] at h12
    exact (mul_eq_zero.mp (show b₀ * ⟪x, y⟫_ℝ = 0 by linarith)).resolve_left hzb.ne'
  have hxy_norm : ‖x‖ = ‖y‖ := by
    have hyx_inner : ⟪y, x⟫_ℝ = 0 := by rw [real_inner_comm, hxy_inner]
    have h12 : ⟪y, A.toEuclideanLin x⟫_ℝ = ⟪Aᵀ.toEuclideanLin y, x⟫_ℝ :=
      toEuclideanLin_inner_left_eq A y x
    rw [hAx, inner_sub_right, inner_smul_right, inner_smul_right, hyx_inner, mul_zero, zero_sub,
      ← neg_mul, hATy, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real, hyx_inner, mul_zero, add_zero, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq] at h12
    exact (sq_eq_sq₀ (norm_nonneg x) (norm_nonneg y)).mp
      (mul_left_cancel₀ hzb.ne' (by linarith : b₀ * ‖x‖ ^ 2 = b₀ * ‖y‖ ^ 2))
  have hx_ne : x ≠ 0 := fun hx0 ↦ hw'_ne <| funext fun i ↦
    have hy0 : y = 0 := norm_eq_zero.mp (by rw [← hxy_norm, hx0, norm_zero])
    Complex.ext (congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) hx0)
      (congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) hy0)
  let r : ℝ := ‖x‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hx_ne
  let u₀ : EuclideanSpace ℝ (Fin n) := r⁻¹ • x
  let u₁ : EuclideanSpace ℝ (Fin n) := -(r⁻¹ • y)
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr_pos, inv_mul_cancel₀ hr_pos.ne']
  have hu₁_norm : ‖u₁‖ = 1 := by
    rw [norm_neg, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr_pos, ← hxy_norm,
      inv_mul_cancel₀ hr_pos.ne']
  have hu₀₁_inner : ⟪u₀, u₁⟫_ℝ = 0 := by
    rw [inner_neg_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hxy_inner]; simp
  have hu₁₀_inner : ⟪u₁, u₀⟫_ℝ = 0 := (real_inner_comm u₀ u₁).trans hu₀₁_inner
  have horth_pair : Orthonormal ℝ ![u₀, u₁] := by
    rw [orthonormal_iff_ite]; intro a₁ a₂
    fin_cases a₁ <;> fin_cases a₂ <;>
      simp [inner_self_eq_norm_sq_to_K, hu₀_norm, hu₁_norm, hu₀₁_inner, hu₁₀_inner]
  have hn_ge2 : 2 ≤ n := by
    simpa [finrank_euclideanSpace] using horth_pair.linearIndependent.fintype_card_le_finrank
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; norm_num [i₀, i₁] at this
  let pairVec : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦ if k = i₀ then u₀ else u₁
  have horth : Orthonormal ℝ (({i₀, i₁} : Set (Fin n)).domRestrict pairVec) := by
    rw [orthonormal_iff_ite]; rintro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    rcases hk₁ with rfl | rfl <;> rcases hk₂ with rfl | rfl <;>
      simp [pairVec, Subtype.ext_iff, hi₀₁, hi₀₁.symm, inner_self_eq_norm_sq_to_K,
        hu₀_norm, hu₁_norm, hu₀₁_inner, hu₁₀_inner]
  obtain ⟨basis, hbasis⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace])
  have hb0 : basis i₀ = u₀ := by simpa [pairVec] using hbasis i₀ (by simp)
  have hb1 : basis i₁ = u₁ := by simpa [pairVec, hi₀₁.symm] using hbasis i₁ (by simp)
  have hAu₀ : A.toEuclideanLin (basis i₀) = a₀ • basis i₀ + b₀ • basis i₁ := by
    rw [hb0, hb1]; dsimp [u₀, u₁]
    rw [map_smul, hAx, smul_sub, smul_neg, sub_eq_add_neg, smul_comm r⁻¹ a₀ x, smul_comm r⁻¹ b₀ y]
  have hAu₁ : A.toEuclideanLin (basis i₁) = -b₀ • basis i₀ + a₀ • basis i₁ := by
    rw [hb0, hb1]; dsimp [u₀, u₁]
    rw [map_neg, map_smul, hAy, smul_add, neg_add, smul_comm r⁻¹ b₀ x, smul_comm r⁻¹ a₀ y,
      neg_smul, smul_neg]
  have hATu₀ : Aᵀ.toEuclideanLin (basis i₀) = a₀ • basis i₀ - b₀ • basis i₁ := by
    rw [hb0, hb1]; dsimp [u₀, u₁]
    rw [map_smul, hATx, smul_add, smul_comm r⁻¹ a₀ x, smul_comm r⁻¹ b₀ y, smul_neg, sub_neg_eq_add]
  have hATu₁ : Aᵀ.toEuclideanLin (basis i₁) = b₀ • basis i₀ + a₀ • basis i₁ := by
    rw [hb0, hb1]; dsimp [u₀, u₁]
    rw [map_neg, map_smul, hATy, smul_add, neg_smul, smul_neg, smul_comm r⁻¹ b₀ x,
      smul_comm r⁻¹ a₀ y, neg_add, neg_neg, smul_neg]
  let Q₁ : Matrix (Fin n) (Fin n) ℝ :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix basis.toBasis
  have hQ₁ : Q₁ ∈ orthogonalGroup (Fin n) ℝ := basis_toMatrix_mem_orthogonalGroup basis
  let B : Matrix (Fin n) (Fin n) ℝ := Q₁ᵀ * A * Q₁
  have hB_entry (i j : Fin n) : B i j = ⟪basis i, A.toEuclideanLin (basis j)⟫_ℝ :=
    basis_conj_entry A basis i j
  have hB_col0 (i : Fin n) : B i i₀ = if i = i₀ then a₀ else if i = i₁ then b₀ else 0 := by
    rw [hB_entry, hAu₀, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    by_cases h0 : i = i₀
    · subst h0
      rw [real_inner_self_eq_norm_sq, basis.orthonormal.1 i₀, basis.orthonormal.2 hi₀₁]; simp
    · by_cases h1 : i = i₁
      · subst h1
        rw [basis.orthonormal.2 hi₀₁.symm, real_inner_self_eq_norm_sq, basis.orthonormal.1 i₁]
        simp [h0]
      · rw [basis.orthonormal.2 h0, basis.orthonormal.2 h1]; simp [h0, h1]
  have hB_col1 (i : Fin n) : B i i₁ = if i = i₀ then -b₀ else if i = i₁ then a₀ else 0 := by
    rw [hB_entry, hAu₁, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    by_cases h0 : i = i₀
    · subst h0
      rw [real_inner_self_eq_norm_sq, basis.orthonormal.1 i₀, basis.orthonormal.2 hi₀₁]; simp
    · by_cases h1 : i = i₁
      · subst h1
        rw [basis.orthonormal.2 hi₀₁.symm, real_inner_self_eq_norm_sq, basis.orthonormal.1 i₁]
        simp [h0]
      · rw [basis.orthonormal.2 h0, basis.orthonormal.2 h1]; simp [h0, h1]
  have hB_row0 (j : Fin n) (hj0 : j ≠ i₀) (hj1 : j ≠ i₁) : B i₀ j = 0 := by
    rw [hB_entry, toEuclideanLin_inner_left_eq A (basis i₀) (basis j), hATu₀, inner_sub_left,
      real_inner_smul_left, real_inner_smul_left,
      basis.orthonormal.2 hj0.symm, basis.orthonormal.2 hj1.symm]; simp
  have hB_row1 (j : Fin n) (hj0 : j ≠ i₀) (hj1 : j ≠ i₁) : B i₁ j = 0 := by
    rw [hB_entry, toEuclideanLin_inner_left_eq A (basis i₁) (basis j), hATu₁, inner_add_left,
      real_inner_smul_left, real_inner_smul_left,
      basis.orthonormal.2 hj0.symm, basis.orthonormal.2 hj1.symm]; simp
  let d_rem : ℕ := n - 2
  have hd_rem : 2 + d_rem = n := by omega
  let e2 : Fin 2 ⊕ Fin d_rem ≃ Fin n := finSumFinEquiv.trans (finCongr hd_rem)
  have he2_0 : e2 (Sum.inl 0) = i₀ := by ext; simp [e2, i₀]
  have he2_1 : e2 (Sum.inl 1) = i₁ := by ext; simp [e2, i₁]
  have he2_inr_ne0 (k : Fin d_rem) : e2 (Sum.inr k) ≠ i₀ := by
    rw [← he2_0]; exact e2.injective.ne (by simp)
  have he2_inr_ne1 (k : Fin d_rem) : e2 (Sum.inr k) ≠ i₁ := by
    rw [← he2_1]; exact e2.injective.ne (by simp)
  let M₂ : Matrix (Fin d_rem) (Fin d_rem) ℝ := B.submatrix (e2 ∘ Sum.inr) (e2 ∘ Sum.inr)
  have hB_blocks : B.submatrix e2 e2 = fromBlocks (realNormalBlock a₀ b₀) 0 0 M₂ := by
    ext (a₁ | a₁) (a₂ | a₂)
    · fin_cases a₁ <;> fin_cases a₂ <;> simp [he2_0, he2_1, hB_col0, hB_col1, hi₀₁.symm]
    · fin_cases a₁ <;>
        simp [he2_0, he2_1, hB_row0 _ (he2_inr_ne0 a₂) (he2_inr_ne1 a₂),
          hB_row1 _ (he2_inr_ne0 a₂) (he2_inr_ne1 a₂)]
    · fin_cases a₂ <;> simp [he2_0, he2_1, hB_col0, hB_col1, he2_inr_ne0 a₁, he2_inr_ne1 a₁]
    · rfl
  have hM₂_norm : IsStarNormal M₂ := by
    have hBre_norm : IsStarNormal (B.submatrix e2 e2) :=
      isStarNormal_submatrix e2 (isStarNormal_conj_orthogonal hQ₁ hA)
    rw [hB_blocks] at hBre_norm
    exact isStarNormal_of_fromBlocks_zero hBre_norm
  obtain ⟨l', hl', a', b', μ', Q₂, hQ₂, hb'_pos, hQ₂_eq⟩ := ih d_rem (by omega) M₂ hM₂_norm
  let l : ℕ := l' + 1
  have hl : 2 * l ≤ n := by omega
  let Q_ext : Matrix (Fin n) (Fin n) ℝ :=
    reindex e2 e2 (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 Q₂)
  have hQ_ext : Q_ext ∈ orthogonalGroup (Fin n) ℝ :=
    reindex_fromBlocks_one_mem_orthogonalGroup e2 hQ₂
  have hBA_ext : (Q_extᵀ * B * Q_ext).submatrix e2 e2 =
      fromBlocks (realNormalBlock a₀ b₀) 0 0 (Q₂ᵀ * M₂ * Q₂) :=
    submatrix_conj_reindex_fromBlocks_one e2 hB_blocks Q₂
  let e_pair : Fin 2 ⊕ (Fin 2 × Fin l') ≃ Fin 2 × Fin l :=
    { toFun := Sum.elim (fun i ↦ (i, 0)) (fun ⟨i, k⟩ ↦ (i, k.succ))
      invFun := fun ⟨i, k⟩ ↦ Fin.cases (Sum.inl i) (fun k' ↦ Sum.inr (i, k')) k
      left_inv := by rintro (i | ⟨i, k⟩) <;> simp
      right_inv := by rintro ⟨i, k⟩; cases k using Fin.cases <;> simp }
  let e_swap : Fin 2 ⊕ ((Fin 2 × Fin l') ⊕ Fin (d_rem - 2 * l')) ≃
      (Fin 2 × Fin l) ⊕ Fin (d_rem - 2 * l') :=
    (Equiv.sumAssoc (Fin 2) (Fin 2 × Fin l') (Fin (d_rem - 2 * l'))).symm.trans
      (e_pair.sumCongr (Equiv.refl _))
  let e_tail : Fin (d_rem - 2 * l') ≃ Fin (n - 2 * l) := finCongr (by omega)
  let e_mid : (Fin 2 × Fin l) ⊕ Fin (d_rem - 2 * l') ≃ Fin n :=
    ((Equiv.refl (Fin 2 × Fin l)).sumCongr e_tail).trans (realNormalEquiv n l hl)
  let e_src : Fin 2 ⊕ ((Fin 2 × Fin l') ⊕ Fin (d_rem - 2 * l')) ≃ Fin n :=
    ((Equiv.refl (Fin 2)).sumCongr (realNormalEquiv d_rem l' hl')).trans e2
  let σ : Fin n ≃ Fin n := e_mid.symm.trans (e_swap.symm.trans e_src)
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ if σ.symm i = j then 1 else 0
  let a : Fin l → ℝ := Fin.cases a₀ a'
  let b : Fin l → ℝ := Fin.cases b₀ b'
  let μ : Fin (n - 2 * l) → ℝ := μ' ∘ e_tail.symm
  have hb_pos : ∀ k : Fin l, 0 < b k := fun k ↦ by
    cases k using Fin.cases with
    | zero => exact hzb
    | succ k' => exact hb'_pos k'
  refine ⟨l, hl, a, b, μ, Q₁ * Q_ext * P,
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hQ₁ hQ_ext) (permMatrix_mem_orthogonalGroup σ),
    hb_pos, ?_⟩
  rw [show (Q₁ * Q_ext * P)ᵀ * A * (Q₁ * Q_ext * P) = Pᵀ * (Q_extᵀ * B * Q_ext) * P by
    simp only [B, transpose_mul, Matrix.mul_assoc]]
  rw [permMatrix_conj_eq_reindex]
  have hLHS_sub :
      (reindex σ.symm σ.symm (Q_extᵀ * B * Q_ext)).submatrix e_mid e_mid =
        ((Q_extᵀ * B * Q_ext).submatrix e_src e_src).submatrix e_swap.symm e_swap.symm := by
    ext x y; simp [reindex_apply, σ]
  have hRHS_sub :
      (reindex (realNormalEquiv n l hl) (realNormalEquiv n l hl)
        (realNormalCanonical l (n - 2 * l) a b μ)).submatrix e_mid e_mid =
        (realNormalCanonical l (n - 2 * l) a b μ).submatrix
          ((Equiv.refl (Fin 2 × Fin l)).sumCongr e_tail)
          ((Equiv.refl (Fin 2 × Fin l)).sumCongr e_tail) := by
    ext x y; simp [reindex_apply, e_mid]
  have h_eq_sub :
      (reindex σ.symm σ.symm (Q_extᵀ * B * Q_ext)).submatrix e_mid e_mid =
        (reindex (realNormalEquiv n l hl) (realNormalEquiv n l hl)
          (realNormalCanonical l (n - 2 * l) a b μ)).submatrix e_mid e_mid := by
    rw [hLHS_sub, hRHS_sub]
    have hsrc_eval : (Q_extᵀ * B * Q_ext).submatrix e_src e_src =
        fromBlocks (realNormalBlock a₀ b₀) 0 0
          (realNormalCanonical l' (d_rem - 2 * l') a' b' μ') := by
      ext (x₁ | x₁) (x₂ | x₂)
      · simpa [e_src, hBA_ext] using congrFun (congrFun hBA_ext (Sum.inl x₁)) (Sum.inl x₂)
      · simpa [e_src, hBA_ext] using
          congrFun (congrFun hBA_ext (Sum.inl x₁)) (Sum.inr (realNormalEquiv d_rem l' hl' x₂))
      · simpa [e_src, hBA_ext] using
          congrFun (congrFun hBA_ext (Sum.inr (realNormalEquiv d_rem l' hl' x₁))) (Sum.inl x₂)
      · simpa [e_src, hQ₂_eq] using
          congrFun (congrFun hBA_ext (Sum.inr (realNormalEquiv d_rem l' hl' x₁)))
            (Sum.inr (realNormalEquiv d_rem l' hl' x₂))
    rw [hsrc_eval]
    ext (⟨i₁, k₁⟩ | t₁) (⟨i₂, k₂⟩ | t₂)
    · cases k₁ using Fin.cases with
      | zero =>
        cases k₂ using Fin.cases with
        | zero => simp [e_swap, e_pair, a, b]
        | succ k₂' => simp [e_swap, e_pair, (Fin.succ_ne_zero k₂').symm]
      | succ k₁' =>
        cases k₂ using Fin.cases with
        | zero => simp [e_swap, e_pair, Fin.succ_ne_zero k₁']
        | succ k₂' => simp [e_swap, e_pair, a, b]
    · cases k₁ using Fin.cases <;> simp [e_swap, e_pair]
    · cases k₂ using Fin.cases <;> simp [e_swap, e_pair]
    · simp [e_swap, μ]
  exact (Matrix.submatrix_injective e_mid.surjective e_mid.surjective) h_eq_sub

private lemma realNormal_block_diag_aux :
    ∀ n : ℕ, ∀ (A : Matrix (Fin n) (Fin n) ℝ), IsStarNormal A →
      ∃ (l : ℕ) (hl : 2 * l ≤ n) (a b : Fin l → ℝ) (μ : Fin (n - 2 * l) → ℝ)
        (U : Matrix (Fin n) (Fin n) ℝ),
        U ∈ orthogonalGroup (Fin n) ℝ ∧ (∀ k : Fin l, 0 < b k) ∧
        Uᵀ * A * U = reindex (realNormalEquiv n l hl) (realNormalEquiv n l hl)
          (realNormalCanonical l (n - 2 * l) a b μ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hA
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · refine ⟨0, Nat.zero_le 0, Fin.elim0, Fin.elim0, Fin.elim0, 1, Submonoid.one_mem _,
        fun k ↦ Fin.elim0 k, ?_⟩
      ext i; exact Fin.elim0 i
    · obtain ⟨ζ, w, hw_ne, hAw, hATw⟩ := unitary_eigendata A hA hn_pos
      by_cases him : ζ.im = 0
      · exact realNormal_case_real_root A hA hn_pos ζ w hw_ne hAw hATw him ih
      · exact realNormal_case_complex_pair A hA hn_pos ζ w hw_ne hAw hATw him ih

/-- **Real normal orthogonal block-diagonalization**: every real normal matrix
`A : Matrix (Fin n) (Fin n) ℝ` (`IsStarNormal A`) is orthogonally conjugate to a canonical
block-diagonal matrix `realNormalCanonical l (n - 2 * l) a b μ` with `l` $2 \times 2$
rotation-scaling blocks (`0 < b k`) and `n - 2 * l` $1 \times 1$ real diagonal entries. -/
theorem IsStarNormal.exists_mem_orthogonalGroup_blockDiagonal {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) [hA : IsStarNormal A] :
    ∃ (l : ℕ) (hl : 2 * l ≤ n) (a b : Fin l → ℝ) (μ : Fin (n - 2 * l) → ℝ)
      (U : Matrix (Fin n) (Fin n) ℝ),
      U ∈ orthogonalGroup (Fin n) ℝ ∧
      (∀ k : Fin l, 0 < b k) ∧
      Uᵀ * A * U = reindex (realNormalEquiv n l hl) (realNormalEquiv n l hl)
        (realNormalCanonical l (n - 2 * l) a b μ) :=
  realNormal_block_diag_aux n A hA

private lemma mul_toEuclideanLin_single {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    M.toEuclideanLin (EuclideanSpace.single k 1) = WithLp.toLp 2 (fun i ↦ M i k) := by
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private lemma reindex_toEuclideanLin_single {n : ℕ} {κ : Type} [Fintype κ]
    (eqv : κ ≃ Fin n) (M : Matrix κ κ ℝ) (idx₁ : κ) :
    (reindex eqv eqv M).toEuclideanLin (EuclideanSpace.single (eqv idx₁) 1) =
      ∑ idx₂ : κ, M idx₂ idx₁ • EuclideanSpace.single (eqv idx₂) 1 := by
  ext i
  rw [mul_toEuclideanLin_single, PiLp.toLp_apply]
  have hsum : ∀ s : Finset κ,
      (∑ idx₂ ∈ s, M idx₂ idx₁ • EuclideanSpace.single (eqv idx₂) (1 : ℝ)).ofLp i =
        ∑ idx₂ ∈ s, (M idx₂ idx₁ • EuclideanSpace.single (eqv idx₂) (1 : ℝ)).ofLp i := by
    intro s; classical
    induction s using Finset.induction with
    | empty => rfl
    | @insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, PiLp.add_apply, ih]
  rw [hsum Finset.univ, Finset.sum_eq_single (eqv.symm i)]
  · simp [reindex_apply]
  · intro idx₂ _ hne
    simp [show i ≠ eqv idx₂ from fun h ↦ hne ((Equiv.symm_apply_eq eqv).mpr h).symm]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Invariant orthonormal basis decomposition for real normal matrices**: for every real normal
matrix `A : Matrix (Fin n) (Fin n) ℝ`, there exist `l` ($2 l \le n$), $2 \times 2$ block
parameters `a, b : Fin l → ℝ` (`0 < b k`), $1 \times 1$ real eigenvalues
`μ : Fin (n - 2 * l) → ℝ`, an orthogonal matrix `U ∈ orthogonalGroup (Fin n) ℝ`, and an
orthonormal basis `e` of `EuclideanSpace ℝ (Fin n)` indexed by `(Fin 2 × Fin l) ⊕ Fin (n - 2 * l)`
whose 2-planes and 1-lines are invariant under `A.toEuclideanLin` and `Aᵀ.toEuclideanLin`, and give
the exact complex eigenvalues `a k ± b k * I` and `μ j`. -/
theorem IsStarNormal.exists_orthonormalBasis_blockDiagonal {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) [hA : IsStarNormal A] :
    ∃ (l : ℕ) (hl : 2 * l ≤ n) (a b : Fin l → ℝ) (μ : Fin (n - 2 * l) → ℝ)
      (U : Matrix (Fin n) (Fin n) ℝ)
      (e : OrthonormalBasis ((Fin 2 × Fin l) ⊕ Fin (n - 2 * l)) ℝ (EuclideanSpace ℝ (Fin n))),
      U ∈ orthogonalGroup (Fin n) ℝ ∧
      (∀ k : Fin l, 0 < b k) ∧
      (∀ idx, e idx = U.toEuclideanLin (EuclideanSpace.single (realNormalEquiv n l hl idx) 1)) ∧
      (∀ k : Fin l,
        A.toEuclideanLin (e (Sum.inl (0, k))) =
          a k • e (Sum.inl (0, k)) + b k • e (Sum.inl (1, k)) ∧
        A.toEuclideanLin (e (Sum.inl (1, k))) =
          -b k • e (Sum.inl (0, k)) + a k • e (Sum.inl (1, k)) ∧
        Aᵀ.toEuclideanLin (e (Sum.inl (0, k))) =
          a k • e (Sum.inl (0, k)) - b k • e (Sum.inl (1, k)) ∧
        Aᵀ.toEuclideanLin (e (Sum.inl (1, k))) =
          b k • e (Sum.inl (0, k)) + a k • e (Sum.inl (1, k))) ∧
      (∀ j : Fin (n - 2 * l),
        A.toEuclideanLin (e (Sum.inr j)) = μ j • e (Sum.inr j) ∧
        Aᵀ.toEuclideanLin (e (Sum.inr j)) = μ j • e (Sum.inr j)) ∧
      (A.map Complex.ofReal).charpoly.roots =
        (Finset.univ.val.map fun k : Fin l ↦ (a k : ℂ) + (b k : ℂ) * Complex.I) +
        (Finset.univ.val.map fun k : Fin l ↦ (a k : ℂ) - (b k : ℂ) * Complex.I) +
        Finset.univ.val.map (fun j : Fin (n - 2 * l) ↦ (μ j : ℂ)) := by
  obtain ⟨l, hl, a, b, μ, U, hU, hb_pos, hU_eq⟩ :=
    IsStarNormal.exists_mem_orthogonalGroup_blockDiagonal A
  have hU_mul : U * Uᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hU
  have hU_mul' : Uᵀ * U = 1 := (mem_orthogonalGroup_iff' _ _).mp hU
  let stdB : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    EuclideanSpace.basisFun (Fin n) ℝ
  let U_lin : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := U.toEuclideanLin
      invFun := Uᵀ.toEuclideanLin
      left_inv x := by
        have h : Uᵀ.toEuclideanLin (U.toEuclideanLin x) = (Uᵀ * U).toEuclideanLin x := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
        rw [h, hU_mul']; simp
      right_inv x := by
        have h : U.toEuclideanLin (Uᵀ.toEuclideanLin x) = (U * Uᵀ).toEuclideanLin x := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
        rw [h, hU_mul]; simp
      map_add' := map_add _
      map_smul' := map_smul _
      norm_map' x := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq]
        change ⟪U.toEuclideanLin x, U.toEuclideanLin x⟫_ℝ = ⟪x, x⟫_ℝ
        rw [inner_toEuclideanLin_transpose]
        have hmul : Uᵀ.toEuclideanLin (U.toEuclideanLin x) = (Uᵀ * U).toEuclideanLin x := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
        rw [hmul, hU_mul']; simp }
  let e : OrthonormalBasis ((Fin 2 × Fin l) ⊕ Fin (n - 2 * l)) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (stdB.reindex (realNormalEquiv n l hl).symm).map U_lin
  have he_def (idx) :
      e idx = U.toEuclideanLin (EuclideanSpace.single (realNormalEquiv n l hl idx) 1) := by
    simp [e, U_lin, stdB, EuclideanSpace.basisFun_apply]
  let Cmat := reindex (realNormalEquiv n l hl) (realNormalEquiv n l hl)
    (realNormalCanonical l (n - 2 * l) a b μ)
  have hAU : A * U = U * Cmat := by
    calc A * U = (U * Uᵀ) * A * U := by rw [hU_mul, Matrix.one_mul]
      _ = U * (Uᵀ * A * U) := by simp only [Matrix.mul_assoc]
      _ = U * Cmat := by rw [hU_eq]
  have hATU : Aᵀ * U = U * Cmatᵀ := by
    have ht : Uᵀ * Aᵀ * U = Cmatᵀ := by
      simpa only [transpose_mul, transpose_transpose, Matrix.mul_assoc] using
        congrArg Matrix.transpose hU_eq
    calc Aᵀ * U = (U * Uᵀ) * Aᵀ * U := by rw [hU_mul, Matrix.one_mul]
      _ = U * (Uᵀ * Aᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = U * Cmatᵀ := by rw [ht]
  have hA_col (idx₁ : (Fin 2 × Fin l) ⊕ Fin (n - 2 * l)) :
      A.toEuclideanLin (e idx₁) =
        ∑ idx₂, realNormalCanonical l (n - 2 * l) a b μ idx₂ idx₁ • e idx₂ := by
    let v := EuclideanSpace.single (realNormalEquiv n l hl idx₁) (1 : ℝ)
    rw [he_def idx₁]
    have hmul : A.toEuclideanLin (U.toEuclideanLin v) = (A * U).toEuclideanLin v := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    have hmul2 : (U * Cmat).toEuclideanLin v = U.toEuclideanLin (Cmat.toEuclideanLin v) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hmul, hAU, hmul2]
    change U.toEuclideanLin ((reindex (realNormalEquiv n l hl) (realNormalEquiv n l hl)
        (realNormalCanonical l (n - 2 * l) a b μ)).toEuclideanLin v) = _
    rw [reindex_toEuclideanLin_single, map_sum]
    exact Finset.sum_congr rfl fun idx₂ _ ↦ by rw [map_smul, he_def idx₂]
  have hAT_col (idx₁ : (Fin 2 × Fin l) ⊕ Fin (n - 2 * l)) :
      Aᵀ.toEuclideanLin (e idx₁) =
        ∑ idx₂, realNormalCanonical l (n - 2 * l) a b μ idx₁ idx₂ • e idx₂ := by
    let v := EuclideanSpace.single (realNormalEquiv n l hl idx₁) (1 : ℝ)
    rw [he_def idx₁]
    have hmul : Aᵀ.toEuclideanLin (U.toEuclideanLin v) = (Aᵀ * U).toEuclideanLin v := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    have hmul2 : (U * Cmatᵀ).toEuclideanLin v = U.toEuclideanLin (Cmatᵀ.toEuclideanLin v) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    have hCmatT : Cmatᵀ = reindex (realNormalEquiv n l hl) (realNormalEquiv n l hl)
        (realNormalCanonical l (n - 2 * l) a b μ)ᵀ := by ext p q; simp [Cmat]
    rw [hmul, hATU, hmul2, hCmatT, reindex_toEuclideanLin_single, map_sum]
    exact Finset.sum_congr rfl fun idx₂ _ ↦ by rw [map_smul, he_def idx₂, transpose_apply]
  refine ⟨l, hl, a, b, μ, U, e, hU, hb_pos, he_def, ?_, ?_, ?_⟩
  · intro k; refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hA_col (Sum.inl (0, k)), Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp [Fin.sum_univ_two, add_comm]
    · rw [hA_col (Sum.inl (1, k)), Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp [Fin.sum_univ_two]
    · rw [hAT_col (Sum.inl (0, k)), Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp [Fin.sum_univ_two, sub_eq_add_neg]
    · rw [hAT_col (Sum.inl (1, k)), Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp [Fin.sum_univ_two]
  · intro j; refine ⟨?_, ?_⟩
    · rw [hA_col (Sum.inr j), Fintype.sum_sum_type]; simp
    · rw [hAT_col (Sum.inr j), Fintype.sum_sum_type]; simp
  · have hA_char : (A.map Complex.ofReal).charpoly =
        ((realNormalCanonical l (n - 2 * l) a b μ).map Complex.ofReal).charpoly := by
      have hst : star (U.map Complex.ofReal) = Uᵀ.map Complex.ofReal := by ext p q; simp
      have hmul_c (X Y : Matrix (Fin n) (Fin n) ℝ) :
          X.map Complex.ofReal * Y.map Complex.ofReal = (X * Y).map Complex.ofReal :=
        (Matrix.map_mul (f := Complex.ofRealHom)).symm
      have hU_C : U.map Complex.ofReal ∈ unitaryGroup (Fin n) ℂ := by
        rw [mem_unitaryGroup_iff, hst, hmul_c, hU_mul]; simp
      have hconj_C : star (U.map Complex.ofReal) * A.map Complex.ofReal * (U.map Complex.ofReal) =
          Cmat.map Complex.ofReal := by rw [hst, hmul_c, hmul_c, hU_eq]
      rw [← charpoly_reindex (realNormalEquiv n l hl)
        ((realNormalCanonical l (n - 2 * l) a b μ).map Complex.ofReal)]
      have hre_map : Cmat.map Complex.ofReal =
          reindex (realNormalEquiv n l hl) (realNormalEquiv n l hl)
            ((realNormalCanonical l (n - 2 * l) a b μ).map Complex.ofReal) := rfl
      rw [← hre_map, ← hconj_C, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
        mem_unitaryGroup_iff.mp hU_C, Matrix.one_mul]
    rw [hA_char, roots_charpoly_realNormalCanonical_complex]

end RealNormalBlockDiag

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness on `Fin 2`**: `realNormalBlock 1 2` is normal, non-symmetric, has
symmetric part equal to the identity matrix, complex eigenvalues `1 + 2i` and `1 - 2i`, and
constant unit-sphere quadratic form `⟪x, M x⟫_ℝ = ‖x‖ ^ 2`. -/
theorem realNormal_fin_two_rotation_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := realNormalBlock 1 2
    IsStarNormal M ∧ M ≠ Mᵀ ∧ symmPart M = 1 ∧
    (M.map Complex.ofReal).charpoly.roots = {1 + 2 * Complex.I, 1 - 2 * Complex.I} ∧
    ∀ x : EuclideanSpace ℝ (Fin 2), ⟪x, M.toEuclideanLin x⟫_ℝ = ‖x‖ ^ 2 := by
  dsimp only; refine ⟨isStarNormal_realNormalBlock 1 2, ?_, ?_, ?_, ?_⟩
  · intro h; have h01 := congrFun (congrFun h 0) 1; simp at h01; norm_num at h01
  · simp [symmPart_realNormalBlock]
  · simpa using roots_charpoly_realNormalBlock_complex 1 2
  · intro x; rw [← inner_toEuclideanLin_symmPart_self, symmPart_realNormalBlock, one_smul]; simp

/-- **Non-vacuity witness on `Fin 3`**: conjugating
`fromBlocks (realNormalBlock 0 1) 0 0 (diagonal ![5])` by the rational orthogonal matrix
`U = (1/3) Matrix.of ![![2, 1, 2], ![1, 2, -2], ![2, -2, -1]]` yields a normal `3 × 3` matrix
with eigenvalues `±i` and `5`. -/
theorem realNormal_fin_three_witness :
    let U : Matrix (Fin 3) (Fin 3) ℝ :=
      (1 / 3 : ℝ) • Matrix.of ![![2, 1, 2], ![1, 2, -2], ![2, -2, -1]]
    let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 5]]
    let M : Matrix (Fin 3) (Fin 3) ℝ := U * Q * Uᵀ
    U ∈ orthogonalGroup (Fin 3) ℝ ∧ IsStarNormal M ∧
    (M.map Complex.ofReal).charpoly.roots = {Complex.I, -Complex.I, (5 : ℂ)} := by
  dsimp only
  set U : Matrix (Fin 3) (Fin 3) ℝ :=
    (1 / 3 : ℝ) • Matrix.of ![![2, 1, 2], ![1, 2, -2], ![2, -2, -1]]
  set Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 5]]
  set M : Matrix (Fin 3) (Fin 3) ℝ := U * Q * Uᵀ
  have hU : U ∈ orthogonalGroup (Fin 3) ℝ := by
    rw [mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_three] <;>
      norm_num
  have hQ_norm : IsStarNormal Q := by
    rw [isStarNormal_iff, commute_iff_eq]; change Qᵀ * Q = Q * Qᵀ
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_three]
  have hM_norm : IsStarNormal M := by
    have hUt : Uᵀ ∈ orthogonalGroup (Fin 3) ℝ := by
      rw [mem_orthogonalGroup_iff, transpose_transpose]; exact (mem_orthogonalGroup_iff' _ _).mp hU
    simpa only [M, transpose_transpose] using isStarNormal_conj_orthogonal hUt hQ_norm
  have hM_roots : (M.map Complex.ofReal).charpoly.roots = {Complex.I, -Complex.I, (5 : ℂ)} := by
    have hst : star (U.map Complex.ofReal) = Uᵀ.map Complex.ofReal := by ext p q; simp
    have hmul_c (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
        X.map Complex.ofReal * Y.map Complex.ofReal = (X * Y).map Complex.ofReal :=
      (Matrix.map_mul (f := Complex.ofRealHom)).symm
    have hU_C : U.map Complex.ofReal ∈ unitaryGroup (Fin 3) ℂ := by
      rw [mem_unitaryGroup_iff, hst, hmul_c, (mem_orthogonalGroup_iff _ _).mp hU]; simp
    have hM_char : (M.map Complex.ofReal).charpoly = (Q.map Complex.ofReal).charpoly := by
      have hmap : M.map Complex.ofReal =
          U.map Complex.ofReal * Q.map Complex.ofReal * star (U.map Complex.ofReal) := by
        rw [hst, hmul_c, hmul_c]
      rw [hmap, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
        mem_unitaryGroup_iff'.mp hU_C, Matrix.one_mul]
    let e21 : Fin 2 ⊕ Fin 1 ≃ Fin 3 := finSumFinEquiv.trans (finCongr (by norm_num))
    have hQ_char : (Q.map Complex.ofReal).charpoly =
        ((realNormalBlock 0 1).map Complex.ofReal).charpoly * (X - C (5 : ℂ)) := by
      rw [← charpoly_reindex e21.symm (Q.map Complex.ofReal)]
      have hre : reindex e21.symm e21.symm (Q.map Complex.ofReal) =
          fromBlocks ((realNormalBlock 0 1).map Complex.ofReal) 0 0
            (diagonal fun _ : Fin 1 ↦ (5 : ℂ)) := by
        ext (a₁ | a₁) (a₂ | a₂)
        · fin_cases a₁ <;> fin_cases a₂ <;> rfl
        · fin_cases a₂; fin_cases a₁ <;> rfl
        · fin_cases a₁; fin_cases a₂ <;> rfl
        · fin_cases a₁; fin_cases a₂; rfl
      rw [hre, charpoly_fromBlocks_zero₂₁, charpoly_diagonal, Fin.prod_univ_one]
    rw [hM_char, hQ_char,
      roots_mul (mul_ne_zero (charpoly_monic _).ne_zero (X_sub_C_ne_zero _)),
      roots_charpoly_realNormalBlock_complex, roots_X_sub_C]; simp
  exact ⟨hU, hM_norm, hM_roots⟩

/-- **Sharpness counterexample (`IsStarNormal` cannot be omitted)**: the non-normal shear matrix
`M = Matrix.of ![![0, 2], ![0, 0]]` has all complex eigenvalues equal to `0` (`Re μ = 0`), yet at
`x = WithLp.toLp 2 ![1, 1]` its quadratic form `⟪x, M x⟫_ℝ = 2 > 0`. -/
theorem not_isStarNormal_shear_sharpness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 2], ![0, 0]]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    ¬ IsStarNormal M ∧
    (∀ μ ∈ (M.map Complex.ofReal).charpoly.roots, μ.re = 0) ∧
    (0 : ℝ) < ⟪x, M.toEuclideanLin x⟫_ℝ := by
  dsimp only
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 2], ![0, 0]]
  set x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h00 := congrFun (congrFun ((isStarNormal_iff M).mp h) 0) 0
    change (Mᵀ * M) 0 0 = (M * Mᵀ) 0 0 at h00
    simp [M, Matrix.mul_apply, Fin.sum_univ_two] at h00
  · intro μ hμ
    have hchar : (M.map Complex.ofReal).charpoly = X ^ 2 := by
      rw [charpoly_fin_two]
      have htr : (M.map Complex.ofReal).trace = 0 := by simp [M, Matrix.trace, Fin.sum_univ_two]
      have hdet : (M.map Complex.ofReal).det = 0 := by simp [M, Matrix.det_fin_two]
      rw [htr, hdet]; simp
    rw [hchar, roots_X_pow] at hμ
    rw [show μ = 0 by simpa [Multiset.mem_nsmul] using hμ, Complex.zero_re]
  · have hval : ⟪x, M.toEuclideanLin x⟫_ℝ = 2 := by
      simp [x, M, PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Fin.sum_univ_two]
    linarith

end Witnesses

end Matrix
