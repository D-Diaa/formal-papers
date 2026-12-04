/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.SymplecticEigenvalues
public import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Symplectic Uncertainty Principle and Continuity of Symplectic Eigenvalues

For `2n × 2n` real matrices indexed by `Fin n ⊕ Fin n`, this module proves the matrix
Robertson--Schrödinger (Simon--Sudarshan--Mukunda) symplectic uncertainty principle via Williamson's
normal form and establishes entrywise continuity of ordered symplectic eigenvalues on the positive
definite cone:

1. **Uncertainty pencil and congruence covariance**: `Matrix.uncertaintyPencil`
   ($A + i J_n \in M_{2n}(\mathbb{C})$), `(uncertaintyPencil A)ᴴ = uncertaintyPencil Aᵀ`,
   `(uncertaintyPencil A).IsHermitian ↔ A.IsSymm`, and complex congruence covariance under
   `M ∈ Matrix.symplecticGroup (Fin n) ℝ` for `M * A * Mᵀ` and `Mᵀ * A * M`.
2. **Symplectic uncertainty principle**: `(williamsonDiag d).uncertaintyPencil.PosSemidef ↔`
   `∀ i, 1 ≤ d i`, positive-definite criterion `hA.uncertaintyPencil_posSemidef_iff`, automatic
   `A.PosDef` from `(uncertaintyPencil A).PosSemidef` (Simon, Sudarshan & Mukunda 1994; Arvind,
   Dutta, Mukunda & Simon 1995; Serafini 2017), positive-semidefinite noise stability, determinant
   purity bound `1 ≤ A.det` (`A.det = 1 ↔ ∀ i, d_i(A) = 1`), and trace bound `2 * n ≤ A.trace`.
3. **Continuity of ordered symplectic eigenvalues**: continuity of `A ↦ A.1 ^ s` (`0 ≤ s`) on
   `{A // A.PosDef}`, identification of `hA.symplecticEigenvalues i` inside `eigenvalues₀` of
   `Matrix.symplecticHermitian A`, and continuity of `A ↦ A.2.symplecticEigenvalues` (Bhatia & Jain
   2015, Theorem 7).
4. **Witnesses**: a non-diagonal `4 × 4` positive definite matrix not commuting with `symplecticJ 2`
   with `(uncertaintyPencil A).PosSemidef` and symplectic eigenvalues `1, 2`, plus `(1 / 2 : ℝ) • 1`
   on `Fin 1 ⊕ Fin 1` (`PosDef` yet not `PosSemidef` pencil).

## Main declarations

- `Matrix.uncertaintyPencil`, `Matrix.uncertaintyPencil_def`, `Matrix.uncertaintyPencil_apply`,
  `Matrix.conjTranspose_uncertaintyPencil`, `Matrix.uncertaintyPencil_inj`,
  `Matrix.isHermitian_uncertaintyPencil_iff`, `Matrix.uncertaintyPencil_mul_mul_transpose`,
  `Matrix.uncertaintyPencil_transpose_mul_mul`, `Matrix.posSemidef_uncertaintyPencil_transpose_iff`,
  `Matrix.posSemidef_uncertaintyPencil_mul_mul_transpose_iff`,
  `Matrix.posSemidef_uncertaintyPencil_transpose_mul_mul_iff`.
- `Matrix.uncertaintyPencil_williamsonDiag_posSemidef_iff`,
  `Matrix.PosDef.uncertaintyPencil_posSemidef_iff`, `Matrix.posDef_of_uncertaintyPencil_posSemidef`,
  `Matrix.IsSymm.posDef_of_uncertaintyPencil_posSemidef`, `Matrix.uncertaintyPencil_posSemidef_iff`,
  `Matrix.IsSymm.uncertaintyPencil_posSemidef_iff`, `Matrix.uncertaintyPencil_one_posSemidef`,
  `Matrix.uncertaintyPencil_posSemidef_add_posSemidef`,
  `Matrix.det_ge_one_of_uncertaintyPencil_posSemidef`,
  `Matrix.PosDef.det_eq_one_iff_of_uncertaintyPencil_posSemidef`,
  `Matrix.two_mul_le_trace_of_uncertaintyPencil_posSemidef`.
- `Matrix.continuous_posDef_rpow`, `Matrix.continuous_symplecticEigenvalues`,
  `Matrix.PosDef.symplecticEigenvalues_eq_eigenvalues₀_symplecticHermitian`,
  `Matrix.continuous_symplecticEigenvalues_comp`,
  `Matrix.exists_posDef_uncertaintyPencil_posSemidef_fin_two`,
  `Matrix.exists_posDef_not_uncertaintyPencil_posSemidef_fin_one`.
-/

public section

noncomputable section

open Finset Module Polynomial
open scoped BigOperators ComplexOrder MatrixOrder

namespace Matrix

/-! ### 1. Symplectic Uncertainty Pencil and Congruence Covariance -/

section UncertaintyPencil

variable {n : ℕ}

private lemma conjTranspose_map_ofReal {ι κ : Type*} (B : Matrix ι κ ℝ) :
    (B.map Complex.ofReal)ᴴ = Bᵀ.map Complex.ofReal := by
  ext i j; simp [conjTranspose_apply, RCLike.star_def]

private lemma map_ofReal_mul {ι κ μ : Type*} [Fintype κ] (X : Matrix ι κ ℝ) (Y : Matrix κ μ ℝ) :
    (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_ofReal_one {ι : Type*} [DecidableEq ι] :
    (1 : Matrix ι ι ℝ).map Complex.ofReal = 1 := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private lemma map_ofReal_neg {ι κ : Type*} (B : Matrix ι κ ℝ) :
    (-B).map Complex.ofReal = -(B.map Complex.ofReal) := by
  ext i j; simp

private lemma isUnit_map_ofReal_of_mem_symplecticGroup
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M ∈ Matrix.symplecticGroup (Fin n) ℝ) :
    IsUnit (M.map Complex.ofReal) := by
  have hu : IsUnit M.det := SymplecticGroup.symplectic_det hM
  refine isUnit_iff_exists.mpr ⟨M⁻¹.map Complex.ofReal, ?_, ?_⟩
  · rw [← map_ofReal_mul, Matrix.mul_nonsing_inv M hu, map_ofReal_one]
  · rw [← map_ofReal_mul, Matrix.nonsing_inv_mul M hu, map_ofReal_one]

/-- The symplectic uncertainty pencil $A + i J_n \in M_{2n}(\mathbb{C})$ associated with a
`2n × 2n` real matrix `A` indexed by `Fin n ⊕ Fin n` (Simon, Sudarshan & Mukunda 1994; Arvind,
Dutta, Mukunda & Simon 1995; Serafini 2017). -/
def uncertaintyPencil (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  A.map Complex.ofReal + Complex.I • (symplecticJ n).map Complex.ofReal

/-- Definitional expansion of `Matrix.uncertaintyPencil`. -/
theorem uncertaintyPencil_def (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    A.uncertaintyPencil =
      A.map Complex.ofReal + Complex.I • (symplecticJ n).map Complex.ofReal := by
  rw [uncertaintyPencil]

@[simp, grind =]
theorem uncertaintyPencil_apply (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (x y : Fin n ⊕ Fin n) :
    A.uncertaintyPencil x y = (A x y : ℂ) + Complex.I * (symplecticJ n x y : ℂ) := by
  simp [uncertaintyPencil]

/-- Conjugate transpose of `Matrix.uncertaintyPencil`: `(A + i J_n)ᴴ = Aᵀ + i J_n`. -/
@[simp, grind =]
theorem conjTranspose_uncertaintyPencil (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    A.uncertaintyPencilᴴ = Aᵀ.uncertaintyPencil := by
  rw [uncertaintyPencil_def, uncertaintyPencil_def, conjTranspose_add, conjTranspose_smul,
    conjTranspose_map_ofReal, conjTranspose_map_ofReal, symplecticJ_transpose, map_ofReal_neg]
  simp [RCLike.star_def]

@[simp]
theorem uncertaintyPencil_inj {A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    A.uncertaintyPencil = B.uncertaintyPencil ↔ A = B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  ext x y; simpa [uncertaintyPencil_apply] using congrArg (fun M ↦ Complex.re (M x y)) h

/-- `A.uncertaintyPencil` is Hermitian over `ℂ` if and only if `A` is symmetric over `ℝ`. -/
@[simp]
theorem isHermitian_uncertaintyPencil_iff {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    A.uncertaintyPencil.IsHermitian ↔ A.IsSymm := by
  rw [IsHermitian, conjTranspose_uncertaintyPencil, uncertaintyPencil_inj, IsSymm]

/-- Outer symplectic congruence of `Matrix.uncertaintyPencil`: for
`M ∈ Matrix.symplecticGroup (Fin n) ℝ`, `(M * A * Mᵀ).uncertaintyPencil` equals the complex
Hermitian congruence `M_ℂ * A.uncertaintyPencil * M_ℂᴴ`. -/
@[simp]
theorem uncertaintyPencil_mul_mul_transpose {A M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M ∈ Matrix.symplecticGroup (Fin n) ℝ) :
    (M * A * Mᵀ).uncertaintyPencil =
      M.map Complex.ofReal * A.uncertaintyPencil * (M.map Complex.ofReal)ᴴ := by
  rw [uncertaintyPencil_def, uncertaintyPencil_def, conjTranspose_map_ofReal, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← map_ofReal_mul, ← map_ofReal_mul,
    ← map_ofReal_mul, ← map_ofReal_mul, mem_symplecticGroup_iff_mul_symplecticJ_mul_transpose.mp hM]

/-- Inner symplectic congruence of `Matrix.uncertaintyPencil`: for
`M ∈ Matrix.symplecticGroup (Fin n) ℝ`, `(Mᵀ * A * M).uncertaintyPencil` equals the complex
Hermitian congruence `M_ℂᴴ * A.uncertaintyPencil * M_ℂ`. -/
@[simp]
theorem uncertaintyPencil_transpose_mul_mul {A M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M ∈ Matrix.symplecticGroup (Fin n) ℝ) :
    (Mᵀ * A * M).uncertaintyPencil =
      (M.map Complex.ofReal)ᴴ * A.uncertaintyPencil * M.map Complex.ofReal := by
  rw [uncertaintyPencil_def, uncertaintyPencil_def, conjTranspose_map_ofReal, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← map_ofReal_mul, ← map_ofReal_mul,
    ← map_ofReal_mul, ← map_ofReal_mul, mem_symplecticGroup_iff_transpose_mul_symplecticJ_mul.mp hM]

@[simp]
theorem posSemidef_uncertaintyPencil_transpose_iff
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    Aᵀ.uncertaintyPencil.PosSemidef ↔ A.uncertaintyPencil.PosSemidef := by
  rw [← conjTranspose_uncertaintyPencil, posSemidef_conjTranspose_iff]

/-- Outer congruence by `M ∈ Matrix.symplecticGroup (Fin n) ℝ` preserves positive semidefiniteness
of `Matrix.uncertaintyPencil`. -/
theorem posSemidef_uncertaintyPencil_mul_mul_transpose_iff
    {A M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M ∈ Matrix.symplecticGroup (Fin n) ℝ) :
    (M * A * Mᵀ).uncertaintyPencil.PosSemidef ↔ A.uncertaintyPencil.PosSemidef := by
  rw [uncertaintyPencil_mul_mul_transpose hM, ← star_eq_conjTranspose]
  exact IsUnit.posSemidef_star_right_conjugate_iff (isUnit_map_ofReal_of_mem_symplecticGroup hM)

/-- Inner congruence by `M ∈ Matrix.symplecticGroup (Fin n) ℝ` preserves positive semidefiniteness
of `Matrix.uncertaintyPencil`. -/
theorem posSemidef_uncertaintyPencil_transpose_mul_mul_iff
    {A M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M ∈ Matrix.symplecticGroup (Fin n) ℝ) :
    (Mᵀ * A * M).uncertaintyPencil.PosSemidef ↔ A.uncertaintyPencil.PosSemidef := by
  rw [uncertaintyPencil_transpose_mul_mul hM, ← star_eq_conjTranspose]
  exact IsUnit.posSemidef_star_left_conjugate_iff (isUnit_map_ofReal_of_mem_symplecticGroup hM)

end UncertaintyPencil

/-! ### 2. Robertson--Schrödinger / Simon--Sudarshan--Mukunda Uncertainty Principle -/

section SymplecticUncertaintyPrinciple

variable {n : ℕ}

private lemma complex_ofReal_nonneg_iff {r : ℝ} : (0 : ℂ) ≤ (r : ℂ) ↔ 0 ≤ r := by
  simp [Complex.le_def]

private lemma complex_mode_quadratic_eq (r : ℝ) (a b : ℂ) :
    star a * ((r : ℂ) * a + Complex.I * b) + star b * ((r : ℂ) * b - Complex.I * a) =
      (((r - 1) * (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2) +
        (a.re - b.im) ^ 2 + (a.im + b.re) ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext <;> · simp [RCLike.star_def, sq]; ring

private lemma williamsonDiag_uncertaintyPencil_quadratic (d : Fin n → ℝ) (z : Fin n ⊕ Fin n → ℂ) :
    star z ⬝ᵥ ((williamsonDiag d).uncertaintyPencil *ᵥ z) =
      ((∑ i : Fin n, ((d i - 1) * ((z (Sum.inl i)).re ^ 2 + (z (Sum.inl i)).im ^ 2 +
          (z (Sum.inr i)).re ^ 2 + (z (Sum.inr i)).im ^ 2) +
        ((z (Sum.inl i)).re - (z (Sum.inr i)).im) ^ 2 +
        ((z (Sum.inl i)).im + (z (Sum.inr i)).re) ^ 2) : ℝ) : ℂ) := by
  have hmul_inl : ∀ i : Fin n, ((williamsonDiag d).uncertaintyPencil *ᵥ z) (Sum.inl i) =
      (d i : ℂ) * z (Sum.inl i) + Complex.I * z (Sum.inr i) := fun i ↦ by
    simp [mulVec, dotProduct, Fintype.sum_sum_type, uncertaintyPencil_apply, williamsonDiag_def,
      symplecticJ_def, diagonal_apply, Matrix.one_apply, apply_ite]
  have hmul_inr : ∀ i : Fin n, ((williamsonDiag d).uncertaintyPencil *ᵥ z) (Sum.inr i) =
      (d i : ℂ) * z (Sum.inr i) - Complex.I * z (Sum.inl i) := fun i ↦ by
    simp [mulVec, dotProduct, Fintype.sum_sum_type, uncertaintyPencil_apply, williamsonDiag_def,
      symplecticJ_def, diagonal_apply, Matrix.one_apply, apply_ite, sub_eq_add_neg, add_comm]
  rw [dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.star_apply, hmul_inl, hmul_inr]
  exact complex_mode_quadratic_eq (d i) (z (Sum.inl i)) (z (Sum.inr i))

/-- **Diagonal Symplectic Uncertainty Criterion**: for any `d : Fin n → ℝ`, the uncertainty pencil
of `williamsonDiag d` is positive semidefinite if and only if `1 ≤ d i` for all `i : Fin n`. -/
@[simp]
theorem uncertaintyPencil_williamsonDiag_posSemidef_iff {d : Fin n → ℝ} :
    (williamsonDiag d).uncertaintyPencil.PosSemidef ↔ ∀ i : Fin n, 1 ≤ d i := by
  have hHerm : (williamsonDiag d).uncertaintyPencil.IsHermitian :=
    isHermitian_uncertaintyPencil_iff.mpr (williamsonDiag_transpose d)
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hquad⟩ i ↦ ?_, fun hd ↦ ⟨hHerm, fun z ↦ ?_⟩⟩
  · classical
    let z : Fin n ⊕ Fin n → ℂ := Sum.elim (Pi.single i 1) (Pi.single i Complex.I)
    have hz := hquad z
    rw [williamsonDiag_uncertaintyPencil_quadratic, complex_ofReal_nonneg_iff] at hz
    have hsum : (∑ j : Fin n, ((d j - 1) * ((z (Sum.inl j)).re ^ 2 + (z (Sum.inl j)).im ^ 2 +
          (z (Sum.inr j)).re ^ 2 + (z (Sum.inr j)).im ^ 2) +
        ((z (Sum.inl j)).re - (z (Sum.inr j)).im) ^ 2 +
        ((z (Sum.inl j)).im + (z (Sum.inr j)).re) ^ 2)) = 2 * (d i - 1) := by
      rw [Finset.sum_eq_single i]
      · simp [z]; ring
      · intro j _ hji; simp [z, Pi.single_eq_of_ne hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    linarith
  · rw [williamsonDiag_uncertaintyPencil_quadratic, complex_ofReal_nonneg_iff]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hdi : 0 ≤ d i - 1 := sub_nonneg.mpr (hd i)
    positivity

/-- **Robertson--Schrödinger / Simon--Sudarshan--Mukunda Uncertainty Principle** (positive definite
form): for a positive definite `2n × 2n` real matrix `A`, `A.uncertaintyPencil` is positive
semidefinite if and only if every symplectic eigenvalue of `A` satisfies `1 ≤ d_i(A)`. -/
theorem PosDef.uncertaintyPencil_posSemidef_iff
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef) :
    A.uncertaintyPencil.PosSemidef ↔ ∀ i : Fin n, 1 ≤ hA.symplecticEigenvalues i := by
  rw [← posSemidef_uncertaintyPencil_transpose_mul_mul_iff hA.williamsonMatrix_mem_symplecticGroup,
    hA.transpose_williamsonMatrix_mul_mul, uncertaintyPencil_williamsonDiag_posSemidef_iff]

private lemma dotProduct_symplecticJ_mulVec_comm (x y : Fin n ⊕ Fin n → ℝ) :
    y ⬝ᵥ (symplecticJ n *ᵥ x) = -(x ⬝ᵥ (symplecticJ n *ᵥ y)) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, symplecticJ_transpose, neg_mulVec, neg_dotProduct,
    dotProduct_comm]

private lemma re_uncertaintyPencil_quadratic (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (x y : Fin n ⊕ Fin n → ℝ) :
    RCLike.re (star (fun k ↦ (x k : ℂ) + Complex.I * (y k : ℂ)) ⬝ᵥ
      (A.uncertaintyPencil *ᵥ (fun k ↦ (x k : ℂ) + Complex.I * (y k : ℂ)))) =
      x ⬝ᵥ (A *ᵥ x) + y ⬝ᵥ (A *ᵥ y) - 2 * (x ⬝ᵥ (symplecticJ n *ᵥ y)) := by
  set z : Fin n ⊕ Fin n → ℂ := fun k ↦ (x k : ℂ) + Complex.I * (y k : ℂ)
  have hmul : ∀ j, (A.uncertaintyPencil *ᵥ z) j =
      (((A *ᵥ x) j - (symplecticJ n *ᵥ y) j : ℝ) : ℂ) +
        Complex.I * (((A *ᵥ y) j + (symplecticJ n *ᵥ x) j : ℝ) : ℂ) := fun j ↦ by
    simp only [mulVec, dotProduct, uncertaintyPencil_apply, z, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by apply Complex.ext <;> simp
  have hdot : RCLike.re (star z ⬝ᵥ (A.uncertaintyPencil *ᵥ z)) =
      x ⬝ᵥ (A *ᵥ x) - x ⬝ᵥ (symplecticJ n *ᵥ y) +
        y ⬝ᵥ (A *ᵥ y) + y ⬝ᵥ (symplecticJ n *ᵥ x) := by
    change Complex.re (star z ⬝ᵥ (A.uncertaintyPencil *ᵥ z)) = _
    simp only [dotProduct, Pi.star_apply, hmul, z, RCLike.star_def, Complex.re_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp; ring
  rw [hdot, dotProduct_symplecticJ_mulVec_comm]; ring

/-- Every symmetric real matrix whose uncertainty pencil is positive semidefinite is strictly
positive definite (Simon, Sudarshan & Mukunda 1994). -/
theorem IsSymm.posDef_of_uncertaintyPencil_posSemidef
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.IsSymm)
    (h : A.uncertaintyPencil.PosSemidef) : A.PosDef := by
  have hquad_nonneg : ∀ v : Fin n ⊕ Fin n → ℝ, 0 ≤ v ⬝ᵥ (A *ᵥ v) := fun v ↦ by
    let y0 : Fin n ⊕ Fin n → ℝ := 0
    have hre := h.re_dotProduct_nonneg (fun k ↦ (v k : ℂ) + Complex.I * (y0 k : ℂ))
    rw [re_uncertaintyPencil_quadratic A v y0] at hre; simpa [y0] using hre
  have hpsd : A.PosSemidef := PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr hA) fun v ↦ by simpa using hquad_nonneg v
  refine posDef_iff_posSemidef_and_mulVec_injective.mpr ⟨hpsd, fun v₁ v₂ hv₁₂ ↦ ?_⟩
  set v : Fin n ⊕ Fin n → ℝ := v₁ - v₂
  have hAv : A *ᵥ v = 0 := by rw [mulVec_sub, hv₁₂, sub_self]
  set w : Fin n ⊕ Fin n → ℝ := symplecticJ n *ᵥ v
  set S : ℝ := v ⬝ᵥ v
  set C : ℝ := w ⬝ᵥ (A *ᵥ w)
  have hC : 0 ≤ C := hquad_nonneg w
  set t : ℝ := -S / (C + 1)
  have hre := h.re_dotProduct_nonneg (fun k ↦ (v k : ℂ) + Complex.I * ((t • w) k : ℂ))
  rw [re_uncertaintyPencil_quadratic A v (t • w)] at hre
  have hJw : symplecticJ n *ᵥ (t • w) = -(t • v) := by
    rw [mulVec_smul, mulVec_mulVec, symplecticJ_mul_symplecticJ, neg_mulVec, one_mulVec, smul_neg]
  have hyAy : (t • w) ⬝ᵥ (A *ᵥ (t • w)) = t ^ 2 * C := by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  have hxJy : v ⬝ᵥ (symplecticJ n *ᵥ (t • w)) = -(t * S) := by
    rw [hJw, dotProduct_neg, dotProduct_smul, smul_eq_mul]
  rw [hAv, dotProduct_zero, zero_add, hyAy, hxJy] at hre
  have ht_eq : (C + 1) * t = -S := mul_div_cancel₀ (-S) (by linarith)
  have hmul : 0 ≤ (C + 1) ^ 2 * (t ^ 2 * C - 2 * -(t * S)) := mul_nonneg (sq_nonneg _) hre
  have hid : (C + 1) ^ 2 * (t ^ 2 * C - 2 * -(t * S)) =
      ((C + 1) * t) ^ 2 * C + 2 * ((C + 1) * t) * (C + 1) * S := by ring
  rw [hid, ht_eq] at hmul
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp
    (by nlinarith [sq_nonneg S, mul_nonneg (sq_nonneg S) hC]))

/-- Any real matrix whose uncertainty pencil is positive semidefinite is symmetric and strictly
positive definite. -/
theorem posDef_of_uncertaintyPencil_posSemidef {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (h : A.uncertaintyPencil.PosSemidef) : A.PosDef :=
  (isHermitian_uncertaintyPencil_iff.mp h.isHermitian).posDef_of_uncertaintyPencil_posSemidef h

/-- **Robertson--Schrödinger / Simon--Sudarshan--Mukunda Uncertainty Principle** (symmetric form):
for a symmetric `2n × 2n` real matrix `A`, `A.uncertaintyPencil` is positive semidefinite if and
only if `A` is positive definite and every symplectic eigenvalue satisfies `1 ≤ d_i(A)`. -/
theorem IsSymm.uncertaintyPencil_posSemidef_iff {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hA : A.IsSymm) :
    A.uncertaintyPencil.PosSemidef ↔
      ∃ hpos : A.PosDef, ∀ i : Fin n, 1 ≤ hpos.symplecticEigenvalues i :=
  ⟨fun h ↦ let hpos := hA.posDef_of_uncertaintyPencil_posSemidef h
    ⟨hpos, hpos.uncertaintyPencil_posSemidef_iff.mp h⟩,
   fun ⟨hpos, hd⟩ ↦ hpos.uncertaintyPencil_posSemidef_iff.mpr hd⟩

/-- Unconditional form of the symplectic uncertainty principle: `A.uncertaintyPencil` is positive
semidefinite if and only if `A` is positive definite and `1 ≤ d_i(A)` for all `i : Fin n`. -/
theorem uncertaintyPencil_posSemidef_iff {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    A.uncertaintyPencil.PosSemidef ↔
      ∃ hpos : A.PosDef, ∀ i : Fin n, 1 ≤ hpos.symplecticEigenvalues i :=
  ⟨fun h ↦ (isHermitian_uncertaintyPencil_iff.mp h.isHermitian).uncertaintyPencil_posSemidef_iff.mp
    h, fun ⟨hpos, hd⟩ ↦ hpos.uncertaintyPencil_posSemidef_iff.mpr hd⟩

/-- Vacuum covariance matrix: the identity matrix `1` has a positive semidefinite uncertainty
pencil. -/
theorem uncertaintyPencil_one_posSemidef :
    (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).uncertaintyPencil.PosSemidef := by
  rw [← williamsonDiag_one, uncertaintyPencil_williamsonDiag_posSemidef_iff]; exact fun _ ↦ le_rfl

private lemma posSemidef_map_ofReal {ι : Type*} [Finite ι] {B : Matrix ι ι ℝ} (hB : B.PosSemidef) :
    (B.map Complex.ofReal).PosSemidef := by
  classical
  have := Fintype.ofFinite ι
  have hsqrt : B = CFC.sqrt B * CFC.sqrt B := (CFC.sqrt_mul_sqrt_self B hB.nonneg).symm
  have hsymm : (CFC.sqrt B)ᵀ = CFC.sqrt B := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  have hmap : B.map Complex.ofReal =
      ((CFC.sqrt B).map Complex.ofReal)ᴴ * (CFC.sqrt B).map Complex.ofReal := by
    conv_lhs => rw [hsqrt]
    rw [map_ofReal_mul, conjTranspose_map_ofReal, hsymm]
  rw [hmap]; exact posSemidef_conjTranspose_mul_self _

/-- Classical noise stability: adding a real positive semidefinite matrix `B` preserves positive
semidefiniteness of `Matrix.uncertaintyPencil`. -/
theorem uncertaintyPencil_posSemidef_add_posSemidef
    {A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hA : A.uncertaintyPencil.PosSemidef) (hB : B.PosSemidef) :
    (A + B).uncertaintyPencil.PosSemidef := by
  have hadd : (A + B).uncertaintyPencil = A.uncertaintyPencil + B.map Complex.ofReal := by
    ext x y; simp [uncertaintyPencil_apply, add_right_comm]
  rw [hadd]; exact hA.add (posSemidef_map_ofReal hB)

private lemma real_one_le_prod {α : Type*} (s : Finset α) {f : α → ℝ} (hf : ∀ a ∈ s, 1 ≤ f a) :
    1 ≤ ∏ a ∈ s, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      nlinarith [hf a (Finset.mem_insert_self a s),
        ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

private lemma real_prod_eq_one_iff_of_one_le {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ s, 1 ≤ f a) : (∏ a ∈ s, f a) = 1 ↔ ∀ a ∈ s, f a = 1 := by
  classical
  refine ⟨?_, fun h ↦ Finset.prod_eq_one h⟩
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      intro hprod b hb
      have hs_ge : ∀ c ∈ s, 1 ≤ f c := fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)
      have ha1 := hf a (Finset.mem_insert_self a s)
      have hs1 := real_one_le_prod s hs_ge
      rcases Finset.mem_insert.mp hb with rfl | hbs
      · nlinarith
      · exact ih hs_ge (by nlinarith) b hbs

/-- **Determinant Uncertainty Inequality**: every real matrix `A` with positive semidefinite
uncertainty pencil satisfies `1 ≤ A.det`. -/
theorem det_ge_one_of_uncertaintyPencil_posSemidef {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (h : A.uncertaintyPencil.PosSemidef) : 1 ≤ A.det := by
  obtain ⟨hpos, hd⟩ := uncertaintyPencil_posSemidef_iff.mp h
  rw [hpos.det_eq_prod_symplecticEigenvalues_sq]
  exact real_one_le_prod Finset.univ fun i _ ↦ by nlinarith [hd i]

/-- **Minimum-Uncertainty (Pure Gaussian) Characterization**: for `A` positive definite with
`A.uncertaintyPencil.PosSemidef`, `A.det = 1` holds iff every symplectic eigenvalue equals `1`. -/
theorem PosDef.det_eq_one_iff_of_uncertaintyPencil_posSemidef
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef)
    (h : A.uncertaintyPencil.PosSemidef) :
    A.det = 1 ↔ ∀ i : Fin n, hA.symplecticEigenvalues i = 1 := by
  have hd : ∀ i : Fin n, 1 ≤ hA.symplecticEigenvalues i := hA.uncertaintyPencil_posSemidef_iff.mp h
  have hsq : ∀ i ∈ (Finset.univ : Finset (Fin n)), 1 ≤ hA.symplecticEigenvalues i ^ 2 :=
    fun i _ ↦ by nlinarith [hd i]
  rw [hA.det_eq_prod_symplecticEigenvalues_sq]
  refine ⟨fun hdet i ↦ ?_, fun heq ↦ Finset.prod_eq_one fun i _ ↦ by rw [heq i, one_pow]⟩
  nlinarith [(real_prod_eq_one_iff_of_one_le Finset.univ hsq).mp hdet i (Finset.mem_univ i), hd i]

/-- **Trace Energy Uncertainty Inequality**: every `2n × 2n` real matrix `A` with positive
semidefinite uncertainty pencil satisfies `(2 * n : ℝ) ≤ A.trace`. -/
theorem two_mul_le_trace_of_uncertaintyPencil_posSemidef
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (h : A.uncertaintyPencil.PosSemidef) :
    (2 * n : ℝ) ≤ A.trace := by
  obtain ⟨hpos, hd⟩ := uncertaintyPencil_posSemidef_iff.mp h
  have hsum : (n : ℝ) ≤ ∑ i : Fin n, hpos.symplecticEigenvalues i := by
    calc (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
      _ ≤ ∑ i : Fin n, hpos.symplecticEigenvalues i := Finset.sum_le_sum fun i _ ↦ hd i
  linarith [hpos.two_mul_sum_symplecticEigenvalues_le_trace]

end SymplecticUncertaintyPrinciple

/-! ### 3. Continuity of Ordered Symplectic Eigenvalues -/

section Continuity

private lemma eq_of_antitone_of_multiset_map_eq {m : ℕ} {f₁ f₂ : Fin m → ℝ}
    (hf₁ : Antitone f₁) (hf₂ : Antitone f₂)
    (hm : Multiset.map f₁ Finset.univ.val = Multiset.map f₂ Finset.univ.val) : f₁ = f₂ := by
  have hle : ∀ {g₁ g₂ : Fin m → ℝ}, Antitone g₁ → Antitone g₂ →
      Multiset.map g₁ Finset.univ.val = Multiset.map g₂ Finset.univ.val → g₁ ≤ g₂ := by
    intro g₁ g₂ hg₁ hg₂ hmap k
    by_contra! hlt
    have hcp := congrArg (Multiset.countP (g₁ k ≤ ·)) hmap
    have hcard_eq : ∀ g : Fin m → ℝ,
        Multiset.countP (g₁ k ≤ ·) (Multiset.map g Finset.univ.val) =
          #{i : Fin m | g₁ k ≤ g i} := fun g ↦ by rw [Multiset.countP_map]; rfl
    rw [hcard_eq, hcard_eq] at hcp
    have hlow : k.val + 1 ≤ #{i : Fin m | g₁ k ≤ g₁ i} := by
      calc k.val + 1 = #(Finset.Iic k) := by simp
        _ ≤ #{i : Fin m | g₁ k ≤ g₁ i} := Finset.card_le_card fun i hi ↦ by
            simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact hg₁ hi
    have hhigh : #{i : Fin m | g₁ k ≤ g₂ i} ≤ k.val := by
      calc #{i : Fin m | g₁ k ≤ g₂ i} ≤ #(Finset.Iio k) := Finset.card_le_card fun i hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio] at hi ⊢
            by_contra! hki; exact not_lt_of_ge (hi.trans (hg₂ hki)) hlt
        _ = k.val := by simp
    omega
  exact le_antisymm (hle hf₁ hf₂ hm) (hle hf₂ hf₁ hm.symm)

/-- Nonnegative real matrix powers `A ↦ A.1 ^ s` (`0 ≤ s`) are continuous on the positive definite
cone `{A : Matrix ι ι ℝ // A.PosDef}` in the entrywise topology. -/
theorem continuous_posDef_rpow {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℝ} (hs : 0 ≤ s) :
    Continuous (fun A : {A : Matrix ι ι ℝ // A.PosDef} ↦ A.1 ^ s) := by
  have hcfc : Continuous (fun A : {A : Matrix ι ι ℝ // A.PosDef} ↦ cfc (fun x : ℝ ↦ x ^ s) A.1) :=
    (TauCeti.continuousOn_matrix_cfc (n := ι) (𝕜 := ℝ)
      (Real.continuous_rpow_const hs)).comp_continuous continuous_subtype_val
      fun A ↦ A.2.isHermitian
  exact hcfc.congr fun A ↦ (CFC.rpow_eq_cfc_real A.2.posSemidef.nonneg).symm

/-- **Spectral Identification of Symplectic Eigenvalues**: for every positive definite `A` and
`i : Fin n`, `hA.symplecticEigenvalues i` equals the `i.rev`-th largest Hermitian eigenvalue
`eigenvalues₀` of `Matrix.symplecticHermitian A`. -/
theorem PosDef.symplecticEigenvalues_eq_eigenvalues₀_symplecticHermitian {n : ℕ}
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef) (i : Fin n) :
    hA.symplecticEigenvalues i =
      hA.isHermitian_symplecticHermitian.eigenvalues₀
        ⟨i.rev.val, by rw [Fintype.card_sum, Fintype.card_fin]; omega⟩ := by
  set H := symplecticHermitian A
  set hH := hA.isHermitian_symplecticHermitian
  set d := hA.symplecticEigenvalues
  have hcard : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by
    rw [Fintype.card_sum, Fintype.card_fin, two_mul]
  let castEquiv : Fin (2 * n) ≃ Fin (Fintype.card (Fin n ⊕ Fin n)) := finCongr hcard.symm
  let f₁ : Fin (2 * n) → ℝ := hH.eigenvalues₀ ∘ castEquiv
  have hf₁_anti : Antitone f₁ := fun j₁ j₂ hj ↦
    hH.eigenvalues₀_antitone (by simpa [castEquiv] using hj)
  let sumEquiv : Fin (2 * n) ≃ Fin n ⊕ Fin n :=
    { toFun := fun k ↦ if hk : k.val < n then Sum.inl (⟨k.val, hk⟩ : Fin n).rev
        else Sum.inr ⟨k.val - n, by omega⟩
      invFun := Sum.elim (fun j ↦ ⟨j.rev.val, by omega⟩) (fun j ↦ ⟨n + j.val, by omega⟩)
      left_inv := fun k ↦ by
        by_cases hk : k.val < n
        · simp only [hk, ↓reduceDIte, Sum.elim_inl]; ext; dsimp [Fin.rev]; omega
        · simp only [hk, ↓reduceDIte, Sum.elim_inr]; ext; dsimp; omega
      right_inv := by
        rintro (j | j)
        · have hlt : j.rev.val < n := j.rev.isLt
          simp only [Sum.elim_inl, hlt, ↓reduceDIte, Sum.inl.injEq]; ext; dsimp [Fin.rev]; omega
        · have hnot : ¬ (n + j.val < n) := by omega
          simp only [Sum.elim_inr, hnot, ↓reduceDIte, Sum.inr.injEq]; ext; dsimp; omega }
  let pm : Fin n ⊕ Fin n → ℝ := Sum.elim d (fun j ↦ -d j)
  let f₂ : Fin (2 * n) → ℝ := pm ∘ sumEquiv
  have hf₂_anti : Antitone f₂ := by
    intro k₁ k₂ hk
    by_cases hk₁ : k₁.val < n <;> by_cases hk₂ : k₂.val < n
    · simp only [f₂, pm, Function.comp_apply, sumEquiv, Equiv.coe_fn_mk, hk₁, hk₂, ↓reduceDIte,
        Sum.elim_inl]
      exact hA.symplecticEigenvalues_mono (Fin.rev_le_rev.mpr (Fin.mk_le_mk.mpr hk))
    · simp only [f₂, pm, Function.comp_apply, sumEquiv, Equiv.coe_fn_mk, hk₁, hk₂, ↓reduceDIte,
        Sum.elim_inl, Sum.elim_inr]
      linarith [hA.symplecticEigenvalues_pos ⟨k₂.val - n, by omega⟩,
        hA.symplecticEigenvalues_pos (⟨k₁.val, hk₁⟩ : Fin n).rev]
    · omega
    · simp only [f₂, pm, Function.comp_apply, sumEquiv, Equiv.coe_fn_mk, hk₁, hk₂, ↓reduceDIte,
        Sum.elim_inr, neg_le_neg_iff]
      exact hA.symplecticEigenvalues_mono (Fin.mk_le_mk.mpr (by omega))
  have hms₁ : H.charpoly.roots.map Complex.re = Multiset.map f₁ Finset.univ.val := by
    rw [hH.roots_charpoly_eq_eigenvalues₀, Multiset.map_map]
    have hre : Complex.re ∘ (RCLike.ofReal (K := ℂ) ∘ hH.eigenvalues₀) = hH.eigenvalues₀ :=
      funext fun _ ↦ Complex.ofReal_re _
    have huniv : Finset.univ.val.map castEquiv =
        (Finset.univ : Finset (Fin (Fintype.card (Fin n ⊕ Fin n)))).val := by
      simpa only [Finset.map_val, Equiv.coe_toEmbedding] using
        congrArg Finset.val (Finset.map_univ_equiv castEquiv)
    rw [hre, ← huniv, Multiset.map_map]
  have hms₂ : H.charpoly.roots.map Complex.re = Multiset.map f₂ Finset.univ.val := by
    have hcp : H.charpoly = ∏ x : Fin n ⊕ Fin n, (X - C (pm x : ℂ)) := by
      rw [hA.charpoly_symplecticHermitian, Fintype.prod_sum_type, Finset.prod_mul_distrib]
      congr 1; exact Finset.prod_congr rfl fun j _ ↦ by simp [d, pm, sub_neg_eq_add]
    have hne : (∏ x : Fin n ⊕ Fin n, (X - C (pm x : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x _ ↦ Polynomial.X_sub_C_ne_zero _
    rw [hcp, Polynomial.roots_prod (fun x : Fin n ⊕ Fin n ↦ X - C (pm x : ℂ)) Finset.univ hne]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.map_map]
    have hre : ((fun z : ℂ ↦ z.re) ∘ fun x : Fin n ⊕ Fin n ↦ (pm x : ℂ)) = pm :=
      funext fun _ ↦ Complex.ofReal_re _
    have huniv : Finset.univ.val.map sumEquiv =
        (Finset.univ : Finset (Fin n ⊕ Fin n)).val := by
      simpa only [Finset.map_val, Equiv.coe_toEmbedding] using
        congrArg Finset.val (Finset.map_univ_equiv sumEquiv)
    rw [hre, ← huniv, Multiset.map_map]
  have hfeq : f₁ = f₂ :=
    eq_of_antitone_of_multiset_map_eq hf₁_anti hf₂_anti (hms₁.symm.trans hms₂)
  have hi := congrFun hfeq ⟨i.rev.val, by omega⟩
  simp only [f₁, f₂, pm, Function.comp_apply, sumEquiv, Equiv.coe_fn_mk, i.rev.isLt, ↓reduceDIte,
    Sum.elim_inl, Fin.eta, Fin.rev_rev, castEquiv, finCongr_apply, Fin.cast_mk] at hi
  exact hi.symm

/-- **Continuity of Ordered Symplectic Eigenvalues** (Bhatia & Jain 2015, Theorem 7): the ordered
symplectic eigenvalue map `A ↦ A.2.symplecticEigenvalues` is continuous on the positive definite
cone `{A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ // A.PosDef}`. -/
theorem continuous_symplecticEigenvalues {n : ℕ} :
    Continuous (fun A : {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ // A.PosDef} ↦
      A.2.symplecticEigenvalues) := by
  have hmap : Continuous (fun B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ ↦
      B.map Complex.ofReal) :=
    continuous_matrix fun x y ↦ Complex.continuous_ofReal.comp (continuous_id.matrix_elem x y)
  have hhalf := hmap.comp
    (continuous_posDef_rpow (ι := Fin n ⊕ Fin n) (by positivity : (0 : ℝ) ≤ 1 / 2))
  have hH_cont : Continuous
      (fun A : {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ // A.PosDef} ↦
        (⟨symplecticHermitian A.1, A.2.isHermitian_symplecticHermitian⟩ :
          {H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ // H.IsHermitian})) :=
    Continuous.subtype_mk
      ((((hhalf.mul continuous_const).mul hhalf).const_smul Complex.I).congr fun A ↦
        (symplecticHermitian_def A.1).symm) _
  refine continuous_pi fun i ↦ ?_
  let idx : Fin (Fintype.card (Fin n ⊕ Fin n)) :=
    ⟨i.rev.val, by rw [Fintype.card_sum, Fintype.card_fin]; omega⟩
  exact (((continuous_apply idx).comp Matrix.continuous_eigenvalues₀).comp hH_cont).congr fun A ↦
    (A.2.symplecticEigenvalues_eq_eigenvalues₀_symplecticHermitian i).symm

/-- Composition form of `Matrix.continuous_symplecticEigenvalues` for any continuous positive
definite matrix family on an arbitrary topological space `X`. -/
theorem continuous_symplecticEigenvalues_comp {X : Type*} [TopologicalSpace X] {n : ℕ}
    {f : X → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hf : Continuous f)
    (hpos : ∀ x, (f x).PosDef) :
    Continuous (fun x ↦ (hpos x).symplecticEigenvalues) :=
  continuous_symplecticEigenvalues.comp (hf.subtype_mk hpos)

end Continuity

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete `4 × 4` (`Fin 2 ⊕ Fin 2`) non-diagonal positive definite matrix `A` not commuting
with `symplecticJ 2` whose uncertainty pencil is positive semidefinite and whose ordered symplectic
eigenvalues are `1` and `2`. -/
theorem exists_posDef_uncertaintyPencil_posSemidef_fin_two :
    ∃ (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (hA : A.PosDef),
      ¬ A.IsDiag ∧ ¬ Commute A (symplecticJ 2) ∧ A.uncertaintyPencil.PosSemidef ∧
        hA.symplecticEigenvalues 0 = 1 ∧ hA.symplecticEigenvalues 1 = 2 := by
  obtain ⟨A, hA, hnondiag, hnotcomm, hd0, hd1, -⟩ := exists_nondiag_not_commute_symplecticJ_fin_two
  refine ⟨A, hA, hnondiag, hnotcomm, hA.uncertaintyPencil_posSemidef_iff.mpr fun i ↦ ?_, hd0, hd1⟩
  fin_cases i <;> simp [hd0, hd1]

/-- Concrete `2 × 2` (`Fin 1 ⊕ Fin 1`) sharpness witness: the isotropic matrix `(1 / 2 : ℝ) • 1`
is strictly positive definite with symplectic eigenvalue `1 / 2`, yet its uncertainty pencil fails
to be positive semidefinite. -/
theorem exists_posDef_not_uncertaintyPencil_posSemidef_fin_one :
    ∃ (A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (hA : A.PosDef),
      A = (1 / 2 : ℝ) • 1 ∧ hA.symplecticEigenvalues 0 = 1 / 2 ∧
        ¬ A.uncertaintyPencil.PosSemidef := by
  let A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := (1 / 2 : ℝ) • 1
  have h1 : (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ).PosDef := PosDef.one
  have hA : A.PosDef := h1.smul (by norm_num : (0 : ℝ) < 1 / 2)
  have heig : hA.symplecticEigenvalues 0 = 1 / 2 := by
    have hsmul := h1.symplecticEigenvalues_smul (by norm_num : (0 : ℝ) < 1 / 2) hA
    rw [congrFun hsmul 0, congrFun (PosDef.symplecticEigenvalues_one h1) 0, mul_one]
  refine ⟨A, hA, rfl, heig, fun hpsd ↦ ?_⟩
  linarith [hA.uncertaintyPencil_posSemidef_iff.mp hpsd 0]

end Witnesses

end Matrix
