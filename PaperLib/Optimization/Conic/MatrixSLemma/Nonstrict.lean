module

public import PaperLib.Optimization.Conic.MatrixSLemma.QuadraticMatrixForm

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Matrix.PosDef

/-!
# Homogeneous and Non-Strict Matrix $\mathcal{S}$-Lemmas

This module proves the homogeneous and inhomogeneous (non-strict) generalizations of Yakubovich's
$\mathcal{S}$-lemma to matrix variables over finite index types `k` and `n`.

## Main results

* `PaperLib.Optimization.MatrixSLemma.matrixSLemma_homog_strict_iff`,
  `PaperLib.Optimization.MatrixSLemma.matrixSLemma_homog_iff`,
  `PaperLib.Optimization.MatrixSLemma.matrixSLemma_homog_tfae`: homogeneous matrix
  $\mathcal{S}$-lemma under the matrix Slater condition
  `∃ X₀ : Matrix n k ℝ, (X₀ᵀ * N * X₀).PosDef`.
* `PaperLib.Optimization.MatrixSLemma.matrixSLemma_homog_vecSlater_iff`,
  `PaperLib.Optimization.MatrixSLemma.exists_homog_strict_not_vecSlater_fin_two`: homogeneous matrix
  $\mathcal{S}$-lemma under vector Slater `∃ x₀, 0 < x₀ ⬝ᵥ N *ᵥ x₀`, together with a `Fin 2`
  counterexample separating strict-hypothesis matrix Slater from vector Slater.
* `PaperLib.Optimization.MatrixSLemma.matrixSLemma_strict_imp_iff`,
  `PaperLib.Optimization.MatrixSLemma.matrixSLemma_iff`,
  `PaperLib.Optimization.MatrixSLemma.matrixSLemma_tfae`: inhomogeneous non-strict matrix
  $\mathcal{S}$-lemma under generalized Slater `∃ Z₀, Z₀ ∈ strictQmiSet N`.
* `PaperLib.Optimization.MatrixSLemma.matrixSLemma_unitBall_iff`: norm-bounded / unit-ball
  specialization for `1 - Zᵀ * D * Z`.

## References

* S. Boyd, L. El Ghaoui, E. Feron, and V. Balakrishnan, *Linear Matrix Inequalities in System and
  Control Theory*, SIAM, 1994, doi:10.1137/1.9781611970777.
* H. J. van Waarde, M. K. Camlibel, J. Eising, and H. L. Trentelman, *Quadratic Matrix
  Inequalities with Applications to Data-Based Control*, SIAM J. Control Optim. **61** (2023),
  no. 4, 2251–2281, doi:10.1137/22m1486807.
-/

public section

open Set Matrix
open scoped Matrix

namespace PaperLib.Optimization.MatrixSLemma

/-! ### Homogeneous Matrix S-Lemma -/

section HomogMatrixSLemma

variable {k n : Type*}

private lemma isHermitian_of_isSymm_real' {m : Type*} {A : Matrix m m ℝ} (hA : A.IsSymm) :
    A.IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact hA.eq

private lemma isSymm_transpose_mul_mul {m l : Type*} [Fintype m] {M : Matrix m m ℝ}
    (hM : M.IsSymm) (X : Matrix m l ℝ) :
    (Xᵀ * M * X).IsSymm := by
  rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, hM.eq, Matrix.mul_assoc]

private lemma dotProduct_transpose_mul_mul_mulVec {m l : Type*} [Fintype m] [Fintype l]
    (M : Matrix m m ℝ) (X : Matrix m l ℝ) (y : l → ℝ) :
    y ⬝ᵥ (Xᵀ * M * X) *ᵥ y = (X *ᵥ y) ⬝ᵥ M *ᵥ (X *ᵥ y) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec]

private lemma vecMulVec_mulVec_eq {m l : Type*} [Fintype l] (x : m → ℝ) (v y : l → ℝ) :
    vecMulVec x v *ᵥ y = (v ⬝ᵥ y) • x := by
  ext r
  simp only [vecMulVec_apply, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma posDef_cauchy_schwarz {l : Type*} [Fintype l] {P : Matrix l l ℝ} (hP : P.PosDef)
    (w y : l → ℝ) :
    ((P *ᵥ w) ⬝ᵥ y) ^ 2 ≤ (w ⬝ᵥ P *ᵥ w) * (y ⬝ᵥ P *ᵥ y) := by
  have hP_symm : P.IsSymm := by
    have h := hP.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  by_cases hy : y = 0
  · simp [hy]
  · have hyP : 0 < y ⬝ᵥ P *ᵥ y := hP.dotProduct_mulVec_pos hy
    let a : ℝ := y ⬝ᵥ P *ᵥ y
    let b : ℝ := (P *ᵥ w) ⬝ᵥ y
    have hnonneg : 0 ≤ (a • w - b • y) ⬝ᵥ P *ᵥ (a • w - b • y) :=
      hP.posSemidef.dotProduct_mulVec_nonneg _
    have hcomm1 : w ⬝ᵥ P *ᵥ y = b := by
      dsimp [b]
      rw [dotProduct_mulVec, ← mulVec_transpose, hP_symm.eq]
    have hcomm2 : y ⬝ᵥ P *ᵥ w = b := by
      dsimp [b]
      rw [dotProduct_comm]
    have hexp : (a • w - b • y) ⬝ᵥ P *ᵥ (a • w - b • y) =
        a * (a * (w ⬝ᵥ P *ᵥ w) - b ^ 2) := by
      simp only [mulVec_sub, mulVec_smul, sub_dotProduct, smul_dotProduct, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, hcomm1, hcomm2]
      dsimp [a]
      ring
    rw [hexp] at hnonneg
    nlinarith

private lemma homog_orth_case [Fintype n] [Finite k] [Nonempty k]
    {M N : Matrix n n ℝ} (hM : M.IsSymm) (hN : N.IsSymm)
    {X₀ : Matrix n k ℝ} (hP₀ : (X₀ᵀ * N * X₀).PosDef)
    (himp : ∀ X : Matrix n k ℝ, (Xᵀ * N * X).PosDef → (Xᵀ * M * X).PosSemidef)
    {x : n → ℝ} (hxN : 0 < x ⬝ᵥ N *ᵥ x) (hu0 : X₀ᵀ *ᵥ (N *ᵥ x) = 0) :
    0 ≤ x ⬝ᵥ M *ᵥ x := by
  classical
  cases nonempty_fintype k
  let P₀ : Matrix k k ℝ := X₀ᵀ * N * X₀
  let i₀ : k := Classical.arbitrary k
  let e₀ : k → ℝ := Pi.single i₀ 1
  have hx_orth : ∀ y : k → ℝ, (X₀ *ᵥ y) ⬝ᵥ N *ᵥ x = 0 := fun y ↦ by
    calc (X₀ *ᵥ y) ⬝ᵥ N *ᵥ x = y ⬝ᵥ (X₀ᵀ *ᵥ (N *ᵥ x)) := by
          rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
      _ = 0 := by rw [hu0, dotProduct_zero]
  have hx_orth_symm : ∀ y : k → ℝ, x ⬝ᵥ N *ᵥ (X₀ *ᵥ y) = 0 := fun y ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, hN.eq, dotProduct_comm]
    exact hx_orth y
  have hM_eps : ∀ ε : ℝ, 0 < ε →
      0 ≤ (ε • (X₀ *ᵥ e₀) + x) ⬝ᵥ M *ᵥ (ε • (X₀ *ᵥ e₀) + x) := by
    intro ε hε
    let Xε : Matrix n k ℝ := ε • X₀ + vecMulVec x e₀
    have hXε_apply : ∀ y : k → ℝ, Xε *ᵥ y = ε • (X₀ *ᵥ y) + (e₀ ⬝ᵥ y) • x := fun y ↦ by
      dsimp [Xε]
      rw [add_mulVec, smul_mulVec, vecMulVec_mulVec_eq]
    have hXε_pd : (Xεᵀ * N * Xε).PosDef := by
      rw [posDef_iff_dotProduct_mulVec]
      refine ⟨isHermitian_of_isSymm_real' (isSymm_transpose_mul_mul hN Xε), fun y hy ↦ ?_⟩
      have hstar : star y = y := rfl
      rw [hstar, dotProduct_transpose_mul_mul_mulVec, hXε_apply y]
      simp only [mulVec_add, mulVec_smul, add_dotProduct, smul_dotProduct, dotProduct_add,
        dotProduct_smul, smul_eq_mul, hx_orth y, hx_orth_symm y, mul_zero, add_zero, zero_add]
      have hyP₀ : 0 < y ⬝ᵥ P₀ *ᵥ y := hP₀.dotProduct_mulVec_pos hy
      rw [← dotProduct_transpose_mul_mul_mulVec]
      have h1 : 0 < ε * (ε * (y ⬝ᵥ P₀ *ᵥ y)) := mul_pos hε (mul_pos hε hyP₀)
      have h2 : 0 ≤ e₀ ⬝ᵥ y * (e₀ ⬝ᵥ y * (x ⬝ᵥ N *ᵥ x)) := by
        nlinarith [mul_self_nonneg (e₀ ⬝ᵥ y)]
      linarith
    have hM_psd : 0 ≤ e₀ ⬝ᵥ (Xεᵀ * M * Xε) *ᵥ e₀ := (himp Xε hXε_pd).dotProduct_mulVec_nonneg e₀
    rw [dotProduct_transpose_mul_mul_mulVec, hXε_apply e₀] at hM_psd
    have he₀_dot : e₀ ⬝ᵥ e₀ = 1 := by simp [e₀, dotProduct, Pi.single_apply]
    simpa [he₀_dot, one_smul] using hM_psd
  by_contra! hMx_neg
  let v₀ : n → ℝ := X₀ *ᵥ e₀
  let bM : ℝ := 2 * (v₀ ⬝ᵥ M *ᵥ x)
  let cM : ℝ := v₀ ⬝ᵥ M *ᵥ v₀
  let D : ℝ := |bM| + |cM| + 1
  let ε : ℝ := min 1 (-(x ⬝ᵥ M *ᵥ x) / (2 * D))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos (by linarith) (by positivity))
  have hε_le_one : ε ≤ 1 := min_le_left _ _
  have hε_D : ε * D ≤ -(x ⬝ᵥ M *ᵥ x) / 2 := by
    have hle : ε ≤ -(x ⬝ᵥ M *ᵥ x) / (2 * D) := min_le_right _ _
    have hD_pos : 0 < D := by positivity
    calc ε * D ≤ (-(x ⬝ᵥ M *ᵥ x) / (2 * D)) * D := mul_le_mul_of_nonneg_right hle hD_pos.le
      _ = -(x ⬝ᵥ M *ᵥ x) / 2 := by field_simp [hD_pos.ne']
  have hval : 0 ≤ (ε • v₀ + x) ⬝ᵥ M *ᵥ (ε • v₀ + x) := hM_eps ε hε_pos
  have hcomm : x ⬝ᵥ M *ᵥ v₀ = v₀ ⬝ᵥ M *ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]
  have hexp : (ε • v₀ + x) ⬝ᵥ M *ᵥ (ε • v₀ + x) =
      x ⬝ᵥ M *ᵥ x + ε * bM + ε ^ 2 * cM := by
    simp only [mulVec_add, mulVec_smul, add_dotProduct, smul_dotProduct, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hcomm]
    dsimp [bM, cM]; ring
  rw [hexp] at hval
  have hb : ε * bM ≤ ε * |bM| := mul_le_mul_of_nonneg_left (le_abs_self bM) hε_pos.le
  have hc : ε ^ 2 * cM ≤ ε * |cM| := by
    have hsq : ε ^ 2 ≤ ε := by nlinarith
    calc ε ^ 2 * cM ≤ ε ^ 2 * |cM| := mul_le_mul_of_nonneg_left (le_abs_self cM) (sq_nonneg ε)
      _ ≤ ε * |cM| := mul_le_mul_of_nonneg_right hsq (abs_nonneg cM)
  linarith [show ε * bM + ε ^ 2 * cM ≤ ε * D by dsimp [D]; linarith]

private lemma homog_nonorth_case [Fintype n] [Fintype k]
    {M N : Matrix n n ℝ} (hN : N.IsSymm)
    {X₀ : Matrix n k ℝ} (hP₀ : (X₀ᵀ * N * X₀).PosDef)
    (himp : ∀ X : Matrix n k ℝ, (Xᵀ * N * X).PosDef → (Xᵀ * M * X).PosSemidef)
    {x : n → ℝ} (hxN : 0 < x ⬝ᵥ N *ᵥ x)
    {w : k → ℝ} (hw : w ≠ 0) (hP₀w : (X₀ᵀ * N * X₀) *ᵥ w = X₀ᵀ *ᵥ (N *ᵥ x)) :
    0 ≤ x ⬝ᵥ M *ᵥ x := by
  let P₀ : Matrix k k ℝ := X₀ᵀ * N * X₀
  let u : k → ℝ := X₀ᵀ *ᵥ (N *ᵥ x)
  let z : n → ℝ := x - X₀ *ᵥ w
  have hxz : x = X₀ *ᵥ w + z := by simp [z]
  have hz_orth : ∀ y : k → ℝ, (X₀ *ᵥ y) ⬝ᵥ N *ᵥ z = 0 := fun y ↦ by
    have hX₀Nz : X₀ᵀ *ᵥ (N *ᵥ z) = 0 := by
      dsimp [z]
      rw [mulVec_sub, mulVec_sub]
      have hP₀w' : X₀ᵀ *ᵥ (N *ᵥ (X₀ *ᵥ w)) = P₀ *ᵥ w := by
        dsimp [P₀]
        rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
      rw [hP₀w', hP₀w]
      exact sub_self u
    calc (X₀ *ᵥ y) ⬝ᵥ N *ᵥ z = y ⬝ᵥ (X₀ᵀ *ᵥ (N *ᵥ z)) := by
          rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
      _ = 0 := by rw [hX₀Nz, dotProduct_zero]
  have hz_orth_symm : ∀ y : k → ℝ, z ⬝ᵥ N *ᵥ (X₀ *ᵥ y) = 0 := fun y ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, hN.eq, dotProduct_comm]
    exact hz_orth y
  have hpyth : x ⬝ᵥ N *ᵥ x = w ⬝ᵥ P₀ *ᵥ w + z ⬝ᵥ N *ᵥ z := by
    conv_lhs => rw [hxz]
    simp only [mulVec_add, add_dotProduct, dotProduct_add, hz_orth w, hz_orth_symm w,
      add_zero, zero_add]
    rw [← dotProduct_transpose_mul_mul_mulVec]
  let c : ℝ := w ⬝ᵥ P₀ *ᵥ w
  have hc_pos : 0 < c := hP₀.dotProduct_mulVec_pos hw
  let X : Matrix n k ℝ := X₀ + c⁻¹ • vecMulVec z u
  have hX_apply : ∀ y : k → ℝ, X *ᵥ y = X₀ *ᵥ y + (c⁻¹ * (u ⬝ᵥ y)) • z := fun y ↦ by
    dsimp [X]
    rw [add_mulVec, smul_mulVec, vecMulVec_mulVec_eq, smul_smul]
  have hXw : X *ᵥ w = x := by
    rw [hX_apply w]
    have huw : u ⬝ᵥ w = c := by
      dsimp [u, c, P₀]
      rw [← hP₀w, dotProduct_comm]
    rw [huw, inv_mul_cancel₀ hc_pos.ne', one_smul, ← hxz]
  have hX_pd : (Xᵀ * N * X).PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_of_isSymm_real' (isSymm_transpose_mul_mul hN X), fun y hy ↦ ?_⟩
    have hstar : star y = y := rfl
    rw [hstar, dotProduct_transpose_mul_mul_mulVec, hX_apply y]
    simp only [mulVec_add, mulVec_smul, add_dotProduct, smul_dotProduct, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hz_orth y, hz_orth_symm y, mul_zero, add_zero, zero_add]
    rw [← dotProduct_transpose_mul_mul_mulVec]
    have hyP₀ : 0 < y ⬝ᵥ P₀ *ᵥ y := hP₀.dotProduct_mulVec_pos hy
    have hcs : (u ⬝ᵥ y) ^ 2 ≤ c * (y ⬝ᵥ P₀ *ᵥ y) := by
      dsimp [u]
      rw [← hP₀w]
      exact posDef_cauchy_schwarz hP₀ w y
    by_cases hzN : 0 ≤ z ⬝ᵥ N *ᵥ z
    · have hnonneg : 0 ≤ c⁻¹ * (u ⬝ᵥ y) * (c⁻¹ * (u ⬝ᵥ y) * (z ⬝ᵥ N *ᵥ z)) := by
        nlinarith [mul_self_nonneg (c⁻¹ * (u ⬝ᵥ y))]
      linarith
    · push Not at hzN
      have hcoef : (c⁻¹ * (u ⬝ᵥ y)) ^ 2 ≤ c⁻¹ * (y ⬝ᵥ P₀ *ᵥ y) := by
        calc (c⁻¹ * (u ⬝ᵥ y)) ^ 2 = (c ^ 2)⁻¹ * (u ⬝ᵥ y) ^ 2 := by ring
          _ ≤ (c ^ 2)⁻¹ * (c * (y ⬝ᵥ P₀ *ᵥ y)) :=
              mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (sq_nonneg c))
          _ = c⁻¹ * (y ⬝ᵥ P₀ *ᵥ y) := by field_simp [hc_pos.ne']
      have hmul_ge : c⁻¹ * (y ⬝ᵥ P₀ *ᵥ y) * (z ⬝ᵥ N *ᵥ z) ≤
          (c⁻¹ * (u ⬝ᵥ y)) ^ 2 * (z ⬝ᵥ N *ᵥ z) :=
        mul_le_mul_of_nonpos_right hcoef hzN.le
      have hsum_pos : 0 < y ⬝ᵥ P₀ *ᵥ y + c⁻¹ * (y ⬝ᵥ P₀ *ᵥ y) * (z ⬝ᵥ N *ᵥ z) := by
        have hid : y ⬝ᵥ P₀ *ᵥ y + c⁻¹ * (y ⬝ᵥ P₀ *ᵥ y) * (z ⬝ᵥ N *ᵥ z) =
            c⁻¹ * (c + z ⬝ᵥ N *ᵥ z) * (y ⬝ᵥ P₀ *ᵥ y) := by
          field_simp [hc_pos.ne']
        rw [hid, ← hpyth]
        exact mul_pos (mul_pos (inv_pos.mpr hc_pos) hxN) hyP₀
      linarith [show c⁻¹ * (u ⬝ᵥ y) * (c⁻¹ * (u ⬝ᵥ y) * (z ⬝ᵥ N *ᵥ z)) =
        (c⁻¹ * (u ⬝ᵥ y)) ^ 2 * (z ⬝ᵥ N *ᵥ z) by ring]
  have hM_psd : 0 ≤ w ⬝ᵥ (Xᵀ * M * X) *ᵥ w := (himp X hX_pd).dotProduct_mulVec_nonneg w
  rwa [dotProduct_transpose_mul_mul_mulVec, hXw] at hM_psd

private lemma posSemidef_transpose_mul_mul_of_sub_smul [Fintype n] [Finite k]
    {M N : Matrix n n ℝ} (hM : M.IsSymm) {α : ℝ} (hα : 0 ≤ α)
    (hpsd : (M - α • N).PosSemidef) {X : Matrix n k ℝ} (hXN : (Xᵀ * N * X).PosSemidef) :
    (Xᵀ * M * X).PosSemidef := by
  cases nonempty_fintype k
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_of_isSymm_real' (isSymm_transpose_mul_mul hM X), fun y ↦ ?_⟩
  have hstar : star y = y := rfl
  rw [hstar, dotProduct_transpose_mul_mul_mulVec]
  have h1 : 0 ≤ (X *ᵥ y) ⬝ᵥ (M - α • N) *ᵥ (X *ᵥ y) := hpsd.dotProduct_mulVec_nonneg (X *ᵥ y)
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h1
  have h2 : 0 ≤ y ⬝ᵥ (Xᵀ * N * X) *ᵥ y := hXN.dotProduct_mulVec_nonneg y
  rw [dotProduct_transpose_mul_mul_mulVec] at h2
  nlinarith [mul_nonneg hα h2]

/-- **Homogeneous Matrix $\mathcal{S}$-lemma (strict-hypothesis form)**: under matrix Slater
`∃ X₀ : Matrix n k ℝ, (X₀ᵀ * N * X₀).PosDef` and `[Nonempty k]`,
`∀ X, (Xᵀ * N * X).PosDef → (Xᵀ * M * X).PosSemidef` holds if and only if
`∃ α ≥ 0, (M - α • N).PosSemidef`. -/
theorem matrixSLemma_homog_strict_iff [Fintype n] [Finite k] [Nonempty k]
    {M N : Matrix n n ℝ} (hM : M.IsSymm) (hN : N.IsSymm)
    (hSlater : ∃ X₀ : Matrix n k ℝ, (X₀ᵀ * N * X₀).PosDef) :
    (∀ X : Matrix n k ℝ, (Xᵀ * N * X).PosDef → (Xᵀ * M * X).PosSemidef) ↔
      ∃ α : ℝ, 0 ≤ α ∧ (M - α • N).PosSemidef := by
  classical
  cases nonempty_fintype k
  refine ⟨fun himp ↦ ?_, fun ⟨α, hα, hpsd⟩ X hXN ↦ ?_⟩
  · obtain ⟨X₀, hP₀⟩ := hSlater
    let P₀ : Matrix k k ℝ := X₀ᵀ * N * X₀
    have hP₀_det : IsUnit P₀.det := (isUnit_iff_isUnit_det P₀).mp hP₀.isUnit
    let i₀ : k := Classical.arbitrary k
    let e₀ : k → ℝ := Pi.single i₀ 1
    have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by simpa [e₀] using congrFun h0 i₀
    have hVecSlater : ∃ x₀ : n → ℝ, 0 < x₀ ⬝ᵥ N *ᵥ x₀ := by
      refine ⟨X₀ *ᵥ e₀, ?_⟩
      rw [← dotProduct_transpose_mul_mul_mulVec]
      exact hP₀.dotProduct_mulVec_pos he₀_ne
    refine (sLemma_homog_pos_imp_nonneg_iff hM hN hVecSlater).mp fun x hxN ↦ ?_
    let u : k → ℝ := X₀ᵀ *ᵥ (N *ᵥ x)
    let w : k → ℝ := P₀⁻¹ *ᵥ u
    have hP₀w : P₀ *ᵥ w = u := by
      dsimp [w]
      rw [mulVec_mulVec, mul_nonsing_inv P₀ hP₀_det, one_mulVec]
    by_cases hw : w = 0
    · have hu0 : u = 0 := by rw [← hP₀w, hw, mulVec_zero]
      exact homog_orth_case hM hN hP₀ himp hxN hu0
    · exact homog_nonorth_case hN hP₀ himp hxN hw hP₀w
  · exact posSemidef_transpose_mul_mul_of_sub_smul hM hα hpsd hXN.posSemidef

/-- **Homogeneous Matrix $\mathcal{S}$-lemma (non-strict form)**: under matrix Slater
`∃ X₀ : Matrix n k ℝ, (X₀ᵀ * N * X₀).PosDef` and `[Nonempty k]`,
`∀ X, (Xᵀ * N * X).PosSemidef → (Xᵀ * M * X).PosSemidef` holds if and only if
`∃ α ≥ 0, (M - α • N).PosSemidef`. -/
theorem matrixSLemma_homog_iff [Fintype n] [Finite k] [Nonempty k]
    {M N : Matrix n n ℝ} (hM : M.IsSymm) (hN : N.IsSymm)
    (hSlater : ∃ X₀ : Matrix n k ℝ, (X₀ᵀ * N * X₀).PosDef) :
    (∀ X : Matrix n k ℝ, (Xᵀ * N * X).PosSemidef → (Xᵀ * M * X).PosSemidef) ↔
      ∃ α : ℝ, 0 ≤ α ∧ (M - α • N).PosSemidef := by
  refine ⟨fun h ↦ (matrixSLemma_homog_strict_iff hM hN hSlater).mp fun X hX ↦ h X hX.posSemidef,
    fun ⟨α, hα, hpsd⟩ X hXN ↦ posSemidef_transpose_mul_mul_of_sub_smul hM hα hpsd hXN⟩

/-- **Homogeneous Matrix $\mathcal{S}$-lemma (three-way equivalence)**: for symmetric matrices
`M, N : Matrix n n ℝ` and a nonempty finite index type `k`, if there exists `X₀ : Matrix n k ℝ`
such that `(X₀ᵀ * N * X₀).PosDef`, then the following are equivalent:
1. `∀ X : Matrix n k ℝ, (Xᵀ * N * X).PosSemidef → (Xᵀ * M * X).PosSemidef`,
2. `∀ X : Matrix n k ℝ, (Xᵀ * N * X).PosDef → (Xᵀ * M * X).PosSemidef`,
3. `∃ α ≥ 0, (M - α • N).PosSemidef`. -/
theorem matrixSLemma_homog_tfae [Fintype n] [Finite k] [Nonempty k]
    {M N : Matrix n n ℝ} (hM : M.IsSymm) (hN : N.IsSymm)
    (hSlater : ∃ X₀ : Matrix n k ℝ, (X₀ᵀ * N * X₀).PosDef) :
    List.TFAE [
      ∀ X : Matrix n k ℝ, (Xᵀ * N * X).PosSemidef → (Xᵀ * M * X).PosSemidef,
      ∀ X : Matrix n k ℝ, (Xᵀ * N * X).PosDef → (Xᵀ * M * X).PosSemidef,
      ∃ α : ℝ, 0 ≤ α ∧ (M - α • N).PosSemidef] := by
  tfae_have 1 → 2 := fun h X hX ↦ h X hX.posSemidef
  tfae_have 2 → 3 := (matrixSLemma_homog_strict_iff hM hN hSlater).mp
  tfae_have 3 → 1 := (matrixSLemma_homog_iff hM hN hSlater).mpr
  tfae_finish

/-- **Homogeneous Matrix $\mathcal{S}$-lemma under vector Slater**: for the non-strict implication
`∀ X, (Xᵀ * N * X).PosSemidef → (Xᵀ * M * X).PosSemidef`, standard vector Slater
`∃ x₀ : n → ℝ, 0 < x₀ ⬝ᵥ N *ᵥ x₀` already suffices (`[Nonempty k]`). -/
theorem matrixSLemma_homog_vecSlater_iff [Fintype n] [Finite k] [Nonempty k]
    {M N : Matrix n n ℝ} (hM : M.IsSymm) (hN : N.IsSymm)
    (hSlater : ∃ x₀ : n → ℝ, 0 < x₀ ⬝ᵥ N *ᵥ x₀) :
    (∀ X : Matrix n k ℝ, (Xᵀ * N * X).PosSemidef → (Xᵀ * M * X).PosSemidef) ↔
      ∃ α : ℝ, 0 ≤ α ∧ (M - α • N).PosSemidef := by
  classical
  cases nonempty_fintype k
  refine ⟨fun himp ↦ ?_, fun ⟨α, hα, hpsd⟩ X hXN ↦ ?_⟩
  · let i₀ : k := Classical.arbitrary k
    let e₀ : k → ℝ := Pi.single i₀ 1
    refine (sLemma_homog_pos_imp_nonneg_iff hM hN hSlater).mp fun x hxN ↦ ?_
    let X : Matrix n k ℝ := vecMulVec x e₀
    have hXN : (Xᵀ * N * X).PosSemidef := by
      rw [posSemidef_iff_dotProduct_mulVec]
      refine ⟨isHermitian_of_isSymm_real' (isSymm_transpose_mul_mul hN X), fun y ↦ ?_⟩
      have hstar : star y = y := rfl
      rw [hstar, dotProduct_transpose_mul_mul_mulVec, vecMulVec_mulVec_eq, mulVec_smul,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      nlinarith [mul_self_nonneg (e₀ ⬝ᵥ y)]
    have hXM : 0 ≤ e₀ ⬝ᵥ (Xᵀ * M * X) *ᵥ e₀ := (himp X hXN).dotProduct_mulVec_nonneg e₀
    rw [dotProduct_transpose_mul_mul_mulVec, vecMulVec_mulVec_eq] at hXM
    have he₀ : e₀ ⬝ᵥ e₀ = 1 := by simp [e₀, dotProduct, Pi.single_apply]
    simpa [he₀, one_smul] using hXM
  · exact posSemidef_transpose_mul_mul_of_sub_smul hM hα hpsd hXN

end HomogMatrixSLemma

/-! ### Non-Strict (Inhomogeneous) Matrix S-Lemma -/

section InhomogMatrixSLemma

variable {k n : Type*}

private lemma exists_mem_Ioo_isUnit_add_smul_one [Fintype k] [DecidableEq k]
    (X₁ : Matrix k k ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, (0 < ε ∧ ε < δ) ∧ IsUnit (X₁ + ε • (1 : Matrix k k ℝ)) := by
  let p : Polynomial ℝ := (-X₁).charpoly
  have hp_ne : p ≠ 0 := (charpoly_monic (-X₁)).ne_zero
  let S : Finset ℝ := p.roots.toFinset
  let m : ℕ := S.card + 1
  let g : Fin m → ℝ := fun idx ↦ δ / ((idx.val : ℝ) + 2)
  have hg_inj : Function.Injective g := by
    intro a b hab
    dsimp [g] at hab
    have ha_pos : (0 : ℝ) < (a.val : ℝ) + 2 := by positivity
    have hb_pos : (0 : ℝ) < (b.val : ℝ) + 2 := by positivity
    have heq : (a.val : ℝ) + 2 = (b.val : ℝ) + 2 := by
      have h1 := (div_eq_div_iff ha_pos.ne' hb_pos.ne').mp hab
      nlinarith
    have hnat : (a.val : ℝ) = (b.val : ℝ) := by linarith
    exact Fin.ext (Nat.cast_injective hnat)
  have hnot_sub : ¬ (Finset.univ.image g ⊆ S) := by
    intro hsub
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin] at hcard
    dsimp [m] at hcard
    omega
  rw [Finset.subset_iff] at hnot_sub
  push Not at hnot_sub
  obtain ⟨ε, hε_img, hε_not_S⟩ := hnot_sub
  rw [Finset.mem_image] at hε_img
  obtain ⟨idx, _, rfl⟩ := hε_img
  have hε_pos : 0 < g idx := by dsimp [g]; positivity
  have hε_lt : g idx < δ := by
    dsimp [g]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) idx.val]
  have heval_ne : p.eval (g idx) ≠ 0 := by
    intro heval0
    apply hε_not_S
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
    exact heval0
  have hdet_eq : p.eval (g idx) = (X₁ + g idx • (1 : Matrix k k ℝ)).det := by
    dsimp [p]
    rw [eval_charpoly (-X₁) (g idx)]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij, add_comm]
  rw [hdet_eq] at heval_ne
  exact ⟨g idx, ⟨hε_pos, hε_lt⟩, (isUnit_iff_isUnit_det _).mpr (Ne.isUnit heval_ne)⟩

/-- **Matrix $\mathcal{S}$-lemma (strict-hypothesis form)**: under generalized Slater
`∃ Z₀, Z₀ ∈ strictQmiSet N` and `[Nonempty k]`,
`∀ Z ∈ strictQmiSet N, (qmiEval M Z).PosSemidef` holds if and only if
`∃ α ≥ 0, (M - α • N).PosSemidef`. -/
theorem matrixSLemma_strict_imp_iff [Fintype k] [DecidableEq k] [Nonempty k] [Fintype n]
    {M N : Matrix (k ⊕ n) (k ⊕ n) ℝ} (hM : M.IsSymm) (hN : N.IsSymm)
    (hSlater : ∃ Z₀ : Matrix n k ℝ, Z₀ ∈ strictQmiSet N) :
    (∀ Z ∈ strictQmiSet N, (qmiEval M Z).PosSemidef) ↔
      ∃ α : ℝ, 0 ≤ α ∧ (M - α • N).PosSemidef := by
  refine ⟨fun himp ↦ ?_, fun ⟨α, hα, hpsd⟩ Z hZN ↦ ?_⟩
  · obtain ⟨Z₀, hZ₀⟩ := hSlater
    rw [mem_strictQmiSet_iff, qmiEval_def] at hZ₀
    have hHomSlater : ∃ X₀ : Matrix (k ⊕ n) k ℝ, (X₀ᵀ * N * X₀).PosDef :=
      ⟨fromRows (1 : Matrix k k ℝ) Z₀, hZ₀⟩
    refine (matrixSLemma_homog_strict_iff hM hN hHomSlater).mp fun X hXN ↦ ?_
    let X₁ : Matrix k k ℝ := X.toRows₁
    let X₂ : Matrix n k ℝ := X.toRows₂
    have hX_eq : fromRows X₁ X₂ = X := fromRows_toRows X
    let X_t : ℝ → Matrix (k ⊕ n) k ℝ := fun t ↦ fromRows (X₁ + t • 1) X₂
    have hXt_cont : Continuous X_t := by
      refine continuous_matrix fun i j ↦ ?_
      cases i with
      | inl i₁ =>
        change Continuous fun t : ℝ ↦ X₁ i₁ j + t * (1 : Matrix k k ℝ) i₁ j
        exact continuous_const.add (continuous_id.mul continuous_const)
      | inr i₂ =>
        simp only [X_t, fromRows_apply_inr]
        exact continuous_const
    let φN : ℝ → selfAdjoint (Matrix k k ℝ) := fun t ↦
      ⟨(X_t t)ᵀ * N * (X_t t), by
        rw [selfAdjoint.mem_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
          (isSymm_transpose_mul_mul hN (X_t t)).eq]⟩
    have hφN_cont : Continuous φN :=
      Continuous.subtype_mk
        ((hXt_cont.matrix_transpose.matrix_mul continuous_const).matrix_mul hXt_cont) _
    have hopen : IsOpen (φN ⁻¹' {A : selfAdjoint (Matrix k k ℝ) | (A : Matrix k k ℝ).PosDef}) :=
      hφN_cont.isOpen_preimage _ Matrix.isOpen_setOfPred_posDef_selfAdjoint
    have h0_mem :
        (0 : ℝ) ∈ φN ⁻¹' {A : selfAdjoint (Matrix k k ℝ) | (A : Matrix k k ℝ).PosDef} := by
      change ((X_t 0)ᵀ * N * (X_t 0)).PosDef
      simpa [X_t, hX_eq] using hXN
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0_mem
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_of_isSymm_real' (isSymm_transpose_mul_mul hM X), fun y ↦ ?_⟩
    have hstar : star y = y := rfl
    rw [hstar]
    by_contra! hMy_neg
    let gM : ℝ → ℝ := fun t ↦ y ⬝ᵥ ((X_t t)ᵀ * M * (X_t t)) *ᵥ y
    have hgM_cont : Continuous gM := by
      refine continuous_const.dotProduct ?_
      exact (((hXt_cont.matrix_transpose.matrix_mul continuous_const).matrix_mul
        hXt_cont).matrix_mulVec continuous_const)
    have hgM_0 : gM 0 < 0 := by simpa [gM, X_t, hX_eq] using hMy_neg
    obtain ⟨δ₂, hδ₂_pos, hball₂⟩ :=
      Metric.isOpen_iff.mp (isOpen_lt hgM_cont continuous_const) 0 hgM_0
    obtain ⟨ε, ⟨hε_pos, hε_lt⟩, hU_unit⟩ :=
      exists_mem_Ioo_isUnit_add_smul_one X₁ (lt_min hδ_pos hδ₂_pos)
    let U : Matrix k k ℝ := X₁ + ε • 1
    have hU_det : IsUnit U.det := (isUnit_iff_isUnit_det U).mp hU_unit
    have hε_δ : ε ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact hε_lt.trans_le (min_le_left _ _)
    have hε_δ₂ : ε ∈ Metric.ball (0 : ℝ) δ₂ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact hε_lt.trans_le (min_le_right _ _)
    have hN_eps : ((X_t ε)ᵀ * N * (X_t ε)).PosDef := hball hε_δ
    have hM_eps_neg : gM ε < 0 := hball₂ hε_δ₂
    let Zε : Matrix n k ℝ := X₂ * U⁻¹
    have hfactor : fromRows (1 : Matrix k k ℝ) Zε = X_t ε * U⁻¹ := by
      ext (i₁ | i₂) j
      · simp only [fromRows_apply_inl, X_t, fromRows_mul]
        change (1 : Matrix k k ℝ) i₁ j = (U * U⁻¹) i₁ j
        rw [mul_nonsing_inv U hU_det]
      · simp [fromRows_apply_inr, X_t, fromRows_mul, Zε]
    have hUinv_inj : Function.Injective U⁻¹.mulVec := by
      intro u v huv
      have h := congrArg U.mulVec huv
      simpa [mulVec_mulVec, mul_nonsing_inv U hU_det, one_mulVec] using h
    have hZε_strict : Zε ∈ strictQmiSet N := by
      rw [mem_strictQmiSet_iff, qmiEval_def, hfactor]
      have hassoc : (X_t ε * U⁻¹)ᵀ * N * (X_t ε * U⁻¹) =
          U⁻¹ᵀ * ((X_t ε)ᵀ * N * X_t ε) * U⁻¹ := by
        rw [transpose_mul]
        simp only [Matrix.mul_assoc]
      rw [hassoc]
      exact PosDef.transpose_mul_mul hN_eps hUinv_inj
    have hZε_M : (qmiEval M Zε).PosSemidef := himp Zε hZε_strict
    have hXt_factor : X_t ε = fromRows (1 : Matrix k k ℝ) Zε * U := by
      rw [hfactor, Matrix.mul_assoc, nonsing_inv_mul U hU_det, Matrix.mul_one]
    have hgM_nonneg : 0 ≤ gM ε := by
      dsimp [gM]
      rw [dotProduct_transpose_mul_mul_mulVec, hXt_factor, ← mulVec_mulVec,
        ← dotProduct_qmiEval_mulVec]
      exact hZε_M.dotProduct_mulVec_nonneg (U *ᵥ y)
    linarith
  · rw [mem_strictQmiSet_iff] at hZN
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_of_isSymm_real' (IsSymm.qmiEval hM Z), fun y ↦ ?_⟩
    have hstar : star y = y := rfl
    rw [hstar]
    have h1 : 0 ≤ y ⬝ᵥ qmiEval (M - α • N) Z *ᵥ y :=
      (PosSemidef.qmiEval hpsd Z).dotProduct_mulVec_nonneg y
    rw [qmiEval_sub_left, qmiEval_smul_left, sub_mulVec, smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul] at h1
    have h2 : 0 ≤ y ⬝ᵥ qmiEval N Z *ᵥ y := hZN.posSemidef.dotProduct_mulVec_nonneg y
    nlinarith [mul_nonneg hα h2]

/-- **Matrix $\mathcal{S}$-lemma (non-strict form)**: under generalized Slater
`∃ Z₀, Z₀ ∈ strictQmiSet N` and `[Nonempty k]`, `∀ Z ∈ qmiSet N, (qmiEval M Z).PosSemidef`
holds if and only if `∃ α ≥ 0, (M - α • N).PosSemidef`. -/
theorem matrixSLemma_iff [Fintype k] [DecidableEq k] [Nonempty k] [Fintype n]
    {M N : Matrix (k ⊕ n) (k ⊕ n) ℝ} (hM : M.IsSymm) (hN : N.IsSymm)
    (hSlater : ∃ Z₀ : Matrix n k ℝ, Z₀ ∈ strictQmiSet N) :
    (∀ Z ∈ qmiSet N, (qmiEval M Z).PosSemidef) ↔
      ∃ α : ℝ, 0 ≤ α ∧ (M - α • N).PosSemidef := by
  refine ⟨fun h ↦ (matrixSLemma_strict_imp_iff hM hN hSlater).mp
    fun Z hZ ↦ h Z (strictQmiSet_subset_qmiSet N hZ), fun ⟨α, hα, hpsd⟩ Z hZN ↦ ?_⟩
  rw [mem_qmiSet_iff] at hZN
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_of_isSymm_real' (IsSymm.qmiEval hM Z), fun y ↦ ?_⟩
  have hstar : star y = y := rfl
  rw [hstar]
  have h1 : 0 ≤ y ⬝ᵥ qmiEval (M - α • N) Z *ᵥ y :=
    (PosSemidef.qmiEval hpsd Z).dotProduct_mulVec_nonneg y
  rw [qmiEval_sub_left, qmiEval_smul_left, sub_mulVec, smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at h1
  have h2 : 0 ≤ y ⬝ᵥ qmiEval N Z *ᵥ y := hZN.dotProduct_mulVec_nonneg y
  nlinarith [mul_nonneg hα h2]

/-- **Matrix $\mathcal{S}$-lemma (three-way equivalence)**: for symmetric partitioned matrices
`M, N : Matrix (k ⊕ n) (k ⊕ n) ℝ` with `[Nonempty k]` satisfying the generalized Slater condition
`∃ Z₀, Z₀ ∈ strictQmiSet N`, the following are equivalent:
1. `∀ Z ∈ qmiSet N, (qmiEval M Z).PosSemidef`,
2. `∀ Z ∈ strictQmiSet N, (qmiEval M Z).PosSemidef`,
3. `∃ α ≥ 0, (M - α • N).PosSemidef`. -/
theorem matrixSLemma_tfae [Fintype k] [DecidableEq k] [Nonempty k] [Fintype n]
    {M N : Matrix (k ⊕ n) (k ⊕ n) ℝ} (hM : M.IsSymm) (hN : N.IsSymm)
    (hSlater : ∃ Z₀ : Matrix n k ℝ, Z₀ ∈ strictQmiSet N) :
    List.TFAE [
      ∀ Z ∈ qmiSet N, (qmiEval M Z).PosSemidef,
      ∀ Z ∈ strictQmiSet N, (qmiEval M Z).PosSemidef,
      ∃ α : ℝ, 0 ≤ α ∧ (M - α • N).PosSemidef] := by
  tfae_have 1 → 2 := fun h Z hZ ↦ h Z (strictQmiSet_subset_qmiSet N hZ)
  tfae_have 2 → 3 := (matrixSLemma_strict_imp_iff hM hN hSlater).mp
  tfae_have 3 → 1 := (matrixSLemma_iff hM hN hSlater).mpr
  tfae_finish

/-- **Norm-bounded / unit-ball Matrix $\mathcal{S}$-lemma**: for symmetric `M₁₁ : Matrix k k ℝ`,
`M₂₂ D : Matrix n n ℝ`, and `M₁₂ : Matrix k n ℝ` with `[Nonempty k]`, the implication
`∀ Z, (1 - Zᵀ * D * Z).PosSemidef → (M₁₁ + M₁₂ * Z + Zᵀ * M₁₂ᵀ + Zᵀ * M₂₂ * Z).PosSemidef`
holds if and only if there exists `α ≥ 0` such that
`(fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂ - α • fromBlocks 1 0 0 (-D)).PosSemidef`. -/
theorem matrixSLemma_unitBall_iff [Finite k] [DecidableEq k] [Nonempty k] [Fintype n]
    {M₁₁ : Matrix k k ℝ} (hM₁₁ : M₁₁.IsSymm) (M₁₂ : Matrix k n ℝ)
    {M₂₂ D : Matrix n n ℝ} (hM₂₂ : M₂₂.IsSymm) (hD : D.IsSymm) :
    (∀ Z : Matrix n k ℝ, (1 - Zᵀ * D * Z).PosSemidef →
        (M₁₁ + M₁₂ * Z + Zᵀ * M₁₂ᵀ + Zᵀ * M₂₂ * Z).PosSemidef) ↔
      ∃ α : ℝ, 0 ≤ α ∧ (fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂ - α • fromBlocks 1 0 0 (-D)).PosSemidef := by
  cases nonempty_fintype k
  let M : Matrix (k ⊕ n) (k ⊕ n) ℝ := fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂
  let N : Matrix (k ⊕ n) (k ⊕ n) ℝ := fromBlocks 1 0 0 (-D)
  have hM : M.IsSymm := by
    rw [Matrix.IsSymm, fromBlocks_transpose, hM₁₁.eq, hM₂₂.eq, transpose_transpose]
  have hN : N.IsSymm := by
    dsimp [N]
    rw [Matrix.IsSymm, fromBlocks_transpose, transpose_one, transpose_zero, transpose_zero,
      transpose_neg, hD.eq]
  have hSlater : ∃ Z₀ : Matrix n k ℝ, Z₀ ∈ strictQmiSet N := by
    refine ⟨0, ?_⟩
    rw [mem_strictQmiSet_iff, qmiEval_zero_right]
    simpa [N] using (PosDef.one (n := k) (R := ℝ))
  have hqmiN : ∀ Z : Matrix n k ℝ, qmiEval N Z = 1 - Zᵀ * D * Z := fun Z ↦ by
    simp [N, qmiEval_fromBlocks, Matrix.mul_neg, sub_eq_add_neg]
  have hqmiM : ∀ Z : Matrix n k ℝ,
      qmiEval M Z = M₁₁ + M₁₂ * Z + Zᵀ * M₁₂ᵀ + Zᵀ * M₂₂ * Z := fun Z ↦ by
    simp [M, qmiEval_fromBlocks]
  rw [← matrixSLemma_iff hM hN hSlater]
  refine forall_congr' fun Z ↦ ?_
  rw [mem_qmiSet_iff, hqmiN Z, hqmiM Z]

/-! ### Non-Vacuity and Matrix-Slater Sharpness Witnesses -/

/-- Concrete `Fin 2` witness demonstrating that in the homogeneous Matrix $\mathcal{S}$-lemma,
replacing matrix Slater `∃ X₀, (X₀ᵀ * N * X₀).PosDef` by standard vector Slater
`∃ x₀, 0 < x₀ ⬝ᵥ N *ᵥ x₀` invalidates `(ii) → (iii)`: for `N = diagonal ![1, -1]` and `M = -1` on
`Fin 2`, vector Slater holds (`x₀ = ![1, 0]`), no `2 × 2` matrix `X` satisfies `(Xᵀ * N * X).PosDef`
(so `(ii)` holds vacuously), and `¬ ∃ α ≥ 0, (M - α • N).PosSemidef`. -/
theorem exists_homog_strict_not_vecSlater_fin_two :
    ∃ (M N : Matrix (Fin 2) (Fin 2) ℝ),
      M.IsSymm ∧ N.IsSymm ∧
      (∃ x₀ : Fin 2 → ℝ, 0 < x₀ ⬝ᵥ N *ᵥ x₀) ∧
      (∀ X : Matrix (Fin 2) (Fin 2) ℝ, (Xᵀ * N * X).PosDef → (Xᵀ * M * X).PosSemidef) ∧
      ¬ (∃ α : ℝ, 0 ≤ α ∧ (M - α • N).PosSemidef) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
  let N : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]
  refine ⟨M, N, (isSymm_one).neg, isSymm_diagonal _, ⟨![1, 0], ?_⟩, ?_, ?_⟩
  · simp [N, dotProduct, Fin.sum_univ_two, mulVec]
  · intro X hX_pd
    exfalso
    by_cases hrow : X 0 0 = 0 ∧ X 0 1 = 0
    · let y : Fin 2 → ℝ := ![1, 0]
      have hy_ne : y ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num [y] at this
      have hpos : 0 < y ⬝ᵥ (Xᵀ * N * X) *ᵥ y := hX_pd.dotProduct_mulVec_pos hy_ne
      rw [dotProduct_transpose_mul_mul_mulVec] at hpos
      have hXy0 : (X *ᵥ y) 0 = 0 := by
        simp [y, mulVec, dotProduct, Fin.sum_univ_two, hrow.1, hrow.2]
      simp only [N, dotProduct, Fin.sum_univ_two, mulVec_diagonal, Matrix.cons_val_zero,
        Matrix.cons_val_one, hXy0] at hpos
      nlinarith [sq_nonneg ((X *ᵥ y) 1)]
    · let y : Fin 2 → ℝ := ![X 0 1, -X 0 0]
      have hy_ne : y ≠ 0 := fun h0 ↦ hrow
        ⟨neg_eq_zero.mp (by simpa [y] using congrFun h0 1), by simpa [y] using congrFun h0 0⟩
      have hpos : 0 < y ⬝ᵥ (Xᵀ * N * X) *ᵥ y := hX_pd.dotProduct_mulVec_pos hy_ne
      rw [dotProduct_transpose_mul_mul_mulVec] at hpos
      have hXy0 : (X *ᵥ y) 0 = 0 := by
        simp [y, mulVec, dotProduct, Fin.sum_univ_two]
        ring
      simp only [N, dotProduct, Fin.sum_univ_two, mulVec_diagonal, Matrix.cons_val_zero,
        Matrix.cons_val_one, hXy0] at hpos
      nlinarith [sq_nonneg ((X *ᵥ y) 1)]
  · rintro ⟨α, hα, hpsd⟩
    have h : 0 ≤ (![1, 0] : Fin 2 → ℝ) ⬝ᵥ (M - α • N) *ᵥ ![1, 0] :=
      hpsd.dotProduct_mulVec_nonneg ![1, 0]
    simp [M, N, dotProduct, Fin.sum_univ_two, mulVec] at h
    linarith

/-- Concrete non-vacuity witness on `Fin 2 ⊕ Fin 2` for `matrixSLemma_iff` and
`matrixSLemma_unitBall_iff`. -/
private theorem exists_matrixSLemma_unitBall_witness_fin_two :
    ∃ (M₁₁ M₁₂ M₂₂ D : Matrix (Fin 2) (Fin 2) ℝ),
      M₁₁.IsSymm ∧ M₂₂.IsSymm ∧ D.IsSymm ∧
      (∀ Z : Matrix (Fin 2) (Fin 2) ℝ, (1 - Zᵀ * D * Z).PosSemidef →
        (M₁₁ + M₁₂ * Z + Zᵀ * M₁₂ᵀ + Zᵀ * M₂₂ * Z).PosSemidef) ∧
      ∃ α : ℝ, 0 ≤ α ∧ (fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂ - α • fromBlocks 1 0 0 (-D)).PosSemidef := by
  let M₁₁ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  let M₁₂ : Matrix (Fin 2) (Fin 2) ℝ := 0
  let M₂₂ : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
  let D : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hM₁₁ : M₁₁.IsSymm := isSymm_one.smul 2
  have hM₂₂ : M₂₂.IsSymm := isSymm_one.neg
  have hD : D.IsSymm := isSymm_one
  have hpsd : (fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂ - (1 : ℝ) • fromBlocks 1 0 0 (-D)).PosSemidef := by
    have heq : fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂ - (1 : ℝ) • fromBlocks 1 0 0 (-D) =
        fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 0 := by
      ext (i | i) (j | j) <;> simp [M₁₁, M₁₂, M₂₂, D]
      ring
    rw [heq, posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_of_isSymm_real' (by
      rw [Matrix.IsSymm, fromBlocks_transpose, transpose_one, transpose_zero]), fun x ↦ ?_⟩
    have hstar : star x = x := rfl
    rw [hstar, fromBlocks_mulVec]
    simp only [one_mulVec, zero_mulVec, add_zero]
    change 0 ≤ Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) ⬝ᵥ Sum.elim (x ∘ Sum.inl) 0
    rw [sumElim_dotProduct_sumElim, dotProduct_zero, add_zero]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have himp := (matrixSLemma_unitBall_iff hM₁₁ M₁₂ hM₂₂ hD).mpr ⟨1, zero_le_one, hpsd⟩
  exact ⟨M₁₁, M₁₂, M₂₂, D, hM₁₁, hM₂₂, hD, himp, 1, zero_le_one, hpsd⟩

end InhomogMatrixSLemma

end PaperLib.Optimization.MatrixSLemma
