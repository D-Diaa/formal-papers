module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Analysis.Matrix.LogDetLoewner
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Positive Log-Determinant Calculus, Concavity, Hadamard Bounds, and Rank-One Updates

This module develops the positive log-determinant `Matrix.posLogDet M = Real.log (1 + M).det.re`
for square complex matrices `M`, providing the matrix-analytic toolkit underlying Gaussian MIMO
mutual information and waterfilling capacity.

## Main declarations

* `Matrix.posLogDet`: principal real log-determinant `Real.log (1 + M).det.re`, with
  `Matrix.posLogDet_def`, `Matrix.posLogDet_zero`, and `Matrix.posLogDet_diagonal`.
* `Matrix.PosSemidef.one_add_posDef`,
  `Matrix.PosSemidef.im_det_one_add_eq_zero`, `Matrix.PosSemidef.posLogDet_nonneg`, and
  `Matrix.PosSemidef.posLogDet_le_re_trace`: positivity,
  nonnegativity of `posLogDet M`, and the linear trace upper bound `posLogDet M ≤ Re Tr M`.
* `Matrix.PosSemidef.posLogDet_mul_conjTranspose_comm`: Sylvester / Weinstein–Aronszajn
  commutativity `posLogDet (X * Q * Xᴴ) = posLogDet (CFC.sqrt Q * Xᴴ * X * CFC.sqrt Q)`.
* `Matrix.PosDef.re_det_le_prod_diag` and `Matrix.PosSemidef.posLogDet_diagonal_mul_le`: Hadamard
  determinant and diagonal log-determinant inequalities.
* `Matrix.PosDef.log_re_det_le_add_re_trace`, `Matrix.PosSemidef.posLogDet_sandwich_le`, and
  `Matrix.posLogDet_finset_avg_le`: first-order tangent majorization for `log det` and concavity
  of `posLogDet` on the positive-semidefinite cone.
* `Matrix.PosSemidef.re_dotProduct_inv_one_add_nonneg`,
  `Matrix.PosSemidef.posLogDet_add_vecMulVec_self_star`, and
  `Matrix.PosSemidef.inv_one_add_add_vecMulVec_eq`: rank-one log-determinant increment and
  Sherman–Morrison inverse update.
* `Matrix.exists_posLogDet_witness`: concrete `Fin 2` complex Hermitian witness verifying
  `posLogDet`, Hadamard's inequality, and the rank-one updates.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder MatrixOrder

namespace Matrix

/-! ### 1. Definition and diagonal evaluation -/

/-- Positive log-determinant `log det (I + M)` of a complex square matrix `M`, defined as
`Real.log (1 + M).det.re`. For positive semidefinite `M`, `(1 + M).det` is real and at least `1`,
so this agrees with the principal real logarithm of `det (I + M)`. -/
def posLogDet {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) : ℝ :=
  Real.log (1 + M).det.re

/-- Definitional unfolding lemma for `Matrix.posLogDet`. -/
theorem posLogDet_def {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    posLogDet M = Real.log (1 + M).det.re := rfl

/-- The positive log-determinant of the zero matrix vanishes. -/
@[simp, grind =]
theorem posLogDet_zero {n : Type*} [Fintype n] [DecidableEq n] :
    posLogDet (0 : Matrix n n ℂ) = 0 := by
  simp [posLogDet_def]

/-- The positive log-determinant of a nonnegative real diagonal matrix is the sum of
`Real.log (1 + d i)`. -/
@[simp]
theorem posLogDet_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    posLogDet (Matrix.diagonal fun i ↦ (d i : ℂ)) = ∑ i, Real.log (1 + d i) := by
  have h1 : (1 : Matrix n n ℂ) + Matrix.diagonal (fun i ↦ (d i : ℂ)) =
      Matrix.diagonal fun i ↦ ((1 + d i : ℝ) : ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [posLogDet_def, h1, Matrix.det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re,
    Real.log_prod fun i _ ↦ by linarith [hd i]]

/-! ### 2. Positivity, spectral product, and trace upper bound -/

/-- Adding the identity matrix to a positive-semidefinite complex matrix yields a
positive-definite matrix. -/
theorem PosSemidef.one_add_posDef {n : Type*} [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) : (1 + M).PosDef :=
  PosDef.one.add_posSemidef hM

private theorem PosSemidef.re_det_one_add_eq_prod_eigenvalues {n : Type*} [Fintype n]
    [DecidableEq n] {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    (1 + M).det.re = ∏ j, (1 + hM.isHermitian.eigenvalues j) := by
  have h1M : 1 + M = Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hM.isHermitian.eigenvectorUnitary
      (Matrix.diagonal fun j ↦ ((1 + hM.isHermitian.eigenvalues j : ℝ) : ℂ)) := by
    have hdiag : (Matrix.diagonal fun j ↦ ((1 + hM.isHermitian.eigenvalues j : ℝ) : ℂ)) =
        1 + Matrix.diagonal (RCLike.ofReal ∘ hM.isHermitian.eigenvalues) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hdiag, map_add, map_one, ← hM.isHermitian.spectral_theorem]
  have hdet : (1 + M).det = ((∏ j, (1 + hM.isHermitian.eigenvalues j) : ℝ) : ℂ) := by
    rw [h1M, Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
      ← Matrix.det_mul, Unitary.mul_star_self_of_mem hM.isHermitian.eigenvectorUnitary.2,
      Matrix.det_one, one_mul, Matrix.det_diagonal, Complex.ofReal_prod]
  rw [hdet, Complex.ofReal_re]

/-- For a positive-semidefinite complex matrix `M`, `det (I + M)` has zero imaginary part. -/
theorem PosSemidef.im_det_one_add_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) : (1 + M).det.im = 0 := by
  have hconj : star (1 + M).det = (1 + M).det := by
    rw [← Matrix.det_conjTranspose, hM.one_add_posDef.isHermitian.eq]
  exact Complex.conj_eq_iff_im.mp hconj

/-- The positive log-determinant of a positive-semidefinite complex matrix is nonnegative. -/
theorem PosSemidef.posLogDet_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) : 0 ≤ posLogDet M := by
  rw [posLogDet_def]
  exact Real.log_nonneg (by simpa only [RCLike.re_to_complex] using hM.one_le_re_det_one_add)

/-- Linear trace upper bound `posLogDet M ≤ Re Tr M` for positive-semidefinite complex matrices
`M`. -/
theorem PosSemidef.posLogDet_le_re_trace {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) : posLogDet M ≤ M.trace.re := by
  rw [posLogDet_def, hM.re_det_one_add_eq_prod_eigenvalues,
    Real.log_prod fun j _ ↦ by linarith [hM.eigenvalues_nonneg j]]
  have htr : M.trace.re = ∑ j, hM.isHermitian.eigenvalues j := by
    simpa using congrArg Complex.re hM.isHermitian.trace_eq_sum_eigenvalues
  rw [htr]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hpos : 0 < 1 + hM.isHermitian.eigenvalues j := by linarith [hM.eigenvalues_nonneg j]
  linarith [Real.log_le_sub_one_of_pos hpos]

/-! ### 3. Sylvester log-determinant commutativity -/

/-- Sylvester / Weinstein–Aronszajn commutativity for `Matrix.posLogDet`: for any
`X : Matrix m n ℂ` and positive-semidefinite `Q : Matrix n n ℂ`,
`posLogDet (X * Q * Xᴴ) = posLogDet (CFC.sqrt Q * Xᴴ * X * CFC.sqrt Q)`. -/
theorem PosSemidef.posLogDet_mul_conjTranspose_comm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (X : Matrix m n ℂ) {Q : Matrix n n ℂ} (hQ : Q.PosSemidef) :
    posLogDet (X * Q * Xᴴ) = posLogDet (CFC.sqrt Q * Xᴴ * X * CFC.sqrt Q) := by
  have hsq : CFC.sqrt Q * CFC.sqrt Q = Q := CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  have hS : (CFC.sqrt Q)ᴴ = CFC.sqrt Q :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Q)).1.eq
  have hmul : X * Q * Xᴴ = (X * CFC.sqrt Q) * (X * CFC.sqrt Q)ᴴ := by
    rw [Matrix.conjTranspose_mul, hS]
    conv_lhs => rw [← hsq]
    simp only [Matrix.mul_assoc]
  have hmul' : CFC.sqrt Q * Xᴴ * X * CFC.sqrt Q = (X * CFC.sqrt Q)ᴴ * (X * CFC.sqrt Q) := by
    rw [Matrix.conjTranspose_mul, hS]
    simp only [Matrix.mul_assoc]
  rw [posLogDet_def, posLogDet_def, hmul, hmul', Matrix.det_one_add_mul_comm]

/-! ### 4. Hadamard determinant and log-determinant bounds -/

/-- **Hadamard's determinant inequality** for positive-definite complex matrices: the real part of
`det A` is at most the product of the real parts of its diagonal entries. -/
theorem PosDef.re_det_le_prod_diag {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) : A.det.re ≤ ∏ i, (A i i).re := by
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hS : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).1.eq
  let v : n → EuclideanSpace ℂ n := fun j ↦ WithLp.toLp 2 (fun i ↦ CFC.sqrt A i j)
  have hgram : Matrix.gram ℂ v = A := by
    ext i j
    rw [Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct, ← hsq]
    nth_rw 1 [← hS]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [v, mul_comm]
  have hnorm (i : n) : ‖v i‖ ^ 2 = (A i i).re := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← Matrix.gram_apply, hgram]
    rfl
  simpa [hgram, hnorm] using Matrix.re_det_gram_le_prod_norm_sq (𝕜 := ℂ) v

/-- **Hadamard log-determinant inequality** for diagonally scaled positive-semidefinite matrices:
for `ξ : n → ℝ` with `∀ i, 0 ≤ ξ i` and positive-semidefinite `Λ : Matrix n n ℂ`,
`posLogDet (diag (√ξ) * Λ * diag (√ξ)) ≤ ∑ i, Real.log (1 + ξ i * (Λ i i).re)`. -/
theorem PosSemidef.posLogDet_diagonal_mul_le {n : Type*} [Fintype n] [DecidableEq n]
    {ξ : n → ℝ} (hξ : ∀ i, 0 ≤ ξ i) {Λ : Matrix n n ℂ} (hΛ : Λ.PosSemidef) :
    posLogDet (Matrix.diagonal (fun i ↦ (Real.sqrt (ξ i) : ℂ)) * Λ *
      Matrix.diagonal (fun i ↦ (Real.sqrt (ξ i) : ℂ))) ≤
      ∑ i, Real.log (1 + ξ i * (Λ i i).re) := by
  let D : Matrix n n ℂ := Matrix.diagonal fun i ↦ (Real.sqrt (ξ i) : ℂ)
  have hD : Dᴴ = D := by
    ext i j
    by_cases hij : i = j
    · simp [D, hij]
    · simp [D, hij, Ne.symm hij]
  have hM : (D * Λ * D).PosSemidef := by
    simpa only [hD] using hΛ.mul_mul_conjTranspose_same D
  have hdet : (1 + D * Λ * D).det.re ≤ ∏ i, (1 + ξ i * (Λ i i).re) := by
    have hdiag (i : n) : ((1 + D * Λ * D) i i).re = 1 + ξ i * (Λ i i).re := by
      have hsq : (Real.sqrt (ξ i) : ℂ) * (Real.sqrt (ξ i) : ℂ) = (ξ i : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hξ i)]
      simp only [D, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_diagonal,
        Matrix.diagonal_mul, Complex.add_re, Complex.one_re]
      rw [mul_right_comm, hsq, Complex.re_ofReal_mul]
    simpa only [hdiag] using hM.one_add_posDef.re_det_le_prod_diag
  have h1 : 1 ≤ (1 + D * Λ * D).det.re := by
    simpa only [RCLike.re_to_complex] using hM.one_le_re_det_one_add
  have hpos_det : 0 < (1 + D * Λ * D).det.re := by linarith
  have hnonneg_diag (i : n) : 0 ≤ (Λ i i).re :=
    (RCLike.nonneg_iff.1 (by simpa using hΛ.diag_nonneg (i := i))).1
  have hpos_term (i : n) : 0 < 1 + ξ i * (Λ i i).re := by
    have : 0 ≤ ξ i * (Λ i i).re := mul_nonneg (hξ i) (hnonneg_diag i)
    linarith
  rw [posLogDet_def, ← Real.log_prod fun i _ ↦ (hpos_term i).ne']
  exact Real.log_le_log hpos_det hdet

/-! ### 5. Concavity and first-order tangent majorization -/

private theorem IsHermitian.ofReal_re_det_complex {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) : (A.det.re : ℂ) = A.det :=
  hA.ofReal_re_det

/-- **First-order concavity inequality for `log det`** on the positive-definite cone: for
positive-definite complex matrices `A` and `B`,
`Real.log B.det.re ≤ Real.log A.det.re + (A⁻¹ * (B - A)).trace.re`. -/
theorem PosDef.log_re_det_le_add_re_trace {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    Real.log B.det.re ≤ Real.log A.det.re + (A⁻¹ * (B - A)).trace.re := by
  let S : Matrix n n ℂ := CFC.sqrt A
  let R : Matrix n n ℂ := S⁻¹
  have hsq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hS_herm : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).1.eq
  have hS_unit : IsUnit S := hA.isStrictlyPositive.isUnit_cfcSqrt A
  have hR_unit : IsUnit R := Matrix.isUnit_nonsing_inv_iff.2 hS_unit
  have hR_herm : Rᴴ = R := by
    rw [Matrix.conjTranspose_nonsing_inv, hS_herm]
  have hRR : R * R = A⁻¹ := by
    rw [← hsq, Matrix.mul_inv_rev]
  let C : Matrix n n ℂ := R * B * R
  have hC : C.PosDef := by
    have hC' : (R * B * Rᴴ).PosDef :=
      hB.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr hR_unit)
    simpa only [C, hR_herm] using hC'
  have hAdet_pos : 0 < A.det.re := (RCLike.pos_iff.1 hA.det_pos).1
  have hBdet_pos : 0 < B.det.re := (RCLike.pos_iff.1 hB.det_pos).1
  have hCdet_re : C.det.re = B.det.re / A.det.re := by
    have hCdet : C.det = B.det / A.det := by
      calc C.det = R.det * B.det * R.det := by simp [C, Matrix.det_mul]
        _ = (R * R).det * B.det := by rw [Matrix.det_mul]; ring
        _ = A⁻¹.det * B.det := by rw [hRR]
        _ = B.det / A.det := by
          rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', inv_mul_eq_div]
    have h_eq : ((C.det.re : ℝ) : ℂ) = ((B.det.re / A.det.re : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, hA.isHermitian.ofReal_re_det_complex,
        hB.isHermitian.ofReal_re_det_complex, hC.isHermitian.ofReal_re_det_complex, hCdet]
    exact Complex.ofReal_injective h_eq
  have htr : (A⁻¹ * (B - A)).trace.re = C.trace.re - Fintype.card n := by
    have hAinvA : A⁻¹ * A = 1 :=
      Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
    have htrC : (A⁻¹ * B).trace = C.trace := by
      calc (A⁻¹ * B).trace = (R * (R * B)).trace := by rw [← hRR, Matrix.mul_assoc]
        _ = ((R * B) * R).trace := Matrix.trace_mul_comm R (R * B)
        _ = C.trace := rfl
    have hsub : (A⁻¹ * (B - A)).trace = C.trace - (Fintype.card n : ℂ) := by
      rw [Matrix.mul_sub, Matrix.trace_sub, htrC, hAinvA, Matrix.trace_one]
    simpa using congrArg Complex.re hsub
  have hC_ineq : Real.log C.det.re ≤ C.trace.re - Fintype.card n := by
    have hprod : C.det.re = ∏ i, hC.isHermitian.eigenvalues i := by
      have hC_herm : C.IsHermitian := hC.isHermitian
      have h1 : ((C.det.re : ℝ) : ℂ) = ((∏ i, hC_herm.eigenvalues i : ℝ) : ℂ) := by
        rw [hC_herm.ofReal_re_det_complex, hC_herm.det_eq_prod_eigenvalues]
        simp
      exact Complex.ofReal_injective h1
    have hsum : C.trace.re = ∑ i, hC.isHermitian.eigenvalues i := by
      simpa using congrArg Complex.re hC.isHermitian.trace_eq_sum_eigenvalues
    rw [hprod, Real.log_prod fun i _ ↦ (hC.eigenvalues_pos i).ne', hsum]
    have hle : ∑ i, Real.log (hC.isHermitian.eigenvalues i) ≤
        ∑ i : n, (hC.isHermitian.eigenvalues i - 1) :=
      Finset.sum_le_sum fun i _ ↦ Real.log_le_sub_one_of_pos (hC.eigenvalues_pos i)
    simpa [Finset.sum_sub_distrib] using hle
  rw [hCdet_re, Real.log_div hBdet_pos.ne' hAdet_pos.ne'] at hC_ineq
  linarith

/-- **First-order concavity majorization** for `Q ↦ posLogDet (CFC.sqrt K * Q * CFC.sqrt K)` on
the positive-semidefinite cone. -/
theorem PosSemidef.posLogDet_sandwich_le {n : Type*} [Fintype n] [DecidableEq n]
    {K Q Q₀ : Matrix n n ℂ} (hK : K.PosSemidef) (hQ : Q.PosSemidef) (hQ₀ : Q₀.PosSemidef) :
    posLogDet (CFC.sqrt K * Q * CFC.sqrt K) ≤
      posLogDet (CFC.sqrt K * Q₀ * CFC.sqrt K) +
        ((CFC.sqrt K * (1 + CFC.sqrt K * Q₀ * CFC.sqrt K)⁻¹ * CFC.sqrt K)ᴴ *
          (Q - Q₀)).trace.re := by
  set S : Matrix n n ℂ := CFC.sqrt K
  have hS : Sᴴ = S := by
    dsimp only [S]
    rw [CFC.sqrt_eq_real_sqrt K hK.nonneg]
    exact (Matrix.LE.le.posSemidef
      (cfcₙ_nonneg (a := K) fun x _ ↦ Real.sqrt_nonneg x)).isHermitian.eq
  have hM : (S * Q * S).PosSemidef := by
    simpa only [hS] using hQ.mul_mul_conjTranspose_same S
  have hM₀ : (S * Q₀ * S).PosSemidef := by
    simpa only [hS] using hQ₀.mul_mul_conjTranspose_same S
  have hA : (1 + S * Q₀ * S).PosDef := hM₀.one_add_posDef
  have hB : (1 + S * Q * S).PosDef := hM.one_add_posDef
  have hineq := hA.log_re_det_le_add_re_trace hB
  have hgrad : (S * (1 + S * Q₀ * S)⁻¹ * S)ᴴ = S * (1 + S * Q₀ * S)⁻¹ * S := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hS,
      Matrix.conjTranspose_nonsing_inv, hA.isHermitian.eq]
    simp only [Matrix.mul_assoc]
  have htr : ((1 + S * Q₀ * S)⁻¹ * ((1 + S * Q * S) - (1 + S * Q₀ * S))).trace =
      ((S * (1 + S * Q₀ * S)⁻¹ * S)ᴴ * (Q - Q₀)).trace := by
    rw [hgrad]
    have hdiff : (1 + S * Q * S) - (1 + S * Q₀ * S) = S * (Q - Q₀) * S := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [hdiff, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  rw [htr] at hineq
  simpa only [posLogDet_def] using hineq

/-- **Jensen / concavity inequality** for `Matrix.posLogDet` over a finite convex combination of
positive-semidefinite complex matrices. -/
theorem posLogDet_finset_avg_le {ι n : Type*} [Fintype n] [DecidableEq n]
    (s : Finset ι) {w : ι → ℝ} (hw_nonneg : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    {M : ι → Matrix n n ℂ} (hM : ∀ i ∈ s, (M i).PosSemidef) :
    ∑ i ∈ s, w i * posLogDet (M i) ≤ posLogDet (∑ i ∈ s, (w i : ℂ) • M i) := by
  let Mbar : Matrix n n ℂ := ∑ i ∈ s, (w i : ℂ) • M i
  have hMbar : Mbar.PosSemidef :=
    posSemidef_sum s fun i hi ↦ (hM i hi).smul (RCLike.ofReal_nonneg.2 (hw_nonneg i hi))
  let G : Matrix n n ℂ := ((1 + Mbar)⁻¹)ᴴ
  have hsqrt1 : CFC.sqrt (1 : Matrix n n ℂ) = 1 :=
    CFC.sqrt_unique (one_mul (1 : Matrix n n ℂ)) PosSemidef.one.nonneg
  have hpoint (i : ι) (hi : i ∈ s) :
      w i * posLogDet (M i) ≤ w i * posLogDet Mbar + w i * (G * (M i - Mbar)).trace.re := by
    have hsand := PosSemidef.one.posLogDet_sandwich_le (hM i hi) hMbar
    simp only [hsqrt1, Matrix.one_mul, Matrix.mul_one] at hsand
    have hmul := mul_le_mul_of_nonneg_left hsand (hw_nonneg i hi)
    rwa [mul_add] at hmul
  have hsum_le : ∑ i ∈ s, w i * posLogDet (M i) ≤
      ∑ i ∈ s, (w i * posLogDet Mbar + w i * (G * (M i - Mbar)).trace.re) :=
    Finset.sum_le_sum hpoint
  have hfirst : ∑ i ∈ s, w i * posLogDet Mbar = posLogDet Mbar := by
    rw [← Finset.sum_mul, hw_sum, one_mul]
  have hsecond : ∑ i ∈ s, w i * (G * (M i - Mbar)).trace.re = 0 := by
    have hsum_c : (∑ i ∈ s, (w i : ℂ) • (G * (M i - Mbar))).trace = 0 := by
      have hzero : ∑ i ∈ s, (w i : ℂ) • (M i - Mbar) = 0 := by
        simp_rw [smul_sub, Finset.sum_sub_distrib]
        rw [← Finset.sum_smul (s := s) (f := fun i ↦ (w i : ℂ)) (x := Mbar),
          ← Complex.ofReal_sum, hw_sum, Complex.ofReal_one, one_smul, sub_self]
      have hmat : ∑ i ∈ s, (w i : ℂ) • (G * (M i - Mbar)) = 0 := by
        have h1 : ∀ i, (w i : ℂ) • (G * (M i - Mbar)) = G * ((w i : ℂ) • (M i - Mbar)) :=
          fun i ↦ (Matrix.mul_smul G (w i : ℂ) (M i - Mbar)).symm
        simp_rw [h1]
        have hmul_sum : ∀ t : Finset ι,
            ∑ i ∈ t, G * ((w i : ℂ) • (M i - Mbar)) =
              G * ∑ i ∈ t, (w i : ℂ) • (M i - Mbar) := by
          intro t
          classical
          induction t using Finset.induction_on with
          | empty => simp
          | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, Matrix.mul_add]
        rw [hmul_sum s, hzero, Matrix.mul_zero]
      rw [hmat, Matrix.trace_zero]
    have hre : (∑ i ∈ s, (w i : ℂ) • (G * (M i - Mbar))).trace.re = 0 := by
      rw [hsum_c, Complex.zero_re]
    rw [Matrix.trace_sum, Complex.re_sum] at hre
    simpa [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] using hre
  rw [Finset.sum_add_distrib, hfirst, hsecond, add_zero] at hsum_le
  exact hsum_le

/-! ### 6. Rank-one log-determinant increment and Sherman–Morrison update -/

private theorem IsHermitian.ofReal_re_dotProduct_mulVec {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (x : n → ℂ) :
    ((star x ⬝ᵥ A *ᵥ x).re : ℂ) = star x ⬝ᵥ A *ᵥ x := by
  rw [← Complex.conj_eq_iff_re, ← Complex.star_def, (star_dotProduct (A *ᵥ x) x).symm,
    star_mulVec, hA.eq, dotProduct_mulVec]

/-- Nonnegativity of the rank-one quadratic form `Re (bᴴ (I + M)⁻¹ b)` for positive-semidefinite
`M`. -/
theorem PosSemidef.re_dotProduct_inv_one_add_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) (b : n → ℂ) :
    0 ≤ (star b ⬝ᵥ ((1 + M)⁻¹ *ᵥ b)).re :=
  hM.one_add_posDef.inv.posSemidef.re_dotProduct_nonneg b

private lemma det_add_vecMulVec_local {n R : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {A : Matrix n n R} (hA : IsUnit A) (u v : n → R) :
    (A + Matrix.vecMulVec u v).det = A.det * (1 + v ⬝ᵥ (A⁻¹ *ᵥ u)) := by
  rw [Matrix.vecMulVec_eq Unit,
    Matrix.det_add_replicateCol_mul_replicateRow ((Matrix.isUnit_iff_isUnit_det A).mp hA)]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.replicateCol_mulVec, Matrix.replicateRow_mul_replicateCol,
    Matrix.det_unique]
  simp

/-- Exact rank-one log-determinant increment:
`posLogDet (M + b bᴴ) - posLogDet M = Real.log (1 + Re (bᴴ (I + M)⁻¹ b))`. -/
theorem PosSemidef.posLogDet_add_vecMulVec_self_star {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) (b : n → ℂ) :
    posLogDet (M + Matrix.vecMulVec b (star b)) - posLogDet M =
      Real.log (1 + (star b ⬝ᵥ ((1 + M)⁻¹ *ᵥ b)).re) := by
  have h1M := hM.one_add_posDef
  have hdet_eq : (1 + (M + Matrix.vecMulVec b (star b))).det =
      (1 + M).det * (1 + star b ⬝ᵥ ((1 + M)⁻¹ *ᵥ b)) := by
    rw [← add_assoc]
    exact det_add_vecMulVec_local h1M.isUnit b (star b)
  have hre_det : (1 + (M + Matrix.vecMulVec b (star b))).det.re =
      (1 + M).det.re * (1 + (star b ⬝ᵥ ((1 + M)⁻¹ *ᵥ b)).re) := by
    have h1 : (1 + (M + Matrix.vecMulVec b (star b))).det =
        (((1 + M).det.re * (1 + (star b ⬝ᵥ ((1 + M)⁻¹ *ᵥ b)).re) : ℝ) : ℂ) := by
      rw [hdet_eq, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,
        h1M.isHermitian.ofReal_re_det_complex, h1M.inv.isHermitian.ofReal_re_dotProduct_mulVec b]
    have h2 := (hM.add (posSemidef_vecMulVec_self_star b)).one_add_posDef.isHermitian
    exact Complex.ofReal_injective (by rw [h2.ofReal_re_det_complex, h1])
  have h1 : 1 ≤ (1 + M).det.re := by
    simpa only [RCLike.re_to_complex] using hM.one_le_re_det_one_add
  have hdet_ne : (1 + M).det.re ≠ 0 := by linarith
  have hquad_ne : 1 + (star b ⬝ᵥ ((1 + M)⁻¹ *ᵥ b)).re ≠ 0 := by
    linarith [hM.re_dotProduct_inv_one_add_nonneg b]
  rw [posLogDet_def, posLogDet_def, hre_det, Real.log_mul hdet_ne hquad_ne, add_sub_cancel_left]

/-- Positive-definite Sherman–Morrison rank-one inverse update in symmetric outer-product form. -/
theorem PosSemidef.inv_one_add_add_vecMulVec_eq {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) (b : n → ℂ) :
    (1 + (M + Matrix.vecMulVec b (star b)))⁻¹ =
      (1 + M)⁻¹ -
        Matrix.vecMulVec
          (((Real.sqrt (1 + (star b ⬝ᵥ ((1 + M)⁻¹ *ᵥ b)).re)⁻¹ : ℝ) : ℂ) • ((1 + M)⁻¹ *ᵥ b))
          (star (((Real.sqrt (1 + (star b ⬝ᵥ ((1 + M)⁻¹ *ᵥ b)).re)⁻¹ : ℝ) : ℂ) •
            ((1 + M)⁻¹ *ᵥ b))) := by
  have h1M := hM.one_add_posDef
  have hMadd : IsUnit ((1 + M) + Matrix.vecMulVec b (star b)) :=
    (add_assoc (1 : Matrix n n ℂ) M _).symm ▸
      (hM.add (posSemidef_vecMulVec_self_star b)).one_add_posDef.isUnit
  have hd : IsUnit (1 + star b ⬝ᵥ ((1 + M)⁻¹ *ᵥ b)) :=
    (Matrix.isUnit_add_vecMulVec_iff (1 + M) h1M.isUnit b (star b)).mp hMadd
  have hsm : ((1 + M) + Matrix.vecMulVec b (star b))⁻¹ =
      (1 + M)⁻¹ - (1 + star b ⬝ᵥ ((1 + M)⁻¹ *ᵥ b))⁻¹ •
        Matrix.vecMulVec ((1 + M)⁻¹ *ᵥ b) (star b ᵥ* (1 + M)⁻¹) := by
    simpa only [Ring.inverse_eq_inv'] using
      Matrix.inv_add_vecMulVec (1 + M) h1M.isUnit b (star b) hd
  rw [← add_assoc]
  rw [hsm]
  congr 1
  set A : Matrix n n ℂ := (1 + M)⁻¹
  set w : n → ℂ := A *ᵥ b
  set α : ℝ := 1 + (star b ⬝ᵥ w).re
  have hα_nonneg : 0 ≤ α := by linarith [hM.re_dotProduct_inv_one_add_nonneg b]
  have hquad : 1 + star b ⬝ᵥ w = (α : ℂ) := by
    rw [Complex.ofReal_add, Complex.ofReal_one, h1M.inv.isHermitian.ofReal_re_dotProduct_mulVec b]
  have hrow : star b ᵥ* A = star w := by
    rw [star_mulVec, h1M.inv.isHermitian.eq]
  ext i j
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  change (1 + star b ⬝ᵥ w)⁻¹ * (w i * (star b ᵥ* A) j) =
    (Real.sqrt α⁻¹ : ℂ) * w i * star ((Real.sqrt α⁻¹ : ℂ) * w j)
  rw [hquad, hrow, star_mul, Complex.star_def, Complex.conj_ofReal]
  have hsq : (Real.sqrt α⁻¹ : ℂ) * (Real.sqrt α⁻¹ : ℂ) = (α : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.2 hα_nonneg), Complex.ofReal_inv]
  calc (α : ℂ)⁻¹ * (w i * star (w j))
      = ((Real.sqrt α⁻¹ : ℂ) * (Real.sqrt α⁻¹ : ℂ)) * (w i * star (w j)) := by rw [hsq]
    _ = (Real.sqrt α⁻¹ : ℂ) * w i * (star (w j) * (Real.sqrt α⁻¹ : ℂ)) := by ring

/-! ### 7. Concrete `Fin 2` witness -/

/-- **Concrete `2 × 2` complex Hermitian witness** verifying `Matrix.posLogDet`, Hadamard's
diagonal log-determinant inequality, and both rank-one update formulas on a non-diagonal complex
positive-semidefinite matrix `M = [[2, -i], [i, 1]]` with rank-one perturbation `b = [1, i]`. -/
theorem exists_posLogDet_witness :
    Nontrivial (Fin 2) ∧
      let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, -Complex.I], ![Complex.I, 1]]
      let ξ : Fin 2 → ℝ := ![1, 4]
      let b : Fin 2 → ℂ := ![1, Complex.I]
      M.PosSemidef ∧
        posLogDet M = Real.log 5 ∧
        posLogDet (Matrix.diagonal (fun i ↦ (Real.sqrt (ξ i) : ℂ)) * M *
          Matrix.diagonal (fun i ↦ (Real.sqrt (ξ i) : ℂ))) ≤
          ∑ i, Real.log (1 + ξ i * (M i i).re) ∧
        posLogDet (M + Matrix.vecMulVec b (star b)) - posLogDet M = Real.log (1 + 3 / 5) ∧
        (1 + (M + Matrix.vecMulVec b (star b)))⁻¹ =
          Matrix.of ![![3 / 8, Complex.I / 4], ![-(Complex.I / 4), 1 / 2]] := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  set U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![Complex.I, 0]]
  set M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, -Complex.I], ![Complex.I, 1]]
  set ξ : Fin 2 → ℝ := ![1, 4]
  set b : Fin 2 → ℂ := ![1, Complex.I]
  have hM_eq : M = U * Uᴴ := by
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp [M, U, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hM : M.PosSemidef := hM_eq ▸ posSemidef_self_mul_conjTranspose U
  have h1M_det : (1 + M).det.re = 5 := by
    have hdet : (1 + M).det = (5 : ℂ) := by
      rw [Matrix.det_fin_two]
      simp [M]
      ring_nf
    rw [hdet]
    norm_num
  have hposLogDet : posLogDet M = Real.log 5 := by
    rw [posLogDet_def, h1M_det]
  have hHad :
      posLogDet (Matrix.diagonal (fun i ↦ (Real.sqrt (ξ i) : ℂ)) * M *
        Matrix.diagonal (fun i ↦ (Real.sqrt (ξ i) : ℂ))) ≤
        ∑ i, Real.log (1 + ξ i * (M i i).re) :=
    hM.posLogDet_diagonal_mul_le (fun i ↦ by fin_cases i <;> norm_num [ξ])
  have h1Minv : (1 + M)⁻¹ =
      Matrix.of ![![2 / 5, Complex.I / 5], ![-(Complex.I / 5), 3 / 5]] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp [M, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals ring_nf
    all_goals norm_num [Complex.I_sq]
  have hwb : (1 + M)⁻¹ *ᵥ b = ![1 / 5, 2 * Complex.I / 5] := by
    rw [h1Minv]
    ext i
    fin_cases i
    all_goals simp [b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    all_goals ring_nf
    norm_num [Complex.I_sq]
  have hquad : (star b ⬝ᵥ ((1 + M)⁻¹ *ᵥ b)).re = 3 / 5 := by
    rw [hwb]
    have hdot : star b ⬝ᵥ ![1 / 5, 2 * Complex.I / 5] = (3 / 5 : ℂ) := by
      simp [b, dotProduct, Fin.sum_univ_two]
      ring_nf
      norm_num [Complex.I_sq]
    rw [hdot]
    norm_num
  have hRank1_log :
      posLogDet (M + Matrix.vecMulVec b (star b)) - posLogDet M = Real.log (1 + 3 / 5) := by
    rw [hM.posLogDet_add_vecMulVec_self_star b, hquad]
  have hRank1_inv : (1 + (M + Matrix.vecMulVec b (star b)))⁻¹ =
      Matrix.of ![![3 / 8, Complex.I / 4], ![-(Complex.I / 4), 1 / 2]] := by
    rw [hM.inv_one_add_add_vecMulVec_eq b, hquad, hwb, h1Minv]
    generalize hs_def : ((Real.sqrt (1 + 3 / 5 : ℝ)⁻¹ : ℝ) : ℂ) = s
    have hs_conj : (starRingEnd ℂ) s = s := by rw [← hs_def, Complex.conj_ofReal]
    have hs_sq : s ^ 2 = (5 / 8 : ℂ) := by
      rw [← hs_def, sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have houter :
        Matrix.vecMulVec (s • (![1 / 5, 2 * Complex.I / 5] : Fin 2 → ℂ))
          (star (s • (![1 / 5, 2 * Complex.I / 5] : Fin 2 → ℂ))) =
          Matrix.of ![![s ^ 2 / 25, -(2 * Complex.I * s ^ 2 / 25)],
            ![2 * Complex.I * s ^ 2 / 25, 4 * s ^ 2 / 25]] := by
      ext i j
      fin_cases i <;> fin_cases j
      all_goals simp [Matrix.vecMulVec_apply, hs_conj]
      all_goals ring_nf
      simp [Complex.I_sq]
      ring
    rw [houter, hs_sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  exact ⟨hM, hposLogDet, hHad, hRank1_log, hRank1_inv⟩

end Matrix
