module

public import PaperLib.Analysis.OperatorAlgebraClassification.QuantumCorrelations
public import PaperLib.Analysis.OperatorAlgebraClassification.TsirelsonGnsHelper
public import PaperLib.Analysis.OperatorAlgebraClassification.TsirelsonMatrixHelper
import PaperLib.Analysis.OperatorAlgebraClassification.TsirelsonSpectralHelper

/-!
# `3 × 3` Block-Matrix Identities and Tracial `L^2` Propagation Helpers

This module provides exact algebraic identities for `3 × 3` block operators on
`Mat3Hilbert H₀` together with the normalized Hilbert-Schmidt norm `trL2` and
master `L^2` propagation inequalities used by `TsirelsonJordanHelper` and `TsirelsonConnes`.

## Main declarations

* `VonNeumannAlgebra.liftDiag`, `VonNeumannAlgebra.liftPi`, `VonNeumannAlgebra.liftU01`,
  `VonNeumannAlgebra.liftV01`: diagonal and off-diagonal $3 \times 3$ block operators on
  `Mat3Hilbert H₀`.
* `VonNeumannAlgebra.liftD0_jordan_U1`, `VonNeumannAlgebra.liftD0_jordan_V1`,
  `VonNeumannAlgebra.liftD0_jordan_D0`, `VonNeumannAlgebra.liftU01_jordan_V01`: exact
  block-matrix Jordan product and commutator identities.
* `VonNeumannAlgebra.trL2`: normalized Hilbert–Schmidt ($L^2$) norm on $K \times K$ matrices.
* `VonNeumannAlgebra.frobNormSq_mul_le_trace_pos_sq`,
  `VonNeumannAlgebra.frobNormSq_mul_le_trace_pos_pos`,
  `VonNeumannAlgebra.frobNormSq_linComb_le_of_eq_zero`,
  `VonNeumannAlgebra.frobNormSq_mul_le_of_ortho`: master tracial $L^2$ propagation inequalities.
-/

@[expose] public section
noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix BigOperators
open TauCeti

namespace VonNeumannAlgebra

section Mat3Identities

/-! ### Section 1: Exact `3 × 3` Block-Matrix Identities in `N = M_3(M_0)` -/

/-- Diagonal block operator placing `T` in the `(i, i)` entry of `Mat3Hilbert H₀`. -/
def liftDiag {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    (i : Fin 3) (T : H₀ →L[ℂ] H₀) : Mat3Hilbert H₀ →L[ℂ] Mat3Hilbert H₀ :=
  mat3LeftCLM (Matrix.single i i T)

/-- Diagonal block projection onto the `i`-th summand of `Mat3Hilbert H₀`. -/
def liftPi {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    (i : Fin 3) : Mat3Hilbert H₀ →L[ℂ] Mat3Hilbert H₀ :=
  liftDiag i 1

/-- Self-adjoint off-diagonal `(0, 1)`-block operator associated with `T`. -/
def liftU01 {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] (T : H₀ →L[ℂ] H₀) : Mat3Hilbert H₀ →L[ℂ] Mat3Hilbert H₀ :=
  mat3LeftCLM (mat3OffDiag 0 1 T)

/-- Self-adjoint off-diagonal `(0, 1)`-block operator associated with `i • T`. -/
def liftV01 {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] (T : H₀ →L[ℂ] H₀) : Mat3Hilbert H₀ →L[ℂ] Mat3Hilbert H₀ :=
  mat3LeftCLM (mat3OffDiag 0 1 (Complex.I • T))

/-- If `T` is self-adjoint, then the diagonal block operator `liftDiag i T` is
self-adjoint. -/
lemma liftDiag_sa {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] (i : Fin 3) {T : H₀ →L[ℂ] H₀} (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (liftDiag i T) := by
  rw [IsSelfAdjoint, liftDiag, ← mat3LeftCLM_star]; congr 1
  refine Matrix.ext fun r s ↦ ?_
  change star (Matrix.single i i T s r) = Matrix.single i i T r s
  fin_cases i <;> fin_cases r <;> fin_cases s <;> simp [hT.star_eq]

/-- The operator norm of `liftDiag i T` is bounded above by `‖T‖`. -/
lemma norm_liftDiag_le {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    (i : Fin 3) (T : H₀ →L[ℂ] H₀) : ‖liftDiag i T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v ↦ ?_
  have hsq : ‖liftDiag i T v‖ ^ 2 ≤ (‖T‖ * ‖v‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · have hi : liftDiag i T v (i, c) = T (v (i, c)) := by
        rw [liftDiag, mat3LeftCLM_apply, Fin.sum_univ_three]
        fin_cases i <;> simp
      rw [hi]
      calc ‖T (v (i, c))‖ ^ 2 ≤ (‖T‖ * ‖v (i, c)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
        _ = ‖T‖ ^ 2 * ‖v (i, c)‖ ^ 2 := mul_pow _ _ _
        _ ≤ ‖T‖ ^ 2 * ∑ r : Fin 3, ‖v (r, c)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun r : Fin 3 ↦ ‖v (r, c)‖ ^ 2)
                (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)) (sq_nonneg _)
    · intro r _ hr
      have h0 : liftDiag i T v (r, c) = 0 := by
        rw [liftDiag, mat3LeftCLM_apply]
        exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hr]
      simp [h0]
    · simp
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

/-- The three diagonal block projections `liftPi 0`, `liftPi 1`, `liftPi 2` form a complete
PVM system on `Mat3Hilbert H₀`. -/
lemma isCompletePVMSystem_liftPi {H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] [CompleteSpace H₀] :
    CStarAlgebra.IsCompletePVMSystem (Mat3Hilbert H₀) (fun _ : Unit ↦ liftPi (H₀ := H₀)) := by
  rw [CStarAlgebra.isCompletePVMSystem_iff]
  refine ⟨fun _ i ↦ ⟨?_, liftDiag_sa i (IsSelfAdjoint.one _)⟩, fun _ i j hij ↦ ?_, fun _ ↦ ?_⟩
  · change liftPi i * liftPi i = liftPi i
    rw [liftPi, liftDiag, ← mat3LeftCLM_mul]; congr 1
    refine Matrix.ext fun r s ↦ ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases r <;> fin_cases s <;> simp
  · rw [liftPi, liftPi, liftDiag, liftDiag, ← mat3LeftCLM_mul]
    have h0 : Matrix.single i i (1 : H₀ →L[ℂ] H₀) * Matrix.single j j 1 = 0 := by
      refine Matrix.ext fun r s ↦ ?_
      simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.zero_apply]
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | (fin_cases r <;> fin_cases s <;> simp)
    rw [h0]; ext v p; simp [mat3LeftCLM_apply]
  · rw [← mat3LeftCLM_one]
    have hsum : ∑ i : Fin 3, liftPi (H₀ := H₀) i =
        mat3LeftCLM (∑ i : Fin 3, Matrix.single i i (1 : H₀ →L[ℂ] H₀)) := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three, liftPi, liftPi, liftPi, liftDiag, liftDiag,
        liftDiag, mat3LeftCLM_add, mat3LeftCLM_add]
    rw [hsum]; congr 1; refine Matrix.ext fun r s ↦ ?_
    simp only [Matrix.sum_apply, Fin.sum_univ_three, Matrix.one_apply]
    fin_cases r <;> fin_cases s <;> simp

/-- Distinct diagonal blocks are orthogonal: `liftPi i * liftDiag j T = 0` for `i ≠ j`. -/
lemma liftPi_mul_liftDiag_eq_zero {H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] {i j : Fin 3} (hij : i ≠ j) (T : H₀ →L[ℂ] H₀) :
    liftPi i * liftDiag j T = 0 := by
  rw [liftPi, liftDiag, liftDiag, ← mat3LeftCLM_mul]
  have h0 : Matrix.single i i (1 : H₀ →L[ℂ] H₀) * Matrix.single j j T = 0 := by
    refine Matrix.ext fun r s ↦ ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | (fin_cases r <;> fin_cases s <;> simp)
  rw [h0]; ext v p; simp [mat3LeftCLM_apply]

/-- The square of `liftU01 1` is the block projection `liftPi 0 + liftPi 1`. -/
lemma liftU01_sq_one {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] :
    liftU01 (1 : H₀ →L[ℂ] H₀) * liftU01 1 = liftPi 0 + liftPi 1 := by
  rw [liftU01, liftPi, liftPi, liftDiag, liftDiag, ← mat3LeftCLM_mul, ← mat3LeftCLM_add]; congr 1
  refine Matrix.ext fun r s ↦ ?_
  simp only [Matrix.mul_apply, Matrix.add_apply, mat3OffDiag_apply, Fin.sum_univ_three]
  fin_cases r <;> fin_cases s <;> simp

/-- The square of `liftV01 1` is the block projection `liftPi 0 + liftPi 1`. -/
lemma liftV01_sq_one {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] :
    liftV01 (1 : H₀ →L[ℂ] H₀) * liftV01 1 = liftPi 0 + liftPi 1 := by
  rw [liftV01, liftPi, liftPi, liftDiag, liftDiag, ← mat3LeftCLM_mul, ← mat3LeftCLM_add]; congr 1
  refine Matrix.ext fun r s ↦ ?_
  simp only [Matrix.mul_apply, Matrix.add_apply, mat3OffDiag_apply, Fin.sum_univ_three,
    star_smul, star_one, Complex.star_def, Complex.conj_I]
  fin_cases r <;> fin_cases s <;> simp [smul_smul, Complex.I_mul_I]

/-- The off-diagonal unit generators `liftU01 1` and `liftV01 1` anticommute. -/
lemma liftU01_anti_liftV01_one {H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] [CompleteSpace H₀] :
    liftU01 (1 : H₀ →L[ℂ] H₀) * liftV01 1 + liftV01 1 * liftU01 1 = 0 := by
  rw [liftU01, liftV01, ← mat3LeftCLM_mul, ← mat3LeftCLM_mul, ← mat3LeftCLM_add]
  have h0 : mat3OffDiag 0 1 (1 : H₀ →L[ℂ] H₀) * mat3OffDiag 0 1 (Complex.I • 1) +
      mat3OffDiag 0 1 (Complex.I • 1) * mat3OffDiag 0 1 1 = 0 := by
    refine Matrix.ext fun r s ↦ ?_
    simp only [Matrix.add_apply, Matrix.mul_apply, mat3OffDiag_apply, Fin.sum_univ_three,
      star_smul, star_one, Complex.star_def, Complex.conj_I, Matrix.zero_apply]
    fin_cases r <;> fin_cases s <;> simp
  rw [h0]; ext v p; simp [mat3LeftCLM_apply]

/-- For self-adjoint `T`, the Jordan product of `liftDiag 0 T` and `liftU01 1` equals
`liftU01 T`. -/
lemma liftD0_jordan_U1 {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] {T : H₀ →L[ℂ] H₀} (hT : IsSelfAdjoint T) :
    liftDiag 0 T * liftU01 1 + liftU01 1 * liftDiag 0 T = liftU01 T := by
  rw [liftDiag, liftU01, liftU01, ← mat3LeftCLM_mul, ← mat3LeftCLM_mul, ← mat3LeftCLM_add]; congr 1
  refine Matrix.ext fun r s ↦ ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, mat3OffDiag_apply, Fin.sum_univ_three]
  fin_cases r <;> fin_cases s <;> simp [hT.star_eq]

/-- For self-adjoint `T`, the Jordan product of `liftDiag 0 T` and `liftV01 1` equals
`liftV01 T`. -/
lemma liftD0_jordan_V1 {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] {T : H₀ →L[ℂ] H₀} (hT : IsSelfAdjoint T) :
    liftDiag 0 T * liftV01 1 + liftV01 1 * liftDiag 0 T = liftV01 T := by
  rw [liftDiag, liftV01, liftV01, ← mat3LeftCLM_mul, ← mat3LeftCLM_mul, ← mat3LeftCLM_add]; congr 1
  refine Matrix.ext fun r s ↦ ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, mat3OffDiag_apply, Fin.sum_univ_three,
    star_smul, star_one, Complex.star_def, Complex.conj_I]
  fin_cases r <;> fin_cases s <;> simp [hT.star_eq]

/-- The Jordan product of two `(0, 0)`-block operators equals `liftDiag 0 (S * T + T * S)`. -/
lemma liftD0_jordan_D0 {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    (S T : H₀ →L[ℂ] H₀) :
    liftDiag 0 S * liftDiag 0 T + liftDiag 0 T * liftDiag 0 S = liftDiag 0 (S * T + T * S) := by
  rw [liftDiag, liftDiag, liftDiag, ← mat3LeftCLM_mul, ← mat3LeftCLM_mul, ← mat3LeftCLM_add]
  congr 1; refine Matrix.ext fun r s ↦ ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases r <;> fin_cases s <;> simp

/-- For self-adjoint `S` and `T`, the anticommutator `liftU01 S * liftV01 T +
liftV01 T * liftU01 S` recovers the difference of diagonal blocks for
`(-Complex.I) • (S * T - T * S)`. -/
lemma liftU01_jordan_V01 {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] {S T : H₀ →L[ℂ] H₀} (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T) :
    liftU01 S * liftV01 T + liftV01 T * liftU01 S =
      liftDiag 0 ((-Complex.I) • (S * T - T * S)) -
        liftDiag 1 ((-Complex.I) • (S * T - T * S)) := by
  have hsub : liftDiag 0 ((-Complex.I) • (S * T - T * S)) -
        liftDiag 1 ((-Complex.I) • (S * T - T * S)) =
      mat3LeftCLM (Matrix.single 0 0 ((-Complex.I) • (S * T - T * S)) +
        (-1 : ℂ) • Matrix.single 1 1 ((-Complex.I) • (S * T - T * S))) := by
    rw [mat3LeftCLM_add, mat3LeftCLM_smul, liftDiag, liftDiag, neg_one_smul, sub_eq_add_neg]
  rw [liftU01, liftV01, ← mat3LeftCLM_mul, ← mat3LeftCLM_mul, ← mat3LeftCLM_add, hsub]; congr 1
  refine Matrix.ext fun r s ↦ ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, mat3OffDiag_apply,
    Fin.sum_univ_three, star_smul, Complex.star_def, Complex.conj_I, hS.star_eq, hT.star_eq]
  fin_cases r <;> fin_cases s <;> simp [smul_sub]

end Mat3Identities

section MasterL2Lemmas

/-! ### Section 2: Tracial `L^2` Norm Helpers and Master Propagation Lemmas -/

/-- Normalized Hilbert–Schmidt ($L^2$) norm $\sqrt{\|M\|_F^2 / K}$ on $K \times K$ complex
matrices. -/
def trL2 {K : ℕ} (M : Matrix (Fin K) (Fin K) ℂ) : ℝ :=
  Real.sqrt (frobNormSq M / (K : ℝ))

/-- Definitional unfolding of the normalized Hilbert–Schmidt norm `trL2`. -/
lemma trL2_def {K : ℕ} (M : Matrix (Fin K) (Fin K) ℂ) :
    trL2 M = Real.sqrt (frobNormSq M / (K : ℝ)) := rfl

/-- The normalized Hilbert–Schmidt norm `trL2 M` is nonnegative. -/
lemma trL2_nonneg {K : ℕ} (M : Matrix (Fin K) (Fin K) ℂ) : 0 ≤ trL2 M :=
  Real.sqrt_nonneg _

/-- Triangle inequality for `trL2` under matrix addition (for `1 ≤ K`). -/
lemma trL2_add_le {K : ℕ} (hK : 1 ≤ K) (A B : Matrix (Fin K) (Fin K) ℂ) :
    trL2 (A + B) ≤ trL2 A + trL2 B := by
  have h := sqrt_matrixTracialL2NormSq_add_le hK A B
  rwa [matrixTracialL2NormSq_ofMatrix hK, matrixTracialL2NormSq_ofMatrix hK,
    matrixTracialL2NormSq_ofMatrix hK] at h

/-- Triangle inequality for `trL2` under matrix subtraction (for `1 ≤ K`). -/
lemma trL2_sub_le {K : ℕ} (hK : 1 ≤ K) (A B : Matrix (Fin K) (Fin K) ℂ) :
    trL2 (A - B) ≤ trL2 A + trL2 B := by
  have h := sqrt_matrixTracialL2NormSq_sub_le hK A B
  rwa [matrixTracialL2NormSq_ofMatrix hK, matrixTracialL2NormSq_ofMatrix hK,
    matrixTracialL2NormSq_ofMatrix hK] at h

/-- Negation preserves the normalized Hilbert–Schmidt norm `trL2`. -/
@[simp]
lemma trL2_neg {K : ℕ} (A : Matrix (Fin K) (Fin K) ℂ) : trL2 (-A) = trL2 A := by
  dsimp [trL2]; congr 2; rw [show -A = (-1 : ℂ) • A by simp, frobNormSq_smul]; simp

/-- Symmetry of the `trL2` distance: `trL2 (A - B) = trL2 (B - A)`. -/
lemma trL2_sub_comm {K : ℕ} (A B : Matrix (Fin K) (Fin K) ℂ) :
    trL2 (A - B) = trL2 (B - A) := by rw [← trL2_neg, neg_sub]

/-- Homogeneity of `trL2` under complex scalar multiplication. -/
lemma trL2_smul {K : ℕ} (c : ℂ) (A : Matrix (Fin K) (Fin K) ℂ) :
    trL2 (c • A) = ‖c‖ * trL2 A := by
  dsimp [trL2]
  rw [frobNormSq_smul, mul_div_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- The normalized Hilbert–Schmidt norm `trL2` is invariant under conjugate transposition. -/
lemma trL2_conjTranspose {K : ℕ} (A : Matrix (Fin K) (Fin K) ℂ) :
    trL2 Aᴴ = trL2 A := by dsimp [trL2]; rw [frobNormSq_conjTranspose]

/-- Left multiplication by `A` scales `trL2 B` by at most `‖CStarMatrix.ofMatrix A‖`. -/
lemma trL2_mul_left_le {K : ℕ} (hK : 1 ≤ K) (A B : Matrix (Fin K) (Fin K) ℂ) :
    trL2 (A * B) ≤ ‖CStarMatrix.ofMatrix A‖ * trL2 B := by
  have h := sqrt_matrixTracialL2NormSq_mul_left_le hK A B
  rwa [matrixTracialL2NormSq_ofMatrix hK, matrixTracialL2NormSq_ofMatrix hK] at h

/-- Right multiplication by `B` scales `trL2 A` by at most `‖CStarMatrix.ofMatrix B‖`. -/
lemma trL2_mul_right_le {K : ℕ} (hK : 1 ≤ K) (A B : Matrix (Fin K) (Fin K) ℂ) :
    trL2 (A * B) ≤ trL2 A * ‖CStarMatrix.ofMatrix B‖ := by
  have h := sqrt_matrixTracialL2NormSq_mul_right_le hK A B
  rwa [matrixTracialL2NormSq_ofMatrix hK, matrixTracialL2NormSq_ofMatrix hK] at h

/-- Triangle inequality for `trL2` differences:
`trL2 (A - C) ≤ trL2 (A - B) + trL2 (B - C)`. -/
lemma trL2_sub_trans {K : ℕ} (hK : 1 ≤ K) (A B C : Matrix (Fin K) (Fin K) ℂ) :
    trL2 (A - C) ≤ trL2 (A - B) + trL2 (B - C) := by
  rw [show A - C = (A - B) + (B - C) by abel]; exact trL2_add_le hK _ _

/-- Finite-sum triangle inequality for `trL2` (for `1 ≤ K`). -/
lemma trL2_sum_le {K : ℕ} (hK : 1 ≤ K) {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin K) (Fin K) ℂ) :
    trL2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, trL2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [trL2, frobNormSq_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (trL2_add_le hK _ _).trans (add_le_add le_rfl ih)

/-- The normalized trace modulus `‖(K : ℂ)⁻¹ * M.trace‖` is bounded above by `trL2 M`. -/
lemma norm_trace_div_le_trL2 {K : ℕ} (hK : 1 ≤ K) (M : Matrix (Fin K) (Fin K) ℂ) :
    ‖(K : ℂ)⁻¹ * M.trace‖ ≤ trL2 M := by
  have _ : NeZero K := ⟨by omega⟩
  have h := norm_normalizedTrace_le_sqrt_l2 hK M
  rwa [CStarMatrix.normalizedTrace_apply, CStarMatrix.ofMatrix.symm_apply_apply,
    matrixTracialL2NormSq_ofMatrix hK] at h

/-- Submultiplicativity wrapper for operator-norm bounds on `CStarMatrix.ofMatrix (A * B)`. -/
lemma ofMatrix_mul_norm_le {K : ℕ} {A B : Matrix (Fin K) (Fin K) ℂ} {a b : ℝ}
    (ha : ‖CStarMatrix.ofMatrix A‖ ≤ a) (hb : ‖CStarMatrix.ofMatrix B‖ ≤ b) :
    ‖CStarMatrix.ofMatrix (A * B)‖ ≤ a * b := by
  change ‖CStarMatrix.ofMatrix A * CStarMatrix.ofMatrix B‖ ≤ a * b
  exact (norm_mul_le _ _).trans
    (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

/-- Combines `trL2_mul_left_le` with given upper bounds on `‖CStarMatrix.ofMatrix A‖` and
`trL2 B`. -/
lemma trL2_mul_left_bound {K : ℕ} (hK : 1 ≤ K) {A B : Matrix (Fin K) (Fin K) ℂ} {a b : ℝ}
    (ha : ‖CStarMatrix.ofMatrix A‖ ≤ a) (hb : trL2 B ≤ b) :
    trL2 (A * B) ≤ a * b :=
  (trL2_mul_left_le hK A B).trans
    (mul_le_mul ha hb (trL2_nonneg _) ((norm_nonneg _).trans ha))

/-- Combines `trL2_mul_right_le` with given upper bounds on `trL2 A` and
`‖CStarMatrix.ofMatrix B‖`. -/
lemma trL2_mul_right_bound {K : ℕ} (hK : 1 ≤ K) {A B : Matrix (Fin K) (Fin K) ℂ} {a b : ℝ}
    (ha : trL2 A ≤ a) (hb : ‖CStarMatrix.ofMatrix B‖ ≤ b) :
    trL2 (A * B) ≤ a * b :=
  (trL2_mul_right_le hK A B).trans
    (mul_le_mul ha hb (norm_nonneg _) ((trL2_nonneg _).trans ha))

/-- For any complex number `z`, the real part of `star z * z` equals `‖z‖ ^ 2`. -/
lemma re_star_mul_self (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

private lemma spectral_bounds_01 {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℂ}
    (hQh : Q.IsHermitian) (hQ0 : ∀ v, 0 ≤ (star v ⬝ᵥ (Q *ᵥ v)).re)
    (hQ1 : ∀ v, (star v ⬝ᵥ (Q *ᵥ v)).re ≤ ∑ r : Fin K, ‖v r‖ ^ 2) :
    let U : Matrix (Fin K) (Fin K) ℂ := hQh.eigenvectorUnitary
    let ev : Fin K → ℝ := hQh.eigenvalues
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Q = U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ ∧
    ∀ r, 0 ≤ ev r ∧ ev r ≤ 1 := by
  intro U ev
  have hUl : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hQh.eigenvectorUnitary.2
  have hUr : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hQh.eigenvectorUnitary.2
  have hsp : Q = U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ := by
    have h := hQh.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h
    simpa [U, ev, Matrix.mul_assoc, Matrix.star_eq_conjTranspose] using h
  refine ⟨hUl, hUr, hsp, fun r ↦ ?_⟩
  let v : Fin K → ℂ := fun i ↦ U i r
  have hv1 : ∑ i : Fin K, ‖v i‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re (show (Uᴴ * U) r r = 1 by rw [hUl]; simp)
    rw [Matrix.mul_apply, Complex.re_sum, Complex.one_re] at hre
    rw [← hre]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖U i r‖ ^ 2 = (star (U i r) * U i r).re; exact (re_star_mul_self (U i r)).symm
  have hqv : (star v ⬝ᵥ (Q *ᵥ v)).re = ev r := by
    have hQv : Q *ᵥ v = (ev r : ℂ) • v := by
      ext i; change (Q * U) i r = (ev r : ℂ) * U i r
      rw [show Q * U = U * Matrix.diagonal (RCLike.ofReal ∘ ev) by
        rw [hsp, Matrix.mul_assoc, hUl, Matrix.mul_one], Matrix.mul_diagonal]; simp [mul_comm]
    rw [hQv, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, show (star v ⬝ᵥ v).re = 1 by
        rw [← hv1, dotProduct, Complex.re_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.star_apply, re_star_mul_self], mul_one]
  exact ⟨hqv ▸ hQ0 v, hqv ▸ (hQ1 v).trans hv1.le⟩

/-- If `Q` is a Hermitian positive contraction and `A` is Hermitian, then
`frobNormSq (Q * A) ≤ (Q * (A * A)).trace.re`. -/
lemma frobNormSq_mul_le_trace_pos_sq {K : ℕ} {Q A : Matrix (Fin K) (Fin K) ℂ}
    (hQh : Q.IsHermitian) (hQ0 : ∀ v, 0 ≤ (star v ⬝ᵥ (Q *ᵥ v)).re)
    (hQ1 : ∀ v, (star v ⬝ᵥ (Q *ᵥ v)).re ≤ ∑ r : Fin K, ‖v r‖ ^ 2)
    (hAh : A.IsHermitian) :
    frobNormSq (Q * A) ≤ (Q * (A * A)).trace.re := by
  classical
  obtain ⟨hUl, hUr, hspec, hev_b⟩ := spectral_bounds_01 hQh hQ0 hQ1
  let U : Matrix (Fin K) (Fin K) ℂ := hQh.eigenvectorUnitary
  let ev : Fin K → ℝ := hQh.eigenvalues
  have hUQU : Uᴴ * Q * U = Matrix.diagonal (RCLike.ofReal ∘ ev) := by
    conv_lhs => rw [hspec]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hUl, Matrix.one_mul, Matrix.mul_assoc, hUl,
      Matrix.mul_one]
  let A' : Matrix (Fin K) (Fin K) ℂ := Uᴴ * A * U
  have hA'h : A'.IsHermitian := by
    rw [Matrix.IsHermitian]; dsimp [A']; simp [Matrix.conjTranspose_mul, hAh.eq, Matrix.mul_assoc]
  have hQA_conj : Uᴴ * (Q * A) * U = Matrix.diagonal (RCLike.ofReal ∘ ev) * A' := by
    rw [← hUQU]; dsimp [A']; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul]
  have hLHS : frobNormSq (Q * A) = ∑ r : Fin K, ∑ s : Fin K, ev r ^ 2 * ‖A' r s‖ ^ 2 := by
    rw [← frobNormSq_conj_unitary hUr (Q * A), hQA_conj, frobNormSq_def]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.diagonal_mul, norm_mul, mul_pow, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hRHS : (Q * (A * A)).trace.re = ∑ r : Fin K, ∑ s : Fin K, ev r * ‖A' r s‖ ^ 2 := by
    have htr : (Q * (A * A)).trace = (Uᴴ * (Q * (A * A)) * U).trace := by
      rw [Matrix.trace_mul_comm (Uᴴ * _), ← Matrix.mul_assoc U, hUr, Matrix.one_mul]
    have hconj : Uᴴ * (Q * (A * A)) * U = Matrix.diagonal (RCLike.ofReal ∘ ev) * (A' * A') := by
      rw [← hUQU]; dsimp [A']; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul, ← Matrix.mul_assoc U Uᴴ, hUr,
        Matrix.one_mul]
    rw [htr, hconj, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.diagonal_mul, Matrix.mul_apply, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs : A' s r = star (A' r s) := by
      simpa [Matrix.conjTranspose_apply] using congrArg (fun M : Matrix _ _ ℂ ↦ M s r) hA'h.eq.symm
    rw [hs, mul_comm (A' r s), re_star_mul_self]
  rw [hLHS, hRHS]
  refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (by nlinarith [hev_b r]) (sq_nonneg _)

/-- If `Q₁` and `Q₂` are Hermitian positive contractions, then
`frobNormSq (Q₁ * Q₂) ≤ (Q₁ * Q₂).trace.re`. -/
lemma frobNormSq_mul_le_trace_pos_pos {K : ℕ} {Q₁ Q₂ : Matrix (Fin K) (Fin K) ℂ}
    (hQ₁h : Q₁.IsHermitian) (hQ₁0 : ∀ v, 0 ≤ (star v ⬝ᵥ (Q₁ *ᵥ v)).re)
    (hQ₁1 : ∀ v, (star v ⬝ᵥ (Q₁ *ᵥ v)).re ≤ ∑ r : Fin K, ‖v r‖ ^ 2)
    (hQ₂h : Q₂.IsHermitian) (hQ₂0 : ∀ v, 0 ≤ (star v ⬝ᵥ (Q₂ *ᵥ v)).re)
    (hQ₂1 : ∀ v, (star v ⬝ᵥ (Q₂ *ᵥ v)).re ≤ ∑ r : Fin K, ‖v r‖ ^ 2) :
    frobNormSq (Q₁ * Q₂) ≤ (Q₁ * Q₂).trace.re := by
  classical
  obtain ⟨hUl, hUr, hsp₁, hev₁⟩ := spectral_bounds_01 hQ₁h hQ₁0 hQ₁1
  obtain ⟨hVl, hVr, hsp₂, hev₂⟩ := spectral_bounds_01 hQ₂h hQ₂0 hQ₂1
  let U : Matrix (Fin K) (Fin K) ℂ := hQ₁h.eigenvectorUnitary
  let V : Matrix (Fin K) (Fin K) ℂ := hQ₂h.eigenvectorUnitary
  let ev₁ : Fin K → ℝ := hQ₁h.eigenvalues
  let ev₂ : Fin K → ℝ := hQ₂h.eigenvalues
  let W : Matrix (Fin K) (Fin K) ℂ := Uᴴ * V
  have hQ₁Q₂ : Uᴴ * (Q₁ * Q₂) * V =
      Matrix.diagonal (RCLike.ofReal ∘ ev₁) * W * Matrix.diagonal (RCLike.ofReal ∘ ev₂) := by
    have h1 : Uᴴ * Q₁ = Matrix.diagonal (RCLike.ofReal ∘ ev₁) * Uᴴ := by
      rw [hsp₁, ← Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hUl, Matrix.one_mul]
    have h2 : Q₂ * V = V * Matrix.diagonal (RCLike.ofReal ∘ ev₂) := by
      rw [hsp₂, Matrix.mul_assoc, hVl, Matrix.mul_one]
    calc Uᴴ * (Q₁ * Q₂) * V = (Uᴴ * Q₁) * (Q₂ * V) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (RCLike.ofReal ∘ ev₁) * W * Matrix.diagonal (RCLike.ofReal ∘ ev₂) := by
          rw [h1, h2]; dsimp [W]; simp only [Matrix.mul_assoc]
  have hLHS : frobNormSq (Q₁ * Q₂) =
      ∑ r : Fin K, ∑ s : Fin K, ev₁ r ^ 2 * ev₂ s ^ 2 * ‖W r s‖ ^ 2 := by
    have h1 : frobNormSq (Q₁ * Q₂) = frobNormSq (Uᴴ * (Q₁ * Q₂) * V) := by
      rw [← frobNormSq_eq_trace_conjTranspose_mul, ← frobNormSq_eq_trace_conjTranspose_mul]
      congr 1; simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul, Matrix.trace_mul_comm Vᴴ]
      simp only [Matrix.mul_assoc]; rw [hVr, Matrix.mul_one]
    rw [h1, hQ₁Q₂, frobNormSq_def]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, norm_mul, norm_mul, mul_pow, mul_pow,
      Function.comp_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  have hRHS : (Q₁ * Q₂).trace.re = ∑ r : Fin K, ∑ s : Fin K, ev₁ r * ev₂ s * ‖W r s‖ ^ 2 := by
    have htr : (Q₁ * Q₂).trace = ((Uᴴ * (Q₁ * Q₂) * V) * Wᴴ).trace := by
      dsimp [W]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc _ V, ← Matrix.mul_assoc V Vᴴ, hVr, Matrix.one_mul,
        Matrix.trace_mul_comm (Uᴴ * _), ← Matrix.mul_assoc U, hUr, Matrix.one_mul]
    rw [htr, hQ₁Q₂, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply,
      Function.comp_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    have hmul : (ev₁ r : ℂ) * W r s * (ev₂ s : ℂ) * star (W r s) =
        ((ev₁ r * ev₂ s : ℝ) : ℂ) * (star (W r s) * W r s) := by push_cast; ring
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      re_star_mul_self]
  rw [hLHS, hRHS]
  refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
  have h1 := hev₁ r; have h2 := hev₂ s
  have hprod : ev₁ r ^ 2 * ev₂ s ^ 2 ≤ ev₁ r * ev₂ s :=
    (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (by nlinarith) h1.1)
  exact mul_le_mul_of_nonneg_right hprod (sq_nonneg _)

/-- Propagates an exact real linear relation `∑ w_r • O_{idx r} = 0` to a `trL2` bound on
the corresponding linear combination of Hermitian matrices `M_{idx r}` from pairwise
correlation accuracy `δ`. -/
lemma frobNormSq_linComb_le_of_eq_zero {K : ℕ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ξ : H) {ι κ : Type*} [Fintype κ]
    (M : ι → Matrix (Fin K) (Fin K) ℂ) (O : ι → H →L[ℂ] H)
    (hMh : ∀ a, (M a).IsHermitian) {δ : ℝ}
    (hcorr : ∀ a b, |(M a * M b).trace.re / (K : ℝ) - (⟪ξ, (O a * O b) ξ⟫_ℂ).re| ≤ δ)
    (idx : κ → ι) (w : κ → ℝ)
    (hzero : ∑ r : κ, (w r : ℂ) • O (idx r) = 0) :
    trL2 (∑ r : κ, (w r : ℂ) • M (idx r)) ≤ (∑ r : κ, |w r|) * Real.sqrt δ := by
  let Z : Matrix (Fin K) (Fin K) ℂ := ∑ r : κ, (w r : ℂ) • M (idx r)
  have hZh : Z.IsHermitian := by
    rw [Matrix.IsHermitian]; dsimp [Z]; rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [Matrix.conjTranspose_smul, (hMh _).eq]
  have hZ_tr : frobNormSq Z / (K : ℝ) =
      ∑ r : κ, ∑ s : κ, w r * w s * ((M (idx r) * M (idx s)).trace.re / (K : ℝ)) := by
    rw [← frobNormSq_eq_trace_conjTranspose_mul, hZh.eq]
    have hZ : Z = ∑ r : κ, Complex.ofReal (w r) • M (idx r) := rfl
    rw [hZ, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, mul_div_assoc]
  have hO_zero :
      ∑ r : κ, ∑ s : κ, w r * w s * (⟪ξ, (O (idx r) * O (idx s)) ξ⟫_ℂ).re = 0 := by
    have h0 : (⟪ξ, ((∑ r : κ, (w r : ℂ) • O (idx r)) *
        (∑ s : κ, (w s : ℂ) • O (idx s))) ξ⟫_ℂ).re = 0 := by rw [hzero]; simp
    rw [← h0, Finset.sum_mul, FunLike.coe_sum, Finset.sum_apply, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, FunLike.coe_sum, Finset.sum_apply, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, FunLike.coe_smul, Pi.smul_apply,
      inner_smul_right, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hsq : frobNormSq Z / (K : ℝ) ≤ (∑ r : κ, |w r|) ^ 2 * δ := by
    have hdiff : frobNormSq Z / (K : ℝ) =
        ∑ r : κ, ∑ s : κ, w r * w s * ((M (idx r) * M (idx s)).trace.re / (K : ℝ) -
          (⟪ξ, (O (idx r) * O (idx s)) ξ⟫_ℂ).re) := by
      rw [← sub_zero (frobNormSq Z / (K : ℝ)), ← hO_zero, hZ_tr, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    calc frobNormSq Z / (K : ℝ) ≤ |frobNormSq Z / (K : ℝ)| := le_abs_self _
      _ ≤ ∑ r : κ, ∑ s : κ, |w r| * |w s| *
            |(M (idx r) * M (idx s)).trace.re / (K : ℝ) -
              (⟪ξ, (O (idx r) * O (idx s)) ξ⟫_ℂ).re| := by
          rw [hdiff]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
          rw [abs_mul, abs_mul]
      _ ≤ ∑ r : κ, ∑ s : κ, |w r| * |w s| * δ :=
          Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦
            mul_le_mul_of_nonneg_left (hcorr (idx r) (idx s)) (by positivity)
      _ = (∑ r : κ, |w r|) ^ 2 * δ := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rw [← Finset.sum_mul, sq]
  calc trL2 Z ≤ Real.sqrt ((∑ r : κ, |w r|) ^ 2 * δ) := Real.sqrt_le_sqrt hsq
    _ = (∑ r : κ, |w r|) * Real.sqrt δ := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]

/-- Propagates operator orthogonality `P * T = 0` to `trL2 (Q * A) ≤ Real.sqrt (2 * δ)`
for a Hermitian positive contraction `Q` and Hermitian `A` whose square approximates `A₂`
in normalized `L^2` norm. -/
lemma frobNormSq_mul_le_of_ortho {K : ℕ} (hK : 1 ≤ K)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ξ : H) {Q A A₂ : Matrix (Fin K) (Fin K) ℂ} {P T : H →L[ℂ] H}
    (hQh : Q.IsHermitian) (hQ0 : ∀ v, 0 ≤ (star v ⬝ᵥ (Q *ᵥ v)).re)
    (hQ1 : ∀ v, (star v ⬝ᵥ (Q *ᵥ v)).re ≤ ∑ r : Fin K, ‖v r‖ ^ 2)
    (hQ_norm : ‖CStarMatrix.ofMatrix Q‖ ≤ 1)
    (hAh : A.IsHermitian) {δ : ℝ}
    (hsq : Real.sqrt (matrixTracialL2NormSq (CStarMatrix.ofMatrix (A * A - A₂))) ≤ δ)
    (hcorr : |(Q * A₂).trace.re / (K : ℝ) - (⟪ξ, (P * (T * T)) ξ⟫_ℂ).re| ≤ δ)
    (hortho : P * T = 0) :
    trL2 (Q * A) ≤ Real.sqrt (2 * δ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have h1 : frobNormSq (Q * A) / (K : ℝ) ≤ (Q * (A * A)).trace.re / (K : ℝ) :=
    div_le_div_of_nonneg_right (frobNormSq_mul_le_trace_pos_sq hQh hQ0 hQ1 hAh) hK_pos.le
  have h2 : |(Q * (A * A - A₂)).trace.re / (K : ℝ)| ≤ δ := by
    have hcs := norm_trace_conjTranspose_mul_le Q (A * A - A₂)
    rw [hQh.eq] at hcs
    have hQf : frobNormSq Q ≤ (K : ℝ) := by
      calc frobNormSq Q = frobNormSq (Q * 1) := by rw [Matrix.mul_one]
        _ ≤ ‖CStarMatrix.ofMatrix Q‖ ^ 2 * frobNormSq (1 : Matrix (Fin K) (Fin K) ℂ) :=
            frobNormSq_mul_left_le Q 1
        _ ≤ 1 ^ 2 * (K : ℝ) := by
            have h1f : frobNormSq (1 : Matrix (Fin K) (Fin K) ℂ) = (K : ℝ) := by
              rw [← frobNormSq_eq_trace_conjTranspose_mul, Matrix.conjTranspose_one, Matrix.one_mul,
                Matrix.trace_one]; simp
            rw [h1f]; exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) hQ_norm 2) hK_pos.le
        _ = (K : ℝ) := by simp
    rw [matrixTracialL2NormSq_ofMatrix hK] at hsq
    calc |(Q * (A * A - A₂)).trace.re / (K : ℝ)|
        = |(Q * (A * A - A₂)).trace.re| / (K : ℝ) := by rw [abs_div, abs_of_pos hK_pos]
      _ ≤ ‖(Q * (A * A - A₂)).trace‖ / (K : ℝ) :=
          div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) hK_pos.le
      _ ≤ (Real.sqrt (frobNormSq Q) * Real.sqrt (frobNormSq (A * A - A₂))) / (K : ℝ) :=
          div_le_div_of_nonneg_right hcs hK_pos.le
      _ ≤ (Real.sqrt (K : ℝ) * Real.sqrt (frobNormSq (A * A - A₂))) / (K : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hQf) (Real.sqrt_nonneg _)) hK_pos.le
      _ = Real.sqrt (frobNormSq (A * A - A₂) / (K : ℝ)) := by
          rw [Real.sqrt_div (frobNormSq_nonneg _)]
          have hsqK : Real.sqrt (K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hK_pos).ne'
          field_simp [hK_pos.ne', hsqK]; rw [Real.sq_sqrt hK_pos.le, mul_comm]
      _ ≤ δ := hsq
  have h3 : (Q * A₂).trace.re / (K : ℝ) ≤ δ := by
    have hp0 : P * (T * T) = 0 := by rw [← mul_assoc, hortho, zero_mul]
    rw [hp0] at hcorr; simp only [zero_apply, inner_zero_right, Complex.zero_re, sub_zero] at hcorr
    exact (le_abs_self _).trans hcorr
  have hsplit : (Q * (A * A)).trace.re / (K : ℝ) =
      (Q * (A * A - A₂)).trace.re / (K : ℝ) + (Q * A₂).trace.re / (K : ℝ) := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, sub_div]; ring
  exact Real.sqrt_le_sqrt (by linarith [h1, (abs_le.mp h2).2, h3])

end MasterL2Lemmas

end VonNeumannAlgebra
