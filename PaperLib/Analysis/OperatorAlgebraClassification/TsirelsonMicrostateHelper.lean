module

public import PaperLib.Analysis.OperatorAlgebraClassification.TsirelsonGnsHelper
public import PaperLib.Analysis.OperatorAlgebraClassification.TsirelsonMatrixHelper

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Matricial Microstate Extraction and Spectral Compression

This module bridges Tsirelson's problem (`CStarAlgebra.TsirelsonProblem`) to finite-dimensional
matricial microstates in `CStarMatrix`, establishing normalized tracial $L^2$-norm estimates and
extracting Hermitian matrix approximations matching linear and quadratic moments.

## Main declarations

* `VonNeumannAlgebra.matrixTracialL2NormSq_ofMatrix`,
  `VonNeumannAlgebra.sqrt_matrixTracialL2NormSq_add_le`,
  `VonNeumannAlgebra.sqrt_matrixTracialL2NormSq_sub_le`,
  `VonNeumannAlgebra.sqrt_matrixTracialL2NormSq_mul_left_le`,
  `VonNeumannAlgebra.sqrt_matrixTracialL2NormSq_mul_right_le`,
  `VonNeumannAlgebra.norm_normalizedTrace_le_sqrt_l2`: normalized tracial $L^2$-norm bounds for
  `CStarMatrix`.
* `VonNeumannAlgebra.cstarMatrix_norm_le_of_abs_quad_le`,
  `VonNeumannAlgebra.cstarMatrix_norm_transpose`: operator-norm bounds for Hermitian and transposed
  matrices.
* `VonNeumannAlgebra.tsirelson_matrix_pvm_extraction`: combines `TsirelsonProblem`,
  `exists_completePVM_approx`, and `connes_layer_cake_block_diagonal` to extract Hermitian matrix
  approximations `Ψ`, `Ψ₂` and a 3-outcome almost-PVM `Q` matching all linear and quadratic
  moments.
-/

public section
noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix BigOperators

namespace VonNeumannAlgebra

section NormalizedTracialL2

private lemma isHermitian_spectral_eq' {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
      (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA.spectral_theorem

private lemma re_conj_mul_self' (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma unitary_eigen_norm_and_val {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (i : n) :
    let UA : Matrix n n ℂ := hA.eigenvectorUnitary
    let u : n → ℂ := fun j ↦ UA j i
    (∑ j : n, ‖u j‖ ^ 2 = 1) ∧ star u ⬝ᵥ (A *ᵥ u) = (hA.eigenvalues i : ℂ) := by
  intro UA u
  have hUAl : UAᴴ * UA = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have hu_norm : ∑ j : n, ‖u j‖ ^ 2 = 1 := by
    have h := congrArg (fun M : Matrix _ _ ℂ ↦ (M i i).re) hUAl
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re, Complex.re_sum] at h
    rw [← h]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.conjTranspose_apply, re_conj_mul_self']
  have hu_eig : star u ⬝ᵥ (A *ᵥ u) = (hA.eigenvalues i : ℂ) := by
    have h1 : UAᴴ * A * UA = Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
      conv_lhs => rw [isHermitian_spectral_eq' hA]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUAl, Matrix.one_mul,
        Matrix.mul_assoc, hUAl, Matrix.mul_one]
    have h2 := congrArg (fun M : Matrix _ _ ℂ ↦ M i i) h1
    rw [Matrix.diagonal_apply_eq] at h2
    change (UAᴴ * A * UA) i i = (hA.eigenvalues i : ℂ) at h2
    rw [← h2]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec, u,
      Finset.mul_sum, Finset.sum_mul, Pi.star_apply]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun s _ ↦ by ring
  exact ⟨hu_norm, hu_eig⟩

/-- The squared normalized tracial $L^2$-norm of `CStarMatrix.ofMatrix M` equals
`frobNormSq M / K` for `1 ≤ K`. -/
lemma matrixTracialL2NormSq_ofMatrix {K : ℕ} (hK : 1 ≤ K) (M : Matrix (Fin K) (Fin K) ℂ) :
    matrixTracialL2NormSq (CStarMatrix.ofMatrix M) = frobNormSq M / (K : ℝ) := by
  have _ : NeZero K := ⟨by omega⟩
  rw [matrixTracialL2NormSq_apply, CStarMatrix.normalizedTrace_apply]
  have h1 : (star (CStarMatrix.ofMatrix M) * CStarMatrix.ofMatrix M :
      CStarMatrix (Fin K) (Fin K) ℂ) = CStarMatrix.ofMatrix (Mᴴ * M) := rfl
  rw [h1, CStarMatrix.ofMatrix.symm_apply_apply]
  have hK_re : ((K : ℂ)⁻¹ * (Mᴴ * M).trace).re = (Mᴴ * M).trace.re / (K : ℝ) := by
    rw [show (K : ℂ)⁻¹ = (((K : ℝ)⁻¹ : ℝ) : ℂ) by simp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, inv_mul_eq_div]
  rw [hK_re, frobNormSq_eq_trace_conjTranspose_mul]

/-- Triangle inequality for the normalized tracial $L^2$-norm on `K × K` complex matrices
(`1 ≤ K`). -/
lemma sqrt_matrixTracialL2NormSq_add_le {K : ℕ} (hK : 1 ≤ K) (A B : Matrix (Fin K) (Fin K) ℂ) :
    Real.sqrt (matrixTracialL2NormSq (CStarMatrix.ofMatrix (A + B))) ≤
      Real.sqrt (matrixTracialL2NormSq (CStarMatrix.ofMatrix A)) +
      Real.sqrt (matrixTracialL2NormSq (CStarMatrix.ofMatrix B)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  simp_rw [matrixTracialL2NormSq_ofMatrix hK, Real.sqrt_div (frobNormSq_nonneg _), ← add_div]
  exact div_le_div_of_nonneg_right (sqrt_frobNormSq_add_le A B) (Real.sqrt_nonneg _)

/-- Subadditivity of the normalized tracial $L^2$-norm on differences of `K × K` complex matrices
(`1 ≤ K`). -/
lemma sqrt_matrixTracialL2NormSq_sub_le {K : ℕ} (hK : 1 ≤ K) (A B : Matrix (Fin K) (Fin K) ℂ) :
    Real.sqrt (matrixTracialL2NormSq (CStarMatrix.ofMatrix (A - B))) ≤
      Real.sqrt (matrixTracialL2NormSq (CStarMatrix.ofMatrix A)) +
      Real.sqrt (matrixTracialL2NormSq (CStarMatrix.ofMatrix B)) := by
  have hneg : frobNormSq (-B) = frobNormSq B := by simp [frobNormSq_def]
  have := sqrt_matrixTracialL2NormSq_add_le hK A (-B)
  rwa [← sub_eq_add_neg, matrixTracialL2NormSq_ofMatrix hK (-B), hneg,
    ← matrixTracialL2NormSq_ofMatrix hK B] at this

/-- Left-multiplication bound for the normalized tracial $L^2$-norm by the operator norm of the
left factor (`1 ≤ K`). -/
lemma sqrt_matrixTracialL2NormSq_mul_left_le {K : ℕ} (hK : 1 ≤ K)
    (A B : Matrix (Fin K) (Fin K) ℂ) :
    Real.sqrt (matrixTracialL2NormSq (CStarMatrix.ofMatrix (A * B))) ≤
      ‖CStarMatrix.ofMatrix A‖ * Real.sqrt (matrixTracialL2NormSq (CStarMatrix.ofMatrix B)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [matrixTracialL2NormSq_ofMatrix hK, matrixTracialL2NormSq_ofMatrix hK,
    ← Real.sqrt_sq (norm_nonneg (CStarMatrix.ofMatrix A)), ← Real.sqrt_mul (sq_nonneg _),
    ← mul_div_assoc]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (frobNormSq_mul_left_le A B) hK_pos.le)

/-- Right-multiplication bound for the normalized tracial $L^2$-norm by the operator norm of the
right factor (`1 ≤ K`). -/
lemma sqrt_matrixTracialL2NormSq_mul_right_le {K : ℕ} (hK : 1 ≤ K)
    (A B : Matrix (Fin K) (Fin K) ℂ) :
    Real.sqrt (matrixTracialL2NormSq (CStarMatrix.ofMatrix (A * B))) ≤
      Real.sqrt (matrixTracialL2NormSq (CStarMatrix.ofMatrix A)) * ‖CStarMatrix.ofMatrix B‖ := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [matrixTracialL2NormSq_ofMatrix hK, matrixTracialL2NormSq_ofMatrix hK,
    ← Real.sqrt_sq (norm_nonneg (CStarMatrix.ofMatrix B)),
    ← Real.sqrt_mul (div_nonneg (frobNormSq_nonneg _) hK_pos.le), div_mul_eq_mul_div]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (frobNormSq_mul_right_le A B) hK_pos.le)

/-- The norm of the normalized trace of `CStarMatrix.ofMatrix M` is bounded by its normalized
tracial $L^2$-norm (`1 ≤ K`). -/
lemma norm_normalizedTrace_le_sqrt_l2 {K : ℕ} (hK : 1 ≤ K) (M : Matrix (Fin K) (Fin K) ℂ) :
    ‖CStarMatrix.normalizedTrace K (CStarMatrix.ofMatrix M)‖ ≤
      Real.sqrt (matrixTracialL2NormSq (CStarMatrix.ofMatrix M)) := by
  have _ : NeZero K := ⟨by omega⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [CStarMatrix.normalizedTrace_apply, CStarMatrix.ofMatrix.symm_apply_apply,
    matrixTracialL2NormSq_ofMatrix hK, norm_mul, norm_inv, Complex.norm_natCast]
  have h1 : frobNormSq (1 : Matrix (Fin K) (Fin K) ℂ) = (K : ℝ) := by
    rw [frobNormSq_def]
    calc ∑ i : Fin K, ∑ j : Fin K, ‖(1 : Matrix (Fin K) (Fin K) ℂ) i j‖ ^ 2
        = ∑ i : Fin K, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Ne.symm hji]
          · simp
      _ = (K : ℝ) := by simp
  have htr : ‖M.trace‖ ≤ Real.sqrt (K : ℝ) * Real.sqrt (frobNormSq M) := by
    have := norm_trace_conjTranspose_mul_le (1 : Matrix (Fin K) (Fin K) ℂ) M
    simpa [h1] using this
  rw [Real.sqrt_div (frobNormSq_nonneg M), inv_mul_eq_div]
  calc ‖M.trace‖ / (K : ℝ)
      ≤ (Real.sqrt (K : ℝ) * Real.sqrt (frobNormSq M)) / (K : ℝ) :=
        div_le_div_of_nonneg_right htr hK_pos.le
    _ = Real.sqrt (frobNormSq M) / Real.sqrt (K : ℝ) := by
        conv_lhs => arg 2; rw [← Real.mul_self_sqrt hK_pos.le]
        exact mul_div_mul_left _ _ (Real.sqrt_pos.mpr hK_pos).ne'

/-- For a Hermitian matrix `A`, a uniform quadratic-form bound `|(u* A u).re| ≤ C ∑ ‖u_i‖²`
(`0 ≤ C`) implies `‖CStarMatrix.ofMatrix A‖ ≤ C`. -/
lemma cstarMatrix_norm_le_of_abs_quad_le {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ u : n → ℂ, |(star u ⬝ᵥ (A *ᵥ u)).re| ≤ C * ∑ i : n, ‖u i‖ ^ 2) :
    ‖CStarMatrix.ofMatrix A‖ ≤ C := by
  classical
  let UA : Matrix n n ℂ := hA.eigenvectorUnitary
  have hUAl : UAᴴ * UA = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have hUAr : UA * UAᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  rw [isHermitian_spectral_eq' hA, cstarMatrix_norm_conj_unitary hUAl hUAr]
  refine cstarMatrix_norm_diagonal_le _ hC fun i ↦ ?_
  obtain ⟨hu_norm, hu_eig⟩ := unitary_eigen_norm_and_val hA i
  have h := hle (fun j ↦ UA j i)
  rw [hu_eig, hu_norm, Complex.ofReal_re, mul_one] at h
  simpa [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using h

/-- Transposition preserves the `CStarMatrix` operator norm of a finite complex matrix. -/
lemma cstarMatrix_norm_transpose {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    ‖CStarMatrix.ofMatrix Aᵀ‖ = ‖CStarMatrix.ofMatrix A‖ := by
  have hconj (B : Matrix n n ℂ) :
      ‖CStarMatrix.ofMatrix (B.map (starRingEnd ℂ))‖ ≤ ‖CStarMatrix.ofMatrix B‖ := by
    rw [cstarMatrix_opNorm_le_iff _ (norm_nonneg _)]; intro x
    let y : n → ℂ := fun j ↦ starRingEnd ℂ (x j)
    have hmul (i : n) : ((B.map (starRingEnd ℂ)) *ᵥ x) i = starRingEnd ℂ ((B *ᵥ y) i) := by
      simp [Matrix.mulVec, dotProduct, y, map_sum, map_mul]
    calc ∑ i : n, ‖((B.map (starRingEnd ℂ)) *ᵥ x) i‖ ^ 2
        = ∑ i : n, ‖(B *ᵥ y) i‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by simp [hmul]
      _ ≤ ‖CStarMatrix.ofMatrix B‖ ^ 2 * ∑ i : n, ‖y i‖ ^ 2 :=
          (cstarMatrix_opNorm_le_iff B (norm_nonneg _)).mp le_rfl y
      _ = ‖CStarMatrix.ofMatrix B‖ ^ 2 * ∑ i : n, ‖x i‖ ^ 2 := by
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [y]
  have hle (B : Matrix n n ℂ) : ‖CStarMatrix.ofMatrix Bᵀ‖ ≤ ‖CStarMatrix.ofMatrix B‖ := by
    have heq : Bᵀ = (Bᴴ).map (starRingEnd ℂ) := by ext i j; simp [Matrix.conjTranspose_apply]
    rw [heq]
    calc ‖CStarMatrix.ofMatrix ((Bᴴ).map (starRingEnd ℂ))‖
        ≤ ‖CStarMatrix.ofMatrix Bᴴ‖ := hconj Bᴴ
      _ = ‖star (CStarMatrix.ofMatrix B)‖ := rfl
      _ = ‖CStarMatrix.ofMatrix B‖ := norm_star _
  exact le_antisymm (hle A) (by simpa using hle Aᵀ)

end NormalizedTracialL2

section TsirelsonPVMExtraction

private lemma finiteTensor_to_matrices {nX m dA dB : ℕ}
    (E_clm : Fin nX → Fin m → EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA))
    (F_clm : Fin nX → Fin m → EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB))
    (ξ : EuclideanSpace ℂ (Fin dA × Fin dB))
    (hE : CStarAlgebra.IsCompletePVMSystem (EuclideanSpace ℂ (Fin dA)) E_clm)
    (hF : CStarAlgebra.IsCompletePVMSystem (EuclideanSpace ℂ (Fin dB)) F_clm)
    (hξ : ‖ξ‖ = 1) :
    ∃ (V : Matrix (Fin dA) (Fin dB) ℂ)
      (E : Fin nX → Fin m → Matrix (Fin dA) (Fin dA) ℂ)
      (F : Fin nX → Fin m → Matrix (Fin dB) (Fin dB) ℂ),
      frobNormSq V = 1 ∧
      (∀ x a, (E x a).IsHermitian) ∧ (∀ x a, E x a * E x a = E x a) ∧ (∀ x, ∑ a, E x a = 1) ∧
      (∀ y b, (F y b).IsHermitian) ∧ (∀ y b, F y b * F y b = F y b) ∧ (∀ y, ∑ b, F y b = 1) ∧
      (∀ x y a b, CStarAlgebra.pvmCorrelationTable
        (fun x a ↦ CStarAlgebra.tensorLeftCLM (dB := dB) (E_clm x a))
        (fun y b ↦ CStarAlgebra.tensorRightCLM (dA := dA) (F_clm y b)) ξ x y a b =
        ((Vᴴ * E x a * V * (F y b)ᵀ).trace).re) := by
  let toMat {d : ℕ} (T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
      Matrix (Fin d) (Fin d) ℂ :=
    Matrix.of fun i j ↦ T (PiLp.single 2 j (1 : ℂ)) i
  have hclm_apply {d : ℕ} (T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
      (v : EuclideanSpace ℂ (Fin d)) (i : Fin d) :
      T v i = ∑ j : Fin d, v j * T (PiLp.single 2 j 1) i := by
    have hv : v = ∑ j : Fin d, v j • PiLp.single 2 j (1 : ℂ) := by
      ext k; rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k]
      · simp [PiLp.smul_apply]
      · intro j _ hjk; simp [PiLp.smul_apply, Ne.symm hjk]
      · simp
    conv_lhs => rw [hv, map_sum]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, PiLp.smul_apply, smul_eq_mul]
  have htoMat_mul {d : ℕ} (T S : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
      toMat (T * S) = toMat T * toMat S := by
    ext i j; simp only [toMat, Matrix.of_apply, Matrix.mul_apply]
    change T (S (PiLp.single 2 j 1)) i = _
    rw [hclm_apply]; exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  have htoMat_star {d : ℕ} (T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
      toMat (star T) = (toMat T)ᴴ := by
    ext i j; simp only [toMat, Matrix.conjTranspose_apply, Matrix.of_apply]
    have hs (v : EuclideanSpace ℂ (Fin d)) (r : Fin d) : v r = ⟪PiLp.single 2 r 1, v⟫_ℂ := by
      rw [EuclideanSpace.inner_single_left]; simp
    rw [hs, hs, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      RCLike.star_def, inner_conj_symm]
  have htoMat_sum {d : ℕ} (S : Fin m → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
      toMat (∑ a : Fin m, S a) = ∑ a : Fin m, toMat (S a) := by
    ext i j; simp only [toMat, Matrix.of_apply, Matrix.sum_apply]
    change (∑ a : Fin m, S a) (PiLp.single 2 j 1) i = _
    rw [FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  have htoMat_one {d : ℕ} :
      toMat (1 : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) = 1 := by
    ext i j; simp [toMat, Matrix.one_apply]
  let V : Matrix (Fin dA) (Fin dB) ℂ := Matrix.of fun i j ↦ ξ (i, j)
  let E : Fin nX → Fin m → Matrix (Fin dA) (Fin dA) ℂ := fun x a ↦ toMat (E_clm x a)
  let F : Fin nX → Fin m → Matrix (Fin dB) (Fin dB) ℂ := fun y b ↦ toMat (F_clm y b)
  have hV : frobNormSq V = 1 := by
    have hsq : ‖ξ‖ ^ 2 = 1 := by rw [hξ, one_pow]
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type] at hsq
    rw [frobNormSq_def]; exact hsq
  have hEh (x : Fin nX) (a : Fin m) : (E x a).IsHermitian := by
    rw [Matrix.IsHermitian]; dsimp [E]; rw [← htoMat_star, (hE.1 x a).isSelfAdjoint.star_eq]
  have hE2 (x : Fin nX) (a : Fin m) : E x a * E x a = E x a := by
    dsimp [E]; rw [← htoMat_mul, (hE.1 x a).isIdempotentElem]
  have hEsum (x : Fin nX) : ∑ a, E x a = 1 := by
    dsimp [E]; rw [← htoMat_sum, hE.2.2 x, htoMat_one]
  have hFh (y : Fin nX) (b : Fin m) : (F y b).IsHermitian := by
    rw [Matrix.IsHermitian]; dsimp [F]; rw [← htoMat_star, (hF.1 y b).isSelfAdjoint.star_eq]
  have hF2 (y : Fin nX) (b : Fin m) : F y b * F y b = F y b := by
    dsimp [F]; rw [← htoMat_mul, (hF.1 y b).isIdempotentElem]
  have hFsum (y : Fin nX) : ∑ b, F y b = 1 := by
    dsimp [F]; rw [← htoMat_sum, hF.2.2 y, htoMat_one]
  have hborn (x y : Fin nX) (a b : Fin m) :
      CStarAlgebra.pvmCorrelationTable
        (fun x a ↦ CStarAlgebra.tensorLeftCLM (dB := dB) (E_clm x a))
        (fun y b ↦ CStarAlgebra.tensorRightCLM (dA := dA) (F_clm y b)) ξ x y a b =
        ((Vᴴ * E x a * V * (F y b)ᵀ).trace).re := by
    rw [CStarAlgebra.pvmCorrelationTable_apply]; congr 1
    rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm, Matrix.trace]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    have hact (i : Fin dA) :
        ((CStarAlgebra.tensorLeftCLM (dB := dB) (E_clm x a) *
          CStarAlgebra.tensorRightCLM (dA := dA) (F_clm y b)) ξ) (i, j) =
          ∑ k : Fin dA, ∑ l : Fin dB, E x a i k * V k l * (F y b)ᵀ l j := by
      change CStarAlgebra.tensorLeftCLM (dB := dB) (E_clm x a)
        (CStarAlgebra.tensorRightCLM (dA := dA) (F_clm y b) ξ) (i, j) = _
      rw [CStarAlgebra.tensorLeftCLM_apply, hclm_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change CStarAlgebra.tensorRightCLM (dA := dA) (F_clm y b) ξ (k, j) * E x a i k = _
      rw [CStarAlgebra.tensorRightCLM_apply, hclm_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by
        simp only [V, F, toMat, Matrix.of_apply, Matrix.transpose_apply]; ring
    have hinner : ∑ i : Fin dA, ⟪ξ (i, j),
        ((CStarAlgebra.tensorLeftCLM (dB := dB) (E_clm x a) *
          CStarAlgebra.tensorRightCLM (dA := dA) (F_clm y b)) ξ) (i, j)⟫_ℂ =
        ∑ i : Fin dA, ∑ k : Fin dA, ∑ l : Fin dB,
          Vᴴ j i * E x a i k * V k l * (F y b)ᵀ l j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hact i, RCLike.inner_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by
        simp only [V, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def]; ring
    rw [hinner]
    calc ∑ i : Fin dA, ∑ k : Fin dA, ∑ l : Fin dB,
            Vᴴ j i * E x a i k * V k l * (F y b)ᵀ l j
        = ∑ k : Fin dA, ∑ i : Fin dA, ∑ l : Fin dB,
            Vᴴ j i * E x a i k * V k l * (F y b)ᵀ l j := Finset.sum_comm
      _ = ∑ k : Fin dA, ∑ l : Fin dB, ∑ i : Fin dA,
            Vᴴ j i * E x a i k * V k l * (F y b)ᵀ l j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ l : Fin dB, ∑ k : Fin dA, ∑ i : Fin dA,
            Vᴴ j i * E x a i k * V k l * (F y b)ᵀ l j := Finset.sum_comm
      _ = ∑ l : Fin dB, (Vᴴ * E x a * V) j l * (F y b)ᵀ l j := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [Matrix.mul_apply, Finset.sum_mul]
  exact ⟨V, E, F, hV, hEh, hE2, hEsum, hFh, hF2, hFsum, hborn⟩

private lemma frobNormSq_mul_le_trace_mul_of_pos_le_one {K : ℕ}
    {A B : Matrix (Fin K) (Fin K) ℂ}
    (hAh : A.IsHermitian) (hBh : B.IsHermitian)
    (hA0 : ∀ v, 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re)
    (hA1 : ∀ v, (star v ⬝ᵥ (A *ᵥ v)).re ≤ ∑ i, ‖v i‖ ^ 2)
    (hB0 : ∀ v, 0 ≤ (star v ⬝ᵥ (B *ᵥ v)).re)
    (hB1 : ∀ v, (star v ⬝ᵥ (B *ᵥ v)).re ≤ ∑ i, ‖v i‖ ^ 2) :
    0 ≤ (A * B).trace.re ∧ frobNormSq (A * B) ≤ (A * B).trace.re := by
  let UA : Matrix (Fin K) (Fin K) ℂ := hAh.eigenvectorUnitary
  let UB : Matrix (Fin K) (Fin K) ℂ := hBh.eigenvectorUnitary
  let dA : Fin K → ℝ := hAh.eigenvalues
  let dB : Fin K → ℝ := hBh.eigenvalues
  have hUAl : UAᴴ * UA = 1 := Matrix.mem_unitaryGroup_iff'.mp hAh.eigenvectorUnitary.2
  have hUAr : UA * UAᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hAh.eigenvectorUnitary.2
  have hUBl : UBᴴ * UB = 1 := Matrix.mem_unitaryGroup_iff'.mp hBh.eigenvectorUnitary.2
  have hUBr : UB * UBᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hBh.eigenvectorUnitary.2
  have hdA_bounds (i : Fin K) : 0 ≤ dA i ∧ dA i ≤ 1 := by
    obtain ⟨hn, he⟩ := unitary_eigen_norm_and_val hAh i
    constructor
    · have := hA0 (fun j ↦ UA j i); rwa [he, Complex.ofReal_re] at this
    · have := hA1 (fun j ↦ UA j i); rwa [he, hn, Complex.ofReal_re] at this
  have hdB_bounds (j : Fin K) : 0 ≤ dB j ∧ dB j ≤ 1 := by
    obtain ⟨hn, he⟩ := unitary_eigen_norm_and_val hBh j
    constructor
    · have := hB0 (fun r ↦ UB r j); rwa [he, Complex.ofReal_re] at this
    · have := hB1 (fun r ↦ UB r j); rwa [he, hn, Complex.ofReal_re] at this
  let W : Matrix (Fin K) (Fin K) ℂ := UAᴴ * UB
  have htr : (A * B).trace.re = ∑ i : Fin K, ∑ j : Fin K, dA i * dB j * ‖W i j‖ ^ 2 := by
    have h1 : (A * B).trace =
        (Matrix.diagonal (RCLike.ofReal ∘ dA) * W *
          Matrix.diagonal (RCLike.ofReal ∘ dB) * Wᴴ).trace := by
      conv_lhs => rw [isHermitian_spectral_eq' hAh, isHermitian_spectral_eq' hBh]
      rw [Matrix.mul_assoc UA, Matrix.mul_assoc UA, Matrix.trace_mul_comm UA]
      simp [W, UA, UB, dA, dB, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [h1, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply,
      Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    rw [show (dA i : ℂ) * W i j * (dB j : ℂ) * star (W i j) =
        (((dA i * dB j : ℝ) : ℂ) * (W i j * star (W i j))) by push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      mul_comm (W i j), re_conj_mul_self']
  have hfrob : frobNormSq (A * B) =
      ∑ i : Fin K, ∑ j : Fin K, dA i ^ 2 * dB j ^ 2 * ‖W i j‖ ^ 2 := by
    have h1 : frobNormSq (A * B) =
        frobNormSq (Matrix.diagonal (RCLike.ofReal ∘ dA) * W *
          Matrix.diagonal (RCLike.ofReal ∘ dB)) := by
      have hunit : UAᴴ * (A * B) * UB =
          Matrix.diagonal (RCLike.ofReal ∘ dA) * W * Matrix.diagonal (RCLike.ofReal ∘ dB) := by
        conv_lhs => rw [isHermitian_spectral_eq' hAh, isHermitian_spectral_eq' hBh]
        change UAᴴ * ((UA * Matrix.diagonal (RCLike.ofReal ∘ dA) * UAᴴ) *
          (UB * Matrix.diagonal (RCLike.ofReal ∘ dB) * UBᴴ)) * UB = _
        calc UAᴴ * ((UA * Matrix.diagonal (RCLike.ofReal ∘ dA) * UAᴴ) *
              (UB * Matrix.diagonal (RCLike.ofReal ∘ dB) * UBᴴ)) * UB
            = (UAᴴ * UA) * Matrix.diagonal (RCLike.ofReal ∘ dA) * (UAᴴ * UB) *
                Matrix.diagonal (RCLike.ofReal ∘ dB) * (UBᴴ * UB) := by simp [Matrix.mul_assoc]
          _ = Matrix.diagonal (RCLike.ofReal ∘ dA) * W * Matrix.diagonal (RCLike.ofReal ∘ dB) := by
              rw [hUAl, hUBl, Matrix.one_mul, Matrix.mul_one]
      have hleft : frobNormSq (UAᴴ * (A * B)) = frobNormSq (A * B) := by
        rw [← frobNormSq_eq_trace_conjTranspose_mul, ← frobNormSq_eq_trace_conjTranspose_mul,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        congr 1; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc UA UAᴴ, hUAr, Matrix.one_mul]
      have hright : frobNormSq (UAᴴ * (A * B) * UB) = frobNormSq (UAᴴ * (A * B)) := by
        rw [← frobNormSq_eq_trace_mul_conjTranspose, ← frobNormSq_eq_trace_mul_conjTranspose,
          Matrix.conjTranspose_mul]
        congr 1; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc UB UBᴴ, hUBr, Matrix.one_mul]
      rw [← hleft, ← hright, hunit]
    rw [h1, frobNormSq_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hdA_bounds i).1, abs_of_nonneg (hdB_bounds j).1, mul_pow]
    ring
  rw [htr, hfrob]
  refine ⟨Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hdA_bounds i).1 (hdB_bounds j).1) (sq_nonneg _),
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_⟩
  have h1 : dA i ^ 2 ≤ dA i := by nlinarith [hdA_bounds i]
  have h2 : dB j ^ 2 ≤ dB j := by nlinarith [hdB_bounds j]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul h1 h2 (sq_nonneg _) (hdA_bounds i).1) (sq_nonneg _)

private lemma frobNormSq_self_sub_sq_le_trace {K : ℕ}
    {A : Matrix (Fin K) (Fin K) ℂ} (hAh : A.IsHermitian)
    (hA0 : ∀ v, 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re)
    (hA1 : ∀ v, (star v ⬝ᵥ (A *ᵥ v)).re ≤ ∑ i, ‖v i‖ ^ 2) :
    frobNormSq (A - A * A) ≤ (A - A * A).trace.re := by
  have hsub_h : (1 - A).IsHermitian := (Matrix.isHermitian_one).sub hAh
  have hsub0 (v : Fin K → ℂ) : 0 ≤ (star v ⬝ᵥ ((1 - A) *ᵥ v)).re := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re]
    have h1 : (star v ⬝ᵥ v).re = ∑ i : Fin K, ‖v i‖ ^ 2 := by
      rw [dotProduct, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ ↦ re_conj_mul_self' (v i)
    linarith [hA1 v]
  have hsub1 (v : Fin K → ℂ) : (star v ⬝ᵥ ((1 - A) *ᵥ v)).re ≤ ∑ i, ‖v i‖ ^ 2 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re]
    have h1 : (star v ⬝ᵥ v).re = ∑ i : Fin K, ‖v i‖ ^ 2 := by
      rw [dotProduct, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ ↦ re_conj_mul_self' (v i)
    linarith [hA0 v]
  have h := (frobNormSq_mul_le_trace_mul_of_pos_le_one hAh hsub_h hA0 hA1 hsub0 hsub1).2
  rwa [Matrix.mul_sub, Matrix.mul_one] at h

private lemma tsirelson_raw_matrix_pvm (hT : CStarAlgebra.TsirelsonProblem)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : ∀ v, J (J v) = v)
    (ξ : H) (hξ : ‖ξ‖ = 1)
    (hcomm : ∀ T ∈ N, jConj J T ∈ N.commutant)
    (hsyn : ∀ T₁ ∈ N, ∀ T₂ ∈ N, ⟪ξ, (T₁ * jConj J T₂) ξ⟫_ℂ = ⟪ξ, (T₁ * star T₂) ξ⟫_ℂ)
    {nQ m : ℕ} (hm : 1 ≤ m) (E_all : Fin nQ → Fin m → H →L[ℂ] H)
    (hEall_mem : ∀ idx a, E_all idx a ∈ N)
    (hEall_pvm : CStarAlgebra.IsCompletePVMSystem H E_all)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_le_one : γ ≤ 1) :
    ∃ (K : ℕ) (_ : 1 ≤ K) (A : Fin nQ → Fin m → Matrix (Fin K) (Fin K) ℂ),
      (∀ x a, (A x a).IsHermitian) ∧
      (∀ x a v, 0 ≤ (star v ⬝ᵥ (A x a *ᵥ v)).re) ∧
      (∀ x, ∑ a, A x a = 1) ∧
      (∀ x a, ((A x a - A x a * A x a).trace.re) / (K : ℝ) ≤ γ) ∧
      (∀ x y a b, |((A x a * A y b).trace.re) / (K : ℝ) -
        (⟪ξ, (E_all x a * E_all y b) ξ⟫_ℂ).re| ≤ γ) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let F_all : Fin nQ → Fin m → H →L[ℂ] H := fun idx a ↦ jConj J (E_all idx a)
  let p_tab := CStarAlgebra.pvmCorrelationTable E_all F_all ξ
  have hp_mem : p_tab ∈ CStarAlgebra.CommutingOperatorCorrelations
      (Fin nQ) (Fin nQ) (Fin m) (Fin m) := by
    rw [CStarAlgebra.mem_commutingOperatorCorrelations_iff]
    exact ⟨H, inferInstance, inferInstance, inferInstance, E_all, F_all, ξ,
      hEall_pvm, isCompletePVMSystem_jConj J hJ hEall_pvm,
      fun x y a b ↦ mem_commutant_iff.mp (hcomm (E_all y b) (hEall_mem y b))
        (E_all x a) (hEall_mem x a),
      hξ, rfl⟩
  have hp_val (x y : Fin nQ) (a b : Fin m) :
      p_tab x y a b = (⟪ξ, (E_all x a * E_all y b) ξ⟫_ℂ).re := by
    change (⟪ξ, (E_all x a * F_all y b) ξ⟫_ℂ).re = _
    dsimp [F_all]
    rw [hsyn _ (hEall_mem x a) _ (hEall_mem y b), (hEall_pvm.1 y b).isSelfAdjoint.star_eq]
  have hp_approx : p_tab ∈ CStarAlgebra.ApproxTensorCorrelations
      (Fin nQ) (Fin nQ) (Fin m) (Fin m) := by
    rw [hT]; exact hp_mem
  let η : ℝ := γ / 4
  have hη_pos : 0 < η := by positivity
  let δ_p : ℝ := min (γ / 4) (min ((γ / 4) ^ 2 / (2 * (m : ℝ)))
    (((γ / 8) ^ 8) / (2 * (m : ℝ))))
  have hδp_pos : 0 < δ_p := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hq_ex : ∃ q ∈ CStarAlgebra.FiniteTensorCorrelations
      (Fin nQ) (Fin nQ) (Fin m) (Fin m), ∀ x y a b, |q x y a b - p_tab x y a b| < δ_p := by
    rw [CStarAlgebra.approxTensorCorrelations_def, Metric.mem_closure_iff] at hp_approx
    obtain ⟨q, hq_mem, hdist⟩ := hp_approx δ_p hδp_pos
    refine ⟨q, hq_mem, fun x y a b ↦ ?_⟩
    rw [dist_comm] at hdist
    have h1 := dist_le_pi_dist q p_tab x
    have h2 := dist_le_pi_dist (q x) (p_tab x) y
    have h3 := dist_le_pi_dist (q x y) (p_tab x y) a
    have h4 := dist_le_pi_dist (q x y a) (p_tab x y a) b
    rw [Real.dist_eq] at h4
    exact lt_of_le_of_lt (h4.trans (h3.trans (h2.trans h1))) hdist
  obtain ⟨q_tab, hq_mem, hq_close⟩ := hq_ex
  rw [CStarAlgebra.mem_finiteTensorCorrelations_iff] at hq_mem
  obtain ⟨dA, dB, hdA, _, E_clm, F_clm, ξq, hEq, hFq, hξq, rfl⟩ := hq_mem
  obtain ⟨V, E, F, hV, hEh, hE2, hEsum, hFh, hF2, hFsum, hborn⟩ :=
    finiteTensor_to_matrices E_clm F_clm ξq hEq hFq hξq
  have hcomm_mat (x : Fin nQ) (a : Fin m) :
      frobNormSq (E x a * V - V * (F x a)ᵀ) ≤ 2 * (m : ℝ) * δ_p := by
    have hFth : ((F x a)ᵀ)ᴴ = (F x a)ᵀ := by
      ext i j; simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
      simpa [Matrix.conjTranspose_apply] using congrArg (fun M : Matrix _ _ ℂ ↦ M j i) (hFh x a).eq
    have hFt2 : (F x a)ᵀ * (F x a)ᵀ = (F x a)ᵀ := by rw [← Matrix.transpose_mul, hF2]
    have hexpand : frobNormSq (E x a * V - V * (F x a)ᵀ) =
        ((Vᴴ * E x a * V).trace).re + ((Vᴴ * V * (F x a)ᵀ).trace).re -
        2 * ((Vᴴ * E x a * V * (F x a)ᵀ).trace).re := by
      rw [← frobNormSq_eq_trace_conjTranspose_mul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hEh x a).eq, hFth,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
        Matrix.trace_sub, Complex.sub_re, Complex.sub_re, Complex.sub_re]
      have ht1 : (Vᴴ * E x a * (E x a * V)).trace = (Vᴴ * E x a * V).trace := by
        congr 1; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (E x a) (E x a), hE2]
      have ht2 : ((F x a)ᵀ * Vᴴ * (V * (F x a)ᵀ)).trace = (Vᴴ * V * (F x a)ᵀ).trace := by
        rw [Matrix.trace_mul_comm ((F x a)ᵀ * Vᴴ), Matrix.mul_assoc V, ← Matrix.mul_assoc (F x a)ᵀ,
          hFt2, ← Matrix.mul_assoc V, Matrix.trace_mul_comm (V * (F x a)ᵀ), ← Matrix.mul_assoc]
      have ht3 : ((F x a)ᵀ * Vᴴ * (E x a * V)).trace = (Vᴴ * E x a * V * (F x a)ᵀ).trace := by
        rw [Matrix.mul_assoc (F x a)ᵀ, Matrix.trace_mul_comm (F x a)ᵀ]; simp [Matrix.mul_assoc]
      have ht4 : (Vᴴ * E x a * (V * (F x a)ᵀ)).trace = (Vᴴ * E x a * V * (F x a)ᵀ).trace := by
        simp [Matrix.mul_assoc]
      rw [ht1, ht2, ht3, ht4]; ring
    have hsum1 : ((Vᴴ * E x a * V).trace).re =
        ∑ b : Fin m, ((Vᴴ * E x a * V * (F x b)ᵀ).trace).re := by
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, ← Matrix.transpose_sum,
        hFsum x, Matrix.transpose_one, Matrix.mul_one]
    have hsum2 : ((Vᴴ * V * (F x a)ᵀ).trace).re =
        ∑ c : Fin m, ((Vᴴ * E x c * V * (F x a)ᵀ).trace).re := by
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.sum_mul,
        ← Matrix.mul_sum, hEsum x, Matrix.mul_one]
    rw [hexpand, hsum1, hsum2]
    have hsub1 : (∑ b : Fin m, ((Vᴴ * E x a * V * (F x b)ᵀ).trace).re) -
        ((Vᴴ * E x a * V * (F x a)ᵀ).trace).re ≤ (m : ℝ) * δ_p := by
      have hrew : (∑ b : Fin m, ((Vᴴ * E x a * V * (F x b)ᵀ).trace).re) -
          ((Vᴴ * E x a * V * (F x a)ᵀ).trace).re =
          ∑ b : Fin m, if b = a then 0 else ((Vᴴ * E x a * V * (F x b)ᵀ).trace).re := by
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin m ↦ b = a)]
        simp [Finset.filter_eq']
      rw [hrew]
      calc ∑ b : Fin m, (if b = a then 0 else ((Vᴴ * E x a * V * (F x b)ᵀ).trace).re)
          ≤ ∑ _b : Fin m, δ_p := Finset.sum_le_sum fun b _ ↦ by
            split_ifs with hba
            · exact hδp_pos.le
            · have hp0 : p_tab x x a b = 0 := by
                rw [hp_val, hEall_pvm.2.1 x a b (Ne.symm hba)]; simp
              have hcl := (abs_lt.mp (hq_close x x a b)).2
              rw [hborn, hp0, sub_zero] at hcl; exact hcl.le
        _ = (m : ℝ) * δ_p := by simp
    have hsub2 : (∑ c : Fin m, ((Vᴴ * E x c * V * (F x a)ᵀ).trace).re) -
        ((Vᴴ * E x a * V * (F x a)ᵀ).trace).re ≤ (m : ℝ) * δ_p := by
      have hrew : (∑ c : Fin m, ((Vᴴ * E x c * V * (F x a)ᵀ).trace).re) -
          ((Vᴴ * E x a * V * (F x a)ᵀ).trace).re =
          ∑ c : Fin m, if c = a then 0 else ((Vᴴ * E x c * V * (F x a)ᵀ).trace).re := by
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin m ↦ c = a)]
        simp [Finset.filter_eq']
      rw [hrew]
      calc ∑ c : Fin m, (if c = a then 0 else ((Vᴴ * E x c * V * (F x a)ᵀ).trace).re)
          ≤ ∑ _c : Fin m, δ_p := Finset.sum_le_sum fun c _ ↦ by
            split_ifs with hca
            · exact hδp_pos.le
            · have hp0 : p_tab x x c a = 0 := by
                rw [hp_val, hEall_pvm.2.1 x c a hca]; simp
              have hcl := (abs_lt.mp (hq_close x x c a)).2
              rw [hborn, hp0, sub_zero] at hcl; exact hcl.le
        _ = (m : ℝ) * δ_p := by simp
    linarith
  let εc : ℝ := 2 * (m : ℝ) * δ_p
  obtain ⟨K, hK, A, hAh, hApos, _, hAsum, hAproj, hAcorr⟩ :=
    connes_layer_cake_block_diagonal hdA V hV E F hEh hE2 hEsum hFh hF2 hη_pos hcomm_mat
  have hεc_4 : Real.sqrt (Real.sqrt εc) ≤ (γ / 8) ^ 2 := by
    have h1 : εc ≤ (γ / 8) ^ 8 := by
      dsimp [εc]
      have hle : δ_p ≤ ((γ / 8) ^ 8) / (2 * (m : ℝ)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ))
      rwa [mul_div_cancel₀ _ (by positivity : (2 * (m : ℝ)) ≠ 0)] at this
    have h2 : Real.sqrt εc ≤ (γ / 8) ^ 4 := by
      calc Real.sqrt εc ≤ Real.sqrt ((γ / 8) ^ 8) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt (((γ / 8) ^ 4) ^ 2) := by ring_nf
        _ = (γ / 8) ^ 4 := Real.sqrt_sq (by positivity)
    calc Real.sqrt (Real.sqrt εc) ≤ Real.sqrt ((γ / 8) ^ 4) := Real.sqrt_le_sqrt h2
      _ = Real.sqrt (((γ / 8) ^ 2) ^ 2) := by ring_nf
      _ = (γ / 8) ^ 2 := Real.sqrt_sq (by positivity)
  have hεc_8 : 2 * Real.sqrt (Real.sqrt (Real.sqrt εc)) ≤ γ / 4 := by
    have h4 : Real.sqrt (Real.sqrt (Real.sqrt εc)) ≤ γ / 8 := by
      calc Real.sqrt (Real.sqrt (Real.sqrt εc)) ≤ Real.sqrt ((γ / 8) ^ 2) :=
            Real.sqrt_le_sqrt hεc_4
        _ = γ / 8 := Real.sqrt_sq (by positivity)
    linarith
  have hεc_2 : Real.sqrt εc ≤ γ / 4 := by
    have h1 : εc ≤ (γ / 4) ^ 2 := by
      dsimp [εc]
      have hle : δ_p ≤ (γ / 4) ^ 2 / (2 * (m : ℝ)) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ))
      rwa [mul_div_cancel₀ _ (by positivity : (2 * (m : ℝ)) ≠ 0)] at this
    calc Real.sqrt εc ≤ Real.sqrt ((γ / 4) ^ 2) := Real.sqrt_le_sqrt h1
      _ = γ / 4 := Real.sqrt_sq (by positivity)
  have hAproj_γ (x : Fin nQ) (a : Fin m) :
      ((A x a - A x a * A x a).trace.re) / (K : ℝ) ≤ γ := by
    have h1 := hAproj x a; dsimp [η] at h1; nlinarith [h1, hεc_4, hγ_pos, hγ_le_one]
  have hAcorr_γ (x y : Fin nQ) (a b : Fin m) :
      |((A x a * A y b).trace.re) / (K : ℝ) - (⟪ξ, (E_all x a * E_all y b) ξ⟫_ℂ).re| ≤ γ := by
    have h1 := hAcorr x y a b
    have h2 : |((V * Vᴴ * E x a * E y b).trace).re - ((Vᴴ * E x a * V * (F y b)ᵀ).trace).re| ≤
        Real.sqrt εc := by
      have hdiff : (V * Vᴴ * E x a * E y b).trace - (Vᴴ * E x a * V * (F y b)ᵀ).trace =
          ((E x a * V)ᴴ * (E y b * V - V * (F y b)ᵀ)).trace := by
        rw [Matrix.conjTranspose_mul, (hEh x a).eq, Matrix.mul_sub, Matrix.trace_sub]
        congr 1
        · rw [Matrix.mul_assoc V, Matrix.mul_assoc V, Matrix.trace_mul_comm V]
          simp [Matrix.mul_assoc]
        · simp [Matrix.mul_assoc]
      have hEV : frobNormSq (E x a * V) ≤ 1 := by
        calc frobNormSq (E x a * V)
            ≤ ‖CStarMatrix.ofMatrix (E x a)‖ ^ 2 * frobNormSq V := frobNormSq_mul_left_le _ _
          _ ≤ 1 ^ 2 * 1 := mul_le_mul
              (pow_le_pow_left₀ (norm_nonneg _)
                (cstarMatrix_norm_le_one_of_proj (hEh x a) (hE2 x a)) 2)
              hV.le (frobNormSq_nonneg _) (by positivity)
          _ = 1 := by ring
      rw [← Complex.sub_re, hdiff]
      calc |(((E x a * V)ᴴ * (E y b * V - V * (F y b)ᵀ)).trace).re|
          ≤ ‖((E x a * V)ᴴ * (E y b * V - V * (F y b)ᵀ)).trace‖ := Complex.abs_re_le_norm _
        _ ≤ Real.sqrt (frobNormSq (E x a * V)) *
            Real.sqrt (frobNormSq (E y b * V - V * (F y b)ᵀ)) :=
            norm_trace_conjTranspose_mul_le _ _
        _ ≤ Real.sqrt 1 * Real.sqrt εc :=
            mul_le_mul (Real.sqrt_le_sqrt hEV) (Real.sqrt_le_sqrt (hcomm_mat y b))
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt εc := by simp
    have h3 : |((Vᴴ * E x a * V * (F y b)ᵀ).trace).re -
        (⟪ξ, (E_all x a * E_all y b) ξ⟫_ℂ).re| ≤ δ_p := by
      rw [← hborn x y a b, ← hp_val x y a b]; exact (hq_close x y a b).le
    have hδp_le : δ_p ≤ γ / 4 := min_le_left _ _
    have htri := abs_add_le (((A x a * A y b).trace.re) / (K : ℝ) -
        ((V * Vᴴ * E x a * E y b).trace).re)
      (((V * Vᴴ * E x a * E y b).trace).re - (⟪ξ, (E_all x a * E_all y b) ξ⟫_ℂ).re)
    have htri2 := abs_add_le (((V * Vᴴ * E x a * E y b).trace).re -
        ((Vᴴ * E x a * V * (F y b)ᵀ).trace).re)
      (((Vᴴ * E x a * V * (F y b)ᵀ).trace).re - (⟪ξ, (E_all x a * E_all y b) ξ⟫_ℂ).re)
    have heq1 : (((A x a * A y b).trace.re) / (K : ℝ) - ((V * Vᴴ * E x a * E y b).trace).re) +
        (((V * Vᴴ * E x a * E y b).trace).re - (⟪ξ, (E_all x a * E_all y b) ξ⟫_ℂ).re) =
        ((A x a * A y b).trace.re) / (K : ℝ) - (⟪ξ, (E_all x a * E_all y b) ξ⟫_ℂ).re := by ring
    have heq2 : (((V * Vᴴ * E x a * E y b).trace).re - ((Vᴴ * E x a * V * (F y b)ᵀ).trace).re) +
        (((Vᴴ * E x a * V * (F y b)ᵀ).trace).re - (⟪ξ, (E_all x a * E_all y b) ξ⟫_ℂ).re) =
        ((V * Vᴴ * E x a * E y b).trace).re - (⟪ξ, (E_all x a * E_all y b) ξ⟫_ℂ).re := by ring
    rw [heq1] at htri; rw [heq2] at htri2
    dsimp [η] at h1; linarith
  exact ⟨K, hK, A, hAh, hApos, hAsum, hAproj_γ, hAcorr_γ⟩

private lemma approx_pvm_sq_l2_bound {K m : ℕ} (hK : 1 ≤ K)
    (A : Fin m → Matrix (Fin K) (Fin K) ℂ) (c : Fin m → ℝ) {R γ : ℝ} (hR : 0 ≤ R)
    (hAh : ∀ a, (A a).IsHermitian)
    (hApos : ∀ a v, 0 ≤ (star v ⬝ᵥ (A a *ᵥ v)).re)
    (hA_le1 : ∀ a v, (star v ⬝ᵥ (A a *ᵥ v)).re ≤ ∑ r : Fin K, ‖v r‖ ^ 2)
    (hAsum : ∑ a : Fin m, A a = 1)
    (hAproj : ∀ a, ((A a - A a * A a).trace.re) / (K : ℝ) ≤ γ)
    (hc_le : ∀ a, |c a| ≤ R) :
    let Ψ := ∑ a : Fin m, Complex.ofReal (c a) • A a
    let Ψ₂ := ∑ a : Fin m, Complex.ofReal (c a ^ 2) • A a
    Real.sqrt (matrixTracialL2NormSq (CStarMatrix.ofMatrix (Ψ * Ψ - Ψ₂))) ≤
      (m : ℝ) ^ 2 * R ^ 2 * Real.sqrt γ := by
  classical
  intro Ψ Ψ₂
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  let g : Fin m → Fin m → Matrix (Fin K) (Fin K) ℂ := fun a b ↦
    if a = b then Complex.ofReal (c a ^ 2) • (A a * A a - A a)
    else Complex.ofReal (c a * c b) • (A a * A b)
  have hdiff : Ψ * Ψ - Ψ₂ = ∑ a : Fin m, ∑ b : Fin m, g a b := by
    change (∑ a : Fin m, (c a : ℂ) • A a) * (∑ b : Fin m, (c b : ℂ) • A b) -
        (∑ a : Fin m, ((c a ^ 2 : ℝ) : ℂ) • A a) = _
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    have hterm_eq : ∑ b : Fin m, ((c a : ℂ) • A a) * ((c b : ℂ) • A b) =
        ∑ b : Fin m, ((c a * c b : ℝ) : ℂ) • (A a * A b) :=
      Finset.sum_congr rfl fun b _ ↦ by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
    rw [hterm_eq]; symm; rw [eq_sub_iff_add_eq]
    have ha_mem : a ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ a
    rw [← Finset.add_sum_erase Finset.univ (fun b ↦ g a b) ha_mem,
      ← Finset.add_sum_erase Finset.univ
        (fun b ↦ ((c a * c b : ℝ) : ℂ) • (A a * A b)) ha_mem]
    have herase : ∑ b ∈ Finset.univ.erase a, g a b =
        ∑ b ∈ Finset.univ.erase a, ((c a * c b : ℝ) : ℂ) • (A a * A b) :=
      Finset.sum_congr rfl fun b hb ↦ by simp [g, Ne.symm (Finset.ne_of_mem_erase hb)]
    have hdiag : g a a = ((c a ^ 2 : ℝ) : ℂ) • (A a * A a - A a) := by simp [g]
    rw [herase, hdiag, smul_sub, show (c a ^ 2 : ℝ) = c a * c a by ring]
    abel
  have hdiag_l2 (a : Fin m) :
      Real.sqrt (matrixTracialL2NormSq (CStarMatrix.ofMatrix (A a * A a - A a))) ≤
        Real.sqrt γ := by
    rw [matrixTracialL2NormSq_ofMatrix hK]
    have hneg : frobNormSq (A a * A a - A a) = frobNormSq (A a - A a * A a) := by
      rw [frobNormSq_def, frobNormSq_def]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [Matrix.sub_apply, Matrix.sub_apply, norm_sub_rev]
    rw [hneg]
    exact Real.sqrt_le_sqrt ((div_le_div_of_nonneg_right
      (frobNormSq_self_sub_sq_le_trace (hAh a) (hApos a) (hA_le1 a)) hK_pos.le).trans (hAproj a))
  have hoff_l2 (a b : Fin m) (hab : a ≠ b) :
      Real.sqrt (matrixTracialL2NormSq (CStarMatrix.ofMatrix (A a * A b))) ≤ Real.sqrt γ := by
    rw [matrixTracialL2NormSq_ofMatrix hK]
    have hpos_tr (b' : Fin m) := frobNormSq_mul_le_trace_mul_of_pos_le_one
      (hAh a) (hAh b') (hApos a) (hA_le1 a) (hApos b') (hA_le1 b')
    have hle_sum : (A a * A b).trace.re ≤ (A a - A a * A a).trace.re := by
      have htot : (A a - A a * A a).trace.re =
          ∑ b' ∈ Finset.univ.erase a, (A a * A b').trace.re := by
        have h1 : A a = ∑ b' : Fin m, A a * A b' := by rw [← Matrix.mul_sum, hAsum, Matrix.mul_one]
        have h2 := Finset.add_sum_erase Finset.univ (fun b' ↦ (A a * A b').trace.re)
          (Finset.mem_univ a)
        have h3 : (A a).trace.re = ∑ b' : Fin m, (A a * A b').trace.re := by
          conv_lhs => rw [h1]
          rw [Matrix.trace_sum, Complex.re_sum]
        rw [Matrix.trace_sub, Complex.sub_re, h3, ← h2]; ring
      rw [htot]
      exact Finset.single_le_sum (fun b' _ ↦ (hpos_tr b').1)
        (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩)
    refine Real.sqrt_le_sqrt ?_
    calc frobNormSq (A a * A b) / (K : ℝ)
        ≤ (A a * A b).trace.re / (K : ℝ) := div_le_div_of_nonneg_right (hpos_tr b).2 hK_pos.le
      _ ≤ (A a - A a * A a).trace.re / (K : ℝ) := div_le_div_of_nonneg_right hle_sum hK_pos.le
      _ ≤ γ := hAproj a
  have hsum_l2 (s : Finset (Fin m)) (f : Fin m → Matrix (Fin K) (Fin K) ℂ) :
      Real.sqrt (matrixTracialL2NormSq (CStarMatrix.ofMatrix (∑ i ∈ s, f i))) ≤
        ∑ i ∈ s, Real.sqrt (matrixTracialL2NormSq (CStarMatrix.ofMatrix (f i))) := by
    refine Finset.induction_on s ?_ ?_
    · simp [show CStarMatrix.ofMatrix (0 : Matrix (Fin K) (Fin K) ℂ) = 0 from rfl]
    · intro i t hit ih
      rw [Finset.sum_insert hit, Finset.sum_insert hit]
      exact (sqrt_matrixTracialL2NormSq_add_le hK _ _).trans (add_le_add_right ih _)
  have hterm (a b : Fin m) :
      Real.sqrt (matrixTracialL2NormSq (CStarMatrix.ofMatrix (g a b))) ≤ R ^ 2 * Real.sqrt γ := by
    have hsmul (r : ℝ) (M : Matrix (Fin K) (Fin K) ℂ) :
        Real.sqrt (matrixTracialL2NormSq (CStarMatrix.ofMatrix (r • M))) =
          |r| * Real.sqrt (matrixTracialL2NormSq (CStarMatrix.ofMatrix M)) := by
      have h : r • M = Complex.ofReal r • M := by
        ext i j; simp [Complex.real_smul]
      rw [h, matrixTracialL2NormSq_ofMatrix hK, matrixTracialL2NormSq_ofMatrix hK, frobNormSq_smul,
        Complex.norm_real, Real.norm_eq_abs, mul_div_assoc, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (abs_nonneg _)]
    dsimp [g]; split_ifs with hab
    · rw [hsmul, abs_of_nonneg (sq_nonneg _)]
      have hsq : c a ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc_le a) 2
      exact mul_le_mul hsq (hdiag_l2 a) (Real.sqrt_nonneg _) (sq_nonneg _)
    · rw [hsmul, abs_mul]
      have hmul : |c a| * |c b| ≤ R ^ 2 := by
        rw [sq]; exact mul_le_mul (hc_le a) (hc_le b) (abs_nonneg _) hR
      exact mul_le_mul hmul (hoff_l2 a b hab) (Real.sqrt_nonneg _) (sq_nonneg _)
  rw [hdiff]
  calc Real.sqrt (matrixTracialL2NormSq (CStarMatrix.ofMatrix (∑ a : Fin m, ∑ b : Fin m, g a b)))
      ≤ ∑ a : Fin m,
          Real.sqrt (matrixTracialL2NormSq (CStarMatrix.ofMatrix (∑ b : Fin m, g a b))) :=
        hsum_l2 Finset.univ (fun a ↦ ∑ b : Fin m, g a b)
    _ ≤ ∑ a : Fin m, ∑ b : Fin m,
          Real.sqrt (matrixTracialL2NormSq (CStarMatrix.ofMatrix (g a b))) :=
        Finset.sum_le_sum fun a _ ↦ hsum_l2 Finset.univ (fun b ↦ g a b)
    _ ≤ ∑ _a : Fin m, ∑ _b : Fin m, R ^ 2 * Real.sqrt γ :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hterm a b
    _ = (m : ℝ) ^ 2 * R ^ 2 * Real.sqrt γ := by simp; ring

private lemma pvm_linear_corr_bound {K m : ℕ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ξ : H) (A₁ A₂ : Fin m → Matrix (Fin K) (Fin K) ℂ) (E₁ E₂ : Fin m → H →L[ℂ] H)
    (u v : Fin m → ℝ) {γ : ℝ}
    (hcorr : ∀ a b, |((A₁ a * A₂ b).trace.re) / (K : ℝ) - (⟪ξ, (E₁ a * E₂ b) ξ⟫_ℂ).re| ≤ γ) :
    |((∑ a : Fin m, Complex.ofReal (u a) • A₁ a) *
        (∑ b : Fin m, Complex.ofReal (v b) • A₂ b)).trace.re / (K : ℝ) -
      (⟪ξ, ((∑ a : Fin m, Complex.ofReal (u a) • E₁ a) *
        (∑ b : Fin m, Complex.ofReal (v b) • E₂ b)) ξ⟫_ℂ).re| ≤
      (∑ a : Fin m, |u a|) * (∑ b : Fin m, |v b|) * γ := by
  have hL : ((∑ a : Fin m, Complex.ofReal (u a) • A₁ a) *
      (∑ b : Fin m, Complex.ofReal (v b) • A₂ b)).trace.re / (K : ℝ) =
      ∑ a : Fin m, ∑ b : Fin m, u a * v b * ((A₁ a * A₂ b).trace.re / (K : ℝ)) := by
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, mul_div_assoc]
  have hR : (⟪ξ, ((∑ a : Fin m, Complex.ofReal (u a) • E₁ a) *
        (∑ b : Fin m, Complex.ofReal (v b) • E₂ b)) ξ⟫_ℂ).re =
      ∑ a : Fin m, ∑ b : Fin m, u a * v b * (⟪ξ, (E₁ a * E₂ b) ξ⟫_ℂ).re := by
    rw [Finset.sum_mul, FunLike.coe_sum, Finset.sum_apply, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, FunLike.coe_sum, Finset.sum_apply, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, FunLike.coe_smul, Pi.smul_apply,
      inner_smul_right, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  rw [hL, hR, ← Finset.sum_sub_distrib]
  calc |∑ a : Fin m, ((∑ b : Fin m, u a * v b * ((A₁ a * A₂ b).trace.re / (K : ℝ))) -
          ∑ b : Fin m, u a * v b * (⟪ξ, (E₁ a * E₂ b) ξ⟫_ℂ).re)|
      ≤ ∑ a : Fin m, ∑ b : Fin m, |u a| * |v b| *
          |(A₁ a * A₂ b).trace.re / (K : ℝ) - (⟪ξ, (E₁ a * E₂ b) ξ⟫_ℂ).re| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
        rw [← mul_sub, abs_mul, abs_mul]
    _ ≤ ∑ a : Fin m, ∑ b : Fin m, |u a| * |v b| * γ :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
          mul_le_mul_of_nonneg_left (hcorr a b) (by positivity)
    _ = (∑ a : Fin m, |u a|) * (∑ b : Fin m, |v b|) * γ := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rw [← Finset.sum_mul]

private lemma dot_sum_smul {K m : ℕ} (v : Fin K → ℂ) (w : Fin m → ℂ)
    (M : Fin m → Matrix (Fin K) (Fin K) ℂ) :
    star v ⬝ᵥ ((∑ a : Fin m, w a • M a) *ᵥ v) = ∑ a : Fin m, w a * (star v ⬝ᵥ (M a *ᵥ v)) := by
  have hmul : (∑ a : Fin m, w a • M a) *ᵥ v = ∑ a : Fin m, w a • (M a *ᵥ v) := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_apply, Pi.smul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hmul, dotProduct_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [dotProduct_smul, smul_eq_mul]

private lemma build_approx_three_pvm {K m : ℕ} (hm_ge3 : 3 ≤ m)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (ξ : H)
    (AP : Fin m → Matrix (Fin K) (Fin K) ℂ) (EP : Fin m → H →L[ℂ] H)
    (P : Fin 3 → H →L[ℂ] H) (hP_pvm : CStarAlgebra.IsCompletePVMSystem H (fun _ : Unit ↦ P))
    (hEP_lt : ∀ i : Fin 3, EP ⟨i.1, lt_of_lt_of_le i.2 hm_ge3⟩ = P i)
    (hEP_ge : ∀ a : Fin m, ¬ a.1 < 3 → EP a = 0)
    (hAh : ∀ a, (AP a).IsHermitian) (hApos : ∀ a v, 0 ≤ (star v ⬝ᵥ (AP a *ᵥ v)).re)
    (hAsum : ∑ a : Fin m, AP a = 1)
    {γ δ : ℝ} (hδ : 0 < δ) (hm2γ : (m : ℝ) ^ 2 * γ ≤ δ / 4)
    (hcorr : ∀ a b, |((AP a * AP b).trace.re) / (K : ℝ) - (⟪ξ, (EP a * EP b) ξ⟫_ℂ).re| ≤ γ) :
    let emb3 : Fin 3 → Fin m := fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 hm_ge3⟩
    let wQ : Fin 3 → Fin m → ℝ := fun i a ↦
      if i.1 = 0 then (if a = emb3 0 ∨ ¬ a.1 < 3 then 1 else 0)
      else (if a = emb3 i then 1 else 0)
    let Q : Fin 3 → Matrix (Fin K) (Fin K) ℂ := fun i ↦ ∑ a : Fin m, Complex.ofReal (wQ i a) • AP a
    (∀ i, ∑ a : Fin m, Complex.ofReal (wQ i a) • EP a = P i) ∧
    (∀ i, ∑ a : Fin m, |wQ i a| ≤ (m : ℝ)) ∧
    (∀ i, (Q i).IsHermitian) ∧
    (∀ i v, 0 ≤ (star v ⬝ᵥ (Q i *ᵥ v)).re) ∧
    (∀ i, ‖CStarMatrix.ofMatrix (Q i)‖ ≤ 1) ∧
    (∑ i : Fin 3, Q i = 1) ∧
    (∀ i, ((Q i - Q i * Q i).trace.re) / (K : ℝ) ≤ δ) ∧
    (∀ i j, |(Q i * Q j).trace.re / (K : ℝ) - (⟪ξ, (P i * P j) ξ⟫_ℂ).re| ≤ δ) := by
  classical
  intro emb3 wQ Q
  have hE_wQ (i : Fin 3) : ∑ a : Fin m, Complex.ofReal (wQ i a) • EP a = P i := by
    dsimp [wQ]; split_ifs with h0
    · have hi0 : i = 0 := Fin.ext h0; subst hi0
      rw [Finset.sum_eq_single (emb3 0)]
      · simpa [emb3] using hEP_lt 0
      · intro a _ ha
        by_cases hlt : a.1 < 3
        · simp [ha, hlt]
        · simp [hEP_ge a hlt]
      · simp
    · rw [Finset.sum_eq_single (emb3 i)]
      · simpa [emb3] using hEP_lt i
      · intro a _ ha; simp [ha]
      · simp
  have hwQ_sum (i : Fin 3) : ∑ a : Fin m, |wQ i a| ≤ (m : ℝ) := by
    calc ∑ a : Fin m, |wQ i a| ≤ ∑ _a : Fin m, (1 : ℝ) :=
          Finset.sum_le_sum fun a _ ↦ by dsimp [wQ]; split_ifs <;> norm_num
      _ = (m : ℝ) := by simp
  have hQ_h (i : Fin 3) : (Q i).IsHermitian := by
    rw [Matrix.IsHermitian]; dsimp [Q]; rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [Matrix.conjTranspose_smul, (hAh a).eq]
  have hQ_pos (i : Fin 3) (v : Fin K → ℂ) : 0 ≤ (star v ⬝ᵥ (Q i *ᵥ v)).re := by
    have hq : Q i = ∑ a : Fin m, ((wQ i a : ℂ)) • AP a := rfl
    rw [hq, dot_sum_smul, Complex.re_sum]
    refine Finset.sum_nonneg fun a _ ↦ ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hw0 : 0 ≤ wQ i a := by dsimp [wQ]; split_ifs <;> norm_num
    exact mul_nonneg hw0 (hApos a v)
  have hQ_sum : ∑ i : Fin 3, Q i = 1 := by
    have hsum_w (a : Fin m) : ∑ i : Fin 3, Complex.ofReal (wQ i a) = 1 := by
      rw [Fin.sum_univ_three]; dsimp [wQ, emb3]
      have hne {k : ℕ} (hk : k < m) (h : a.1 ≠ k) : a ≠ ⟨k, hk⟩ := fun heq ↦
        h (congrArg Fin.val heq)
      by_cases h0 : a.1 = 0
      · have ha0 : a = ⟨0, lt_of_lt_of_le (by omega) hm_ge3⟩ := Fin.ext h0; simp [ha0]
      · by_cases h1 : a.1 = 1
        · have ha1 : a = ⟨1, lt_of_lt_of_le (by omega) hm_ge3⟩ := Fin.ext h1; simp [ha1]
        · by_cases h2 : a.1 = 2
          · have ha2 : a = ⟨2, lt_of_lt_of_le (by omega) hm_ge3⟩ := Fin.ext h2; simp [ha2]
          · have hlt : ¬ a.1 < 3 := by omega
            simp [hlt, hne _ h1, hne _ h2]
    calc ∑ i : Fin 3, Q i
        = ∑ i : Fin 3, ∑ a : Fin m, ((wQ i a : ℂ)) • AP a := rfl
      _ = ∑ a : Fin m, (∑ i : Fin 3, ((wQ i a : ℂ))) • AP a := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_smul.symm
      _ = ∑ a : Fin m, AP a := Finset.sum_congr rfl fun a _ ↦ by rw [hsum_w a, one_smul]
      _ = 1 := hAsum
  have hQ_norm (i : Fin 3) : ‖CStarMatrix.ofMatrix (Q i)‖ ≤ 1 := by
    refine cstarMatrix_norm_le_one_of_pos_le (hQ_h i) (hQ_pos i) fun u ↦ ?_
    have hsum : ∑ j : Fin 3, (star u ⬝ᵥ (Q j *ᵥ u)).re = ∑ r : Fin K, ‖u r‖ ^ 2 := by
      rw [← Complex.re_sum]
      have hs : ∑ j : Fin 3, star u ⬝ᵥ (Q j *ᵥ u) = star u ⬝ᵥ ((∑ j : Fin 3, Q j) *ᵥ u) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.sum_comm]
      rw [hs, hQ_sum, Matrix.one_mulVec, dotProduct, Complex.re_sum]
      exact Finset.sum_congr rfl fun r _ ↦ re_conj_mul_self' (u r)
    rw [← hsum]; exact Finset.single_le_sum (fun j _ ↦ hQ_pos j u) (Finset.mem_univ i)
  have hQ_corr4 (i j : Fin 3) :
      |(Q i * Q j).trace.re / (K : ℝ) - (⟪ξ, (P i * P j) ξ⟫_ℂ).re| ≤ δ / 4 := by
    have h := pvm_linear_corr_bound ξ AP AP EP EP (wQ i) (wQ j) hcorr
    rw [hE_wQ i, hE_wQ j] at h
    have hγ_nn : 0 ≤ γ := (abs_nonneg _).trans (hcorr ⟨0, by omega⟩ ⟨0, by omega⟩)
    have hprod : (∑ a : Fin m, |wQ i a|) * (∑ b : Fin m, |wQ j b|) ≤ (m : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul (hwQ_sum i) (hwQ_sum j)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)
    exact h.trans ((mul_le_mul_of_nonneg_right hprod hγ_nn).trans hm2γ)
  have hQ_proj (i : Fin 3) : ((Q i - Q i * Q i).trace.re) / (K : ℝ) ≤ δ := by
    have hsub : (Q i - Q i * Q i).trace.re / (K : ℝ) =
        ∑ j : Fin 3, if j = i then 0 else (Q i * Q j).trace.re / (K : ℝ) := by
      have h1 : Q i - Q i * Q i = ∑ j : Fin 3, if j = i then 0 else Q i * Q j := by
        have hsum2 : Q i = ∑ j : Fin 3, Q i * Q j := by
          rw [← Matrix.mul_sum, hQ_sum, Matrix.mul_one]
        conv_lhs => arg 1; rw [hsum2]
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin 3 ↦ j = i)]
        simp [Finset.filter_eq']
      rw [h1, Matrix.trace_sum, Complex.re_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    rw [hsub]
    calc ∑ j : Fin 3, (if j = i then 0 else (Q i * Q j).trace.re / (K : ℝ))
        ≤ ∑ j : Fin 3, if j = i then 0 else δ / 4 := Finset.sum_le_sum fun j _ ↦ by
          split_ifs with hji
          · exact le_rfl
          · have hp0 : (⟪ξ, (P i * P j) ξ⟫_ℂ).re = 0 := by
              rw [hP_pvm.2.1 () i j (Ne.symm hji)]; simp
            have h := hQ_corr4 i j; rw [hp0, sub_zero] at h
            exact (le_abs_self _).trans h
      _ ≤ ∑ _j : Fin 3, δ / 4 := Finset.sum_le_sum fun j _ ↦ by split_ifs <;> linarith
      _ = 3 * (δ / 4) := by simp
      _ ≤ δ := by linarith
  exact ⟨hE_wQ, hwQ_sum, hQ_h, hQ_pos, hQ_norm, hQ_sum, hQ_proj,
    fun i j ↦ (hQ_corr4 i j).trans (by linarith)⟩

private lemma spectral_pvm_five_corrs {K nX m : ℕ} (hm_ge1 : 1 ≤ m)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ξ : H) (hξ : ‖ξ‖ = 1)
    (T : Fin nX → H →L[ℂ] H) (P : Fin 3 → H →L[ℂ] H)
    (hP_pvm : CStarAlgebra.IsCompletePVMSystem H (fun _ : Unit ↦ P))
    (E_all : Fin (nX + 1) → Fin m → H →L[ℂ] H)
    (hEall_pvm : CStarAlgebra.IsCompletePVMSystem H E_all)
    (A : Fin (nX + 1) → Fin m → Matrix (Fin K) (Fin K) ℂ)
    (c : Fin nX → Fin m → ℝ) (wQ : Fin 3 → Fin m → ℝ)
    {R γ δ : ℝ} (hR_ge1 : 1 ≤ R) (hT_le_R : ∀ x, ‖T x‖ ≤ R)
    (hc_le : ∀ x a, |c x a| ≤ ‖T x‖)
    (hET_norm : ∀ x, ‖T x - ∑ a : Fin m, (c x a : ℂ) • E_all ⟨x.1, Nat.lt_succ_of_lt x.2⟩ a‖ ≤
      ‖T x‖ / (m : ℝ))
    (hE_wQ : ∀ i, ∑ a : Fin m, Complex.ofReal (wQ i a) • E_all ⟨nX, Nat.lt_succ_self nX⟩ a = P i)
    (hwQ_sum : ∀ i, ∑ a : Fin m, |wQ i a| ≤ (m : ℝ))
    (hγ_pos : 0 < γ) (hδ : 0 < δ) (hγ_le1 : γ ≤ δ / (4 * ((m : ℝ) ^ 2 * R ^ 4)))
    (hspec_err : 16 * R ^ 4 / (m : ℝ) ≤ δ / 2)
    (hAcorr_γ : ∀ x y a b,
      |((A x a * A y b).trace.re) / (K : ℝ) - (⟪ξ, (E_all x a * E_all y b) ξ⟫_ℂ).re| ≤ γ) :
    let Q : Fin 3 → Matrix (Fin K) (Fin K) ℂ := fun i ↦
      ∑ a : Fin m, Complex.ofReal (wQ i a) • A ⟨nX, Nat.lt_succ_self nX⟩ a
    let Ψ : Fin nX → Matrix (Fin K) (Fin K) ℂ := fun x ↦
      ∑ a : Fin m, Complex.ofReal (c x a) • A ⟨x.1, Nat.lt_succ_of_lt x.2⟩ a
    let Ψ₂ : Fin nX → Matrix (Fin K) (Fin K) ℂ := fun x ↦
      ∑ a : Fin m, Complex.ofReal (c x a ^ 2) • A ⟨x.1, Nat.lt_succ_of_lt x.2⟩ a
    (∀ x y, |(Ψ x * Ψ y).trace.re / (K : ℝ) - (⟪ξ, (T x * T y) ξ⟫_ℂ).re| ≤ δ) ∧
    (∀ x y, |(Ψ x * Ψ₂ y).trace.re / (K : ℝ) - (⟪ξ, (T x * (T y * T y)) ξ⟫_ℂ).re| ≤ δ) ∧
    (∀ x y, |(Ψ₂ x * Ψ₂ y).trace.re / (K : ℝ) -
      (⟪ξ, ((T x * T x) * (T y * T y)) ξ⟫_ℂ).re| ≤ δ) ∧
    (∀ i x, |(Q i * Ψ x).trace.re / (K : ℝ) - (⟪ξ, (P i * T x) ξ⟫_ℂ).re| ≤ δ) ∧
    (∀ i x, |(Q i * Ψ₂ x).trace.re / (K : ℝ) - (⟪ξ, (P i * (T x * T x)) ξ⟫_ℂ).re| ≤ δ) := by
  intro Q Ψ Ψ₂
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_ge1
  let idxP : Fin (nX + 1) := ⟨nX, Nat.lt_succ_self nX⟩
  let idxX : Fin nX → Fin (nX + 1) := fun x ↦ ⟨x.1, Nat.lt_succ_of_lt x.2⟩
  let M_scale : ℝ := (m : ℝ) ^ 2 * R ^ 4
  let S₁ : Fin nX → H →L[ℂ] H := fun x ↦ ∑ a : Fin m, Complex.ofReal (c x a) • E_all (idxX x) a
  let S₂ : Fin nX → H →L[ℂ] H := fun x ↦ ∑ a : Fin m, Complex.ofReal (c x a ^ 2) • E_all (idxX x) a
  have hS₁_err (x : Fin nX) : ‖T x - S₁ x‖ ≤ R / (m : ℝ) :=
    (hET_norm x).trans (div_le_div_of_nonneg_right (hT_le_R x) hm_pos.le)
  have hS₁_sq (x : Fin nX) : S₁ x * S₁ x = S₂ x := by
    dsimp [S₁, S₂]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single a]
    · rw [smul_mul_assoc, mul_smul_comm, smul_smul, (hEall_pvm.1 (idxX x) a).isIdempotentElem,
        ← sq]
    · intro b _ hba
      rw [smul_mul_assoc, mul_smul_comm, hEall_pvm.2.1 (idxX x) a b (Ne.symm hba), smul_zero,
        smul_zero]
    · simp
  have hS₁_norm (x : Fin nX) : ‖S₁ x‖ ≤ 2 * R := by
    have h1 : ‖S₁ x‖ ≤ ‖T x‖ + ‖T x - S₁ x‖ := by
      calc ‖S₁ x‖ = ‖T x - (T x - S₁ x)‖ := by abel_nf
        _ ≤ ‖T x‖ + ‖T x - S₁ x‖ := norm_sub_le _ _
    have h2 : R / (m : ℝ) ≤ R := div_le_self (by linarith) (Nat.one_le_cast.mpr hm_ge1)
    linarith [hT_le_R x, hS₁_err x]
  have hS₂_err (x : Fin nX) : ‖T x * T x - S₂ x‖ ≤ 3 * R ^ 2 / (m : ℝ) := by
    rw [← hS₁_sq x]
    have hid : T x * T x - S₁ x * S₁ x = T x * (T x - S₁ x) + (T x - S₁ x) * S₁ x := by
      noncomm_ring
    rw [hid]
    calc ‖T x * (T x - S₁ x) + (T x - S₁ x) * S₁ x‖
        ≤ ‖T x * (T x - S₁ x)‖ + ‖(T x - S₁ x) * S₁ x‖ := norm_add_le _ _
      _ ≤ ‖T x‖ * ‖T x - S₁ x‖ + ‖T x - S₁ x‖ * ‖S₁ x‖ :=
          add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ R * (R / (m : ℝ)) + (R / (m : ℝ)) * (2 * R) :=
          add_le_add (mul_le_mul (hT_le_R x) (hS₁_err x) (norm_nonneg _) (by linarith))
            (mul_le_mul (hS₁_err x) (hS₁_norm x) (norm_nonneg _) (by positivity))
      _ = 3 * R ^ 2 / (m : ℝ) := by ring
  have hS₂_norm (x : Fin nX) : ‖S₂ x‖ ≤ 4 * R ^ 2 := by
    rw [← hS₁_sq x]
    calc ‖S₁ x * S₁ x‖ ≤ ‖S₁ x‖ * ‖S₁ x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (2 * R) * (2 * R) := mul_le_mul (hS₁_norm x) (hS₁_norm x) (norm_nonneg _) (by linarith)
      _ = 4 * R ^ 2 := by ring
  have hP_norm (i : Fin 3) : ‖P i‖ ≤ 1 := by
    have hp := hP_pvm.1 () i
    have hsq : ‖P i‖ ^ 2 = ‖P i‖ := by
      rw [sq, ← CStarRing.norm_star_mul_self, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem]
    nlinarith [norm_nonneg (P i)]
  have hinner_diff (A₁ A₂ B₁ B₂ : H →L[ℂ] H) :
      |(⟪ξ, (A₁ * A₂) ξ⟫_ℂ).re - (⟪ξ, (B₁ * B₂) ξ⟫_ℂ).re| ≤
        ‖A₁‖ * ‖A₂ - B₂‖ + ‖A₁ - B₁‖ * ‖B₂‖ := by
    have hid : A₁ * A₂ - B₁ * B₂ = A₁ * (A₂ - B₂) + (A₁ - B₁) * B₂ := by noncomm_ring
    rw [← Complex.sub_re, ← inner_sub_right, ← Pi.sub_apply, ← FunLike.coe_sub, hid]
    calc |(⟪ξ, (A₁ * (A₂ - B₂) + (A₁ - B₁) * B₂) ξ⟫_ℂ).re|
        ≤ ‖⟪ξ, (A₁ * (A₂ - B₂) + (A₁ - B₁) * B₂) ξ⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖ξ‖ * ‖(A₁ * (A₂ - B₂) + (A₁ - B₁) * B₂) ξ‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (‖A₁ * (A₂ - B₂) + (A₁ - B₁) * B₂‖ * 1) := by
          rw [hξ]; exact mul_le_mul_of_nonneg_left
            ((ContinuousLinearMap.le_opNorm _ _).trans (by rw [hξ])) zero_le_one
      _ ≤ ‖A₁‖ * ‖A₂ - B₂‖ + ‖A₁ - B₁‖ * ‖B₂‖ := by
          rw [one_mul, mul_one]
          exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _))
  have hc1_sum (x : Fin nX) : ∑ a : Fin m, |c x a| ≤ (m : ℝ) * R := by
    calc ∑ a : Fin m, |c x a| ≤ ∑ _a : Fin m, R :=
          Finset.sum_le_sum fun a _ ↦ (hc_le x a).trans (hT_le_R x)
      _ = (m : ℝ) * R := by simp
  have hc2_sum (x : Fin nX) : ∑ a : Fin m, |c x a ^ 2| ≤ (m : ℝ) * R ^ 2 := by
    calc ∑ a : Fin m, |c x a ^ 2| ≤ ∑ _a : Fin m, R ^ 2 :=
          Finset.sum_le_sum fun a _ ↦ by
            rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) ((hc_le x a).trans (hT_le_R x)) 2
      _ = (m : ℝ) * R ^ 2 := by simp
  have hcombine {a b c' : ℝ} (h1 : |a - b| ≤ δ / 4) (h2 : |b - c'| ≤ δ / 2) : |a - c'| ≤ δ := by
    have := abs_add_le (a - b) (b - c'); rw [sub_add_sub_cancel] at this; linarith
  have hγ_scale (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u * v ≤ M_scale) :
      u * v * γ ≤ δ / 4 := by
    calc u * v * γ ≤ M_scale * (δ / (4 * M_scale)) :=
          mul_le_mul huv hγ_le1 hγ_pos.le (by positivity)
      _ = δ / 4 := by field_simp [(by positivity : M_scale ≠ 0)]
  have hR_pow_mono : R ≤ R ^ 2 ∧ R ^ 2 ≤ R ^ 3 ∧ R ^ 3 ≤ R ^ 4 :=
    ⟨by simpa using pow_le_pow_right₀ hR_ge1 (show 1 ≤ 2 by omega),
     pow_le_pow_right₀ hR_ge1 (show 2 ≤ 3 by omega),
     pow_le_pow_right₀ hR_ge1 (show 3 ≤ 4 by omega)⟩
  have hlin_corr (x y : Fin (nX + 1)) (u v : Fin m → ℝ) :=
    pvm_linear_corr_bound ξ (A x) (A y) (E_all x) (E_all y) u v (hAcorr_γ x y)
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun i x ↦ ?_, fun i x ↦ ?_⟩
  · refine hcombine (b := (⟪ξ, (S₁ x * S₁ y) ξ⟫_ℂ).re) ?_ ?_
    · refine (hlin_corr (idxX x) (idxX y) (c x) (c y)).trans (hγ_scale _ _
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ?_)
      calc (∑ a : Fin m, |c x a|) * (∑ b : Fin m, |c y b|)
          ≤ ((m : ℝ) * R) * ((m : ℝ) * R) :=
            mul_le_mul (hc1_sum x) (hc1_sum y) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              (by positivity)
        _ = (m : ℝ) ^ 2 * R ^ 2 := by ring
        _ ≤ M_scale := mul_le_mul_of_nonneg_left (by linarith [hR_pow_mono]) (sq_nonneg _)
    · have h := hinner_diff (S₁ x) (S₁ y) (T x) (T y)
      rw [norm_sub_rev (S₁ y), norm_sub_rev (S₁ x)] at h
      have h2 : ‖S₁ x‖ * ‖T y - S₁ y‖ + ‖T x - S₁ x‖ * ‖T y‖ ≤ 16 * R ^ 4 / (m : ℝ) := by
        have ha := mul_le_mul (hS₁_norm x) (hS₁_err y) (norm_nonneg _) (by linarith)
        have hb := mul_le_mul (hS₁_err x) (hT_le_R y) (norm_nonneg _) (by positivity)
        have hring : (2 * R) * (R / (m : ℝ)) + (R / (m : ℝ)) * R = 3 * R ^ 2 / (m : ℝ) := by ring
        have hc' : 3 * R ^ 2 / (m : ℝ) ≤ 16 * R ^ 4 / (m : ℝ) :=
          div_le_div_of_nonneg_right (by nlinarith [hR_pow_mono]) hm_pos.le
        linarith
      linarith [h, h2, hspec_err]
  · refine hcombine (b := (⟪ξ, (S₁ x * S₂ y) ξ⟫_ℂ).re) ?_ ?_
    · refine (hlin_corr (idxX x) (idxX y) (c x) (fun b ↦ c y b ^ 2)).trans (hγ_scale _ _
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ?_)
      calc (∑ a : Fin m, |c x a|) * (∑ b : Fin m, |c y b ^ 2|)
          ≤ ((m : ℝ) * R) * ((m : ℝ) * R ^ 2) :=
            mul_le_mul (hc1_sum x) (hc2_sum y) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              (by positivity)
        _ = (m : ℝ) ^ 2 * R ^ 3 := by ring
        _ ≤ M_scale := mul_le_mul_of_nonneg_left hR_pow_mono.2.2 (sq_nonneg _)
    · have h := hinner_diff (S₁ x) (S₂ y) (T x) (T y * T y)
      rw [norm_sub_rev (S₂ y), norm_sub_rev (S₁ x)] at h
      have hTy2 : ‖T y * T y‖ ≤ R ^ 2 := by
        calc ‖T y * T y‖ ≤ ‖T y‖ * ‖T y‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ R * R := mul_le_mul (hT_le_R y) (hT_le_R y) (norm_nonneg _) (by linarith)
          _ = R ^ 2 := by ring
      have h2 : ‖S₁ x‖ * ‖T y * T y - S₂ y‖ + ‖T x - S₁ x‖ * ‖T y * T y‖ ≤
          16 * R ^ 4 / (m : ℝ) := by
        have ha := mul_le_mul (hS₁_norm x) (hS₂_err y) (norm_nonneg _) (by linarith)
        have hb := mul_le_mul (hS₁_err x) hTy2 (norm_nonneg _) (by positivity)
        have hring : (2 * R) * (3 * R ^ 2 / (m : ℝ)) + (R / (m : ℝ)) * R ^ 2 =
            7 * R ^ 3 / (m : ℝ) := by ring
        have hc' : 7 * R ^ 3 / (m : ℝ) ≤ 16 * R ^ 4 / (m : ℝ) :=
          div_le_div_of_nonneg_right (by nlinarith [hR_pow_mono]) hm_pos.le
        linarith
      linarith [h, h2, hspec_err]
  · refine hcombine (b := (⟪ξ, (S₂ x * S₂ y) ξ⟫_ℂ).re) ?_ ?_
    · refine (hlin_corr (idxX x) (idxX y) (fun a ↦ c x a ^ 2) (fun b ↦ c y b ^ 2)).trans
        (hγ_scale _ _ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ?_)
      calc (∑ a : Fin m, |c x a ^ 2|) * (∑ b : Fin m, |c y b ^ 2|)
          ≤ ((m : ℝ) * R ^ 2) * ((m : ℝ) * R ^ 2) :=
            mul_le_mul (hc2_sum x) (hc2_sum y) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              (by positivity)
        _ = M_scale := by dsimp [M_scale]; ring
    · have h := hinner_diff (S₂ x) (S₂ y) (T x * T x) (T y * T y)
      rw [norm_sub_rev (S₂ y), norm_sub_rev (S₂ x)] at h
      have hTy2 : ‖T y * T y‖ ≤ R ^ 2 := by
        calc ‖T y * T y‖ ≤ ‖T y‖ * ‖T y‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ R * R := mul_le_mul (hT_le_R y) (hT_le_R y) (norm_nonneg _) (by linarith)
          _ = R ^ 2 := by ring
      have h2 : ‖S₂ x‖ * ‖T y * T y - S₂ y‖ + ‖T x * T x - S₂ x‖ * ‖T y * T y‖ ≤
          16 * R ^ 4 / (m : ℝ) := by
        have ha := mul_le_mul (hS₂_norm x) (hS₂_err y) (norm_nonneg _) (by positivity)
        have hb := mul_le_mul (hS₂_err x) hTy2 (norm_nonneg _) (by positivity)
        have hring : 4 * R ^ 2 * (3 * R ^ 2 / (m : ℝ)) + 3 * R ^ 2 / (m : ℝ) * R ^ 2 =
            15 * R ^ 4 / (m : ℝ) := by ring
        have hc' : 15 * R ^ 4 / (m : ℝ) ≤ 16 * R ^ 4 / (m : ℝ) :=
          div_le_div_of_nonneg_right (by nlinarith [one_le_pow₀ (n := 4) hR_ge1]) hm_pos.le
        linarith
      linarith [h, h2, hspec_err]
  · refine hcombine (b := (⟪ξ, (P i * S₁ x) ξ⟫_ℂ).re) ?_ ?_
    · have h := hlin_corr idxP (idxX x) (wQ i) (c x)
      rw [hE_wQ i] at h
      refine h.trans (hγ_scale _ _ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ?_)
      calc (∑ a : Fin m, |wQ i a|) * (∑ b : Fin m, |c x b|)
          ≤ (m : ℝ) * ((m : ℝ) * R) :=
            mul_le_mul (hwQ_sum i) (hc1_sum x) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              hm_pos.le
        _ = (m : ℝ) ^ 2 * R := by ring
        _ ≤ M_scale := mul_le_mul_of_nonneg_left (by linarith [hR_pow_mono]) (sq_nonneg _)
    · have h := hinner_diff (P i) (S₁ x) (P i) (T x)
      rw [sub_self, norm_zero, zero_mul, add_zero, norm_sub_rev (S₁ x)] at h
      have h2 : ‖P i‖ * ‖T x - S₁ x‖ ≤ 16 * R ^ 4 / (m : ℝ) := by
        have ha := mul_le_mul (hP_norm i) (hS₁_err x) (norm_nonneg _) zero_le_one
        have hc' : R / (m : ℝ) ≤ 16 * R ^ 4 / (m : ℝ) :=
          div_le_div_of_nonneg_right (by nlinarith [hR_pow_mono]) hm_pos.le
        linarith
      linarith [h, h2, hspec_err]
  · refine hcombine (b := (⟪ξ, (P i * S₂ x) ξ⟫_ℂ).re) ?_ ?_
    · have h := hlin_corr idxP (idxX x) (wQ i) (fun b ↦ c x b ^ 2)
      rw [hE_wQ i] at h
      refine h.trans (hγ_scale _ _ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ?_)
      calc (∑ a : Fin m, |wQ i a|) * (∑ b : Fin m, |c x b ^ 2|)
          ≤ (m : ℝ) * ((m : ℝ) * R ^ 2) :=
            mul_le_mul (hwQ_sum i) (hc2_sum x) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              hm_pos.le
        _ = (m : ℝ) ^ 2 * R ^ 2 := by ring
        _ ≤ M_scale := mul_le_mul_of_nonneg_left (by linarith [hR_pow_mono]) (sq_nonneg _)
    · have h := hinner_diff (P i) (S₂ x) (P i) (T x * T x)
      rw [sub_self, norm_zero, zero_mul, add_zero, norm_sub_rev (S₂ x)] at h
      have h2 : ‖P i‖ * ‖T x * T x - S₂ x‖ ≤ 16 * R ^ 4 / (m : ℝ) := by
        have ha := mul_le_mul (hP_norm i) (hS₂_err x) (norm_nonneg _) zero_le_one
        have hc' : 3 * R ^ 2 / (m : ℝ) ≤ 16 * R ^ 4 / (m : ℝ) :=
          div_le_div_of_nonneg_right (by nlinarith [hR_pow_mono]) hm_pos.le
        linarith
      linarith [h, h2, hspec_err]

/-- Core Tsirelson-to-matrix microstate extraction: given `TsirelsonProblem`, a modular tracial
von Neumann algebra `(N, J, ξ)` on `H : Type`, a finite family of self-adjoint operators
`T : Fin nX → N`, and an exact 3-outcome PVM `P : Fin 3 → N`, extracts for any `δ > 0` a matrix
size `K ≥ 1`, a 3-outcome almost-PVM `Q`, and Hermitian matrices `Ψ`, `Ψ₂` matching all linear and
quadratic moments within `δ` while preserving operator-norm bounds `‖Ψ x‖ ≤ ‖T x‖`. -/
lemma tsirelson_matrix_pvm_extraction (hT : CStarAlgebra.TsirelsonProblem)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : ∀ v, J (J v) = v)
    (ξ : H) (hξ : ‖ξ‖ = 1)
    (hcomm : ∀ T ∈ N, jConj J T ∈ N.commutant)
    (hsyn : ∀ T₁ ∈ N, ∀ T₂ ∈ N, ⟪ξ, (T₁ * jConj J T₂) ξ⟫_ℂ = ⟪ξ, (T₁ * star T₂) ξ⟫_ℂ)
    (nX : ℕ) (T : Fin nX → H →L[ℂ] H) (hT_mem : ∀ x, T x ∈ N) (hT_sa : ∀ x, IsSelfAdjoint (T x))
    (P : Fin 3 → H →L[ℂ] H) (hP_mem : ∀ i, P i ∈ N)
    (hP_pvm : CStarAlgebra.IsCompletePVMSystem H (fun _ : Unit ↦ P))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K : ℕ) (_ : 1 ≤ K)
      (Q : Fin 3 → Matrix (Fin K) (Fin K) ℂ)
      (Ψ Ψ₂ : Fin nX → Matrix (Fin K) (Fin K) ℂ),
      (∀ i, (Q i).IsHermitian) ∧
      (∀ i v, 0 ≤ (star v ⬝ᵥ (Q i *ᵥ v)).re) ∧
      (∀ i, ‖CStarMatrix.ofMatrix (Q i)‖ ≤ 1) ∧
      (∑ i : Fin 3, Q i = 1) ∧
      (∀ i, ((Q i - Q i * Q i).trace.re) / (K : ℝ) ≤ δ) ∧
      (∀ i j, |(Q i * Q j).trace.re / (K : ℝ) - (⟪ξ, (P i * P j) ξ⟫_ℂ).re| ≤ δ) ∧
      (∀ x, (Ψ x).IsHermitian ∧ (Ψ₂ x).IsHermitian) ∧
      (∀ x, ‖CStarMatrix.ofMatrix (Ψ x)‖ ≤ ‖T x‖) ∧
      (∀ x, Real.sqrt (matrixTracialL2NormSq (CStarMatrix.ofMatrix (Ψ x * Ψ x - Ψ₂ x))) ≤ δ) ∧
      (∀ x y, |(Ψ x * Ψ y).trace.re / (K : ℝ) - (⟪ξ, (T x * T y) ξ⟫_ℂ).re| ≤ δ) ∧
      (∀ x y, |(Ψ x * Ψ₂ y).trace.re / (K : ℝ) - (⟪ξ, (T x * (T y * T y)) ξ⟫_ℂ).re| ≤ δ) ∧
      (∀ x y, |(Ψ₂ x * Ψ₂ y).trace.re / (K : ℝ) -
        (⟪ξ, ((T x * T x) * (T y * T y)) ξ⟫_ℂ).re| ≤ δ) ∧
      (∀ i x, |(Q i * Ψ x).trace.re / (K : ℝ) - (⟪ξ, (P i * T x) ξ⟫_ℂ).re| ≤ δ) ∧
      (∀ i x, |(Q i * Ψ₂ x).trace.re / (K : ℝ) - (⟪ξ, (P i * (T x * T x)) ξ⟫_ℂ).re| ≤ δ) := by
  classical
  let R : ℝ := 1 + ∑ x : Fin nX, ‖T x‖
  have hR_ge1 : 1 ≤ R := by
    have : 0 ≤ ∑ x : Fin nX, ‖T x‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hT_le_R (x : Fin nX) : ‖T x‖ ≤ R := by
    have := Finset.single_le_sum (f := fun y : Fin nX ↦ ‖T y‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ x)
    linarith
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (32 * R ^ 4 / δ)
  let m : ℕ := max 3 m₀
  have hm_ge3 : 3 ≤ m := le_max_left 3 m₀
  have hm_ge1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_ge1
  have hspec_err : 16 * R ^ 4 / (m : ℝ) ≤ δ / 2 := by
    have hm_gt : 32 * R ^ 4 / δ < (m : ℝ) := hm₀.trans_le (Nat.cast_le.mpr (le_max_right 3 m₀))
    rw [div_le_iff₀ hm_pos]; have := (div_lt_iff₀ hδ).mp hm_gt; linarith
  have hexPVM (x : Fin nX) := exists_completePVM_approx N (hT_mem x) (hT_sa x) hm_ge1
  choose E_T c hET_mem hET_pvm hc_le hET_norm using hexPVM
  let E_all : Fin (nX + 1) → Fin m → H →L[ℂ] H := fun idx a ↦
    if h : idx.1 < nX then E_T ⟨idx.1, h⟩ a
    else if ha : a.1 < 3 then P ⟨a.1, ha⟩ else 0
  have hEall_mem (idx : Fin (nX + 1)) (a : Fin m) : E_all idx a ∈ N := by
    dsimp [E_all]; split_ifs
    · exact hET_mem _ a
    · exact hP_mem _
    · exact zero_mem N
  have hEall_pvm : CStarAlgebra.IsCompletePVMSystem H E_all := by
    refine ⟨fun idx a ↦ ?_, fun idx a₁ a₂ hne ↦ ?_, fun idx ↦ ?_⟩
    · dsimp [E_all]; split_ifs
      · exact (hET_pvm _).1 () a
      · exact hP_pvm.1 () _
      · exact ⟨by simp [IsIdempotentElem], by simp [IsSelfAdjoint]⟩
    · dsimp [E_all]; split_ifs with h h1 h2
      · exact (hET_pvm _).2.1 () a₁ a₂ hne
      · refine hP_pvm.2.1 () ⟨a₁.1, h1⟩ ⟨a₂.1, h2⟩ fun heq ↦ hne (Fin.ext ?_)
        simpa using congrArg Fin.val heq
      · simp
      · simp
      · simp
    · dsimp [E_all]; split_ifs with h
      · exact (hET_pvm _).2.2 ()
      · have hsum : ∑ a : Fin m, (if ha : a.1 < 3 then P ⟨a.1, ha⟩ else 0) =
            ∑ i : Fin 3, P i := by
          let emb : Fin 3 → Fin m := fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 hm_ge3⟩
          have hemb : Function.Injective emb := fun i j hij ↦
            Fin.ext (by simpa [emb] using congrArg Fin.val hij)
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
          · rw [Finset.sum_image (fun _ _ _ _ h ↦ hemb h)]
            exact Finset.sum_congr rfl fun i _ ↦ by simp [emb, i.2]
          · intro a _ ha
            have hge : ¬ a.1 < 3 := fun hlt ↦ ha (Finset.mem_image.mpr
              ⟨⟨a.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            simp [hge]
        rw [hsum]; exact hP_pvm.2.2 ()
  let M_scale : ℝ := (m : ℝ) ^ 2 * R ^ 4
  let γ : ℝ := min 1 (min (δ / (4 * M_scale)) ((δ / (2 * M_scale)) ^ 2))
  have hγ_pos : 0 < γ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hγ_le_one : γ ≤ 1 := min_le_left _ _
  have hγ_le1 : γ ≤ δ / (4 * M_scale) := (min_le_right _ _).trans (min_le_left _ _)
  have hγ_le2 : γ ≤ (δ / (2 * M_scale)) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨K, hK, A, hAh, hApos, hAsum, hAproj_γ, hAcorr_γ⟩ :=
    tsirelson_raw_matrix_pvm hT N J hJ ξ hξ hcomm hsyn hm_ge1 E_all hEall_mem hEall_pvm
      hγ_pos hγ_le_one
  let idxP : Fin (nX + 1) := ⟨nX, Nat.lt_succ_self nX⟩
  let idxX : Fin nX → Fin (nX + 1) := fun x ↦ ⟨x.1, Nat.lt_succ_of_lt x.2⟩
  let emb3 : Fin 3 → Fin m := fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 hm_ge3⟩
  let wQ : Fin 3 → Fin m → ℝ := fun i a ↦
    if i.1 = 0 then (if a = emb3 0 ∨ ¬ a.1 < 3 then 1 else 0)
    else (if a = emb3 i then 1 else 0)
  let Q : Fin 3 → Matrix (Fin K) (Fin K) ℂ := fun i ↦
    ∑ a : Fin m, Complex.ofReal (wQ i a) • A idxP a
  let Ψ : Fin nX → Matrix (Fin K) (Fin K) ℂ := fun x ↦
    ∑ a : Fin m, Complex.ofReal (c x a) • A (idxX x) a
  let Ψ₂ : Fin nX → Matrix (Fin K) (Fin K) ℂ := fun x ↦
    ∑ a : Fin m, Complex.ofReal (c x a ^ 2) • A (idxX x) a
  have hEall_X (x : Fin nX) (a : Fin m) : E_all (idxX x) a = E_T x a := by
    dsimp [E_all, idxX]; simp [x.2]
  have hEall_P_lt (i : Fin 3) : E_all idxP (emb3 i) = P i := by
    dsimp [E_all, idxP, emb3]; simp [i.2]
  have hEall_P_ge (a : Fin m) (ha : ¬ a.1 < 3) : E_all idxP a = 0 := by
    dsimp [E_all, idxP]; simp [ha]
  have hA_le_one_quad (x : Fin (nX + 1)) (a : Fin m) (v : Fin K → ℂ) :
      (star v ⬝ᵥ (A x a *ᵥ v)).re ≤ ∑ r : Fin K, ‖v r‖ ^ 2 := by
    have hsum : ∑ b : Fin m, (star v ⬝ᵥ (A x b *ᵥ v)).re = ∑ r : Fin K, ‖v r‖ ^ 2 := by
      rw [← Complex.re_sum]
      have hs : ∑ b : Fin m, star v ⬝ᵥ (A x b *ᵥ v) = star v ⬝ᵥ ((∑ b : Fin m, A x b) *ᵥ v) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
      rw [hs, hAsum x, Matrix.one_mulVec, dotProduct, Complex.re_sum]
      exact Finset.sum_congr rfl fun r _ ↦ re_conj_mul_self' (v r)
    rw [← hsum]; exact Finset.single_le_sum (fun b _ ↦ hApos x b v) (Finset.mem_univ a)
  have hm2γ : (m : ℝ) ^ 2 * γ ≤ δ / 4 := by
    have hm2_le : (m : ℝ) ^ 2 ≤ M_scale := by
      dsimp [M_scale]; nlinarith [one_le_pow₀ (n := 4) hR_ge1, sq_nonneg (m : ℝ)]
    calc (m : ℝ) ^ 2 * γ ≤ M_scale * (δ / (4 * M_scale)) :=
          mul_le_mul hm2_le hγ_le1 hγ_pos.le (by positivity)
      _ = δ / 4 := by field_simp [(by positivity : M_scale ≠ 0)]
  obtain ⟨hE_wQ, hwQ_sum, hQ_h, hQ_pos, hQ_norm, hQ_sum, hQ_proj, hQ_corr⟩ :=
    build_approx_three_pvm hm_ge3 ξ (A idxP) (E_all idxP) P hP_pvm hEall_P_lt hEall_P_ge
      (hAh idxP) (hApos idxP) (hAsum idxP) hδ hm2γ (hAcorr_γ idxP idxP)
  have hlin_corr (x y : Fin (nX + 1)) (u v : Fin m → ℝ) :=
    pvm_linear_corr_bound ξ (A x) (A y) (E_all x) (E_all y) u v (hAcorr_γ x y)
  have hΨ_h (x : Fin nX) : (Ψ x).IsHermitian ∧ (Ψ₂ x).IsHermitian := by
    constructor
    · rw [Matrix.IsHermitian]; dsimp [Ψ]; rw [Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by simp [Matrix.conjTranspose_smul, (hAh _ a).eq]
    · rw [Matrix.IsHermitian]; dsimp [Ψ₂]; rw [Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by simp [Matrix.conjTranspose_smul, (hAh _ a).eq]
  have hΨ_norm (x : Fin nX) : ‖CStarMatrix.ofMatrix (Ψ x)‖ ≤ ‖T x‖ := by
    refine cstarMatrix_norm_le_of_abs_quad_le (hΨ_h x).1 (norm_nonneg (T x)) fun u ↦ ?_
    have hq : (star u ⬝ᵥ (Ψ x *ᵥ u)).re =
        ∑ a : Fin m, c x a * (star u ⬝ᵥ (A (idxX x) a *ᵥ u)).re := by
      have h1 : Ψ x = ∑ a : Fin m, ((c x a : ℂ)) • A (idxX x) a := rfl
      rw [h1, dot_sum_smul, Complex.re_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hsum_u : ∑ a : Fin m, (star u ⬝ᵥ (A (idxX x) a *ᵥ u)).re = ∑ r : Fin K, ‖u r‖ ^ 2 := by
      rw [← Complex.re_sum]
      have hs : ∑ a : Fin m, star u ⬝ᵥ (A (idxX x) a *ᵥ u) =
          star u ⬝ᵥ ((∑ a : Fin m, A (idxX x) a) *ᵥ u) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.sum_comm]
      rw [hs, hAsum (idxX x), Matrix.one_mulVec, dotProduct, Complex.re_sum]
      exact Finset.sum_congr rfl fun r _ ↦ re_conj_mul_self' (u r)
    rw [hq, ← hsum_u, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hApos (idxX x) a u)]
    exact mul_le_mul_of_nonneg_right (hc_le x a) (hApos (idxX x) a u)
  have hΨ_sq (x : Fin nX) :
      Real.sqrt (matrixTracialL2NormSq (CStarMatrix.ofMatrix (Ψ x * Ψ x - Ψ₂ x))) ≤ δ := by
    have h1 := approx_pvm_sq_l2_bound hK (A (idxX x)) (c x) (by linarith : (0 : ℝ) ≤ R)
      (hAh (idxX x)) (hApos (idxX x)) (hA_le_one_quad (idxX x)) (hAsum (idxX x))
      (hAproj_γ (idxX x)) (fun a ↦ (hc_le x a).trans (hT_le_R x))
    calc Real.sqrt (matrixTracialL2NormSq (CStarMatrix.ofMatrix (Ψ x * Ψ x - Ψ₂ x)))
        ≤ (m : ℝ) ^ 2 * R ^ 2 * Real.sqrt γ := h1
      _ ≤ M_scale * Real.sqrt γ := by
          dsimp [M_scale]
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          have h1' : 1 ≤ R ^ 2 := one_le_pow₀ hR_ge1
          have : R ^ 2 ≤ R ^ 4 := by nlinarith
          nlinarith [sq_nonneg (m : ℝ)]
      _ ≤ M_scale * (δ / (2 * M_scale)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc Real.sqrt γ ≤ Real.sqrt ((δ / (2 * M_scale)) ^ 2) := Real.sqrt_le_sqrt hγ_le2
            _ = δ / (2 * M_scale) := Real.sqrt_sq (by positivity)
      _ = δ / 2 := by field_simp [(by positivity : M_scale ≠ 0)]
      _ ≤ δ := by linarith
  obtain ⟨hΨΨ, hΨΨ₂, hΨ₂Ψ₂, hQΨ, hQΨ₂⟩ :=
    spectral_pvm_five_corrs hm_ge1 ξ hξ T P hP_pvm E_all hEall_pvm A c wQ hR_ge1 hT_le_R hc_le
      (fun x ↦ by
        have heq : ∑ a : Fin m, (c x a : ℂ) • E_all (idxX x) a =
            ∑ a : Fin m, (c x a : ℂ) • E_T x a :=
          Finset.sum_congr rfl fun a _ ↦ by rw [hEall_X]
        rw [heq]; exact hET_norm x)
      hE_wQ hwQ_sum hγ_pos hδ hγ_le1 hspec_err hAcorr_γ
  exact ⟨K, hK, Q, Ψ, Ψ₂, hQ_h, hQ_pos, hQ_norm, hQ_sum, hQ_proj, hQ_corr,
    hΨ_h, hΨ_norm, hΨ_sq, hΨΨ, hΨΨ₂, hΨ₂Ψ₂, hQΨ, hQΨ₂⟩

end TsirelsonPVMExtraction

end VonNeumannAlgebra
