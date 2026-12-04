module

public import PaperLib.Analysis.OperatorAlgebraClassification.QuantumCorrelations

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Matrix Frobenius/Operator Norms, Powers–Størmer, and Connes Layer-Cake

This module provides finite-dimensional matrix Hilbert–Schmidt (`frobNormSq`) and operator-norm
bounds for `CStarMatrix`, a matrix Powers–Størmer commutator inequality, and the Connes layer-cake
block-diagonal extraction producing an exact POVM in a single matrix algebra `M_K(ℂ)` from an
almost-synchronous bipartite finite-dimensional PVM strategy.

## Main declarations

* `VonNeumannAlgebra.frobNormSq`, `VonNeumannAlgebra.frobNormSq_mul_left_le`,
  `VonNeumannAlgebra.frobNormSq_mul_right_le`: Frobenius norm and operator-norm bounds.
* `VonNeumannAlgebra.cstarMatrix_opNorm_le_iff`,
  `VonNeumannAlgebra.cstarMatrix_norm_le_one_of_proj`,
  `VonNeumannAlgebra.cstarMatrix_norm_le_one_of_pos_le`: `CStarMatrix` operator-norm bounds.
* `VonNeumannAlgebra.connes_layer_cake_block_diagonal`: Connes layer-cake block-diagonal
  extraction turning an almost-synchronous bipartite PVM strategy into an almost-projective
  exact POVM in a single tracial matrix algebra `M_K(ℂ)`.
-/

public section
noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix BigOperators

namespace VonNeumannAlgebra

section MatrixL2AndOpNorm

/-- Squared Frobenius (unnormalized Hilbert–Schmidt) norm `∑ i j, ‖M i j‖^2`. -/
def frobNormSq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) : ℝ :=
  ∑ i : m, ∑ j : n, ‖M i j‖ ^ 2

/-- Definitional unfolding of `frobNormSq M` as the sum of squared entry norms. -/
lemma frobNormSq_def {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
    frobNormSq M = ∑ i : m, ∑ j : n, ‖M i j‖ ^ 2 := by rfl

/-- The squared Frobenius norm `frobNormSq M` is nonnegative. -/
lemma frobNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
    0 ≤ frobNormSq M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The squared Frobenius norm is invariant under conjugate transposition. -/
lemma frobNormSq_conjTranspose {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
    frobNormSq Mᴴ = frobNormSq M := by
  rw [frobNormSq_def, frobNormSq_def, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp [Matrix.conjTranspose_apply]

private lemma re_conj_mul_self (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma re_mul_conj_self (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  rw [mul_comm, re_conj_mul_self]

private lemma trace_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α α ℂ) (e : β ≃ α) : (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e fun i ↦ M i i

/-- The squared Frobenius norm of `M` equals the real part of `(Mᴴ * M).trace`. -/
lemma frobNormSq_eq_trace_conjTranspose_mul {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) : (Mᴴ * M).trace.re = frobNormSq M := by
  rw [frobNormSq_def, Matrix.trace, Complex.re_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ re_conj_mul_self (M i j)

/-- The squared Frobenius norm of `M` equals the real part of `(M * Mᴴ).trace`. -/
lemma frobNormSq_eq_trace_mul_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) : (M * Mᴴ).trace.re = frobNormSq M := by
  simpa [frobNormSq_conjTranspose] using frobNormSq_eq_trace_conjTranspose_mul Mᴴ

/-- Scaling a matrix by `c : ℂ` scales its squared Frobenius norm by `‖c‖ ^ 2`. -/
lemma frobNormSq_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℂ) (M : Matrix m n ℂ) :
    frobNormSq (c • M) = ‖c‖ ^ 2 * frobNormSq M := by
  simp only [frobNormSq_def, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

/-- Parallelogram-type upper bound `frobNormSq (A + B) ≤ 2 * frobNormSq A + 2 * frobNormSq B`. -/
lemma frobNormSq_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    frobNormSq (A + B) ≤ 2 * frobNormSq A + 2 * frobNormSq B := by
  rw [frobNormSq_def, frobNormSq_def, frobNormSq_def]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (A i j) (B i j)) 2
  rw [Matrix.add_apply]; nlinarith [sq_nonneg (‖A i j‖ - ‖B i j‖)]

/-- Parallelogram-type upper bound `frobNormSq (A - B) ≤ 2 * frobNormSq A + 2 * frobNormSq B`. -/
lemma frobNormSq_sub_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    frobNormSq (A - B) ≤ 2 * frobNormSq A + 2 * frobNormSq B := by
  simpa [sub_eq_add_neg, frobNormSq_def] using frobNormSq_add_le A (-B)

/-- Triangle inequality for the Frobenius norm `Real.sqrt (frobNormSq ·)`. -/
lemma sqrt_frobNormSq_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    Real.sqrt (frobNormSq (A + B)) ≤ Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B) := by
  have h1 : frobNormSq (A + B) ≤
      frobNormSq A + frobNormSq B + 2 * ∑ p : m × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := by
    rw [frobNormSq_def, frobNormSq_def, frobNormSq_def, Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (A i j) (B i j)) 2
    rw [Matrix.add_apply]; linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (m × n))
    (fun p ↦ ‖A p.1 p.2‖) (fun p ↦ ‖B p.1 p.2‖)
  rw [show ∑ p : m × n, ‖A p.1 p.2‖ ^ 2 = frobNormSq A from Fintype.sum_prod_type _,
      show ∑ p : m × n, ‖B p.1 p.2‖ ^ 2 = frobNormSq B from Fintype.sum_prod_type _] at hcs
  have hcross : ∑ p : m × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ ≤
      Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by
    refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (frobNormSq_nonneg A), Real.sq_sqrt (frobNormSq_nonneg B)]; exact hcs
  refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
  rw [Real.sq_sqrt (frobNormSq_nonneg _), add_sq, Real.sq_sqrt (frobNormSq_nonneg A),
    Real.sq_sqrt (frobNormSq_nonneg B)]; linarith

/-- Cauchy–Schwarz inequality for the Hilbert–Schmidt inner product `(Aᴴ * B).trace`. -/
lemma norm_trace_conjTranspose_mul_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    ‖(Aᴴ * B).trace‖ ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by
  have h1 : ‖(Aᴴ * B).trace‖ ≤ ∑ p : m × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := by
    rw [Matrix.trace, Fintype.sum_prod_type, Finset.sum_comm]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by simp))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (m × n))
    (fun p ↦ ‖A p.1 p.2‖) (fun p ↦ ‖B p.1 p.2‖)
  rw [show ∑ p : m × n, ‖A p.1 p.2‖ ^ 2 = frobNormSq A from Fintype.sum_prod_type _,
      show ∑ p : m × n, ‖B p.1 p.2‖ ^ 2 = frobNormSq B from Fintype.sum_prod_type _] at hcs
  have hsq : ‖(Aᴴ * B).trace‖ ^ 2 ≤ (Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (frobNormSq_nonneg A), Real.sq_sqrt (frobNormSq_nonneg B)]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp hsq

private lemma clm_euclideanSpace_apply {n : Type*} [Fintype n] [DecidableEq n]
    (T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) (v : EuclideanSpace ℂ n) (i : n) :
    T v i = ∑ j : n, v j * T (PiLp.single 2 j 1) i := by
  have hv : v = ∑ j : n, v j • PiLp.single 2 j (1 : ℂ) := by
    ext k; rw [WithLp.ofLp_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [PiLp.smul_apply, Ne.symm hjk]) (by simp)]
    simp [PiLp.smul_apply]
  conv_lhs => rw [hv, map_sum]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, PiLp.smul_apply, smul_eq_mul]

private def euclideanCLMEquivCStarMatrix (n : Type*) [Fintype n] [DecidableEq n] :
    (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) ≃⋆ₐ[ℂ] CStarMatrix n n ℂ where
  toFun T := CStarMatrix.ofMatrix (Matrix.of fun i j ↦ T (PiLp.single 2 j (1 : ℂ)) i)
  invFun M := LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanLin (CStarMatrix.ofMatrix.symm M))
  left_inv T := by
    ext v i; change ((Matrix.of fun r s ↦ T (PiLp.single 2 s 1) r) *ᵥ v.ofLp) i = T v i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    conv_rhs => rw [clm_euclideanSpace_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  right_inv M := by
    ext i j
    change (CStarMatrix.ofMatrix.symm M *ᵥ (PiLp.single 2 j (1 : ℂ) :
      EuclideanSpace ℂ n).ofLp) i = M i j
    simp only [Matrix.mulVec, dotProduct, PiLp.ofLp_single]
    rw [Finset.sum_eq_single j (fun r _ hr ↦ by simp [Pi.single_eq_of_ne hr]) (by simp)]; simp
  map_mul' T S := by
    ext i j; change (T (S (PiLp.single 2 j 1))) i =
      ∑ r : n, T (PiLp.single 2 r 1) i * S (PiLp.single 2 j 1) r
    rw [clm_euclideanSpace_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  map_add' _ _ := by ext i j; rfl
  map_smul' _ _ := by ext i j; rfl
  map_star' T := by
    ext i j; change (star T (PiLp.single 2 j 1)) i = star (T (PiLp.single 2 i 1) j)
    have hs (v : EuclideanSpace ℂ n) (r : n) : v r = ⟪PiLp.single 2 r 1, v⟫_ℂ := by
      rw [EuclideanSpace.inner_single_left]; simp
    rw [hs, hs, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      RCLike.star_def, inner_conj_symm]

/-- Characterization of `‖CStarMatrix.ofMatrix A‖ ≤ C` by the $\ell^2$-norm bound on `A *ᵥ x`. -/
lemma cstarMatrix_opNorm_le_iff {n : Type*} [Fintype n] (A : Matrix n n ℂ) {C : ℝ} (hC : 0 ≤ C) :
    ‖CStarMatrix.ofMatrix A‖ ≤ C ↔
      ∀ x : n → ℂ, ∑ i : n, ‖(A *ᵥ x) i‖ ^ 2 ≤ C ^ 2 * ∑ i : n, ‖x i‖ ^ 2 := by
  classical
  let e := euclideanCLMEquivCStarMatrix n
  have hle1 : ‖CStarMatrix.ofMatrix A‖ ≤ ‖e.symm (CStarMatrix.ofMatrix A)‖ := by
    simpa using NonUnitalStarAlgHom.norm_apply_le e.toNonUnitalStarAlgHom
      (e.symm (CStarMatrix.ofMatrix A))
  have hle2 : ‖e.symm (CStarMatrix.ofMatrix A)‖ ≤ ‖CStarMatrix.ofMatrix A‖ :=
    NonUnitalStarAlgHom.norm_apply_le e.symm.toNonUnitalStarAlgHom (CStarMatrix.ofMatrix A)
  have hnorm : ‖CStarMatrix.ofMatrix A‖ = ‖e.symm (CStarMatrix.ofMatrix A)‖ :=
    le_antisymm hle1 hle2
  have heval (v : EuclideanSpace ℂ n) (i : n) :
      (e.symm (CStarMatrix.ofMatrix A) v).ofLp i = (A *ᵥ v.ofLp) i := rfl
  rw [hnorm, ContinuousLinearMap.opNorm_le_iff hC]
  constructor
  · intro h x
    have hx := h (WithLp.toLp 2 x)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hx 2
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hsq
    simpa only [heval] using hsq
  · intro h x
    have hsq : ‖e.symm (CStarMatrix.ofMatrix A) x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simpa only [heval] using h x.ofLp
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hsq

/-- Left multiplication by `A` scales `frobNormSq B` by at most `‖CStarMatrix.ofMatrix A‖ ^ 2`. -/
lemma frobNormSq_mul_left_le {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) :
    frobNormSq (A * B) ≤ ‖CStarMatrix.ofMatrix A‖ ^ 2 * frobNormSq B := by
  have hcol := (cstarMatrix_opNorm_le_iff A (norm_nonneg _)).mp le_rfl
  rw [frobNormSq_def, frobNormSq_def, Finset.sum_comm, Finset.mul_sum]
  conv_rhs => rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ by
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hcol (fun i ↦ B i j)

/-- Right multiplication by `A` scales `frobNormSq B` by at most `‖CStarMatrix.ofMatrix A‖ ^ 2`. -/
lemma frobNormSq_mul_right_le {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℂ) (A : Matrix n n ℂ) :
    frobNormSq (B * A) ≤ frobNormSq B * ‖CStarMatrix.ofMatrix A‖ ^ 2 := by
  have h := frobNormSq_mul_left_le Aᴴ Bᴴ
  rw [← Matrix.conjTranspose_mul, frobNormSq_conjTranspose, frobNormSq_conjTranspose] at h
  have hstar : ‖CStarMatrix.ofMatrix Aᴴ‖ = ‖CStarMatrix.ofMatrix A‖ := norm_star _
  rwa [hstar, mul_comm] at h

/-- A diagonal matrix with entry norms at most `C` has `CStarMatrix` operator norm at most `C`. -/
lemma cstarMatrix_norm_diagonal_le {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℂ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ i, ‖d i‖ ≤ C) :
    ‖CStarMatrix.ofMatrix (Matrix.diagonal d)‖ ≤ C := by
  rw [cstarMatrix_opNorm_le_iff _ hC]; intro x; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Matrix.mulVec_diagonal, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd i) 2) (sq_nonneg _)

/-- An isometric matrix (`Uᴴ * U = 1`) has `CStarMatrix` operator norm at most `1`. -/
lemma cstarMatrix_norm_isometry_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) : ‖CStarMatrix.ofMatrix U‖ ≤ 1 := by
  rw [cstarMatrix_opNorm_le_iff _ zero_le_one]; intro x; rw [one_pow, one_mul]
  have h : ∑ i : n, ‖(U *ᵥ x) i‖ ^ 2 = ∑ i : n, ‖x i‖ ^ 2 := by
    rw [← Complex.ofReal_inj]
    have hnorm (v : n → ℂ) : ((∑ i : n, ‖v i‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
      simp [dotProduct, Complex.conj_mul', Complex.ofReal_sum]
    rw [hnorm, hnorm, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      hU, Matrix.vecMul_one]
  exact h.le

/-- Conjugation by a unitary matrix preserves the `CStarMatrix` operator norm. -/
lemma cstarMatrix_norm_conj_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (A : Matrix n n ℂ) :
    ‖CStarMatrix.ofMatrix (U * A * Uᴴ)‖ = ‖CStarMatrix.ofMatrix A‖ := by
  have hle (V : Matrix n n ℂ) (hV : Vᴴ * V = 1) (hVh : V * Vᴴ = 1) (B : Matrix n n ℂ) :
      ‖CStarMatrix.ofMatrix (V * B * Vᴴ)‖ ≤ ‖CStarMatrix.ofMatrix B‖ := by
    have h1 := cstarMatrix_norm_isometry_le_one hV
    have h2 : ‖CStarMatrix.ofMatrix Vᴴ‖ ≤ 1 :=
      cstarMatrix_norm_isometry_le_one (by simpa using hVh)
    calc ‖CStarMatrix.ofMatrix (V * B * Vᴴ)‖
        = ‖CStarMatrix.ofMatrix V * CStarMatrix.ofMatrix B * CStarMatrix.ofMatrix Vᴴ‖ := rfl
      _ ≤ ‖CStarMatrix.ofMatrix V‖ * ‖CStarMatrix.ofMatrix B‖ * ‖CStarMatrix.ofMatrix Vᴴ‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖CStarMatrix.ofMatrix B‖ * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2
            (norm_nonneg _) (by positivity)
      _ = ‖CStarMatrix.ofMatrix B‖ := by ring
  refine le_antisymm (hle U hUl hUr A) ?_
  have hinv := hle Uᴴ (by simpa using hUr) (by simpa using hUl) (U * A * Uᴴ)
  have h2 : Uᴴ * (U * A * Uᴴ) * (Uᴴ)ᴴ = A := by
    rw [Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUl,
      Matrix.one_mul, Matrix.mul_assoc, hUl, Matrix.mul_one]
  rwa [h2] at hinv

/-- Conjugation by a matrix satisfying `U * Uᴴ = 1` preserves `frobNormSq`. -/
lemma frobNormSq_conj_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hUr : U * Uᴴ = 1) (A : Matrix n n ℂ) :
    frobNormSq (Uᴴ * A * U) = frobNormSq A := by
  rw [← frobNormSq_eq_trace_conjTranspose_mul, ← frobNormSq_eq_trace_conjTranspose_mul]
  congr 1
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc (Uᴴ * (Aᴴ * U) * (Uᴴ * A * U)).trace
      = (Uᴴ * Aᴴ * (U * Uᴴ) * A * U).trace := by simp [Matrix.mul_assoc]
    _ = (Uᴴ * (Aᴴ * A) * U).trace := by rw [hUr, Matrix.mul_one]; simp [Matrix.mul_assoc]
    _ = (Aᴴ * A).trace := by rw [Matrix.trace_mul_cycle, hUr, Matrix.one_mul]

/-- An orthogonal projection (`P.IsHermitian`, `P * P = P`) has operator norm at most `1`. -/
lemma cstarMatrix_norm_le_one_of_proj {n : Type*} [Fintype n]
    {P : Matrix n n ℂ} (hPh : P.IsHermitian) (hP2 : P * P = P) :
    ‖CStarMatrix.ofMatrix P‖ ≤ 1 := by
  classical
  rw [cstarMatrix_opNorm_le_iff _ zero_le_one]; intro x; rw [one_pow, one_mul]
  have hpos : 0 ≤ ∑ i : n, ‖((1 - P) *ᵥ x) i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hpyth : ∑ i : n, ‖(P *ᵥ x) i‖ ^ 2 + ∑ i : n, ‖((1 - P) *ᵥ x) i‖ ^ 2 =
      ∑ i : n, ‖x i‖ ^ 2 := by
    rw [← Complex.ofReal_inj, Complex.ofReal_add]
    have hnorm (v : n → ℂ) : ((∑ i : n, ‖v i‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
      simp [dotProduct, Complex.conj_mul', Complex.ofReal_sum]
    rw [hnorm, hnorm, hnorm]
    have h1 : star (P *ᵥ x) ⬝ᵥ (P *ᵥ x) = star x ⬝ᵥ (P *ᵥ x) := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hPh.eq, hP2,
        ← Matrix.dotProduct_mulVec]
    have h2 : star ((1 - P) *ᵥ x) ⬝ᵥ ((1 - P) *ᵥ x) = star x ⬝ᵥ ((1 - P) *ᵥ x) := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh.eq]
      have hidem : (1 - P) * (1 - P) = 1 - P := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.one_mul,
          Matrix.mul_one, hP2]
        abel
      rw [hidem, ← Matrix.dotProduct_mulVec]
    rw [h1, h2, ← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
  linarith

private lemma isHermitian_spectral_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
      (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA.spectral_theorem

private lemma fin_castLE_sum {dA : ℕ} (k : Fin dA) (f : Fin dA → ℝ) :
    ∑ i : Fin (k.1 + 1), f (Fin.castLE k.2 i) = ∑ i : Fin dA, if i.1 ≤ k.1 then f i else 0 := by
  have hinj : Function.Injective (Fin.castLE k.2 : Fin (k.1 + 1) → Fin dA) :=
    Fin.castLE_injective k.2
  rw [← Finset.sum_image (fun _ _ _ _ h ↦ hinj h), ← Finset.sum_filter]
  congr 1; ext q; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; exact Nat.lt_succ_iff.mp i.2,
    fun hq ↦ ⟨⟨q.1, Nat.lt_succ_of_le hq⟩, Fin.ext rfl⟩⟩

end MatrixL2AndOpNorm

section PowersStormerAndLayerCake

private lemma powers_stormer_commutator {dA dB : ℕ} (V : Matrix (Fin dA) (Fin dB) ℂ)
    (hV : frobNormSq V = 1)
    {E : Matrix (Fin dA) (Fin dA) ℂ} (hEh : E.IsHermitian) (hE2 : E * E = E)
    {F : Matrix (Fin dB) (Fin dB) ℂ} (hFh : F.IsHermitian) (hF2 : F * F = F)
    {U : Matrix (Fin dA) (Fin dA) ℂ} {lam : Fin dA → ℝ}
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (hlam_nn : ∀ i, 0 ≤ lam i)
    (hdiag : Uᴴ * (V * Vᴴ) * U = Matrix.diagonal (fun i ↦ (lam i : ℂ))) :
    let sqρ : Matrix (Fin dA) (Fin dA) ℂ :=
      U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i) : ℂ)) * Uᴴ
    frobNormSq (E * sqρ - sqρ * E) ≤ Real.sqrt (frobNormSq (E * V - V * Fᵀ)) := by
  intro sqρ
  have hsqρ_h : sqρ.IsHermitian := by
    rw [Matrix.IsHermitian]; simp only [sqρ, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have hsqρ_sq : sqρ * sqρ = V * Vᴴ := by
    have hρ : V * Vᴴ = U * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uᴴ := by
      rw [← hdiag, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUr, Matrix.one_mul, Matrix.mul_assoc,
        hUr, Matrix.mul_one]
    rw [hρ]; dsimp only [sqρ]
    calc U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i) : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i) : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i ↦ (Real.sqrt (lam i) : ℂ)) * (Uᴴ * U) *
          Matrix.diagonal (fun i ↦ (Real.sqrt (lam i) : ℂ))) * Uᴴ := by simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uᴴ := by
          rw [hUl, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j; by_cases hij : i = j
          · subst hij; simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam_nn i)]
          · simp [hij]
  have hsqρ_pos (v : Fin dA → ℂ) : 0 ≤ (star v ⬝ᵥ (sqρ *ᵥ v)).re := by
    let w := Uᴴ *ᵥ v
    have h1 : star v ⬝ᵥ (sqρ *ᵥ v) =
        ∑ i : Fin dA, ((Real.sqrt (lam i) : ℂ) * (star (w i) * w i)) := by
      have hw_star : star v ᵥ* U = star w := by
        dsimp [w]; rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      dsimp only [sqρ]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hw_star]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, w]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, re_conj_mul_self]
    exact mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  let U_E : Matrix (Fin dA) (Fin dA) ℂ := (2 : ℂ) • E - 1
  let U_F : Matrix (Fin dB) (Fin dB) ℂ := (2 : ℂ) • Fᵀ - 1
  have hUE_h : U_Eᴴ = U_E := by
    simp [U_E, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hEh.eq]
  have hUE_sq : U_E * U_E = 1 := by
    dsimp [U_E]; rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hE2, smul_smul]; ext i j; simp; ring
  have hUF_h : U_Fᴴ = U_F := by
    have hFth : (Fᵀ)ᴴ = Fᵀ := by
      ext i j; simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
      simpa [Matrix.conjTranspose_apply] using congrArg (fun M : Matrix _ _ ℂ ↦ M j i) hFh.eq
    simp [U_F, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hFth]
  have hUF_sq : U_F * U_F = 1 := by
    have hFt2 : Fᵀ * Fᵀ = Fᵀ := by rw [← Matrix.transpose_mul, hF2]
    dsimp [U_F]; rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hFt2, smul_smul]; ext i j; simp; ring
  have hUE_norm : ‖CStarMatrix.ofMatrix U_E‖ ≤ 1 :=
    cstarMatrix_norm_isometry_le_one (by rw [hUE_h, hUE_sq])
  have hUF_norm : ‖CStarMatrix.ofMatrix U_F‖ ≤ 1 :=
    cstarMatrix_norm_isometry_le_one (by rw [hUF_h, hUF_sq])
  let Y : Matrix (Fin dA) (Fin dA) ℂ := U_E * sqρ * U_E
  let D : Matrix (Fin dA) (Fin dA) ℂ := Y - sqρ
  have hY_h : Y.IsHermitian := by
    rw [Matrix.IsHermitian]; simp [Y, Matrix.conjTranspose_mul, hUE_h, hsqρ_h.eq, Matrix.mul_assoc]
  have hY_pos (v : Fin dA → ℂ) : 0 ≤ (star v ⬝ᵥ (Y *ᵥ v)).re := by
    have h1 : star v ⬝ᵥ (Y *ᵥ v) = star (U_E *ᵥ v) ⬝ᵥ (sqρ *ᵥ (U_E *ᵥ v)) := by
      have hst : star v ᵥ* U_E = star (U_E *ᵥ v) := by rw [Matrix.star_mulVec, hUE_h]
      dsimp only [Y]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        hst]
    rw [h1]; exact hsqρ_pos (U_E *ᵥ v)
  have hD_h : D.IsHermitian := hY_h.sub hsqρ_h
  let UD : Matrix (Fin dA) (Fin dA) ℂ := hD_h.eigenvectorUnitary
  let d := hD_h.eigenvalues
  have hUD_l : UDᴴ * UD = 1 := Matrix.mem_unitaryGroup_iff'.mp hD_h.eigenvectorUnitary.2
  have hUD_r : UD * UDᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hD_h.eigenvectorUnitary.2
  have hD_spec : D = UD * Matrix.diagonal (RCLike.ofReal ∘ d) * UDᴴ := isHermitian_spectral_eq hD_h
  let sgn : Fin dA → ℂ := fun i ↦ if 0 ≤ d i then 1 else -1
  let S : Matrix (Fin dA) (Fin dA) ℂ := UD * Matrix.diagonal sgn * UDᴴ
  have hS_norm : ‖CStarMatrix.ofMatrix S‖ ≤ 1 := by
    rw [cstarMatrix_norm_conj_unitary hUD_l hUD_r]
    exact cstarMatrix_norm_diagonal_le sgn zero_le_one fun i ↦ by dsimp [sgn]; split_ifs <;> simp
  have hdiag_sgn_d : Matrix.diagonal sgn * Matrix.diagonal (RCLike.ofReal ∘ d) =
      Matrix.diagonal (fun i ↦ ((|d i| : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i
    dsimp [sgn]; by_cases h0 : 0 ≤ d i
    · simp [h0, abs_of_nonneg h0]
    · simp [h0, abs_of_neg (lt_of_not_ge h0)]
  have hdiag_d_sgn : Matrix.diagonal (RCLike.ofReal ∘ d) * Matrix.diagonal sgn =
      Matrix.diagonal (fun i ↦ ((|d i| : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal, show (fun i ↦ (RCLike.ofReal ∘ d) i * sgn i) =
      fun i ↦ sgn i * (RCLike.ofReal ∘ d) i from funext fun _ ↦ mul_comm _ _,
      ← Matrix.diagonal_mul_diagonal, hdiag_sgn_d]
  have hSD : S * D = UD * Matrix.diagonal (fun i ↦ ((|d i| : ℝ) : ℂ)) * UDᴴ := by
    calc S * D = UD * (Matrix.diagonal sgn * (UDᴴ * UD) *
            Matrix.diagonal (RCLike.ofReal ∘ d)) * UDᴴ := by
          rw [hD_spec]; dsimp only [S]; simp only [Matrix.mul_assoc]
      _ = UD * Matrix.diagonal (fun i ↦ ((|d i| : ℝ) : ℂ)) * UDᴴ := by
          rw [hUD_l, Matrix.mul_one, hdiag_sgn_d]
  have hDS : D * S = S * D := by
    calc D * S = UD * (Matrix.diagonal (RCLike.ofReal ∘ d) * (UDᴴ * UD) *
            Matrix.diagonal sgn) * UDᴴ := by
          rw [hD_spec]; dsimp only [S]; simp only [Matrix.mul_assoc]
      _ = UD * Matrix.diagonal (fun i ↦ ((|d i| : ℝ) : ℂ)) * UDᴴ := by
          rw [hUD_l, Matrix.mul_one, hdiag_d_sgn]
      _ = S * D := hSD.symm
  have hPS_lb : frobNormSq D ≤ (S * (Y * Y - sqρ * sqρ)).trace.re := by
    have htr_eq : (S * (Y * Y - sqρ * sqρ)).trace = (S * D * (Y + sqρ)).trace := by
      have hid : Y * Y - sqρ * sqρ = D * (Y + sqρ) - (D * sqρ - sqρ * D) := by
        dsimp [D]; noncomm_ring
      have hcomm_tr : (S * (D * sqρ - sqρ * D)).trace = 0 := by
        rw [Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc S D sqρ,
          ← Matrix.mul_assoc S sqρ D, Matrix.trace_mul_comm (S * sqρ) D,
          ← Matrix.mul_assoc D S sqρ, hDS, sub_self]
      rw [hid, Matrix.mul_sub, Matrix.trace_sub, hcomm_tr, sub_zero, ← Matrix.mul_assoc]
    rw [htr_eq, hSD]
    have hrew : (UD * Matrix.diagonal (fun i ↦ ((|d i| : ℝ) : ℂ)) * UDᴴ * (Y + sqρ)).trace =
        (Matrix.diagonal (fun i ↦ ((|d i| : ℝ) : ℂ)) * (UDᴴ * (Y + sqρ) * UD)).trace := by
      rw [Matrix.mul_assoc UD, Matrix.mul_assoc UD, Matrix.trace_mul_comm UD]
      simp [Matrix.mul_assoc]
    rw [hrew]
    have hD_frob : frobNormSq D = ∑ i : Fin dA, d i ^ 2 := by
      have hdiagD : UDᴴ * D * UD = Matrix.diagonal (RCLike.ofReal ∘ d) := by
        rw [hD_spec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUD_l, Matrix.one_mul,
          Matrix.mul_assoc, hUD_l, Matrix.mul_one]
      rw [← frobNormSq_conj_unitary hUD_r D, hdiagD, frobNormSq_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji]) (by simp)]
      simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hD_frob, Matrix.trace, Complex.re_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.diagonal_mul]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    let u : Fin dA → ℂ := fun j ↦ UD j i
    have hu_mat (M : Matrix (Fin dA) (Fin dA) ℂ) : (UDᴴ * M * UD) i i = star u ⬝ᵥ (M *ᵥ u) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec, u,
        Finset.mul_sum, Finset.sum_mul, Pi.star_apply]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦
        Finset.sum_congr rfl fun s _ ↦ by ring
    have hDu : (star u ⬝ᵥ (D *ᵥ u)).re = d i := by
      rw [← hu_mat D, hD_spec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUD_l, Matrix.one_mul,
        Matrix.mul_assoc, hUD_l, Matrix.mul_one]; simp
    have hsum_re : ((UDᴴ * (Y + sqρ) * UD) i i).re =
        (star u ⬝ᵥ (Y *ᵥ u)).re + (star u ⬝ᵥ (sqρ *ᵥ u)).re := by
      rw [hu_mat, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
    have hsub_re : (star u ⬝ᵥ (Y *ᵥ u)).re - (star u ⬝ᵥ (sqρ *ᵥ u)).re = d i := by
      rw [← hDu]; dsimp [D]; rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
    have habs : |d i| ≤ ((UDᴴ * (Y + sqρ) * UD) i i).re := by
      rw [hsum_re, abs_le]; constructor <;> linarith [hY_pos u, hsqρ_pos u]
    rw [show d i ^ 2 = |d i| * |d i| by rw [← sq, sq_abs]]
    exact mul_le_mul_of_nonneg_left habs (abs_nonneg _)
  have hdiff_id : Y * Y - sqρ * sqρ =
      (U_E * V - V * U_F) * (Vᴴ * U_E) + (V * U_F) * (U_E * V - V * U_F)ᴴ := by
    have hY_sq : Y * Y = U_E * (V * Vᴴ) * U_E := by
      dsimp [Y]
      calc U_E * sqρ * U_E * (U_E * sqρ * U_E)
          = U_E * sqρ * (U_E * U_E) * sqρ * U_E := by simp [Matrix.mul_assoc]
        _ = U_E * (sqρ * sqρ) * U_E := by rw [hUE_sq, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = _ := by rw [hsqρ_sq]
    have hct : (U_E * V - V * U_F)ᴴ = Vᴴ * U_E - U_F * Vᴴ := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hUE_h, hUF_h]
    have h1 : V * U_F * (U_F * Vᴴ) = V * Vᴴ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc U_F, hUF_sq, Matrix.one_mul]
    have h2 : U_E * V * (Vᴴ * U_E) = U_E * (V * Vᴴ) * U_E := by simp [Matrix.mul_assoc]
    calc Y * Y - sqρ * sqρ
        = U_E * (V * Vᴴ) * U_E - V * Vᴴ := by rw [hY_sq, hsqρ_sq]
      _ = U_E * V * (Vᴴ * U_E) - V * U_F * (U_F * Vᴴ) := by rw [h1, h2]
      _ = (U_E * V - V * U_F) * (Vᴴ * U_E) + (V * U_F) * (Vᴴ * U_E - U_F * Vᴴ) := by
          rw [Matrix.sub_mul (U_E * V) (V * U_F) (Vᴴ * U_E),
            Matrix.mul_sub (V * U_F) (Vᴴ * U_E) (U_F * Vᴴ), sub_add_sub_cancel]
      _ = (U_E * V - V * U_F) * (Vᴴ * U_E) + (V * U_F) * (U_E * V - V * U_F)ᴴ := by rw [hct]
  have htr_ub : (S * (Y * Y - sqρ * sqρ)).trace.re ≤
      4 * Real.sqrt (frobNormSq (E * V - V * Fᵀ)) := by
    rw [hdiff_id, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    have hUV_frob : Real.sqrt (frobNormSq (U_E * V - V * U_F)) =
        2 * Real.sqrt (frobNormSq (E * V - V * Fᵀ)) := by
      have hUV : U_E * V - V * U_F = (2 : ℂ) • (E * V - V * Fᵀ) := by
        dsimp [U_E, U_F]; ext i j; simp [Matrix.sub_mul, Matrix.mul_sub]; ring
      rw [hUV, frobNormSq_smul, Complex.norm_ofNat, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have hterm1 : (S * ((U_E * V - V * U_F) * (Vᴴ * U_E))).trace.re ≤
        2 * Real.sqrt (frobNormSq (E * V - V * Fᵀ)) := by
      have h1 : (S * ((U_E * V - V * U_F) * (Vᴴ * U_E))).trace =
          ((U_E * V)ᴴ * (S * (U_E * V - V * U_F))).trace := by
        rw [Matrix.conjTranspose_mul, hUE_h, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
      rw [h1]
      have hf1 : frobNormSq (U_E * V) ≤ 1 := by
        have hsq1 : ‖CStarMatrix.ofMatrix U_E‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hUE_norm
        exact (frobNormSq_mul_left_le U_E V).trans (by rw [hV, mul_one]; exact hsq1)
      have hf2 : frobNormSq (S * (U_E * V - V * U_F)) ≤ frobNormSq (U_E * V - V * U_F) := by
        have hsqS : ‖CStarMatrix.ofMatrix S‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hS_norm
        exact (frobNormSq_mul_left_le S _).trans (mul_le_of_le_one_left (frobNormSq_nonneg _) hsqS)
      calc (((U_E * V)ᴴ * (S * (U_E * V - V * U_F))).trace).re
          ≤ ‖((U_E * V)ᴴ * (S * (U_E * V - V * U_F))).trace‖ := Complex.re_le_norm _
        _ ≤ Real.sqrt (frobNormSq (U_E * V)) *
              Real.sqrt (frobNormSq (S * (U_E * V - V * U_F))) :=
            norm_trace_conjTranspose_mul_le _ _
        _ ≤ 1 * Real.sqrt (frobNormSq (U_E * V - V * U_F)) :=
            mul_le_mul ((Real.sqrt_le_sqrt hf1).trans (by simp)) (Real.sqrt_le_sqrt hf2)
              (Real.sqrt_nonneg _) zero_le_one
        _ = 2 * Real.sqrt (frobNormSq (E * V - V * Fᵀ)) := by rw [one_mul, hUV_frob]
    have hterm2 : (S * ((V * U_F) * (U_E * V - V * U_F)ᴴ)).trace.re ≤
        2 * Real.sqrt (frobNormSq (E * V - V * Fᵀ)) := by
      have h1 : (S * ((V * U_F) * (U_E * V - V * U_F)ᴴ)).trace =
          ((U_E * V - V * U_F)ᴴ * (S * (V * U_F))).trace := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      rw [h1]
      have hf2 : frobNormSq (S * (V * U_F)) ≤ 1 := by
        have hsqS : ‖CStarMatrix.ofMatrix S‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hS_norm
        have hsqF : ‖CStarMatrix.ofMatrix U_F‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hUF_norm
        exact (frobNormSq_mul_left_le S _).trans
          ((mul_le_of_le_one_left (frobNormSq_nonneg _) hsqS).trans
            ((frobNormSq_mul_right_le V U_F).trans (by rw [hV, one_mul]; exact hsqF)))
      calc (((U_E * V - V * U_F)ᴴ * (S * (V * U_F))).trace).re
          ≤ ‖((U_E * V - V * U_F)ᴴ * (S * (V * U_F))).trace‖ := Complex.re_le_norm _
        _ ≤ Real.sqrt (frobNormSq (U_E * V - V * U_F)) *
              Real.sqrt (frobNormSq (S * (V * U_F))) := norm_trace_conjTranspose_mul_le _ _
        _ ≤ Real.sqrt (frobNormSq (U_E * V - V * U_F)) * 1 :=
            mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hf2).trans (by simp)) (Real.sqrt_nonneg _)
        _ = 2 * Real.sqrt (frobNormSq (E * V - V * Fᵀ)) := by rw [mul_one, hUV_frob]
    linarith
  have hD_comm : frobNormSq D = 4 * frobNormSq (E * sqρ - sqρ * E) := by
    have h1 : D * U_E = (2 : ℂ) • (E * sqρ - sqρ * E) := by
      dsimp [D, Y]
      rw [Matrix.sub_mul, Matrix.mul_assoc (U_E * sqρ) U_E U_E, hUE_sq, Matrix.mul_one]
      dsimp [U_E]; ext i j; simp [Matrix.sub_mul, Matrix.mul_sub]; ring
    have hf1 : frobNormSq (D * U_E) = frobNormSq D := by
      rw [← frobNormSq_eq_trace_mul_conjTranspose, ← frobNormSq_eq_trace_mul_conjTranspose,
        Matrix.conjTranspose_mul, hUE_h, Matrix.mul_assoc D, ← Matrix.mul_assoc U_E, hUE_sq,
        Matrix.one_mul]
    rw [← hf1, h1, frobNormSq_smul, Complex.norm_ofNat]; ring
  linarith

private lemma layer_cake_weights {dA : ℕ} (lam : Fin dA → ℝ) (hlam_anti : Antitone lam)
    (hlam_nn : ∀ i, 0 ≤ lam i) (hlam_sum : ∑ i : Fin dA, lam i = 1) :
    let lamExt : ℕ → ℝ := fun k ↦ if h : k < dA then lam ⟨k, h⟩ else 0
    let w : Fin dA → ℝ := fun k ↦ lamExt k.1 - lamExt (k.1 + 1)
    let p : Fin dA → ℝ := fun k ↦ w k * ((k.1 + 1 : ℕ) : ℝ)
    (∀ k, 0 ≤ w k) ∧ (∀ i, lam i = ∑ k : Fin dA, if i.1 ≤ k.1 then w k else 0) ∧
    (∀ k, 0 ≤ p k) ∧ (∑ k : Fin dA, p k = 1) := by
  intro lamExt w p
  have hw_nn (k : Fin dA) : 0 ≤ w k := by
    simp only [w, lamExt, k.2, ↓reduceDIte]; split_ifs with h1
    · linarith [hlam_anti (show k ≤ ⟨k.1 + 1, h1⟩ from Nat.le_succ _)]
    · linarith [hlam_nn k]
  have hlam_eq (i : Fin dA) : lam i = ∑ k : Fin dA, if i.1 ≤ k.1 then w k else 0 := by
    have hdesc : ∀ r : ℕ, r ≤ dA →
        ∑ k : Fin dA, (if dA - r ≤ k.1 then w k else 0) = lamExt (dA - r) := by
      intro r; induction r with
      | zero =>
        intro _; simp only [Nat.sub_zero]
        rw [Finset.sum_eq_zero fun k _ ↦ by simp [show ¬ dA ≤ k.1 by omega]]; simp [lamExt]
      | succ r ih =>
        intro hr; have hlt : dA - (r + 1) < dA := by omega
        let k₀ : Fin dA := ⟨dA - (r + 1), hlt⟩
        have hite (k : Fin dA) : (if dA - (r + 1) ≤ k.1 then w k else 0) =
            (if k = k₀ then w k else 0) + (if dA - r ≤ k.1 then w k else 0) := by
          by_cases hk : k = k₀
          · subst hk; simp [k₀, show ¬ dA - r ≤ dA - (r + 1) by omega]
          · have hne : k.1 ≠ dA - (r + 1) := fun h ↦ hk (Fin.ext h)
            simp [hk, show dA - (r + 1) ≤ k.1 ↔ dA - r ≤ k.1 by omega]
        simp_rw [hite, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        rw [ih (by omega)]; dsimp [w, k₀]; rw [show dA - (r + 1) + 1 = dA - r by omega]; ring
    have hsub := hdesc (dA - i.1) (Nat.sub_le dA i.1)
    rw [Nat.sub_sub_self i.2.le] at hsub
    simpa [lamExt, i.2] using hsub.symm
  have hp_nn (k : Fin dA) : 0 ≤ p k := mul_nonneg (hw_nn k) (by positivity)
  have hp_sum : ∑ k : Fin dA, p k = 1 := by
    calc ∑ k : Fin dA, p k
        = ∑ k : Fin dA, ∑ i : Fin dA, (if i.1 ≤ k.1 then w k else 0) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]; dsimp [p]; congr 1
          norm_cast; symm
          rw [show (Finset.univ.filter fun x : Fin dA ↦ x ≤ k) = Finset.Iic k by ext; simp,
            Fin.card_Iic]
      _ = ∑ i : Fin dA, ∑ k : Fin dA, (if i.1 ≤ k.1 then w k else 0) := Finset.sum_comm
      _ = ∑ i : Fin dA, lam i := Finset.sum_congr rfl fun i _ ↦ (hlam_eq i).symm
      _ = 1 := hlam_sum
  exact ⟨hw_nn, hlam_eq, hp_nn, hp_sum⟩

private lemma layer_cake_rational_mult {dA : ℕ} (hdA : 1 ≤ dA) (p : Fin dA → ℝ)
    (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k : Fin dA, p k = 1) {η : ℝ} (hη : 0 < η) :
    ∃ (mult : Fin dA → ℕ),
      let K := ∑ k : Fin dA, mult k * (k.1 + 1)
      1 ≤ K ∧ ∑ k : Fin dA, |((mult k * (k.1 + 1) : ℕ) : ℝ) / (K : ℝ) - p k| ≤ η / 2 := by
  obtain ⟨L, hL⟩ := exists_nat_gt (max (2 * (dA : ℝ) * (dA : ℝ)) (4 * (dA : ℝ) * (dA : ℝ) / η))
  have hL_ge1 : 2 * (dA : ℝ) * (dA : ℝ) ≤ (L : ℝ) := (le_max_left _ _).trans hL.le
  have hL_ge2 : 4 * (dA : ℝ) * (dA : ℝ) / η ≤ (L : ℝ) := (le_max_right _ _).trans hL.le
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    have : (1 : ℝ) ≤ (dA : ℝ) := by exact_mod_cast hdA
    nlinarith
  let mult : Fin dA → ℕ := fun k ↦ Nat.floor ((L : ℝ) * p k / ((k.1 + 1 : ℕ) : ℝ))
  let K : ℕ := ∑ k : Fin dA, mult k * (k.1 + 1)
  have hmk_le (k : Fin dA) : ((mult k * (k.1 + 1) : ℕ) : ℝ) ≤ (L : ℝ) * p k := by
    have hkpos : (0 : ℝ) < ((k.1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    rw [Nat.cast_mul]
    exact (le_div_iff₀ hkpos).mp
      (Nat.floor_le (div_nonneg (mul_nonneg hL_pos.le (hp_nn k)) hkpos.le))
  have hmk_gt (k : Fin dA) : (L : ℝ) * p k - (dA : ℝ) ≤ ((mult k * (k.1 + 1) : ℕ) : ℝ) := by
    have hkpos : (0 : ℝ) < ((k.1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hmul : (L : ℝ) * p k < ((mult k : ℝ) + 1) * ((k.1 + 1 : ℕ) : ℝ) :=
      (div_lt_iff₀ hkpos).mp (Nat.lt_floor_add_one ((L : ℝ) * p k / ((k.1 + 1 : ℕ) : ℝ)))
    have hk_le : ((k.1 + 1 : ℕ) : ℝ) ≤ (dA : ℝ) := by exact_mod_cast k.2
    rw [Nat.cast_mul]; nlinarith
  have hK_le_L : (K : ℝ) ≤ (L : ℝ) := by
    dsimp [K]; rw [Nat.cast_sum]
    calc ∑ k : Fin dA, ((mult k * (k.1 + 1) : ℕ) : ℝ)
        ≤ ∑ k : Fin dA, (L : ℝ) * p k := Finset.sum_le_sum fun k _ ↦ hmk_le k
      _ = (L : ℝ) := by rw [← Finset.mul_sum, hp_sum, mul_one]
  have hL_sub_K : (L : ℝ) - (K : ℝ) ≤ (dA : ℝ) * (dA : ℝ) := by
    dsimp [K]; rw [Nat.cast_sum]
    have hsum : ∑ k : Fin dA, ((L : ℝ) * p k - (dA : ℝ)) ≤
        ∑ k : Fin dA, ((mult k * (k.1 + 1) : ℕ) : ℝ) := Finset.sum_le_sum fun k _ ↦ hmk_gt k
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    linarith
  have hK_pos_r : (0 : ℝ) < (K : ℝ) := by
    have : (1 : ℝ) ≤ (dA : ℝ) := by exact_mod_cast hdA
    nlinarith
  have hK_ge1 : 1 ≤ K := by
    by_contra h; push Not at h; have : K = 0 := by omega
    rw [this] at hK_pos_r; simp at hK_pos_r
  refine ⟨mult, hK_ge1, ?_⟩
  have hterm (k : Fin dA) :
      |((mult k * (k.1 + 1) : ℕ) : ℝ) / (K : ℝ) - p k| ≤
        ((mult k * (k.1 + 1) : ℕ) : ℝ) / (K : ℝ) * (((L : ℝ) - (K : ℝ)) / (L : ℝ)) +
          ((L : ℝ) * p k - ((mult k * (k.1 + 1) : ℕ) : ℝ)) / (L : ℝ) := by
    have hsp : ((mult k * (k.1 + 1) : ℕ) : ℝ) / (K : ℝ) - p k =
        (((mult k * (k.1 + 1) : ℕ) : ℝ) / (K : ℝ) - ((mult k * (k.1 + 1) : ℕ) : ℝ) / (L : ℝ)) +
        (((mult k * (k.1 + 1) : ℕ) : ℝ) / (L : ℝ) - p k) := by ring
    rw [hsp]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [show ((mult k * (k.1 + 1) : ℕ) : ℝ) / (K : ℝ) -
          ((mult k * (k.1 + 1) : ℕ) : ℝ) / (L : ℝ) =
          ((mult k * (k.1 + 1) : ℕ) : ℝ) / (K : ℝ) * (((L : ℝ) - (K : ℝ)) / (L : ℝ)) by
          field_simp [hK_pos_r.ne', hL_pos.ne']]
      rw [abs_of_nonneg (mul_nonneg (by positivity) (div_nonneg (by linarith) hL_pos.le))]
    · rw [show ((mult k * (k.1 + 1) : ℕ) : ℝ) / (L : ℝ) - p k =
          -(((L : ℝ) * p k - ((mult k * (k.1 + 1) : ℕ) : ℝ)) / (L : ℝ)) by
          field_simp [hL_pos.ne']; ring, abs_neg,
        abs_of_nonneg (div_nonneg (by linarith [hmk_le k]) hL_pos.le)]
  calc ∑ k : Fin dA, |((mult k * (k.1 + 1) : ℕ) : ℝ) / (K : ℝ) - p k|
      ≤ ∑ k : Fin dA, (((mult k * (k.1 + 1) : ℕ) : ℝ) / (K : ℝ) * (((L : ℝ) - (K : ℝ)) / (L : ℝ)) +
          ((L : ℝ) * p k - ((mult k * (k.1 + 1) : ℕ) : ℝ)) / (L : ℝ)) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = 2 * (((L : ℝ) - (K : ℝ)) / (L : ℝ)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_div,
          Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum, mul_one]
        have hsumK : ∑ k : Fin dA, ((mult k * (k.1 + 1) : ℕ) : ℝ) = (K : ℝ) := by
          dsimp [K]; rw [Nat.cast_sum]
        rw [hsumK, div_self hK_pos_r.ne', one_mul]; ring
    _ ≤ 2 * ((dA : ℝ) * (dA : ℝ) / (L : ℝ)) := by gcongr
    _ ≤ η / 2 := by
        have h1 : 4 * (dA : ℝ) * (dA : ℝ) ≤ (L : ℝ) * η := (div_le_iff₀ hη).mp hL_ge2
        rw [mul_div_assoc', div_le_iff₀ hL_pos]; linarith

private lemma layer_cake_offCut_bound {dA : ℕ} (lam w : Fin dA → ℝ)
    (hlam_anti : Antitone lam) (hlam_nn : ∀ i, 0 ≤ lam i) (hlam_sum : ∑ i : Fin dA, lam i = 1)
    (hlam_eq : ∀ i, lam i = ∑ k : Fin dA, if i.1 ≤ k.1 then w k else 0)
    (Et : Matrix (Fin dA) (Fin dA) ℂ) (hEt_row : ∀ i, ∑ j : Fin dA, ‖Et i j‖ ^ 2 ≤ 1)
    (hEt_col : ∀ j, ∑ i : Fin dA, ‖Et i j‖ ^ 2 ≤ 1) {B : ℝ} (hB : 0 ≤ B)
    (hcomm_sq : frobNormSq (Et * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i) : ℂ)) -
      Matrix.diagonal (fun i ↦ (Real.sqrt (lam i) : ℂ)) * Et) ≤ B) :
    ∑ k : Fin dA, w k * (∑ i : Fin dA, ∑ j : Fin dA,
      if (i.1 ≤ k.1 ∧ ¬ j.1 ≤ k.1) ∨ (¬ i.1 ≤ k.1 ∧ j.1 ≤ k.1) then ‖Et i j‖ ^ 2 else 0) ≤
      2 * Real.sqrt B := by
  have htele_pair (i j : Fin dA) :
      ∑ k : Fin dA,
        (if (i.1 ≤ k.1 ∧ ¬ j.1 ≤ k.1) ∨ (¬ i.1 ≤ k.1 ∧ j.1 ≤ k.1) then w k else 0) =
        |lam i - lam j| := by
    rcases le_total i.1 j.1 with hij | hji
    · rw [abs_of_nonneg (sub_nonneg.mpr (hlam_anti hij)), hlam_eq i, hlam_eq j,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        by_cases hi : i.1 ≤ k.1 <;> by_cases hj : j.1 ≤ k.1 <;> simp [hi, hj]; omega
    · rw [abs_of_nonpos (sub_nonpos.mpr (hlam_anti hji)), neg_sub, hlam_eq i, hlam_eq j,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        by_cases hi : i.1 ≤ k.1 <;> by_cases hj : j.1 ≤ k.1 <;> simp [hi, hj]; omega
  have hlhs : ∑ k : Fin dA, w k * (∑ i : Fin dA, ∑ j : Fin dA,
        if (i.1 ≤ k.1 ∧ ¬ j.1 ≤ k.1) ∨ (¬ i.1 ≤ k.1 ∧ j.1 ≤ k.1) then ‖Et i j‖ ^ 2 else 0) =
      ∑ q : Fin dA × Fin dA, ‖Et q.1 q.2‖ ^ 2 * |lam q.1 - lam q.2| := by
    simp_rw [Finset.mul_sum]; rw [Fintype.sum_prod_type]
    calc ∑ k : Fin dA, ∑ i : Fin dA, ∑ j : Fin dA,
          w k * (if (i.1 ≤ k.1 ∧ ¬ j.1 ≤ k.1) ∨ (¬ i.1 ≤ k.1 ∧ j.1 ≤ k.1)
            then ‖Et i j‖ ^ 2 else 0)
        = ∑ i : Fin dA, ∑ j : Fin dA, ∑ k : Fin dA,
          ‖Et i j‖ ^ 2 *
            (if (i.1 ≤ k.1 ∧ ¬ j.1 ≤ k.1) ∨ (¬ i.1 ≤ k.1 ∧ j.1 ≤ k.1) then w k else 0) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
      _ = _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [← Finset.mul_sum, htele_pair]
  rw [hlhs]
  have hfac (q : Fin dA × Fin dA) :
      ‖Et q.1 q.2‖ ^ 2 * |lam q.1 - lam q.2| =
      (‖Et q.1 q.2‖ * |Real.sqrt (lam q.1) - Real.sqrt (lam q.2)|) *
      (‖Et q.1 q.2‖ * (Real.sqrt (lam q.1) + Real.sqrt (lam q.2))) := by
    have hdiff : lam q.1 - lam q.2 =
        (Real.sqrt (lam q.1) - Real.sqrt (lam q.2)) *
          (Real.sqrt (lam q.1) + Real.sqrt (lam q.2)) := by
      nlinarith [Real.sq_sqrt (hlam_nn q.1), Real.sq_sqrt (hlam_nn q.2)]
    rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]; ring
  simp_rw [hfac]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin dA × Fin dA))
    (fun q ↦ ‖Et q.1 q.2‖ * |Real.sqrt (lam q.1) - Real.sqrt (lam q.2)|)
    (fun q ↦ ‖Et q.1 q.2‖ * (Real.sqrt (lam q.1) + Real.sqrt (lam q.2)))
  have hfac1 : ∑ q : Fin dA × Fin dA,
      (‖Et q.1 q.2‖ * |Real.sqrt (lam q.1) - Real.sqrt (lam q.2)|) ^ 2 ≤ B := by
    refine le_trans ?_ hcomm_sq
    rw [Fintype.sum_prod_type, frobNormSq_def]
    refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [show Et i j * (Real.sqrt (lam j) : ℂ) - (Real.sqrt (lam i) : ℂ) * Et i j =
        Et i j * ((Real.sqrt (lam j) - Real.sqrt (lam i) : ℝ) : ℂ) by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  have hfac2 : ∑ q : Fin dA × Fin dA,
      (‖Et q.1 q.2‖ * (Real.sqrt (lam q.1) + Real.sqrt (lam q.2))) ^ 2 ≤ 4 := by
    calc ∑ q : Fin dA × Fin dA,
          (‖Et q.1 q.2‖ * (Real.sqrt (lam q.1) + Real.sqrt (lam q.2))) ^ 2
        ≤ ∑ q : Fin dA × Fin dA, ‖Et q.1 q.2‖ ^ 2 * (2 * lam q.1 + 2 * lam q.2) := by
          refine Finset.sum_le_sum fun q _ ↦ ?_; rw [mul_pow]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          nlinarith [Real.sq_sqrt (hlam_nn q.1), Real.sq_sqrt (hlam_nn q.2),
            sq_nonneg (Real.sqrt (lam q.1) - Real.sqrt (lam q.2))]
      _ = 2 * (∑ i : Fin dA, lam i * ∑ j : Fin dA, ‖Et i j‖ ^ 2) +
          2 * (∑ j : Fin dA, lam j * ∑ i : Fin dA, ‖Et i j‖ ^ 2) := by
          rw [Fintype.sum_prod_type]; simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦
              Finset.sum_congr rfl fun j _ ↦ by ring
          · rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦
              Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ 2 * (∑ i : Fin dA, lam i * 1) + 2 * (∑ j : Fin dA, lam j * 1) := by
          gcongr with i _ j _ <;> first | exact hlam_nn _ | exact hEt_row _ | exact hEt_col _
      _ = 4 := by simp [hlam_sum]; ring
  have hsq : (∑ q : Fin dA × Fin dA,
      (‖Et q.1 q.2‖ * |Real.sqrt (lam q.1) - Real.sqrt (lam q.2)|) *
      (‖Et q.1 q.2‖ * (Real.sqrt (lam q.1) + Real.sqrt (lam q.2)))) ^ 2 ≤
      (2 * Real.sqrt B) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hB, show (2 : ℝ) ^ 2 * B = B * 4 by ring]
    exact hcs.trans (mul_le_mul hfac1 hfac2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hB)
  exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).mp hsq

private def blockDiagEt {dA : ℕ} (mult : Fin dA → ℕ) (E : Matrix (Fin dA) (Fin dA) ℂ) :
    Matrix (Σ k : Fin dA, Fin (mult k) × Fin (k.1 + 1))
           (Σ k : Fin dA, Fin (mult k) × Fin (k.1 + 1)) ℂ :=
  fun idx₁ idx₂ ↦
    if h : idx₁.1 = idx₂.1 then
      if (h ▸ idx₁.2.1) = idx₂.2.1
      then E (Fin.castLE idx₁.1.2 idx₁.2.2) (Fin.castLE idx₂.1.2 idx₂.2.2)
      else 0
    else 0

private lemma blockDiagEt_isHermitian {dA : ℕ} (mult : Fin dA → ℕ)
    {E : Matrix (Fin dA) (Fin dA) ℂ} (hE : E.IsHermitian) :
    (blockDiagEt mult E).IsHermitian := by
  ext ⟨k₁, c₁, i₁⟩ ⟨k₂, c₂, i₂⟩; simp only [Matrix.conjTranspose_apply, blockDiagEt]
  by_cases hk : k₁ = k₂
  · subst hk; by_cases hc : c₁ = c₂
    · subst hc
      simpa [Matrix.conjTranspose_apply] using
        congrArg (fun M : Matrix _ _ ℂ ↦ M (Fin.castLE k₁.2 i₁) (Fin.castLE k₁.2 i₂)) hE.eq
    · simp [hc, Ne.symm hc]
  · simp [hk, Ne.symm hk]

private lemma blockDiagEt_pos {dA : ℕ} (mult : Fin dA → ℕ)
    {E : Matrix (Fin dA) (Fin dA) ℂ} (hEh : E.IsHermitian) (hE2 : E * E = E)
    (wv : (Σ k : Fin dA, Fin (mult k) × Fin (k.1 + 1)) → ℂ) :
    0 ≤ (star wv ⬝ᵥ (blockDiagEt mult E *ᵥ wv)).re := by
  have hblock : star wv ⬝ᵥ (blockDiagEt mult E *ᵥ wv) =
      ∑ k : Fin dA, ∑ c : Fin (mult k),
        ∑ i : Fin (k.1 + 1), ∑ j : Fin (k.1 + 1),
          star (wv ⟨k, c, i⟩) * E (Fin.castLE k.2 i) (Fin.castLE k.2 j) * wv ⟨k, c, j⟩ := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sigma, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦
      Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single k (fun k' _ hk' ↦ by simp [blockDiagEt, Ne.symm hk'])
      (by simp), Finset.mul_sum,
      Finset.sum_eq_single c (fun c' _ hc' ↦ by simp [blockDiagEt, Ne.symm hc']) (by simp),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [blockDiagEt, mul_assoc]
  rw [hblock, Complex.re_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_; rw [Complex.re_sum]
  refine Finset.sum_nonneg fun c _ ↦ ?_
  let z : Fin dA → ℂ := fun q ↦ if hq : q ≤ k then wv ⟨k, c, ⟨q.1, Nat.lt_succ_of_le hq⟩⟩ else 0
  have hsum_cast (g : Fin dA → ℂ) (hg : ∀ q : Fin dA, ¬ q ≤ k → g q = 0) :
      ∑ q : Fin dA, g q = ∑ i : Fin (k.1 + 1), g (Fin.castLE k.2 i) := by
    rw [← Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective k.2 h)]
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ hg q fun hle ↦ hq ?_
    exact Finset.mem_image.mpr ⟨⟨q.1, Nat.lt_succ_of_le hle⟩, Finset.mem_univ _, Fin.ext rfl⟩
  have hqz : ∑ i : Fin (k.1 + 1), ∑ j : Fin (k.1 + 1),
      star (wv ⟨k, c, i⟩) * E (Fin.castLE k.2 i) (Fin.castLE k.2 j) * wv ⟨k, c, j⟩ =
      star (E *ᵥ z) ⬝ᵥ (E *ᵥ z) := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      hEh.eq, hE2, ← Matrix.dotProduct_mulVec, Matrix.dot_mulVec_eq_sum_sum]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Pi.star_apply]
    rw [hsum_cast (fun q ↦ ∑ r : Fin dA, star (z q) * E q r * z r) (fun q hq ↦ by simp [z, hq])]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsum_cast (fun r ↦ star (z (Fin.castLE k.2 i)) * E (Fin.castLE k.2 i) r * z r)
      (fun r hr ↦ by simp [z, hr])]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hi : Fin.castLE k.2 i ≤ k := Nat.le_of_lt_succ i.2
    have hj : Fin.castLE k.2 j ≤ k := Nat.le_of_lt_succ j.2
    simp [z, hi, hj]
  rw [hqz, dotProduct, Complex.re_sum]
  exact Finset.sum_nonneg fun r _ ↦ by rw [Pi.star_apply, re_conj_mul_self]; exact sq_nonneg _

private lemma blockDiagEt_trace_mul {dA : ℕ} (mult : Fin dA → ℕ)
    (E₁ E₂ : Matrix (Fin dA) (Fin dA) ℂ) :
    (blockDiagEt mult E₁ * blockDiagEt mult E₂).trace =
      ∑ k : Fin dA, ((mult k : ℕ) : ℂ) *
        ∑ i : Fin (k.1 + 1), ∑ j : Fin (k.1 + 1),
          E₁ (Fin.castLE k.2 i) (Fin.castLE k.2 j) * E₂ (Fin.castLE k.2 j) (Fin.castLE k.2 i) := by
  rw [Matrix.trace, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have hconst (c : Fin (mult k)) :
      ∑ i : Fin (k.1 + 1), (blockDiagEt mult E₁ * blockDiagEt mult E₂).diag ⟨k, c, i⟩ =
        ∑ i : Fin (k.1 + 1), ∑ j : Fin (k.1 + 1),
          E₁ (Fin.castLE k.2 i) (Fin.castLE k.2 j) * E₂ (Fin.castLE k.2 j) (Fin.castLE k.2 i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_sigma,
      Finset.sum_eq_single k (fun k' _ hk' ↦ by simp [blockDiagEt, Ne.symm hk']) (by simp),
      Fintype.sum_prod_type,
      Finset.sum_eq_single c (fun c' _ hc' ↦ by simp [blockDiagEt, Ne.symm hc']) (by simp)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [blockDiagEt]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma blockDiagEt_trace {dA : ℕ} (mult : Fin dA → ℕ) (E : Matrix (Fin dA) (Fin dA) ℂ) :
    (blockDiagEt mult E).trace =
      ∑ k : Fin dA, ((mult k : ℕ) : ℂ) *
        ∑ i : Fin (k.1 + 1), E (Fin.castLE k.2 i) (Fin.castLE k.2 i) := by
  rw [Matrix.trace, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have hconst (c : Fin (mult k)) :
      ∑ i : Fin (k.1 + 1), (blockDiagEt mult E).diag ⟨k, c, i⟩ =
        ∑ i : Fin (k.1 + 1), E (Fin.castLE k.2 i) (Fin.castLE k.2 i) :=
    Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.diag_apply, blockDiagEt]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma layer_cake_proj_err {dA K : ℕ} (hK : 1 ≤ K) (mult : Fin dA → ℕ)
    (w : Fin dA → ℝ) (E : Matrix (Fin dA) (Fin dA) ℂ) (hEh : E.IsHermitian) (hE2 : E * E = E)
    {B η : ℝ} (hL1 : ∑ k : Fin dA, |((mult k * (k.1 + 1) : ℕ) : ℝ) / (K : ℝ) -
      w k * ((k.1 + 1 : ℕ) : ℝ)| ≤ η / 2)
    (hE_row : ∀ i, ∑ j : Fin dA, ‖E i j‖ ^ 2 ≤ 1)
    (hE_col : ∀ j, ∑ i : Fin dA, ‖E i j‖ ^ 2 ≤ 1)
    (hlc : ∑ k : Fin dA, w k * (∑ i : Fin dA, ∑ j : Fin dA,
      if (i.1 ≤ k.1 ∧ ¬ j.1 ≤ k.1) ∨ (¬ i.1 ≤ k.1 ∧ j.1 ≤ k.1) then ‖E i j‖ ^ 2 else 0) ≤
      2 * B) (hη : 0 < η) :
    ((blockDiagEt mult E - blockDiagEt mult E * blockDiagEt mult E).trace.re) / (K : ℝ) ≤
      B + η := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  let offCut (k : Fin dA) : ℝ := ∑ i : Fin dA, ∑ j : Fin dA,
    if (i.1 ≤ k.1 ∧ ¬ j.1 ≤ k.1) ∨ (¬ i.1 ≤ k.1 ∧ j.1 ≤ k.1) then ‖E i j‖ ^ 2 else 0
  have hoff_nn (k : Fin dA) : 0 ≤ offCut k :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hoff_le (k : Fin dA) : offCut k ≤ 2 * ((k.1 + 1 : ℕ) : ℝ) := by
    have hsplit : offCut k ≤
        (∑ i : Fin dA, if i.1 ≤ k.1 then ∑ j : Fin dA, ‖E i j‖ ^ 2 else 0) +
        (∑ j : Fin dA, if j.1 ≤ k.1 then ∑ i : Fin dA, ‖E i j‖ ^ 2 else 0) := by
      have h1 : (∑ i : Fin dA, if i.1 ≤ k.1 then ∑ j : Fin dA, ‖E i j‖ ^ 2 else 0) =
          ∑ i : Fin dA, ∑ j : Fin dA, if i.1 ≤ k.1 then ‖E i j‖ ^ 2 else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
      have h2 : (∑ j : Fin dA, if j.1 ≤ k.1 then ∑ i : Fin dA, ‖E i j‖ ^ 2 else 0) =
          ∑ i : Fin dA, ∑ j : Fin dA, if j.1 ≤ k.1 then ‖E i j‖ ^ 2 else 0 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hi : i.1 ≤ k.1 <;> by_cases hj : j.1 ≤ k.1 <;> simp [hi, hj]
    have hcard : (∑ i : Fin dA, if i.1 ≤ k.1 then (1 : ℝ) else 0) = ((k.1 + 1 : ℕ) : ℝ) := by
      rw [← fin_castLE_sum k (fun _ ↦ (1 : ℝ))]; simp
    refine hsplit.trans ?_
    have hA : (∑ i : Fin dA, if i.1 ≤ k.1 then ∑ j : Fin dA, ‖E i j‖ ^ 2 else 0) ≤
        ((k.1 + 1 : ℕ) : ℝ) := by
      rw [← hcard]; exact Finset.sum_le_sum fun i _ ↦ by split_ifs; exacts [hE_row i, le_rfl]
    have hB' : (∑ j : Fin dA, if j.1 ≤ k.1 then ∑ i : Fin dA, ‖E i j‖ ^ 2 else 0) ≤
        ((k.1 + 1 : ℕ) : ℝ) := by
      rw [← hcard]; exact Finset.sum_le_sum fun j _ ↦ by split_ifs; exacts [hE_col j, le_rfl]
    linarith
  have htr_sub : (blockDiagEt mult E - blockDiagEt mult E * blockDiagEt mult E).trace.re =
      ∑ k : Fin dA, ((mult k : ℕ) : ℝ) * (offCut k / 2) := by
    rw [Matrix.trace_sub, blockDiagEt_trace, blockDiagEt_trace_mul, Complex.sub_re,
      Complex.re_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
      ← mul_sub]
    congr 1
    have hE_diag (i : Fin dA) : (E i i).re = ∑ j : Fin dA, ‖E i j‖ ^ 2 := by
      have h1 := congrArg (fun M : Matrix _ _ ℂ ↦ (M i i).re) hE2.symm
      rw [Matrix.mul_apply, Complex.re_sum] at h1; rw [h1]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsym := congrArg (fun M : Matrix _ _ ℂ ↦ M j i) hEh.eq
      simp only [Matrix.conjTranspose_apply] at hsym
      rw [← hsym, re_mul_conj_self]
    have hterm_re (i j : Fin (k.1 + 1)) :
        (E (Fin.castLE k.2 i) (Fin.castLE k.2 j) * E (Fin.castLE k.2 j) (Fin.castLE k.2 i)).re =
          ‖E (Fin.castLE k.2 i) (Fin.castLE k.2 j)‖ ^ 2 := by
      have hsym := congrArg (fun M : Matrix _ _ ℂ ↦
        M (Fin.castLE k.2 j) (Fin.castLE k.2 i)) hEh.eq
      simp only [Matrix.conjTranspose_apply] at hsym
      rw [← hsym, re_mul_conj_self]
    have hsub_block : (∑ i : Fin (k.1 + 1), (E (Fin.castLE k.2 i) (Fin.castLE k.2 i)).re) -
        (∑ i : Fin (k.1 + 1), ∑ j : Fin (k.1 + 1),
          (E (Fin.castLE k.2 i) (Fin.castLE k.2 j) *
            E (Fin.castLE k.2 j) (Fin.castLE k.2 i)).re) =
        ∑ i : Fin dA, ∑ j : Fin dA, if i.1 ≤ k.1 ∧ ¬ j.1 ≤ k.1 then ‖E i j‖ ^ 2 else 0 := by
      simp_rw [hE_diag, hterm_re]
      rw [fin_castLE_sum k (fun i ↦ ∑ j : Fin dA, ‖E i j‖ ^ 2),
        fin_castLE_sum k (fun i ↦ ∑ j : Fin (k.1 + 1), ‖E i (Fin.castLE k.2 j)‖ ^ 2),
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i.1 ≤ k.1
      · simp only [hi, true_and, ↓reduceIte]
        rw [fin_castLE_sum k (fun j ↦ ‖E i j‖ ^ 2), ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j.1 ≤ k.1 <;> simp [hj]
      · simp [hi]
    have hsym_off : (∑ i : Fin dA, ∑ j : Fin dA,
        if ¬ i.1 ≤ k.1 ∧ j.1 ≤ k.1 then ‖E i j‖ ^ 2 else 0) =
        ∑ i : Fin dA, ∑ j : Fin dA, if i.1 ≤ k.1 ∧ ¬ j.1 ≤ k.1 then ‖E i j‖ ^ 2 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hsym := congrArg (fun M : Matrix _ _ ℂ ↦ M j i) hEh.eq
      simp only [Matrix.conjTranspose_apply] at hsym
      by_cases hi : i.1 ≤ k.1 <;> by_cases hj : j.1 ≤ k.1 <;> simp [hi, hj, ← hsym]
    have hoff_eq : offCut k = 2 * ∑ i : Fin dA, ∑ j : Fin dA,
        if i.1 ≤ k.1 ∧ ¬ j.1 ≤ k.1 then ‖E i j‖ ^ 2 else 0 := by
      rw [two_mul]; conv_rhs => arg 2; rw [← hsym_off]
      dsimp [offCut]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        by_cases hi : i.1 ≤ k.1 <;> by_cases hj : j.1 ≤ k.1 <;> simp [hi, hj]
    rw [Complex.re_sum, show (∑ i : Fin (k.1 + 1), ∑ j : Fin (k.1 + 1),
      E (Fin.castLE k.2 i) (Fin.castLE k.2 j) * E (Fin.castLE k.2 j) (Fin.castLE k.2 i)).re =
      ∑ i : Fin (k.1 + 1), ∑ j : Fin (k.1 + 1),
        (E (Fin.castLE k.2 i) (Fin.castLE k.2 j) *
          E (Fin.castLE k.2 j) (Fin.castLE k.2 i)).re by simp [Complex.re_sum]]
    rw [hsub_block, hoff_eq]; ring
  rw [htr_sub, Finset.sum_div]
  have hsplit : ∑ k : Fin dA, ((mult k : ℕ) : ℝ) * (offCut k / 2) / (K : ℝ) =
      (∑ k : Fin dA, w k * (offCut k / 2)) +
      ∑ k : Fin dA, (((mult k * (k.1 + 1) : ℕ) : ℝ) / (K : ℝ) - w k * ((k.1 + 1 : ℕ) : ℝ)) *
        (offCut k / (2 * ((k.1 + 1 : ℕ) : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkpos : ((k.1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_mul]; field_simp [hK_pos.ne', hkpos]; ring
  rw [hsplit]
  have h1 : ∑ k : Fin dA, w k * (offCut k / 2) ≤ B := by
    have heq : ∑ k : Fin dA, w k * (offCut k / 2) = (∑ k : Fin dA, w k * offCut k) / 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  have h2 : ∑ k : Fin dA, (((mult k * (k.1 + 1) : ℕ) : ℝ) / (K : ℝ) -
      w k * ((k.1 + 1 : ℕ) : ℝ)) * (offCut k / (2 * ((k.1 + 1 : ℕ) : ℝ))) ≤ η := by
    calc _ ≤ ∑ k : Fin dA, |(((mult k * (k.1 + 1) : ℕ) : ℝ) / (K : ℝ) -
            w k * ((k.1 + 1 : ℕ) : ℝ)) * (offCut k / (2 * ((k.1 + 1 : ℕ) : ℝ)))| :=
          Finset.sum_le_sum fun k _ ↦ le_abs_self _
      _ ≤ ∑ k : Fin dA, |((mult k * (k.1 + 1) : ℕ) : ℝ) / (K : ℝ) -
            w k * ((k.1 + 1 : ℕ) : ℝ)| * 1 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_; rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_of_nonneg (div_nonneg (hoff_nn k) (by positivity))]
          exact (div_le_one (by positivity)).mpr (hoff_le k)
      _ ≤ η / 2 := by simpa using hL1
      _ ≤ η := by linarith
  linarith

private lemma layer_cake_corr_block_diff {dA : ℕ} (k : Fin dA)
    (E₁ E₂ : Matrix (Fin dA) (Fin dA) ℂ) (hE₁_row : ∀ i, ∑ j : Fin dA, ‖E₁ i j‖ ^ 2 ≤ 1) :
    |(∑ i : Fin (k.1 + 1), ∑ j : Fin (k.1 + 1),
        (E₁ (Fin.castLE k.2 i) (Fin.castLE k.2 j) *
          E₂ (Fin.castLE k.2 j) (Fin.castLE k.2 i)).re) / ((k.1 + 1 : ℕ) : ℝ) -
      (∑ i : Fin (k.1 + 1), ∑ j : Fin dA,
        (E₁ (Fin.castLE k.2 i) j * E₂ j (Fin.castLE k.2 i)).re) / ((k.1 + 1 : ℕ) : ℝ)| ≤
      Real.sqrt ((∑ i : Fin dA, ∑ j : Fin dA,
        if (i.1 ≤ k.1 ∧ ¬ j.1 ≤ k.1) ∨ (¬ i.1 ≤ k.1 ∧ j.1 ≤ k.1) then ‖E₂ i j‖ ^ 2 else 0) /
        ((k.1 + 1 : ℕ) : ℝ)) := by
  let off : ℝ := ∑ i : Fin dA, ∑ j : Fin dA,
    if (i.1 ≤ k.1 ∧ ¬ j.1 ≤ k.1) ∨ (¬ i.1 ≤ k.1 ∧ j.1 ≤ k.1) then ‖E₂ i j‖ ^ 2 else 0
  have hoff_nn : 0 ≤ off :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hnum : |∑ i : Fin (k.1 + 1), (∑ j : Fin (k.1 + 1),
        (E₁ (Fin.castLE k.2 i) (Fin.castLE k.2 j) *
          E₂ (Fin.castLE k.2 j) (Fin.castLE k.2 i)).re) -
      ∑ i : Fin (k.1 + 1), (∑ j : Fin dA,
        (E₁ (Fin.castLE k.2 i) j * E₂ j (Fin.castLE k.2 i)).re)| ≤
      Real.sqrt (((k.1 + 1 : ℕ) : ℝ)) * Real.sqrt off := by
    have hrew : (∑ i : Fin (k.1 + 1), ∑ j : Fin (k.1 + 1),
          (E₁ (Fin.castLE k.2 i) (Fin.castLE k.2 j) *
            E₂ (Fin.castLE k.2 j) (Fin.castLE k.2 i)).re) -
        (∑ i : Fin (k.1 + 1), ∑ j : Fin dA,
          (E₁ (Fin.castLE k.2 i) j * E₂ j (Fin.castLE k.2 i)).re) =
        - ∑ i : Fin (k.1 + 1), ∑ j : Fin dA,
          if ¬ j.1 ≤ k.1 then (E₁ (Fin.castLE k.2 i) j * E₂ j (Fin.castLE k.2 i)).re else 0 := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [fin_castLE_sum k (fun j ↦ (E₁ (Fin.castLE k.2 i) j * E₂ j (Fin.castLE k.2 i)).re),
        ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j.1 ≤ k.1 <;> simp [hj]
    rw [hrew, abs_neg]
    have htri : |∑ i : Fin (k.1 + 1), ∑ j : Fin dA,
        if ¬ j.1 ≤ k.1 then (E₁ (Fin.castLE k.2 i) j * E₂ j (Fin.castLE k.2 i)).re else 0| ≤
        ∑ q : Fin (k.1 + 1) × Fin dA, ‖E₁ (Fin.castLE k.2 q.1) q.2‖ *
          (if ¬ q.2.1 ≤ k.1 then ‖E₂ q.2 (Fin.castLE k.2 q.1)‖ else 0) := by
      rw [Fintype.sum_prod_type]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      by_cases hj : j.1 ≤ k.1
      · simp [hj]
      · simp only [hj, not_false_eq_true, ↓reduceIte]
        exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul])
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (k.1 + 1) × Fin dA))
      (fun q ↦ ‖E₁ (Fin.castLE k.2 q.1) q.2‖)
      (fun q ↦ if ¬ q.2.1 ≤ k.1 then ‖E₂ q.2 (Fin.castLE k.2 q.1)‖ else 0)
    have h1 : ∑ q : Fin (k.1 + 1) × Fin dA, ‖E₁ (Fin.castLE k.2 q.1) q.2‖ ^ 2 ≤
        ((k.1 + 1 : ℕ) : ℝ) := by
      rw [Fintype.sum_prod_type]
      exact (Finset.sum_le_sum fun i _ ↦ hE₁_row (Fin.castLE k.2 i)).trans (by simp)
    have h2 : ∑ q : Fin (k.1 + 1) × Fin dA,
        (if ¬ q.2.1 ≤ k.1 then ‖E₂ q.2 (Fin.castLE k.2 q.1)‖ else 0) ^ 2 ≤ off := by
      rw [Fintype.sum_prod_type]; dsimp [off]
      have hcast' : ∑ i : Fin (k.1 + 1), ∑ j : Fin dA,
          (if ¬ j.1 ≤ k.1 then ‖E₂ j (Fin.castLE k.2 i)‖ else 0) ^ 2 =
          ∑ j : Fin dA, ∑ i : Fin dA, if ¬ j.1 ≤ k.1 ∧ i.1 ≤ k.1 then ‖E₂ j i‖ ^ 2 else 0 := by
        have h1' : ∑ i : Fin (k.1 + 1), ∑ j : Fin dA,
            (if ¬ j.1 ≤ k.1 then ‖E₂ j (Fin.castLE k.2 i)‖ else 0) ^ 2 =
            ∑ i : Fin (k.1 + 1), ∑ j : Fin dA,
              if ¬ j.1 ≤ k.1 then ‖E₂ j (Fin.castLE k.2 i)‖ ^ 2 else 0 :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
        rw [h1', fin_castLE_sum k (fun i : Fin dA ↦ ∑ j : Fin dA,
          if ¬ j.1 ≤ k.1 then ‖E₂ j i‖ ^ 2 else 0)]
        trans ∑ i : Fin dA, ∑ j : Fin dA, if ¬ j.1 ≤ k.1 ∧ i.1 ≤ k.1 then ‖E₂ j i‖ ^ 2 else 0
        · exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i.1 ≤ k.1 <;> simp [hi]
        · exact Finset.sum_comm
      rw [hcast']; refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hj : j.1 ≤ k.1 <;> by_cases hi : i.1 ≤ k.1 <;> simp [hj, hi]
    have hsq : (|∑ i : Fin (k.1 + 1), ∑ j : Fin dA,
        if ¬ j.1 ≤ k.1 then (E₁ (Fin.castLE k.2 i) j * E₂ j (Fin.castLE k.2 i)).re
        else 0|) ^ 2 ≤ (Real.sqrt (((k.1 + 1 : ℕ) : ℝ)) * Real.sqrt off) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hoff_nn]
      exact (pow_le_pow_left₀ (abs_nonneg _) htri 2).trans
        (hcs.trans (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)))
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq
  have hpos : (0 : ℝ) < ((k.1 + 1 : ℕ) : ℝ) := by positivity
  rw [← sub_div, abs_div, abs_of_pos hpos]
  calc _ ≤ (Real.sqrt (((k.1 + 1 : ℕ) : ℝ)) * Real.sqrt off) / ((k.1 + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hnum hpos.le
    _ = Real.sqrt (off / ((k.1 + 1 : ℕ) : ℝ)) := by
        rw [Real.sqrt_div hoff_nn]
        conv_lhs => arg 2; rw [← Real.mul_self_sqrt hpos.le]
        exact mul_div_mul_left _ _ (Real.sqrt_pos.mpr hpos).ne'

private lemma layer_cake_corr_err {dA K : ℕ} (hK : 1 ≤ K) (mult : Fin dA → ℕ)
    (lam w : Fin dA → ℝ) (hw_nn : ∀ k, 0 ≤ w k)
    (hlam_eq : ∀ i, lam i = ∑ k : Fin dA, if i.1 ≤ k.1 then w k else 0)
    (hp_sum : ∑ k : Fin dA, w k * ((k.1 + 1 : ℕ) : ℝ) = 1)
    (E₁ E₂ : Matrix (Fin dA) (Fin dA) ℂ)
    (hE₁_row : ∀ i, ∑ j : Fin dA, ‖E₁ i j‖ ^ 2 ≤ 1)
    (hE₂_col : ∀ j, ∑ i : Fin dA, ‖E₂ i j‖ ^ 2 ≤ 1)
    {B η : ℝ} (hB : 0 ≤ B) (hη : 0 < η)
    (hL1 : ∑ k : Fin dA, |((mult k * (k.1 + 1) : ℕ) : ℝ) / (K : ℝ) -
      w k * ((k.1 + 1 : ℕ) : ℝ)| ≤ η / 2)
    (hlc₂ : ∑ k : Fin dA, w k * (∑ i : Fin dA, ∑ j : Fin dA,
      if (i.1 ≤ k.1 ∧ ¬ j.1 ≤ k.1) ∨ (¬ i.1 ≤ k.1 ∧ j.1 ≤ k.1) then ‖E₂ i j‖ ^ 2 else 0) ≤
      2 * B) :
    |((blockDiagEt mult E₁ * blockDiagEt mult E₂).trace.re) / (K : ℝ) -
      ((Matrix.diagonal (fun i ↦ (lam i : ℂ)) * E₁ * E₂).trace).re| ≤
      2 * Real.sqrt B + η := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  let p : Fin dA → ℝ := fun k ↦ w k * ((k.1 + 1 : ℕ) : ℝ)
  have hp_nn (k : Fin dA) : 0 ≤ p k := mul_nonneg (hw_nn k) (by positivity)
  let offCut (k : Fin dA) : ℝ := ∑ i : Fin dA, ∑ j : Fin dA,
    if (i.1 ≤ k.1 ∧ ¬ j.1 ≤ k.1) ∨ (¬ i.1 ≤ k.1 ∧ j.1 ≤ k.1) then ‖E₂ i j‖ ^ 2 else 0
  have hoff_nn (k : Fin dA) : 0 ≤ offCut k :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  let α : Fin dA → ℝ := fun k ↦
    (∑ i : Fin (k.1 + 1), ∑ j : Fin (k.1 + 1),
      (E₁ (Fin.castLE k.2 i) (Fin.castLE k.2 j) *
        E₂ (Fin.castLE k.2 j) (Fin.castLE k.2 i)).re) / ((k.1 + 1 : ℕ) : ℝ)
  let β : Fin dA → ℝ := fun k ↦
    (∑ i : Fin (k.1 + 1), ∑ j : Fin dA,
      (E₁ (Fin.castLE k.2 i) j * E₂ j (Fin.castLE k.2 i)).re) / ((k.1 + 1 : ℕ) : ℝ)
  have hα_le (k : Fin dA) : |α k| ≤ 1 := by
    have h1 : |∑ i : Fin (k.1 + 1), ∑ j : Fin (k.1 + 1),
        (E₁ (Fin.castLE k.2 i) (Fin.castLE k.2 j) *
          E₂ (Fin.castLE k.2 j) (Fin.castLE k.2 i)).re| ≤ ((k.1 + 1 : ℕ) : ℝ) := by
      calc _ ≤ ∑ i : Fin (k.1 + 1), ∑ j : Fin (k.1 + 1),
              ‖E₁ (Fin.castLE k.2 i) (Fin.castLE k.2 j)‖ *
              ‖E₂ (Fin.castLE k.2 j) (Fin.castLE k.2 i)‖ := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul])
        _ ≤ ∑ _i : Fin (k.1 + 1), (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (k.1 + 1)))
              (fun j ↦ ‖E₁ (Fin.castLE k.2 i) (Fin.castLE k.2 j)‖)
              (fun j ↦ ‖E₂ (Fin.castLE k.2 j) (Fin.castLE k.2 i)‖)
            have hle_sum (f : Fin dA → ℝ) (hf : ∀ q, 0 ≤ f q) :
                ∑ j : Fin (k.1 + 1), f (Fin.castLE k.2 j) ≤ ∑ q : Fin dA, f q := by
              rw [fin_castLE_sum k]
              exact Finset.sum_le_sum fun q _ ↦ by split_ifs; exacts [le_rfl, hf q]
            have hf1 := (hle_sum _ fun _ ↦ sq_nonneg _).trans (hE₁_row (Fin.castLE k.2 i))
            have hf2 := (hle_sum _ fun _ ↦ sq_nonneg _).trans (hE₂_col (Fin.castLE k.2 i))
            have hsq : (∑ j : Fin (k.1 + 1), ‖E₁ (Fin.castLE k.2 i) (Fin.castLE k.2 j)‖ *
                ‖E₂ (Fin.castLE k.2 j) (Fin.castLE k.2 i)‖) ^ 2 ≤ 1 ^ 2 := by
              rw [one_pow]
              exact hcs.trans ((mul_le_mul hf1 hf2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
                zero_le_one).trans (by norm_num))
            exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) zero_le_one).mp hsq
        _ = ((k.1 + 1 : ℕ) : ℝ) := by simp
    dsimp [α]; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((k.1 + 1 : ℕ) : ℝ))]
    exact (div_le_one (by positivity)).mpr h1
  have hA_eq : ((blockDiagEt mult E₁ * blockDiagEt mult E₂).trace.re) / (K : ℝ) =
      ∑ k : Fin dA, (((mult k * (k.1 + 1) : ℕ) : ℝ) / (K : ℝ)) * α k := by
    rw [blockDiagEt_trace_mul, Complex.re_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
      Complex.re_sum, α]
    rw [Nat.cast_mul]; field_simp [hK_pos.ne', (by positivity : ((k.1 + 1 : ℕ) : ℝ) ≠ 0)]
  have hρ_eq : ((Matrix.diagonal (fun i ↦ (lam i : ℂ)) * E₁ * E₂).trace).re =
      ∑ k : Fin dA, p k * β k := by
    rw [Matrix.trace, Complex.re_sum]
    calc ∑ i : Fin dA, ((Matrix.diagonal (fun r ↦ (lam r : ℂ)) * E₁ * E₂).diag i).re
        = ∑ i : Fin dA, lam i * ∑ j : Fin dA, (E₁ i j * E₂ j i).re :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Matrix.diag_apply, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_apply,
              Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
              Complex.re_sum]
      _ = ∑ i : Fin dA, (∑ k : Fin dA, if i.1 ≤ k.1 then w k else 0) *
            ∑ j : Fin dA, (E₁ i j * E₂ j i).re :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hlam_eq i]
      _ = ∑ k : Fin dA, w k * ∑ i : Fin dA,
            if i.1 ≤ k.1 then ∑ j : Fin dA, (E₁ i j * E₂ j i).re else 0 := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
      _ = ∑ k : Fin dA, p k * β k := Finset.sum_congr rfl fun k _ ↦ by
          dsimp [p, β]; rw [← fin_castLE_sum k]
          field_simp [(by positivity : ((k.1 + 1 : ℕ) : ℝ) ≠ 0)]
  rw [hA_eq, hρ_eq]
  have hsplit : (∑ k : Fin dA, (((mult k * (k.1 + 1) : ℕ) : ℝ) / (K : ℝ)) * α k) -
      (∑ k : Fin dA, p k * β k) =
      (∑ k : Fin dA, (((mult k * (k.1 + 1) : ℕ) : ℝ) / (K : ℝ) - p k) * α k) +
      (∑ k : Fin dA, p k * (α k - β k)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit]; refine (abs_add_le _ _).trans ?_
  have hpart1 : |∑ k : Fin dA, (((mult k * (k.1 + 1) : ℕ) : ℝ) / (K : ℝ) - p k) * α k| ≤ η := by
    calc _ ≤ ∑ k : Fin dA, |((mult k * (k.1 + 1) : ℕ) : ℝ) / (K : ℝ) - p k| * |α k| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by rw [abs_mul])
      _ ≤ ∑ k : Fin dA, |((mult k * (k.1 + 1) : ℕ) : ℝ) / (K : ℝ) - p k| * 1 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hα_le k) (abs_nonneg _)
      _ ≤ η / 2 := by simpa [p] using hL1
      _ ≤ η := by linarith
  have hpart2 : |∑ k : Fin dA, p k * (α k - β k)| ≤ 2 * Real.sqrt B := by
    have htri : |∑ k : Fin dA, p k * (α k - β k)| ≤
        ∑ k : Fin dA, Real.sqrt (p k) *
          (Real.sqrt (p k) * Real.sqrt (offCut k / ((k.1 + 1 : ℕ) : ℝ))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (hp_nn k), ← mul_assoc, Real.mul_self_sqrt (hp_nn k)]
      exact mul_le_mul_of_nonneg_left (layer_cake_corr_block_diff k E₁ E₂ hE₁_row) (hp_nn k)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin dA))
      (fun k ↦ Real.sqrt (p k))
      (fun k ↦ Real.sqrt (p k) * Real.sqrt (offCut k / ((k.1 + 1 : ℕ) : ℝ)))
    have hsum1 : ∑ k : Fin dA, Real.sqrt (p k) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hp_nn _)]; exact hp_sum
    have hsum2 : ∑ k : Fin dA,
        (Real.sqrt (p k) * Real.sqrt (offCut k / ((k.1 + 1 : ℕ) : ℝ))) ^ 2 ≤ 2 * B := by
      have heq : ∑ k : Fin dA,
          (Real.sqrt (p k) * Real.sqrt (offCut k / ((k.1 + 1 : ℕ) : ℝ))) ^ 2 =
          ∑ k : Fin dA, w k * offCut k := Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_pow, Real.sq_sqrt (hp_nn k),
          Real.sq_sqrt (div_nonneg (hoff_nn k) (by positivity))]
        dsimp [p]; field_simp [(by positivity : ((k.1 + 1 : ℕ) : ℝ) ≠ 0)]
      rw [heq]; exact hlc₂
    have hsq : |∑ k : Fin dA, p k * (α k - β k)| ^ 2 ≤ (2 * Real.sqrt B) ^ 2 := by
      calc _ ≤ (∑ k : Fin dA, Real.sqrt (p k) *
              (Real.sqrt (p k) * Real.sqrt (offCut k / ((k.1 + 1 : ℕ) : ℝ)))) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) htri 2
        _ ≤ 1 * (2 * B) := by
            rw [← hsum1]; exact hcs.trans (mul_le_mul_of_nonneg_left hsum2 (by positivity))
        _ ≤ 4 * B := by linarith
        _ = (2 * Real.sqrt B) ^ 2 := by rw [mul_pow, Real.sq_sqrt hB]; ring
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq
  linarith

/-- A Hermitian positive contraction (`0 ≤ ⟨u, A u⟩ ≤ ‖u‖^2`) has operator norm at most `1`. -/
lemma cstarMatrix_norm_le_one_of_pos_le {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hAh : A.IsHermitian)
    (hpos : ∀ u : n → ℂ, 0 ≤ (star u ⬝ᵥ (A *ᵥ u)).re)
    (hle : ∀ u : n → ℂ, (star u ⬝ᵥ (A *ᵥ u)).re ≤ ∑ i : n, ‖u i‖ ^ 2) :
    ‖CStarMatrix.ofMatrix A‖ ≤ 1 := by
  classical
  have hspec := isHermitian_spectral_eq hAh
  let UA : Matrix n n ℂ := hAh.eigenvectorUnitary
  have hUAl : UAᴴ * UA = 1 := Matrix.mem_unitaryGroup_iff'.mp hAh.eigenvectorUnitary.2
  have hUAr : UA * UAᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hAh.eigenvectorUnitary.2
  rw [hspec, cstarMatrix_norm_conj_unitary hUAl hUAr]
  refine cstarMatrix_norm_diagonal_le _ zero_le_one fun i ↦ ?_
  let u : n → ℂ := fun j ↦ UA j i
  have hu_norm : ∑ j : n, ‖u j‖ ^ 2 = 1 := by
    have h := congrArg (fun M : Matrix _ _ ℂ ↦ (M i i).re) hUAl
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re, Complex.re_sum] at h
    rw [← h]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.conjTranspose_apply, re_conj_mul_self]
  have hu_eig : star u ⬝ᵥ (A *ᵥ u) = (hAh.eigenvalues i : ℂ) := by
    have h1 : UAᴴ * A * UA = Matrix.diagonal (RCLike.ofReal ∘ hAh.eigenvalues) := by
      conv_lhs => rw [hspec]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUAl, Matrix.one_mul,
        Matrix.mul_assoc, hUAl, Matrix.mul_one]
    have h2 := congrArg (fun M : Matrix _ _ ℂ ↦ M i i) h1
    rw [Matrix.diagonal_apply_eq] at h2
    change (UAᴴ * A * UA) i i = (hAh.eigenvalues i : ℂ) at h2
    rw [← h2]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec, u,
      Finset.mul_sum, Finset.sum_mul, Pi.star_apply]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun s _ ↦ by ring
  have h0 : 0 ≤ hAh.eigenvalues i := by
    have := hpos u; rwa [hu_eig, Complex.ofReal_re] at this
  have h1 : hAh.eigenvalues i ≤ 1 := by
    have := hle u; rwa [hu_eig, hu_norm, Complex.ofReal_re] at this
  simp [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0, h1]

private lemma sorted_density_diag {dA dB : ℕ} (V : Matrix (Fin dA) (Fin dB) ℂ)
    (hV : frobNormSq V = 1) :
    ∃ (U : Matrix (Fin dA) (Fin dA) ℂ) (lam : Fin dA → ℝ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Antitone lam ∧ (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧
      Uᴴ * (V * Vᴴ) * U = Matrix.diagonal (fun i ↦ (lam i : ℂ)) := by
  have hρ : (V * Vᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self V
  let U₀ : Matrix (Fin dA) (Fin dA) ℂ := hρ.eigenvectorUnitary
  let ev : Fin dA → ℝ := hρ.eigenvalues
  let σ : Equiv.Perm (Fin dA) := Tuple.sort (fun i ↦ OrderDual.toDual (ev i))
  let lam : Fin dA → ℝ := ev ∘ σ
  let U : Matrix (Fin dA) (Fin dA) ℂ := U₀.submatrix id σ
  have hU₀l : U₀ᴴ * U₀ = 1 := Matrix.mem_unitaryGroup_iff'.mp hρ.eigenvectorUnitary.2
  have hU₀r : U₀ * U₀ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hρ.eigenvectorUnitary.2
  have hUl : Uᴴ * U = 1 := by
    ext i j; simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      id_eq, Matrix.one_apply]
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      σ.injective.eq_iff] using congrArg (fun M : Matrix _ _ ℂ ↦ M (σ i) (σ j)) hU₀l
  have hUr : U * Uᴴ = 1 := by
    ext i j; simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      id_eq, Matrix.one_apply]
    rw [Equiv.sum_comp σ (fun k ↦ U₀ i k * star (U₀ j k))]
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      congrArg (fun M : Matrix _ _ ℂ ↦ M i j) hU₀r
  have hρ_diag : Uᴴ * (V * Vᴴ) * U = Matrix.diagonal (fun i ↦ (lam i : ℂ)) := by
    have h0 : U₀ᴴ * (V * Vᴴ) * U₀ = Matrix.diagonal (RCLike.ofReal ∘ ev) := by
      conv_lhs => rw [isHermitian_spectral_eq hρ]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU₀l, Matrix.one_mul,
        Matrix.mul_assoc, hU₀l, Matrix.mul_one]
    ext i j
    have h1 : (Uᴴ * (V * Vᴴ) * U) i j = (U₀ᴴ * (V * Vᴴ) * U₀) (σ i) (σ j) := by
      simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
    rw [h1, h0]
    simp only [Matrix.diagonal_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
      lam, σ.injective.eq_iff]
  have hlam_anti : Antitone lam := by
    intro i j hij
    exact OrderDual.toDual_le_toDual.mp (Tuple.monotone_sort (fun r ↦ OrderDual.toDual (ev r)) hij)
  have hlam_nn (i : Fin dA) : 0 ≤ lam i := by
    have hpos : ((Uᴴ * V) * (Uᴴ * V)ᴴ) i i = (lam i : ℂ) := by
      have hm : (Uᴴ * V) * (Uᴴ * V)ᴴ = Uᴴ * (V * Vᴴ) * U := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hm, hρ_diag]; simp
    have hre := congrArg Complex.re hpos
    rw [Matrix.mul_apply, Complex.re_sum, Complex.ofReal_re] at hre
    rw [← hre]; exact Finset.sum_nonneg fun j _ ↦ by
      rw [Matrix.conjTranspose_apply, re_mul_conj_self]; exact sq_nonneg _
  have hlam_sum : ∑ i : Fin dA, lam i = 1 := by
    have h1 : (Uᴴ * (V * Vᴴ) * U).trace.re = 1 := by
      rw [Matrix.trace_mul_cycle, hUr, Matrix.one_mul]
      exact (frobNormSq_eq_trace_mul_conjTranspose V).trans hV
    rw [hρ_diag, Matrix.trace_diagonal, Complex.re_sum] at h1; simpa using h1
  exact ⟨U, lam, hUl, hUr, hlam_anti, hlam_nn, hlam_sum, hρ_diag⟩

/-- Connes layer-cake block-diagonal extraction: turns a finite-dimensional almost-synchronous
bipartite PVM strategy into a single unital matrix algebra `M_K(ℂ)` with normalized trace `tr/K`
and an exact POVM `{A x a}` that is almost projective and matches `Re tr(ρ E_{x,a} E_{y,b})`. -/
lemma connes_layer_cake_block_diagonal {dA dB nX m : ℕ}
    (hdA : 1 ≤ dA) (V : Matrix (Fin dA) (Fin dB) ℂ) (hV : frobNormSq V = 1)
    (E : Fin nX → Fin m → Matrix (Fin dA) (Fin dA) ℂ)
    (F : Fin nX → Fin m → Matrix (Fin dB) (Fin dB) ℂ)
    (hEh : ∀ x a, (E x a).IsHermitian) (hE2 : ∀ x a, E x a * E x a = E x a)
    (hEsum : ∀ x, ∑ a, E x a = 1)
    (hFh : ∀ x a, (F x a).IsHermitian) (hF2 : ∀ x a, F x a * F x a = F x a)
    {εc η : ℝ} (hη : 0 < η)
    (hcomm : ∀ x a, frobNormSq (E x a * V - V * (F x a)ᵀ) ≤ εc) :
    ∃ (K : ℕ) (_ : 1 ≤ K) (A : Fin nX → Fin m → Matrix (Fin K) (Fin K) ℂ),
      (∀ x a, (A x a).IsHermitian) ∧
      (∀ x a (v : Fin K → ℂ), 0 ≤ (star v ⬝ᵥ (A x a *ᵥ v)).re) ∧
      (∀ x a, ‖CStarMatrix.ofMatrix (A x a)‖ ≤ 1) ∧
      (∀ x, ∑ a, A x a = 1) ∧
      (∀ x a, ((A x a - A x a * A x a).trace.re) / (K : ℝ) ≤
        Real.sqrt (Real.sqrt εc) + η) ∧
      (∀ x y a b, |((A x a * A y b).trace.re) / (K : ℝ) -
        ((V * Vᴴ * E x a * E y b).trace).re| ≤
        2 * Real.sqrt (Real.sqrt (Real.sqrt εc)) + η) := by
  classical
  obtain ⟨U, lam, hUl, hUr, hlam_anti, hlam_nn, hlam_sum, hρ_diag⟩ := sorted_density_diag V hV
  let lamExt : ℕ → ℝ := fun k ↦ if h : k < dA then lam ⟨k, h⟩ else 0
  let w : Fin dA → ℝ := fun k ↦ lamExt k.1 - lamExt (k.1 + 1)
  let p : Fin dA → ℝ := fun k ↦ w k * ((k.1 + 1 : ℕ) : ℝ)
  obtain ⟨hw_nn, hlam_eq_sum_w, hp_nn, hp_sum⟩ :=
    layer_cake_weights lam hlam_anti hlam_nn hlam_sum
  obtain ⟨mult, hK_ge1, hL1_err⟩ := layer_cake_rational_mult hdA p hp_nn hp_sum hη
  let Idx := Σ k : Fin dA, Fin (mult k) × Fin (k.1 + 1)
  let K : ℕ := Fintype.card Idx
  have hK_eq : K = ∑ k : Fin dA, mult k * (k.1 + 1) := by
    simp [K, Idx, Fintype.card_sigma, Fintype.card_prod]
  rw [← hK_eq] at hK_ge1 hL1_err
  let Et : Fin nX → Fin m → Matrix (Fin dA) (Fin dA) ℂ := fun x a ↦ Uᴴ * E x a * U
  have hEt_h (x : Fin nX) (a : Fin m) : (Et x a).IsHermitian := by
    rw [Matrix.IsHermitian]; dsimp [Et]
    simp [Matrix.conjTranspose_mul, (hEh x a).eq, Matrix.mul_assoc]
  have hEt_2 (x : Fin nX) (a : Fin m) : Et x a * Et x a = Et x a := by
    dsimp [Et]
    calc Uᴴ * E x a * U * (Uᴴ * E x a * U)
        = Uᴴ * E x a * (U * Uᴴ) * E x a * U := by simp [Matrix.mul_assoc]
      _ = Uᴴ * (E x a * E x a) * U := by rw [hUr, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = Uᴴ * E x a * U := by rw [hE2]
  have hEt_sum (x : Fin nX) : ∑ a : Fin m, Et x a = 1 := by
    dsimp [Et]; rw [← Finset.sum_mul, ← Finset.mul_sum, hEsum x, Matrix.mul_one, hUl]
  have hEt_row_le (x : Fin nX) (a : Fin m) (i : Fin dA) : ∑ j : Fin dA, ‖Et x a i j‖ ^ 2 ≤ 1 := by
    have hnorm := (cstarMatrix_opNorm_le_iff (Et x a) zero_le_one).mp
      (cstarMatrix_norm_le_one_of_proj (hEt_h x a) (hEt_2 x a)) (Pi.single i 1)
    have h1 : ∑ j : Fin dA, ‖Et x a i j‖ ^ 2 = ∑ j : Fin dA, ‖(Et x a *ᵥ Pi.single i 1) j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmv : (Et x a *ᵥ Pi.single i (1 : ℂ)) j = Et x a j i := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hmv]
      have hsym := congrArg (fun M : Matrix _ _ ℂ ↦ M j i) (hEt_h x a).eq
      simp only [Matrix.conjTranspose_apply] at hsym
      rw [← hsym, Complex.star_def, Complex.norm_conj]
    have h2 : ∑ j : Fin dA, ‖(Pi.single i (1 : ℂ) : Fin dA → ℂ) j‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji]) (by simp)]; simp
    rw [h1]; linarith [hnorm, h2]
  have hEt_col_le (x : Fin nX) (a : Fin m) (j : Fin dA) : ∑ i : Fin dA, ‖Et x a i j‖ ^ 2 ≤ 1 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)) (hEt_row_le x a j)
    have hsym := congrArg (fun M : Matrix _ _ ℂ ↦ M i j) (hEt_h x a).eq
    simp only [Matrix.conjTranspose_apply] at hsym; rw [← hsym, Complex.star_def, Complex.norm_conj]
  have hlc_bound (x : Fin nX) (a : Fin m) :
      ∑ k : Fin dA, w k * (∑ i : Fin dA, ∑ j : Fin dA,
        if (i.1 ≤ k.1 ∧ ¬ j.1 ≤ k.1) ∨ (¬ i.1 ≤ k.1 ∧ j.1 ≤ k.1) then ‖Et x a i j‖ ^ 2 else 0) ≤
        2 * Real.sqrt (Real.sqrt εc) := by
    let sqρ := U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i) : ℂ)) * Uᴴ
    have hconj : Uᴴ * (E x a * sqρ - sqρ * E x a) * U =
        Et x a * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i) : ℂ)) -
        Matrix.diagonal (fun i ↦ (Real.sqrt (lam i) : ℂ)) * Et x a := by
      dsimp [Et, sqρ]; rw [Matrix.mul_sub, Matrix.sub_mul]
      congr 1
      · calc Uᴴ * (E x a * (U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i) : ℂ)) * Uᴴ)) * U
            = Uᴴ * E x a * U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i) : ℂ)) * (Uᴴ * U) := by
              simp [Matrix.mul_assoc]
          _ = _ := by rw [hUl, Matrix.mul_one]
      · calc Uᴴ * (U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i) : ℂ)) * Uᴴ * E x a) * U
            = (Uᴴ * U) * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i) : ℂ)) * (Uᴴ * E x a * U) := by
              simp [Matrix.mul_assoc]
          _ = _ := by rw [hUl, Matrix.one_mul]
    have hps := (powers_stormer_commutator V hV (hEh x a) (hE2 x a) (hFh x a) (hF2 x a)
      hUl hUr hlam_nn hρ_diag).trans (Real.sqrt_le_sqrt (hcomm x a))
    rw [← frobNormSq_conj_unitary hUr, hconj] at hps
    exact layer_cake_offCut_bound lam w hlam_anti hlam_nn hlam_sum hlam_eq_sum_w (Et x a)
      (hEt_row_le x a) (hEt_col_le x a) (Real.sqrt_nonneg _) hps
  let e : Idx ≃ Fin K := Fintype.equivFin Idx
  let A : Fin nX → Fin m → Matrix (Fin K) (Fin K) ℂ := fun x a ↦
    (blockDiagEt mult (Et x a)).submatrix e.symm e.symm
  have hA_h (x : Fin nX) (a : Fin m) : (A x a).IsHermitian := by
    ext i j; simpa [A, Matrix.conjTranspose_apply] using
      congrArg (fun M : Matrix _ _ ℂ ↦ M (e.symm i) (e.symm j))
        (blockDiagEt_isHermitian mult (hEt_h x a)).eq
  have hA_sum (x : Fin nX) : ∑ a : Fin m, A x a = 1 := by
    ext i j; simp only [A, Matrix.sum_apply, Matrix.submatrix_apply, Matrix.one_apply]
    rcases eq_i : e.symm i with ⟨k₁, c₁, i₁⟩; rcases eq_j : e.symm j with ⟨k₂, c₂, i₂⟩
    have hiff : i = j ↔ (⟨k₁, c₁, i₁⟩ : Idx) = ⟨k₂, c₂, i₂⟩ := by
      rw [← eq_i, ← eq_j, e.symm.injective.eq_iff]
    by_cases hk : k₁ = k₂
    · subst hk; by_cases hc : c₁ = c₂
      · subst hc
        have hsum : ∑ a : Fin m, blockDiagEt mult (Et x a) ⟨k₁, c₁, i₁⟩ ⟨k₁, c₁, i₂⟩ =
            (∑ a : Fin m, Et x a) (Fin.castLE k₁.2 i₁) (Fin.castLE k₁.2 i₂) := by
          rw [Matrix.sum_apply]; exact Finset.sum_congr rfl fun a _ ↦ by simp [blockDiagEt]
        rw [hsum, hEt_sum x, Matrix.one_apply]
        by_cases hij : i = j
        · have hi12 : i₁ = i₂ := by
            have := hiff.mp hij; simpa using this
          simp [hij, hi12]
        · have hi12 : i₁ ≠ i₂ := fun h ↦ hij (hiff.mpr (by rw [h]))
          simp [hij, Fin.ext_iff, Fin.ext_iff.not.mp hi12]
      · have hij : i ≠ j := fun h ↦ hc (by cases hiff.mp h; rfl)
        simp [blockDiagEt, hc, hij]
    · have hij : i ≠ j := fun h ↦ hk (congrArg Sigma.fst (hiff.mp h))
      simp [blockDiagEt, hk, hij]
  have hA_pos (x : Fin nX) (a : Fin m) (v : Fin K → ℂ) : 0 ≤ (star v ⬝ᵥ (A x a *ᵥ v)).re := by
    let wv : Idx → ℂ := v ∘ e
    have heq : star v ⬝ᵥ (A x a *ᵥ v) = star wv ⬝ᵥ (blockDiagEt mult (Et x a) *ᵥ wv) := by
      simp only [dotProduct, Matrix.mulVec, A, Matrix.submatrix_apply, wv, Function.comp_apply]
      rw [← Equiv.sum_comp e.symm]; refine Finset.sum_congr rfl fun idx₁ _ ↦ ?_
      simp only [Finset.mul_sum]; rw [← Equiv.sum_comp e.symm]
      exact Finset.sum_congr rfl fun idx₂ _ ↦ by simp
    rw [heq]; exact blockDiagEt_pos mult (hEt_h x a) (hEt_2 x a) wv
  have hA_norm (x : Fin nX) (a : Fin m) : ‖CStarMatrix.ofMatrix (A x a)‖ ≤ 1 := by
    refine cstarMatrix_norm_le_one_of_pos_le (hA_h x a) (hA_pos x a) fun u ↦ ?_
    have hsum_u : ∑ b : Fin m, (star u ⬝ᵥ (A x b *ᵥ u)).re = ∑ i : Fin K, ‖u i‖ ^ 2 := by
      rw [← Complex.re_sum]
      have hs : ∑ b : Fin m, star u ⬝ᵥ (A x b *ᵥ u) = star u ⬝ᵥ ((∑ b : Fin m, A x b) *ᵥ u) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
      rw [hs, hA_sum x, Matrix.one_mulVec, dotProduct, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ ↦ re_conj_mul_self (u i)
    rw [← hsum_u]; exact Finset.single_le_sum (fun b _ ↦ hA_pos x b u) (Finset.mem_univ a)
  have hmul_sub (x y : Fin nX) (a b : Fin m) :
      A x a * A y b =
        (blockDiagEt mult (Et x a) * blockDiagEt mult (Et y b)).submatrix e.symm e.symm := by
    ext i j; simp only [A, Matrix.mul_apply, Matrix.submatrix_apply]; rw [← Equiv.sum_comp e.symm]
  have hproj_err (x : Fin nX) (a : Fin m) :
      ((A x a - A x a * A x a).trace.re) / (K : ℝ) ≤ Real.sqrt (Real.sqrt εc) + η := by
    have htr_eq : (A x a - A x a * A x a).trace =
        (blockDiagEt mult (Et x a) -
          blockDiagEt mult (Et x a) * blockDiagEt mult (Et x a)).trace := by
      rw [Matrix.trace_sub, Matrix.trace_sub, hmul_sub, trace_submatrix_equiv,
        trace_submatrix_equiv]
    rw [htr_eq]
    exact layer_cake_proj_err hK_ge1 mult w (Et x a) (hEt_h x a) (hEt_2 x a) hL1_err
      (hEt_row_le x a) (hEt_col_le x a) (hlc_bound x a) hη
  have hcorr_err (x y : Fin nX) (a b : Fin m) :
      |((A x a * A y b).trace.re) / (K : ℝ) - ((V * Vᴴ * E x a * E y b).trace).re| ≤
        2 * Real.sqrt (Real.sqrt (Real.sqrt εc)) + η := by
    have htr1 : (A x a * A y b).trace =
        (blockDiagEt mult (Et x a) * blockDiagEt mult (Et y b)).trace := by
      rw [hmul_sub, trace_submatrix_equiv]
    have htr2 : (V * Vᴴ * E x a * E y b).trace =
        (Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Et x a * Et y b).trace := by
      have h1 : Uᴴ * (V * Vᴴ * E x a * E y b) * U =
          Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Et x a * Et y b := by
        rw [← hρ_diag]; dsimp [Et]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul,
          ← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul]
      rw [← h1, Matrix.trace_mul_comm (Uᴴ * _) U, ← Matrix.mul_assoc U, hUr, Matrix.one_mul]
    rw [htr1, htr2]
    exact layer_cake_corr_err hK_ge1 mult lam w hw_nn hlam_eq_sum_w hp_sum (Et x a) (Et y b)
      (hEt_row_le x a) (hEt_col_le y b) (Real.sqrt_nonneg _) hη hL1_err (hlc_bound y b)
  exact ⟨K, hK_ge1, A, hA_h, hA_pos, hA_norm, hA_sum, hproj_err, hcorr_err⟩

end PowersStormerAndLayerCake

end VonNeumannAlgebra
