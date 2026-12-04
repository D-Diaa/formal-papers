module

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquaresBackwardError.KarlsonWalden

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete `Fin 2` Evaluations and Sharpness Witnesses for Least-Squares Backward Error

Explicit `2 × 2` evaluations and sharpness witnesses over `ℝ` (`Matrix (Fin 2) (Fin 2) ℝ`)
across the variational, spectral, and Karlson–Waldén backward-error theory:

1. `Matrix.lsBackwardErrorSq_one_two_smul_one_fin_two`: explicit evaluation
   `lsBackwardErrorSq 1 (2 • 1) 1 1 = 1` via Sun's variational equivalence.
2. `Matrix.lsBackwardErrorInftySq_one_one_zero_fin_two` and
   `Matrix.exists_lsBackwardErrorInftySq_range_gap_fin_two`: sharpness of the range hypothesis in
   Sun's `θ = ∞` theorem (`lsBackwardErrorInftySq 1 1 0 = 2 > 0` while
   `lsBinaryBackwardError 1 (lsConsistentR 1 1 0 0) ^ 2 = 0`).
3. `Matrix.lsBinaryBackwardError_diagonal_fin_two_sq` and
   `Matrix.lsBinaryBackwardError_diagonal_fin_two_negEig`: explicit negative-eigenvalue evaluation
   on `diagonal ![2, 1]` and `diagonal ![1, 3]`, where `A * Aᵀ - R * Rᵀ = diagonal ![3, -8]`
   gives `lsBinaryBackwardError A R ^ 2 = 2 < 10 = ‖R‖ ^ 2`.
4. `Matrix.lsBinaryBackwardError_one_two_smul_one_fin_two_sq` and
   `Matrix.exists_not_lsBinaryBackwardError_le_compl_pinv_fin_two`: necessity of the `‖A‖ ^ 2`
   term in `lsBinaryBackwardError_le_sqrt_frobenius_sq_add_compl_pinv`.
5. `Matrix.karlsonWalden_one_one_fin_two`, `Matrix.lsBinaryBackwardError_one_one_fin_two`, and
   `Matrix.exists_karlsonWalden_lt_lsBinaryBackwardError_fin_two`: strict `1 < √2` separation
   attaining equality in `lsBinaryBackwardError_le_sqrt_two_mul_karlsonWalden`.

## Main declarations

- `Matrix.lsBackwardErrorSq_one_two_smul_one_fin_two`
- `Matrix.exists_lsConsistentR_and_lsBackwardError_fin_two`
- `Matrix.lsBackwardErrorInftySq_one_one_zero_fin_two`
- `Matrix.lsBinaryBackwardError_lsConsistentR_one_one_zero_fin_two`
- `Matrix.exists_lsBackwardErrorInftySq_range_gap_fin_two`
- `Matrix.lsBinaryBackwardError_diagonal_fin_two_sq`
- `Matrix.lsBinaryBackwardError_diagonal_fin_two_negEig`
- `Matrix.exists_lsBinaryBackwardError_negEig_fin_two`
- `Matrix.lsBinaryBackwardError_one_two_smul_one_fin_two_sq`
- `Matrix.exists_not_lsBinaryBackwardError_le_compl_pinv_fin_two`
- `Matrix.karlsonWalden_one_one_fin_two`
- `Matrix.lsBinaryBackwardError_one_one_fin_two`
- `Matrix.exists_karlsonWalden_lt_lsBinaryBackwardError_fin_two`
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Matrix

/-- Concrete `2 × 2` witness on `Fin 2` verifying non-vacuity of `Matrix.lsConsistentR`,
Sun's variational equivalence `lsBackwardErrorSq = lsBinaryBackwardError ^ 2`, and strict
positivity of the backward error. -/
theorem exists_lsConsistentR_and_lsBackwardError_fin_two :
    ∃ (A B X : Matrix (Fin 2) (Fin 2) ℝ),
      0 < lsBackwardErrorSq A B X 1 ∧
        lsBackwardErrorSq A B X 1 = lsBinaryBackwardError A (lsConsistentR A B X 1) ^ 2 := by
  have hsun : lsBackwardErrorSq (1 : Matrix (Fin 2) (Fin 2) ℝ)
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1 =
      lsBinaryBackwardError (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (lsConsistentR (1 : Matrix (Fin 2) (Fin 2) ℝ)
          ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1) ^ 2 := by
    simpa only [inv_one] using lsBackwardErrorSq_eq_lsBinaryBackwardError_sq_of_pos
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 one_pos
  have hpos : 0 < lsBackwardErrorSq (1 : Matrix (Fin 2) (Fin 2) ℝ)
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1 := by
    have hR : lsConsistentR (1 : Matrix (Fin 2) (Fin 2) ℝ)
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1 =
        (1 / 2 : ℝ) • Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (-1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      have hC : (Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (-1 : Matrix (Fin 2) (Fin 2) ℝ)).pinv =
          (1 / 2 : ℝ) • Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) ℝ)
            (-1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        let C : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℝ :=
          Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) (-1 : Matrix (Fin 2) (Fin 2) ℝ)
        let P : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
          (1 / 2 : ℝ) • Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) ℝ)
            (-1 : Matrix (Fin 2) (Fin 2) ℝ)
        change C.pinv = P
        have hPC : P * C = 1 := by
          rw [← Matrix.ext_iff]
          simp only [P, C, Fin.forall_fin_two, Matrix.mul_apply, Fintype.sum_sum_type,
            Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.smul_apply,
            Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.neg_apply,
            Matrix.one_apply, smul_eq_mul]
          norm_num
        refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
        · rw [← Matrix.ext_iff]
          simp only [C, P, Sum.forall, Fin.forall_fin_two, Matrix.mul_apply, Fintype.sum_sum_type,
            Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.smul_apply,
            Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.neg_apply,
            Matrix.one_apply, smul_eq_mul]
          norm_num
        · rw [hPC, Matrix.one_mul]
        · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, ← Matrix.ext_iff]
          simp only [C, P, Sum.forall, Fin.forall_fin_two, Matrix.transpose_apply, Matrix.mul_apply,
            Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
            Matrix.smul_apply, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
            Matrix.neg_apply, Matrix.one_apply, smul_eq_mul]
          norm_num
        · rw [hPC]
          exact isHermitian_one
      rw [lsConsistentR_def, neg_one_smul, hC, Matrix.one_mul,
        show (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 = 1 by ext i j; simp; ring,
        Matrix.one_mul]
    have hgram : (1 : Matrix (Fin 2) (Fin 2) ℝ) * 1ᵀ -
        lsConsistentR (1 : Matrix (Fin 2) (Fin 2) ℝ)
          ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1 *
        (lsConsistentR (1 : Matrix (Fin 2) (Fin 2) ℝ)
          ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1)ᵀ =
        (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hR]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fintype.sum_sum_type] <;> norm_num
    have hRnorm : ‖lsConsistentR (1 : Matrix (Fin 2) (Fin 2) ℝ)
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1‖ ^ 2 = 1 := by
      rw [hR, frobenius_norm_sq_eq_trace_mul_transpose]
      simp [trace, Matrix.mul_apply, Fintype.sum_sum_type]
      norm_num
    rw [hsun, lsBinaryBackwardError_sq_eq_frobenius_add_negEigSum, hRnorm]
    have heig_nonneg : ∀ i : Fin 2, 0 ≤
        (isHermitian_sub_mul_transpose (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (lsConsistentR (1 : Matrix (Fin 2) (Fin 2) ℝ)
            ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1)).eigenvalues i := by
      intro i
      have hmem := (isHermitian_sub_mul_transpose (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (lsConsistentR (1 : Matrix (Fin 2) (Fin 2) ℝ)
          ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1)).eigenvalues_mem_spectrum_real i
      have hspec_eq := congrArg (spectrum ℝ) hgram
      rw [hspec_eq] at hmem
      have hspec : spectrum ℝ ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = {1 / 2} := by
        rw [← diagonal_one, ← diagonal_smul, spectrum_diagonal]
        ext x
        simp [eq_comm]
      rw [hspec, Set.mem_singleton_iff] at hmem
      linarith
    have hsum0 : ∑ i : Fin 2, min
        ((isHermitian_sub_mul_transpose (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (lsConsistentR (1 : Matrix (Fin 2) (Fin 2) ℝ)
            ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1)).eigenvalues i) 0 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ min_eq_right (heig_nonneg i)
    linarith
  exact ⟨1, (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ), 1, hpos, hsun⟩

/-- Concrete `Fin 2` sharpness witness showing necessity of the range condition in Sun's
`θ = ∞` theorem: for `A = 1`, `B = 1`, `X = 0`, `τ = 0`, the range condition fails,
`lsBackwardErrorInftySq 1 1 0 = 2`, while
`lsBinaryBackwardError 1 (lsConsistentR 1 1 0 0) ^ 2 = 0`. -/
theorem exists_lsBackwardErrorInftySq_range_gap_fin_two :
    ∃ (A B X : Matrix (Fin 2) (Fin 2) ℝ),
      ¬ (LinearMap.range (B - A * X)ᵀ.mulVecLin ≤
        LinearMap.range (Matrix.fromRows X (0 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ.mulVecLin) ∧
        lsBackwardErrorInftySq A B X = 2 ∧
        lsBinaryBackwardError A (lsConsistentR A B X 0) ^ 2 = 0 := by
  refine ⟨1, 1, 0, ?_, ?_, ?_⟩
  · intro hle
    have h0 : (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) ∈
        LinearMap.range ((1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 * 0)ᵀ.mulVecLin := by
      refine ⟨Pi.single 0 1, ?_⟩
      simp
    obtain ⟨v, hv⟩ := hle h0
    have hzero : (Matrix.fromRows (0 : Matrix (Fin 2) (Fin 2) ℝ) 0)ᵀ.mulVecLin v = 0 := by
      ext i
      simp
    rw [hzero] at hv
    have h1 := congrFun hv 0
    simp at h1
  · have hset : {v : ℝ | ∃ E : Matrix (Fin 2) (Fin 2) ℝ,
        (1 + E)ᵀ * (1 + E) * 0 = (1 + E)ᵀ * 1 ∧ v = ‖E‖ ^ 2} = {2} := by
      ext v
      simp only [Matrix.mul_zero, Matrix.mul_one, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨E, hE, rfl⟩
        have hE1 : E = -1 := by
          have hT := congrArg Matrix.transpose hE.symm
          rw [transpose_transpose, transpose_zero] at hT
          ext i j
          have hij := congrFun (congrFun hT i) j
          simp at hij ⊢
          linarith
        rw [hE1, norm_neg, frobenius_norm_sq_eq_trace_mul_transpose]
        simp
      · rintro rfl
        refine ⟨-1, by simp, ?_⟩
        rw [norm_neg, frobenius_norm_sq_eq_trace_mul_transpose]
        simp
    rw [lsBackwardErrorInftySq_def, hset, csInf_singleton]
  · have hR : lsConsistentR (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 := by
      have hC : Matrix.fromRows (0 : Matrix (Fin 2) (Fin 2) ℝ)
          (-(0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
        ext (i | i) j <;> simp
      rw [lsConsistentR_def, hC, pinv_zero, Matrix.mul_zero]
    rw [hR, lsBinaryBackwardError_zero_right, sq, zero_mul]

/-- Concrete `Fin 2` witness evaluating the spectral trace-negative formula on
`A = diagonal ![2, 1]` and `R = diagonal ![1, 3]`, where `A * Aᵀ - R * Rᵀ = diagonal ![3, -8]`
and `lsBinaryBackwardError A R ^ 2 = 2`. -/
theorem exists_lsBinaryBackwardError_negEig_fin_two :
    ∃ (A R : Matrix (Fin 2) (Fin 2) ℝ),
      lsBinaryBackwardError A R ^ 2 = 2 ∧ lsBinaryBackwardError A R = Real.sqrt 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
  let R : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 3]
  have hsq : lsBinaryBackwardError A R ^ 2 = 2 := by
    have hgram : A * Aᵀ - R * Rᵀ = diagonal ![3, -8] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, R] <;> norm_num
    have hR2 : ‖R‖ ^ 2 = 10 := by
      rw [frobenius_norm_sq_eq_trace_mul_transpose]
      simp [R, trace]
      norm_num
    have hsum : ∑ i : Fin 2, min ((isHermitian_sub_mul_transpose A R).eigenvalues i) 0 = -8 := by
      let hH := isHermitian_sub_mul_transpose A R
      have hspec := hH.spectrum_real_eq_range_eigenvalues
      have hspec_eq := congrArg (spectrum ℝ) hgram
      rw [hspec] at hspec_eq
      have hrange : Set.range hH.eigenvalues = {3, -8} := by
        rw [hspec_eq]
        ext x
        simp [spectrum_diagonal, or_comm]
      have htr : hH.eigenvalues 0 + hH.eigenvalues 1 = -5 := by
        have ht := hH.trace_eq_sum_eigenvalues
        have htr_eq := congrArg Matrix.trace hgram
        rw [ht] at htr_eq
        simp only [trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          RCLike.ofReal_real_eq_id, id_eq] at htr_eq
        linarith
      have h0 : hH.eigenvalues 0 ∈ ({3, -8} : Set ℝ) := hrange ▸ Set.mem_range_self 0
      have h1 : hH.eigenvalues 1 ∈ ({3, -8} : Set ℝ) := hrange ▸ Set.mem_range_self 1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h1
      rw [Fin.sum_univ_two]
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
        rw [h0, h1] at htr ⊢ <;> (try linarith) <;> norm_num
    rw [lsBinaryBackwardError_sq_eq_frobenius_add_negEigSum, hR2, hsum]
    norm_num
  exact ⟨A, R, hsq, by rw [← Real.sqrt_sq (lsBinaryBackwardError_nonneg A R), hsq]⟩

/-- Concrete `Fin 2` counterexample showing that the `Y = A` upper bound requires the
`‖A‖ ^ 2` term (`lsBinaryBackwardError A R ≤ √(‖A‖ ^ 2 + ‖(1 - A * A.pinv) * R‖ ^ 2)`) and
does NOT hold without `‖A‖ ^ 2`. -/
theorem exists_not_lsBinaryBackwardError_le_compl_pinv_fin_two :
    ∃ (A R : Matrix (Fin 2) (Fin 2) ℝ),
      ¬ (lsBinaryBackwardError A R ≤ ‖(1 - A * A.pinv) * R‖) := by
  refine ⟨1, (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ), ?_⟩
  have h1 : (1 - (1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ).pinv) *
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
    simp
  rw [h1, norm_zero, not_le]
  have hgram : (1 : Matrix (Fin 2) (Fin 2) ℝ) * 1ᵀ -
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ =
      (-3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    simp
    ring
  have hR2 : ‖(2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 = 8 := by
    rw [frobenius_norm_sq_eq_trace_mul_transpose]
    simp [trace]
    norm_num
  have hsum : ∑ i : Fin 2, min
      ((isHermitian_sub_mul_transpose (1 : Matrix (Fin 2) (Fin 2) ℝ)
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).eigenvalues i) 0 = -6 := by
    let hH := isHermitian_sub_mul_transpose (1 : Matrix (Fin 2) (Fin 2) ℝ)
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    have hspec := hH.spectrum_real_eq_range_eigenvalues
    have hspec_eq := congrArg (spectrum ℝ) hgram
    rw [hspec] at hspec_eq
    have hrange : Set.range hH.eigenvalues = {-3} := by
      rw [hspec_eq, ← diagonal_one, ← diagonal_smul]
      ext x
      simp [spectrum_diagonal, eq_comm]
    have h0 : hH.eigenvalues 0 = -3 := by
      have h := Set.mem_range_self (f := hH.eigenvalues) 0
      rw [hrange, Set.mem_singleton_iff] at h
      exact h
    have h1' : hH.eigenvalues 1 = -3 := by
      have h := Set.mem_range_self (f := hH.eigenvalues) 1
      rw [hrange, Set.mem_singleton_iff] at h
      exact h
    rw [Fin.sum_univ_two, h0, h1']
    norm_num
  have hsq : lsBinaryBackwardError (1 : Matrix (Fin 2) (Fin 2) ℝ)
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2 = 2 := by
    rw [lsBinaryBackwardError_sq_eq_frobenius_add_negEigSum, hR2, hsum]
    norm_num
  rw [← Real.sqrt_sq (lsBinaryBackwardError_nonneg _ _), hsq]
  positivity

/-- Concrete `Fin 2` separation witness between `Matrix.karlsonWalden` and
`Matrix.lsBinaryBackwardError`: for `A = 1` and `R = 1` on `Fin 2`,
`karlsonWalden 1 1 = 1 < √2 = lsBinaryBackwardError 1 1`, attaining the sharp `√2` ratio. -/
theorem exists_karlsonWalden_lt_lsBinaryBackwardError_fin_two :
    ∃ (A R : Matrix (Fin 2) (Fin 2) ℝ),
      karlsonWalden A R = 1 ∧
        lsBinaryBackwardError A R = Real.sqrt 2 ∧
        karlsonWalden A R < lsBinaryBackwardError A R := by
  have h1 : karlsonWalden (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    have hsq : karlsonWalden (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = 1 := by
      have hG := isHermitian_transpose_mul_self (1 : Matrix (Fin 2) (Fin 2) ℝ)
      rw [karlsonWalden_sq]
      have h2inv : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
          (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        apply inv_eq_left_inv
        ext a b
        simp
      have hterm : ∀ i : Fin 2, karlsonWaldenVec (1 : Matrix (Fin 2) (Fin 2) ℝ)
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (hG.eigenvectorBasis i).ofLp) ^ 2 = 1 / 2 := by
        intro i
        set u := (hG.eigenvectorBasis i).ofLp
        have hunorm : ‖WithLp.toLp 2 u‖ = 1 := by
          have h := hG.eigenvectorBasis.norm_eq_one i
          simpa only [u, WithLp.toLp_ofLp] using h
        have hu0 : u ≠ 0 := fun h0 ↦ by simp [h0] at hunorm
        rw [Matrix.one_mulVec, karlsonWaldenVec_sq_eq_dotProduct 1 hu0, transpose_one,
          Matrix.one_mul, Matrix.one_mulVec, hunorm, one_pow, one_smul,
          show (1 : Matrix (Fin 2) (Fin 2) ℝ) + 1 = (2 : ℝ) • 1 by ext a b; simp; ring,
          h2inv, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
        have huu : dotProduct u u = 1 := by
          have h := congrArg (· ^ 2) hunorm
          rw [EuclideanSpace.norm_sq_eq] at h
          simpa [dotProduct, sq] using h
        rw [huu, mul_one]
      simp_rw [hterm, Fin.sum_univ_two]
      norm_num
    rw [← Real.sqrt_sq (karlsonWalden_nonneg _ _), hsq, Real.sqrt_one]
  have h2 : lsBinaryBackwardError (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) = Real.sqrt 2 := by
    have hsq : lsBinaryBackwardError (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = 2 := by
      have hgram : (1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ -
          (1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = 0 := by simp
      have hR2 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 = 2 := by
        rw [frobenius_norm_sq_eq_trace_mul_transpose]
        simp [trace]
      have hsum : ∑ i : Fin 2, min
          ((isHermitian_sub_mul_transpose (1 : Matrix (Fin 2) (Fin 2) ℝ)
            (1 : Matrix (Fin 2) (Fin 2) ℝ)).eigenvalues i) 0 = 0 := by
        let hH := isHermitian_sub_mul_transpose (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (1 : Matrix (Fin 2) (Fin 2) ℝ)
        have heig : hH.eigenvalues = 0 := hH.eigenvalues_eq_zero_iff.mpr hgram
        have h0 : hH.eigenvalues 0 = 0 := congrFun heig 0
        have h1' : hH.eigenvalues 1 = 0 := congrFun heig 1
        rw [Fin.sum_univ_two, h0, h1']
        norm_num
      rw [lsBinaryBackwardError_sq_eq_frobenius_add_negEigSum, hR2, hsum, add_zero]
    rw [← Real.sqrt_sq (lsBinaryBackwardError_nonneg _ _), hsq]
  refine ⟨(1 : Matrix (Fin 2) (Fin 2) ℝ), (1 : Matrix (Fin 2) (Fin 2) ℝ), h1, h2, ?_⟩
  rw [h1, h2, ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one one_lt_two

end Matrix
