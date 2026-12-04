module

public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianHutchinson
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedRangeFinder

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Variance-Reduced Stochastic Trace Estimation (`Hutch++`)

Algebraic trace splitting, residual contraction, unbiasedness, high-probability relative error, and
`O(√(log(1 / δ)) / ε + log(1 / δ))` matrix-vector query complexity for the `Hutch++` stochastic
trace estimator on real positive semidefinite matrices:

1. **`Hutch++` operators and estimator**: range projector `Matrix.hutchPPRangeProj A S :=
   (A * S).rangeProjector`, compressed residual `Matrix.hutchPPResidual A S :=
   (1 - P) * A * (1 - P)`, and two-stage trace estimator `Matrix.hutchPPEst A S m G` combining the
   exact low-rank projection trace `(P * A * P).trace` with an `m`-sample Hutchinson estimate on
   `A.hutchPPResidual S`.
2. **Trace splitting, orthonormal compression, and residual contraction**: for every square matrix
   `A` and sketch `S`, `A.trace = (P * A * P).trace + (A.hutchPPResidual S).trace`; any factor `Q`
   with `Q * Qᵀ = P` (in particular any column-orthonormal basis of the range of `A * S`) satisfies
   `(Qᵀ * A * Q).trace = (P * A * P).trace`; `‖A.hutchPPResidual S‖_F ≤ ‖(1 - P) * A‖_F`; and
   `A.PosSemidef` implies `(A.hutchPPResidual S).PosSemidef`.
3. **Unbiasedness**: for every square matrix `A`, `0 < m`, and standard Gaussian probing matrix `G`,
   `hutchPPEst` has expectation `A.trace` both conditionally for any fixed sketch `S` and jointly
   for independent Gaussian matrices `(S, G)`.
4. **High-probability relative error and `O(1 / ε)` query complexity**: combining the positive
   semidefinite randomized range-finder Frobenius bound `‖(1 - P) * A‖_F ≤ 11 * A.trace / √k` with
   two-sided sub-gamma Gaussian Hutchinson concentration on `A.hutchPPResidual S` yields `(ε, δ)`
   relative trace approximation using `O(√(log(2 / δ)) / ε + log(2 / δ))` total matrix-vector
   queries for all `ε > 0` and `0 < δ < 1` (and `O(√(log(1 / δ)) / ε + log(1 / δ))` for
   `δ ≤ 1 / 2`).
5. **Non-vacuity witnesses**: explicit `2 × 2` deterministic 3–4–5 projector splitting and Gaussian
   probabilistic witnesses on `Matrix.diagonal ![3, 4]`.

## Main declarations

- `Matrix.hutchPPRangeProj`, `Matrix.hutchPPResidual`, `Matrix.hutchPPEst`.
- `Matrix.trace_hutchPPRangeProj_mul_add_hutchPPResidual`, `Matrix.hutchPPEst_sub_trace`,
  `Matrix.rangeProjector_eq_mul_transpose_of_transpose_mul_self`,
  `Matrix.trace_conjTranspose_mul_mul_eq_hutchPPRangeProj`,
  `Matrix.trace_conjTranspose_mul_mul_eq_hutchPPRangeProj_of_orthonormal`,
  `Matrix.frobenius_norm_hutchPPResidual_le`, `Matrix.PosSemidef.hutchPPResidual_posSemidef`.
- `Matrix.integral_hutchPPEst_eq_trace_fixed`, `Matrix.integral_hutchPPEst_eq_trace_gaussian`.
- `Matrix.PosSemidef.measureReal_abs_hutchPPEst_sub_trace_le_ge_of_params`,
  `Matrix.PosSemidef.measureReal_abs_hutchPPEst_sub_trace_le_ge`,
  `Matrix.PosSemidef.measureReal_abs_hutchPPEst_sub_trace_lt_ge`,
  `Matrix.PosSemidef.exists_hutchPPEst_sample_complexity`.
- `Matrix.exists_hutchPP_splitting_witness_fin_two`,
  `Matrix.exists_hutchPP_gaussian_witness_fin_two`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Matrix

/-! ### 1. `Hutch++` Range Projector, Residual, and Estimator -/

section Defs

variable {n l : Type*} [Fintype n] [Fintype l]

/-- Orthogonal column-space projector `(A * S).rangeProjector` onto the sketched range of `A * S`.
-/
def hutchPPRangeProj (A : Matrix n n ℝ) (S : Matrix n l ℝ) : Matrix n n ℝ :=
  (A * S).rangeProjector

/-- Definitional formula for `Matrix.hutchPPRangeProj`. -/
theorem hutchPPRangeProj_def (A : Matrix n n ℝ) (S : Matrix n l ℝ) :
    A.hutchPPRangeProj S = (A * S).rangeProjector := by rfl

/-- The `Hutch++` range projector of the zero matrix vanishes. -/
@[simp, grind =]
theorem hutchPPRangeProj_zero_left (S : Matrix n l ℝ) :
    (0 : Matrix n n ℝ).hutchPPRangeProj S = 0 := by
  simp [hutchPPRangeProj_def, rangeProjector_def]

/-- At a zero sketch `S = 0`, the `Hutch++` range projector vanishes. -/
@[simp, grind =]
theorem hutchPPRangeProj_zero_right (A : Matrix n n ℝ) :
    A.hutchPPRangeProj (0 : Matrix n l ℝ) = 0 := by
  simp [hutchPPRangeProj_def, rangeProjector_def]

/-- Symmetry of `Matrix.hutchPPRangeProj`: `(A.hutchPPRangeProj S)ᵀ = A.hutchPPRangeProj S`. -/
@[simp, grind =]
theorem transpose_hutchPPRangeProj (A : Matrix n n ℝ) (S : Matrix n l ℝ) :
    (A.hutchPPRangeProj S)ᵀ = A.hutchPPRangeProj S :=
  transpose_rangeProjector (A * S)

/-- Idempotence of `Matrix.hutchPPRangeProj`. -/
@[simp, grind =]
theorem hutchPPRangeProj_mul_self (A : Matrix n n ℝ) (S : Matrix n l ℝ) :
    A.hutchPPRangeProj S * A.hutchPPRangeProj S = A.hutchPPRangeProj S :=
  rangeProjector_mul_self (A * S)

/-- `A.hutchPPRangeProj S` is positive semidefinite. -/
theorem posSemidef_hutchPPRangeProj (A : Matrix n n ℝ) (S : Matrix n l ℝ) :
    (A.hutchPPRangeProj S).PosSemidef :=
  posSemidef_rangeProjector (A * S)

/-- Compressed residual matrix `(A * S).complRangeProjector * A * (A * S).complRangeProjector` of
`Hutch++` on the orthogonal complement of `range(A * S)`. -/
def hutchPPResidual [DecidableEq n] (A : Matrix n n ℝ) (S : Matrix n l ℝ) : Matrix n n ℝ :=
  (A * S).complRangeProjector * A * (A * S).complRangeProjector

/-- Definitional formula for `Matrix.hutchPPResidual`. -/
theorem hutchPPResidual_def [DecidableEq n] (A : Matrix n n ℝ) (S : Matrix n l ℝ) :
    A.hutchPPResidual S = (A * S).complRangeProjector * A * (A * S).complRangeProjector := by rfl

/-- Expression of `Matrix.hutchPPResidual` in terms of `1 - A.hutchPPRangeProj S`. -/
theorem hutchPPResidual_eq_one_sub [DecidableEq n] (A : Matrix n n ℝ) (S : Matrix n l ℝ) :
    A.hutchPPResidual S =
      (1 - A.hutchPPRangeProj S) * A * (1 - A.hutchPPRangeProj S) := by
  rw [hutchPPResidual_def, complRangeProjector_eq_one_sub, hutchPPRangeProj_def]

/-- The `Hutch++` residual of the zero matrix vanishes. -/
@[simp, grind =]
theorem hutchPPResidual_zero_left [DecidableEq n] (S : Matrix n l ℝ) :
    (0 : Matrix n n ℝ).hutchPPResidual S = 0 := by
  simp [hutchPPResidual_def]

/-- At a zero sketch `S = 0`, the `Hutch++` residual coincides with `A`. -/
@[simp, grind =]
theorem hutchPPResidual_zero_right [DecidableEq n] (A : Matrix n n ℝ) :
    A.hutchPPResidual (0 : Matrix n l ℝ) = A := by
  rw [hutchPPResidual_eq_one_sub, hutchPPRangeProj_zero_right, sub_zero, Matrix.one_mul,
    Matrix.mul_one]

/-- When `S.vecMul` is injective (full row rank), the `Hutch++` residual vanishes identically. -/
theorem hutchPPResidual_eq_zero_of_vecMul_injective [DecidableEq n] (A : Matrix n n ℝ)
    {S : Matrix n l ℝ} (hS : Function.Injective S.vecMul) :
    A.hutchPPResidual S = 0 := by
  rw [hutchPPResidual_def, complRangeProjector_eq_one_sub,
    rangeProjector_mul_eq_of_vecMul_injective A hS, ← complRangeProjector_eq_one_sub,
    complRangeProjector_mul_eq_zero, Matrix.zero_mul]

/-- At the identity sketch `S = 1`, the `Hutch++` residual vanishes identically. -/
@[simp, grind =]
theorem hutchPPResidual_one_right [DecidableEq n] (A : Matrix n n ℝ) :
    A.hutchPPResidual (1 : Matrix n n ℝ) = 0 :=
  hutchPPResidual_eq_zero_of_vecMul_injective A fun x y hxy ↦ by simpa using hxy

/-- Symmetry preservation: if `A` is symmetric, then `A.hutchPPResidual S` is symmetric. -/
theorem IsSymm.hutchPPResidual [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsSymm)
    (S : Matrix n l ℝ) : (A.hutchPPResidual S).IsSymm := by
  rw [IsSymm, hutchPPResidual_def, transpose_mul, transpose_mul, transpose_complRangeProjector,
    hA.eq, Matrix.mul_assoc]

/-- Positive semidefiniteness preservation: if `A` is positive semidefinite, then
`A.hutchPPResidual S` is positive semidefinite. -/
theorem PosSemidef.hutchPPResidual_posSemidef [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) (S : Matrix n l ℝ) : (A.hutchPPResidual S).PosSemidef := by
  have h := hA.conjTranspose_mul_mul_same (A * S).complRangeProjector
  simpa only [hutchPPResidual_def, conjTranspose_eq_transpose_of_trivial,
    transpose_complRangeProjector] using h

/-- Two-stage `Hutch++` trace estimator combining the exact projected trace
`(A.hutchPPRangeProj S * A * A.hutchPPRangeProj S).trace` with an `m`-sample Hutchinson trace
estimate on `A.hutchPPResidual S` using the columns of `G : Matrix n (Fin m) ℝ`. -/
def hutchPPEst [DecidableEq n] (A : Matrix n n ℝ) (S : Matrix n l ℝ) (m : ℕ)
    (G : Matrix n (Fin m) ℝ) : ℝ :=
  (A.hutchPPRangeProj S * A * A.hutchPPRangeProj S).trace +
    ProbabilityTheory.hutchinsonSampleEst (A.hutchPPResidual S) m (fun q i H ↦ H i q) G

/-- Definitional formula for `Matrix.hutchPPEst`. -/
theorem hutchPPEst_def [DecidableEq n] (A : Matrix n n ℝ) (S : Matrix n l ℝ) (m : ℕ)
    (G : Matrix n (Fin m) ℝ) :
    A.hutchPPEst S m G =
      (A.hutchPPRangeProj S * A * A.hutchPPRangeProj S).trace +
        ProbabilityTheory.hutchinsonSampleEst (A.hutchPPResidual S) m (fun q i H ↦ H i q) G := by
  rfl

/-- The `Hutch++` estimator of the zero matrix vanishes identically. -/
@[simp, grind =]
theorem hutchPPEst_zero_left [DecidableEq n] (S : Matrix n l ℝ) (m : ℕ)
    (G : Matrix n (Fin m) ℝ) :
    (0 : Matrix n n ℝ).hutchPPEst S m G = 0 := by
  simp [hutchPPEst_def]

/-- With `m = 0` Hutchinson residual samples, `hutchPPEst` equals the projected trace. -/
@[simp, grind =]
theorem hutchPPEst_zero_samples [DecidableEq n] (A : Matrix n n ℝ) (S : Matrix n l ℝ)
    (G : Matrix n (Fin 0) ℝ) :
    A.hutchPPEst S 0 G = (A.hutchPPRangeProj S * A * A.hutchPPRangeProj S).trace := by
  simp [hutchPPEst_def]

/-- At a zero sketch `S = 0`, `hutchPPEst` reduces to the plain multi-sample Hutchinson estimator.
-/
@[simp, grind =]
theorem hutchPPEst_zero_sketch [DecidableEq n] (A : Matrix n n ℝ) (m : ℕ)
    (G : Matrix n (Fin m) ℝ) :
    A.hutchPPEst (0 : Matrix n l ℝ) m G =
      ProbabilityTheory.hutchinsonSampleEst A m (fun q i H ↦ H i q) G := by
  simp [hutchPPEst_def]

end Defs

/-! ### 2. Trace Splitting, Orthonormal Compression, and Residual Frobenius Contraction -/

section Deterministic

variable {n l r : Type*} [Fintype n] [Fintype l] [Fintype r]

/-- **Exact `Hutch++` trace splitting**: for every square matrix `A` and sketch `S`,
`A.trace = (P * A * P).trace + ((1 - P) * A * (1 - P)).trace` where `P = A.hutchPPRangeProj S`. -/
theorem trace_hutchPPRangeProj_mul_add_hutchPPResidual [DecidableEq n]
    (A : Matrix n n ℝ) (S : Matrix n l ℝ) :
    A.trace =
      (A.hutchPPRangeProj S * A * A.hutchPPRangeProj S).trace + (A.hutchPPResidual S).trace := by
  let P := A.hutchPPRangeProj S
  let Q := (A * S).complRangeProjector
  have hP : (P * A * P).trace = (P * A).trace := by
    rw [Matrix.trace_mul_comm (P * A) P, ← Matrix.mul_assoc, hutchPPRangeProj_mul_self]
  have hQ : (Q * A * Q).trace = A.trace - (P * A).trace := by
    calc (Q * A * Q).trace
        = (Q * A).trace := by
          rw [Matrix.trace_mul_comm (Q * A) Q, ← Matrix.mul_assoc, complRangeProjector_mul_self]
      _ = ((1 - P) * A).trace := by
          dsimp only [Q, P]
          rw [complRangeProjector_eq_one_sub, hutchPPRangeProj_def]
      _ = A.trace - (P * A).trace := by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
  change A.trace = (P * A * P).trace + (Q * A * Q).trace
  rw [hP, hQ, add_sub_cancel]

/-- At the identity sketch `S = 1`, `hutchPPEst` equals `A.trace` deterministically. -/
@[simp, grind =]
theorem hutchPPEst_one_sketch [DecidableEq n] (A : Matrix n n ℝ) (m : ℕ)
    (G : Matrix n (Fin m) ℝ) :
    A.hutchPPEst (1 : Matrix n n ℝ) m G = A.trace := by
  have hsplit := trace_hutchPPRangeProj_mul_add_hutchPPResidual A (1 : Matrix n n ℝ)
  simp [hutchPPEst_def, hsplit]

/-- **Estimation error reduction to the residual**: the error `A.hutchPPEst S m G - A.trace` equals
the multi-sample Hutchinson error on `A.hutchPPResidual S`. -/
theorem hutchPPEst_sub_trace [DecidableEq n] (A : Matrix n n ℝ) (S : Matrix n l ℝ) (m : ℕ)
    (G : Matrix n (Fin m) ℝ) :
    A.hutchPPEst S m G - A.trace =
      ProbabilityTheory.hutchinsonSampleEst (A.hutchPPResidual S) m (fun q i H ↦ H i q) G -
        (A.hutchPPResidual S).trace := by
  rw [hutchPPEst_def, trace_hutchPPRangeProj_mul_add_hutchPPResidual A S]
  ring

/-- Any matrix `Q : Matrix n r ℝ` with orthonormal columns (`Qᵀ * Q = 1`) has orthogonal range
projector `Q.rangeProjector = Q * Qᵀ`. -/
theorem rangeProjector_eq_mul_transpose_of_transpose_mul_self [DecidableEq r]
    {Q : Matrix n r ℝ} (hQtQ : Qᵀ * Q = 1) :
    Q.rangeProjector = Q * Qᵀ := by
  have hQ_inj : Function.Injective Q.mulVec := fun x y hxy ↦ by
    have h := congrArg Qᵀ.mulVec hxy
    simpa [mulVec_mulVec, hQtQ] using h
  rw [rangeProjector_def, pinv_eq_of_mulVec_injective hQ_inj, conjTranspose_eq_transpose_of_trivial,
    hQtQ, inv_one, Matrix.one_mul]

/-- **Orthonormal compression trace identity**: for any factor `Q : Matrix n r ℝ` satisfying
`Q * Qᵀ = A.hutchPPRangeProj S`, `(Qᵀ * A * Q).trace = (P * A * P).trace`. -/
theorem trace_conjTranspose_mul_mul_eq_hutchPPRangeProj (A : Matrix n n ℝ) (S : Matrix n l ℝ)
    {Q : Matrix n r ℝ} (hQ : Q * Qᵀ = A.hutchPPRangeProj S) :
    (Qᵀ * A * Q).trace = (A.hutchPPRangeProj S * A * A.hutchPPRangeProj S).trace := by
  let P := A.hutchPPRangeProj S
  calc (Qᵀ * A * Q).trace
      = (Q * Qᵀ * A).trace := by rw [Matrix.trace_mul_comm (Qᵀ * A) Q, ← Matrix.mul_assoc]
    _ = (P * (P * A)).trace := by rw [hQ, ← hutchPPRangeProj_mul_self A S, Matrix.mul_assoc]
    _ = (P * A * P).trace := Matrix.trace_mul_comm P (P * A)

/-- **Column-orthonormal basis trace identity**: for any `Q : Matrix n r ℝ` with `Qᵀ * Q = 1` and
`Q.rangeProjector = A.hutchPPRangeProj S`, `(Qᵀ * A * Q).trace = (P * A * P).trace`. -/
theorem trace_conjTranspose_mul_mul_eq_hutchPPRangeProj_of_orthonormal [DecidableEq r]
    (A : Matrix n n ℝ) (S : Matrix n l ℝ) {Q : Matrix n r ℝ}
    (hQtQ : Qᵀ * Q = 1) (hrange : Q.rangeProjector = A.hutchPPRangeProj S) :
    (Qᵀ * A * Q).trace = (A.hutchPPRangeProj S * A * A.hutchPPRangeProj S).trace :=
  trace_conjTranspose_mul_mul_eq_hutchPPRangeProj A S
    ((rangeProjector_eq_mul_transpose_of_transpose_mul_self hQtQ).symm.trans hrange)

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius contraction of the `Hutch++` residual**: for every square matrix `A` and sketch `S`,
`‖(1 - P) * A * (1 - P)‖_F ≤ ‖(1 - P) * A‖_F`. -/
theorem frobenius_norm_hutchPPResidual_le [DecidableEq n] (A : Matrix n n ℝ) (S : Matrix n l ℝ) :
    ‖A.hutchPPResidual S‖ ≤ ‖(A * S).complRangeProjector * A‖ := by
  let Q := (A * S).complRangeProjector
  let B := Q * A
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [hutchPPResidual_def, show (A * S).complRangeProjector * A * (A * S).complRangeProjector =
      B * Q from rfl,
    frobenius_norm_sq_eq_trace_transpose_mul_self,
    frobenius_norm_sq_eq_trace_transpose_mul_self]
  have hBQ : ((B * Q)ᵀ * (B * Q)).trace = (B * Q * Bᵀ).trace := by
    calc ((B * Q)ᵀ * (B * Q)).trace
        = ((Qᵀ * Bᵀ * B) * Q).trace := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (Q * (Qᵀ * Bᵀ * B)).trace := Matrix.trace_mul_comm _ Q
      _ = ((Q * Qᵀ * Bᵀ) * B).trace := by simp only [Matrix.mul_assoc]
      _ = (B * (Q * Qᵀ * Bᵀ)).trace := Matrix.trace_mul_comm _ B
      _ = (B * Q * Bᵀ).trace := by
          simp [Q, transpose_complRangeProjector, complRangeProjector_mul_self, Matrix.mul_assoc]
  have hBB : (Bᵀ * B).trace = (B * Bᵀ).trace := Matrix.trace_mul_comm Bᵀ B
  rw [hBQ, hBB]
  have hdiff : B * Bᵀ - B * Q * Bᵀ = B * (A * S).rangeProjector * Bᴴ := by
    rw [conjTranspose_eq_transpose_of_trivial]
    calc B * Bᵀ - B * Q * Bᵀ = B * (1 - Q) * Bᵀ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      _ = B * (A * S).rangeProjector * Bᵀ := by
          rw [show 1 - Q = (A * S).rangeProjector by
            dsimp [Q]; rw [complRangeProjector_eq_one_sub, sub_sub_cancel]]
  have hpsd : (B * (A * S).rangeProjector * Bᴴ).PosSemidef :=
    (posSemidef_rangeProjector (A * S)).mul_mul_conjTranspose_same B
  have htr := hpsd.trace_nonneg
  rw [← hdiff, Matrix.trace_sub, sub_nonneg] at htr
  exact htr

end Deterministic

/-! ### 3. Measurability and Unbiasedness of `Hutch++` -/

section Unbiasedness

private lemma iIndepFun_and_hasLaw_cols_stdGaussianMatrix (n m : ℕ) :
    iIndepFun (fun p : Fin m × Fin n ↦ fun H : Matrix (Fin n) (Fin m) ℝ ↦ H p.2 p.1)
      (stdGaussianMatrix n m) ∧
      ∀ (q : Fin m) (i : Fin n),
        HasLaw (fun H : Matrix (Fin n) (Fin m) ℝ ↦ H i q)
          (gaussianReal 0 1) (stdGaussianMatrix n m) := by
  let μ := stdGaussianMatrix n m
  have htr : MeasurePreserving
      (Matrix.transpose : Matrix (Fin n) (Fin m) ℝ → Matrix (Fin m) (Fin n) ℝ)
      μ (stdGaussianMatrix m n) :=
    ⟨Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply,
      map_transpose_stdGaussianMatrix n m⟩
  have hentry := (measurePreserving_entry_stdGaussianMatrix m n).comp htr
  have hlaw (q : Fin m) (i : Fin n) :
      HasLaw (fun H : Matrix (Fin n) (Fin m) ℝ ↦ H i q) (gaussianReal 0 1) μ := by
    have hmp := (MeasureTheory.measurePreserving_eval
      (fun _ : Fin m × Fin n ↦ gaussianReal 0 1) (q, i)).comp hentry
    exact hmp.hasLaw
  refine ⟨?_, hlaw⟩
  exact (iIndepFun_iff_hasLaw_pi_pi fun p : Fin m × Fin n ↦ hlaw p.1 p.2).mpr hentry.hasLaw

private lemma abs_rangeProjector_apply_le_one {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i j : Fin m) :
    |M.rangeProjector i j| ≤ 1 := by
  let P := M.rangeProjector
  have hdiag_le : P i i ≤ 1 := by
    have hnn : 0 ≤ M.complRangeProjector i i :=
      (posSemidef_complRangeProjector M).diag_nonneg
    rw [complRangeProjector_eq_one_sub, Matrix.sub_apply, Matrix.one_apply_eq] at hnn
    linarith
  have hsum_sq : ∑ k : Fin m, P i k ^ 2 = P i i := by
    calc ∑ k : Fin m, P i k ^ 2
        = ∑ k : Fin m, P i k * Pᵀ k i := by simp [sq]
      _ = (P * Pᵀ) i i := (Matrix.mul_apply (M := P) (N := Pᵀ)).symm
      _ = P i i := by rw [transpose_rangeProjector, rangeProjector_mul_self]
  have hsq : P i j ^ 2 ≤ 1 :=
    (Finset.single_le_sum (fun k _ ↦ sq_nonneg (P i k)) (Finset.mem_univ j)).trans
      (hsum_sq.trans_le hdiag_le)
  exact abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hsq)

private lemma abs_complRangeProjector_apply_le_two {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i j : Fin m) :
    |M.complRangeProjector i j| ≤ 2 := by
  rw [complRangeProjector_eq_one_sub, Matrix.sub_apply]
  have h1 : |(1 : Matrix (Fin m) (Fin m) ℝ) i j| ≤ 1 := by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  linarith [abs_sub ((1 : Matrix (Fin m) (Fin m) ℝ) i j) (M.rangeProjector i j),
    abs_rangeProjector_apply_le_one M i j]

private lemma measurable_hutchPPResidual {n l : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (fun S : Matrix (Fin n) (Fin l) ℝ ↦ A.hutchPPResidual S) := by
  have hmQ : Measurable (fun S : Matrix (Fin n) (Fin l) ℝ ↦ (A * S).complRangeProjector) :=
    Matrix.measurable_complRangeProjector.comp
      (continuous_const.matrix_mul continuous_id).measurable
  have hmQA : Measurable (fun S : Matrix (Fin n) (Fin l) ℝ ↦ (A * S).complRangeProjector * A) :=
    TauCeti.measurable_matrix_mul.comp (hmQ.prodMk measurable_const)
  exact TauCeti.measurable_matrix_mul.comp (hmQA.prodMk hmQ)

private lemma measurable_hutchPPEst {n l m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Measurable
      (fun p : Matrix (Fin n) (Fin l) ℝ × Matrix (Fin n) (Fin m) ℝ ↦ A.hutchPPEst p.1 m p.2) := by
  have hmP : Measurable (fun S : Matrix (Fin n) (Fin l) ℝ ↦ A.hutchPPRangeProj S) :=
    Matrix.measurable_rangeProjector.comp (continuous_const.matrix_mul continuous_id).measurable
  have hmPAP : Measurable (fun S : Matrix (Fin n) (Fin l) ℝ ↦
      A.hutchPPRangeProj S * A * A.hutchPPRangeProj S) :=
    TauCeti.measurable_matrix_mul.comp
      ((TauCeti.measurable_matrix_mul.comp (hmP.prodMk measurable_const)).prodMk hmP)
  have hm_tr : Measurable (fun p : Matrix (Fin n) (Fin l) ℝ × Matrix (Fin n) (Fin m) ℝ ↦
      (A.hutchPPRangeProj p.1 * A * A.hutchPPRangeProj p.1).trace) :=
    (Finset.measurable_sum _ fun i _ ↦ Matrix.measurable_apply.comp hmPAP).comp measurable_fst
  have hmR : Measurable (fun p : Matrix (Fin n) (Fin l) ℝ × Matrix (Fin n) (Fin m) ℝ ↦
      A.hutchPPResidual p.1) := (measurable_hutchPPResidual A).comp measurable_fst
  have hm_est : Measurable (fun p : Matrix (Fin n) (Fin l) ℝ × Matrix (Fin n) (Fin m) ℝ ↦
      ProbabilityTheory.hutchinsonSampleEst (A.hutchPPResidual p.1) m (fun q i H ↦ H i q) p.2) := by
    simp only [hutchinsonSampleEst_def, hutchinsonEst_def, quadForm_def]
    refine measurable_const.mul (Finset.measurable_sum _ fun q _ ↦
      Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_)
    exact ((Matrix.measurable_apply.comp hmR).mul
      (Matrix.measurable_apply.comp measurable_snd)).mul
      (Matrix.measurable_apply.comp measurable_snd)
  exact hm_tr.add hm_est

private lemma integrable_hutchPPEst_prod {n l m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Integrable
      (fun p : Matrix (Fin n) (Fin l) ℝ × Matrix (Fin n) (Fin m) ℝ ↦ A.hutchPPEst p.1 m p.2)
      ((stdGaussianMatrix n l).prod (stdGaussianMatrix n m)) := by
  let μS := stdGaussianMatrix n l
  let μG := stdGaussianMatrix n m
  obtain ⟨_, hlaw⟩ := iIndepFun_and_hasLaw_cols_stdGaussianMatrix n m
  set A1 : ℝ := ∑ a : Fin n, ∑ b : Fin n, |A a b|
  have hA1_nn : 0 ≤ A1 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hPAP_le (S : Matrix (Fin n) (Fin l) ℝ) :
      |(A.hutchPPRangeProj S * A * A.hutchPPRangeProj S).trace| ≤ A1 := by
    have htr_eq : (A.hutchPPRangeProj S * A * A.hutchPPRangeProj S).trace =
        (A.hutchPPRangeProj S * A).trace := by
      rw [Matrix.trace_mul_comm (A.hutchPPRangeProj S * A) _, ← Matrix.mul_assoc,
        hutchPPRangeProj_mul_self]
    rw [htr_eq]
    simp only [Matrix.trace, Matrix.diag_apply]
    calc |∑ i : Fin n, (A.hutchPPRangeProj S * A) i i|
        ≤ ∑ i : Fin n, |(A.hutchPPRangeProj S * A) i i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |A.hutchPPRangeProj S i j| * |A j i| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Matrix.mul_apply]
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ ↦ by rw [abs_mul])
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, 1 * |A j i| :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (abs_rangeProjector_apply_le_one (A * S) i j) (abs_nonneg _)
      _ = A1 := by simp only [one_mul]; exact Finset.sum_comm
  have hR_le (S : Matrix (Fin n) (Fin l) ℝ) (i j : Fin n) :
      |A.hutchPPResidual S i j| ≤ 4 * A1 := by
    let Q := (A * S).complRangeProjector
    have hentry : A.hutchPPResidual S i j = ∑ a : Fin n, ∑ b : Fin n, Q i a * A a b * Q b j := by
      simp only [hutchPPResidual_def, Q, Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hentry]
    calc |∑ a : Fin n, ∑ b : Fin n, Q i a * A a b * Q b j|
        ≤ ∑ a : Fin n, ∑ b : Fin n, |Q i a * A a b * Q b j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ a : Fin n, ∑ b : Fin n, 2 * |A a b| * 2 := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right (abs_complRangeProjector_apply_le_two (A * S) i a)
              (abs_nonneg _))
            (abs_complRangeProjector_apply_le_two (A * S) b j) (abs_nonneg _) (by positivity)
      _ = 4 * A1 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
  let majG : Matrix (Fin n) (Fin m) ℝ → ℝ := fun G ↦
    A1 + (m : ℝ)⁻¹ * ∑ q : Fin m, ∑ i : Fin n, ∑ j : Fin n, 2 * A1 * (G i q ^ 2 + G j q ^ 2)
  have hint_sq (q : Fin m) (i : Fin n) : Integrable (fun G : Matrix (Fin n) (Fin m) ℝ ↦ G i q ^ 2)
      μG :=
    ((hasSubgaussianMGF_of_hasLaw_gaussianReal (hlaw q i)).memLp 2).integrable_sq
  have hint_majG : Integrable majG μG :=
    (integrable_const A1).add <| Integrable.const_mul
      (integrable_finsetSum _ fun q _ ↦ integrable_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ ((hint_sq q i).add (hint_sq q j)).const_mul (2 * A1)) _
  have hint_maj : Integrable (fun p : Matrix (Fin n) (Fin l) ℝ × Matrix (Fin n) (Fin m) ℝ ↦
      majG p.2) (μS.prod μG) := hint_majG.comp_snd μS
  refine hint_maj.mono' (measurable_hutchPPEst A).aestronglyMeasurable
    (Eventually.of_forall fun ⟨S, G⟩ ↦ ?_)
  rw [Real.norm_eq_abs, hutchPPEst_def]
  refine (abs_add_le _ _).trans (add_le_add (hPAP_le S) ?_)
  rw [hutchinsonSampleEst_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg m))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
  rw [hutchinsonEst_def, quadForm_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_mul]
  have h2ab : 2 * (|G i q| * |G j q|) ≤ G i q ^ 2 + G j q ^ 2 := by
    nlinarith [sq_nonneg (|G i q| - |G j q|), sq_abs (G i q), sq_abs (G j q)]
  have hprod_le : |A.hutchPPResidual S i j| * |G i q| * |G j q| ≤
      (4 * A1) * (|G i q| * |G j q|) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (hR_le S i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  nlinarith

/-- **Unbiasedness of `Hutch++` for a fixed sketch matrix `S`**: for any square matrix `A`,
fixed sketch `S`, `0 < m`, and probing matrix `G` with law `stdGaussianMatrix n m`,
`∫ ω, A.hutchPPEst S m (G ω) ∂P = A.trace`. -/
theorem integral_hutchPPEst_eq_trace_fixed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n l m : ℕ} (hm : 0 < m) (A : Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin n) (Fin l) ℝ)
    {G : Ω → Matrix (Fin n) (Fin m) ℝ} (hG : HasLaw G (stdGaussianMatrix n m) P) :
    ∫ ω, A.hutchPPEst S m (G ω) ∂P = A.trace := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  obtain ⟨hindep_G, hlaw_G⟩ := iIndepFun_and_hasLaw_cols_stdGaussianMatrix n m
  have hcont : Continuous (fun H : Matrix (Fin n) (Fin m) ℝ ↦ A.hutchPPEst S m H) := by
    simp only [hutchPPEst_def, hutchinsonSampleEst_def, hutchinsonEst_def, quadForm_def]
    fun_prop
  change ∫ ω, ((fun H : Matrix (Fin n) (Fin m) ℝ ↦ A.hutchPPEst S m H) ∘ G) ω ∂P = A.trace
  rw [hG.integral_comp hcont.measurable.aestronglyMeasurable]
  let R := A.hutchPPResidual S
  have hint_q (q : Fin m) :
      Integrable (fun H : Matrix (Fin n) (Fin m) ℝ ↦ hutchinsonEst R (fun i H' ↦ H' i q) H)
        (stdGaussianMatrix n m) := by
    simp only [hutchinsonEst_def, quadForm_def]
    refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
    have hsq_i := ((hasSubgaussianMGF_of_hasLaw_gaussianReal (hlaw_G q i)).memLp 2).integrable_sq
    have hsq_j := ((hasSubgaussianMGF_of_hasLaw_gaussianReal (hlaw_G q j)).memLp 2).integrable_sq
    refine ((hsq_i.add hsq_j).const_mul (|R i j| / 2)).mono' ?_ (Eventually.of_forall fun H ↦ ?_)
    · exact (((Matrix.measurable_apply.const_mul _).mul
        Matrix.measurable_apply)).aestronglyMeasurable
    · dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h2ab : 2 * (|H i q| * |H j q|) ≤ H i q ^ 2 + H j q ^ 2 := by
        nlinarith [sq_nonneg (|H i q| - |H j q|), sq_abs (H i q), sq_abs (H j q)]
      nlinarith [abs_nonneg (R i j)]
  have hexp_q (q : Fin m) :
      ∫ H, hutchinsonEst R (fun i H' ↦ H' i q) H ∂stdGaussianMatrix n m = R.trace := by
    have hind_q : iIndepFun (fun i : Fin n ↦ fun H : Matrix (Fin n) (Fin m) ℝ ↦ H i q)
        (stdGaussianMatrix n m) :=
      iIndepFun.precomp (g := fun i : Fin n ↦ (q, i))
        (fun i j hij ↦ (Prod.mk.inj hij).2) hindep_G
    exact integral_hutchinsonEst_eq_trace_gaussian R hind_q (fun i ↦ hlaw_G q i)
  have hint_sample :
      Integrable (fun H : Matrix (Fin n) (Fin m) ℝ ↦
        hutchinsonSampleEst R m (fun q i H' ↦ H' i q) H) (stdGaussianMatrix n m) := by
    simp only [hutchinsonSampleEst_def]
    exact (integrable_finsetSum _ fun q _ ↦ hint_q q).const_mul _
  simp only [hutchPPEst_def]
  rw [integral_add (integrable_const _) hint_sample, integral_const, probReal_univ, one_smul]
  simp_rw [hutchinsonSampleEst_def]
  rw [integral_const_mul, integral_finsetSum _ fun q _ ↦ hint_q q]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp only [hexp_q, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]
  exact (trace_hutchPPRangeProj_mul_add_hutchPPResidual A S).symm

/-- **Unbiasedness of `Hutch++` under independent Gaussian sketches**: for any square matrix `A`,
`0 < m`, and independent random matrices `S ~ stdGaussianMatrix n l` and
`G ~ stdGaussianMatrix n m`, `∫ ω, A.hutchPPEst (S ω) m (G ω) ∂P = A.trace`. -/
theorem integral_hutchPPEst_eq_trace_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n l m : ℕ} (hm : 0 < m) (A : Matrix (Fin n) (Fin n) ℝ)
    {S : Ω → Matrix (Fin n) (Fin l) ℝ} {G : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hS : HasLaw S (stdGaussianMatrix n l) P) (hG : HasLaw G (stdGaussianMatrix n m) P)
    (hSG : IndepFun S G P) :
    ∫ ω, A.hutchPPEst (S ω) m (G ω) ∂P = A.trace := by
  have : IsProbabilityMeasure P := hS.isProbabilityMeasure
  have hjoint : HasLaw (fun ω ↦ (S ω, G ω))
      ((stdGaussianMatrix n l).prod (stdGaussianMatrix n m)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hS hG).mp hSG
  change ∫ ω, ((fun p : Matrix (Fin n) (Fin l) ℝ × Matrix (Fin n) (Fin m) ℝ ↦
      A.hutchPPEst p.1 m p.2) ∘ fun ω ↦ (S ω, G ω)) ω ∂P = A.trace
  rw [hjoint.integral_comp (measurable_hutchPPEst A).aestronglyMeasurable,
    MeasureTheory.integral_prod _ (integrable_hutchPPEst_prod A)]
  have hinner (S₀ : Matrix (Fin n) (Fin l) ℝ) :
      ∫ G₀, A.hutchPPEst S₀ m G₀ ∂stdGaussianMatrix n m = A.trace :=
    integral_hutchPPEst_eq_trace_fixed hm A S₀ HasLaw.id
  simp [hinner]

end Unbiasedness

/-! ### 4. High-Probability Relative Error and `O(1 / ε)` Query Complexity -/

section SampleComplexity

private lemma hutchPP_coeff_lt {ε δ : ℝ} {k m : ℕ}
    (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hk_ge : max (Real.log (4 / δ)) (45 * √(Real.log (4 / δ)) / ε) ≤ (k : ℝ))
    (hm_ge : max (Real.log (4 / δ)) (45 * √(Real.log (4 / δ)) / ε) ≤ (m : ℝ)) :
    1 ≤ k ∧ 0 < m ∧
      11 * (2 * √(Real.log (4 / δ) / m) + 2 * (Real.log (4 / δ) / m)) / √(k : ℝ) < ε := by
  set u : ℝ := Real.log (4 / δ)
  have hu1 : 1 < u := by
    have he4 : Real.exp 1 < 4 / δ := by
      have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h4 : (4 : ℝ) < 4 / δ := by rw [lt_div_iff₀ hδ0]; linarith
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < u := Real.log_lt_log (Real.exp_pos 1) he4
  have hu_pos : 0 < u := zero_lt_one.trans hu1
  have hku : u ≤ (k : ℝ) := (le_max_left _ _).trans hk_ge
  have hmu : u ≤ (m : ℝ) := (le_max_left _ _).trans hm_ge
  have hk_gt1 : (1 : ℝ) < k := hu1.trans_le hku
  have hm_gt1 : (1 : ℝ) < m := hu1.trans_le hmu
  have hk1 : 1 ≤ k := by
    by_contra hk0; push Not at hk0
    interval_cases k; norm_num at hk_gt1
  have hm0 : 0 < m := by
    by_contra hm0'; push Not at hm0'
    interval_cases m; norm_num at hm_gt1
  have hk_pos : (0 : ℝ) < k := zero_lt_one.trans hk_gt1
  have hm_pos : (0 : ℝ) < m := zero_lt_one.trans hm_gt1
  have hum_le1 : u / m ≤ 1 := (div_le_one hm_pos).mpr hmu
  have hum_le_sqrt : u / m ≤ √(u / m) := by
    have hnn : 0 ≤ u / m := div_nonneg hu_pos.le hm_pos.le
    calc u / m = √((u / m) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ √(u / m) := Real.sqrt_le_sqrt (by nlinarith)
  set B : ℝ := 45 * √u / ε
  have hB_pos : 0 < B := by positivity
  have hBk : B ≤ (k : ℝ) := (le_max_right _ _).trans hk_ge
  have hBm : B ≤ (m : ℝ) := (le_max_right _ _).trans hm_ge
  have hsqrt_km : B ≤ √(m : ℝ) * √(k : ℝ) := by
    calc B = √B * √B := (Real.mul_self_sqrt hB_pos.le).symm
      _ ≤ √(m : ℝ) * √(k : ℝ) :=
          mul_le_mul (Real.sqrt_le_sqrt hBm) (Real.sqrt_le_sqrt hBk)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hnum : 11 * (2 * √(u / m) + 2 * (u / m)) / √(k : ℝ) ≤ 44 * √u / (√(m : ℝ) * √(k : ℝ)) := by
    have hsum : 2 * √(u / m) + 2 * (u / m) ≤ 4 * (√u / √(m : ℝ)) := by
      rw [← Real.sqrt_div hu_pos.le]; linarith
    calc 11 * (2 * √(u / m) + 2 * (u / m)) / √(k : ℝ)
        ≤ 11 * (4 * (√u / √(m : ℝ))) / √(k : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by norm_num))
            (Real.sqrt_nonneg _)
      _ = 44 * √u / (√(m : ℝ) * √(k : ℝ)) := by ring
  refine ⟨hk1, hm0, hnum.trans_lt ?_⟩
  calc 44 * √u / (√(m : ℝ) * √(k : ℝ))
      ≤ 44 * √u / B := div_le_div_of_nonneg_left (by positivity) hB_pos hsqrt_km
    _ = (44 / 45 : ℝ) * ε := by dsimp [B]; field_simp [hε0.ne', (Real.sqrt_pos.mpr hu_pos).ne']
    _ < ε := by linarith

/-- **Finite-sample `Hutch++` positive semidefinite concentration bound**:
for any `A.PosSemidef`, `1 ≤ k`, `k ≤ p`, `4 ≤ p`, `0 < m`, `0 < δ < 1`, and
`Real.log (4 / δ) ≤ k`, under independent `S ~ stdGaussianMatrix n (k + p)` and
`G ~ stdGaussianMatrix n m`,
`1 - δ ≤ P(|A.hutchPPEst S m G - A.trace| ≤
  11 * (2 * √(log(4/δ)/m) + 2 * (log(4/δ)/m)) / √k * A.trace)`. -/
theorem PosSemidef.measureReal_abs_hutchPPEst_sub_trace_le_ge_of_params
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k p m : ℕ} (hk : 1 ≤ k) (hkp : k ≤ p) (hp : 4 ≤ p) (hm : 0 < m)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {S : Ω → Matrix (Fin n) (Fin (k + p)) ℝ} {G : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hS : HasLaw S (stdGaussianMatrix n (k + p)) P) (hG : HasLaw G (stdGaussianMatrix n m) P)
    (hSG : IndepFun S G P)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (huk : Real.log (4 / δ) ≤ (k : ℝ)) :
    1 - δ ≤ P.real {ω |
      |A.hutchPPEst (S ω) m (G ω) - A.trace| ≤
        11 * (2 * √(Real.log (4 / δ) / m) + 2 * (Real.log (4 / δ) / m)) / √(k : ℝ) * A.trace} := by
  have : IsProbabilityMeasure P := hS.isProbabilityMeasure
  let μS := stdGaussianMatrix n (k + p)
  let μG := stdGaussianMatrix n m
  set u : ℝ := Real.log (4 / δ)
  have hu_pos : 0 < u := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hexp_u : 2 * Real.exp (-u) = δ / 2 := by
    rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ0), inv_div]; ring
  set γ : ℝ := 2 * √(u / m) + 2 * (u / m)
  set bound : ℝ := 11 * γ / √(k : ℝ) * A.trace
  let Bad : Set (Matrix (Fin n) (Fin (k + p)) ℝ × Matrix (Fin n) (Fin m) ℝ) :=
    {q | bound < |A.hutchPPEst q.1 m q.2 - A.trace|}
  have hBad_meas : MeasurableSet Bad :=
    measurableSet_lt measurable_const (((measurable_hutchPPEst A).sub_const A.trace).norm)
  let ES : Set (Matrix (Fin n) (Fin (k + p)) ℝ) :=
    {S₀ | (open scoped Matrix.Norms.Frobenius in ‖(A * S₀).complRangeProjector * A‖) ≤
      11 * A.trace / √(k : ℝ)}
  have hES_meas : MeasurableSet ES := by
    open scoped Matrix.Norms.Frobenius in
    have hm_proj : Measurable (fun S₀ : Matrix (Fin n) (Fin (k + p)) ℝ ↦
        (A * S₀).complRangeProjector * A) :=
      TauCeti.measurable_matrix_mul.comp
        ((Matrix.measurable_complRangeProjector.comp
          (continuous_const.matrix_mul continuous_id).measurable).prodMk measurable_const)
    have hm_sq : Measurable (fun S₀ : Matrix (Fin n) (Fin (k + p)) ℝ ↦
        ‖(A * S₀).complRangeProjector * A‖ ^ 2) := by
      have heq : (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ‖M‖ ^ 2) =
          fun M ↦ ∑ j : Fin n, ∑ i : Fin n, M i j ^ 2 := funext fun M ↦ by
        rw [frobenius_norm_sq_eq_trace_transpose_mul_self]
        simp [Matrix.trace, Matrix.mul_apply, sq]
      exact (heq ▸ Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun i _ ↦
        (Matrix.measurable_apply (i := i) (j := j)).pow_const 2).comp hm_proj
    have hm_norm : Measurable (fun S₀ : Matrix (Fin n) (Fin (k + p)) ℝ ↦
        ‖(A * S₀).complRangeProjector * A‖) := by
      simpa [funext fun S₀ ↦ Real.sqrt_sq (norm_nonneg ((A * S₀).complRangeProjector * A))] using
        hm_sq.sqrt
    exact measurableSet_le hm_norm measurable_const
  have hESc_le : μS.real ESᶜ ≤ δ / 2 := by
    have hcompl : ESᶜ = {S₀ : Matrix (Fin n) (Fin (k + p)) ℝ |
        11 * A.trace / √(k : ℝ) <
          (open scoped Matrix.Norms.Frobenius in ‖(A * S₀).complRangeProjector * A‖)} := by
      ext S₀; simp [ES]
    rw [hcompl]
    exact hA.measureReal_frobenius_complRangeProjector_mul_gt_le_trace_div_sqrt
      hk hkp hp hδ0 hδ1 huk
  obtain ⟨hindep_G, hlaw_G⟩ := iIndepFun_and_hasLaw_cols_stdGaussianMatrix n m
  have hfiber (S₀ : Matrix (Fin n) (Fin (k + p)) ℝ) (hS₀ : S₀ ∈ ES) :
      μG.real (Prod.mk S₀ ⁻¹' Bad) ≤ δ / 2 := by
    let R := A.hutchPPResidual S₀
    have hR_symm : R.IsSymm := (hA.hutchPPResidual_posSemidef S₀).isHermitian.isSymm
    have hR_frob : (open scoped Matrix.Norms.Frobenius in ‖R‖) ≤ 11 * A.trace / √(k : ℝ) :=
      (frobenius_norm_hutchPPResidual_le A S₀).trans hS₀
    have hq_le : 2 * (open scoped Matrix.Norms.Frobenius in ‖R‖) * √(u / m) +
        2 * (open scoped Matrix.Norms.L2Operator in ‖R‖) * (u / m) ≤ bound := by
      have hop := Matrix.l2_opNorm_le_frobenius R
      have h1 : 2 * (open scoped Matrix.Norms.Frobenius in ‖R‖) * √(u / m) +
          2 * (open scoped Matrix.Norms.L2Operator in ‖R‖) * (u / m) ≤
          γ * (open scoped Matrix.Norms.Frobenius in ‖R‖) := by
        have := mul_le_mul_of_nonneg_right hop
          (mul_nonneg zero_le_two (div_nonneg hu_pos.le (Nat.cast_nonneg m)))
        dsimp [γ]; linarith
      calc 2 * (open scoped Matrix.Norms.Frobenius in ‖R‖) * √(u / m) +
              2 * (open scoped Matrix.Norms.L2Operator in ‖R‖) * (u / m)
          ≤ γ * (open scoped Matrix.Norms.Frobenius in ‖R‖) := h1
        _ ≤ γ * (11 * A.trace / √(k : ℝ)) := mul_le_mul_of_nonneg_left hR_frob (by positivity)
        _ = bound := by dsimp [bound]; ring
    have hsub_G : Prod.mk S₀ ⁻¹' Bad ⊆ {H : Matrix (Fin n) (Fin m) ℝ |
        2 * (open scoped Matrix.Norms.Frobenius in ‖R‖) * √(u / m) +
          2 * (open scoped Matrix.Norms.L2Operator in ‖R‖) * (u / m) <
          |hutchinsonSampleEst R m (fun q i H' ↦ H' i q) H - R.trace|} := fun H hH ↦ by
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Bad, hutchPPEst_sub_trace] at hH ⊢
      exact lt_of_le_of_lt hq_le hH
    exact (measureReal_mono hsub_G).trans <|
      (measureReal_abs_hutchinsonSampleEst_sub_trace_gt_le_gaussian_symm
        hR_symm hm hindep_G hlaw_G hu_pos.le).trans_eq hexp_u
  have hBad_le : (μS.prod μG).real Bad ≤ δ := by
    have hsplit : Bad ⊆ (ESᶜ ×ˢ Set.univ) ∪ (Bad ∩ (ES ×ˢ Set.univ)) := fun q hq ↦ by
      by_cases hq1 : q.1 ∈ ES
      · exact Or.inr ⟨hq, hq1, trivial⟩
      · exact Or.inl ⟨hq1, trivial⟩
    have h1 : (μS.prod μG).real (ESᶜ ×ˢ Set.univ) ≤ δ / 2 := by
      rw [Measure.real, Measure.prod_prod, measure_univ, mul_one]; exact hESc_le
    have h2 : (μS.prod μG).real (Bad ∩ (ES ×ˢ Set.univ)) ≤ δ / 2 := by
      have hBE_meas : MeasurableSet (Bad ∩ (ES ×ˢ Set.univ)) :=
        hBad_meas.inter (hES_meas.prod MeasurableSet.univ)
      have hprod : (μS.prod μG) (Bad ∩ (ES ×ˢ Set.univ)) ≤ ENNReal.ofReal (δ / 2) := by
        rw [Measure.prod_apply hBE_meas]
        calc ∫⁻ S₀, μG (Prod.mk S₀ ⁻¹' (Bad ∩ (ES ×ˢ Set.univ))) ∂μS
            ≤ ∫⁻ _S₀, ENNReal.ofReal (δ / 2) ∂μS := lintegral_mono fun S₀ ↦ by
              by_cases hS₀ : S₀ ∈ ES
              · rw [show Prod.mk S₀ ⁻¹' (Bad ∩ (ES ×ˢ Set.univ)) = Prod.mk S₀ ⁻¹' Bad by
                  ext H; simp [hS₀], ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
                exact ENNReal.ofReal_le_ofReal (hfiber S₀ hS₀)
              · rw [show Prod.mk S₀ ⁻¹' (Bad ∩ (ES ×ˢ Set.univ)) = ∅ by ext H; simp [hS₀],
                  measure_empty]; simp
          _ = ENNReal.ofReal (δ / 2) := by rw [lintegral_const, measure_univ, mul_one]
      exact ((ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr
        hprod).trans_eq (ENNReal.toReal_ofReal (by positivity))
    exact (measureReal_mono hsplit).trans
      ((measureReal_union_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring)))
  have hjoint : HasLaw (fun ω ↦ (S ω, G ω)) (μS.prod μG) P :=
    (indepFun_iff_hasLaw_prodMk_prod hS hG).mp hSG
  have hmap_good : P.real {ω | |A.hutchPPEst (S ω) m (G ω) - A.trace| ≤ bound} =
      (μS.prod μG).real Badᶜ := by
    have hpre : {ω | |A.hutchPPEst (S ω) m (G ω) - A.trace| ≤ bound} =
        (fun ω ↦ (S ω, G ω)) ⁻¹' Badᶜ := by ext ω; simp [Bad, not_lt]
    rw [hpre, Measure.real, Measure.real,
      ← Measure.map_apply_of_aemeasurable hjoint.aemeasurable hBad_meas.compl, hjoint.map_eq]
  rw [hmap_good, probReal_compl_eq_one_sub hBad_meas]
  linarith

/-- **High-probability `(ε, δ)` relative-error bound for `Hutch++` on PSD matrices**:
for any `A.PosSemidef` (including `A = 0`), `ε > 0`, `0 < δ < 1`, `k ≤ p`, `4 ≤ p`, and
`k, m ≥ max (log(4 / δ)) (45 * √(log(4 / δ)) / ε)`,
`1 - δ ≤ P(|A.hutchPPEst S m G - A.trace| ≤ ε * A.trace)`. -/
theorem PosSemidef.measureReal_abs_hutchPPEst_sub_trace_le_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k p m : ℕ} (hkp : k ≤ p) (hp : 4 ≤ p)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {S : Ω → Matrix (Fin n) (Fin (k + p)) ℝ} {G : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hS : HasLaw S (stdGaussianMatrix n (k + p)) P) (hG : HasLaw G (stdGaussianMatrix n m) P)
    (hSG : IndepFun S G P)
    {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hk_ge : max (Real.log (4 / δ)) (45 * √(Real.log (4 / δ)) / ε) ≤ (k : ℝ))
    (hm_ge : max (Real.log (4 / δ)) (45 * √(Real.log (4 / δ)) / ε) ≤ (m : ℝ)) :
    1 - δ ≤ P.real {ω | |A.hutchPPEst (S ω) m (G ω) - A.trace| ≤ ε * A.trace} := by
  have : IsProbabilityMeasure P := hS.isProbabilityMeasure
  obtain ⟨hk1, hm0, hcoeff⟩ := hutchPP_coeff_lt hε0 hδ0 hδ1 hk_ge hm_ge
  have hbase := hA.measureReal_abs_hutchPPEst_sub_trace_le_ge_of_params hk1 hkp hp hm0 hS hG hSG
    hδ0 hδ1 ((le_max_left _ _).trans hk_ge)
  exact hbase.trans <| measureReal_mono fun _ hω ↦
    hω.trans (mul_le_mul_of_nonneg_right hcoeff.le hA.trace_nonneg)

/-- **Strict high-probability `(ε, δ)` relative-error bound for `Hutch++`** (`0 < A.trace`):
when `0 < A.trace`, `1 - δ ≤ P(|A.hutchPPEst S m G - A.trace| < ε * A.trace)`. -/
theorem PosSemidef.measureReal_abs_hutchPPEst_sub_trace_lt_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k p m : ℕ} (hkp : k ≤ p) (hp : 4 ≤ p)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (hAtr : 0 < A.trace)
    {S : Ω → Matrix (Fin n) (Fin (k + p)) ℝ} {G : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hS : HasLaw S (stdGaussianMatrix n (k + p)) P) (hG : HasLaw G (stdGaussianMatrix n m) P)
    (hSG : IndepFun S G P)
    {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hk_ge : max (Real.log (4 / δ)) (45 * √(Real.log (4 / δ)) / ε) ≤ (k : ℝ))
    (hm_ge : max (Real.log (4 / δ)) (45 * √(Real.log (4 / δ)) / ε) ≤ (m : ℝ)) :
    1 - δ ≤ P.real {ω | |A.hutchPPEst (S ω) m (G ω) - A.trace| < ε * A.trace} := by
  have : IsProbabilityMeasure P := hS.isProbabilityMeasure
  obtain ⟨hk1, hm0, hcoeff⟩ := hutchPP_coeff_lt hε0 hδ0 hδ1 hk_ge hm_ge
  have hbase := hA.measureReal_abs_hutchPPEst_sub_trace_le_ge_of_params hk1 hkp hp hm0 hS hG hSG
    hδ0 hδ1 ((le_max_left _ _).trans hk_ge)
  exact hbase.trans <| measureReal_mono fun _ hω ↦
    hω.trans_lt (mul_lt_mul_of_pos_right hcoeff hAtr)

/-- **`Hutch++` `O(√(log(1 / δ)) / ε + log(1 / δ))` sample-complexity theorem**:
for every `ε > 0`, `0 < δ < 1`, and real positive semidefinite `A : Matrix (Fin n) (Fin n) ℝ`,
there exist `k, p, m : ℕ` with `1 ≤ k ≤ p`, `4 ≤ p`, `0 < m`, total matrix-vector queries
`2 * (k + p) + m ≤ 900 * (√(log(2 / δ)) / ε + log(2 / δ))` (and
`2 * (k + p) + m ≤ 1800 * (√(log(1 / δ)) / ε + log(1 / δ))` whenever `δ ≤ 1 / 2`), such that
under `(S, G) ~ (stdGaussianMatrix n (k + p)).prod (stdGaussianMatrix n m)`,
`1 - δ ≤ P(|A.hutchPPEst S m G - A.trace| ≤ ε * A.trace)` (and `< ε * A.trace` if `0 < A.trace`). -/
theorem PosSemidef.exists_hutchPPEst_sample_complexity {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ k p m : ℕ,
      1 ≤ k ∧ k ≤ p ∧ 4 ≤ p ∧ 0 < m ∧
      ((2 * (k + p) + m : ℕ) : ℝ) ≤ 900 * (√(Real.log (2 / δ)) / ε + Real.log (2 / δ)) ∧
      (δ ≤ 1 / 2 →
        ((2 * (k + p) + m : ℕ) : ℝ) ≤ 1800 * (√(Real.log (1 / δ)) / ε + Real.log (1 / δ))) ∧
      1 - δ ≤ ((stdGaussianMatrix n (k + p)).prod (stdGaussianMatrix n m)).real
        {q | |A.hutchPPEst q.1 m q.2 - A.trace| ≤ ε * A.trace} ∧
      (0 < A.trace →
        1 - δ ≤ ((stdGaussianMatrix n (k + p)).prod (stdGaussianMatrix n m)).real
          {q | |A.hutchPPEst q.1 m q.2 - A.trace| < ε * A.trace}) := by
  set u4 : ℝ := Real.log (4 / δ)
  set u2 : ℝ := Real.log (2 / δ)
  have hu4_pos : 0 < u4 := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  set B : ℝ := max u4 (45 * √u4 / ε)
  let k : ℕ := ⌈B⌉₊
  let p : ℕ := max k 4
  let m : ℕ := k
  have hkB : B ≤ (k : ℝ) := Nat.le_ceil B
  obtain ⟨hk1, hm0, _⟩ := hutchPP_coeff_lt hε0 hδ0 hδ1 hkB hkB
  have hkp : k ≤ p := le_max_left k 4
  have hp4 : 4 ≤ p := le_max_right k 4
  have hu2_gt : 1 / 2 < u2 := by
    have h2 : (2 : ℝ) < 2 / δ := by rw [lt_div_iff₀ hδ0]; linarith
    have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
      exact (sq_lt_sq₀ (Real.exp_pos _).le zero_le_two).mp hsq
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp (1 / 2)).symm
      _ < u2 := Real.log_lt_log (Real.exp_pos _) (hexp_half.trans h2)
  have hu4_le : u4 ≤ 2 * u2 := by
    have h4 : 4 / δ ≤ (2 / δ) ^ 2 := by
      rw [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
      exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hδ0)
        (by nlinarith : δ ^ 2 ≤ δ)
    calc u4 ≤ Real.log ((2 / δ) ^ 2) := Real.log_le_log (div_pos (by norm_num) hδ0) h4
      _ = 2 * u2 := by rw [Real.log_pow]; ring
  have hsqrt_u4 : √u4 ≤ 2 * √u2 := by
    calc √u4 ≤ √(2 * u2) := Real.sqrt_le_sqrt hu4_le
      _ = √2 * √u2 := Real.sqrt_mul zero_le_two u2
      _ ≤ 2 * √u2 := mul_le_mul_of_nonneg_right
          (Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩) (Real.sqrt_nonneg _)
  have hk_lt : (k : ℝ) < B + 1 := Nat.ceil_lt_add_one (hu4_pos.le.trans (le_max_left _ _))
  have hB_le : B ≤ u4 + 45 * √u4 / ε :=
    max_le_iff.mpr ⟨le_add_of_nonneg_right (by positivity), le_add_of_nonneg_left hu4_pos.le⟩
  have hkp_le : ((p : ℕ) : ℝ) ≤ (k : ℝ) + 4 := by
    dsimp [p]; push_cast
    exact max_le_iff.mpr ⟨by linarith, by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]⟩
  have htot900 : ((2 * (k + p) + m : ℕ) : ℝ) ≤ 900 * (√u2 / ε + u2) := by
    have hcast : ((2 * (k + p) + m : ℕ) : ℝ) ≤ 5 * (k : ℝ) + 8 := by
      dsimp [m]; push_cast; linarith
    have hdiv_le : 225 * (√u4 / ε) ≤ 450 * (√u2 / ε) := by
      have h1 : √u4 / ε ≤ 2 * (√u2 / ε) := by
        rw [show 2 * (√u2 / ε) = (2 * √u2) / ε by ring]
        exact div_le_div_of_nonneg_right hsqrt_u4 hε0.le
      linarith
    have hsqrt_nn : 0 ≤ √u2 / ε := by positivity
    calc ((2 * (k + p) + m : ℕ) : ℝ)
        ≤ 5 * (u4 + 45 * √u4 / ε) + 13 := by linarith
      _ = 5 * u4 + 225 * (√u4 / ε) + 13 := by ring
      _ ≤ 10 * u2 + 450 * (√u2 / ε) + 26 * u2 := by linarith
      _ ≤ 900 * (√u2 / ε + u2) := by linarith
  have htot1800 (hδ_half : δ ≤ 1 / 2) :
      ((2 * (k + p) + m : ℕ) : ℝ) ≤ 1800 * (√(Real.log (1 / δ)) / ε + Real.log (1 / δ)) := by
    set u1 : ℝ := Real.log (1 / δ)
    have hu1_pos : 0 < u1 := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
    have hu2_le_2u1 : u2 ≤ 2 * u1 := by
      have h21 : 2 / δ ≤ (1 / δ) ^ 2 := by
        rw [div_pow, one_pow, le_div_iff₀ (sq_pos_of_pos hδ0)]
        have : 2 / δ * δ ^ 2 = 2 * δ := by field_simp [hδ0.ne']
        linarith
      calc u2 ≤ Real.log ((1 / δ) ^ 2) := Real.log_le_log (div_pos two_pos hδ0) h21
        _ = 2 * u1 := by rw [Real.log_pow]; ring
    have hsqrt_u2 : √u2 ≤ 2 * √u1 := by
      calc √u2 ≤ √(2 * u1) := Real.sqrt_le_sqrt hu2_le_2u1
        _ = √2 * √u1 := Real.sqrt_mul zero_le_two u1
        _ ≤ 2 * √u1 := mul_le_mul_of_nonneg_right
            (Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩) (Real.sqrt_nonneg _)
    have hdiv1 : 900 * (√u2 / ε) ≤ 1800 * (√u1 / ε) := by
      have h1 : √u2 / ε ≤ 2 * (√u1 / ε) := by
        rw [show 2 * (√u1 / ε) = (2 * √u1) / ε by ring]
        exact div_le_div_of_nonneg_right hsqrt_u2 hε0.le
      linarith
    linarith [htot900]
  let Pprod := (stdGaussianMatrix n (k + p)).prod (stdGaussianMatrix n m)
  have hfst : HasLaw Prod.fst (stdGaussianMatrix n (k + p)) Pprod :=
    MeasureTheory.measurePreserving_fst.hasLaw
  have hsnd : HasLaw Prod.snd (stdGaussianMatrix n m) Pprod :=
    MeasureTheory.measurePreserving_snd.hasLaw
  have hind : IndepFun Prod.fst Prod.snd Pprod :=
    (indepFun_iff_hasLaw_prodMk_prod hfst hsnd).mpr HasLaw.id
  exact ⟨k, p, m, hk1, hkp, hp4, hm0, htot900, htot1800,
    hA.measureReal_abs_hutchPPEst_sub_trace_le_ge hkp hp4 hfst hsnd hind hε0 hδ0 hδ1 hkB hkB,
    fun hAtr ↦ hA.measureReal_abs_hutchPPEst_sub_trace_lt_ge hkp hp4 hAtr hfst hsnd hind hε0 hδ0
      hδ1 hkB hkB⟩

end SampleComplexity

/-! ### 5. Concrete `Fin 2` Deterministic and Gaussian Witnesses -/

section Witnesses

/-- Concrete `2 × 2` rational 3–4–5 splitting and residual-contraction witness for `Hutch++`:
for `A = diagonal ![3, 4]` (`A.trace = 7`) and `S = !![1; 1]`,
`A.hutchPPRangeProj S = !![9/25, 12/25; 12/25, 16/25]` has projected trace `91 / 25`,
`A.hutchPPResidual S = !![1344/625, -1008/625; -1008/625, 756/625]` is nonzero positive
semidefinite with residual trace `84 / 25` (`91 / 25 + 84 / 25 = 7`), whereas `S = 0` leaves
residual `A` and `S = 1` annihilates the residual. -/
theorem exists_hutchPP_splitting_witness_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (S : Matrix (Fin 2) (Fin 1) ℝ),
      A.PosDef ∧
      A.trace = 7 ∧
      A.hutchPPRangeProj S =
        Matrix.of ![![(9 : ℝ) / 25, 12 / 25], ![12 / 25, 16 / 25]] ∧
      (A.hutchPPRangeProj S * A * A.hutchPPRangeProj S).trace = 91 / 25 ∧
      (A.hutchPPResidual S).trace = 84 / 25 ∧
      A.hutchPPRangeProj S ≠ 0 ∧
      A.hutchPPResidual S ≠ 0 ∧
      A.hutchPPResidual (0 : Matrix (Fin 2) (Fin 1) ℝ) = A ∧
      A.hutchPPResidual (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 4]
  let S : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![1]]
  have hA : A.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have htr : A.trace = 7 := by simp [A, Matrix.trace, Fin.sum_univ_two]; norm_num
  have hAS : A * S = Matrix.of ![![(3 : ℝ)], ![4]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, S, Matrix.mul_apply, Fin.sum_univ_two]
  have hAS_inj : Function.Injective (A * S).mulVec := fun x y hxy ↦ by
    ext j; fin_cases j
    have h0 := congrFun hxy 0
    rw [hAS] at h0
    simp only [mulVec, dotProduct, Fin.sum_univ_one, of_apply, cons_val_zero] at h0
    change x 0 = y 0
    linarith
  have hgram_inv : ((A * S)ᴴ * (A * S))⁻¹ = Matrix.of ![![(1 : ℝ) / 25]] := by
    refine inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    rw [hAS, conjTranspose_eq_transpose_of_trivial]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hpinv : (A * S).pinv = Matrix.of ![![(3 : ℝ) / 25, 4 / 25]] := by
    rw [pinv_eq_of_mulVec_injective hAS_inj, hgram_inv, hAS, conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i; fin_cases j <;> simp [Matrix.mul_apply] <;> norm_num
  have hP : A.hutchPPRangeProj S =
      Matrix.of ![![(9 : ℝ) / 25, 12 / 25], ![12 / 25, 16 / 25]] := by
    rw [hutchPPRangeProj_def, rangeProjector_def, hpinv, hAS]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> norm_num
  have hPAP_tr : (A.hutchPPRangeProj S * A * A.hutchPPRangeProj S).trace = 91 / 25 := by
    rw [hP]
    simp [A, Matrix.trace, Fin.sum_univ_two, vecMul, dotProduct]
    norm_num
  have hR_tr : (A.hutchPPResidual S).trace = 84 / 25 := by
    have hsplit := trace_hutchPPRangeProj_mul_add_hutchPPResidual A S
    linarith
  have hP_ne : A.hutchPPRangeProj S ≠ 0 := by
    intro h0; have := congrFun (congrFun h0 0) 0; rw [hP] at this; norm_num at this
  have hR_ne : A.hutchPPResidual S ≠ 0 := by
    intro h0; rw [h0, Matrix.trace_zero] at hR_tr; norm_num at hR_tr
  exact ⟨A, S, hA, htr, hP, hPAP_tr, hR_tr, hP_ne, hR_ne,
    hutchPPResidual_zero_right A, hutchPPResidual_one_right A⟩

/-- Concrete `2 × 2` Gaussian witness for `Hutch++` unbiasedness and `(ε, δ) = (1/2, 1/4)` sample
complexity on `A = diagonal ![3, 4]` (`A.trace = 7`). -/
theorem exists_hutchPP_gaussian_witness_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (k p m : ℕ),
      A.PosDef ∧
      A.trace = 7 ∧
      1 ≤ k ∧ k ≤ p ∧ 4 ≤ p ∧ 0 < m ∧
      ((2 * (k + p) + m : ℕ) : ℝ) ≤ 900 * (2 * √(Real.log 8) + Real.log 8) ∧
      ((2 * (k + p) + m : ℕ) : ℝ) ≤ 1800 * (2 * √(Real.log 4) + Real.log 4) ∧
      ∫ q, A.hutchPPEst q.1 m q.2
          ∂((stdGaussianMatrix 2 (k + p)).prod (stdGaussianMatrix 2 m)) = 7 ∧
      (3 : ℝ) / 4 ≤ ((stdGaussianMatrix 2 (k + p)).prod (stdGaussianMatrix 2 m)).real
          {q | |A.hutchPPEst q.1 m q.2 - 7| ≤ 7 / 2} ∧
      (3 : ℝ) / 4 ≤ ((stdGaussianMatrix 2 (k + p)).prod (stdGaussianMatrix 2 m)).real
          {q | |A.hutchPPEst q.1 m q.2 - 7| < 7 / 2} := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 4]
  have hA : A.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have htr : A.trace = 7 := by simp [A, Matrix.trace, Fin.sum_univ_two]; norm_num
  obtain ⟨k, p, m, hk1, hkp, hp4, hm0, htot2, htot1, hle, hlt⟩ :=
    hA.posSemidef.exists_hutchPPEst_sample_complexity (ε := 1 / 2) (δ := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num)
  have htot2' : ((2 * (k + p) + m : ℕ) : ℝ) ≤ 900 * (2 * √(Real.log 8) + Real.log 8) := by
    have h8 : (2 : ℝ) / (1 / 4) = 8 := by norm_num
    rw [h8] at htot2
    linarith
  have htot1' : ((2 * (k + p) + m : ℕ) : ℝ) ≤ 1800 * (2 * √(Real.log 4) + Real.log 4) := by
    have h1 := htot1 (by norm_num)
    have h4 : (1 : ℝ) / (1 / 4) = 4 := by norm_num
    rw [h4] at h1
    linarith
  let Pprod := (stdGaussianMatrix 2 (k + p)).prod (stdGaussianMatrix 2 m)
  have hfst : HasLaw Prod.fst (stdGaussianMatrix 2 (k + p)) Pprod :=
    MeasureTheory.measurePreserving_fst.hasLaw
  have hsnd : HasLaw Prod.snd (stdGaussianMatrix 2 m) Pprod :=
    MeasureTheory.measurePreserving_snd.hasLaw
  have hind : IndepFun Prod.fst Prod.snd Pprod :=
    (indepFun_iff_hasLaw_prodMk_prod hfst hsnd).mpr HasLaw.id
  have hexp : ∫ q, A.hutchPPEst q.1 m q.2 ∂Pprod = 7 :=
    (integral_hutchPPEst_eq_trace_gaussian hm0 A hfst hsnd hind).trans htr
  have hprob_le : (3 : ℝ) / 4 ≤ Pprod.real {q | |A.hutchPPEst q.1 m q.2 - 7| ≤ 7 / 2} := by
    rw [htr] at hle; norm_num at hle ⊢; exact hle
  have hprob_lt : (3 : ℝ) / 4 ≤ Pprod.real {q | |A.hutchPPEst q.1 m q.2 - 7| < 7 / 2} := by
    have h1 := hlt (by linarith)
    rw [htr] at h1; norm_num at h1 ⊢; exact h1
  exact ⟨A, k, p, m, hA, htr, hk1, hkp, hp4, hm0, htot2', htot1', hexp, hprob_le, hprob_lt⟩

end Witnesses

end Matrix
