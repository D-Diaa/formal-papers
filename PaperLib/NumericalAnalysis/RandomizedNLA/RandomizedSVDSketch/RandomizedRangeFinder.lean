module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic
public import Mathlib.Algebra.Order.Star.Real

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Deterministic Halko–Martinsson–Tropp Range-Finder and Power-Iteration Bounds

This module develops deterministic foundations for randomized low-rank matrix range-finding and
subspace power iteration under standard Lean axioms, built on Mathlib's Frobenius norm
(`Matrix.Norms.Frobenius`), ordered singular values (`Matrix.OrderedSVD`), and Moore–Penrose
pseudoinverses (`Matrix.pinv`) with orthogonal range projectors `Y * Y.pinv`:

1. **Orthogonal Projector Norm Contractions**: Frobenius and spectral-norm contraction bounds for
   general symmetric idempotent projectors and `Y * Y.pinv` / `1 - Y * Y.pinv`.
2. **Halko–Martinsson–Tropp Deterministic Range-Finder Master Bound**: structural residual error
   inequalities `hmtDeterministic_rangeFinder_projector_bound` and
   `hmtDeterministic_rangeFinder_errorBound` in both Frobenius and spectral norms.
3. **Power-Iteration Spectral-Gap Amplification**: `powerIteration_randomizedSVD_spectralDecay`,
   establishing both squared `(σ_k / σ_{k - 1}) ^ (4 * q)` and non-squared
   `(σ_k / σ_{k - 1}) ^ (2 * q)` error bounds for `B = (A * Aᵀ) ^ q * A` in Frobenius and
   spectral norms.
-/

public section

namespace NumericalAnalysis.SchwarzFilterSketch

open Matrix Matrix.OrderedSVD
open scoped BigOperators RealInnerProductSpace Matrix.Norms.Frobenius

/-! ### Section 0: Orthogonal Range Projectors and Norm Contractions -/

section Projectors

private lemma rangeProj_isSymm {m l : ℕ} (Y : Matrix (Fin m) (Fin l) ℝ) :
    (Y * Y.pinv).IsSymm := by
  simpa only [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.isHermitian_mul_pinv Y).eq

private lemma rangeProj_mul_self {m l : ℕ} (Y : Matrix (Fin m) (Fin l) ℝ) :
    (Y * Y.pinv) * (Y * Y.pinv) = Y * Y.pinv := by
  rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]

private lemma one_sub_idempotent {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ} (hP : P * P = P) :
    (1 - P) * (1 - P) = 1 - P := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hP]
  abel

private lemma one_sub_rangeProj_isSymm {m l : ℕ} (Y : Matrix (Fin m) (Fin l) ℝ) :
    (1 - Y * Y.pinv).IsSymm :=
  Matrix.isSymm_one.sub (rangeProj_isSymm Y)

private lemma one_sub_rangeProj_mul_self {m l : ℕ} (Y : Matrix (Fin m) (Fin l) ℝ) :
    (1 - Y * Y.pinv) * (1 - Y * Y.pinv) = 1 - Y * Y.pinv :=
  one_sub_idempotent (rangeProj_mul_self Y)

private lemma one_sub_rangeProj_mul_eq_zero {m l : ℕ} (Y : Matrix (Fin m) (Fin l) ℝ) :
    (1 - Y * Y.pinv) * Y = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_pinv_mul_self, sub_self]

private lemma frobenius_norm_sq_eq_sum_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.norm_eq_abs, sq_abs, Real.rpow_two]

private lemma frobenius_norm_sq_eq_trace_transpose_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma frobenius_norm_sq_eq_trace_mul_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = (A * Aᵀ).trace := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul, Matrix.trace_mul_comm]

private lemma frobenius_norm_sq_mul_left_of_orthonormal {m k n : ℕ}
    {Q : Matrix (Fin m) (Fin k) ℝ} (hQ : Qᵀ * Q = 1) (W : Matrix (Fin k) (Fin n) ℝ) :
    ‖Q * W‖ ^ 2 = ‖W‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul,
    Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q W, hQ, Matrix.one_mul]

private lemma norm_toEuclideanLin_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin A x‖ ^ 2 = x.ofLp ⬝ᵥ ((Aᵀ * A) *ᵥ x.ofLp) := by
  have h1 : ‖Matrix.toEuclideanLin A x‖ ^ 2 = ⟪x, Matrix.toEuclideanLin (Aᵀ * A) x⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    congr 1
    simp [Matrix.toEuclideanLin]
  rw [h1, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

/-- Any symmetric idempotent projector contracts the squared Frobenius norm. -/
theorem frobenius_norm_sq_proj_mul_le {m n : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hPs : P.IsSymm) (hPi : P * P = P) (W : Matrix (Fin m) (Fin n) ℝ) :
    ‖P * W‖ ^ 2 ≤ ‖W‖ ^ 2 := by
  have h1s : (1 - P)ᵀ = 1 - P := by simp [Matrix.IsSymm.eq hPs]
  have hpyth : ‖W‖ ^ 2 = ‖P * W‖ ^ 2 + ‖(1 - P) * W‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul,
      frobenius_norm_sq_eq_trace_transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.IsSymm.eq hPs, h1s, Matrix.mul_assoc Wᵀ P (P * W), ← Matrix.mul_assoc P P W, hPi,
      Matrix.mul_assoc Wᵀ (1 - P) ((1 - P) * W), ← Matrix.mul_assoc (1 - P) (1 - P) W,
      one_sub_idempotent hPi, ← Matrix.trace_add, ← Matrix.mul_add, ← Matrix.add_mul,
      add_sub_cancel, Matrix.one_mul]
  linarith [sq_nonneg ‖(1 - P) * W‖]

/-- Any symmetric idempotent projector contracts `spectralOpNorm`. -/
theorem spectralOpNorm_proj_mul_le {m n : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hPs : P.IsSymm) (hPi : P * P = P) (W : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.OrderedSVD.spectralOpNorm (P * W) ≤ Matrix.OrderedSVD.spectralOpNorm W := by
  have hP_le : Matrix.OrderedSVD.spectralOpNorm P ≤ 1 := by
    rw [Matrix.OrderedSVD.spectralOpNorm_eq_opNorm_toEuclideanLin]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    have h1s : (1 - P)ᵀ = 1 - P := by simp [Matrix.IsSymm.eq hPs]
    have hsum : ‖Matrix.toEuclideanLin P x‖ ^ 2 +
        ‖Matrix.toEuclideanLin (1 - P) x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_toEuclideanLin_sq, norm_toEuclideanLin_sq, Matrix.IsSymm.eq hPs, hPi, h1s,
        one_sub_idempotent hPi, ← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel,
        Matrix.one_mulVec, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq]
    have hsq : ‖(Matrix.toEuclideanLin P).toContinuousLinearMap x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      change ‖Matrix.toEuclideanLin P x‖ ^ 2 ≤ ‖x‖ ^ 2
      nlinarith [sq_nonneg ‖Matrix.toEuclideanLin (1 - P) x‖]
    exact (abs_le_of_sq_le_sq' (by nlinarith) (norm_nonneg x)).2
  exact (Matrix.OrderedSVD.spectralOpNorm_mul_le P W).trans
    (by simpa using mul_le_mul_of_nonneg_right hP_le (Matrix.OrderedSVD.spectralOpNorm_nonneg W))

/-- `Y * Y.pinv` contracts the squared Frobenius norm. -/
theorem frobenius_norm_sq_rangeProj_mul_le {m l n : ℕ}
    (Y : Matrix (Fin m) (Fin l) ℝ) (W : Matrix (Fin m) (Fin n) ℝ) :
    ‖(Y * Y.pinv) * W‖ ^ 2 ≤ ‖W‖ ^ 2 :=
  frobenius_norm_sq_proj_mul_le (rangeProj_isSymm Y) (rangeProj_mul_self Y) W

/-- `1 - Y * Y.pinv` contracts the squared Frobenius norm. -/
theorem frobenius_norm_sq_one_sub_rangeProj_mul_le {m l n : ℕ}
    (Y : Matrix (Fin m) (Fin l) ℝ) (W : Matrix (Fin m) (Fin n) ℝ) :
    ‖(1 - Y * Y.pinv) * W‖ ^ 2 ≤ ‖W‖ ^ 2 :=
  frobenius_norm_sq_proj_mul_le
    (one_sub_rangeProj_isSymm Y) (one_sub_rangeProj_mul_self Y) W

/-- `1 - Y * Y.pinv` contracts the Frobenius norm. -/
theorem frobenius_norm_one_sub_rangeProj_mul_le {m l n : ℕ}
    (Y : Matrix (Fin m) (Fin l) ℝ) (W : Matrix (Fin m) (Fin n) ℝ) :
    ‖(1 - Y * Y.pinv) * W‖ ≤ ‖W‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (frobenius_norm_sq_one_sub_rangeProj_mul_le Y W)

/-- `Y * Y.pinv` contracts `spectralOpNorm`. -/
theorem spectralOpNorm_rangeProj_mul_le {m l n : ℕ}
    (Y : Matrix (Fin m) (Fin l) ℝ) (W : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.OrderedSVD.spectralOpNorm ((Y * Y.pinv) * W) ≤
      Matrix.OrderedSVD.spectralOpNorm W :=
  spectralOpNorm_proj_mul_le (rangeProj_isSymm Y) (rangeProj_mul_self Y) W

/-- `1 - Y * Y.pinv` contracts `spectralOpNorm`. -/
theorem spectralOpNorm_one_sub_rangeProj_mul_le {m l n : ℕ}
    (Y : Matrix (Fin m) (Fin l) ℝ) (W : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.OrderedSVD.spectralOpNorm ((1 - Y * Y.pinv) * W) ≤
      Matrix.OrderedSVD.spectralOpNorm W :=
  spectralOpNorm_proj_mul_le
    (one_sub_rangeProj_isSymm Y) (one_sub_rangeProj_mul_self Y) W

end Projectors


/-! ### Section 1: Halko–Martinsson–Tropp Deterministic Structural Master Theorem -/

section DeterministicHMT

private lemma rangeFinder_bound_of_approx {m n k r l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin l) ℝ) (G : Matrix (Fin l) (Fin n) ℝ)
    (V₁ : Matrix (Fin n) (Fin k) ℝ) (V₂ : Matrix (Fin n) (Fin r) ℝ)
    (M₁ : Matrix (Fin m) (Fin r) ℝ) (M₂ : Matrix (Fin m) (Fin k) ℝ)
    (hV₁ : V₁ᵀ * V₁ = 1) (hV₂ : V₂ᵀ * V₂ = 1) (hV₁₂ : V₁ᵀ * V₂ = 0)
    (hdiff : A - Y * G = M₁ * V₂ᵀ - M₂ * V₁ᵀ) :
    ‖(1 - Y * Y.pinv) * A‖ ^ 2 ≤ ‖M₁‖ ^ 2 + ‖M₂‖ ^ 2 ∧
    Matrix.OrderedSVD.spectralOpNorm ((1 - Y * Y.pinv) * A) ^ 2 ≤
      Matrix.OrderedSVD.spectralOpNorm M₁ ^ 2 + Matrix.OrderedSVD.spectralOpNorm M₂ ^ 2 := by
  let W := A - Y * G
  have hproj : (1 - Y * Y.pinv) * A = (1 - Y * Y.pinv) * W := by
    rw [show W = A - Y * G by rfl, Matrix.mul_sub, ← Matrix.mul_assoc,
      one_sub_rangeProj_mul_eq_zero, Matrix.zero_mul, sub_zero]
  have hV₂₁ : V₂ᵀ * V₁ = 0 := by
    simpa [Matrix.transpose_mul] using congr_arg Matrix.transpose hV₁₂
  have hWWT : W * Wᵀ = M₁ * M₁ᵀ + M₂ * M₂ᵀ := by
    rw [show W = M₁ * V₂ᵀ - M₂ * V₁ᵀ from hdiff, Matrix.transpose_sub,
      Matrix.transpose_mul M₁ V₂ᵀ, Matrix.transpose_mul M₂ V₁ᵀ, Matrix.transpose_transpose,
      Matrix.transpose_transpose, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V₂ᵀ V₂ M₁ᵀ, hV₂, Matrix.one_mul,
      ← Matrix.mul_assoc V₂ᵀ V₁ M₂ᵀ, hV₂₁, Matrix.zero_mul, Matrix.mul_zero, sub_zero,
      ← Matrix.mul_assoc V₁ᵀ V₂ M₁ᵀ, hV₁₂, Matrix.zero_mul, Matrix.mul_zero, zero_sub,
      ← Matrix.mul_assoc V₁ᵀ V₁ M₂ᵀ, hV₁, Matrix.one_mul, sub_neg_eq_add]
  refine ⟨?_, ?_⟩
  · calc ‖(1 - Y * Y.pinv) * A‖ ^ 2 = ‖(1 - Y * Y.pinv) * W‖ ^ 2 := by rw [hproj]
      _ ≤ ‖W‖ ^ 2 := frobenius_norm_sq_one_sub_rangeProj_mul_le Y W
      _ = (M₁ * M₁ᵀ).trace + (M₂ * M₂ᵀ).trace := by
            rw [frobenius_norm_sq_eq_trace_mul_transpose W, hWWT, Matrix.trace_add]
      _ = ‖M₁‖ ^ 2 + ‖M₂‖ ^ 2 := by
            rw [← frobenius_norm_sq_eq_trace_mul_transpose,
              ← frobenius_norm_sq_eq_trace_mul_transpose]
  · have hbd : Matrix.OrderedSVD.spectralOpNorm W ≤
        √(Matrix.OrderedSVD.spectralOpNorm M₁ ^ 2 + Matrix.OrderedSVD.spectralOpNorm M₂ ^ 2) := by
      rw [← Matrix.OrderedSVD.spectralOpNorm_transpose,
        Matrix.OrderedSVD.spectralOpNorm_eq_opNorm_toEuclideanLin]
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
      have hsq : ‖Matrix.toEuclideanLin Wᵀ x‖ ^ 2 ≤
          (Matrix.OrderedSVD.spectralOpNorm M₁ ^ 2 +
            Matrix.OrderedSVD.spectralOpNorm M₂ ^ 2) * ‖x‖ ^ 2 := by
        rw [norm_toEuclideanLin_sq, Matrix.transpose_transpose, hWWT, Matrix.add_mulVec,
          dotProduct_add,
          show x.ofLp ⬝ᵥ ((M₁ * M₁ᵀ) *ᵥ x.ofLp) = ‖Matrix.toEuclideanLin M₁ᵀ x‖ ^ 2 by
            rw [norm_toEuclideanLin_sq, Matrix.transpose_transpose],
          show x.ofLp ⬝ᵥ ((M₂ * M₂ᵀ) *ᵥ x.ofLp) = ‖Matrix.toEuclideanLin M₂ᵀ x‖ ^ 2 by
            rw [norm_toEuclideanLin_sq, Matrix.transpose_transpose]]
        have hm1 : ‖Matrix.toEuclideanLin M₁ᵀ x‖ ≤ Matrix.OrderedSVD.spectralOpNorm M₁ * ‖x‖ := by
          rw [← Matrix.OrderedSVD.spectralOpNorm_transpose]
          exact Matrix.OrderedSVD.norm_toEuclideanLin_le_spectralOpNorm_mul M₁ᵀ x
        have hm2 : ‖Matrix.toEuclideanLin M₂ᵀ x‖ ≤ Matrix.OrderedSVD.spectralOpNorm M₂ * ‖x‖ := by
          rw [← Matrix.OrderedSVD.spectralOpNorm_transpose]
          exact Matrix.OrderedSVD.norm_toEuclideanLin_le_spectralOpNorm_mul M₂ᵀ x
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) hm1 2, pow_le_pow_left₀ (norm_nonneg _) hm2 2]
      have hroot := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (norm_nonneg _)] at hroot
    have hWsp := pow_le_pow_left₀ (Matrix.OrderedSVD.spectralOpNorm_nonneg W) hbd 2
    rw [Real.sq_sqrt (by positivity)] at hWsp
    rw [hproj]
    exact (pow_le_pow_left₀ (Matrix.OrderedSVD.spectralOpNorm_nonneg _)
      (spectralOpNorm_one_sub_rangeProj_mul_le Y W) 2).trans hWsp

/-- **Halko–Martinsson–Tropp deterministic range-finder projector bound (general `A * V₂` form)**:
for any orthogonal splitting `V₁ * V₁ᵀ + V₂ * V₂ᵀ = 1` with `(V₁ᵀ * Ω) * (V₁ᵀ * Ω).pinv = 1`,
both the squared Frobenius and squared spectral error of `(1 - (A * Ω) * (A * Ω).pinv) * A` are
bounded by `‖A * V₂‖² + ‖A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv‖²`. -/
theorem hmtDeterministic_rangeFinder_projector_bound {m n k r l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin l) ℝ)
    (V₁ : Matrix (Fin n) (Fin k) ℝ) (V₂ : Matrix (Fin n) (Fin r) ℝ)
    (hV₁ : V₁ᵀ * V₁ = 1) (hV₂ : V₂ᵀ * V₂ = 1) (hV₁₂ : V₁ᵀ * V₂ = 0)
    (hVsum : V₁ * V₁ᵀ + V₂ * V₂ᵀ = 1) (hΩ₁ : (V₁ᵀ * Ω) * (V₁ᵀ * Ω).pinv = 1) :
    ‖(1 - (A * Ω) * (A * Ω).pinv) * A‖ ^ 2 ≤
      ‖A * V₂‖ ^ 2 + ‖A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv‖ ^ 2 ∧
    Matrix.OrderedSVD.spectralOpNorm ((1 - (A * Ω) * (A * Ω).pinv) * A) ^ 2 ≤
      Matrix.OrderedSVD.spectralOpNorm (A * V₂) ^ 2 +
        Matrix.OrderedSVD.spectralOpNorm (A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv) ^ 2 := by
  refine rangeFinder_bound_of_approx A (A * Ω) ((V₁ᵀ * Ω).pinv * V₁ᵀ) V₁ V₂ (A * V₂)
    (A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv) hV₁ hV₂ hV₁₂ ?_
  have hA : A = A * V₁ * V₁ᵀ + A * V₂ * V₂ᵀ := by
    calc A = A * (V₁ * V₁ᵀ + V₂ * V₂ᵀ) := by rw [hVsum, Matrix.mul_one]
      _ = A * V₁ * V₁ᵀ + A * V₂ * V₂ᵀ := by rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
  have hZ : (A * Ω) * ((V₁ᵀ * Ω).pinv * V₁ᵀ) =
      A * V₁ * V₁ᵀ + A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv * V₁ᵀ := by
    rw [show A * Ω = A * V₁ * (V₁ᵀ * Ω) + A * V₂ * (V₂ᵀ * Ω) by
      calc A * Ω = A * (V₁ * V₁ᵀ + V₂ * V₂ᵀ) * Ω := by rw [hVsum, Matrix.mul_one]
        _ = A * V₁ * (V₁ᵀ * Ω) + A * V₂ * (V₂ᵀ * Ω) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc],
      Matrix.add_mul]
    congr 1
    · rw [Matrix.mul_assoc (A * V₁), ← Matrix.mul_assoc (V₁ᵀ * Ω), hΩ₁, Matrix.one_mul]
    · simp only [Matrix.mul_assoc]
  rw [hZ]
  nth_rw 1 [hA]
  abel

private lemma spectralOpNorm_mul_left_of_orthonormal {m p q : ℕ}
    {U : Matrix (Fin m) (Fin p) ℝ} (hU : Uᵀ * U = 1) (M : Matrix (Fin p) (Fin q) ℝ) :
    Matrix.OrderedSVD.spectralOpNorm (U * M) = Matrix.OrderedSVD.spectralOpNorm M := by
  rw [Matrix.OrderedSVD.spectralOpNorm_eq_opNorm_toEuclideanLin,
    Matrix.OrderedSVD.spectralOpNorm_eq_opNorm_toEuclideanLin]
  have hnorm (x : EuclideanSpace ℝ (Fin q)) :
      ‖(Matrix.toEuclideanLin (U * M)).toContinuousLinearMap x‖ =
        ‖(Matrix.toEuclideanLin M).toContinuousLinearMap x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖Matrix.toEuclideanLin (U * M) x‖ ^ 2 = ‖Matrix.toEuclideanLin M x‖ ^ 2
    rw [norm_toEuclideanLin_sq, norm_toEuclideanLin_sq, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Uᵀ U M, hU, Matrix.one_mul]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rw [hnorm x]
    exact ContinuousLinearMap.le_opNorm _ x
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rw [← hnorm x]
    exact ContinuousLinearMap.le_opNorm _ x

/-- **Halko–Martinsson–Tropp deterministic structural master theorem (Theorem 9.1)**:
for an orthogonal block partition `A = U₁ * S₁ * V₁ᵀ + U₂ * S₂ * V₂ᵀ` with `U₂ᵀ * U₂ = 1` and
`(V₁ᵀ * Ω) * (V₁ᵀ * Ω).pinv = 1`, the squared Frobenius and spectral range-finder errors satisfy
`‖(1 - (A * Ω) * (A * Ω).pinv) * A‖² ≤ ‖S₂‖² + ‖S₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv‖²` and the
analogous `spectralOpNorm` inequality. -/
theorem hmtDeterministic_rangeFinder_errorBound {m n k r p₁ p₂ l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin l) ℝ)
    (U₁ : Matrix (Fin m) (Fin p₁) ℝ) (U₂ : Matrix (Fin m) (Fin p₂) ℝ)
    (S₁ : Matrix (Fin p₁) (Fin k) ℝ) (S₂ : Matrix (Fin p₂) (Fin r) ℝ)
    (V₁ : Matrix (Fin n) (Fin k) ℝ) (V₂ : Matrix (Fin n) (Fin r) ℝ)
    (hA : A = U₁ * S₁ * V₁ᵀ + U₂ * S₂ * V₂ᵀ) (hU₂ : U₂ᵀ * U₂ = 1)
    (hV₁ : V₁ᵀ * V₁ = 1) (hV₂ : V₂ᵀ * V₂ = 1) (hV₁₂ : V₁ᵀ * V₂ = 0)
    (hVsum : V₁ * V₁ᵀ + V₂ * V₂ᵀ = 1) (hΩ₁ : (V₁ᵀ * Ω) * (V₁ᵀ * Ω).pinv = 1) :
    ‖(1 - (A * Ω) * (A * Ω).pinv) * A‖ ^ 2 ≤
      ‖S₂‖ ^ 2 + ‖S₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv‖ ^ 2 ∧
    Matrix.OrderedSVD.spectralOpNorm ((1 - (A * Ω) * (A * Ω).pinv) * A) ^ 2 ≤
      Matrix.OrderedSVD.spectralOpNorm S₂ ^ 2 +
        Matrix.OrderedSVD.spectralOpNorm (S₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv) ^ 2 := by
  have hAV₂ : A * V₂ = U₂ * S₂ := by
    calc A * V₂ = (U₁ * S₁ * V₁ᵀ + U₂ * S₂ * V₂ᵀ) * V₂ := by rw [hA]
      _ = U₁ * S₁ * (V₁ᵀ * V₂) + U₂ * S₂ * (V₂ᵀ * V₂) := by
          simp only [Matrix.add_mul, Matrix.mul_assoc]
      _ = U₂ * S₂ := by rw [hV₁₂, hV₂, Matrix.mul_zero, Matrix.mul_one, zero_add]
  have hF₁ : ‖A * V₂‖ ^ 2 = ‖S₂‖ ^ 2 := by
    rw [hAV₂, frobenius_norm_sq_mul_left_of_orthonormal hU₂]
  have hF₂ : ‖A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv‖ ^ 2 =
      ‖S₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv‖ ^ 2 := by
    rw [hAV₂, Matrix.mul_assoc U₂ S₂, Matrix.mul_assoc U₂ (S₂ * (V₂ᵀ * Ω)),
      frobenius_norm_sq_mul_left_of_orthonormal hU₂]
  have hS₁ : Matrix.OrderedSVD.spectralOpNorm (A * V₂) =
      Matrix.OrderedSVD.spectralOpNorm S₂ := by
    rw [hAV₂, spectralOpNorm_mul_left_of_orthonormal hU₂]
  have hS₂ : Matrix.OrderedSVD.spectralOpNorm (A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv) =
      Matrix.OrderedSVD.spectralOpNorm (S₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv) := by
    rw [hAV₂, Matrix.mul_assoc U₂ S₂, Matrix.mul_assoc U₂ (S₂ * (V₂ᵀ * Ω)),
      spectralOpNorm_mul_left_of_orthonormal hU₂]
  obtain ⟨hbd1, hbd2⟩ :=
    hmtDeterministic_rangeFinder_projector_bound A Ω V₁ V₂ hV₁ hV₂ hV₁₂ hVsum hΩ₁
  exact ⟨by rwa [hF₁, hF₂] at hbd1, by rwa [hS₁, hS₂] at hbd2⟩

end DeterministicHMT

/-! ### Section 2: Power-Iteration Spectral-Gap Amplification -/

section PowerIteration

private lemma unitary_transpose_mul {n : ℕ} (U : unitaryGroup (Fin n) ℝ) :
    (U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (U : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using U.prop.1

private lemma unitary_mul_transpose {n : ℕ} (U : unitaryGroup (Fin n) ℝ) :
    (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
  simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using U.prop.2

private lemma unitary_split_ortho {n k : ℕ} (hkn : k ≤ n) (V : Matrix.unitaryGroup (Fin n) ℝ) :
    let V₁ : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦
      (V : Matrix (Fin n) (Fin n) ℝ) i ⟨j.1, lt_of_lt_of_le j.isLt hkn⟩
    let V₂ : Matrix (Fin n) (Fin (n - k)) ℝ := Matrix.of fun i j ↦
      (V : Matrix (Fin n) (Fin n) ℝ) i ⟨k + j.1, by have := j.isLt; omega⟩
    V₁ᵀ * V₁ = 1 ∧ V₂ᵀ * V₂ = 1 ∧ V₁ᵀ * V₂ = 0 ∧ V₁ * V₁ᵀ + V₂ * V₂ᵀ = 1 := by
  intro V₁ V₂
  have hVl := unitary_transpose_mul V
  have hVr := unitary_mul_transpose V
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    simpa [V₁, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff] using
      congr_fun (congr_fun hVl ⟨i.1, lt_of_lt_of_le i.isLt hkn⟩)
        ⟨j.1, lt_of_lt_of_le j.isLt hkn⟩
  · ext i j
    simpa [V₂, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff] using
      congr_fun (congr_fun hVl ⟨k + i.1, by have := i.isLt; omega⟩)
        ⟨k + j.1, by have := j.isLt; omega⟩
  · ext i j
    have hne :
        (⟨i.1, lt_of_lt_of_le i.isLt hkn⟩ : Fin n) ≠ ⟨k + j.1, by have := j.isLt; omega⟩ :=
      fun h ↦ by have := Fin.mk.inj h; omega
    simpa [V₁, V₂, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hne] using
      congr_fun (congr_fun hVl ⟨i.1, lt_of_lt_of_le i.isLt hkn⟩)
        ⟨k + j.1, by have := j.isLt; omega⟩
  · ext i j
    have h1 := congr_fun (congr_fun hVr i) j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      V₁, V₂, Matrix.of_apply] at h1 ⊢
    rw [← h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin n ↦ a.1 < k)]
    congr 1
    · exact Finset.sum_bij (fun a _ ↦ ⟨a.1, lt_of_lt_of_le a.isLt hkn⟩)
        (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun b hb ↦ ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    · exact Finset.sum_bij (fun a _ ↦ ⟨k + a.1, by have := a.isLt; omega⟩)
        (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega))
        (fun b hb ↦ ⟨⟨b.1 - k, by have := (Finset.mem_filter.mp hb).2; omega⟩, Finset.mem_univ _,
          Fin.ext (by have := (Finset.mem_filter.mp hb).2; dsimp; omega)⟩)
        (fun _ _ ↦ rfl)

private lemma power_rectDiag_mul {m n : ℕ} (d : Fin (min m n) → ℝ) (q : ℕ) :
    (Matrix.OrderedSVD.rectDiag m n d * (Matrix.OrderedSVD.rectDiag m n d)ᵀ) ^ q *
      Matrix.OrderedSVD.rectDiag m n d =
      Matrix.OrderedSVD.rectDiag m n (fun j ↦ d j ^ (2 * q + 1)) := by
  have hgram : Matrix.OrderedSVD.rectDiag m n d * (Matrix.OrderedSVD.rectDiag m n d)ᵀ =
      Matrix.diagonal fun i : Fin m ↦ if h : i.1 < min m n then d ⟨i.1, h⟩ ^ 2 else 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.OrderedSVD.rectDiag_apply,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hi : (i : ℕ) < n
      · have him : (i : ℕ) < min m n := Nat.lt_min.mpr ⟨i.isLt, hi⟩
        simp only [↓reduceIte, him, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨i.1, hi⟩]
        · simp [sq]
        · intro a _ ha
          simp only [show (i : ℕ) ≠ (a : ℕ) from fun h ↦ ha (Fin.ext h.symm), ↓reduceDIte,
            mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [↓reduceIte, show ¬ (i : ℕ) < min m n from fun h ↦ hi (Nat.lt_min.mp h).2,
          ↓reduceDIte]
        exact Finset.sum_eq_zero fun a _ ↦ by
          simp only [show (i : ℕ) ≠ (a : ℕ) from fun h ↦ hi (h ▸ a.isLt), ↓reduceDIte, mul_zero]
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases hia : (i : ℕ) = (a : ℕ)
      · simp only [show (j : ℕ) ≠ (a : ℕ) from fun h ↦ hij (Fin.ext (hia.trans h.symm)),
          ↓reduceDIte, mul_zero]
      · simp only [hia, ↓reduceDIte, zero_mul]
  rw [hgram]
  induction q with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Matrix.mul_assoc, ih]
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.OrderedSVD.rectDiag_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    by_cases hij : (i : ℕ) = (j : ℕ)
    · have hjm : (j : ℕ) < min m n := Nat.lt_min.mpr ⟨hij ▸ i.isLt, j.isLt⟩
      simp only [hij, hjm, ↓reduceDIte]
      ring
    · simp [hij]

private lemma rectDiag_mul_right_block_entry {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (V : Matrix.unitaryGroup (Fin n) ℝ)
    (i : Fin m) (b : Fin (n - k)) :
    let Vm : Matrix (Fin n) (Fin n) ℝ := V
    let V₂ : Matrix (Fin n) (Fin (n - k)) ℝ := Matrix.of fun a b ↦
      Vm a ⟨k + b.1, by have := b.isLt; omega⟩
    (Matrix.OrderedSVD.rectDiag m n (Matrix.OrderedSVD.singVal A) * (Vmᵀ * V₂)) i b =
      if h : (i : ℕ) = k + (b : ℕ) then
        Matrix.OrderedSVD.singVal A ⟨i.1, Nat.lt_min.mpr ⟨i.isLt, h ▸ (by have := b.isLt; omega)⟩⟩
      else 0 := by
  intro Vm V₂
  have hVmV₂ : Vmᵀ * V₂ = Matrix.of fun (a : Fin n) (c : Fin (n - k)) ↦
      if (a : ℕ) = k + (c : ℕ) then (1 : ℝ) else 0 := by
    ext a c
    simpa [V₂, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff] using
      congr_fun (congr_fun (unitary_transpose_mul V) a) ⟨k + c.1, by have := c.isLt; omega⟩
  rw [hVmV₂]
  simp only [Matrix.mul_apply, Matrix.OrderedSVD.rectDiag_apply, Matrix.of_apply, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single ⟨k + b.1, by have := b.isLt; omega⟩]
  · by_cases hib : (i : ℕ) = k + (b : ℕ)
    · simp [hib]
    · simp [hib]
  · intro a _ ha
    simp [show (a : ℕ) ≠ k + (b : ℕ) from fun h ↦ ha (Fin.ext h)]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma frobenius_norm_sq_svd_tail {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix.unitaryGroup (Fin m) ℝ) (V : Matrix.unitaryGroup (Fin n) ℝ)
    (hSVD : A = (U : Matrix (Fin m) (Fin m) ℝ) *
      Matrix.OrderedSVD.rectDiag m n (Matrix.OrderedSVD.singVal A) *
      (V : Matrix (Fin n) (Fin n) ℝ)ᴴ) :
    let V₂ : Matrix (Fin n) (Fin (n - k)) ℝ := Matrix.of fun i j ↦
      (V : Matrix (Fin n) (Fin n) ℝ) i ⟨k + j.1, by have := j.isLt; omega⟩
    ‖A * V₂‖ ^ 2 =
      ∑ j : Fin (min m n), if k ≤ j.1 then Matrix.OrderedSVD.singVal A j ^ 2 else 0 := by
  intro V₂
  let Um : Matrix (Fin m) (Fin m) ℝ := U
  let Vm : Matrix (Fin n) (Fin n) ℝ := V
  have hA_eq : A = Um * Matrix.OrderedSVD.rectDiag m n (Matrix.OrderedSVD.singVal A) * Vmᵀ := by
    simpa [Um, Vm, Matrix.conjTranspose_eq_transpose_of_trivial] using hSVD
  conv_lhs => rw [hA_eq, Matrix.mul_assoc Um, Matrix.mul_assoc Um, Matrix.mul_assoc]
  rw [frobenius_norm_sq_mul_left_of_orthonormal (unitary_transpose_mul U),
    frobenius_norm_sq_eq_sum_sq]
  have hrow (i : Fin m) :
      ∑ b : Fin (n - k), (Matrix.OrderedSVD.rectDiag m n (Matrix.OrderedSVD.singVal A) *
        (Vmᵀ * V₂)) i b ^ 2 =
        if h : k ≤ i.1 ∧ i.1 < min m n then Matrix.OrderedSVD.singVal A ⟨i.1, h.2⟩ ^ 2 else 0 := by
    have hentry (b : Fin (n - k)) :
        (Matrix.OrderedSVD.rectDiag m n (Matrix.OrderedSVD.singVal A) * (Vmᵀ * V₂)) i b =
          if h : (i : ℕ) = k + (b : ℕ) then
            Matrix.OrderedSVD.singVal A
              ⟨i.1, Nat.lt_min.mpr ⟨i.isLt, h ▸ (by have := b.isLt; omega)⟩⟩
          else 0 := rectDiag_mul_right_block_entry A V i b
    simp_rw [hentry]
    by_cases h : k ≤ i.1 ∧ i.1 < min m n
    · simp only [h, and_self, ↓reduceDIte]
      have hbk : i.1 - k < n - k := by have := Nat.lt_min.mp h.2; omega
      rw [Finset.sum_eq_single ⟨i.1 - k, hbk⟩]
      · simp [Nat.add_sub_of_le h.1]
      · intro b _ hb
        have hne : (i : ℕ) ≠ k + (b : ℕ) := fun heq ↦ hb (Fin.ext (by dsimp; omega))
        simp [hne]
      · intro hb; exact absurd (Finset.mem_univ _) hb
    · simp only [h, ↓reduceDIte]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hne : (i : ℕ) ≠ k + (b : ℕ) := by
        intro heq
        apply h
        exact ⟨by omega, Nat.lt_min.mpr ⟨i.isLt, by have := b.isLt; omega⟩⟩
      simp [hne]
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i,
    Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
      if h : k ≤ i ∧ i < min m n then Matrix.OrderedSVD.singVal A ⟨i, h.2⟩ ^ 2 else 0)]
  have hsplit := Finset.sum_range_add (fun i ↦ if h : k ≤ i ∧ i < min m n then
    Matrix.OrderedSVD.singVal A ⟨i, h.2⟩ ^ 2 else 0) (min m n) (m - min m n)
  rw [Nat.add_sub_of_le (Nat.min_le_left m n)] at hsplit
  rw [hsplit]
  have htail0 : ∑ i ∈ Finset.range (m - min m n),
      (if h : k ≤ min m n + i ∧ min m n + i < min m n then
        Matrix.OrderedSVD.singVal A ⟨min m n + i, h.2⟩ ^ 2 else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by split_ifs <;> [omega; rfl]
  rw [htail0, add_zero]
  symm
  rw [show (∑ j : Fin (min m n), if k ≤ j.1 then Matrix.OrderedSVD.singVal A j ^ 2 else 0) =
      ∑ j : Fin (min m n), if h : j.1 < min m n then
        (if k ≤ j.1 then Matrix.OrderedSVD.singVal A ⟨j.1, h⟩ ^ 2 else 0) else 0 from
      Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt],
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ if h : j < min m n then
      (if k ≤ j then Matrix.OrderedSVD.singVal A ⟨j, h⟩ ^ 2 else 0) else 0)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j < min m n := Finset.mem_range.mp hj
  by_cases hkj : k ≤ j <;> simp [hj', hkj]

private lemma spectralOpNorm_svd_tail_le {m n k : ℕ} (hkmin : k < min m n)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix.unitaryGroup (Fin m) ℝ) (V : Matrix.unitaryGroup (Fin n) ℝ)
    (hSVD : A = (U : Matrix (Fin m) (Fin m) ℝ) *
      Matrix.OrderedSVD.rectDiag m n (Matrix.OrderedSVD.singVal A) *
      (V : Matrix (Fin n) (Fin n) ℝ)ᴴ) :
    let V₂ : Matrix (Fin n) (Fin (n - k)) ℝ := Matrix.of fun i j ↦
      (V : Matrix (Fin n) (Fin n) ℝ) i ⟨k + j.1, by have := j.isLt; omega⟩
    Matrix.OrderedSVD.spectralOpNorm (A * V₂) ≤ Matrix.OrderedSVD.singVal A ⟨k, hkmin⟩ := by
  intro V₂
  have hkn : k < n := (Nat.lt_min.mp hkmin).2
  let Um : Matrix (Fin m) (Fin m) ℝ := U
  let Vm : Matrix (Fin n) (Fin n) ℝ := V
  let M : Matrix (Fin m) (Fin (n - k)) ℝ :=
    Matrix.OrderedSVD.rectDiag m n (Matrix.OrderedSVD.singVal A) * (Vmᵀ * V₂)
  have hAM : A * V₂ = Um * M := by
    have hA_eq : A = Um * Matrix.OrderedSVD.rectDiag m n (Matrix.OrderedSVD.singVal A) * Vmᵀ := by
      simpa [Um, Vm, Matrix.conjTranspose_eq_transpose_of_trivial] using hSVD
    rw [hA_eq, Matrix.mul_assoc Um, Matrix.mul_assoc Um, Matrix.mul_assoc]
  rw [hAM, spectralOpNorm_mul_left_of_orthonormal (unitary_transpose_mul U),
    Matrix.OrderedSVD.spectralOpNorm_eq_opNorm_toEuclideanLin]
  refine ContinuousLinearMap.opNorm_le_bound _ (Matrix.OrderedSVD.singVal_nonneg A _) fun x ↦ ?_
  have hsq : ‖(Matrix.toEuclideanLin M).toContinuousLinearMap x‖ ^ 2 ≤
      (Matrix.OrderedSVD.singVal A ⟨k, hkmin⟩ * ‖x‖) ^ 2 := by
    change ‖Matrix.toEuclideanLin M x‖ ^ 2 ≤ _
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]
    let g : Fin m → Fin (n - k) := fun i ↦
      if h : i.1 - k < n - k then ⟨i.1 - k, h⟩ else ⟨0, by omega⟩
    have hterm (i : Fin m) :
        (∑ b : Fin (n - k), M i b * x.ofLp b) ^ 2 ≤
          if k ≤ i.1 ∧ i.1 < min m n then
            Matrix.OrderedSVD.singVal A ⟨k, hkmin⟩ ^ 2 * x.ofLp (g i) ^ 2
          else 0 := by
      have hentry (b : Fin (n - k)) :
          M i b = if h : (i : ℕ) = k + (b : ℕ) then
            Matrix.OrderedSVD.singVal A
              ⟨i.1, Nat.lt_min.mpr ⟨i.isLt, h ▸ (by have := b.isLt; omega)⟩⟩
          else 0 := rectDiag_mul_right_block_entry A V i b
      simp_rw [hentry]
      by_cases h : k ≤ i.1 ∧ i.1 < min m n
      · have hbk : i.1 - k < n - k := by have := Nat.lt_min.mp h.2; omega
        have hg : g i = ⟨i.1 - k, hbk⟩ := by simp [g, hbk]
        simp only [h, and_self, ↓reduceIte, hg]
        rw [Finset.sum_eq_single ⟨i.1 - k, hbk⟩]
        · simp only [Nat.add_sub_of_le h.1, ↓reduceDIte, mul_pow]
          have hσ_le : Matrix.OrderedSVD.singVal A ⟨i.1, h.2⟩ ≤
              Matrix.OrderedSVD.singVal A ⟨k, hkmin⟩ :=
            Matrix.OrderedSVD.singVal_antitone A (Fin.mk_le_mk.mpr h.1)
          have hσ_sq : Matrix.OrderedSVD.singVal A ⟨i.1, h.2⟩ ^ 2 ≤
              Matrix.OrderedSVD.singVal A ⟨k, hkmin⟩ ^ 2 :=
            pow_le_pow_left₀ (Matrix.OrderedSVD.singVal_nonneg A _) hσ_le 2
          exact mul_le_mul_of_nonneg_right hσ_sq (sq_nonneg _)
        · intro b _ hb
          have hne : (i : ℕ) ≠ k + (b : ℕ) := fun heq ↦ hb (Fin.ext (by dsimp; omega))
          simp [hne]
        · intro hb; exact absurd (Finset.mem_univ _) hb
      · simp only [h, ↓reduceIte]
        rw [Finset.sum_eq_zero fun b _ ↦ ?_]
        · simp
        · have hne : (i : ℕ) ≠ k + (b : ℕ) := by
            intro heq
            apply h
            exact ⟨by omega, Nat.lt_min.mpr ⟨i.isLt, by have := b.isLt; omega⟩⟩
          simp [hne]
    let s : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ k ≤ i.1 ∧ i.1 < min m n
    have hg_inj : Set.InjOn g s := by
      intro i₁ hi₁ i₂ hi₂ heq
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      have hk1 : i₁.1 - k < n - k := by have := Nat.lt_min.mp h1.2; omega
      have hk2 : i₂.1 - k < n - k := by have := Nat.lt_min.mp h2.2; omega
      simp only [g, hk1, hk2, ↓reduceDIte, Fin.ext_iff] at heq
      exact Fin.ext (by omega)
    calc ∑ i : Fin m, (∑ b : Fin (n - k), M i b * x.ofLp b) ^ 2
        ≤ ∑ i : Fin m, (if k ≤ i.1 ∧ i.1 < min m n then
            Matrix.OrderedSVD.singVal A ⟨k, hkmin⟩ ^ 2 * x.ofLp (g i) ^ 2 else 0) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = ∑ i ∈ s, Matrix.OrderedSVD.singVal A ⟨k, hkmin⟩ ^ 2 * x.ofLp (g i) ^ 2 := by
          rw [← Finset.sum_filter]
      _ = ∑ b ∈ s.image g, Matrix.OrderedSVD.singVal A ⟨k, hkmin⟩ ^ 2 * x.ofLp b ^ 2 :=
          (Finset.sum_image (f := fun b ↦ Matrix.OrderedSVD.singVal A ⟨k, hkmin⟩ ^ 2 *
            x.ofLp b ^ 2) fun _ ha _ hb heq ↦ hg_inj ha hb heq).symm
      _ ≤ ∑ b : Fin (n - k), Matrix.OrderedSVD.singVal A ⟨k, hkmin⟩ ^ 2 * x.ofLp b ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Matrix.OrderedSVD.singVal_nonneg A _) (norm_nonneg x))).mp hsq

private lemma powerIteration_rangeFinder_projector_bound {m n k l : ℕ} (q : ℕ) (hk1 : 1 ≤ k)
    (hkmin : k < min m n) (A : Matrix (Fin m) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin l) ℝ)
    (U : Matrix.unitaryGroup (Fin m) ℝ) (V : Matrix.unitaryGroup (Fin n) ℝ)
    (hSVD : A = (U : Matrix (Fin m) (Fin m) ℝ) *
      Matrix.OrderedSVD.rectDiag m n (Matrix.OrderedSVD.singVal A) *
      (V : Matrix (Fin n) (Fin n) ℝ)ᴴ)
    (hσk : 0 < Matrix.OrderedSVD.singVal A ⟨k - 1, Nat.lt_trans (Nat.sub_lt hk1 Nat.one_pos) hkmin⟩)
    (hΩ₁ : ((Matrix.of fun (i : Fin n) (j : Fin k) ↦
        (V : Matrix (Fin n) (Fin n) ℝ) i ⟨j.1, lt_trans j.isLt (Nat.lt_min.mp hkmin).2⟩)ᵀ * Ω) *
      ((Matrix.of fun (i : Fin n) (j : Fin k) ↦
        (V : Matrix (Fin n) (Fin n) ℝ) i ⟨j.1, lt_trans j.isLt (Nat.lt_min.mp hkmin).2⟩)ᵀ *
          Ω).pinv = 1) :
    let V₁ : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦
      (V : Matrix (Fin n) (Fin n) ℝ) i ⟨j.1, lt_trans j.isLt (Nat.lt_min.mp hkmin).2⟩
    let V₂ : Matrix (Fin n) (Fin (n - k)) ℝ := Matrix.of fun i j ↦
      (V : Matrix (Fin n) (Fin n) ℝ) i ⟨k + j.1, by have := j.isLt; omega⟩
    let B : Matrix (Fin m) (Fin n) ℝ := (A * Aᵀ) ^ q * A
    let ρ : ℝ := Matrix.OrderedSVD.singVal A ⟨k, hkmin⟩ /
      Matrix.OrderedSVD.singVal A ⟨k - 1, Nat.lt_trans (Nat.sub_lt hk1 Nat.one_pos) hkmin⟩
    ‖(1 - (B * Ω) * (B * Ω).pinv) * A‖ ^ 2 ≤
      ‖A * V₂‖ ^ 2 +
        ρ ^ (4 * q) * ‖A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv‖ ^ 2 ∧
    Matrix.OrderedSVD.spectralOpNorm ((1 - (B * Ω) * (B * Ω).pinv) * A) ^ 2 ≤
      Matrix.OrderedSVD.spectralOpNorm (A * V₂) ^ 2 +
        ρ ^ (4 * q) *
          Matrix.OrderedSVD.spectralOpNorm (A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv) ^ 2 := by
  intro V₁ V₂ B ρ
  have hkn : k ≤ n := le_of_lt (Nat.lt_min.mp hkmin).2
  let Um : Matrix (Fin m) (Fin m) ℝ := U
  let Vm : Matrix (Fin n) (Fin n) ℝ := V
  have hUl : Umᵀ * Um = 1 := unitary_transpose_mul U
  have hUr : Um * Umᵀ = 1 := unitary_mul_transpose U
  have hVl : Vmᵀ * Vm = 1 := unitary_transpose_mul V
  have hA_eq : A = Um * Matrix.OrderedSVD.rectDiag m n (Matrix.OrderedSVD.singVal A) * Vmᵀ := by
    simpa [Um, Vm, Matrix.conjTranspose_eq_transpose_of_trivial] using hSVD
  obtain ⟨hV₁, hV₂, hV₁₂, hVsum⟩ := unitary_split_ortho hkn V
  let σ := Matrix.OrderedSVD.singVal A
  have hB_eq : B = Um * Matrix.OrderedSVD.rectDiag m n (fun j ↦ σ j ^ (2 * q + 1)) * Vmᵀ := by
    have hAAT : A * Aᵀ =
        Um * (Matrix.OrderedSVD.rectDiag m n σ * (Matrix.OrderedSVD.rectDiag m n σ)ᵀ) * Umᵀ := by
      rw [hA_eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vmᵀ Vm, hVl, Matrix.one_mul]
    have hpow_c : ∀ r : ℕ, (A * Aᵀ) ^ r =
        Um * (Matrix.OrderedSVD.rectDiag m n σ *
          (Matrix.OrderedSVD.rectDiag m n σ)ᵀ) ^ r * Umᵀ := by
      intro r
      induction r with
      | zero => simp [hUr]
      | succ r ih =>
        rw [pow_succ, ih, hAAT, pow_succ]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Umᵀ Um, hUl, Matrix.one_mul]
    rw [show B = (A * Aᵀ) ^ q * A from rfl, hpow_c q, hA_eq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Umᵀ Um, hUl, Matrix.one_mul, ← Matrix.mul_assoc (_ ^ q),
      power_rectDiag_mul]
  let D₁ : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.diagonal fun i ↦ σ ⟨i.1, lt_trans i.isLt hkmin⟩ ^ (2 * q)
  let D₁_inv : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.diagonal fun i ↦ (σ ⟨i.1, lt_trans i.isLt hkmin⟩ ^ (2 * q))⁻¹
  let D₂ : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun i : Fin m ↦
    if h : k ≤ i.1 ∧ i.1 < min m n then σ ⟨i.1, h.2⟩ ^ (2 * q) else 0
  have hD₁_mul : D₁ * D₁_inv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      have hpos : 0 < σ ⟨i.1, lt_trans i.isLt hkmin⟩ := lt_of_lt_of_le hσk
        (Matrix.OrderedSVD.singVal_antitone A (Fin.mk_le_mk.mpr (by have := i.isLt; omega)))
      simp [mul_inv_cancel₀ (pow_pos hpos _).ne']
    · simp [hij]
  have hBV₁ : B * V₁ = A * V₁ * D₁ := by
    rw [hB_eq, hA_eq]
    have hVmV₁ : Vmᵀ * V₁ = Matrix.of fun (a : Fin n) (b : Fin k) ↦
        if (a : ℕ) = (b : ℕ) then (1 : ℝ) else 0 := by
      ext a b
      simpa [V₁, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff] using
        congr_fun (congr_fun hVl a) ⟨b.1, lt_of_lt_of_le b.isLt hkn⟩
    simp only [Matrix.mul_assoc, hVmV₁]
    congr 1
    ext i j
    rw [← Matrix.mul_assoc (Matrix.OrderedSVD.rectDiag m n _), Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Matrix.OrderedSVD.rectDiag_apply, Matrix.of_apply, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single ⟨j.1, lt_of_lt_of_le j.isLt hkn⟩,
      Finset.sum_eq_single ⟨j.1, lt_of_lt_of_le j.isLt hkn⟩]
    · by_cases hij : (i : ℕ) = (j : ℕ)
      · simp only [hij, ↓reduceDIte, ↓reduceIte, σ]; ring
      · simp [hij]
    · intro a _ ha; simp only [show (a : ℕ) ≠ (j : ℕ) from fun h ↦ ha (Fin.ext h), ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; simp only [show (a : ℕ) ≠ (j : ℕ) from fun h ↦ ha (Fin.ext h), ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hBV₂ : B * V₂ = Um * D₂ * Umᵀ * (A * V₂) := by
    rw [hB_eq, hA_eq]
    have hVmV₂ : Vmᵀ * V₂ = Matrix.of fun (a : Fin n) (b : Fin (n - k)) ↦
        if (a : ℕ) = k + (b : ℕ) then (1 : ℝ) else 0 := by
      ext a b
      simpa [V₂, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff] using
        congr_fun (congr_fun hVl a) ⟨k + b.1, by have := b.isLt; omega⟩
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Umᵀ Um, hUl, Matrix.one_mul, hVmV₂]
    congr 1
    ext i j
    rw [Matrix.diagonal_mul]
    simp only [Matrix.mul_apply, Matrix.OrderedSVD.rectDiag_apply, Matrix.of_apply, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single ⟨k + j.1, by have := j.isLt; omega⟩,
      Finset.sum_eq_single ⟨k + j.1, by have := j.isLt; omega⟩]
    · by_cases hij : (i : ℕ) = k + (j : ℕ)
      · have hcond : k ≤ k + (j : ℕ) ∧ k + (j : ℕ) < min m n :=
          ⟨by omega, Nat.lt_min.mpr ⟨hij ▸ i.isLt, by have := j.isLt; omega⟩⟩
        simp only [hij, ↓reduceDIte, ↓reduceIte, σ]
        split_ifs
        ring
      · simp [hij]
    · intro a _ ha
      have hne : (a : ℕ) ≠ k + (j : ℕ) := fun h ↦ ha (Fin.ext h)
      simp only [hne, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      have hne : (a : ℕ) ≠ k + (j : ℕ) := fun h ↦ ha (Fin.ext h)
      simp only [hne, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ _) h
  let M₂ := (Um * D₂ * Umᵀ) * (A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv) * D₁_inv
  have hmain := rangeFinder_bound_of_approx A (B * Ω) ((V₁ᵀ * Ω).pinv * D₁_inv * V₁ᵀ) V₁ V₂
    (A * V₂) M₂ hV₁ hV₂ hV₁₂ (by
      have hA_split : A = A * V₁ * V₁ᵀ + A * V₂ * V₂ᵀ := by
        calc A = A * (V₁ * V₁ᵀ + V₂ * V₂ᵀ) := by rw [hVsum, Matrix.mul_one]
          _ = A * V₁ * V₁ᵀ + A * V₂ * V₂ᵀ := by
            rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
      have hBO : B * Ω = A * V₁ * D₁ * (V₁ᵀ * Ω) + Um * D₂ * Umᵀ * (A * V₂) * (V₂ᵀ * Ω) := by
        calc B * Ω = B * (V₁ * V₁ᵀ + V₂ * V₂ᵀ) * Ω := by rw [hVsum, Matrix.mul_one]
          _ = (B * V₁) * (V₁ᵀ * Ω) + (B * V₂) * (V₂ᵀ * Ω) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          _ = A * V₁ * D₁ * (V₁ᵀ * Ω) + Um * D₂ * Umᵀ * (A * V₂) * (V₂ᵀ * Ω) := by
            rw [hBV₁, hBV₂]
      have hZ : (B * Ω) * ((V₁ᵀ * Ω).pinv * D₁_inv * V₁ᵀ) = A * V₁ * V₁ᵀ + M₂ * V₁ᵀ := by
        rw [hBO, Matrix.add_mul]
        congr 1
        · calc A * V₁ * D₁ * (V₁ᵀ * Ω) * ((V₁ᵀ * Ω).pinv * D₁_inv * V₁ᵀ)
              = A * V₁ * (D₁ * (((V₁ᵀ * Ω) * (V₁ᵀ * Ω).pinv) * (D₁_inv * V₁ᵀ))) := by
                  simp only [Matrix.mul_assoc]
            _ = A * V₁ * ((D₁ * D₁_inv) * V₁ᵀ) := by
                  rw [hΩ₁, Matrix.one_mul]; simp only [Matrix.mul_assoc]
            _ = A * V₁ * V₁ᵀ := by rw [hD₁_mul, Matrix.one_mul]
        · simp only [M₂, Matrix.mul_assoc]
      rw [hZ]
      nth_rw 1 [hA_split]
      abel)
  have hD₂_e (i : Fin m) :
      |if h : k ≤ i.1 ∧ i.1 < min m n then σ ⟨i.1, h.2⟩ ^ (2 * q) else 0| ≤
        σ ⟨k, hkmin⟩ ^ (2 * q) := by
    by_cases h : k ≤ i.1 ∧ i.1 < min m n
    · simp only [h, and_self, ↓reduceDIte]
      rw [abs_of_nonneg (pow_nonneg (Matrix.OrderedSVD.singVal_nonneg A _) _)]
      exact pow_le_pow_left₀ (Matrix.OrderedSVD.singVal_nonneg A _)
        (Matrix.OrderedSVD.singVal_antitone A (Fin.mk_le_mk.mpr h.1)) _
    · simp only [h, ↓reduceDIte, abs_zero]
      exact pow_nonneg (Matrix.OrderedSVD.singVal_nonneg A _) _
  have hD₁_e (j : Fin k) :
      |(σ ⟨j.1, lt_trans j.isLt hkmin⟩ ^ (2 * q))⁻¹| ≤
        (σ ⟨k - 1, Nat.lt_trans (Nat.sub_lt hk1 Nat.one_pos) hkmin⟩ ^ (2 * q))⁻¹ := by
    have hge : σ ⟨k - 1, Nat.lt_trans (Nat.sub_lt hk1 Nat.one_pos) hkmin⟩ ≤
        σ ⟨j.1, lt_trans j.isLt hkmin⟩ :=
      Matrix.OrderedSVD.singVal_antitone A (Fin.mk_le_mk.mpr (by have := j.isLt; omega))
    rw [abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (Matrix.OrderedSVD.singVal_nonneg A _) _))]
    exact inv_anti₀ (pow_pos hσk _) (pow_le_pow_left₀ hσk.le hge _)
  have hdiag_norm : ∀ {r : ℕ} (f : Fin r → ℝ) (c : ℝ), 0 ≤ c → (∀ i, |f i| ≤ c) →
      Matrix.OrderedSVD.spectralOpNorm (Matrix.diagonal f) ≤ c := by
    intro r f c hc hf
    rw [Matrix.OrderedSVD.spectralOpNorm_eq_opNorm_toEuclideanLin]
    refine ContinuousLinearMap.opNorm_le_bound _ hc fun x ↦ ?_
    have hsq : ‖(Matrix.toEuclideanLin (Matrix.diagonal f)).toContinuousLinearMap x‖ ^ 2 ≤
        (c * ‖x‖) ^ 2 := by
      change ‖Matrix.toEuclideanLin (Matrix.diagonal f) x‖ ^ 2 ≤ (c * ‖x‖) ^ 2
      rw [norm_toEuclideanLin_sq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Real.norm_eq_abs, sq_abs,
        dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hfi : f i * f i ≤ c ^ 2 := by
        rw [← sq, ← sq_abs (f i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hf i) 2
      rw [show x.ofLp i * (f i * f i * x.ofLp i) = (f i * f i) * x.ofLp i ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right hfi (sq_nonneg _)
    exact (abs_le_of_sq_le_sq' (by nlinarith [mul_nonneg hc (norm_nonneg x)])
      (mul_nonneg hc (norm_nonneg x))).2
  refine ⟨hmain.1.trans (add_le_add le_rfl ?_), hmain.2.trans (add_le_add le_rfl ?_)⟩
  · let X := Umᵀ * (A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv)
    have hUmT : Umᵀᵀ * Umᵀ = 1 := by rw [Matrix.transpose_transpose]; exact hUr
    rw [show ‖M₂‖ ^ 2 = ‖D₂ * X * D₁_inv‖ ^ 2 by
          rw [show M₂ = Um * (D₂ * X * D₁_inv) by simp only [M₂, X, Matrix.mul_assoc],
            frobenius_norm_sq_mul_left_of_orthonormal hUl],
      ← frobenius_norm_sq_mul_left_of_orthonormal hUmT (A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv),
      frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hprod : |(D₂ * X * D₁_inv) i j| ≤ ρ ^ (2 * q) * |X i j| := by
      simp only [D₂, D₁_inv, Matrix.diagonal_mul, Matrix.mul_diagonal, abs_mul]
      have h1 := mul_le_mul (hD₂_e i) (hD₁_e j) (abs_nonneg _)
        (pow_nonneg (Matrix.OrderedSVD.singVal_nonneg A _) _)
      rw [show σ ⟨k, hkmin⟩ ^ (2 * q) *
          (σ ⟨k - 1, Nat.lt_trans (Nat.sub_lt hk1 Nat.one_pos) hkmin⟩ ^ (2 * q))⁻¹ =
            ρ ^ (2 * q) by
        simp only [ρ, σ, div_eq_mul_inv, mul_pow, inv_pow]] at h1
      calc _ = (|if h : k ≤ i.1 ∧ i.1 < min m n then σ ⟨i.1, h.2⟩ ^ (2 * q) else 0| *
            |(σ ⟨j.1, lt_trans j.isLt hkmin⟩ ^ (2 * q))⁻¹|) * |X i j| := by ring
        _ ≤ ρ ^ (2 * q) * |X i j| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    calc (D₂ * X * D₁_inv) i j ^ 2 = |(D₂ * X * D₁_inv) i j| ^ 2 := (sq_abs _).symm
      _ ≤ (ρ ^ (2 * q) * |X i j|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hprod 2
      _ = ρ ^ (4 * q) * X i j ^ 2 := by
          rw [mul_pow, sq_abs, ← pow_mul, show 2 * q * 2 = 4 * q by ring]
  · have hUD₂ : Matrix.OrderedSVD.spectralOpNorm (Um * D₂ * Umᵀ) =
        Matrix.OrderedSVD.spectralOpNorm D₂ := by
      have h := Matrix.OrderedSVD.spectralOpNorm_unitary_mul_mul_unitary D₂ U (U⁻¹)
      have hUi : ((U⁻¹ : Matrix.unitaryGroup (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) = Umᵀ := by
        simp [Um, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      rwa [hUi] at h
    have hM₂_sp : Matrix.OrderedSVD.spectralOpNorm M₂ ≤
        ρ ^ (2 * q) * Matrix.OrderedSVD.spectralOpNorm (A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv) := by
      calc Matrix.OrderedSVD.spectralOpNorm M₂
          ≤ (Matrix.OrderedSVD.spectralOpNorm (Um * D₂ * Umᵀ) *
              Matrix.OrderedSVD.spectralOpNorm (A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv)) *
              Matrix.OrderedSVD.spectralOpNorm D₁_inv :=
            (Matrix.OrderedSVD.spectralOpNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
              (Matrix.OrderedSVD.spectralOpNorm_mul_le _ _)
              (Matrix.OrderedSVD.spectralOpNorm_nonneg _))
        _ ≤ (σ ⟨k, hkmin⟩ ^ (2 * q) *
              Matrix.OrderedSVD.spectralOpNorm (A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv)) *
              (σ ⟨k - 1, Nat.lt_trans (Nat.sub_lt hk1 Nat.one_pos) hkmin⟩ ^ (2 * q))⁻¹ := by
            rw [hUD₂]
            exact mul_le_mul (mul_le_mul_of_nonneg_right
              (hdiag_norm _ _ (pow_nonneg (Matrix.OrderedSVD.singVal_nonneg A _) _) hD₂_e)
              (Matrix.OrderedSVD.spectralOpNorm_nonneg _))
              (hdiag_norm _ _ (inv_nonneg.mpr (pow_nonneg hσk.le _)) hD₁_e)
              (Matrix.OrderedSVD.spectralOpNorm_nonneg _)
              (mul_nonneg (pow_nonneg (Matrix.OrderedSVD.singVal_nonneg A _) _)
                (Matrix.OrderedSVD.spectralOpNorm_nonneg _))
        _ = ρ ^ (2 * q) *
              Matrix.OrderedSVD.spectralOpNorm (A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv) := by
            simp only [ρ, σ, div_eq_mul_inv, mul_pow, inv_pow]; ring
    have hsq2 := pow_le_pow_left₀ (Matrix.OrderedSVD.spectralOpNorm_nonneg M₂) hM₂_sp 2
    rwa [mul_pow, ← pow_mul, show 2 * q * 2 = 4 * q by ring] at hsq2

private lemma le_add_of_sq_le_sq_add_sq {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a ^ 2 ≤ b ^ 2 + c ^ 2) : a ≤ b + c := by
  have hsq : a ^ 2 ≤ (b + c) ^ 2 := by nlinarith [mul_nonneg hb hc]
  exact (abs_le_of_sq_le_sq' (by nlinarith) (add_nonneg hb hc)).2

/-- **Power-iteration singular-value gap amplification (squared and non-squared forms)**:
for `B = (A * Aᵀ) ^ q * A` and SVD `A = U * rectDiag m n (singVal A) * Vᴴ` split at rank
`1 ≤ k < min m n` with `0 < singVal A ⟨k - 1, _⟩` and `(V₁ᵀ * Ω) * (V₁ᵀ * Ω).pinv = 1`, setting
`ρ = singVal A ⟨k, hkmin⟩ / singVal A ⟨k - 1, _⟩`, the oblique perturbation decays as `ρ ^ (4 * q)`
in squared Frobenius and spectral errors and as `ρ ^ (2 * q)` in the unsquared norms. -/
theorem powerIteration_randomizedSVD_spectralDecay {m n k l : ℕ} (q : ℕ) (hk1 : 1 ≤ k)
    (hkmin : k < min m n) (A : Matrix (Fin m) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin l) ℝ)
    (U : Matrix.unitaryGroup (Fin m) ℝ) (V : Matrix.unitaryGroup (Fin n) ℝ)
    (hSVD : A = (U : Matrix (Fin m) (Fin m) ℝ) *
      Matrix.OrderedSVD.rectDiag m n (Matrix.OrderedSVD.singVal A) *
      (V : Matrix (Fin n) (Fin n) ℝ)ᴴ)
    (hσk : 0 < Matrix.OrderedSVD.singVal A ⟨k - 1, Nat.lt_trans (Nat.sub_lt hk1 Nat.one_pos) hkmin⟩)
    (hΩ₁ : ((Matrix.of fun (i : Fin n) (j : Fin k) ↦
        (V : Matrix (Fin n) (Fin n) ℝ) i ⟨j.1, lt_trans j.isLt (Nat.lt_min.mp hkmin).2⟩)ᵀ * Ω) *
      ((Matrix.of fun (i : Fin n) (j : Fin k) ↦
        (V : Matrix (Fin n) (Fin n) ℝ) i ⟨j.1, lt_trans j.isLt (Nat.lt_min.mp hkmin).2⟩)ᵀ *
          Ω).pinv = 1) :
    let V₁ : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦
      (V : Matrix (Fin n) (Fin n) ℝ) i ⟨j.1, lt_trans j.isLt (Nat.lt_min.mp hkmin).2⟩
    let V₂ : Matrix (Fin n) (Fin (n - k)) ℝ := Matrix.of fun i j ↦
      (V : Matrix (Fin n) (Fin n) ℝ) i ⟨k + j.1, by have := j.isLt; omega⟩
    let B : Matrix (Fin m) (Fin n) ℝ := (A * Aᵀ) ^ q * A
    let ρ : ℝ := Matrix.OrderedSVD.singVal A ⟨k, hkmin⟩ /
      Matrix.OrderedSVD.singVal A ⟨k - 1, Nat.lt_trans (Nat.sub_lt hk1 Nat.one_pos) hkmin⟩
    ‖(1 - (B * Ω) * (B * Ω).pinv) * A‖ ^ 2 ≤
      (∑ j : Fin (min m n), if k ≤ j.1 then Matrix.OrderedSVD.singVal A j ^ 2 else 0) +
        ρ ^ (4 * q) * ‖A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv‖ ^ 2 ∧
    Matrix.OrderedSVD.spectralOpNorm ((1 - (B * Ω) * (B * Ω).pinv) * A) ^ 2 ≤
      Matrix.OrderedSVD.singVal A ⟨k, hkmin⟩ ^ 2 +
        ρ ^ (4 * q) *
          Matrix.OrderedSVD.spectralOpNorm (A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv) ^ 2 ∧
    ‖(1 - (B * Ω) * (B * Ω).pinv) * A‖ ≤
      √(∑ j : Fin (min m n), if k ≤ j.1 then Matrix.OrderedSVD.singVal A j ^ 2 else 0) +
        ρ ^ (2 * q) * ‖A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv‖ ∧
    Matrix.OrderedSVD.spectralOpNorm ((1 - (B * Ω) * (B * Ω).pinv) * A) ≤
      Matrix.OrderedSVD.singVal A ⟨k, hkmin⟩ +
        ρ ^ (2 * q) * Matrix.OrderedSVD.spectralOpNorm (A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv) := by
  intro V₁ V₂ B ρ
  obtain ⟨hF_raw, hS_raw⟩ :=
    powerIteration_rangeFinder_projector_bound q hk1 hkmin A Ω U V hSVD hσk hΩ₁
  have htailF := frobenius_norm_sq_svd_tail (k := k) A U V hSVD
  have htailS := spectralOpNorm_svd_tail_le hkmin A U V hSVD
  have hF_sq : ‖(1 - (B * Ω) * (B * Ω).pinv) * A‖ ^ 2 ≤
      (∑ j : Fin (min m n), if k ≤ j.1 then Matrix.OrderedSVD.singVal A j ^ 2 else 0) +
        ρ ^ (4 * q) * ‖A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv‖ ^ 2 := by
    simpa only [htailF] using hF_raw
  have hS_sq : Matrix.OrderedSVD.spectralOpNorm ((1 - (B * Ω) * (B * Ω).pinv) * A) ^ 2 ≤
      Matrix.OrderedSVD.singVal A ⟨k, hkmin⟩ ^ 2 +
        ρ ^ (4 * q) *
          Matrix.OrderedSVD.spectralOpNorm (A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv) ^ 2 := by
    have hsp_sq : Matrix.OrderedSVD.spectralOpNorm (A * V₂) ^ 2 ≤
        Matrix.OrderedSVD.singVal A ⟨k, hkmin⟩ ^ 2 :=
      pow_le_pow_left₀ (Matrix.OrderedSVD.spectralOpNorm_nonneg _) htailS 2
    exact hS_raw.trans (add_le_add hsp_sq le_rfl)
  have hρ_nn : 0 ≤ ρ :=
    div_nonneg (Matrix.OrderedSVD.singVal_nonneg A _) hσk.le
  have htail_nn : 0 ≤ ∑ j : Fin (min m n),
      if k ≤ j.1 then Matrix.OrderedSVD.singVal A j ^ 2 else 0 :=
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl]
  have hF_lin : ‖(1 - (B * Ω) * (B * Ω).pinv) * A‖ ≤
      √(∑ j : Fin (min m n), if k ≤ j.1 then Matrix.OrderedSVD.singVal A j ^ 2 else 0) +
        ρ ^ (2 * q) * ‖A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv‖ := by
    refine le_add_of_sq_le_sq_add_sq (Real.sqrt_nonneg _)
      (mul_nonneg (pow_nonneg hρ_nn _) (norm_nonneg _)) ?_
    rw [Real.sq_sqrt htail_nn, mul_pow, ← pow_mul, show 2 * q * 2 = 4 * q by ring]
    exact hF_sq
  have hS_lin : Matrix.OrderedSVD.spectralOpNorm ((1 - (B * Ω) * (B * Ω).pinv) * A) ≤
      Matrix.OrderedSVD.singVal A ⟨k, hkmin⟩ +
        ρ ^ (2 * q) * Matrix.OrderedSVD.spectralOpNorm (A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv) := by
    refine le_add_of_sq_le_sq_add_sq
      (Matrix.OrderedSVD.singVal_nonneg A _)
      (mul_nonneg (pow_nonneg hρ_nn _) (Matrix.OrderedSVD.spectralOpNorm_nonneg _)) ?_
    rw [mul_pow, ← pow_mul, show 2 * q * 2 = 4 * q by ring]
    exact hS_sq
  exact ⟨hF_sq, hS_sq, hF_lin, hS_lin⟩

end PowerIteration


end NumericalAnalysis.SchwarzFilterSketch
