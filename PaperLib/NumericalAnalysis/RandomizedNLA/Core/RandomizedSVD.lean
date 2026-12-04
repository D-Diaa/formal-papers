module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
public import PaperLib.NumericalAnalysis.RandomizedNLA.Core.HutchinsonTrace
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Probability.Distributions.ChiSquared.Basic
import PaperLib.Probability.RandomMatrix.GaussianSubspace
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Halko–Martinsson–Tropp Randomized SVD and Range-Finder Error Bounds

This module establishes the deterministic and probabilistic foundations of randomized singular
value decomposition (Halko–Martinsson–Tropp) under standard Lean axioms, built on Mathlib's
canonical Frobenius matrix norm (`Matrix.Norms.Frobenius`) and `Matrix.rangeProjector` /
`Matrix.complRangeProjector`:

1. **Projector Contraction Bounds**: Frobenius and spectral-norm contractions for symmetric
   idempotent projectors and `Matrix.complRangeProjector`.
2. **Deterministic Range-Finder and Power Iteration**: structural error inequalities
   (`deterministic_rangeFinder_projector_bound`) and power-iteration singular-value gap
   amplification (`powerIteration_rangeFinder_projector_bound`).
3. **Expected Gaussian Randomized-SVD Error**: inverse chi-squared moments, bilateral Gaussian
   Frobenius expectations, Gaussian pseudoinverse moments, and the expected Frobenius error bound
   (`halkoMartinssonTropp_expected_frobenius_error`).
-/

public section

namespace NumericalAnalysis.RandomizedNLA

open Matrix Matrix.OrderedSVD MeasureTheory ProbabilityTheory TauCeti.Probability Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Matrix.Norms.Frobenius

private lemma unitary_transpose_mul {n : ℕ} (U : unitaryGroup (Fin n) ℝ) :
    (U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (U : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using U.prop.1

private lemma unitary_mul_transpose {n : ℕ} (U : unitaryGroup (Fin n) ℝ) :
    (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
  simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using U.prop.2

private lemma real_isHermitian_spectral {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hH : A.IsHermitian) :
    let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ A = U * diagonal hH.eigenvalues * Uᵀ := by
  refine ⟨unitary_transpose_mul _, unitary_mul_transpose _, ?_⟩
  have h := hH.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h
  simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h

/-! ## Section 1: Projector Contraction Bounds -/

private lemma one_sub_idempotent {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ} (hP : P * P = P) :
    (1 - P) * (1 - P) = 1 - P := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hP]; abel

private lemma norm_toEuclideanLin_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin A x‖ ^ 2 = x.ofLp ⬝ᵥ ((Aᵀ * A) *ᵥ x.ofLp) := by
  have h1 : ‖Matrix.toEuclideanLin A x‖ ^ 2 = ⟪x, Matrix.toEuclideanLin (Aᵀ * A) x⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial]
    congr 1; simp [Matrix.toEuclideanLin]
  rw [h1, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl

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

/-- The complementary range projector `Y.complRangeProjector = I - Y Y⁺` contracts the squared
Frobenius norm. -/
theorem frobenius_norm_sq_complRangeProjector_mul_le {m l n : ℕ}
    (Y : Matrix (Fin m) (Fin l) ℝ) (W : Matrix (Fin m) (Fin n) ℝ) :
    ‖Y.complRangeProjector * W‖ ^ 2 ≤ ‖W‖ ^ 2 :=
  frobenius_norm_sq_proj_mul_le
    (Matrix.isSymm_complRangeProjector Y) (Matrix.complRangeProjector_mul_self Y) W

/-- The complementary range projector `Y.complRangeProjector = I - Y Y⁺` contracts
`spectralOpNorm`. -/
theorem spectralOpNorm_complRangeProjector_mul_le {m l n : ℕ}
    (Y : Matrix (Fin m) (Fin l) ℝ) (W : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.OrderedSVD.spectralOpNorm (Y.complRangeProjector * W) ≤
      Matrix.OrderedSVD.spectralOpNorm W :=
  spectralOpNorm_proj_mul_le
    (Matrix.isSymm_complRangeProjector Y) (Matrix.complRangeProjector_mul_self Y) W

/-! ## Section 2: Halko–Martinsson–Tropp Deterministic Range-Finder and Power Iteration -/

private lemma rangeFinder_bound_of_approx {m n k r l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin l) ℝ) (G : Matrix (Fin l) (Fin n) ℝ)
    (V₁ : Matrix (Fin n) (Fin k) ℝ) (V₂ : Matrix (Fin n) (Fin r) ℝ)
    (M₁ : Matrix (Fin m) (Fin r) ℝ) (M₂ : Matrix (Fin m) (Fin k) ℝ)
    (hV₁ : V₁ᵀ * V₁ = 1) (hV₂ : V₂ᵀ * V₂ = 1) (hV₁₂ : V₁ᵀ * V₂ = 0)
    (hdiff : A - Y * G = M₁ * V₂ᵀ - M₂ * V₁ᵀ) :
    ‖Y.complRangeProjector * A‖ ^ 2 ≤ ‖M₁‖ ^ 2 + ‖M₂‖ ^ 2 ∧
    Matrix.OrderedSVD.spectralOpNorm (Y.complRangeProjector * A) ^ 2 ≤
      Matrix.OrderedSVD.spectralOpNorm M₁ ^ 2 + Matrix.OrderedSVD.spectralOpNorm M₂ ^ 2 := by
  let W := A - Y * G
  have hproj : Y.complRangeProjector * A = Y.complRangeProjector * W := by
    rw [show W = A - Y * G by rfl, Matrix.mul_sub, ← Matrix.mul_assoc,
      Matrix.complRangeProjector_mul_eq_zero, Matrix.zero_mul, sub_zero]
  have hV₂₁ : V₂ᵀ * V₁ = 0 := by simpa [Matrix.transpose_mul] using congr_arg Matrix.transpose hV₁₂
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
  · calc ‖Y.complRangeProjector * A‖ ^ 2 = ‖Y.complRangeProjector * W‖ ^ 2 := by rw [hproj]
      _ ≤ ‖W‖ ^ 2 := frobenius_norm_sq_complRangeProjector_mul_le Y W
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
          (Matrix.OrderedSVD.spectralOpNorm M₁ ^ 2 + Matrix.OrderedSVD.spectralOpNorm M₂ ^ 2) *
            ‖x‖ ^ 2 := by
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
    rw [Real.sq_sqrt (by positivity)] at hWsp; rw [hproj]
    exact (pow_le_pow_left₀ (Matrix.OrderedSVD.spectralOpNorm_nonneg _)
      (spectralOpNorm_complRangeProjector_mul_le Y W) 2).trans hWsp

/-- **Halko–Martinsson–Tropp deterministic range-finder error bound (Theorem 9.1)**. -/
theorem deterministic_rangeFinder_projector_bound {m n k r l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin l) ℝ)
    (V₁ : Matrix (Fin n) (Fin k) ℝ) (V₂ : Matrix (Fin n) (Fin r) ℝ)
    (hV₁ : V₁ᵀ * V₁ = 1) (hV₂ : V₂ᵀ * V₂ = 1) (hV₁₂ : V₁ᵀ * V₂ = 0)
    (hVsum : V₁ * V₁ᵀ + V₂ * V₂ᵀ = 1) (hΩ₁ : (V₁ᵀ * Ω) * (V₁ᵀ * Ω).pinv = 1) :
    ‖(A * Ω).complRangeProjector * A‖ ^ 2 ≤
      ‖A * V₂‖ ^ 2 + ‖A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv‖ ^ 2 ∧
    Matrix.OrderedSVD.spectralOpNorm ((A * Ω).complRangeProjector * A) ^ 2 ≤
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
  rw [hZ]; nth_rw 1 [hA]; abel

private lemma unitary_split_ortho {n k : ℕ} (hkn : k ≤ n) (V : Matrix.unitaryGroup (Fin n) ℝ) :
    let V₁ : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦
      (V : Matrix (Fin n) (Fin n) ℝ) i ⟨j.1, lt_of_lt_of_le j.isLt hkn⟩
    let V₂ : Matrix (Fin n) (Fin (n - k)) ℝ := Matrix.of fun i j ↦
      (V : Matrix (Fin n) (Fin n) ℝ) i ⟨k + j.1, by have := j.isLt; omega⟩
    V₁ᵀ * V₁ = 1 ∧ V₂ᵀ * V₂ = 1 ∧ V₁ᵀ * V₂ = 0 ∧ V₁ * V₁ᵀ + V₂ * V₂ᵀ = 1 := by
  intro V₁ V₂
  have hVl := unitary_transpose_mul V; have hVr := unitary_mul_transpose V
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; simpa [V₁, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff]
      using congr_fun (congr_fun hVl ⟨i.1, lt_of_lt_of_le i.isLt hkn⟩)
        ⟨j.1, lt_of_lt_of_le j.isLt hkn⟩
  · ext i j; simpa [V₂, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff]
      using congr_fun (congr_fun hVl ⟨k + i.1, by have := i.isLt; omega⟩)
        ⟨k + j.1, by have := j.isLt; omega⟩
  · ext i j
    have hne : (⟨i.1, lt_of_lt_of_le i.isLt hkn⟩ : Fin n) ≠ ⟨k + j.1, by have := j.isLt; omega⟩ :=
      fun h ↦ by have := Fin.mk.inj h; omega
    simpa [V₁, V₂, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hne] using
      congr_fun (congr_fun hVl ⟨i.1, lt_of_lt_of_le i.isLt hkn⟩) ⟨k + j.1, by have := j.isLt; omega⟩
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
    ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.OrderedSVD.rectDiag_apply,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; by_cases hi : (i : ℕ) < n
      · have him : (i : ℕ) < min m n := Nat.lt_min.mpr ⟨i.isLt, hi⟩
        simp only [↓reduceIte, him, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨i.1, hi⟩]
        · simp [sq]
        · intro a _ ha
          simp only [show (i : ℕ) ≠ (a : ℕ) from fun h ↦ ha (Fin.ext h.symm), ↓reduceDIte, mul_zero]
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
  rw [hgram]; induction q with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Matrix.mul_assoc, ih]; ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.OrderedSVD.rectDiag_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    by_cases hij : (i : ℕ) = (j : ℕ)
    · have hjm : (j : ℕ) < min m n := Nat.lt_min.mpr ⟨hij ▸ i.isLt, j.isLt⟩
      simp only [hij, hjm, ↓reduceDIte]; ring
    · simp [hij]

/-- **Power-iteration singular-value gap amplification**: for `B = (A Aᵀ)^q A` and SVD
`A = U Σ Vᵀ` split at rank `1 ≤ k < min m n` with 0-indexed singular value `σ_{k - 1} > 0`, the
oblique perturbation in both Frobenius and spectral error is attenuated by
`(σ_k / σ_{k - 1})^{4q}`. -/
theorem powerIteration_rangeFinder_projector_bound {m n k l : ℕ} (q : ℕ) (hk1 : 1 ≤ k)
    (hkmin : k < min m n) (A : Matrix (Fin m) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin l) ℝ)
    (U : Matrix.unitaryGroup (Fin m) ℝ) (V : Matrix.unitaryGroup (Fin n) ℝ)
    (hSVD : A = (U : Matrix (Fin m) (Fin m) ℝ) *
      Matrix.OrderedSVD.rectDiag m n (Matrix.OrderedSVD.singVal A) *
      (V : Matrix (Fin n) (Fin n) ℝ)ᴴ)
    (hσk : 0 < Matrix.OrderedSVD.singVal A ⟨k - 1, by omega⟩)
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
      Matrix.OrderedSVD.singVal A ⟨k - 1, by omega⟩
    ‖(B * Ω).complRangeProjector * A‖ ^ 2 ≤
      ‖A * V₂‖ ^ 2 +
        ρ ^ (4 * q) * ‖A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv‖ ^ 2 ∧
    Matrix.OrderedSVD.spectralOpNorm ((B * Ω).complRangeProjector * A) ^ 2 ≤
      Matrix.OrderedSVD.spectralOpNorm (A * V₂) ^ 2 +
        ρ ^ (4 * q) *
          Matrix.OrderedSVD.spectralOpNorm (A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv) ^ 2 := by
  intro V₁ V₂ B ρ
  have hkn : k ≤ n := le_of_lt (Nat.lt_min.mp hkmin).2
  let Um : Matrix (Fin m) (Fin m) ℝ := U; let Vm : Matrix (Fin n) (Fin n) ℝ := V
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
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vmᵀ Vm, hVl, Matrix.one_mul]
    have hpow_c : ∀ r : ℕ, (A * Aᵀ) ^ r =
        Um * (Matrix.OrderedSVD.rectDiag m n σ *
          (Matrix.OrderedSVD.rectDiag m n σ)ᵀ) ^ r * Umᵀ := by
      intro r; induction r with
      | zero => simp [hUr]
      | succ r ih =>
        rw [pow_succ, ih, hAAT, pow_succ]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Umᵀ Um, hUl, Matrix.one_mul]
    rw [show B = (A * Aᵀ) ^ q * A from rfl, hpow_c q, hA_eq]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Umᵀ Um, hUl, Matrix.one_mul, ← Matrix.mul_assoc (_ ^ q),
      power_rectDiag_mul]
  let D₁ : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.diagonal fun i ↦ σ ⟨i.1, lt_trans i.isLt hkmin⟩ ^ (2 * q)
  let D₁_inv : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.diagonal fun i ↦ (σ ⟨i.1, lt_trans i.isLt hkmin⟩ ^ (2 * q))⁻¹
  let D₂ : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun i : Fin m ↦
    if h : k ≤ i.1 ∧ i.1 < min m n then σ ⟨i.1, h.2⟩ ^ (2 * q) else 0
  have hD₁_mul : D₁ * D₁_inv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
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
      ext a b; simpa [V₁, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff]
        using congr_fun (congr_fun hVl a) ⟨b.1, lt_of_lt_of_le b.isLt hkn⟩
    simp only [Matrix.mul_assoc, hVmV₁]; congr 1; ext i j
    rw [← Matrix.mul_assoc (Matrix.OrderedSVD.rectDiag m n _), Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Matrix.OrderedSVD.rectDiag_apply, Matrix.of_apply, mul_ite,
      mul_one,
      mul_zero]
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
      ext a b; simpa [V₂, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff]
        using congr_fun (congr_fun hVl a) ⟨k + b.1, by have := b.isLt; omega⟩
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Umᵀ Um, hUl, Matrix.one_mul, hVmV₂]
    congr 1; ext i j; rw [Matrix.diagonal_mul]
    simp only [Matrix.mul_apply, Matrix.OrderedSVD.rectDiag_apply, Matrix.of_apply, mul_ite,
      mul_one,
      mul_zero]
    rw [Finset.sum_eq_single ⟨k + j.1, by have := j.isLt; omega⟩,
      Finset.sum_eq_single ⟨k + j.1, by have := j.isLt; omega⟩]
    · by_cases hij : (i : ℕ) = k + (j : ℕ)
      · have hcond : k ≤ k + (j : ℕ) ∧ k + (j : ℕ) < min m n :=
          ⟨by omega, Nat.lt_min.mpr ⟨hij ▸ i.isLt, by have := j.isLt; omega⟩⟩
        simp only [hij, ↓reduceDIte, ↓reduceIte, σ]; split_ifs; ring
      · simp [hij]
    · intro a _ ha; simp only [show (a : ℕ) ≠ k + (j : ℕ) from fun h ↦ ha (Fin.ext h), ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; simp only [show (a : ℕ) ≠ k + (j : ℕ) from fun h ↦ ha (Fin.ext h), ↓reduceIte]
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
        rw [hBO, Matrix.add_mul]; congr 1
        · calc A * V₁ * D₁ * (V₁ᵀ * Ω) * ((V₁ᵀ * Ω).pinv * D₁_inv * V₁ᵀ)
              = A * V₁ * (D₁ * (((V₁ᵀ * Ω) * (V₁ᵀ * Ω).pinv) * (D₁_inv * V₁ᵀ))) := by
                  simp only [Matrix.mul_assoc]
            _ = A * V₁ * ((D₁ * D₁_inv) * V₁ᵀ) := by
                  rw [hΩ₁, Matrix.one_mul]; simp only [Matrix.mul_assoc]
            _ = A * V₁ * V₁ᵀ := by rw [hD₁_mul, Matrix.one_mul]
        · simp only [M₂, Matrix.mul_assoc]
      rw [hZ]; nth_rw 1 [hA_split]; abel)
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
        (σ ⟨k - 1, lt_of_le_of_lt (Nat.sub_le k 1) hkmin⟩ ^ (2 * q))⁻¹ := by
    have hge : σ ⟨k - 1, lt_of_le_of_lt (Nat.sub_le k 1) hkmin⟩ ≤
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
        rw [← sq, ← sq_abs (f i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hf i) 2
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
    refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hprod : |(D₂ * X * D₁_inv) i j| ≤ ρ ^ (2 * q) * |X i j| := by
      simp only [D₂, D₁_inv, Matrix.diagonal_mul, Matrix.mul_diagonal, abs_mul]
      have h1 := mul_le_mul (hD₂_e i) (hD₁_e j) (abs_nonneg _)
        (pow_nonneg (Matrix.OrderedSVD.singVal_nonneg A _) _)
      rw [show σ ⟨k, hkmin⟩ ^ (2 * q) *
          (σ ⟨k - 1, by omega⟩ ^ (2 * q))⁻¹ = ρ ^ (2 * q) by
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
              (σ ⟨k - 1, lt_of_le_of_lt (Nat.sub_le k 1) hkmin⟩ ^ (2 * q))⁻¹ := by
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

/-! ## Section 5: Halko–Martinsson–Tropp Expected Frobenius Error (Theorem 10.5) -/

/-- Inverse first moment of a chi-squared distribution with `p + 1` degrees of freedom (`p ≥ 2`):
`𝔼[X⁻¹] = 1 / (p - 1)`. -/
theorem integral_inv_chiSquaredMeasure (p : ℕ) (hp : 2 ≤ p) :
    Integrable (fun x : ℝ ↦ x⁻¹) (TauCeti.Probability.chiSquaredMeasure ((p : ℝ) + 1)) ∧
      ∫ x : ℝ, x⁻¹ ∂TauCeti.Probability.chiSquaredMeasure ((p : ℝ) + 1) = 1 / ((p : ℝ) - 1) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
  have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by linarith
  have hq : -(((p : ℝ) + 1) / 2) < (-1 : ℝ) := by linarith
  rw [show (fun x : ℝ ↦ x⁻¹) =
    fun x : ℝ ↦ x ^ (-1 : ℝ) from funext fun x ↦ (Real.rpow_neg_one x).symm]
  refine ⟨(TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hp1 (-1)).mpr hq, ?_⟩
  rw [TauCeti.Probability.integral_rpow_chiSquaredMeasure hp1 hq]
  have hpos : (0 : ℝ) < ((p : ℝ) - 1) / 2 := by linarith
  have hG : Real.Gamma (((p : ℝ) + 1) / 2) =
    (((p : ℝ) - 1) / 2) * Real.Gamma (((p : ℝ) - 1) / 2) := by
    rw [show ((p : ℝ) + 1) / 2 = ((p : ℝ) - 1) / 2 + 1 by ring, Real.Gamma_add_one hpos.ne']
  have hGne : Real.Gamma (((p : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hpos).ne'
  rw [show ((p : ℝ) + 1) / 2 + -1 = ((p : ℝ) - 1) / 2 by ring, hG, Real.rpow_neg_one]
  have hpm : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hGne, hpm]

private lemma stdGaussianMatrix_entries_iid (r l : ℕ) :
    (∀ p : Fin r × Fin l, HasLaw (fun G : Matrix (Fin r) (Fin l) ℝ ↦ G p.1 p.2)
      (gaussianReal 0 1) (TauCeti.Probability.stdGaussianMatrix r l)) ∧
    iIndepFun (fun (p : Fin r × Fin l) (G : Matrix (Fin r) (Fin l) ℝ) ↦ G p.1 p.2)
      (TauCeti.Probability.stdGaussianMatrix r l) := by
  have hmp := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix r l
  have hlaw (p : Fin r × Fin l) :
      HasLaw (fun G : Matrix (Fin r) (Fin l) ℝ ↦ G p.1 p.2) (gaussianReal 0 1)
        (TauCeti.Probability.stdGaussianMatrix r l) := by
    refine ⟨((measurable_pi_apply p.2).comp (measurable_pi_apply p.1)).aemeasurable, ?_⟩
    rw [show (TauCeti.Probability.stdGaussianMatrix r l).map (fun G ↦ G p.1 p.2) =
        (Measure.pi fun _ : Fin r × Fin l ↦ gaussianReal 0 1).map (fun x ↦ x p) by
      rw [← hmp.map_eq, Measure.map_map (measurable_pi_apply p) hmp.measurable]; rfl,
      (MeasureTheory.measurePreserving_eval (fun _ : Fin r × Fin l ↦ gaussianReal 0 1) p).map_eq]
  refine ⟨hlaw, ?_⟩
  rw [iIndepFun_iff_map_fun_eq_pi_map fun p ↦ (hlaw p).aemeasurable,
    show (TauCeti.Probability.stdGaussianMatrix r l).map (fun G (p : Fin r × Fin l) ↦ G p.1 p.2) =
      Measure.pi fun _ : Fin r × Fin l ↦ gaussianReal 0 1 from hmp.map_eq]
  congr 1; funext p; exact (hlaw p).map_eq.symm

private lemma memLp_four_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) : MemLp Z 4 P := by
  have hgauss : MemLp (id : ℝ → ℝ) 4 (gaussianReal 0 1) := by
    simpa using memLp_id_gaussianReal (μ := 0) (v := 1) 4
  rw [← hZ.map_eq] at hgauss
  exact (memLp_map_measure_iff hgauss.aestronglyMeasurable hZ.aemeasurable).mp hgauss

private lemma integrable_mul_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 4 P) (hY : MemLp Y 4 P) :
    Integrable (fun ω ↦ X ω * Y ω) P :=
  (hX.mono_exponent (p := 2) (by norm_num)).integrable_mul (hY.mono_exponent (p := 2) (by norm_num))

private lemma integral_sq_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) : ∫ ω, Z ω ^ 2 ∂P = 1 := by
  rw [show ∫ ω, Z ω ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 by
    rw [← hZ.map_eq, integral_map hZ.aemeasurable (by fun_prop)]]
  have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
  have hm0 : ∫ x : ℝ, id x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
  rw [variance_eq_integral aemeasurable_id, hm0] at hv; simpa using hv

/-- Exact expected squared Frobenius norm of a bilateral standard Gaussian product:
`𝔼[‖S Ω₂ T‖_F²] = ‖S‖_F² ‖T‖_F²`. -/
theorem integral_frobenius_norm_sq_mul_stdGaussianMatrix_mul {m r l k : ℕ}
    (S : Matrix (Fin m) (Fin r) ℝ) (T : Matrix (Fin l) (Fin k) ℝ) :
    Integrable (fun G : Matrix (Fin r) (Fin l) ℝ ↦ ‖S * G * T‖ ^ 2)
      (TauCeti.Probability.stdGaussianMatrix r l) ∧
    ∫ G : Matrix (Fin r) (Fin l) ℝ, ‖S * G * T‖ ^ 2
      ∂TauCeti.Probability.stdGaussianMatrix r l = ‖S‖ ^ 2 * ‖T‖ ^ 2 := by
  let μ := TauCeti.Probability.stdGaussianMatrix r l
  obtain ⟨hlaw, hindep⟩ := stdGaussianMatrix_entries_iid r l
  have hmem (p : Fin r × Fin l) := memLp_four_gaussian (hlaw p)
  have hpi (p q : Fin r × Fin l) := integrable_mul_of_memLp_four (hmem p) (hmem q)
  have hpv (p q : Fin r × Fin l) :
      ∫ G : Matrix (Fin r) (Fin l) ℝ, G p.1 p.2 * G q.1 q.2 ∂μ = if p = q then 1 else 0 := by
    by_cases hpq : p = q
    · subst hpq; simp only [↓reduceIte, ← sq]; exact integral_sq_gaussian (hlaw p)
    · simp only [hpq, ↓reduceIte]
      rw [(hindep.indepFun hpq).integral_fun_mul_eq_mul_integral (hmem p).aestronglyMeasurable
        (hmem q).aestronglyMeasurable, (hlaw p).integral_eq, integral_id_gaussianReal, zero_mul]
  have hexp (G : Matrix (Fin r) (Fin l) ℝ) :
      ‖S * G * T‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin k, ∑ p : Fin r × Fin l, ∑ q : Fin r × Fin l,
        (S i p.1 * T p.2 j * (S i q.1 * T q.2 j)) * (G p.1 p.2 * G q.1 q.2) := by
    rw [frobenius_norm_sq_eq_sum_sq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hent : (S * G * T) i j = ∑ p : Fin r × Fin l, (S i p.1 * T p.2 j) * G p.1 p.2 := by
      rw [Fintype.sum_prod_type]; simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hent, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint_all : Integrable (fun G : Matrix (Fin r) (Fin l) ℝ ↦ ‖S * G * T‖ ^ 2) μ := by
    simp_rw [hexp]
    exact integrable_finsetSum Finset.univ fun _ _ ↦ integrable_finsetSum Finset.univ fun _ _ ↦
      integrable_finsetSum Finset.univ fun _ _ ↦ integrable_finsetSum Finset.univ fun _ _ ↦
        (hpi _ _).const_mul _
  refine ⟨hint_all, ?_⟩
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ fun _ _ ↦ integrable_finsetSum Finset.univ fun _ _ ↦
    integrable_finsetSum Finset.univ fun _ _ ↦ integrable_finsetSum Finset.univ fun _ _ ↦
      (hpi _ _).const_mul _]
  have houter (i : Fin m) :
      ∫ G, (∑ j : Fin k, ∑ p : Fin r × Fin l, ∑ q : Fin r × Fin l,
        (S i p.1 * T p.2 j * (S i q.1 * T q.2 j)) * (G p.1 p.2 * G q.1 q.2)) ∂μ =
      (∑ a : Fin r, S i a ^ 2) * ‖T‖ ^ 2 := by
    rw [integral_finsetSum Finset.univ fun _ _ ↦ integrable_finsetSum Finset.univ fun _ _ ↦
      integrable_finsetSum Finset.univ fun _ _ ↦ (hpi _ _).const_mul _]
    have hinner (j : Fin k) :
        ∫ G, (∑ p : Fin r × Fin l, ∑ q : Fin r × Fin l,
          (S i p.1 * T p.2 j * (S i q.1 * T q.2 j)) * (G p.1 p.2 * G q.1 q.2)) ∂μ =
        (∑ a : Fin r, S i a ^ 2) * (∑ b : Fin l, T b j ^ 2) := by
      rw [integral_finsetSum Finset.univ fun _ _ ↦ integrable_finsetSum Finset.univ fun _ _ ↦
        (hpi _ _).const_mul _]
      have hq (p : Fin r × Fin l) : ∫ G, (∑ q : Fin r × Fin l,
          (S i p.1 * T p.2 j * (S i q.1 * T q.2 j)) * (G p.1 p.2 * G q.1 q.2)) ∂μ =
          S i p.1 ^ 2 * T p.2 j ^ 2 := by
        rw [integral_finsetSum Finset.univ fun _ _ ↦ (hpi _ _).const_mul _]
        rw [Finset.sum_congr rfl fun q _ ↦ by rw [integral_const_mul, hpv]]
        rw [Finset.sum_eq_single p]
        · simp only [↓reduceIte, mul_one]; ring
        · intro q _ hq; simp [Ne.symm hq]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Finset.sum_congr rfl fun p _ ↦ hq p, Fintype.sum_prod_type, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun j _ ↦ hinner j, ← Finset.mul_sum, frobenius_norm_sq_eq_sum_sq]
    congr 1; exact Finset.sum_comm (f := fun j b ↦ T b j ^ 2)
  rw [Finset.sum_congr rfl fun i _ ↦ houter i, ← Finset.sum_mul, frobenius_norm_sq_eq_sum_sq S]

private lemma measurable_matrix_transpose {m n : ℕ} :
    Measurable (Matrix.transpose : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin n) (Fin m) ℝ) :=
  continuous_id.matrix_transpose.measurable

private lemma measurable_frobenius_norm_sq {m n : ℕ} :
    Measurable (fun A : Matrix (Fin m) (Fin n) ℝ ↦ ‖A‖ ^ 2) := by
  rw [show (fun A : Matrix (Fin m) (Fin n) ℝ ↦ ‖A‖ ^ 2) =
      fun A ↦ ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 from funext frobenius_norm_sq_eq_sum_sq]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    ((measurable_pi_apply j).comp (measurable_pi_apply i)).pow_const 2

private lemma measurable_matrix_sub {α : Type*} [MeasurableSpace α] {m n : ℕ}
    {f g : α → Matrix (Fin m) (Fin n) ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ f a - g a) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    (((measurable_pi_apply j).comp (measurable_pi_apply i)).comp hf).sub
      (((measurable_pi_apply j).comp (measurable_pi_apply i)).comp hg)

private lemma measurable_matrix_mul {α : Type*} [MeasurableSpace α] {m k n : ℕ}
    {f : α → Matrix (Fin m) (Fin k) ℝ} {g : α → Matrix (Fin k) (Fin n) ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun a ↦ f a * g a) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_; simp_rw [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun r _ ↦
    (((measurable_pi_apply r).comp (measurable_pi_apply i)).comp hf).mul
      (((measurable_pi_apply j).comp (measurable_pi_apply r)).comp hg)

private lemma measurable_matrix_inv {m : ℕ} :
    Measurable (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M⁻¹) := by
  rw [show (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M⁻¹) = fun M ↦ (M.det)⁻¹ • M.adjugate from
    funext fun M ↦ by rw [Matrix.inv_def, Ring.inverse_eq_inv']]
  exact (continuous_id.matrix_det.measurable.inv).smul continuous_id.matrix_adjugate.measurable

private lemma pinv_eq_of_isUnit_mul_transpose {k l : ℕ} {G : Matrix (Fin k) (Fin l) ℝ}
    (hG : IsUnit (G * Gᵀ)) : G.pinv = Gᵀ * (G * Gᵀ)⁻¹ := by
  have hinj : Function.Injective G.vecMul :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective G).mp
      (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hG)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.pinv_eq_of_vecMul_injective hinj

private lemma mul_pinv_eq_one_of_isUnit_mul_transpose {k l : ℕ} {G : Matrix (Fin k) (Fin l) ℝ}
    (hG : IsUnit (G * Gᵀ)) : G * G.pinv = 1 := by
  rw [pinv_eq_of_isUnit_mul_transpose hG, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG)]

private lemma ae_isUnit_mul_transpose_stdGaussianMatrix {k l : ℕ} (hkl : k ≤ l) :
    ∀ᵐ G : Matrix (Fin k) (Fin l) ℝ ∂TauCeti.Probability.stdGaussianMatrix k l,
      IsUnit (G * Gᵀ) := by
  let S : Set (Matrix (Fin l) (Fin k) ℝ) := {M | ¬ Function.Injective M.mulVec}
  have hS_eq : S = {M : Matrix (Fin l) (Fin k) ℝ | (Mᵀ * M).det = 0} := by
    ext M; change (¬ Function.Injective M.mulVec) ↔ (Mᵀ * M).det = 0
    have h1 : IsUnit (Mᵀ * M) ↔ Function.Injective M.mulVec := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective M
    rw [← h1, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    have hmul : Continuous (fun M : Matrix (Fin l) (Fin k) ℝ ↦ Mᵀ * M) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ by
        simp_rw [Matrix.mul_apply, Matrix.transpose_apply]; fun_prop
    exact (isClosed_eq hmul.matrix_det continuous_const).measurableSet
  have hpre : TauCeti.Probability.stdGaussianMatrix k l (Matrix.transpose ⁻¹' S) = 0 := by
    rw [← Measure.map_apply measurable_matrix_transpose hS_meas,
      TauCeti.Probability.map_transpose_stdGaussianMatrix,
      ProbabilityTheory.measure_not_injective_mulVec_stdGaussianMatrix_eq_zero hkl]
  rw [ae_iff]
  have hset : {G : Matrix (Fin k) (Fin l) ℝ | ¬ IsUnit (G * Gᵀ)} = Matrix.transpose ⁻¹' S := by
    ext G; change ¬ IsUnit (G * Gᵀ) ↔ Gᵀ ∈ S; rw [hS_eq]
    change ¬ IsUnit (G * Gᵀ) ↔ (Gᵀᵀ * Gᵀ).det = 0
    rw [Matrix.transpose_transpose, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  rwa [hset]

private lemma inv_gram_zero_zero_eq_inv_proj_sq {k' l : ℕ}
    (G : Matrix (Fin (1 + k')) (Fin l) ℝ) (hG : IsUnit (G * Gᵀ)) :
    ((G * Gᵀ)⁻¹) 0 0 =
      (‖G.submatrix (Fin.castAdd k') id *
        (1 - (G.submatrix (Fin.natAdd 1) id).pinv * G.submatrix (Fin.natAdd 1) id)‖ ^ 2)⁻¹ := by
  let g₀ : Matrix (Fin 1) (Fin l) ℝ := G.submatrix (Fin.castAdd k') id
  let G₁ : Matrix (Fin k') (Fin l) ℝ := G.submatrix (Fin.natAdd 1) id
  let P₁ : Matrix (Fin l) (Fin l) ℝ := G₁.pinv * G₁
  have hP₁s : P₁ᵀ = P₁ := by
    simpa [P₁, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_pinv_mul G₁
  have h1Ps : (1 - P₁)ᵀ = 1 - P₁ := by simp [hP₁s]
  have h1Pi : (1 - P₁) * (1 - P₁) = 1 - P₁ := one_sub_idempotent (by
    simp only [P₁, Matrix.mul_assoc]; rw [← Matrix.mul_assoc G₁, Matrix.mul_pinv_mul_self])
  have h1PG₁T : (1 - P₁) * G₁ᵀ = 0 := by
    have h0 : G₁ * (1 - P₁) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, show G₁ * P₁ = G₁ * G₁.pinv * G₁ by
        simp only [P₁, Matrix.mul_assoc], Matrix.mul_pinv_mul_self, sub_self]
    simpa [Matrix.transpose_mul, h1Ps] using congr_arg Matrix.transpose h0
  let v : Fin (1 + k') → ℝ := fun i ↦ ((G * Gᵀ)⁻¹) i 0
  let x : Fin l → ℝ := Gᵀ *ᵥ v
  have hGx : G *ᵥ x = Pi.single 0 (1 : ℝ) := by
    have hmul := Matrix.mul_nonsing_inv (G * Gᵀ) ((Matrix.isUnit_iff_isUnit_det _).mp hG)
    rw [show G *ᵥ x = (G * Gᵀ) *ᵥ v by simp [x, Matrix.mulVec_mulVec]]; ext i
    simpa [Matrix.mulVec, dotProduct, v, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply] using
      congr_fun (congr_fun hmul i) 0
  have hx0 : G 0 ⬝ᵥ x = 1 := by simpa [Matrix.mulVec] using congr_fun hGx 0
  have hG₁x : G₁ *ᵥ x = 0 := by
    ext j; have hne : Fin.natAdd 1 j ≠ (0 : Fin (1 + k')) := fun h ↦ by
      have := congr_arg Fin.val h; simp at this
    simpa [G₁, Matrix.mulVec, hne] using congr_fun hGx (Fin.natAdd 1 j)
  have hcast0 : Fin.castAdd k' (0 : Fin 1) = (0 : Fin (1 + k')) := Fin.ext rfl
  have hx_eq : x = v 0 • ((1 - P₁) *ᵥ G 0) := by
    have h1Px : (1 - P₁) *ᵥ x = x := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, show P₁ *ᵥ x = G₁.pinv *ᵥ (G₁ *ᵥ x) by
        simp [P₁, Matrix.mulVec_mulVec], hG₁x, Matrix.mulVec_zero, sub_zero]
    have hdec : x = v 0 • G 0 + G₁ᵀ *ᵥ (fun j : Fin k' ↦ v (Fin.natAdd 1 j)) := by
      ext a; simp only [x, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, G₁, Matrix.submatrix_apply, id_eq]
      have hsplit := Fin.sum_univ_add (f := fun i : Fin (1 + k') ↦ G i a * v i)
      rw [Fin.sum_univ_one, hcast0] at hsplit; rw [hsplit]; ring
    rw [← h1Px, hdec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, h1PG₁T,
      Matrix.zero_mulVec, add_zero]
  have hprod : v 0 * (G 0 ⬝ᵥ ((1 - P₁) *ᵥ G 0)) = 1 := by
    rw [← hx0, hx_eq, dotProduct_smul, smul_eq_mul]
  have hfrob : G 0 ⬝ᵥ ((1 - P₁) *ᵥ G 0) = ‖g₀ * (1 - P₁)‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_mul_transpose, Matrix.trace, Fin.sum_univ_one]
    have h1 : (((g₀ * (1 - P₁)) * (g₀ * (1 - P₁))ᵀ : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 =
        G 0 ⬝ᵥ ((1 - P₁) *ᵥ G 0) := by
      rw [Matrix.transpose_mul, h1Ps, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - P₁) (1 -
        P₁) g₀ᵀ, h1Pi]
      simp [g₀, hcast0, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm, Finset.mul_sum]
    exact h1.symm
  rw [hfrob] at hprod; exact eq_inv_of_mul_eq_one_left hprod

private lemma hasLaw_frobenius_norm_sq_proj_gaussian {k' p : ℕ}
    {G₁ : Matrix (Fin k') (Fin (k' + 1 + p)) ℝ} (hG₁ : IsUnit (G₁ * G₁ᵀ)) :
    HasLaw (fun g₀ : Matrix (Fin 1) (Fin (k' + 1 + p)) ℝ ↦ ‖g₀ * (1 - G₁.pinv * G₁)‖ ^ 2)
      (TauCeti.Probability.chiSquaredMeasure ((p : ℝ) + 1))
      (TauCeti.Probability.stdGaussianMatrix 1 (k' + 1 + p)) := by
  let l := k' + 1 + p; let P₁ : Matrix (Fin l) (Fin l) ℝ := G₁.pinv * G₁; let Q₁ := 1 - P₁
  have hP₁s : P₁ᵀ = P₁ := by
    simpa [P₁, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_pinv_mul G₁
  have hQ₁H : Q₁.IsHermitian := by
    change Q₁ᴴ = Q₁; simp [Q₁, Matrix.conjTranspose_eq_transpose_of_trivial, hP₁s]
  have hQ₁i : Q₁ * Q₁ = Q₁ := one_sub_idempotent (by
    simp only [P₁, Matrix.mul_assoc]; rw [← Matrix.mul_assoc G₁, Matrix.mul_pinv_mul_self])
  obtain ⟨hUl, hUr, hspec⟩ := real_isHermitian_spectral hQ₁H
  let U : Matrix (Fin l) (Fin l) ℝ := hQ₁H.eigenvectorUnitary
  let e : Fin l → ℝ := hQ₁H.eigenvalues
  have he01 (i : Fin l) : e i = 0 ∨ e i = 1 := by
    have hdiag : Uᵀ * Q₁ * U = Matrix.diagonal e := by
      rw [hspec]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᵀ U, hUl, Matrix.one_mul, Matrix.mul_one]
    have hsq : Matrix.diagonal (fun a ↦ e a * e a) = Matrix.diagonal e := by
      calc Matrix.diagonal (fun a ↦ e a * e a) = (Uᵀ * Q₁ * U) * (Uᵀ * Q₁ * U) := by
              rw [hdiag, Matrix.diagonal_mul_diagonal]
        _ = Uᵀ * (Q₁ * ((U * Uᵀ) * Q₁)) * U := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal e := by rw [hUr, Matrix.one_mul, hQ₁i, hdiag]
    have hi : e i * e i = e i := by
      simpa [Matrix.diagonal_apply_eq] using congr_fun (congr_fun hsq i) i
    rcases mul_eq_zero.mp (show e i * (e i - 1) = 0 by linarith) with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have htrQ : Q₁.trace = (p : ℝ) + 1 := by
    have htrP : P₁.trace = (k' : ℝ) := by
      rw [show P₁ = G₁ᵀ * (G₁ * G₁ᵀ)⁻¹ * G₁ by simp [P₁, pinv_eq_of_isUnit_mul_transpose hG₁],
        Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG₁),
        Matrix.trace_one, Fintype.card_fin]
    rw [show Q₁ = 1 - P₁ by rfl, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, htrP]
    simp only [l, Nat.cast_add, Nat.cast_one]; ring
  let S : Finset (Fin l) := Finset.univ.filter fun i : Fin l ↦ e i = 1
  have hScard : (S.card : ℝ) = (p : ℝ) + 1 := by
    have hsum : ∑ i : Fin l, e i = (S.card : ℝ) := by
      have h1 (i : Fin l) : e i = if e i = 1 then 1 else 0 := by
        rcases he01 i with h | h
        · rw [h, ite_eq_right_iff.mpr fun hc ↦ absurd hc zero_ne_one]
        · rw [h, ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc]
      rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_boole]
    rw [← hsum, ← Matrix.trace_diagonal, ← htrQ, hspec, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      hUl, Matrix.one_mul]
  have hfn (g₀ : Matrix (Fin 1) (Fin l) ℝ) : ‖g₀ * Q₁‖ ^ 2 =
    ∑ i : S, (g₀ * U) 0 i.1 ^ 2 := by
    rw [hspec, ← Matrix.mul_assoc,
      frobenius_norm_sq_mul_right_of_orthonormal _ (by simpa using hUl),
      ← Matrix.mul_assoc, frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_one]
    have hterm (i : Fin l) :
        ((g₀ * U * Matrix.diagonal e) 0 i) ^ 2 = if e i = 1 then (g₀ * U) 0 i ^ 2 else 0 := by
      rw [Matrix.mul_diagonal]; rcases he01 i with h | h
      · rw [h, ite_eq_right_iff.mpr fun hc ↦ absurd hc zero_ne_one]; ring
      · rw [h, ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc]; ring
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_filter]
    exact (Finset.sum_coe_sort S fun i ↦ (g₀ * U) 0 i ^ 2).symm
  have hmpU := TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix (m := 1) hUl
  obtain ⟨hlaw_all, hind_all⟩ := stdGaussianMatrix_entries_iid 1 l
  have hind_S : iIndepFun (fun (i : S) (H : Matrix (Fin 1) (Fin l) ℝ) ↦ H 0 i.1)
      (TauCeti.Probability.stdGaussianMatrix 1 l) :=
    hind_all.precomp (g := fun i : S ↦ (0, i.1)) fun _ _ h ↦ Subtype.ext (Prod.mk.inj h).2
  have hchi := TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hind_S (fun i ↦ hlaw_all (0,
    i.1))
  rw [show (Fintype.card S : ℝ) = (S.card : ℝ) by exact_mod_cast Fintype.card_coe S, hScard] at hchi
  refine ⟨(measurable_frobenius_norm_sq.comp
    (measurable_matrix_mul measurable_id measurable_const)).aemeasurable, ?_⟩
  change (TauCeti.Probability.stdGaussianMatrix 1 l).map (fun g₀ ↦ ‖g₀ * Q₁‖ ^ 2) = _
  rw [show (fun g₀ : Matrix (Fin 1) (Fin l) ℝ ↦ ‖g₀ * Q₁‖ ^ 2) =
      (fun H : Matrix (Fin 1) (Fin l) ℝ ↦ ∑ i : S, H 0 i.1 ^ 2) ∘ (fun g₀ ↦ g₀ * U) from funext hfn,
    ← Measure.map_map (Finset.measurable_sum Finset.univ fun i _ ↦
      ((measurable_pi_apply i.1).comp (measurable_pi_apply 0)).pow_const 2) hmpU.measurable,
    hmpU.map_eq, hchi.map_eq]

private def permMatrix {k₁ k₂ : ℕ} (e : Fin k₁ ≃ Fin k₂) : Matrix (Fin k₂) (Fin k₁) ℝ :=
  Matrix.of fun a b ↦ if a = e b then 1 else 0

private lemma permMatrix_transpose_mul {k₁ k₂ : ℕ} (e : Fin k₁ ≃ Fin k₂) :
    (permMatrix e)ᵀ * permMatrix e = 1 := by
  ext a b; simp only [permMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (e a)]
  · by_cases hab : a = b
    · subst hab; simp
    · simp [hab, e.injective.ne hab]
  · intro _ _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma permMatrix_mul_transpose {k₁ k₂ : ℕ} (e : Fin k₁ ≃ Fin k₂) :
    permMatrix e * (permMatrix e)ᵀ = 1 := by
  ext a b; simp only [permMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (e.symm a)]
  · by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  · intro c _ hc; simp [show a ≠ e c from fun h ↦ hc (e.symm_apply_eq.mpr h).symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma permMatrix_conj_eq_submatrix {k₁ k₂ : ℕ} (e : Fin k₁ ≃ Fin k₂)
    (M : Matrix (Fin k₁) (Fin k₁) ℝ) :
    permMatrix e * M * (permMatrix e)ᵀ = M.submatrix e.symm e.symm := by
  ext a b; simp only [permMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.submatrix_apply]
  rw [Finset.sum_eq_single (e.symm b)]
  · rw [Finset.sum_eq_single (e.symm a)]
    · simp
    · intro c _ hc; simp [show a ≠ e c from fun h ↦ hc (e.symm_apply_eq.mpr h).symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hc; simp [show b ≠ e c from fun h ↦ hc (e.symm_apply_eq.mpr h).symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma inv_conj_permMatrix {k₁ k₂ l : ℕ} (e : Fin k₁ ≃ Fin k₂)
    {G : Matrix (Fin k₁) (Fin l) ℝ} (hG : IsUnit (G * Gᵀ)) :
    ((permMatrix e * G) * (permMatrix e * G)ᵀ)⁻¹ = permMatrix e * (G * Gᵀ)⁻¹ * (permMatrix e)ᵀ := by
  refine Matrix.inv_eq_right_inv ?_; rw [Matrix.transpose_mul]
  calc permMatrix e * G * (Gᵀ * (permMatrix e)ᵀ) * (permMatrix e * (G * Gᵀ)⁻¹ * (permMatrix e)ᵀ)
      = permMatrix e * ((G * Gᵀ) * (((permMatrix e)ᵀ * permMatrix e) * (G * Gᵀ)⁻¹)) *
          (permMatrix e)ᵀ := by simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [permMatrix_transpose_mul, Matrix.one_mul,
            Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG), Matrix.mul_one,
            permMatrix_mul_transpose]

/-- **Expected squared Frobenius norm of a standard Gaussian pseudoinverse (HMT Proposition 10.2)**:
for `2 ≤ p`, `𝔼[‖G⁺‖_F²] = k / (p - 1)` where `G ~ N(0, 1)^{k × (k + p)}`. -/
theorem integral_frobenius_norm_sq_pinv_stdGaussianMatrix (k p : ℕ) (hp : 2 ≤ p) :
    Integrable (fun G : Matrix (Fin k) (Fin (k + p)) ℝ ↦ ‖G.pinv‖ ^ 2)
      (TauCeti.Probability.stdGaussianMatrix k (k + p)) ∧
    ∫ G : Matrix (Fin k) (Fin (k + p)) ℝ, ‖G.pinv‖ ^ 2
      ∂TauCeti.Probability.stdGaussianMatrix k (k + p) = (k : ℝ) / ((p : ℝ) - 1) := by
  cases k with
  | zero =>
    rw [show (fun G : Matrix (Fin 0) (Fin (0 + p)) ℝ ↦ ‖G.pinv‖ ^ 2) = 0 from
      funext fun G ↦ by rw [frobenius_norm_sq_eq_sum_sq]; simp]; simp
  | succ k' =>
    let k := k' + 1; let l := k + p; let μ := TauCeti.Probability.stdGaussianMatrix k l
    have hpm_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp; linarith
    have hae_unit := ae_isUnit_mul_transpose_stdGaussianMatrix (k := k) (l := l) (by omega)
    have hae_eq : (fun G : Matrix (Fin k) (Fin l) ℝ ↦ ‖G.pinv‖ ^ 2) =ᵐ[μ]
        fun G ↦ ((G * Gᵀ)⁻¹).trace := by
      filter_upwards [hae_unit] with G hG
      have hinv_symm : ((G * Gᵀ)⁻¹)ᵀ = (G * Gᵀ)⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [frobenius_norm_sq_eq_trace_transpose_mul, pinv_eq_of_isUnit_mul_transpose hG,
        Matrix.transpose_mul, hinv_symm, Matrix.transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc G Gᵀ,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG), Matrix.mul_one]
    let eFin : Fin k ≃ Fin (1 + k') := finCongr (by omega)
    let R : Matrix (Fin (1 + k')) (Fin k) ℝ := permMatrix eFin
    have hmp_R : MeasurePreserving (fun G : Matrix (Fin k) (Fin l) ℝ ↦ R * G) μ
        (TauCeti.Probability.stdGaussianMatrix (1 + k') l) := by
      simpa using TauCeti.Probability.measurePreserving_transpose_mul_stdGaussianMatrix
        (m := k) (k := 1 + k') (n := l) (Q := Rᵀ) (by simpa [R] using permMatrix_mul_transpose eFin)
    have hmp_split := TauCeti.Probability.measurePreserving_splitRows_stdGaussianMatrix 1 k' l
    let μ₁ := TauCeti.Probability.stdGaussianMatrix 1 l
    let μ₂ := TauCeti.Probability.stdGaussianMatrix k' l
    let Φ : Matrix (Fin 1) (Fin l) ℝ × Matrix (Fin k') (Fin l) ℝ → ℝ :=
      fun z ↦ (‖z.1 * (1 - z.2.pinv * z.2)‖ ^ 2)⁻¹
    have hΦ_meas : Measurable Φ := by
      have hpinv_proj : Measurable (fun M : Matrix (Fin k') (Fin l) ℝ ↦ M.pinv * M) := by
        rw [show (fun M : Matrix (Fin k') (Fin l) ℝ ↦ M.pinv * M) =
          fun M ↦ (Mᵀ.rangeProjector)ᵀ from
          funext fun M ↦ by
            rw [Matrix.rangeProjector_def, Matrix.transpose_mul, Matrix.transpose_transpose,
              show Mᵀ.pinv = M.pinvᵀ by
                simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
                  Matrix.pinv_conjTranspose M,
              Matrix.transpose_transpose]]
        exact measurable_matrix_transpose.comp
          (Matrix.measurable_rangeProjector.comp measurable_matrix_transpose)
      exact (measurable_frobenius_norm_sq.comp (measurable_matrix_mul measurable_fst
        (measurable_matrix_sub measurable_const (hpinv_proj.comp measurable_snd)))).inv
    have hchi_int := integral_inv_chiSquaredMeasure p hp
    have hlint_Φ : ∫⁻ z, ENNReal.ofReal (Φ z) ∂(μ₁.prod μ₂) =
      ENNReal.ofReal (1 / ((p : ℝ) - 1)) := by
      rw [lintegral_prod_symm _ hΦ_meas.ennreal_ofReal.aemeasurable]
      have hinner : (fun G₁ ↦ ∫⁻ g₀, ENNReal.ofReal (Φ (g₀, G₁)) ∂μ₁) =ᵐ[μ₂]
          fun _ ↦ ENNReal.ofReal (1 / ((p : ℝ) - 1)) := by
        filter_upwards [ae_isUnit_mul_transpose_stdGaussianMatrix (k := k') (l := l) (by omega)]
          with G₁ hG₁
        have hlaw' := hasLaw_frobenius_norm_sq_proj_gaussian hG₁
        have hcomp : ∫⁻ g₀, ENNReal.ofReal (Φ (g₀, G₁)) ∂μ₁ =
            ∫⁻ x : ℝ, ENNReal.ofReal x⁻¹ ∂TauCeti.Probability.chiSquaredMeasure ((p : ℝ) + 1) := by
          rw [← hlaw'.map_eq,
            lintegral_map' measurable_inv.ennreal_ofReal.aemeasurable hlaw'.aemeasurable]
        rw [hcomp, ← ofReal_integral_eq_lintegral_ofReal hchi_int.1
          ((TauCeti.Probability.ae_nonneg_chiSquaredMeasure _).mono fun _ hx ↦ inv_nonneg.mpr hx),
          hchi_int.2]
      rw [lintegral_congr_ae hinner, lintegral_const, measure_univ, mul_one]
    have hdiag_meas (i : Fin k) : Measurable (fun G : Matrix (Fin k) (Fin l) ℝ ↦ ((G * Gᵀ)⁻¹) i i)
      :=
      ((measurable_pi_apply i).comp (measurable_pi_apply i)).comp
        (measurable_matrix_inv.comp
          (measurable_matrix_mul measurable_id measurable_matrix_transpose))
    have hae_00 : (fun G : Matrix (Fin k) (Fin l) ℝ ↦ ((G * Gᵀ)⁻¹) 0 0) =ᵐ[μ]
        fun G ↦ Φ ((R * G).submatrix (Fin.castAdd k') id, (R * G).submatrix (Fin.natAdd 1) id) := by
      filter_upwards [hae_unit] with G hG
      have hRG_unit : IsUnit ((R * G) * (R * G)ᵀ) := by
        rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc G Gᵀ Rᵀ, ← Matrix.mul_assoc,
          permMatrix_conj_eq_submatrix, Matrix.isUnit_iff_isUnit_det,
            Matrix.det_submatrix_equiv_self]
        exact (Matrix.isUnit_iff_isUnit_det _).mp hG
      have h00 : ((R * G) * (R * G)ᵀ)⁻¹ 0 0 = ((G * Gᵀ)⁻¹) 0 0 := by
        rw [inv_conj_permMatrix eFin hG, permMatrix_conj_eq_submatrix]
        simp [Matrix.submatrix_apply, show eFin.symm 0 = (0 : Fin k) from Fin.ext rfl]
      rw [← h00]; exact inv_gram_zero_zero_eq_inv_proj_sq (R * G) hRG_unit
    have h00_nonneg : 0 ≤ᵐ[μ] fun G : Matrix (Fin k) (Fin l) ℝ ↦ ((G * Gᵀ)⁻¹) 0 0 :=
      hae_00.mono fun _ hG ↦ hG ▸ inv_nonneg.mpr (sq_nonneg _)
    have hlint_00 : ∫⁻ G, ENNReal.ofReal (((G * Gᵀ)⁻¹) 0 0) ∂μ =
      ENNReal.ofReal (1 / ((p : ℝ) - 1)) := by
      calc ∫⁻ G, ENNReal.ofReal (((G * Gᵀ)⁻¹) 0 0) ∂μ
          = ∫⁻ G, ENNReal.ofReal (Φ ((R * G).submatrix (Fin.castAdd k') id,
              (R * G).submatrix (Fin.natAdd 1) id)) ∂μ :=
            lintegral_congr_ae (hae_00.mono fun _ h ↦ congr_arg ENNReal.ofReal h)
        _ = ENNReal.ofReal (1 / ((p : ℝ) - 1)) :=
            ((hmp_split.comp hmp_R).lintegral_comp hΦ_meas.ennreal_ofReal).trans hlint_Φ
    have hint_00 : Integrable (fun G : Matrix (Fin k) (Fin l) ℝ ↦ ((G * Gᵀ)⁻¹) 0 0) μ :=
      ⟨(hdiag_meas 0).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal h00_nonneg).mpr (hlint_00 ▸ ENNReal.ofReal_lt_top)⟩
    have hval_00 : ∫ G : Matrix (Fin k) (Fin l) ℝ, ((G * Gᵀ)⁻¹) 0 0 ∂μ = 1 / ((p : ℝ) - 1) := by
      rw [integral_eq_lintegral_of_nonneg_ae h00_nonneg (hdiag_meas 0).aestronglyMeasurable,
        hlint_00, ENNReal.toReal_ofReal (by positivity)]
    have hdiag_all (i : Fin k) :
        Integrable (fun G : Matrix (Fin k) (Fin l) ℝ ↦ ((G * Gᵀ)⁻¹) i i) μ ∧
        ∫ G : Matrix (Fin k) (Fin l) ℝ, ((G * Gᵀ)⁻¹) i i ∂μ = 1 / ((p : ℝ) - 1) := by
      let σ := Equiv.swap (0 : Fin k) i; let Q : Matrix (Fin k) (Fin k) ℝ := permMatrix σ
      have hmpQ := TauCeti.Probability.measurePreserving_mul_left_stdGaussianMatrix (n := l)
        (permMatrix_transpose_mul σ)
      have hae_swap : (fun G : Matrix (Fin k) (Fin l) ℝ ↦ ((G * Gᵀ)⁻¹) i i) =ᵐ[μ]
          fun G ↦ (((Q * G) * (Q * G)ᵀ)⁻¹) 0 0 := hae_unit.mono fun G hG ↦ by
        dsimp only [Q]
        rw [inv_conj_permMatrix σ hG, permMatrix_conj_eq_submatrix]; simp [Matrix.submatrix_apply,
          σ]
      have h1 : Integrable (fun G : Matrix (Fin k) (Fin l) ℝ ↦ ((G * Gᵀ)⁻¹) 0 0)
          (μ.map (fun G ↦ Q * G)) := by
        rw [show μ.map (fun G ↦ Q * G) = μ from hmpQ.map_eq]; exact hint_00
      have hcomp_int : Integrable (fun G ↦ (((Q * G) * (Q * G)ᵀ)⁻¹) 0 0) μ :=
        (integrable_map_measure h1.aestronglyMeasurable hmpQ.measurable.aemeasurable).mp h1
      have hmap := integral_map (μ := μ) (φ := fun G ↦ Q * G)
        (f := fun G ↦ ((G * Gᵀ)⁻¹) 0 0) hmpQ.measurable.aemeasurable
        (hdiag_meas 0).aestronglyMeasurable
      rw [show μ.map (fun G ↦ Q * G) = μ from hmpQ.map_eq] at hmap
      exact ⟨hcomp_int.congr hae_swap.symm,
        (integral_congr_ae hae_swap).trans (hmap.symm.trans hval_00)⟩
    have htr_int : Integrable (fun G : Matrix (Fin k) (Fin l) ℝ ↦ ((G * Gᵀ)⁻¹).trace) μ := by
      simpa [Matrix.trace,
        Matrix.diag] using integrable_finsetSum Finset.univ fun i _ ↦ (hdiag_all i).1
    have htr_val : ∫ G : Matrix (Fin k) (Fin l) ℝ, ((G * Gᵀ)⁻¹).trace ∂μ =
      (k : ℝ) / ((p : ℝ) - 1) := by
      simp only [Matrix.trace,
        Matrix.diag]; rw [integral_finsetSum Finset.univ fun i _ ↦ (hdiag_all i).1]
      simp_rw [(hdiag_all _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; ring
    exact ⟨htr_int.congr hae_eq.symm, (integral_congr_ae hae_eq).trans htr_val⟩

private lemma measurable_frobenius_norm_sq_residual {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Measurable (fun Ω : Matrix (Fin n) (Fin l) ℝ ↦ ‖(A * Ω).complRangeProjector * A‖ ^ 2) :=
  measurable_frobenius_norm_sq.comp (measurable_matrix_mul
    (Matrix.measurable_complRangeProjector.comp
      (measurable_matrix_mul measurable_const measurable_id)) measurable_const)

/-- **Halko–Martinsson–Tropp expected squared Frobenius error (Theorem 10.5, squared form)**:
for any `A : Matrix (Fin m) (Fin n) ℝ`, target rank `k`, and oversampling parameter `p ≥ 2`,
the expected squared Frobenius error of the Gaussian range finder `Y = A Ω` satisfies
`𝔼[‖(I - P_{AΩ}) A‖_F²] ≤ (1 + k / (p - 1)) ∑_{j ≥ k} σ_j(A)²`. -/
theorem halkoMartinssonTropp_expected_frobenius_sq_error {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (k p : ℕ) (hp : 2 ≤ p) :
    ∫ Ω : Matrix (Fin n) (Fin (k + p)) ℝ,
      ‖(A * Ω).complRangeProjector * A‖ ^ 2
      ∂TauCeti.Probability.stdGaussianMatrix n (k + p) ≤
      (1 + (k : ℝ) / ((p : ℝ) - 1)) *
        ∑ j : Fin (min m n), if k ≤ j.1 then Matrix.OrderedSVD.singVal A j ^ 2 else 0 := by
  let μ := TauCeti.Probability.stdGaussianMatrix n (k + p)
  have hpm_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp; linarith
  have htail_nonneg : 0 ≤ ∑ j : Fin (min m n),
      if k ≤ j.1 then Matrix.OrderedSVD.singVal A j ^ 2 else 0 :=
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl]
  have hfac_nonneg : 0 ≤ 1 + (k : ℝ) / ((p : ℝ) - 1) := by positivity
  by_cases hkn : k ≤ n
  · obtain ⟨U, V, hSVD⟩ := Matrix.OrderedSVD.exists_svd_factorization A
    let V₁ : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦
      (V : Matrix (Fin n) (Fin n) ℝ) i ⟨j.1, lt_of_lt_of_le j.isLt hkn⟩
    let V₂ : Matrix (Fin n) (Fin (n - k)) ℝ := Matrix.of fun i j ↦
      (V : Matrix (Fin n) (Fin n) ℝ) i ⟨k + j.1, by have := j.isLt; omega⟩
    obtain ⟨hV₁, hV₂, hV₁₂, hVsum⟩ := unitary_split_ortho hkn V
    have hA₂_frob := frobenius_norm_sq_svd_tail hkn A U V hSVD
    have hmp_split : MeasurePreserving
        (fun Ω : Matrix (Fin n) (Fin (k + p)) ℝ ↦ (V₁ᵀ * Ω, V₂ᵀ * Ω)) μ
        ((TauCeti.Probability.stdGaussianMatrix k (k + p)).prod
          (TauCeti.Probability.stdGaussianMatrix (n - k) (k + p))) := by
      let eN : Fin (k + (n - k)) ≃ Fin n := finCongr (Nat.add_sub_of_le hkn)
      let W : Matrix (Fin n) (Fin (k + (n - k))) ℝ :=
        Matrix.of fun i j ↦ (V : Matrix (Fin n) (Fin n) ℝ) i (eN j)
      have hW_ortho : Wᵀ * W = 1 := by
        ext a b; simpa [W, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
          eN.injective.eq_iff] using congr_fun (congr_fun (unitary_transpose_mul V) (eN a)) (eN b)
      have hcomp := (TauCeti.Probability.measurePreserving_splitRows_stdGaussianMatrix k (n - k)
        (k + p)).comp (TauCeti.Probability.measurePreserving_transpose_mul_stdGaussianMatrix
          (n := k + p) hW_ortho)
      have heq : (fun Ω : Matrix (Fin n) (Fin (k + p)) ℝ ↦ (V₁ᵀ * Ω, V₂ᵀ * Ω)) =
          (fun M ↦ (M.submatrix (Fin.castAdd (n - k)) id, M.submatrix (Fin.natAdd k) id)) ∘
            (fun Ω ↦ Wᵀ * Ω) := by
        funext Ω; refine Prod.ext (Matrix.ext fun i j ↦ ?_) (Matrix.ext fun i j ↦ ?_)
        · simp only [V₁, W, eN, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
            Matrix.submatrix_apply, id_eq, Function.comp_apply]
          exact Finset.sum_congr rfl fun _ _ ↦ by congr 2
        · simp only [V₂, W, eN, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
            Matrix.submatrix_apply, id_eq, Function.comp_apply]
          exact Finset.sum_congr rfl fun _ _ ↦ by congr 2
      rwa [heq]
    let μ₁ := TauCeti.Probability.stdGaussianMatrix k (k + p)
    let μ₂ := TauCeti.Probability.stdGaussianMatrix (n - k) (k + p)
    have hae_V1 : ∀ᵐ Ω ∂μ, IsUnit ((V₁ᵀ * Ω) * (V₁ᵀ * Ω)ᵀ) :=
      (TauCeti.Probability.measurePreserving_transpose_mul_stdGaussianMatrix (n := k + p)
        hV₁).quasiMeasurePreserving.ae (ae_isUnit_mul_transpose_stdGaussianMatrix (by omega))
    have hlhs_int : Integrable (fun Ω : Matrix (Fin n) (Fin (k + p)) ℝ ↦
        ‖(A * Ω).complRangeProjector * A‖ ^ 2) μ :=
      Integrable.of_bound (measurable_frobenius_norm_sq_residual A).aestronglyMeasurable
        (‖A‖ ^ 2)
        (Filter.Eventually.of_forall fun Ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact frobenius_norm_sq_complRangeProjector_mul_le (A * Ω) A)
    let Ψ_clean : Matrix (Fin k) (Fin (k + p)) ℝ × Matrix (Fin (n - k)) (Fin (k + p)) ℝ → ℝ :=
      fun z ↦ ‖A * V₂ * z.2 * (z.1ᵀ * (z.1 * z.1ᵀ)⁻¹)‖ ^ 2
    have hΨc_meas : Measurable Ψ_clean :=
      measurable_frobenius_norm_sq.comp (measurable_matrix_mul
        (measurable_matrix_mul measurable_const measurable_snd)
        ((measurable_matrix_mul measurable_matrix_transpose (measurable_matrix_inv.comp
          (measurable_matrix_mul measurable_id measurable_matrix_transpose))).comp measurable_fst))
    have hpinv_mom := integral_frobenius_norm_sq_pinv_stdGaussianMatrix k p hp
    have hlint_Ψc : ∫⁻ z, ENNReal.ofReal (Ψ_clean z) ∂(μ₁.prod μ₂) =
        ENNReal.ofReal (‖A * V₂‖ ^ 2 * ((k : ℝ) / ((p : ℝ) - 1))) := by
      rw [lintegral_prod _ hΨc_meas.ennreal_ofReal.aemeasurable]
      have hinner (G₁ : Matrix (Fin k) (Fin (k + p)) ℝ) :
          ∫⁻ G₂, ENNReal.ofReal (Ψ_clean (G₁, G₂)) ∂μ₂ =
            ENNReal.ofReal (‖A * V₂‖ ^ 2 * ‖G₁ᵀ * (G₁ * G₁ᵀ)⁻¹‖ ^ 2) := by
        have hm :=
          integral_frobenius_norm_sq_mul_stdGaussianMatrix_mul (A * V₂) (G₁ᵀ * (G₁ * G₁ᵀ)⁻¹)
        rw [← ofReal_integral_eq_lintegral_ofReal hm.1
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _), hm.2]
      simp_rw [hinner]
      have hae_G1 : (fun G₁ : Matrix (Fin k) (Fin (k + p)) ℝ ↦
          ENNReal.ofReal (‖A * V₂‖ ^ 2 * ‖G₁ᵀ * (G₁ * G₁ᵀ)⁻¹‖ ^ 2)) =ᵐ[μ₁]
          fun G₁ ↦ ENNReal.ofReal (‖A * V₂‖ ^ 2 * ‖G₁.pinv‖ ^ 2) :=
        (ae_isUnit_mul_transpose_stdGaussianMatrix (k := k) (l := k + p) (by omega)).mono
          fun _ hG₁ ↦ by dsimp only; rw [pinv_eq_of_isUnit_mul_transpose hG₁]
      rw [lintegral_congr_ae hae_G1, ← ofReal_integral_eq_lintegral_ofReal
        (hpinv_mom.1.const_mul _)
        (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)),
        integral_const_mul, hpinv_mom.2]
    have hΨc_int : Integrable Ψ_clean (μ₁.prod μ₂) :=
      ⟨hΨc_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).mpr
        (hlint_Ψc ▸ ENNReal.ofReal_lt_top)⟩
    have hΨc_val : ∫ z, Ψ_clean z ∂(μ₁.prod μ₂) =
        ‖A * V₂‖ ^ 2 * ((k : ℝ) / ((p : ℝ) - 1)) := by
      rw [integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hΨc_meas.aestronglyMeasurable,
        hlint_Ψc, ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) (by positivity))]
    have h1 : Integrable Ψ_clean (μ.map (fun Ω ↦ (V₁ᵀ * Ω, V₂ᵀ * Ω))) := by
      rw [hmp_split.map_eq]; exact hΨc_int
    have hcomp_int : Integrable (fun Ω ↦ Ψ_clean (V₁ᵀ * Ω, V₂ᵀ * Ω)) μ :=
      (integrable_map_measure h1.aestronglyMeasurable hmp_split.measurable.aemeasurable).mp h1
    have hcomp_val : ∫ Ω, Ψ_clean (V₁ᵀ * Ω, V₂ᵀ * Ω) ∂μ =
        ‖A * V₂‖ ^ 2 * ((k : ℝ) / ((p : ℝ) - 1)) := by
      rw [← hΨc_val, ← hmp_split.map_eq, integral_map hmp_split.measurable.aemeasurable
        hΨc_meas.aestronglyMeasurable]
    have hae_le : (fun Ω : Matrix (Fin n) (Fin (k + p)) ℝ ↦
        ‖(A * Ω).complRangeProjector * A‖ ^ 2) ≤ᵐ[μ]
        fun Ω ↦ ‖A * V₂‖ ^ 2 + Ψ_clean (V₁ᵀ * Ω, V₂ᵀ * Ω) := hae_V1.mono fun Ω hΩu ↦ by
      simpa [Ψ_clean, pinv_eq_of_isUnit_mul_transpose hΩu] using
        (deterministic_rangeFinder_projector_bound A Ω V₁ V₂ hV₁ hV₂ hV₁₂ hVsum
          (mul_pinv_eq_one_of_isUnit_mul_transpose hΩu)).1
    calc ∫ Ω, ‖(A * Ω).complRangeProjector * A‖ ^ 2 ∂μ
        ≤ ∫ Ω, (‖A * V₂‖ ^ 2 + Ψ_clean (V₁ᵀ * Ω, V₂ᵀ * Ω)) ∂μ :=
          integral_mono_ae hlhs_int ((integrable_const _).add hcomp_int) hae_le
      _ = (1 + (k : ℝ) / ((p : ℝ) - 1)) *
            ∑ j : Fin (min m n), if k ≤ j.1 then Matrix.OrderedSVD.singVal A j ^ 2 else 0 := by
          rw [integral_add (integrable_const _) hcomp_int, integral_const, probReal_univ, one_smul,
            hcomp_val, ← hA₂_frob]; ring
  · have hae_zero : (fun Ω : Matrix (Fin n) (Fin (k + p)) ℝ ↦
        ‖(A * Ω).complRangeProjector * A‖ ^ 2) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
      (ae_isUnit_mul_transpose_stdGaussianMatrix (k := n) (l :=
        k + p) (by omega)).mono fun Ω hΩ ↦ by
        have h0 : (A * Ω).complRangeProjector * A = 0 := by
          calc (A * Ω).complRangeProjector * A
              = (A * Ω).complRangeProjector * (A * (Ω * Ω.pinv)) := by
                  rw [mul_pinv_eq_one_of_isUnit_mul_transpose hΩ, Matrix.mul_one]
            _ = ((A * Ω).complRangeProjector * (A * Ω)) * Ω.pinv := by
                  simp only [Matrix.mul_assoc]
            _ = 0 := by rw [Matrix.complRangeProjector_mul_eq_zero, Matrix.zero_mul]
        simp [h0]
    rw [integral_congr_ae hae_zero, integral_zero]; exact mul_nonneg hfac_nonneg htail_nonneg

/-- **Halko–Martinsson–Tropp expected Frobenius error bound (Theorem 10.5)**:
for any real matrix `A : Matrix (Fin m) (Fin n) ℝ`, target rank `k`, and oversampling `p ≥ 2`,
the randomized range finder `Y = A Ω` with standard Gaussian test matrix `Ω ~ N(0, 1)^{n × (k+p)}`
achieves
`𝔼[‖(I - P_{AΩ}) A‖_F] ≤ √(1 + k / (p - 1)) · (∑_{j ≥ k} σ_j(A)²)^{1/2}`. -/
theorem halkoMartinssonTropp_expected_frobenius_error {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (k p : ℕ) (hp : 2 ≤ p) :
    ∫ Ω : Matrix (Fin n) (Fin (k + p)) ℝ,
      ‖(A * Ω).complRangeProjector * A‖
      ∂TauCeti.Probability.stdGaussianMatrix n (k + p) ≤
      √(1 + (k : ℝ) / ((p : ℝ) - 1)) *
        √(∑ j : Fin (min m n), if k ≤ j.1 then Matrix.OrderedSVD.singVal A j ^ 2 else 0) := by
  let μ := TauCeti.Probability.stdGaussianMatrix n (k + p)
  let f : Matrix (Fin n) (Fin (k + p)) ℝ → ℝ := fun Ω ↦
    ‖(A * Ω).complRangeProjector * A‖
  have hf_int : Integrable f μ := by
    have hfm : Measurable f := by
      have : f = fun Ω ↦ √(‖(A * Ω).complRangeProjector * A‖ ^ 2) :=
        funext fun _ ↦ (Real.sqrt_sq (norm_nonneg _)).symm
      rw [this]; exact (measurable_frobenius_norm_sq_residual A).sqrt
    exact Integrable.of_bound hfm.aestronglyMeasurable ‖A‖
      (Filter.Eventually.of_forall fun Ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
          ← Real.sqrt_sq (norm_nonneg ((A * Ω).complRangeProjector * A)),
          ← Real.sqrt_sq (norm_nonneg A)]
        exact Real.sqrt_le_sqrt (frobenius_norm_sq_complRangeProjector_mul_le (A * Ω) A))
  have hf2_int : Integrable (fun Ω ↦ f Ω ^ 2) μ :=
    Integrable.of_bound (measurable_frobenius_norm_sq_residual A).aestronglyMeasurable (‖A‖ ^ 2)
      (Filter.Eventually.of_forall fun Ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact frobenius_norm_sq_complRangeProjector_mul_le (A * Ω) A)
  have hjensen : (∫ Ω, f Ω ∂μ) ^ 2 ≤ ∫ Ω, f Ω ^ 2 ∂μ := by
    let c := ∫ Ω, f Ω ∂μ
    have h0 : 0 ≤ ∫ Ω, (f Ω - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hsub : Integrable (fun Ω ↦ f Ω ^ 2 - (2 * c) * f Ω) μ :=
      hf2_int.sub (hf_int.const_mul (2 * c))
    rw [show (fun Ω ↦ (f Ω - c) ^ 2) = fun Ω ↦ (f Ω ^ 2 - (2 * c) * f Ω) + c ^ 2 from
        funext fun _ ↦ by ring,
      integral_add hsub (integrable_const _), integral_sub hf2_int (hf_int.const_mul (2 * c)),
      integral_const_mul, integral_const, probReal_univ, one_smul] at h0
    dsimp only [c] at h0; linarith
  have hfac_nonneg : 0 ≤ 1 + (k : ℝ) / ((p : ℝ) - 1) := by
    have : (0 : ℝ) < (p : ℝ) - 1 := by have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp; linarith
    positivity
  calc ∫ Ω, f Ω ∂μ = √((∫ Ω, f Ω ∂μ) ^ 2) :=
    (Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _)).symm
    _ ≤ √((1 + (k : ℝ) / ((p : ℝ) - 1)) *
          ∑ j : Fin (min m n), if k ≤ j.1 then Matrix.OrderedSVD.singVal A j ^ 2 else 0) :=
        Real.sqrt_le_sqrt (hjensen.trans
          (halkoMartinssonTropp_expected_frobenius_sq_error A k p hp))
    _ = √(1 + (k : ℝ) / ((p : ℝ) - 1)) *
          √(∑ j : Fin (min m n), if k ≤ j.1 then Matrix.OrderedSVD.singVal A j ^ 2 else 0) :=
        Real.sqrt_mul hfac_nonneg _

/-! ## Section 4: Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness for deterministic HMT range-finder bounds on an explicit non-diagonal
`2 × 2` symmetric positive definite matrix. -/
theorem exists_nontrivial_hutchinson_and_rsvd_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (Ω : Matrix (Fin 2) (Fin 1) ℝ)
      (V₁ : Matrix (Fin 2) (Fin 1) ℝ) (V₂ : Matrix (Fin 2) (Fin 1) ℝ),
      A.PosSemidef ∧ A.trace = 4 ∧ ‖A‖ ^ 2 = 10 ∧
      V₁ᵀ * V₁ = 1 ∧ V₂ᵀ * V₂ = 1 ∧ V₁ᵀ * V₂ = 0 ∧ V₁ * V₁ᵀ + V₂ * V₂ᵀ = 1 ∧
      (V₁ᵀ * Ω) * (V₁ᵀ * Ω).pinv = 1 ∧
      ‖(A * Ω).complRangeProjector * A‖ ^ 2 ≤
        ‖A * V₂‖ ^ 2 + ‖A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv‖ ^ 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  let Ω : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let V₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let V₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  have hA_psd : A.PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [A], fun x ↦ by
      simp only [A, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]⟩
  have hV₁ : V₁ᵀ * V₁ = 1 := by ext i j; fin_cases i; fin_cases j; simp [V₁, Matrix.mul_apply]
  have hV₂ : V₂ᵀ * V₂ = 1 := by ext i j; fin_cases i; fin_cases j; simp [V₂, Matrix.mul_apply]
  have hV₁₂ : V₁ᵀ * V₂ = 0 := by ext i j; fin_cases i; fin_cases j; simp [V₁, V₂, Matrix.mul_apply]
  have hVsum : V₁ * V₁ᵀ + V₂ * V₂ᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V₁, V₂, Matrix.mul_apply]
  have hΩ₁ : (V₁ᵀ * Ω) * (V₁ᵀ * Ω).pinv = 1 := by
    have h1 : V₁ᵀ * Ω = 1 := by ext i j; fin_cases i; fin_cases j; simp [V₁, Ω, Matrix.mul_apply]
    rw [h1, Matrix.pinv_one, Matrix.mul_one]
  refine ⟨A, Ω, V₁, V₂, hA_psd, ?_, ?_, hV₁, hV₂, hV₁₂, hVsum, hΩ₁,
    (deterministic_rangeFinder_projector_bound A Ω V₁ V₂ hV₁ hV₂ hV₁₂ hVsum hΩ₁).1⟩
  · simp [A, Matrix.trace, Fin.sum_univ_two]; norm_num
  · rw [frobenius_norm_sq_eq_sum_sq]; simp [A, Fin.sum_univ_two]; norm_num

end NumericalAnalysis.RandomizedNLA

