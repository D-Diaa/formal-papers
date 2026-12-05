module

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import PaperLib.NumericalAnalysis.LinearAlgebra.CrossValidation
public import Mathlib.Analysis.Fourier.ZMod
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Linear Smoother Risk Functionals, Leaving-Out-One Identities, and Craven–Wahba Optimality

Statistical risk, leave-one-out cross-validation, Golub–Heath–Wahba unitary DFT circulant
diagonalization, and Craven–Wahba expectation-optimality for finite-dimensional linear smoothers
`H : Matrix m m ℝ` acting on noisy observations `b = b_bar + e` in `EuclideanSpace ℝ m`.

## Main declarations

- `PaperLib.Matrix.smootherEffDof`, `PaperLib.Matrix.upreFunctional`,
  `PaperLib.Matrix.ocvFunctional`, `PaperLib.Matrix.gcvTildeFunctional`,
  `PaperLib.Matrix.gcvFunctional`, `PaperLib.Matrix.expectedPredRisk`,
  `PaperLib.Matrix.meanExpectedPredRisk`, `PaperLib.Matrix.expectedGcvProxy`,
  `PaperLib.Matrix.upreFunctional_orthogonal_conj`,
  `PaperLib.Matrix.gcvFunctional_orthogonal_conj`.
- `PaperLib.ProbabilityTheory.IsIsotropicWhiteNoise`,
  `PaperLib.ProbabilityTheory.isIsotropicWhiteNoise_id_multivariateGaussian`,
  `PaperLib.ProbabilityTheory.isIsotropicWhiteNoise_smul_of_hasLaw_stdGaussian`,
  `PaperLib.ProbabilityTheory.IsIsotropicWhiteNoise.integral_norm_toEuclideanLin_sq_eq`,
  `PaperLib.ProbabilityTheory.IsIsotropicWhiteNoise.integral_norm_one_sub_toEuclideanLin_sq_eq_iff`,
  `PaperLib.ProbabilityTheory.IsIsotropicWhiteNoise.integral_upreFunctional_add_eq`,
  `PaperLib.ProbabilityTheory.IsIsotropicWhiteNoise.integral_gcvTildeFunctional_add_eq`.
- `PaperLib.Matrix.existsUnique_imputed_loo`, `PaperLib.Matrix.tikhonovLooObjective`,
  `PaperLib.Matrix.dampedTikhonovLooSol`, `PaperLib.Matrix.wahba_tikhonov_leaving_out_one`,
  `PaperLib.Matrix.unitaryDFTMatrix`,
  `PaperLib.Matrix.unitaryDFTMatrix_mul_diagonal_mul_conjTranspose_eq_rowCirculant`,
  `PaperLib.Matrix.expectedGcvProxy_sub_sq_sub_meanExpectedPredRisk`,
  `PaperLib.Matrix.abs_expectedGcvProxy_sub_sq_sub_div_meanExpectedPredRisk_le`,
  `PaperLib.Matrix.tendsto_meanExpectedPredRisk_div_atTop_one`,
  `PaperLib.Matrix.ocvFunctional_not_orthogonal_invariant_fin_two`.
-/

public section

open Filter MeasureTheory
open scoped Matrix BigOperators RealInnerProductSpace Topology MatrixOrder

/-! ### 1. Linear smoother risk and cross-validation functionals -/

namespace PaperLib.Matrix
open _root_.Matrix
section EffDof
variable {m : Type*} [Fintype m]

/-- Effective residual degrees of freedom `(Fintype.card m : ℝ) - H.trace` of `H : Matrix m m ℝ`. -/
@[expose] def smootherEffDof (H : Matrix m m ℝ) : ℝ := (Fintype.card m : ℝ) - H.trace

theorem smootherEffDof_def (H : Matrix m m ℝ) :
    smootherEffDof H = (Fintype.card m : ℝ) - H.trace := rfl

@[simp, grind =] theorem smootherEffDof_zero :
    smootherEffDof (0 : Matrix m m ℝ) = (Fintype.card m : ℝ) := by simp [smootherEffDof_def]

private lemma trace_transpose_mul_self_nonneg (M : Matrix m m ℝ) : 0 ≤ (Mᵀ * M).trace :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
end EffDof

section SmootherMetrics
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Mallows' UPRE functional
`‖(1 - H).toEuclideanLin b‖ ^ 2 + 2 * η ^ 2 * H.trace - η ^ 2 * (Fintype.card m : ℝ)`. -/
@[expose]
noncomputable def upreFunctional (H : Matrix m m ℝ) (η : ℝ) (b : EuclideanSpace ℝ m) : ℝ :=
  ‖(1 - H).toEuclideanLin b‖ ^ 2 + 2 * η ^ 2 * H.trace - η ^ 2 * (Fintype.card m : ℝ)

theorem upreFunctional_def (H : Matrix m m ℝ) (η : ℝ) (b : EuclideanSpace ℝ m) :
    upreFunctional H η b =
      ‖(1 - H).toEuclideanLin b‖ ^ 2 + 2 * η ^ 2 * H.trace - η ^ 2 * (Fintype.card m : ℝ) := rfl

/-- Ordinary leave-one-out cross-validation (OCV) functional. -/
@[expose] noncomputable def ocvFunctional (H : Matrix m m ℝ) (b : EuclideanSpace ℝ m) : ℝ :=
  (Fintype.card m : ℝ)⁻¹ * ∑ i : m, ((b i - (H.toEuclideanLin b) i) / (1 - H i i)) ^ 2

theorem ocvFunctional_def (H : Matrix m m ℝ) (b : EuclideanSpace ℝ m) : ocvFunctional H b =
    (Fintype.card m : ℝ)⁻¹ * ∑ i : m, ((b i - (H.toEuclideanLin b) i) / (1 - H i i)) ^ 2 := rfl

/-- Unnormalized generalized cross-validation functional. -/
@[expose] noncomputable def gcvTildeFunctional (H : Matrix m m ℝ) (b : EuclideanSpace ℝ m) : ℝ :=
  (Fintype.card m : ℝ) * ‖(1 - H).toEuclideanLin b‖ ^ 2 / (smootherEffDof H) ^ 2

theorem gcvTildeFunctional_def (H : Matrix m m ℝ) (b : EuclideanSpace ℝ m) :
    gcvTildeFunctional H b =
      (Fintype.card m : ℝ) * ‖(1 - H).toEuclideanLin b‖ ^ 2 / (smootherEffDof H) ^ 2 := rfl

/-- Normalized generalized cross-validation (GCV) functional. -/
@[expose] noncomputable def gcvFunctional (H : Matrix m m ℝ) (b : EuclideanSpace ℝ m) : ℝ :=
  ‖(1 - H).toEuclideanLin b‖ ^ 2 / (smootherEffDof H) ^ 2

theorem gcvFunctional_def (H : Matrix m m ℝ) (b : EuclideanSpace ℝ m) :
    gcvFunctional H b = ‖(1 - H).toEuclideanLin b‖ ^ 2 / (smootherEffDof H) ^ 2 := rfl

/-- Expected squared prediction risk `‖(1 - H).toEuclideanLin b_bar‖ ^ 2 + η ^ 2 * (Hᵀ * H).trace`.
-/
@[expose]
noncomputable def expectedPredRisk (H : Matrix m m ℝ) (η : ℝ) (b_bar : EuclideanSpace ℝ m) : ℝ :=
  ‖(1 - H).toEuclideanLin b_bar‖ ^ 2 + η ^ 2 * (Hᵀ * H).trace

theorem expectedPredRisk_def (H : Matrix m m ℝ) (η : ℝ) (b_bar : EuclideanSpace ℝ m) :
    expectedPredRisk H η b_bar = ‖(1 - H).toEuclideanLin b_bar‖ ^ 2 + η ^ 2 * (Hᵀ * H).trace := rfl

/-- Mean expected squared prediction risk `(Fintype.card m : ℝ)⁻¹ * expectedPredRisk H η b_bar`. -/
@[expose] noncomputable def meanExpectedPredRisk (H : Matrix m m ℝ) (η : ℝ)
    (b_bar : EuclideanSpace ℝ m) : ℝ := (Fintype.card m : ℝ)⁻¹ * expectedPredRisk H η b_bar

theorem meanExpectedPredRisk_def (H : Matrix m m ℝ) (η : ℝ) (b_bar : EuclideanSpace ℝ m) :
    meanExpectedPredRisk H η b_bar = (Fintype.card m : ℝ)⁻¹ * expectedPredRisk H η b_bar := rfl

/-- Expected GCV proxy of `H : Matrix m m ℝ` at noise level `η` and signal `b_bar`. -/
@[expose]
noncomputable def expectedGcvProxy (H : Matrix m m ℝ) (η : ℝ) (b_bar : EuclideanSpace ℝ m) : ℝ :=
  (Fintype.card m : ℝ) * (‖(1 - H).toEuclideanLin b_bar‖ ^ 2 +
    η ^ 2 * ((Hᵀ * H).trace - 2 * H.trace + (Fintype.card m : ℝ))) / (smootherEffDof H) ^ 2

theorem expectedGcvProxy_def (H : Matrix m m ℝ) (η : ℝ) (b_bar : EuclideanSpace ℝ m) :
    expectedGcvProxy H η b_bar = (Fintype.card m : ℝ) * (‖(1 - H).toEuclideanLin b_bar‖ ^ 2 +
      η ^ 2 * ((Hᵀ * H).trace - 2 * H.trace + (Fintype.card m : ℝ))) / (smootherEffDof H) ^ 2 := rfl

/-- `gcvTildeFunctional H b` equals `(Fintype.card m : ℝ)` times `gcvFunctional H b`. -/
theorem gcvTildeFunctional_eq_card_mul_gcvFunctional (H : Matrix m m ℝ) (b : EuclideanSpace ℝ m) :
    gcvTildeFunctional H b = (Fintype.card m : ℝ) * gcvFunctional H b := mul_div_assoc _ _ _

private lemma norm_toEuclideanLin_smul_sq (M : Matrix m m ℝ) (c : ℝ) (x : EuclideanSpace ℝ m) :
    ‖M.toEuclideanLin (c • x)‖ ^ 2 = c ^ 2 * ‖M.toEuclideanLin x‖ ^ 2 := by
  rw [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

@[simp, grind =] theorem upreFunctional_zero_left (η : ℝ) (b : EuclideanSpace ℝ m) :
    upreFunctional (0 : Matrix m m ℝ) η b = ‖b‖ ^ 2 - η ^ 2 * (Fintype.card m : ℝ) := by
  simp [upreFunctional_def]

@[simp, grind =] theorem upreFunctional_zero_vec (H : Matrix m m ℝ) (η : ℝ) :
    upreFunctional H η 0 = 2 * η ^ 2 * H.trace - η ^ 2 * (Fintype.card m : ℝ) := by
  simp [upreFunctional_def]

/-- Joint quadratic homogeneity of `PaperLib.Matrix.upreFunctional` in `(η, b)`. -/
theorem upreFunctional_smul (H : Matrix m m ℝ) (c η : ℝ) (b : EuclideanSpace ℝ m) :
    upreFunctional H (c * η) (c • b) = c ^ 2 * upreFunctional H η b := by
  rw [upreFunctional_def, upreFunctional_def, norm_toEuclideanLin_smul_sq]; ring

@[simp, grind =] theorem ocvFunctional_zero_left (b : EuclideanSpace ℝ m) :
    ocvFunctional (0 : Matrix m m ℝ) b = (Fintype.card m : ℝ)⁻¹ * ‖b‖ ^ 2 := by
  simp [ocvFunctional_def, EuclideanSpace.norm_sq_eq]

@[simp, grind =] theorem ocvFunctional_zero_vec (H : Matrix m m ℝ) : ocvFunctional H 0 = 0 := by
  simp [ocvFunctional_def]

/-- Quadratic homogeneity of `PaperLib.Matrix.ocvFunctional` in `b`. -/
theorem ocvFunctional_smul_vec (H : Matrix m m ℝ) (c : ℝ) (b : EuclideanSpace ℝ m) :
    ocvFunctional H (c • b) = c ^ 2 * ocvFunctional H b := by
  rw [ocvFunctional_def, ocvFunctional_def, map_smul]; simp only [PiLp.smul_apply, smul_eq_mul]
  have hsum : ∑ i : m, ((c * b i - c * (H.toEuclideanLin b) i) / (1 - H i i)) ^ 2 =
      c ^ 2 * ∑ i : m, ((b i - (H.toEuclideanLin b) i) / (1 - H i i)) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

/-- Nonnegativity of `PaperLib.Matrix.ocvFunctional`. -/
theorem ocvFunctional_nonneg (H : Matrix m m ℝ) (b : EuclideanSpace ℝ m) : 0 ≤ ocvFunctional H b :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp, grind =] theorem gcvTildeFunctional_zero_left (b : EuclideanSpace ℝ m) :
    gcvTildeFunctional (0 : Matrix m m ℝ) b = (Fintype.card m : ℝ)⁻¹ * ‖b‖ ^ 2 := by
  simp only [gcvTildeFunctional_def, sub_zero, toEuclideanLin, toLpLin_one, LinearMap.id_apply,
    smootherEffDof_zero]
  rcases eq_or_ne (Fintype.card m : ℝ) 0 with h0 | h0; · simp [h0]
  · field_simp [h0]

@[simp, grind =] theorem gcvTildeFunctional_zero_vec (H : Matrix m m ℝ) :
    gcvTildeFunctional H 0 = 0 := by simp [gcvTildeFunctional_def]

@[simp, grind =] theorem gcvFunctional_zero_left (b : EuclideanSpace ℝ m) :
    gcvFunctional (0 : Matrix m m ℝ) b = ‖b‖ ^ 2 / (Fintype.card m : ℝ) ^ 2 := by
  simp [gcvFunctional_def]

@[simp, grind =] theorem gcvFunctional_zero_vec (H : Matrix m m ℝ) : gcvFunctional H 0 = 0 := by
  simp [gcvFunctional_def]

/-- Quadratic homogeneity of `PaperLib.Matrix.gcvFunctional` in `b`. -/
theorem gcvFunctional_smul_vec (H : Matrix m m ℝ) (c : ℝ) (b : EuclideanSpace ℝ m) :
    gcvFunctional H (c • b) = c ^ 2 * gcvFunctional H b := by
  rw [gcvFunctional_def, gcvFunctional_def, norm_toEuclideanLin_smul_sq]; ring

/-- Quadratic homogeneity of `PaperLib.Matrix.gcvTildeFunctional` in `b`. -/
theorem gcvTildeFunctional_smul_vec (H : Matrix m m ℝ) (c : ℝ) (b : EuclideanSpace ℝ m) :
    gcvTildeFunctional H (c • b) = c ^ 2 * gcvTildeFunctional H b := by
  rw [gcvTildeFunctional_eq_card_mul_gcvFunctional, gcvTildeFunctional_eq_card_mul_gcvFunctional,
    gcvFunctional_smul_vec]; ring

/-- Nonnegativity of `PaperLib.Matrix.gcvFunctional`. -/
theorem gcvFunctional_nonneg (H : Matrix m m ℝ) (b : EuclideanSpace ℝ m) : 0 ≤ gcvFunctional H b :=
  by rw [gcvFunctional_def]; positivity

/-- Nonnegativity of `PaperLib.Matrix.gcvTildeFunctional`. -/
theorem gcvTildeFunctional_nonneg (H : Matrix m m ℝ) (b : EuclideanSpace ℝ m) :
    0 ≤ gcvTildeFunctional H b := by
  rw [gcvTildeFunctional_eq_card_mul_gcvFunctional]
  exact mul_nonneg (Nat.cast_nonneg _) (gcvFunctional_nonneg H b)

@[simp, grind =] theorem expectedPredRisk_zero_left (η : ℝ) (b_bar : EuclideanSpace ℝ m) :
    expectedPredRisk (0 : Matrix m m ℝ) η b_bar = ‖b_bar‖ ^ 2 := by simp [expectedPredRisk_def]

@[simp, grind =] theorem expectedPredRisk_zero_vec (H : Matrix m m ℝ) (η : ℝ) :
    expectedPredRisk H η 0 = η ^ 2 * (Hᵀ * H).trace := by simp [expectedPredRisk_def]

/-- Joint quadratic homogeneity of `PaperLib.Matrix.expectedPredRisk` in `(η, b_bar)`. -/
theorem expectedPredRisk_smul (H : Matrix m m ℝ) (c η : ℝ) (b_bar : EuclideanSpace ℝ m) :
    expectedPredRisk H (c * η) (c • b_bar) = c ^ 2 * expectedPredRisk H η b_bar := by
  rw [expectedPredRisk_def, expectedPredRisk_def, norm_toEuclideanLin_smul_sq]; ring

/-- Nonnegativity of `PaperLib.Matrix.expectedPredRisk`. -/
theorem expectedPredRisk_nonneg (H : Matrix m m ℝ) (η : ℝ) (b_bar : EuclideanSpace ℝ m) :
    0 ≤ expectedPredRisk H η b_bar := by
  have := trace_transpose_mul_self_nonneg H; rw [expectedPredRisk_def]; positivity

@[simp, grind =] theorem meanExpectedPredRisk_zero_left (η : ℝ) (b_bar : EuclideanSpace ℝ m) :
    meanExpectedPredRisk (0 : Matrix m m ℝ) η b_bar = (Fintype.card m : ℝ)⁻¹ * ‖b_bar‖ ^ 2 := by
  simp [meanExpectedPredRisk_def]

@[simp, grind =] theorem meanExpectedPredRisk_zero_vec (H : Matrix m m ℝ) (η : ℝ) :
    meanExpectedPredRisk H η 0 = (Fintype.card m : ℝ)⁻¹ * (η ^ 2 * (Hᵀ * H).trace) := by
  simp [meanExpectedPredRisk_def]

/-- Joint quadratic homogeneity of `PaperLib.Matrix.meanExpectedPredRisk` in `(η, b_bar)`. -/
theorem meanExpectedPredRisk_smul (H : Matrix m m ℝ) (c η : ℝ) (b_bar : EuclideanSpace ℝ m) :
    meanExpectedPredRisk H (c * η) (c • b_bar) = c ^ 2 * meanExpectedPredRisk H η b_bar := by
  rw [meanExpectedPredRisk_def, meanExpectedPredRisk_def, expectedPredRisk_smul]; ring

/-- Nonnegativity of `PaperLib.Matrix.meanExpectedPredRisk`. -/
theorem meanExpectedPredRisk_nonneg (H : Matrix m m ℝ) (η : ℝ) (b_bar : EuclideanSpace ℝ m) :
    0 ≤ meanExpectedPredRisk H η b_bar :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (expectedPredRisk_nonneg H η b_bar)

@[simp, grind =] theorem expectedGcvProxy_zero_left (η : ℝ) (b_bar : EuclideanSpace ℝ m) :
    expectedGcvProxy (0 : Matrix m m ℝ) η b_bar =
      (Fintype.card m : ℝ)⁻¹ * (‖b_bar‖ ^ 2 + η ^ 2 * (Fintype.card m : ℝ)) := by
  have h : expectedGcvProxy (0 : Matrix m m ℝ) η b_bar =
      (Fintype.card m : ℝ) * (‖b_bar‖ ^ 2 + η ^ 2 * (Fintype.card m : ℝ)) /
        (Fintype.card m : ℝ) ^ 2 := by simp [expectedGcvProxy_def]
  rw [h]
  rcases eq_or_ne (Fintype.card m : ℝ) 0 with h0 | h0
  · simp [h0]
  · field_simp [h0]

@[simp, grind =] theorem expectedGcvProxy_zero_vec (H : Matrix m m ℝ) (η : ℝ) :
    expectedGcvProxy H η 0 =
      (Fintype.card m : ℝ) * (η ^ 2 * ((Hᵀ * H).trace - 2 * H.trace + (Fintype.card m : ℝ))) /
        (smootherEffDof H) ^ 2 := by simp [expectedGcvProxy_def]

/-- Joint quadratic homogeneity of `PaperLib.Matrix.expectedGcvProxy` in `(η, b_bar)`. -/
theorem expectedGcvProxy_smul (H : Matrix m m ℝ) (c η : ℝ) (b_bar : EuclideanSpace ℝ m) :
    expectedGcvProxy H (c * η) (c • b_bar) = c ^ 2 * expectedGcvProxy H η b_bar := by
  rw [expectedGcvProxy_def, expectedGcvProxy_def, norm_toEuclideanLin_smul_sq]; ring

private lemma trace_orthogonal_conj {Q : Matrix m m ℝ} (hQ : Q ∈ Matrix.orthogonalGroup m ℝ)
    (M : Matrix m m ℝ) : (Q * M * Qᵀ).trace = M.trace := by
  rw [Matrix.trace_mul_comm (Q * M) Qᵀ, ← Matrix.mul_assoc,
    (Matrix.mem_orthogonalGroup_iff' m ℝ).mp hQ, Matrix.one_mul]

private lemma norm_one_sub_orthogonal_conj {Q : Matrix m m ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup m ℝ) (H : Matrix m m ℝ) (b : EuclideanSpace ℝ m) :
    ‖(1 - Q * H * Qᵀ).toEuclideanLin (Q.toEuclideanLin b)‖ = ‖(1 - H).toEuclideanLin b‖ := by
  have hconj : 1 - Q * H * Qᵀ = Q * (1 - H) * Qᵀ := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, (Matrix.mem_orthogonalGroup_iff m ℝ).mp hQ]
  have happ : (Q * (1 - H) * Qᵀ).toEuclideanLin (Q.toEuclideanLin b) =
      Q.toEuclideanLin ((1 - H).toEuclideanLin b) := (WithLp.ofLp_injective 2) (by
    simp only [toLpLin_apply, WithLp.ofLp_toLp, mulVec_mulVec, Matrix.mul_assoc,
      (Matrix.mem_orthogonalGroup_iff' m ℝ).mp hQ, Matrix.mul_one])
  have hn := (UnitaryGroup.toLinearIsometryEquiv ⟨Q, hQ⟩).norm_map ((1 - H).toEuclideanLin b)
  rw [UnitaryGroup.toLinearIsometryEquiv_apply, ← toLpLin_apply] at hn; rw [hconj, happ]; exact hn

/-- **Orthogonal invariance of UPRE** under `Q ∈ Matrix.orthogonalGroup m ℝ`. -/
theorem upreFunctional_orthogonal_conj {Q : Matrix m m ℝ} (hQ : Q ∈ Matrix.orthogonalGroup m ℝ)
    (H : Matrix m m ℝ) (η : ℝ) (b : EuclideanSpace ℝ m) :
    upreFunctional (Q * H * Qᵀ) η (Q.toEuclideanLin b) = upreFunctional H η b := by
  rw [upreFunctional_def, upreFunctional_def, norm_one_sub_orthogonal_conj hQ,
    trace_orthogonal_conj hQ]

/-- **Orthogonal invariance of GCV** under `Q ∈ Matrix.orthogonalGroup m ℝ`. -/
theorem gcvFunctional_orthogonal_conj {Q : Matrix m m ℝ} (hQ : Q ∈ Matrix.orthogonalGroup m ℝ)
    (H : Matrix m m ℝ) (b : EuclideanSpace ℝ m) :
    gcvFunctional (Q * H * Qᵀ) (Q.toEuclideanLin b) = gcvFunctional H b := by
  rw [gcvFunctional_def, gcvFunctional_def, norm_one_sub_orthogonal_conj hQ, smootherEffDof_def,
    smootherEffDof_def, trace_orthogonal_conj hQ]
end SmootherMetrics
end PaperLib.Matrix

/-! ### 2. Isotropic white-noise moments & 3. UPRE exact risk decomposition -/

namespace PaperLib.ProbabilityTheory
open _root_.ProbabilityTheory
section WhiteNoise
variable {Ω m : Type*} [MeasurableSpace Ω] [Fintype m] [DecidableEq m]

/-- A random vector `e : Ω → EuclideanSpace ℝ m` is *isotropic white noise* of level `η : ℝ` under
`P` if `IsProbabilityMeasure P`, `MemLp e 2 P`, `∫ ω, e ω ∂P = 0`, and
`TauCeti.covMatrix (P.map e) = (η ^ 2) • 1`. -/
def IsIsotropicWhiteNoise (P : Measure Ω) (e : Ω → EuclideanSpace ℝ m) (η : ℝ) : Prop :=
  IsProbabilityMeasure P ∧ MemLp e 2 P ∧ (∫ ω, e ω ∂P = 0) ∧
    TauCeti.covMatrix (P.map e) = (η ^ 2) • (1 : Matrix m m ℝ)

theorem isIsotropicWhiteNoise_def (P : Measure Ω) (e : Ω → EuclideanSpace ℝ m) (η : ℝ) :
    IsIsotropicWhiteNoise P e η ↔ IsProbabilityMeasure P ∧ MemLp e 2 P ∧ (∫ ω, e ω ∂P = 0) ∧
      TauCeti.covMatrix (P.map e) = (η ^ 2) • (1 : Matrix m m ℝ) := Iff.rfl

theorem isIsotropicWhiteNoise_iff {P : Measure Ω} {e : Ω → EuclideanSpace ℝ m}
    {η : ℝ} : IsIsotropicWhiteNoise P e η ↔ IsProbabilityMeasure P ∧ MemLp e 2 P ∧
      (∫ ω, e ω ∂P = 0) ∧ TauCeti.covMatrix (P.map e) = (η ^ 2) • (1 : Matrix m m ℝ) := Iff.rfl

/-- Coordinate-covariance characterization of `PaperLib.ProbabilityTheory.IsIsotropicWhiteNoise`. -/
theorem isIsotropicWhiteNoise_iff_covariance_eval {P : Measure Ω} {e : Ω → EuclideanSpace ℝ m}
    {η : ℝ} : IsIsotropicWhiteNoise P e η ↔ IsProbabilityMeasure P ∧ MemLp e 2 P ∧
      (∫ ω, e ω ∂P = 0) ∧
      ∀ i j : m, cov[fun ω ↦ e ω i, fun ω ↦ e ω j; P] = if i = j then η ^ 2 else 0 := by
  rw [isIsotropicWhiteNoise_def]
  refine and_congr_right fun _ ↦ and_congr_right fun he ↦ and_congr_right fun _ ↦ ?_
  rw [← Matrix.ext_iff]; refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  rw [TauCeti.covMatrix_apply,
    covariance_map_fun (by fun_prop) (by fun_prop) he.aestronglyMeasurable.aemeasurable,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_boole]

/-- **Unconditional canonical Gaussian instantiation** on `multivariateGaussian 0 ((η ^ 2) • 1)`. -/
theorem isIsotropicWhiteNoise_id_multivariateGaussian (η : ℝ) :
    IsIsotropicWhiteNoise (multivariateGaussian 0 ((η ^ 2) • (1 : Matrix m m ℝ))) id η := by
  refine ⟨inferInstance, IsGaussian.memLp_two_id, integral_id_multivariateGaussian, ?_⟩
  rw [Measure.map_id, TauCeti.Probability.covMatrix_multivariateGaussian 0
    (Matrix.PosSemidef.one.smul (sq_nonneg η))]

omit [DecidableEq m] in
private lemma prob_and_memLp_of_hasLaw_gaussian {P : Measure Ω} {X : Ω → EuclideanSpace ℝ m}
    {ν : Measure (EuclideanSpace ℝ m)} [IsProbabilityMeasure ν] [IsGaussian ν]
    (hX : HasLaw X ν P) : IsProbabilityMeasure P ∧ MemLp X 2 P :=
  ⟨⟨by rw [← Set.preimage_univ (f := X), ← Measure.map_apply_of_aemeasurable hX.aemeasurable .univ,
        hX.map_eq, measure_univ]⟩,
    (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mp
      (hX.map_eq.symm ▸ IsGaussian.memLp_two_id)⟩

/-- Transfer of `IsIsotropicWhiteNoise` along `HasLaw e (multivariateGaussian 0 ((η ^ 2) • 1)) P`.
-/
theorem isIsotropicWhiteNoise_of_hasLaw_multivariateGaussian {P : Measure Ω}
    {e : Ω → EuclideanSpace ℝ m} {η : ℝ}
    (he : HasLaw e (multivariateGaussian 0 ((η ^ 2) • (1 : Matrix m m ℝ))) P) :
    IsIsotropicWhiteNoise P e η := by
  obtain ⟨hprob, hmem⟩ := prob_and_memLp_of_hasLaw_gaussian he
  refine ⟨hprob, hmem, TauCeti.Probability.integral_of_hasLaw_multivariateGaussian he, ?_⟩
  rw [he.map_eq, TauCeti.Probability.covMatrix_multivariateGaussian 0
    (Matrix.PosSemidef.one.smul (sq_nonneg η))]

/-- **Unconditional scaled standard-Gaussian instantiation** for `fun ω ↦ η • Z ω`. -/
theorem isIsotropicWhiteNoise_smul_of_hasLaw_stdGaussian {P : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ m} (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ m)) P) (η : ℝ) :
    IsIsotropicWhiteNoise P (fun ω ↦ η • Z ω) η := by
  obtain ⟨hprob, hZ_mem⟩ := prob_and_memLp_of_hasLaw_gaussian hZ
  rw [isIsotropicWhiteNoise_iff_covariance_eval]
  refine ⟨hprob, hZ_mem.const_smul η, ?_, fun i j ↦ ?_⟩
  · rw [integral_smul, hZ.integral_eq, integral_id_stdGaussian, smul_zero]
  · simp only [PiLp.smul_apply, smul_eq_mul]
    rw [covariance_const_mul_left, covariance_const_mul_right,
      ← covariance_map_fun (X := fun z : EuclideanSpace ℝ m ↦ z i)
        (Y := fun z : EuclideanSpace ℝ m ↦ z j) (by fun_prop) (by fun_prop) hZ.aemeasurable,
      hZ.map_eq, ← multivariateGaussian_zero_one,
      covariance_eval_multivariateGaussian Matrix.PosSemidef.one, Matrix.one_apply]
    split_ifs <;> ring

namespace IsIsotropicWhiteNoise
variable {P : Measure Ω} {e : Ω → EuclideanSpace ℝ m} {η : ℝ}

private lemma norm_toEuclideanLin_sq_eq_inner {p : Type*} [Fintype p] (L : Matrix p m ℝ)
    (x : EuclideanSpace ℝ m) : ‖L.toEuclideanLin x‖ ^ 2 = ⟪(Lᵀ * L).toEuclideanLin x, x⟫ := by
  classical
  have hmul : Lᴴ.toEuclideanLin (L.toEuclideanLin x) = (Lᵀ * L).toEuclideanLin x :=
    (WithLp.ofLp_injective 2) (by simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec])
  rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hmul]

/-- **Linear-image second moment**: `∫ ω, ‖L.toEuclideanLin (e ω)‖ ^ 2 ∂P = η ^ 2 * (Lᵀ * L).trace`.
-/
theorem integral_norm_toEuclideanLin_sq_eq {p : Type*} [Fintype p]
    (h : IsIsotropicWhiteNoise P e η) (L : Matrix p m ℝ) :
    ∫ ω, ‖L.toEuclideanLin (e ω)‖ ^ 2 ∂P = η ^ 2 * (Lᵀ * L).trace := by
  have := h.1
  have hquad :=
    TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix_map h.2.1 (Lᵀ * L)
  simp only [h.2.2.1, sub_zero, h.2.2.2, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
    smul_eq_mul] at hquad
  simp_rw [norm_toEuclideanLin_sq_eq_inner L]; exact hquad

/-- **Euclidean norm second moment**: `∫ ω, ‖e ω‖ ^ 2 ∂P = (Fintype.card m : ℝ) * η ^ 2`. -/
theorem integral_norm_sq_eq (h : IsIsotropicWhiteNoise P e η) :
    ∫ ω, ‖e ω‖ ^ 2 ∂P = (Fintype.card m : ℝ) * η ^ 2 := by
  have h1 := h.integral_norm_toEuclideanLin_sq_eq (1 : Matrix m m ℝ)
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.transpose_one,
    Matrix.mul_one, Matrix.trace_one] at h1; linarith

/-- **Euclidean norm first-moment bound**: `∫ ω, ‖e ω‖ ∂P ≤ |η| * Real.sqrt (Fintype.card m)`. -/
theorem integral_norm_le_sqrt (h : IsIsotropicWhiteNoise P e η) :
    ∫ ω, ‖e ω‖ ∂P ≤ |η| * Real.sqrt (Fintype.card m) := by
  have := h.1; set μ := ∫ ω, ‖e ω‖ ∂P
  have hf2 : Integrable (fun ω ↦ ‖e ω‖ ^ 2) P := h.2.1.norm.integrable_sq
  have hlin : Integrable (fun ω ↦ 2 * μ * ‖e ω‖) P :=
    (h.2.1.norm.integrable one_le_two).const_mul (2 * μ)
  have hsub : Integrable (fun ω ↦ ‖e ω‖ ^ 2 - 2 * μ * ‖e ω‖) P := hf2.sub hlin
  have hexpand : ∫ ω, (‖e ω‖ - μ) ^ 2 ∂P = (∫ ω, ‖e ω‖ ^ 2 ∂P) - μ ^ 2 := by
    rw [show (fun ω ↦ (‖e ω‖ - μ) ^ 2) = fun ω ↦ (‖e ω‖ ^ 2 - 2 * μ * ‖e ω‖) + μ ^ 2 by ext; ring,
      integral_add hsub (integrable_const _), integral_sub hf2 hlin, integral_const_mul,
      integral_const, probReal_univ, one_smul]; ring
  have hsq : μ ^ 2 ≤ (|η| * Real.sqrt (Fintype.card m)) ^ 2 := by
    rw [mul_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm, ← h.integral_norm_sq_eq]
    linarith [integral_nonneg (μ := P) fun ω ↦ sq_nonneg (‖e ω‖ - μ)]
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- Nonnegative-`η` specialization of `integral_norm_le_sqrt`. -/
theorem integral_norm_le_sqrt_of_nonneg (h : IsIsotropicWhiteNoise P e η) (hη : 0 ≤ η) :
    ∫ ω, ‖e ω‖ ∂P ≤ η * Real.sqrt (Fintype.card m) := by
  simpa only [abs_of_nonneg hη] using h.integral_norm_le_sqrt

private lemma trace_one_sub_transpose_mul_self (H : Matrix m m ℝ) :
    ((1 - H)ᵀ * (1 - H)).trace = (Fintype.card m : ℝ) - 2 * H.trace + (Hᵀ * H).trace := by
  have hexp : (1 - H)ᵀ * (1 - H) = 1 - H - Hᵀ + Hᵀ * H := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one]; abel
  rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one,
    Matrix.trace_transpose]; ring

/-- **Filtered residual noise second moment** for any `H : Matrix m m ℝ`. -/
theorem integral_norm_one_sub_toEuclideanLin_sq_eq (h : IsIsotropicWhiteNoise P e η)
    (H : Matrix m m ℝ) : ∫ ω, ‖(1 - H).toEuclideanLin (e ω)‖ ^ 2 ∂P =
      η ^ 2 * ((Fintype.card m : ℝ) - 2 * H.trace + (Hᵀ * H).trace) := by
  rw [h.integral_norm_toEuclideanLin_sq_eq (1 - H), trace_one_sub_transpose_mul_self]

/-- Symmetric-smoother specialization of `integral_norm_one_sub_toEuclideanLin_sq_eq`. -/
theorem integral_norm_one_sub_toEuclideanLin_sq_eq_of_transpose_eq
    (h : IsIsotropicWhiteNoise P e η) {H : Matrix m m ℝ} (hH : Hᵀ = H) :
    ∫ ω, ‖(1 - H).toEuclideanLin (e ω)‖ ^ 2 ∂P =
      η ^ 2 * ((Fintype.card m : ℝ) - 2 * H.trace + (H ^ 2).trace) := by
  rw [h.integral_norm_one_sub_toEuclideanLin_sq_eq, hH, ← pow_two H]

/-- **Sharp filtered-noise equality characterization** when `η ≠ 0`. -/
theorem integral_norm_one_sub_toEuclideanLin_sq_eq_iff (h : IsIsotropicWhiteNoise P e η)
    (hη : η ≠ 0) (H : Matrix m m ℝ) : ∫ ω, ‖(1 - H).toEuclideanLin (e ω)‖ ^ 2 ∂P =
      η ^ 2 * ((Fintype.card m : ℝ) - H.trace) ↔ (Hᵀ * H).trace = H.trace := by
  rw [h.integral_norm_one_sub_toEuclideanLin_sq_eq, mul_eq_mul_left_iff]
  refine ⟨fun hdisj ↦ ?_, fun _ ↦ Or.inl (by linarith)⟩
  rcases hdisj with heq | h0; · linarith
  · exact absurd h0 (pow_ne_zero 2 hη)

/-- Orthogonal projectors (`Hᵀ = H` and `H * H = H`) satisfy the naive residual-dof formula. -/
theorem integral_norm_one_sub_toEuclideanLin_sq_of_isProjector (h : IsIsotropicWhiteNoise P e η)
    {H : Matrix m m ℝ} (hSymm : Hᵀ = H) (hIdem : H * H = H) :
    ∫ ω, ‖(1 - H).toEuclideanLin (e ω)‖ ^ 2 ∂P = η ^ 2 * ((Fintype.card m : ℝ) - H.trace) := by
  rw [h.integral_norm_one_sub_toEuclideanLin_sq_eq, hSymm, hIdem]; ring

/-- **Strict filtered-noise shrinkage** when `Hᵀ = H`, `(H ^ 2).trace < H.trace`, and `η ≠ 0`. -/
theorem integral_norm_one_sub_toEuclideanLin_sq_lt (h : IsIsotropicWhiteNoise P e η)
    {H : Matrix m m ℝ} (hSymm : Hᵀ = H) (htr : (H ^ 2).trace < H.trace) (hη : η ≠ 0) :
    ∫ ω, ‖(1 - H).toEuclideanLin (e ω)‖ ^ 2 ∂P < η ^ 2 * ((Fintype.card m : ℝ) - H.trace) := by
  rw [h.integral_norm_one_sub_toEuclideanLin_sq_eq_of_transpose_eq hSymm]
  exact mul_lt_mul_of_pos_left (by linarith) (sq_pos_of_ne_zero hη)

private lemma one_sub_toEuclideanLin_apply (H : Matrix m m ℝ) (x : EuclideanSpace ℝ m) :
    (1 - H).toEuclideanLin x = x - H.toEuclideanLin x := by ext i; simp [Matrix.toLpLin_apply]

private lemma integral_norm_add_toEuclideanLin_sq {p : Type*} [Fintype p]
    (h : IsIsotropicWhiteNoise P e η) (u : EuclideanSpace ℝ p) (L : Matrix p m ℝ) :
    Integrable (fun ω ↦ ‖u + L.toEuclideanLin (e ω)‖ ^ 2) P ∧
      ∫ ω, ‖u + L.toEuclideanLin (e ω)‖ ^ 2 ∂P = ‖u‖ ^ 2 + η ^ 2 * (Lᵀ * L).trace := by
  have := h.1; set v : Ω → EuclideanSpace ℝ p := fun ω ↦ L.toEuclideanLin (e ω)
  have hv_lp : MemLp v 2 P := (L.toEuclideanLin.toContinuousLinearMap).comp_memLp' h.2.1
  have huv : MemLp (fun ω ↦ u + v ω) 2 P := (memLp_const u).add hv_lp
  refine ⟨(memLp_two_iff_integrable_sq_norm huv.aestronglyMeasurable).mp huv, ?_⟩
  have hv_sq : Integrable (fun ω ↦ ‖v ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hv_lp.aestronglyMeasurable).mp hv_lp
  have hv_int : Integrable v P := hv_lp.integrable one_le_two
  have hlin_int : Integrable (fun ω ↦ 2 * ⟪u, v ω⟫) P := (hv_int.const_inner u).const_mul 2
  have hsum_int : Integrable (fun ω ↦ ‖u‖ ^ 2 + 2 * ⟪u, v ω⟫) P :=
    (integrable_const _).add hlin_int
  have hv_mean : ∫ ω, v ω ∂P = 0 := by
    simpa [v, h.2.2.1] using
      (L.toEuclideanLin.toContinuousLinearMap).integral_comp_comm (h.2.1.integrable one_le_two)
  rw [show (fun ω ↦ ‖u + v ω‖ ^ 2) = fun ω ↦ (‖u‖ ^ 2 + 2 * ⟪u, v ω⟫) + ‖v ω‖ ^ 2 by
      ext; rw [norm_add_sq_real],
    integral_add hsum_int hv_sq, integral_add (integrable_const _) hlin_int, integral_const,
    probReal_univ, one_smul, integral_const_mul, integral_inner hv_int, hv_mean, inner_zero_right,
    mul_zero, add_zero, h.integral_norm_toEuclideanLin_sq_eq L]

/-- **Expected squared prediction error decomposition** for arbitrary `H : Matrix m m ℝ`. -/
theorem integral_norm_sub_toEuclideanLin_add_sq_eq (h : IsIsotropicWhiteNoise P e η)
    (H : Matrix m m ℝ) (b_bar : EuclideanSpace ℝ m) :
    ∫ ω, ‖b_bar - H.toEuclideanLin (b_bar + e ω)‖ ^ 2 ∂P =
      ‖(1 - H).toEuclideanLin b_bar‖ ^ 2 + η ^ 2 * (Hᵀ * H).trace := by
  have hpt (ω : Ω) : b_bar - H.toEuclideanLin (b_bar + e ω) =
      (1 - H).toEuclideanLin b_bar + (-H).toEuclideanLin (e ω) := by
    rw [map_add, one_sub_toEuclideanLin_apply, map_neg, LinearMap.neg_apply]; abel
  simp_rw [hpt]
  rw [(h.integral_norm_add_toEuclideanLin_sq ((1 - H).toEuclideanLin b_bar) (-H)).2,
    Matrix.transpose_neg, neg_mul_neg]

/-- Symmetric-smoother specialization of `integral_norm_sub_toEuclideanLin_add_sq_eq`. -/
theorem integral_norm_sub_toEuclideanLin_add_sq_eq_of_transpose_eq
    (h : IsIsotropicWhiteNoise P e η) {H : Matrix m m ℝ} (hH : Hᵀ = H)
    (b_bar : EuclideanSpace ℝ m) : ∫ ω, ‖b_bar - H.toEuclideanLin (b_bar + e ω)‖ ^ 2 ∂P =
      ‖(1 - H).toEuclideanLin b_bar‖ ^ 2 + η ^ 2 * (H ^ 2).trace := by
  rw [h.integral_norm_sub_toEuclideanLin_add_sq_eq, hH, ← pow_two H]

/-- **Expected squared residual norm decomposition** for arbitrary `H : Matrix m m ℝ`. -/
theorem integral_norm_add_sub_toEuclideanLin_sq_eq (h : IsIsotropicWhiteNoise P e η)
    (H : Matrix m m ℝ) (b_bar : EuclideanSpace ℝ m) :
    ∫ ω, ‖(b_bar + e ω) - H.toEuclideanLin (b_bar + e ω)‖ ^ 2 ∂P =
      ‖(1 - H).toEuclideanLin b_bar‖ ^ 2 + η ^ 2 * (Hᵀ * H).trace -
        2 * η ^ 2 * H.trace + η ^ 2 * (Fintype.card m : ℝ) := by
  have hpt (ω : Ω) : (b_bar + e ω) - H.toEuclideanLin (b_bar + e ω) =
      (1 - H).toEuclideanLin b_bar + (1 - H).toEuclideanLin (e ω) := by
    rw [← one_sub_toEuclideanLin_apply, map_add]
  simp_rw [hpt]
  rw [(h.integral_norm_add_toEuclideanLin_sq ((1 - H).toEuclideanLin b_bar) (1 - H)).2,
    trace_one_sub_transpose_mul_self]; ring

/-- Symmetric-smoother specialization of `integral_norm_add_sub_toEuclideanLin_sq_eq`. -/
theorem integral_norm_add_sub_toEuclideanLin_sq_eq_of_transpose_eq
    (h : IsIsotropicWhiteNoise P e η) {H : Matrix m m ℝ} (hH : Hᵀ = H)
    (b_bar : EuclideanSpace ℝ m) : ∫ ω, ‖(b_bar + e ω) - H.toEuclideanLin (b_bar + e ω)‖ ^ 2 ∂P =
      ‖(1 - H).toEuclideanLin b_bar‖ ^ 2 + η ^ 2 * (H ^ 2).trace -
        2 * η ^ 2 * H.trace + η ^ 2 * (Fintype.card m : ℝ) := by
  rw [h.integral_norm_add_sub_toEuclideanLin_sq_eq, hH, ← pow_two H]

/-- **Exact unbiasedness of Mallows' UPRE** for any `H : Matrix m m ℝ` and signal `b_bar`. -/
theorem integral_upreFunctional_add_eq (h : IsIsotropicWhiteNoise P e η) (H : Matrix m m ℝ)
    (b_bar : EuclideanSpace ℝ m) : ∫ ω, PaperLib.Matrix.upreFunctional H η (b_bar + e ω) ∂P =
      ∫ ω, ‖b_bar - H.toEuclideanLin (b_bar + e ω)‖ ^ 2 ∂P := by
  have := h.1
  obtain ⟨hint, hval⟩ :=
    h.integral_norm_add_toEuclideanLin_sq ((1 - H).toEuclideanLin b_bar) (1 - H)
  have hupre : (fun ω ↦ PaperLib.Matrix.upreFunctional H η (b_bar + e ω)) =
      fun ω ↦ ‖(1 - H).toEuclideanLin b_bar + (1 - H).toEuclideanLin (e ω)‖ ^ 2 +
        (2 * η ^ 2 * H.trace - η ^ 2 * (Fintype.card m : ℝ)) := by
    ext ω; rw [PaperLib.Matrix.upreFunctional_def, map_add]; ring
  rw [hupre, integral_add hint (integrable_const _), integral_const, probReal_univ, one_smul, hval,
    trace_one_sub_transpose_mul_self, h.integral_norm_sub_toEuclideanLin_add_sq_eq]; ring

/-- **Exact expectation of `PaperLib.Matrix.gcvTildeFunctional`** under
`IsIsotropicWhiteNoise P e η`. -/
theorem integral_gcvTildeFunctional_add_eq (h : IsIsotropicWhiteNoise P e η) (H : Matrix m m ℝ)
    (b_bar : EuclideanSpace ℝ m) :
    ∫ ω, PaperLib.Matrix.gcvTildeFunctional H (b_bar + e ω) ∂P =
      PaperLib.Matrix.expectedGcvProxy H η b_bar := by
  have hfun : (fun ω ↦ PaperLib.Matrix.gcvTildeFunctional H (b_bar + e ω)) =
      fun ω ↦ ((Fintype.card m : ℝ) / (PaperLib.Matrix.smootherEffDof H) ^ 2) *
        ‖(1 - H).toEuclideanLin b_bar + (1 - H).toEuclideanLin (e ω)‖ ^ 2 := by
    ext ω; rw [PaperLib.Matrix.gcvTildeFunctional_def, map_add, div_mul_eq_mul_div]
  rw [hfun, integral_const_mul, (h.integral_norm_add_toEuclideanLin_sq _ (1 - H)).2,
    trace_one_sub_transpose_mul_self, PaperLib.Matrix.expectedGcvProxy_def]; ring
end IsIsotropicWhiteNoise
end WhiteNoise
end PaperLib.ProbabilityTheory

/-! ### 4. Wahba leaving-out-one, Golub–Heath–Wahba DFT circulant identity & Craven–Wahba -/

namespace PaperLib.Matrix
open _root_.Matrix
section ImputedLoo
variable {m : Type*} [Fintype m] [DecidableEq m]

private lemma toEuclideanLin_single_one_apply (H : Matrix m m ℝ) (i j : m) :
    (H.toEuclideanLin (EuclideanSpace.single i 1)) j = H j i := by
  simp [toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single]

/-- Fixed-point characterization of the `i`-th imputed datum for a linear smoother `H`. -/
theorem imputed_loo_eq_iff_mul_sub (H : Matrix m m ℝ) (b : EuclideanSpace ℝ m) (i : m)
    (b_hat : ℝ) : b_hat = (H.toEuclideanLin (b + (b_hat - b i) • EuclideanSpace.single i 1)) i ↔
      (1 - H i i) * (b i - b_hat) = b i - (H.toEuclideanLin b) i := by
  rw [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    toEuclideanLin_single_one_apply]; constructor <;> intro h <;> linarith

/-- **Imputed linear-smoother leaving-out-one unique existence** when `H i i ≠ 1`. -/
theorem existsUnique_imputed_loo (H : Matrix m m ℝ) (b : EuclideanSpace ℝ m) {i : m}
    (hH : H i i ≠ 1) :
    ∃! b_hat : ℝ, b_hat = (H.toEuclideanLin (b + (b_hat - b i) • EuclideanSpace.single i 1)) i := by
  have h1 : 1 - H i i ≠ 0 := sub_ne_zero.mpr hH.symm
  refine ⟨b i - (b i - (H.toEuclideanLin b) i) / (1 - H i i), ?_, fun y hy ↦ ?_⟩
  · dsimp only; rw [imputed_loo_eq_iff_mul_sub]; field_simp [h1]; ring
  · have hdiv : b i - y = (b i - (H.toEuclideanLin b) i) / (1 - H i i) :=
      (eq_div_iff h1).mpr (by linarith [(imputed_loo_eq_iff_mul_sub H b i y).mp hy])
    linarith

/-- **Imputed linear-smoother leaving-out-one residual shortcut** when `H i i ≠ 1`. -/
theorem sub_eq_div_of_imputed_loo (H : Matrix m m ℝ) (b : EuclideanSpace ℝ m) {i : m}
    (hH : H i i ≠ 1) {b_hat : ℝ}
    (hb : b_hat = (H.toEuclideanLin (b + (b_hat - b i) • EuclideanSpace.single i 1)) i) :
    b i - b_hat = (b i - (H.toEuclideanLin b) i) / (1 - H i i) :=
  (eq_div_iff (sub_ne_zero.mpr hH.symm)).mpr
    (by linarith [(imputed_loo_eq_iff_mul_sub H b i b_hat).mp hb])

/-- Mean squared imputed leave-one-out residual equals `ocvFunctional H b`. -/
theorem sum_imputed_loo_sq_eq_ocvFunctional (H : Matrix m m ℝ) (b : EuclideanSpace ℝ m)
    (hH : ∀ i : m, H i i ≠ 1) {b_hat : m → ℝ}
    (hb : ∀ i : m,
      b_hat i = (H.toEuclideanLin (b + (b_hat i - b i) • EuclideanSpace.single i 1)) i) :
    (Fintype.card m : ℝ)⁻¹ * ∑ i : m, (b i - b_hat i) ^ 2 = ocvFunctional H b := by
  rw [ocvFunctional_def]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [sub_eq_div_of_imputed_loo H b (hH i) (hb i)]
end ImputedLoo

section TikhonovLooDiag
/-- For `lam ≠ 0`, every diagonal leverage entry `(A * A.dampedTikhonovMatrix lam) i i` is `< 1`. -/
theorem mul_dampedTikhonovMatrix_diag_lt_one {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {lam : ℝ} (hlam : lam ≠ 0) (i : m) :
    (A * A.dampedTikhonovMatrix lam) i i < 1 := by
  classical
  set M : Matrix m m ℝ := A * Aᴴ + ((lam ^ 2 : ℝ) : ℝ) • 1
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_ne_zero hlam
  have hpos : M.PosDef := posDef_self_mul_conjTranspose_add_smul_one A hlam2
  have hMM_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hpos.isUnit)
  have hres : 1 - A * A.dampedTikhonovMatrix lam = (lam ^ 2) • M⁻¹ := by
    rw [dampedTikhonovMatrix_eq_conjTranspose_mul_inv A hlam, ← Matrix.mul_assoc]
    calc 1 - A * Aᴴ * M⁻¹ = M * M⁻¹ - A * Aᴴ * M⁻¹ := by rw [hMM_inv]
      _ = (M - A * Aᴴ) * M⁻¹ := (Matrix.sub_mul M (A * Aᴴ) M⁻¹).symm
      _ = (lam ^ 2) • M⁻¹ := by simp [M]
  have hentry := congrArg (fun X : Matrix m m ℝ ↦ X i i) hres
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul] at hentry
  linarith [mul_pos hlam2 (hpos.inv.diag_pos (i := i))]
end TikhonovLooDiag

section TikhonovLoo
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Leave-one-out squared-parameter Tikhonov objective omitting datum `i : m`. -/
@[expose]
noncomputable def tikhonovLooObjective (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (i : m) (x : EuclideanSpace ℝ n) : ℝ :=
  (∑ j ∈ Finset.univ.erase i, (b j - (A.toEuclideanLin x) j) ^ 2) + lam ^ 2 * ‖x‖ ^ 2

theorem tikhonovLooObjective_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ) (i : m)
    (x : EuclideanSpace ℝ n) : tikhonovLooObjective A b lam i x =
      (∑ j ∈ Finset.univ.erase i, (b j - (A.toEuclideanLin x) j) ^ 2) + lam ^ 2 * ‖x‖ ^ 2 := rfl

/-- Closed-form leave-one-out damped Tikhonov solution omitting datum `i : m`. -/
@[expose]
noncomputable def dampedTikhonovLooSol (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (i : m) : EuclideanSpace ℝ n := (A.dampedTikhonovMatrix lam).toEuclideanLin
    (b + (-((b i - (A.toEuclideanLin ((A.dampedTikhonovMatrix lam).toEuclideanLin b)) i) /
      (1 - (A * A.dampedTikhonovMatrix lam) i i))) • EuclideanSpace.single i 1)

theorem dampedTikhonovLooSol_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ) (i : m) :
    dampedTikhonovLooSol A b lam i = (A.dampedTikhonovMatrix lam).toEuclideanLin
      (b + (-((b i - (A.toEuclideanLin ((A.dampedTikhonovMatrix lam).toEuclideanLin b)) i) /
        (1 - (A * A.dampedTikhonovMatrix lam) i i))) • EuclideanSpace.single i 1) := rfl

/-- Shortcut residual formula for `PaperLib.Matrix.dampedTikhonovLooSol` when `lam ≠ 0`. -/
theorem sub_toEuclideanLin_dampedTikhonovLooSol (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    {lam : ℝ} (hlam : lam ≠ 0) (i : m) :
    b i - (A.toEuclideanLin (dampedTikhonovLooSol A b lam i)) i =
      (b i - (A.toEuclideanLin ((A.dampedTikhonovMatrix lam).toEuclideanLin b)) i) /
        (1 - (A * A.dampedTikhonovMatrix lam) i i) := by
  have h1 : 1 - (A * A.dampedTikhonovMatrix lam) i i ≠ 0 :=
    sub_ne_zero.mpr (mul_dampedTikhonovMatrix_diag_lt_one A hlam i).ne'
  have hmul (v : EuclideanSpace ℝ m) :
      A.toEuclideanLin ((A.dampedTikhonovMatrix lam).toEuclideanLin v) =
        (A * A.dampedTikhonovMatrix lam).toEuclideanLin v := by
    simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  rw [dampedTikhonovLooSol_def, hmul, hmul b, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, toEuclideanLin_single_one_apply]; field_simp [h1]; ring

/-- Imputed fixed-point representation of `PaperLib.Matrix.dampedTikhonovLooSol` when `lam ≠ 0`. -/
theorem dampedTikhonovLooSol_fixedPoint (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    {lam : ℝ} (hlam : lam ≠ 0) (i : m) :
    let x_loo := dampedTikhonovLooSol A b lam i
    x_loo = (A.dampedTikhonovMatrix lam).toEuclideanLin
      (b + ((A.toEuclideanLin x_loo) i - b i) • EuclideanSpace.single i 1) := by
  intro x_loo; have hres := sub_toEuclideanLin_dampedTikhonovLooSol A b hlam i
  have hscalar : (A.toEuclideanLin x_loo) i - b i =
      -((b i - (A.toEuclideanLin ((A.dampedTikhonovMatrix lam).toEuclideanLin b)) i) /
        (1 - (A * A.dampedTikhonovMatrix lam) i i)) := by linarith
  rw [hscalar, ← dampedTikhonovLooSol_def]

/-- Exact quadratic excess identity for `PaperLib.Matrix.tikhonovLooObjective`. -/
theorem tikhonovLooObjective_sub_dampedTikhonovLooSol (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    {lam : ℝ} (hlam : lam ≠ 0) (i : m) (x : EuclideanSpace ℝ n) :
    let x_loo := dampedTikhonovLooSol A b lam i
    tikhonovLooObjective A b lam i x - tikhonovLooObjective A b lam i x_loo =
      (∑ j ∈ Finset.univ.erase i, ((A.toEuclideanLin (x - x_loo)) j) ^ 2) +
        lam ^ 2 * ‖x - x_loo‖ ^ 2 := by
  intro x_loo
  let b_imp : EuclideanSpace ℝ m :=
    b + ((A.toEuclideanLin x_loo) i - b i) • EuclideanSpace.single i 1
  have hx_imp : x_loo = (A.dampedTikhonovMatrix lam).toEuclideanLin b_imp :=
    dampedTikhonovLooSol_fixedPoint A b hlam i
  have hnorm_split (y : EuclideanSpace ℝ n) :
      ‖b_imp - A.toEuclideanLin y‖ ^ 2 + lam ^ 2 * ‖y‖ ^ 2 = tikhonovLooObjective A b lam i y +
        ((A.toEuclideanLin x_loo) i - (A.toEuclideanLin y) i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
      show b_imp i = (A.toEuclideanLin x_loo) i by simp [b_imp, EuclideanSpace.single]]
    have hsum : ∑ j ∈ Finset.univ.erase i, (b_imp j - (A.toEuclideanLin y) j) ^ 2 =
        ∑ j ∈ Finset.univ.erase i, (b j - (A.toEuclideanLin y) j) ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by simp [b_imp, EuclideanSpace.single,
        (Finset.mem_erase.mp hj).1]
    rw [hsum, tikhonovLooObjective_def]; ring
  have hexcess := dampedTikhonovObjective_sub_dampedTikhonovMatrix A b_imp hlam x
  dsimp only at hexcess
  rw [← hx_imp, hnorm_split x, hnorm_split x_loo, sub_self, zero_pow two_ne_zero,
    add_zero] at hexcess
  have hdiff_split : ‖A.toEuclideanLin (x - x_loo)‖ ^ 2 = ((A.toEuclideanLin (x - x_loo)) i) ^ 2 +
      ∑ j ∈ Finset.univ.erase i, ((A.toEuclideanLin (x - x_loo)) j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [Real.norm_eq_abs, sq_abs]
  have hi_sq : ((A.toEuclideanLin x_loo) i - (A.toEuclideanLin x) i) ^ 2 =
      ((A.toEuclideanLin (x - x_loo)) i) ^ 2 := by rw [map_sub, PiLp.sub_apply]; ring
  linarith

/-- **Global optimality of `PaperLib.Matrix.dampedTikhonovLooSol`** for `lam ≠ 0`. -/
theorem isLeast_tikhonovLooObjective (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) {lam : ℝ}
    (hlam : lam ≠ 0) (i : m) : IsLeast (Set.range (tikhonovLooObjective A b lam i))
      (tikhonovLooObjective A b lam i (dampedTikhonovLooSol A b lam i)) := by
  refine ⟨⟨dampedTikhonovLooSol A b lam i, rfl⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hex := tikhonovLooObjective_sub_dampedTikhonovLooSol A b hlam i x; dsimp only at hex
  have hsum : 0 ≤ ∑ j ∈ Finset.univ.erase i,
      ((A.toEuclideanLin (x - dampedTikhonovLooSol A b lam i)) j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hpen : 0 ≤ lam ^ 2 * ‖x - dampedTikhonovLooSol A b lam i‖ ^ 2 := by positivity
  linarith

/-- Uniqueness characterization of the leave-one-out Tikhonov minimizer. -/
theorem forall_tikhonovLooObjective_le_iff (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) {lam : ℝ}
    (hlam : lam ≠ 0) (i : m) (x : EuclideanSpace ℝ n) :
    (∀ y : EuclideanSpace ℝ n,
        tikhonovLooObjective A b lam i x ≤ tikhonovLooObjective A b lam i y) ↔
      x = dampedTikhonovLooSol A b lam i := by
  set x_loo := dampedTikhonovLooSol A b lam i
  refine ⟨fun hmin ↦ ?_, fun hx y ↦ hx ▸ (isLeast_tikhonovLooObjective A b hlam i).2 ⟨y, rfl⟩⟩
  have hex := tikhonovLooObjective_sub_dampedTikhonovLooSol A b hlam i x; dsimp only at hex
  have hsum : 0 ≤ ∑ j ∈ Finset.univ.erase i, ((A.toEuclideanLin (x - x_loo)) j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hpen_eq : ‖x - x_loo‖ ^ 2 = 0 := by
    nlinarith [hmin x_loo, sq_pos_of_ne_zero hlam, sq_nonneg ‖x - x_loo‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hpen_eq))

/-- **Wahba's variational Tikhonov leaving-out-one theorem** for `lam ≠ 0`. -/
theorem wahba_tikhonov_leaving_out_one (A : Matrix m n ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (b : EuclideanSpace ℝ m) (i : m) : (A * A.dampedTikhonovMatrix lam) i i < 1 ∧
      ∃! x_loo : EuclideanSpace ℝ n,
        (∀ y : EuclideanSpace ℝ n,
          (∑ j ∈ Finset.univ.erase i, (b j - (A.toEuclideanLin x_loo) j) ^ 2) +
              lam ^ 2 * ‖x_loo‖ ^ 2 ≤
            (∑ j ∈ Finset.univ.erase i, (b j - (A.toEuclideanLin y) j) ^ 2) +
              lam ^ 2 * ‖y‖ ^ 2) ∧
        x_loo = (A.dampedTikhonovMatrix lam).toEuclideanLin
          (b + ((A.toEuclideanLin x_loo) i - b i) • EuclideanSpace.single i 1) ∧
        b i - (A.toEuclideanLin x_loo) i =
          (b i - (A.toEuclideanLin ((A.dampedTikhonovMatrix lam).toEuclideanLin b)) i) /
            (1 - (A * A.dampedTikhonovMatrix lam) i i) := by
  refine ⟨mul_dampedTikhonovMatrix_diag_lt_one A hlam i, dampedTikhonovLooSol A b lam i,
    ⟨fun y ↦ (forall_tikhonovLooObjective_le_iff A b hlam i _).mpr rfl y,
      dampedTikhonovLooSol_fixedPoint A b hlam i,
      sub_toEuclideanLin_dampedTikhonovLooSol A b hlam i⟩, ?_⟩
  rintro x ⟨hmin, -, -⟩; exact (forall_tikhonovLooObjective_le_iff A b hlam i x).mp hmin

/-- Mean squared leave-one-out Tikhonov residual equals
`ocvFunctional (A * A.dampedTikhonovMatrix lam) b`. -/
theorem sum_dampedTikhonovLooSol_sq_eq_ocvFunctional (A : Matrix m n ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) (b : EuclideanSpace ℝ m) :
    (Fintype.card m : ℝ)⁻¹ *
        ∑ i : m, (b i - (A.toEuclideanLin (dampedTikhonovLooSol A b lam i)) i) ^ 2 =
      ocvFunctional (A * A.dampedTikhonovMatrix lam) b := by
  rw [ocvFunctional_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sub_toEuclideanLin_dampedTikhonovLooSol A b hlam i]
  simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
end TikhonovLoo

section UnitaryDFT
/-- The `N × N` unitary discrete Fourier transform matrix over `ℂ`. -/
@[expose] noncomputable def unitaryDFTMatrix (N : ℕ) [NeZero N] : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j : Fin N ↦
    ((Real.sqrt N : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (-((i.val : ZMod N) * (j.val : ZMod N)))

theorem unitaryDFTMatrix_def (N : ℕ) [NeZero N] :
    unitaryDFTMatrix N = Matrix.of fun i j : Fin N ↦
      ((Real.sqrt N : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (-((i.val : ZMod N) * (j.val : ZMod N))) := rfl

@[simp, grind =] theorem unitaryDFTMatrix_apply (N : ℕ) [NeZero N] (i j : Fin N) :
    unitaryDFTMatrix N i j =
      ((Real.sqrt N : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (-((i.val : ZMod N) * (j.val : ZMod N))) := rfl

private lemma fin_val_cast_eq_finEquiv {N : ℕ} [NeZero N] (i : Fin N) :
    (i.val : ZMod N) = ZMod.finEquiv N i := by
  cases N with | zero => exact (NeZero.ne 0 rfl).elim | succ _ => exact Fin.cast_val_eq_self i

private lemma conj_stdAddChar {N : ℕ} [NeZero N] (t : ZMod N) :
    (starRingEnd ℂ) (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj,
    ← AddChar.map_neg_eq_inv]

private lemma sum_stdAddChar_mul_fin {N : ℕ} [NeZero N] (t : ZMod N) :
    ∑ k : Fin N, ZMod.stdAddChar (t * (k.val : ZMod N)) = if t = 0 then (N : ℂ) else 0 := by
  simp_rw [fin_val_cast_eq_finEquiv]
  rw [Fintype.sum_equiv (ZMod.finEquiv N).toEquiv
    (fun k : Fin N ↦ ZMod.stdAddChar (t * (ZMod.finEquiv N) k))
    (fun x : ZMod N ↦ ZMod.stdAddChar (t * x)) fun _ ↦ rfl]
  split_ifs with ht; · simp [ht]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N ht)

private lemma unitaryDFTMatrix_term_mul_conj {N : ℕ} [NeZero N] (i j k : Fin N) :
    unitaryDFTMatrix N i k * star (unitaryDFTMatrix N j k) =
      (N : ℂ)⁻¹ * ZMod.stdAddChar (((j - i).val : ZMod N) * (k.val : ZMod N)) := by
  have h1 : unitaryDFTMatrix N i k * star (unitaryDFTMatrix N j k) =
      (((Real.sqrt N : ℝ) : ℂ)⁻¹ * ((Real.sqrt N : ℝ) : ℂ)⁻¹) *
        (ZMod.stdAddChar (-((i.val : ZMod N) * (k.val : ZMod N))) *
          ZMod.stdAddChar ((j.val : ZMod N) * (k.val : ZMod N))) := by
    rw [unitaryDFTMatrix_apply, unitaryDFTMatrix_apply, star_mul, star_inv₀, Complex.star_def,
      Complex.conj_ofReal, conj_stdAddChar, neg_neg]; ring
  have hsq : ((Real.sqrt N : ℝ) : ℂ)⁻¹ * ((Real.sqrt N : ℝ) : ℂ)⁻¹ = (N : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N),
      Complex.ofReal_natCast]
  rw [h1, hsq, ← AddChar.map_add_eq_mul]; congr 2; simp only [fin_val_cast_eq_finEquiv, map_sub]
  ring

/-- **Right unitarity of `PaperLib.Matrix.unitaryDFTMatrix`**: `F * Fᴴ = 1`. -/
@[simp, grind =] theorem unitaryDFTMatrix_mul_conjTranspose (N : ℕ) [NeZero N] :
    unitaryDFTMatrix N * (unitaryDFTMatrix N)ᴴ = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, unitaryDFTMatrix_term_mul_conj, ← Finset.mul_sum,
    sum_stdAddChar_mul_fin]
  have hzero : ((j - i).val : ZMod N) = 0 ↔ i = j := by
    rw [fin_val_cast_eq_finEquiv, map_eq_zero_iff _ (ZMod.finEquiv N).injective, sub_eq_zero,
      eq_comm]
  simp only [hzero]; split_ifs
  · exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N))
  · simp

/-- **Left unitarity of `PaperLib.Matrix.unitaryDFTMatrix`**: `Fᴴ * F = 1`. -/
@[simp, grind =] theorem conjTranspose_mul_unitaryDFTMatrix (N : ℕ) [NeZero N] :
    (unitaryDFTMatrix N)ᴴ * unitaryDFTMatrix N = 1 :=
  mul_eq_one_comm.mp (unitaryDFTMatrix_mul_conjTranspose N)

/-- Membership of `Matrix.unitaryDFTMatrix N` in `Matrix.unitaryGroup (Fin N) ℂ`. -/
theorem unitaryDFTMatrix_mem_unitaryGroup (N : ℕ) [NeZero N] :
    unitaryDFTMatrix N ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  exact unitaryDFTMatrix_mul_conjTranspose N

/-- **Golub–Heath–Wahba unitary DFT circulant synthesis (`Matrix.rowCirculant` form).** -/
theorem unitaryDFTMatrix_mul_diagonal_mul_conjTranspose_eq_rowCirculant {N : ℕ} [NeZero N]
    (d : Fin N → ℂ) : unitaryDFTMatrix N * Matrix.diagonal d * (unitaryDFTMatrix N)ᴴ =
      Matrix.rowCirculant (fun m : Fin N ↦
        (N : ℂ)⁻¹ * ∑ k : Fin N, d k * ZMod.stdAddChar ((m.val : ZMod N) * (k.val : ZMod N))) := by
  ext i j; rw [Matrix.rowCirculant_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_right_comm, unitaryDFTMatrix_term_mul_conj]; ring

/-- **Golub–Heath–Wahba unitary DFT circulant synthesis (`Matrix.circulant` form).** -/
theorem unitaryDFTMatrix_mul_diagonal_mul_conjTranspose_eq_circulant {N : ℕ} [NeZero N]
    (d : Fin N → ℂ) : unitaryDFTMatrix N * Matrix.diagonal d * (unitaryDFTMatrix N)ᴴ =
      Matrix.circulant (fun m : Fin N ↦ (N : ℂ)⁻¹ *
        ∑ k : Fin N, d k * ZMod.stdAddChar (((-m).val : ZMod N) * (k.val : ZMod N))) := by
  rw [unitaryDFTMatrix_mul_diagonal_mul_conjTranspose_eq_rowCirculant,
    Matrix.rowCirculant_eq_circulant_neg]

/-- **Constant diagonal property under unitary DFT conjugation**: every diagonal entry equals
`(N : ℂ)⁻¹ * ∑ k, d k`. -/
@[simp, grind =] theorem unitaryDFTMatrix_mul_diagonal_mul_conjTranspose_diag {N : ℕ} [NeZero N]
    (d : Fin N → ℂ) (i : Fin N) :
    (unitaryDFTMatrix N * Matrix.diagonal d * (unitaryDFTMatrix N)ᴴ) i i =
      (N : ℂ)⁻¹ * ∑ k : Fin N, d k := by
  rw [unitaryDFTMatrix_mul_diagonal_mul_conjTranspose_eq_rowCirculant, Matrix.rowCirculant_apply,
    sub_self]; simp
end UnitaryDFT

section CravenWahba
variable {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]

private lemma meanExpectedPredRisk_eq_div_add (H : Matrix m m ℝ) (η : ℝ)
    (b_bar : EuclideanSpace ℝ m) : meanExpectedPredRisk H η b_bar =
      ‖(1 - H).toEuclideanLin b_bar‖ ^ 2 / (Fintype.card m : ℝ) +
        η ^ 2 * ((Hᵀ * H).trace / (Fintype.card m : ℝ)) := by
  have hM : (Fintype.card m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [meanExpectedPredRisk_def, expectedPredRisk_def]; field_simp [hM]

/-- **Exact Craven–Wahba algebraic identity** for `expectedGcvProxy H η b_bar - η ^ 2 - R`. -/
theorem expectedGcvProxy_sub_sq_sub_meanExpectedPredRisk (H : Matrix m m ℝ) (η : ℝ)
    (b_bar : EuclideanSpace ℝ m) (hμ₁ : H.trace / (Fintype.card m : ℝ) ≠ 1) :
    let μ₁ := H.trace / (Fintype.card m : ℝ)
    let R := meanExpectedPredRisk H η b_bar
    expectedGcvProxy H η b_bar - η ^ 2 - R =
      (R * μ₁ * (2 - μ₁) - η ^ 2 * μ₁ ^ 2) / (1 - μ₁) ^ 2 := by
  intro μ₁ R
  have hM : (Fintype.card m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 : 1 - μ₁ ≠ 0 := sub_ne_zero.mpr hμ₁.symm
  have hdof : smootherEffDof H = (Fintype.card m : ℝ) * (1 - μ₁) := by
    dsimp only [μ₁]; rw [smootherEffDof_def]; field_simp [hM]
  have htr : H.trace = (Fintype.card m : ℝ) * μ₁ := by dsimp only [μ₁]; field_simp [hM]
  have hR : ‖(1 - H).toEuclideanLin b_bar‖ ^ 2 + η ^ 2 * (Hᵀ * H).trace =
      (Fintype.card m : ℝ) * R := by
    dsimp only [R]
    rw [meanExpectedPredRisk_def, expectedPredRisk_def, ← mul_assoc, mul_inv_cancel₀ hM, one_mul]
  have hnum : ‖(1 - H).toEuclideanLin b_bar‖ ^ 2 +
        η ^ 2 * ((Hᵀ * H).trace - 2 * H.trace + (Fintype.card m : ℝ)) =
      (Fintype.card m : ℝ) * (R + η ^ 2 * (1 - 2 * μ₁)) := by
    calc ‖(1 - H).toEuclideanLin b_bar‖ ^ 2 +
          η ^ 2 * ((Hᵀ * H).trace - 2 * H.trace + (Fintype.card m : ℝ))
        = (‖(1 - H).toEuclideanLin b_bar‖ ^ 2 + η ^ 2 * (Hᵀ * H).trace) -
            2 * η ^ 2 * H.trace + η ^ 2 * (Fintype.card m : ℝ) := by ring
      _ = (Fintype.card m : ℝ) * (R + η ^ 2 * (1 - 2 * μ₁)) := by rw [hR, htr]; ring
  rw [expectedGcvProxy_def, hnum, hdof]; field_simp [hM, h1]; ring

/-- Lower bound `η ^ 2 * ((Hᵀ * H).trace / Fintype.card m) ≤ meanExpectedPredRisk H η b_bar`. -/
theorem sq_mul_le_meanExpectedPredRisk (H : Matrix m m ℝ) (η : ℝ) (b_bar : EuclideanSpace ℝ m) :
    η ^ 2 * ((Hᵀ * H).trace / (Fintype.card m : ℝ)) ≤ meanExpectedPredRisk H η b_bar := by
  rw [meanExpectedPredRisk_eq_div_add]
  exact le_add_of_nonneg_left (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))

/-- **Craven–Wahba relative-inaccuracy bound** when `0 ≤ μ₁ < 1`, `0 < μ₂`, and `0 < η`. -/
theorem abs_expectedGcvProxy_sub_sq_sub_div_meanExpectedPredRisk_le (H : Matrix m m ℝ)
    {η : ℝ} (b_bar : EuclideanSpace ℝ m)
    (hμ₁_nonneg : 0 ≤ H.trace / (Fintype.card m : ℝ))
    (hμ₁_lt : H.trace / (Fintype.card m : ℝ) < 1)
    (hμ₂_pos : 0 < (Hᵀ * H).trace / (Fintype.card m : ℝ)) (hη : 0 < η) :
    let μ₁ := H.trace / (Fintype.card m : ℝ)
    let μ₂ := (Hᵀ * H).trace / (Fintype.card m : ℝ)
    let R := meanExpectedPredRisk H η b_bar
    |expectedGcvProxy H η b_bar - η ^ 2 - R| / R ≤ (2 * μ₁ + μ₁ ^ 2 / μ₂) / (1 - μ₁) ^ 2 := by
  intro μ₁ μ₂ R
  have hden_pos : 0 < (1 - μ₁) ^ 2 := sq_pos_of_pos (sub_pos.mpr hμ₁_lt)
  have hR_ge : η ^ 2 * μ₂ ≤ R := sq_mul_le_meanExpectedPredRisk H η b_bar
  have hR_pos : 0 < R := (mul_pos (sq_pos_of_pos hη) hμ₂_pos).trans_le hR_ge
  have hid := expectedGcvProxy_sub_sq_sub_meanExpectedPredRisk H η b_bar hμ₁_lt.ne
  dsimp only at hid; change |expectedGcvProxy H η b_bar - η ^ 2 - R| / R ≤ _
  rw [hid, abs_div, abs_of_pos hden_pos, div_div, mul_comm ((1 - μ₁) ^ 2) R, ← div_div]
  refine div_le_div_of_nonneg_right ((div_le_iff₀ hR_pos).mpr ?_) hden_pos.le
  have ha : 0 ≤ R * μ₁ * (2 - μ₁) := mul_nonneg (mul_nonneg hR_pos.le hμ₁_nonneg) (by linarith)
  have hb : 0 ≤ η ^ 2 * μ₁ ^ 2 := by positivity
  have htri : |R * μ₁ * (2 - μ₁) - η ^ 2 * μ₁ ^ 2| ≤ R * μ₁ * (2 - μ₁) + η ^ 2 * μ₁ ^ 2 :=
    (abs_sub _ _).trans_eq (by rw [abs_of_nonneg ha, abs_of_nonneg hb])
  have hterm1 : R * μ₁ * (2 - μ₁) ≤ R * (2 * μ₁) := by
    nlinarith [mul_nonneg hR_pos.le (sq_nonneg μ₁)]
  have hterm2 : η ^ 2 * μ₁ ^ 2 ≤ R * (μ₁ ^ 2 / μ₂) := by
    rw [mul_div_assoc', le_div_iff₀ hμ₂_pos]
    nlinarith [mul_le_mul_of_nonneg_right hR_ge (sq_nonneg μ₁)]
  linarith
end CravenWahba

section CravenWahbaAsymptotic
/-- **Craven–Wahba asymptotic risk-ratio optimality**: when the uniform relative-inaccuracy bound
`w N → 0`, `R N (kGCV N) / R N (kPE N) → 1`. -/
theorem tendsto_meanExpectedPredRisk_div_atTop_one
    {m κ : ℕ → Type*} [∀ N, Fintype (m N)] [∀ N, DecidableEq (m N)] [∀ N, Nonempty (m N)]
    (H : ∀ N, κ N → Matrix (m N) (m N) ℝ) (η : ℕ → ℝ)
    (b_bar : ∀ N, EuclideanSpace ℝ (m N)) (kGCV kPE : ∀ N, κ N) {w : ℕ → ℝ}
    (hw : Tendsto w atTop (nhds 0))
    (hGCV : ∀ᶠ N in atTop, ∀ k : κ N,
      expectedGcvProxy (H N (kGCV N)) (η N) (b_bar N) ≤ expectedGcvProxy (H N k) (η N) (b_bar N))
    (hPE : ∀ᶠ N in atTop, ∀ k : κ N,
      meanExpectedPredRisk (H N (kPE N)) (η N) (b_bar N) ≤
        meanExpectedPredRisk (H N k) (η N) (b_bar N))
    (hbound : ∀ᶠ N in atTop, 0 < η N ∧ ∀ k : κ N,
      0 ≤ (H N k).trace / (Fintype.card (m N) : ℝ) ∧
      (H N k).trace / (Fintype.card (m N) : ℝ) < 1 ∧
      0 < ((H N k)ᵀ * H N k).trace / (Fintype.card (m N) : ℝ) ∧
      (2 * ((H N k).trace / (Fintype.card (m N) : ℝ)) +
          ((H N k).trace / (Fintype.card (m N) : ℝ)) ^ 2 /
            (((H N k)ᵀ * H N k).trace / (Fintype.card (m N) : ℝ))) /
        (1 - (H N k).trace / (Fintype.card (m N) : ℝ)) ^ 2 ≤ w N) :
    Tendsto
      (fun N ↦ meanExpectedPredRisk (H N (kGCV N)) (η N) (b_bar N) /
        meanExpectedPredRisk (H N (kPE N)) (η N) (b_bar N))
      atTop (nhds 1) := by
  have hw_lt : ∀ᶠ N in atTop, w N < 1 := hw.eventually (gt_mem_nhds zero_lt_one)
  have hupper_lim : Tendsto (fun N ↦ (1 + w N) / (1 - w N)) atTop (nhds 1) := by
    conv_rhs => rw [show (1 : ℝ) = (1 + 0) / (1 - 0) by norm_num]
    exact ((tendsto_const_nhds (x := (1 : ℝ))).add hw).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hw) (by norm_num)
  have hsandwich : ∀ᶠ N in atTop,
      1 ≤ meanExpectedPredRisk (H N (kGCV N)) (η N) (b_bar N) /
            meanExpectedPredRisk (H N (kPE N)) (η N) (b_bar N) ∧
        meanExpectedPredRisk (H N (kGCV N)) (η N) (b_bar N) /
            meanExpectedPredRisk (H N (kPE N)) (η N) (b_bar N) ≤ (1 + w N) / (1 - w N) := by
    filter_upwards [hGCV, hPE, hbound, hw_lt] with N hGCV_N hPE_N ⟨hη_N, hb_N⟩ hw_N
    set R := fun k : κ N ↦ meanExpectedPredRisk (H N k) (η N) (b_bar N)
    set V := fun k : κ N ↦ expectedGcvProxy (H N k) (η N) (b_bar N)
    have hR_pos : ∀ k : κ N, 0 < R k := fun k ↦
      (mul_pos (sq_pos_of_pos hη_N) (hb_N k).2.2.1).trans_le
        (sq_mul_le_meanExpectedPredRisk (H N k) (η N) (b_bar N))
    have hinacc : ∀ k : κ N, |V k - (η N) ^ 2 - R k| ≤ w N * R k := fun k ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := hb_N k
      exact (div_le_iff₀ (hR_pos k)).mp
        ((abs_expectedGcvProxy_sub_sq_sub_div_meanExpectedPredRisk_le
          (H N k) (b_bar N) h1 h2 h3 hη_N).trans h4)
    have hchain : (1 - w N) * R (kGCV N) ≤ (1 + w N) * R (kPE N) := by
      linarith [(abs_le.mp (hinacc (kGCV N))).1, (abs_le.mp (hinacc (kPE N))).2, hGCV_N (kPE N)]
    refine ⟨(one_le_div (hR_pos (kPE N))).mpr (hPE_N (kGCV N)), ?_⟩
    rw [div_le_div_iff₀ (hR_pos (kPE N)) (sub_pos.mpr hw_N)]; linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
    (hsandwich.mono fun _ h ↦ h.1) (hsandwich.mono fun _ h ↦ h.2)
end CravenWahbaAsymptotic

/-! ### 5. Concrete `Fin 2` witnesses -/

section FinTwoOrthogonalWitness
/-- **Concrete `Fin 2` witness of OCV orthogonal non-invariance vs GCV orthogonal invariance**
under a `45°` rotation matrix `Q ∈ O(Fin 2)`. -/
theorem ocvFunctional_not_orthogonal_invariant_fin_two :
    let s : ℝ := (Real.sqrt 2)⁻¹
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![s, -s], ![s, s]]
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 0], ![0, 0]]
    let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧ ocvFunctional H b = 1 / 2 ∧
      ocvFunctional (Q * H * Qᵀ) (Q.toEuclideanLin b) = 2 / 9 ∧
      ocvFunctional (Q * H * Qᵀ) (Q.toEuclideanLin b) ≠ ocvFunctional H b ∧
      gcvFunctional (Q * H * Qᵀ) (Q.toEuclideanLin b) = gcvFunctional H b ∧
      gcvFunctional H b = 1 / 9 := by
  intro s Q H b
  have hs2 : s ^ 2 = 1 / 2 := by
    dsimp only [s]; rw [inv_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hss : s * s = 1 / 2 := by simpa [sq] using hs2
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two, hss] <;>
      ring
  have hocv_H : ocvFunctional H b = 1 / 2 := by
    rw [ocvFunctional_def, Fintype.card_fin, Fin.sum_univ_two]
    simp [H, b, toLpLin_apply, EuclideanSpace.single]; norm_num
  have hconj : Q * H * Qᵀ = Matrix.of ![![1 / 4, 1 / 4], ![1 / 4, 1 / 4]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, H, Matrix.mul_apply, Fin.sum_univ_two] <;>
      · ring_nf; rw [hs2]; norm_num
  have hQb : Q.toEuclideanLin b = WithLp.toLp 2 ![s, s] := by
    ext i; fin_cases i <;> simp [Q, b, toLpLin_apply, EuclideanSpace.single]
  have hocv_Q : ocvFunctional (Q * H * Qᵀ) (Q.toEuclideanLin b) = 2 / 9 := by
    rw [hconj, hQb, ocvFunctional_def, Fintype.card_fin, Fin.sum_univ_two]
    simp only [Nat.cast_ofNat, toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring_nf; rw [hs2]; norm_num
  have hgcv_H : gcvFunctional H b = 1 / 9 := by
    rw [gcvFunctional_def, EuclideanSpace.norm_sq_eq, smootherEffDof_def, Fintype.card_fin,
      Fin.sum_univ_two]
    simp [H, b, Matrix.trace, Fin.sum_univ_two, toLpLin_apply, EuclideanSpace.single]; norm_num
  refine ⟨hQ, hocv_H, hocv_Q, ?_, gcvFunctional_orthogonal_conj hQ H b, hgcv_H⟩
  rw [hocv_Q, hocv_H]; norm_num
end FinTwoOrthogonalWitness
end PaperLib.Matrix

namespace PaperLib.ProbabilityTheory
open _root_.ProbabilityTheory
/-- **Concrete `Fin 2` non-vacuity witness for `IsIsotropicWhiteNoise`, strict filtered-noise
shrinkage, and UPRE unbiasedness.** -/
private theorem exists_isIsotropicWhiteNoise_upre_fin_two_witness :
    let P : Measure (EuclideanSpace ℝ (Fin 2)) :=
      multivariateGaussian 0 (((2 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 0], ![0, 1 / 4]]
    let b_bar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 4]
    IsIsotropicWhiteNoise P id 2 ∧ (∫ ω, ‖ω‖ ^ 2 ∂P = 8) ∧
      (∫ ω, ‖(1 - H).toEuclideanLin ω‖ ^ 2 ∂P = 13 / 4) ∧
      (∫ ω, ‖(1 - H).toEuclideanLin ω‖ ^ 2 ∂P < 2 ^ 2 * ((Fintype.card (Fin 2) : ℝ) - H.trace)) ∧
      (∫ ω, PaperLib.Matrix.upreFunctional H 2 (b_bar + ω) ∂P =
        ∫ ω, ‖b_bar - H.toEuclideanLin (b_bar + ω)‖ ^ 2 ∂P) ∧
      (∫ ω, ‖b_bar - H.toEuclideanLin (b_bar + ω)‖ ^ 2 ∂P = 45 / 4) := by
  intro P H b_bar
  have hwn : IsIsotropicWhiteNoise P id 2 := isIsotropicWhiteNoise_id_multivariateGaussian 2
  have hSymm : Hᵀ = H := by ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have htr : H.trace = 3 / 4 := by simp [H, Matrix.trace, Fin.sum_univ_two]; norm_num
  have htr2 : (H ^ 2).trace = 5 / 16 := by simp [H, sq, Matrix.trace, Fin.sum_univ_two]; norm_num
  have hbias : ‖(1 - H).toEuclideanLin b_bar‖ ^ 2 = 10 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [H, b_bar, Matrix.toLpLin_apply]; norm_num
  have hnorm_sq : ∫ ω, ‖ω‖ ^ 2 ∂P = 8 := by
    have h := hwn.integral_norm_sq_eq
    simp only [id_eq, Fintype.card_fin, Nat.cast_ofNat] at h; linarith
  have hfilt : ∫ ω, ‖(1 - H).toEuclideanLin ω‖ ^ 2 ∂P = 13 / 4 := by
    have h := hwn.integral_norm_one_sub_toEuclideanLin_sq_eq_of_transpose_eq hSymm
    simp only [id_eq, Fintype.card_fin, Nat.cast_ofNat, htr, htr2] at h; linarith
  have hpred : ∫ ω, ‖b_bar - H.toEuclideanLin (b_bar + ω)‖ ^ 2 ∂P = 45 / 4 := by
    have h := hwn.integral_norm_sub_toEuclideanLin_add_sq_eq_of_transpose_eq hSymm b_bar
    simp only [id_eq, hbias, htr2] at h; linarith
  refine ⟨hwn, hnorm_sq, hfilt, ?_, hwn.integral_upreFunctional_add_eq H b_bar, hpred⟩
  rw [hfilt, Fintype.card_fin, Nat.cast_ofNat, htr]; norm_num
end PaperLib.ProbabilityTheory
