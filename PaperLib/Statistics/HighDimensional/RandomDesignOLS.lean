module

public import PaperLib.Probability.Concentration.SubgaussianQuadraticForm.SubgaussianTail
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Probability.Concentration.SubgaussianQuadraticForm.GaussianTail
import PaperLib.Probability.Concentration.VectorBernstein
import PaperLib.Probability.Conditional.SubgaussianQuadraticForm.ConditionalProductTail
import PaperLib.Statistics.HighDimensional.WhitenedGramConcentration

/-!
# Random-Design Ordinary Least Squares and Sub-Gaussian Quadratic Forms

Matrix-form upper tail concentration for positive-semidefinite quadratic forms of centered
sub-Gaussian random vectors, covariance-weighted Euclidean geometry, empirical Gram and
cross-moment operators for ordinary least squares (OLS), exact base-case and eigenvalue-inversion
sharpness witnesses under standard Lean axioms, and complete proofs under standard Lean axioms of
the Hsu–Kakade–Zhang non-asymptotic random-design OLS Gram invertibility and excess-risk bounds
under misspecification:

1. **Positive-semidefinite matrix quadratic-form concentration (`ProbabilityTheory`)**:
   `ProbabilityTheory.HasSubgaussianVectorMGF.measureReal_dotProduct_mulVec_gt_le` and
   `ProbabilityTheory.HasSubgaussianVectorMGF.measureReal_dotProduct_mulVec_gt_le_one`, proved
   under standard Lean axioms by factoring $K = (\sqrt{K})^{\mathsf{T}} \sqrt{K}$ via
   `CFC.sqrt`.
2. **Covariance-weighted geometry and empirical OLS operators (`Statistics`)**:
   `Statistics.covWeightedNormSq`, `Statistics.olsEmpiricalGram`, `Statistics.olsEmpiricalCross`,
   `Statistics.IsOlsEstimator`, and `Statistics.olsEstimator`, together with algebraic, positivity,
   square-root whitening, and normal-equation uniqueness APIs.
3. **Eigenvalue-inversion bounds, base cases, and sharpness witnesses (`Statistics`)**:
   `Statistics.covWeightedNormSq_nonneg`, `Statistics.covWeightedNormSq_eq_zero_iff`,
   `Statistics.norm_inv_sqrt_mulVec_sq_le_div`, `Statistics.covWeightedNormSq_inv_le_div_minEig`,
   `Statistics.covWeightedNormSq_inv_fin2_witness`,
   `Statistics.not_covWeightedNormSq_inv_le_mul_minEig`,
   `Statistics.isOlsEstimator_zero_of_cross_zero`,
   `Statistics.covWeightedNormSq_sub_eq_zero_of_noiseless`, and rank-deficiency sharpness
   `Statistics.not_isUnit_olsEmpiricalGram_of_lt` and
   `Statistics.measureReal_isUnit_olsEmpiricalGram_eq_zero_of_lt`, all proved under standard Lean
   axioms, plus intended-domain joint hypothesis inhabitation
   `Statistics.exists_randomDesignOls_model`.
4. **Random-design OLS Gram invertibility and excess risk under misspecification (`Statistics`)**:
   `Statistics.hsuKakadeZhang_ols_gram_isUnit`, `Statistics.hsuKakadeZhang_ols_excessRisk`, and the
   closed-form estimator corollary `Statistics.hsuKakadeZhang_ols_excessRisk_olsEstimator`, all
   proved unconditionally under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.HasSubgaussianVectorMGF.measureReal_dotProduct_mulVec_gt_le`,
  `ProbabilityTheory.HasSubgaussianVectorMGF.measureReal_dotProduct_mulVec_gt_le_one`.
- `Statistics.covWeightedNormSq`, `Statistics.olsEmpiricalGram`, `Statistics.olsEmpiricalCross`,
  `Statistics.IsOlsEstimator`, `Statistics.olsEstimator`.
- `Statistics.covWeightedNormSq_nonneg`, `Statistics.covWeightedNormSq_eq_zero_iff`,
  `Statistics.norm_inv_sqrt_mulVec_sq_le_div`, `Statistics.covWeightedNormSq_inv_le_div_minEig`,
  `Statistics.covWeightedNormSq_inv_fin2_witness`,
  `Statistics.not_covWeightedNormSq_inv_le_mul_minEig`,
  `Statistics.isOlsEstimator_zero_of_cross_zero`,
  `Statistics.isOlsEstimator_iff_eq_zero_of_cross_zero`,
  `Statistics.covWeightedNormSq_sub_eq_zero_of_noiseless`,
  `Statistics.not_isUnit_olsEmpiricalGram_of_lt`,
  `Statistics.measureReal_isUnit_olsEmpiricalGram_eq_zero_of_lt`,
  `Statistics.exists_randomDesignOls_model`.
- `Statistics.hsuKakadeZhang_ols_gram_isUnit`,
  `Statistics.hsuKakadeZhang_ols_excessRisk`,
  `Statistics.hsuKakadeZhang_ols_excessRisk_olsEstimator`.

## References

- D. Hsu, S. M. Kakade, and T. Zhang, *Random design analysis of ridge regression*,
  Proceedings of the 25th Annual Conference on Learning Theory (COLT 2012), JMLR Workshop and
  Conference Proceedings, vol. 23, 2012, pp. 9.1–9.24.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open PaperLib.ProbabilityTheory (HasSubgaussianVectorMGF)
open scoped BigOperators ENNReal NNReal Matrix MatrixOrder Matrix.Norms.L2Operator
open scoped InnerProductSpace

/-! ### 1. Positive-semidefinite matrix quadratic-form tail inequality -/

namespace ProbabilityTheory

section SubgaussianMatrixQuadForm

private lemma norm_toLp_mulVec_sq_eq_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ x)‖ ^ 2 = x ⬝ᵥ ((Aᵀ * A) *ᵥ x) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  calc ∑ i : m, ‖(WithLp.toLp 2 (A *ᵥ x)).ofLp i‖ ^ 2
      = ∑ i : m, (A *ᵥ x) i * (A *ᵥ x) i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs, sq]
    _ = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := rfl
    _ = (x ᵥ* Aᵀ) ⬝ᵥ (A *ᵥ x) := by rw [Matrix.vecMul_transpose]
    _ = x ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ x)) := (Matrix.dotProduct_mulVec x Aᵀ (A *ᵥ x)).symm
    _ = x ⬝ᵥ ((Aᵀ * A) *ᵥ x) := by rw [Matrix.mulVec_mulVec]

/-- **Sub-Gaussian Positive-Semidefinite Matrix Quadratic-Form Tail Inequality**: for any real
positive-semidefinite matrix $K \in \mathbb{R}^{n \times n}$, any centered random vector
$X : \Omega \to \mathrm{EuclideanSpace}\ \mathbb{R}\ n$ satisfying
`HasSubgaussianVectorMGF X 0 σ P` under a probability measure $P$, and any $t \ge 0$,
$$P\Bigl(X(\omega)^{\mathsf{T}} K X(\omega)
  > \sigma^2 \bigl(\mathrm{tr}(K) + 2\sqrt{\mathrm{tr}(K^2)\,t} + 2\|K\| t\bigr)\Bigr)
  \le e^{-t}.$$ -/
theorem HasSubgaussianVectorMGF.measureReal_dotProduct_mulVec_gt_le {Ω n : Type*}
    [MeasurableSpace Ω] [Fintype n] [DecidableEq n] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ n} {σ : ℝ}
    (hX : HasSubgaussianVectorMGF X 0 σ P) {K : Matrix n n ℝ} (hK : K.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | σ ^ 2 * (K.trace + 2 * √((K ^ 2).trace * t) + 2 * ‖K‖ * t) <
      (X ω).ofLp ⬝ᵥ (K *ᵥ (X ω).ofLp)} ≤ Real.exp (-t) := by
  let A : Matrix n n ℝ := (CFC.sqrt K)ᵀ
  have hATA : Aᵀ * A = K := by
    dsimp [A]
    rw [Matrix.transpose_transpose]
    exact hK.sqrt_mul_transpose_sqrt
  have hquad : ∀ x : n → ℝ, ‖WithLp.toLp 2 (A *ᵥ x)‖ ^ 2 = x ⬝ᵥ (K *ᵥ x) := fun x ↦ by
    rw [norm_toLp_mulVec_sq_eq_dotProduct, hATA]
  have h0 : (0 : EuclideanSpace ℝ n).ofLp ⬝ᵥ (K *ᵥ (0 : EuclideanSpace ℝ n).ofLp) = 0 := by
    simp
  have hmain := hX.measureReal_quadForm_gt_le A ht
  simpa only [gt_iff_lt, hATA, hquad, h0, zero_mul, add_zero] using hmain

/-- **Unit-Variance Positive-Semidefinite Matrix Quadratic-Form Tail Inequality**: specialization
of `HasSubgaussianVectorMGF.measureReal_dotProduct_mulVec_gt_le` to $\sigma = 1$. -/
theorem HasSubgaussianVectorMGF.measureReal_dotProduct_mulVec_gt_le_one {Ω n : Type*}
    [MeasurableSpace Ω] [Fintype n] [DecidableEq n] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ n}
    (hX : HasSubgaussianVectorMGF X 0 1 P) {K : Matrix n n ℝ} (hK : K.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | K.trace + 2 * √((K ^ 2).trace * t) + 2 * ‖K‖ * t <
      (X ω).ofLp ⬝ᵥ (K *ᵥ (X ω).ofLp)} ≤ Real.exp (-t) := by
  simpa using
    _root_.ProbabilityTheory.HasSubgaussianVectorMGF.measureReal_dotProduct_mulVec_gt_le
      hX hK ht

end SubgaussianMatrixQuadForm

end ProbabilityTheory

/-! ### 2. Covariance-weighted norms and empirical OLS operators -/

namespace Statistics

section CarriersAndBasicAPI

/-- Covariance-weighted squared Euclidean quadratic form
$\|v\|_S^2 := v^{\mathsf{T}} S v$ on
$\mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d)$. -/
@[expose] def covWeightedNormSq {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  v.ofLp ⬝ᵥ (S *ᵥ v.ofLp)

/-- Definitional unfolding of `covWeightedNormSq`. -/
theorem covWeightedNormSq_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    covWeightedNormSq S v = v.ofLp ⬝ᵥ (S *ᵥ v.ofLp) :=
  rfl

@[simp, grind =]
theorem covWeightedNormSq_zero_right {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    covWeightedNormSq S 0 = 0 := by
  simp [covWeightedNormSq_def]

@[simp, grind =]
theorem covWeightedNormSq_zero_left {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    covWeightedNormSq 0 v = 0 := by
  simp [covWeightedNormSq_def]

@[simp, grind =]
theorem covWeightedNormSq_neg {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    covWeightedNormSq S (-v) = covWeightedNormSq S v := by
  simp [covWeightedNormSq_def, Matrix.mulVec, dotProduct]

@[simp, grind =]
theorem covWeightedNormSq_one {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    covWeightedNormSq 1 v = ‖v‖ ^ 2 := by
  rw [covWeightedNormSq_def, Matrix.one_mulVec, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

/-- Right scalar homogeneity $\|c v\|_S^2 = c^2 \|v\|_S^2$. -/
theorem covWeightedNormSq_smul_right {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    covWeightedNormSq S (c • v) = c ^ 2 * covWeightedNormSq S v := by
  simp only [covWeightedNormSq_def, WithLp.ofLp_smul, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  ring

/-- Left scalar homogeneity $\|v\|_{c S}^2 = c \|v\|_S^2$. -/
theorem covWeightedNormSq_smul_left {d : ℕ} (c : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    covWeightedNormSq (c • S) v = c * covWeightedNormSq S v := by
  simp [covWeightedNormSq_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Empirical design Gram matrix
$\widehat{\Sigma}(x) := \frac{1}{n} \sum_{i=1}^n x_i x_i^{\mathsf{T}}$ for $n$ covariate vectors
$x_i \in \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d)$. -/
@[expose] def olsEmpiricalGram {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (x i).ofLp (x i).ofLp

/-- Definitional unfolding of `olsEmpiricalGram`. -/
theorem olsEmpiricalGram_def {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    olsEmpiricalGram x = (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (x i).ofLp (x i).ofLp :=
  rfl

@[simp, grind =]
theorem olsEmpiricalGram_apply {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (j k : Fin d) :
    olsEmpiricalGram x j k = (n : ℝ)⁻¹ * ∑ i : Fin n, (x i).ofLp j * (x i).ofLp k := by
  simp [olsEmpiricalGram_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Symmetry of the empirical Gram matrix `olsEmpiricalGram x`. -/
theorem isSymm_olsEmpiricalGram {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (olsEmpiricalGram x).IsSymm := by
  ext j k
  simp [mul_comm]

/-- Action of `olsEmpiricalGram x` on a vector $v \in \mathbb{R}^d$. -/
theorem olsEmpiricalGram_mulVec {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (v : Fin d → ℝ) :
    olsEmpiricalGram x *ᵥ v =
      (n : ℝ)⁻¹ • ∑ i : Fin n, ((x i).ofLp ⬝ᵥ v) • (x i).ofLp := by
  ext j
  simp only [olsEmpiricalGram_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul]
  rw [show (∑ k : Fin d, ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i).ofLp j * (x i).ofLp k) * v k) =
      (n : ℝ)⁻¹ * ∑ k : Fin d, (∑ i : Fin n, (x i).ofLp j * (x i).ofLp k) * v k by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring]
  congr 1
  calc ∑ k : Fin d, (∑ i : Fin n, (x i).ofLp j * (x i).ofLp k) * v k
      = ∑ k : Fin d, ∑ i : Fin n, (x i).ofLp j * (x i).ofLp k * v k := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_mul _ _ _
    _ = ∑ i : Fin n, ∑ k : Fin d, (x i).ofLp j * (x i).ofLp k * v k := Finset.sum_comm
    _ = ∑ i : Fin n, (∑ k : Fin d, (x i).ofLp k * v k) * (x i).ofLp j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Positive semidefiniteness of `olsEmpiricalGram x`. -/
theorem posSemidef_olsEmpiricalGram {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (olsEmpiricalGram x).PosSemidef := by
  let M : Matrix (Fin n) (Fin d) ℝ := Matrix.of fun i j ↦ (x i).ofLp j
  have hfac : olsEmpiricalGram x = (n : ℝ)⁻¹ • (Mᵀ * M) := by
    ext j k
    simp [olsEmpiricalGram_apply, M, Matrix.mul_apply]
  rw [hfac]
  exact (PaperLib.Matrix.posSemidef_transpose_mul_self_real M).smul
    (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Empirical covariate-response cross-moment vector
$\frac{1}{n} \sum_{i=1}^n y_i x_i \in \mathbb{R}^d$. -/
@[expose] def olsEmpiricalCross {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) : Fin d → ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, y i • (x i).ofLp

/-- Definitional unfolding of `olsEmpiricalCross`. -/
theorem olsEmpiricalCross_def {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) :
    olsEmpiricalCross x y = (n : ℝ)⁻¹ • ∑ i : Fin n, y i • (x i).ofLp :=
  rfl

@[simp, grind =]
theorem olsEmpiricalCross_apply {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (j : Fin d) :
    olsEmpiricalCross x y j = (n : ℝ)⁻¹ * ∑ i : Fin n, y i * (x i).ofLp j := by
  simp [olsEmpiricalCross_def, Finset.sum_apply]

@[simp, grind =]
theorem olsEmpiricalCross_zero_right {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    olsEmpiricalCross x 0 = 0 := by
  ext j
  simp

/-- Normal-equation predicate characterizing an ordinary least squares (OLS) estimator
$\widehat{\theta} \in \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d)$ via
$\widehat{\Sigma}(x) \widehat{\theta} = \frac{1}{n} \sum_{i=1}^n y_i x_i$. -/
@[expose] def IsOlsEstimator {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (θHat : EuclideanSpace ℝ (Fin d)) : Prop :=
  olsEmpiricalGram x *ᵥ θHat.ofLp = olsEmpiricalCross x y

/-- Definitional characterization of `IsOlsEstimator`. -/
theorem isOlsEstimator_def {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (θHat : EuclideanSpace ℝ (Fin d)) :
    IsOlsEstimator x y θHat ↔ olsEmpiricalGram x *ᵥ θHat.ofLp = olsEmpiricalCross x y :=
  Iff.rfl

@[simp, grind =]
theorem isOlsEstimator_iff {n d : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {θHat : EuclideanSpace ℝ (Fin d)} :
    IsOlsEstimator x y θHat ↔ olsEmpiricalGram x *ᵥ θHat.ofLp = olsEmpiricalCross x y :=
  Iff.rfl

/-- Closed-form OLS estimator $\widehat{\Sigma}(x)^{-1} \widehat{c}(x, y)$ using the nonsingular
matrix inverse of `olsEmpiricalGram x`. -/
@[expose] def olsEstimator {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 ((olsEmpiricalGram x)⁻¹ *ᵥ olsEmpiricalCross x y)

/-- Definitional unfolding of `olsEstimator`. -/
theorem olsEstimator_def {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) :
    olsEstimator x y = WithLp.toLp 2 ((olsEmpiricalGram x)⁻¹ *ᵥ olsEmpiricalCross x y) :=
  rfl

@[simp, grind =]
theorem olsEstimator_ofLp {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) :
    (olsEstimator x y).ofLp = (olsEmpiricalGram x)⁻¹ *ᵥ olsEmpiricalCross x y :=
  rfl

/-- When `olsEmpiricalGram x` is invertible, `olsEstimator x y` satisfies `IsOlsEstimator`. -/
theorem isOlsEstimator_olsEstimator {n d : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (y : Fin n → ℝ) (hG : IsUnit (olsEmpiricalGram x)) :
    IsOlsEstimator x y (olsEstimator x y) := by
  have hdet : IsUnit (olsEmpiricalGram x).det := (Matrix.isUnit_iff_isUnit_det _).mp hG
  rw [isOlsEstimator_iff, olsEstimator_ofLp, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- When `olsEmpiricalGram x` is invertible, `olsEstimator x y` is the unique solution to
`IsOlsEstimator x y`. -/
theorem IsOlsEstimator.eq_olsEstimator {n d : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {θHat : EuclideanSpace ℝ (Fin d)}
    (hθ : IsOlsEstimator x y θHat) (hG : IsUnit (olsEmpiricalGram x)) :
    θHat = olsEstimator x y := by
  have hdet : IsUnit (olsEmpiricalGram x).det := (Matrix.isUnit_iff_isUnit_det _).mp hG
  apply WithLp.ofLp_injective 2
  rw [olsEstimator_ofLp, ← hθ, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec]

end CarriersAndBasicAPI

/-! ### 3. Base cases, eigenvalue-inversion bounds, and sharpness witnesses -/

section BaseAndSharpness

/-- For any positive-semidefinite matrix $S$, the quadratic form
`covWeightedNormSq S v` is nonnegative. -/
theorem covWeightedNormSq_nonneg {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ covWeightedNormSq S v := by
  simpa only [covWeightedNormSq_def, star_trivial] using hS.dotProduct_mulVec_nonneg v.ofLp

private lemma covWeightedNormSq_eq_norm_toLp_mulVec_sq {d : ℕ} {S A : Matrix (Fin d) (Fin d) ℝ}
    (hSA : Aᵀ * A = S) (v : EuclideanSpace ℝ (Fin d)) :
    covWeightedNormSq S v = ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
    covWeightedNormSq_def, ← hSA, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.vecMul_transpose]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

/-- Representation of `covWeightedNormSq S v` as the squared Euclidean norm of
$S^{1/2} v$ for positive-semidefinite $S$. -/
theorem covWeightedNormSq_eq_norm_sqrt_mulVec_sq {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (v : EuclideanSpace ℝ (Fin d)) :
    covWeightedNormSq S v = ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ v.ofLp)‖ ^ 2 := by
  refine covWeightedNormSq_eq_norm_toLp_mulVec_sq ?_ v
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian.eq]
  exact CFC.sqrt_mul_sqrt_self S hS.nonneg

/-- Strict positivity of `covWeightedNormSq S v` for positive-definite $S$ and nonzero $v$. -/
theorem covWeightedNormSq_pos {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    0 < covWeightedNormSq S v := by
  have hv' : v.ofLp ≠ 0 := fun h ↦ hv (WithLp.ofLp_injective 2 h)
  simpa only [covWeightedNormSq_def, star_trivial] using hS.dotProduct_mulVec_pos hv'

/-- For positive-definite $S$, `covWeightedNormSq S v = 0` if and only if $v = 0$. -/
theorem covWeightedNormSq_eq_zero_iff {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (v : EuclideanSpace ℝ (Fin d)) :
    covWeightedNormSq S v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hv
  exact (covWeightedNormSq_pos hS hv).ne' h

/-- Identity $\|v\|_{S^{-1}}^2 = \|(S^{1/2})^{-1} v\|_2^2$ for positive-definite $S$. -/
theorem covWeightedNormSq_inv_eq_norm_inv_sqrt_mulVec_sq {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (v : EuclideanSpace ℝ (Fin d)) :
    covWeightedNormSq S⁻¹ v = ‖WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ v.ofLp)‖ ^ 2 := by
  refine covWeightedNormSq_eq_norm_toLp_mulVec_sq ?_ v
  rw [Matrix.transpose_nonsing_inv, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian.eq,
    ← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]

/-- **Whitened Inverse-Square-Root Norm Bound**: if $S$ is positive definite and bounded below in
quadratic form by $\lambda_{\min} > 0$, then
$\|(S^{1/2})^{-1} x\|_2^2 \le \|x\|_2^2 / \lambda_{\min}$ for all $x$. -/
theorem norm_inv_sqrt_mulVec_sq_le_div {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) {lam_min : ℝ} (hmin : 0 < lam_min)
    (hlo : ∀ v : EuclideanSpace ℝ (Fin d), lam_min * ‖v‖ ^ 2 ≤ covWeightedNormSq S v)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ x.ofLp)‖ ^ 2 ≤ ‖x‖ ^ 2 / lam_min := by
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ x.ofLp)
  have hdet : IsUnit (CFC.sqrt S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hS.isStrictlyPositive.isUnit_cfcSqrt S)
  have hw_eq : WithLp.toLp 2 (CFC.sqrt S *ᵥ w.ofLp) = x := by
    apply WithLp.ofLp_injective 2
    change CFC.sqrt S *ᵥ ((CFC.sqrt S)⁻¹ *ᵥ x.ofLp) = x.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  refine (le_div_iff₀' hmin).mpr ?_
  calc lam_min * ‖w‖ ^ 2
      ≤ covWeightedNormSq S w := hlo w
    _ = ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ w.ofLp)‖ ^ 2 :=
        covWeightedNormSq_eq_norm_sqrt_mulVec_sq hS.posSemidef w
    _ = ‖x‖ ^ 2 := by rw [hw_eq]

/-- **Diagonal Inverse-Covariance Quadratic Bound**: for diagonal entries bounded below by
$\lambda_{\min} > 0$, $\|x\|_{\mathrm{diag}(\lambda^{-1})}^2 \le \|x\|_2^2 / \lambda_{\min}$. -/
theorem covWeightedNormSq_inv_le_div_minEig {d : ℕ} {lam : Fin d → ℝ} {lam_min : ℝ}
    (hmin : 0 < lam_min) (hlam : ∀ i, lam_min ≤ lam i)
    (x : EuclideanSpace ℝ (Fin d)) :
    covWeightedNormSq (Matrix.diagonal fun i ↦ (lam i)⁻¹) x ≤ ‖x‖ ^ 2 / lam_min := by
  rw [covWeightedNormSq_def, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _), div_eq_inv_mul, Finset.mul_sum]
  change ∑ i : Fin d, x.ofLp i * (Matrix.diagonal (fun j ↦ (lam j)⁻¹) *ᵥ x.ofLp) i ≤ _
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs]
  nlinarith [inv_anti₀ hmin (hlam i), sq_nonneg (x.ofLp i)]

/-- **Concrete `Fin 2` Eigenvalue-Inversion Witness**: for $\lambda = (1/4, 1)$ with
$\lambda_{\min} = 1/4$, the inverse-covariance norm equals $4 x_0^2 + x_1^2$ and strictly exceeds
the inverted $\lambda_{\min} \|x\|_2^2 = \frac{1}{4} \|x\|_2^2$ bound at every nonzero
$x \in \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ 2)$. -/
theorem covWeightedNormSq_inv_fin2_witness (x : EuclideanSpace ℝ (Fin 2)) :
    covWeightedNormSq (Matrix.diagonal fun i : Fin 2 ↦ (![(1 / 4 : ℝ), 1] i)⁻¹) x =
      4 * (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 ∧
    (x ≠ 0 → (1 / 4 : ℝ) * ‖x‖ ^ 2 <
      covWeightedNormSq (Matrix.diagonal fun i : Fin 2 ↦ (![(1 / 4 : ℝ), 1] i)⁻¹) x) := by
  have hval : covWeightedNormSq (Matrix.diagonal fun i : Fin 2 ↦ (![(1 / 4 : ℝ), 1] i)⁻¹) x =
      4 * (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := by
    rw [covWeightedNormSq_def]; simp [Fin.sum_univ_two, dotProduct, Matrix.mulVec_diagonal]; ring
  refine ⟨hval, fun hx ↦ ?_⟩
  rw [hval, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  have hne : x.ofLp 0 ≠ 0 ∨ x.ofLp 1 ≠ 0 := by
    by_contra h; push Not at h; apply hx; apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp [h.1, h.2]
  rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x.ofLp 1)]
  · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x.ofLp 0)]

/-- **Universal Refutation of Inverted $\lambda_{\min}$ Scaling**: no constant $C \in \mathbb{R}$
can satisfy $\|x\|_{\mathrm{diag}(\lambda^{-1})}^2 \le C \lambda_{\min} \|x\|_2^2$ across all
positive diagonal matrices on $\mathrm{Fin}\ 2$. -/
theorem not_covWeightedNormSq_inv_le_mul_minEig (C : ℝ) :
    ¬ ∀ (lam : Fin 2 → ℝ) (lam_min : ℝ), 0 < lam_min → (∀ i, lam_min ≤ lam i) →
        ∀ x : EuclideanSpace ℝ (Fin 2),
          covWeightedNormSq (Matrix.diagonal fun i ↦ (lam i)⁻¹) x ≤ C * lam_min * ‖x‖ ^ 2 := by
  intro h
  let ε : ℝ := (max C 1 + 1)⁻¹
  have hε : 0 < ε := inv_pos.mpr (by positivity)
  let lam : Fin 2 → ℝ := ![ε, max ε 1]
  have hlam : ∀ i : Fin 2, ε ≤ lam i := fun i ↦ by fin_cases i <;> simp [lam]
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hspec := h lam ε hε hlam e0
  have hlhs : covWeightedNormSq (Matrix.diagonal fun i ↦ (lam i)⁻¹) e0 = max C 1 + 1 := by
    rw [covWeightedNormSq_def]
    simp [e0, lam, ε, Fin.sum_univ_two, dotProduct, Matrix.mulVec_diagonal]
  have hrhs : ‖e0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    simp [e0]
  rw [hlhs, hrhs, mul_one] at hspec
  have hε_le_one : ε ≤ 1 := inv_le_one_of_one_le₀ (by linarith [le_max_right C 1])
  have hCε : C * ε ≤ max C 1 :=
    (mul_le_mul_of_nonneg_right (le_max_left C 1) hε.le).trans
      ((mul_le_mul_of_nonneg_left hε_le_one (by positivity)).trans_eq (mul_one _))
  linarith

/-- **Zero Cross-Moment Base Case**: whenever the empirical cross-moment vanishes, `0` satisfies
`IsOlsEstimator`. -/
theorem isOlsEstimator_zero_of_cross_zero {n d : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} (hy : olsEmpiricalCross x y = 0) :
    IsOlsEstimator x y 0 := by
  simp [isOlsEstimator_iff, hy]

/-- When `olsEmpiricalGram x` is invertible and `olsEmpiricalCross x y = 0`, `0` is the unique
OLS estimator. -/
theorem isOlsEstimator_iff_eq_zero_of_cross_zero {n d : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    (hG : IsUnit (olsEmpiricalGram x)) (hy : olsEmpiricalCross x y = 0)
    (θHat : EuclideanSpace ℝ (Fin d)) :
    IsOlsEstimator x y θHat ↔ θHat = 0 := by
  refine ⟨fun hθ ↦ ?_, fun h ↦ h ▸ isOlsEstimator_zero_of_cross_zero hy⟩
  rw [hθ.eq_olsEstimator hG]
  exact WithLp.ofLp_injective 2 (by simp [olsEstimator_ofLp, hy])

/-- **Noiseless Well-Specified Base Case**: if $y_i = \langle \theta_*, x_i \rangle$ for every
sample $i$ and `olsEmpiricalGram x` is invertible, then every OLS estimator equals $\theta_*$ and
achieves zero covariance-weighted excess risk. -/
theorem covWeightedNormSq_sub_eq_zero_of_noiseless {n d : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {θStar θHat : EuclideanSpace ℝ (Fin d)} (hy : ∀ i : Fin n, y i = inner ℝ θStar (x i))
    (hG : IsUnit (olsEmpiricalGram x)) (hθ : IsOlsEstimator x y θHat) :
    θHat = θStar ∧ covWeightedNormSq S (θHat - θStar) = 0 := by
  have hStar : IsOlsEstimator x y θStar := by
    rw [isOlsEstimator_iff, olsEmpiricalGram_mulVec, olsEmpiricalCross_def]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hy i, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have heq : θHat = θStar := (hθ.eq_olsEstimator hG).trans (hStar.eq_olsEstimator hG).symm
  exact ⟨heq, by simp [heq]⟩

/-- **Underdetermined Rank-Deficiency Sharpness ($n < d$)**: when the sample size $n$ is strictly
smaller than the ambient dimension $d$, `olsEmpiricalGram x` is never invertible. -/
theorem not_isUnit_olsEmpiricalGram_of_lt {n d : ℕ} (hnd : n < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ¬ IsUnit (olsEmpiricalGram x) := by
  intro hunit
  let N : Matrix (Fin n) (Fin d) ℝ := Matrix.of fun i j ↦ √((n : ℝ)⁻¹) * (x i).ofLp j
  have hfac : olsEmpiricalGram x = Nᵀ * N := by
    ext j k
    simp only [olsEmpiricalGram_apply, N, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq := Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg n))
    calc (n : ℝ)⁻¹ * ((x i).ofLp j * (x i).ofLp k)
        = (√((n : ℝ)⁻¹) * √((n : ℝ)⁻¹)) * ((x i).ofLp j * (x i).ofLp k) := by rw [hsq]
      _ = (√((n : ℝ)⁻¹) * (x i).ofLp j) * (√((n : ℝ)⁻¹) * (x i).ofLp k) := by ring
  have hrank_unit : (olsEmpiricalGram x).rank = d := by
    simpa using Matrix.rank_of_isUnit (olsEmpiricalGram x) hunit
  have hrank_le : (olsEmpiricalGram x).rank ≤ n := by
    rw [hfac]
    calc (Nᵀ * N).rank
        = N.rank := by
            simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
              Matrix.rank_conjTranspose_mul_self N
      _ ≤ Fintype.card (Fin n) := Matrix.rank_le_card_height N
      _ = n := Fintype.card_fin n
  omega

/-- **Sample-Size Hypothesis Sharpness**: for any joint distribution $P$ on
$\mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d) \times \mathbb{R}$ and any $n < d$, the
event on which `olsEmpiricalGram` is invertible has measure zero under $P^{\otimes n}$. -/
theorem measureReal_isUnit_olsEmpiricalGram_eq_zero_of_lt {n d : ℕ} (hnd : n < d)
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    (Measure.pi fun _ : Fin n ↦ P).real
      {ω : Fin n → EuclideanSpace ℝ (Fin d) × ℝ |
        IsUnit (olsEmpiricalGram fun i ↦ (ω i).1)} = 0 := by
  have hempty : {ω : Fin n → EuclideanSpace ℝ (Fin d) × ℝ |
      IsUnit (olsEmpiricalGram fun i ↦ (ω i).1)} = ∅ := by
    ext ω; simp [not_isUnit_olsEmpiricalGram_of_lt hnd]
  simp [hempty]

end BaseAndSharpness

/-! ### 4. Hsu–Kakade–Zhang random-design OLS excess risk and intended-domain non-vacuity -/

section RandomDesignOLSPillar

open PaperLib PaperLib.ProbabilityTheory PaperLib.Statistics

private lemma ae_fst_whitened_norm_le {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (S : Matrix (Fin d) (Fin d) ℝ) {ρ : ℝ}
    (hW_bdd : ∀ᵐ z ∂P, ‖WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ z.1.ofLp)‖ ≤ ρ) :
    ∀ᵐ x ∂P.fst, ‖WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ x.ofLp)‖ ≤ ρ := by
  have hm : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ x.ofLp)‖ := by
    refine continuous_norm.measurable.comp ((PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_iff.mpr fun k ↦ ?_))
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum (Finset.univ : Finset (Fin d)) fun a _ ↦
      measurable_const.mul ((measurable_pi_apply a).comp (PiLp.continuous_ofLp 2 _).measurable)
  rw [Measure.fst, ae_map_iff measurable_fst.aemeasurable (measurableSet_le hm measurable_const)]
  exact hW_bdd

private lemma integral_fst_mul_coord {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS_eq : ∀ i j : Fin d, ∫ z, z.1.ofLp i * z.1.ofLp j ∂P = S i j) (i j : Fin d) :
    ∫ x, x.ofLp i * x.ofLp j ∂P.fst = S i j := by
  have hm : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i * x.ofLp j :=
    ((PiLp.continuous_apply 2 _ i).mul (PiLp.continuous_apply 2 _ j)).measurable
  rw [Measure.fst, integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable]
  exact hS_eq i j

private lemma measureReal_pi_preimage_fst {n d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
    {A : Set (Fin n → EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    (Measure.pi fun _ : Fin n ↦ P).real
      {ω : Fin n → EuclideanSpace ℝ (Fin d) × ℝ | (fun i ↦ (ω i).1) ∈ A} =
      (Measure.pi fun _ : Fin n ↦ P.fst).real A := by
  let proj : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → (Fin n → EuclideanSpace ℝ (Fin d)) :=
    fun ω i ↦ (ω i).1
  have hproj_meas : Measurable proj :=
    measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  have : SigmaFinite (P.map Prod.fst) := by
    change SigmaFinite P.fst
    infer_instance
  have hmap : (Measure.pi fun _ : Fin n ↦ P).map proj = Measure.pi fun _ : Fin n ↦ P.fst :=
    Measure.pi_map_pi fun _ ↦ measurable_fst.aemeasurable
  change (Measure.pi fun _ : Fin n ↦ P).real (proj ⁻¹' A) =
    (Measure.pi fun _ : Fin n ↦ P.fst).real A
  simp only [measureReal_def]
  rw [← Measure.map_apply hproj_meas hA, hmap]

/-- **Hsu–Kakade–Zhang Random-Design Empirical Gram Invertibility**: there exists a universal
constant $C_0 > 0$ such that for any ambient dimension $d \ge 1$, sample size $n \ge 1$, joint
probability distribution $P$ on $\mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d) \times
\mathbb{R}$ with positive-definite population second-moment matrix $S$, almost surely
$\rho$-bounded whitened covariate $W(z) = (S^{1/2})^{-1} z_1$, and confidence parameter $t > 0$
satisfying $n \ge C_0 \rho^2 (d + t)$, with probability at least $1 - e^{-t}$ under the $n$-fold
product measure $P^{\otimes n}$, the empirical Gram matrix `olsEmpiricalGram` is invertible.

*Literature reference*: D. Hsu, S. M. Kakade, and T. Zhang, *Random design analysis of ridge
regression*, Proceedings of the 25th Annual Conference on Learning Theory (COLT 2012), JMLR
Workshop and Conference Proceedings, vol. 23, 2012, pp. 9.1–9.24 (Condition 1 / Lemma 1). -/
theorem hsuKakadeZhang_ols_gram_isUnit :
    ∃ C₀ > (0 : ℝ),
      ∀ {d n : ℕ}, 1 ≤ d → 1 ≤ n →
        ∀ (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
          (S : Matrix (Fin d) (Fin d) ℝ), S.PosDef →
          (∀ i j : Fin d, ∫ z, z.1.ofLp i * z.1.ofLp j ∂P = S i j) →
          ∀ {ρ : ℝ}, 0 < ρ →
            (∀ᵐ z ∂P, ‖WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ z.1.ofLp)‖ ≤ ρ) →
            ∀ {t : ℝ}, 0 < t → C₀ * ρ ^ 2 * ((d : ℝ) + t) ≤ (n : ℝ) →
              1 - Real.exp (-t) ≤
                (Measure.pi fun _ : Fin n ↦ P).real
                  {ω : Fin n → EuclideanSpace ℝ (Fin d) × ℝ |
                    IsUnit (olsEmpiricalGram fun i ↦ (ω i).1)} := by
  refine ⟨40, by norm_num, ?_⟩
  intro d n hd hn P hP S hS hS_eq ρ hρ_pos hW_bdd t ht hn_cond
  have hprob := probReal_sampleFeatureGramMatrix_whitened_isUnit hd hn P.fst S hS
    (integral_fst_mul_coord hS_eq) hρ_pos (ae_fst_whitened_norm_le S hW_bdd) ht hn_cond
  have hset : {ω : Fin n → EuclideanSpace ℝ (Fin d) × ℝ |
      IsUnit (olsEmpiricalGram fun i ↦ (ω i).1)} =
      {ω | (fun i ↦ (ω i).1) ∈ {x : Fin n → EuclideanSpace ℝ (Fin d) |
        IsUnit (ProbabilityTheory.sampleFeatureGramMatrix (fun i u ↦ (u i).ofLp) x)}} := by
    ext ω
    simp [olsEmpiricalGram_def, ProbabilityTheory.sampleFeatureGramMatrix_def]
  rwa [hset, measureReal_pi_preimage_fst P measurableSet_isUnit_sampleFeatureGramMatrix]

private lemma log_eight_le_three : Real.log 8 ≤ 3 := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 4
  have hnum : (∑ k ∈ Finset.range 4, (3 : ℝ) ^ k / (k.factorial : ℝ)) = 13 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have h8 : (8 : ℝ) ≤ Real.exp 3 := by linarith [hnum]
  exact (Real.log_le_log (by norm_num) h8).trans (by rw [Real.log_exp])

private lemma measurable_whitenedBiasVec {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_meas : Measurable g) :
    Measurable fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
      WithLp.toLp 2 (g z.1 • ((CFC.sqrt S)⁻¹ *ᵥ z.1.ofLp)) := by
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun j ↦ ?_)
  have hg1 : Measurable fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ g z.1 := hg_meas.comp measurable_fst
  have hwj : Measurable fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ ((CFC.sqrt S)⁻¹ *ᵥ z.1.ofLp) j := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul ((measurable_pi_apply k).comp
        ((PiLp.continuous_ofLp 2 _).measurable.comp measurable_fst))
  exact hg1.mul hwj

private lemma ols_excessRisk_det_split {d n : ℕ} (hd : 1 ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {θStar θHat : EuclideanSpace ℝ (Fin d)} {g_val η_val : Fin n → ℝ}
    (hY_sample : ∀ i : Fin n, y i = inner ℝ θStar (x i) + g_val i + η_val i)
    (hθ : IsOlsEstimator x y θHat)
    (hgram : ‖ProbabilityTheory.sampleFeatureGramMatrix
      (fun i (_ : Unit) ↦ (CFC.sqrt S)⁻¹ *ᵥ (x i).ofLp) () - 1‖ ≤ (1 / 2 : ℝ)) :
    covWeightedNormSq S (θHat - θStar) ≤
      8 * ‖WithLp.toLp 2 ((n : ℝ)⁻¹ • ∑ i : Fin n,
            g_val i • ((CFC.sqrt S)⁻¹ *ᵥ (x i).ofLp))‖ ^ 2 +
      8 * (η_val ⬝ᵥ (whitenedDualGram
            (fun i ↦ WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ (x i).ofLp)) *ᵥ η_val)) := by
  let w : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ (x i).ofLp)
  let bVec : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 ((n : ℝ)⁻¹ • ∑ i : Fin n, g_val i • (w i).ofLp)
  let eVec : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (whitenedDesignMatrix w *ᵥ η_val)
  have heVec_eq : eVec.ofLp = (n : ℝ)⁻¹ • ∑ i : Fin n, η_val i • (w i).ofLp := by
    change whitenedDesignMatrix w *ᵥ η_val = _
    exact whitenedDesignMatrix_mulVec w η_val
  have hcross_decomp : olsEmpiricalCross x y =
      olsEmpiricalGram x *ᵥ θStar.ofLp + olsEmpiricalCross x g_val +
        olsEmpiricalCross x η_val := by
    ext j
    simp only [olsEmpiricalCross_apply, Pi.add_apply, olsEmpiricalGram_mulVec, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
    have hinner : ∀ i : Fin n, inner ℝ θStar (x i) = (x i).ofLp ⬝ᵥ θStar.ofLp := fun i ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    simp_rw [hY_sample, hinner]
    have hlin : (n : ℝ)⁻¹ * ∑ i : Fin n,
        (((x i).ofLp ⬝ᵥ θStar.ofLp) + g_val i + η_val i) * (x i).ofLp j =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ((x i).ofLp ⬝ᵥ θStar.ofLp) * (x i).ofLp j +
          (n : ℝ)⁻¹ * ∑ i : Fin n, g_val i * (x i).ofLp j +
          (n : ℝ)⁻¹ * ∑ i : Fin n, η_val i * (x i).ofLp j := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      ring
    exact hlin
  have hnormal_sub : olsEmpiricalGram x *ᵥ (θHat - θStar).ofLp =
      olsEmpiricalCross x g_val + olsEmpiricalCross x η_val := by
    rw [WithLp.ofLp_sub, Matrix.mulVec_sub, hθ, hcross_decomp]
    ext j
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  have hS_unit : IsUnit (CFC.sqrt S) := hS.isStrictlyPositive.isUnit_cfcSqrt S
  have hS_det : IsUnit (CFC.sqrt S).det := (Matrix.isUnit_iff_isUnit_det _).mp hS_unit
  have hmul_inv_cross : ∀ φ : Fin n → ℝ,
      (CFC.sqrt S)⁻¹ *ᵥ olsEmpiricalCross x φ = (n : ℝ)⁻¹ • ∑ i : Fin n, φ i • (w i).ofLp := by
    intro φ
    rw [olsEmpiricalCross_def, Matrix.mulVec_smul, Matrix.mulVec_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_smul]
  have hgram_eq : olsEmpiricalGram x =
      CFC.sqrt S * ProbabilityTheory.sampleFeatureGramMatrix
        (fun i (_ : Unit) ↦ (w i).ofLp) () * CFC.sqrt S := by
    rw [olsEmpiricalGram_def,
      ← ProbabilityTheory.sampleFeatureGramMatrix_def (fun i (_ : Unit) ↦ (x i).ofLp) ()]
    exact sampleFeatureGramMatrix_whitened hS (fun i (_ : Unit) ↦ (x i).ofLp) ()
  have hwhitened_eq :
      ProbabilityTheory.sampleFeatureGramMatrix (fun i (_ : Unit) ↦ (w i).ofLp) () *ᵥ
        (CFC.sqrt S *ᵥ (θHat - θStar).ofLp) = (bVec + eVec).ofLp := by
    have h1 := congrArg ((CFC.sqrt S)⁻¹ *ᵥ ·) hnormal_sub
    rw [hgram_eq, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h1
    rw [Matrix.mulVec_add, hmul_inv_cross g_val, hmul_inv_cross η_val] at h1
    simpa [WithLp.ofLp_add, bVec, heVec_eq] using h1
  obtain ⟨hW_pd, hW_inv, _⟩ :=
    isUnit_of_norm_whitened_sub_one_le_half hd hS (fun i (_ : Unit) ↦ (x i).ofLp) () hgram
  let W := ProbabilityTheory.sampleFeatureGramMatrix (fun i (_ : Unit) ↦ (w i).ofLp) ()
  have hsol : CFC.sqrt S *ᵥ (θHat - θStar).ofLp = W⁻¹ *ᵥ (bVec + eVec).ofLp := by
    have h2 := congrArg (W⁻¹ *ᵥ ·) hwhitened_eq
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hW_pd.isUnit
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at h2
    exact h2
  have hnorm_le : ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ (θHat - θStar).ofLp)‖ ≤
      2 * (‖bVec‖ + ‖eVec‖) := by
    rw [hsol]
    calc ‖WithLp.toLp 2 (W⁻¹ *ᵥ (bVec + eVec).ofLp)‖
        ≤ ‖W⁻¹‖ * ‖bVec + eVec‖ := W⁻¹.l2_opNorm_mulVec (bVec + eVec)
      _ ≤ 2 * (‖bVec‖ + ‖eVec‖) :=
          mul_le_mul hW_inv (norm_add_le bVec eVec) (norm_nonneg _) (by norm_num)
  have hsq_le : covWeightedNormSq S (θHat - θStar) ≤ (2 * (‖bVec‖ + ‖eVec‖)) ^ 2 := by
    rw [covWeightedNormSq_eq_norm_sqrt_mulVec_sq hS.posSemidef]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hquad_e : ‖eVec‖ ^ 2 = η_val ⬝ᵥ (whitenedDualGram w *ᵥ η_val) :=
    norm_toLp_whitenedDesignMatrix_mulVec_sq w η_val
  have hquad_split : (2 * (‖bVec‖ + ‖eVec‖)) ^ 2 ≤ 8 * ‖bVec‖ ^ 2 + 8 * ‖eVec‖ ^ 2 := by
    nlinarith [sq_nonneg (‖bVec‖ - ‖eVec‖)]
  calc covWeightedNormSq S (θHat - θStar)
      ≤ 8 * ‖bVec‖ ^ 2 + 8 * ‖eVec‖ ^ 2 := hsq_le.trans hquad_split
    _ = 8 * ‖bVec‖ ^ 2 + 8 * (η_val ⬝ᵥ (whitenedDualGram w *ᵥ η_val)) := by rw [hquad_e]

private lemma ols_bias_coord_integral_zero {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {ρ : ℝ} (hW_bdd : ∀ᵐ z ∂P, ‖WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ z.1.ofLp)‖ ≤ ρ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_meas : Measurable g)
    {b : ℝ} (hg_bdd : ∀ᵐ z ∂P, |g z.1| ≤ b)
    (hg_orth : ∀ j : Fin d, ∫ z, z.1.ofLp j * g z.1 ∂P = 0) :
    ∫ z, WithLp.toLp 2 (g z.1 • ((CFC.sqrt S)⁻¹ *ᵥ z.1.ofLp)) ∂P = 0 := by
  let φ : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ WithLp.toLp 2 (g z.1 • ((CFC.sqrt S)⁻¹ *ᵥ z.1.ofLp))
  have hφ_meas : Measurable φ := measurable_whitenedBiasVec S hg_meas
  have hφ_bdd : ∀ᵐ z ∂P, ‖φ z‖ ≤ b * ρ := by
    filter_upwards [hg_bdd, hW_bdd] with z hgz hWz
    have hsmul : φ z = g z.1 • WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ z.1.ofLp) := rfl
    rw [hsmul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hgz hWz (norm_nonneg _) (abs_nonneg _ |>.trans hgz)
  have hφ_int : Integrable φ P :=
    Integrable.of_bound hφ_meas.aestronglyMeasurable (b * ρ) hφ_bdd
  have hprod_int : ∀ k : Fin d, Integrable (fun z ↦ z.1.ofLp k * g z.1) P := fun k ↦ by
    have hk_int :
        Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.1.ofLp k * z.1.ofLp k) P := by
      have hm : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp k * x.ofLp k :=
        ((PiLp.continuous_apply 2 _ k).mul (PiLp.continuous_apply 2 _ k)).measurable
      have hf := integrable_prod_coord_of_ae_norm_whitened_le
        hS (ae_fst_whitened_norm_le S hW_bdd) k k
      exact (integrable_map_measure hm.aestronglyMeasurable measurable_fst.aemeasurable).mp hf
    have hz_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ |z.1.ofLp k|) P := by
      have hm : Measurable fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ |z.1.ofLp k| :=
        continuous_abs.measurable.comp ((measurable_pi_apply k).comp
          ((PiLp.continuous_ofLp 2 _).measurable.comp measurable_fst))
      refine (hk_int.add (integrable_const (1 : ℝ))).mono' hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z ↦ ?_)
      change ‖|z.1.ofLp k|‖ ≤ z.1.ofLp k * z.1.ofLp k + 1
      rw [Real.norm_eq_abs, abs_abs]
      nlinarith [sq_nonneg (|z.1.ofLp k| - 1 / 2), abs_nonneg (z.1.ofLp k), sq_abs (z.1.ofLp k)]
    have hdom_sq : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ b * (1 + |z.1.ofLp k|)) P :=
      (integrable_const (1 : ℝ) |>.add hz_int).const_mul b
    have hm_prod : Measurable fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.1.ofLp k * g z.1 :=
      ((measurable_pi_apply k).comp
        ((PiLp.continuous_ofLp 2 _).measurable.comp measurable_fst)).mul
        (hg_meas.comp measurable_fst)
    refine hdom_sq.mono' hm_prod.aestronglyMeasurable ?_
    filter_upwards [hg_bdd] with z hgz
    rw [Real.norm_eq_abs, abs_mul]
    have hb_nn : 0 ≤ b := (abs_nonneg _).trans hgz
    calc |z.1.ofLp k| * |g z.1|
        ≤ |z.1.ofLp k| * b := mul_le_mul_of_nonneg_left hgz (abs_nonneg _)
      _ = b * |z.1.ofLp k| := mul_comm _ _
      _ ≤ b * (1 + |z.1.ofLp k|) := mul_le_mul_of_nonneg_left (by linarith) hb_nn
  apply WithLp.ofLp_injective 2
  ext j
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    { toFun := fun v ↦ v.ofLp j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (continuous_apply j).comp (PiLp.continuous_ofLp 2 _) }
  have hL : ∀ v, L v = v.ofLp j := fun _ ↦ rfl
  rw [← hL, ← ContinuousLinearMap.integral_comp_comm L hφ_int]
  simp only [hL, φ, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply]
  simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  have hterm : ∀ k : Fin d, (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
      g z.1 * ((CFC.sqrt S)⁻¹ j k * z.1.ofLp k)) =
      fun z ↦ (CFC.sqrt S)⁻¹ j k * (z.1.ofLp k * g z.1) := fun k ↦ by ext z; ring
  have hterm_int : ∀ k : Fin d,
      Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
        g z.1 * ((CFC.sqrt S)⁻¹ j k * z.1.ofLp k)) P := fun k ↦ by
    rw [hterm k]; exact (hprod_int k).const_mul _
  rw [MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ hterm_int k]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [hterm k, integral_const_mul, hg_orth k, mul_zero]

private lemma ols_bias_tail_bound {d n : ℕ} (hn : 1 ≤ n)
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
    (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef)
    {ρ : ℝ} (hW_bdd : ∀ᵐ z ∂P, ‖WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ z.1.ofLp)‖ ≤ ρ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg_meas : Measurable g)
    {b : ℝ} (hb_nonneg : 0 ≤ b) (hg_bdd : ∀ᵐ z ∂P, |g z.1| ≤ b)
    (hg_orth : ∀ j : Fin d, ∫ z, z.1.ofLp j * g z.1 ∂P = 0)
    {t t' : ℝ} (ht' : 0 < t') (ht'_lt : t' < 4 * t) (ht'_lin : (2 / 3 : ℝ) * t' ≤ 2 * (1 + t))
    (hexp : Real.exp (-t') = (1 / 8 : ℝ) * Real.exp (-t)) :
    ∃ E_bias : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ),
      MeasurableSet E_bias ∧
      (Measure.pi fun _ : Fin n ↦ P).real E_bias ≤ (1 / 8 : ℝ) * Real.exp (-t) ∧
      ∀ ω ∉ E_bias,
        8 * ‖WithLp.toLp 2 ((n : ℝ)⁻¹ • ∑ i : Fin n,
          g (ω i).1 • ((CFC.sqrt S)⁻¹ *ᵥ (ω i).1.ofLp))‖ ^ 2 ≤
          16 * (∫ z, covWeightedNormSq S⁻¹ (g z.1 • z.1) ∂P) * (1 + √(8 * t)) ^ 2 / (n : ℝ) +
          64 * b ^ 2 * ρ ^ 2 * (1 + t) ^ 2 / ((n : ℝ) ^ 2) := by
  let μn : Measure (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) := Measure.pi fun _ : Fin n ↦ P
  let φ : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ WithLp.toLp 2 (g z.1 • ((CFC.sqrt S)⁻¹ *ᵥ z.1.ofLp))
  let Z : Fin n → (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d) :=
    fun i ω ↦ φ (ω i)
  let V_bias := ∫ z, covWeightedNormSq S⁻¹ (g z.1 • z.1) ∂P
  have hφ_meas : Measurable φ := measurable_whitenedBiasVec S hg_meas
  have hZ_meas : ∀ i : Fin n, Measurable (Z i) := fun i ↦ hφ_meas.comp (measurable_pi_apply i)
  have hsum_meas : Measurable fun ω ↦ ‖∑ i : Fin n, Z i ω‖ :=
    continuous_norm.measurable.comp (Finset.measurable_sum Finset.univ fun i _ ↦ hZ_meas i)
  have hφ_sq_eq : ∀ z : EuclideanSpace ℝ (Fin d) × ℝ,
      ‖φ z‖ ^ 2 = covWeightedNormSq S⁻¹ (g z.1 • z.1) := fun z ↦ by
    rw [covWeightedNormSq_inv_eq_norm_inv_sqrt_mulVec_sq hS (g z.1 • z.1)]
    simp [φ, WithLp.ofLp_smul, Matrix.mulVec_smul]
  have hφ_bdd : ∀ᵐ z ∂P, ‖φ z‖ ≤ b * ρ := by
    filter_upwards [hg_bdd, hW_bdd] with z hgz hWz
    have hsmul : φ z = g z.1 • WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ z.1.ofLp) := rfl
    rw [hsmul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hgz hWz (norm_nonneg _) hb_nonneg
  have hρ_nn : 0 ≤ ρ := by obtain ⟨z, hz⟩ := hW_bdd.exists; exact (norm_nonneg _).trans hz
  have hφ_sq_int : Integrable (fun z ↦ ‖φ z‖ ^ 2) P := by
    refine Integrable.of_bound
      (continuous_norm.pow 2 |>.measurable.comp hφ_meas).aestronglyMeasurable ((b * ρ) ^ 2) ?_
    filter_upwards [hφ_bdd] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hz 2
  have hV_eq : V_bias = ∫ z, ‖φ z‖ ^ 2 ∂P := by dsimp only [V_bias]; simp_rw [hφ_sq_eq]
  have hV_nn : 0 ≤ V_bias := by rw [hV_eq]; exact integral_nonneg fun z ↦ sq_nonneg _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_eq : ∀ ω : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
      WithLp.toLp 2 ((n : ℝ)⁻¹ • ∑ i : Fin n,
        g (ω i).1 • ((CFC.sqrt S)⁻¹ *ᵥ (ω i).1.ofLp)) =
        (n : ℝ)⁻¹ • ∑ i : Fin n, Z i ω := fun ω ↦ by
    apply WithLp.ofLp_injective 2; ext j
    simp [Z, φ, Finset.sum_apply, WithLp.ofLp_smul, WithLp.ofLp_sum]
  by_cases hV_pos : 0 < V_bias
  · let u := √(2 * (n : ℝ) * V_bias * t') + (2 / 3 : ℝ) * (b * ρ) * t'
    let E_bias : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
      {ω | √((n : ℝ) * V_bias) + u ≤ ‖∑ i : Fin n, Z i ω‖}
    refine ⟨E_bias, measurableSet_le measurable_const hsum_meas, ?_, fun ω hω ↦ ?_⟩
    · have h_indep : iIndepFun Z μn := iIndepFun_pi (fun _ ↦ hφ_meas.aemeasurable)
      have h_mean : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, Z i ω ∂μn = 0 := fun i _ ↦ by
        have hmp := measurePreserving_eval (fun _ : Fin n ↦ P) i
        have hint : ∫ ω, φ (Function.eval i ω) ∂μn = ∫ z, φ z ∂P := by
          rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
            hφ_meas.aestronglyMeasurable]
        exact hint.trans (ols_bias_coord_integral_zero hS hW_bdd hg_meas hg_bdd hg_orth)
      have h_bound : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂μn, ‖Z i ω‖ ≤ b * ρ :=
        fun i _ ↦ (measurePreserving_eval (fun _ : Fin n ↦ P) i).quasiMeasurePreserving.ae hφ_bdd
      have h_sq : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, ‖Z i ω‖ ^ 2 ∂μn ≤ (√V_bias) ^ 2 :=
        fun i _ ↦ by
          have hmp := measurePreserving_eval (fun _ : Fin n ↦ P) i
          have hint : ∫ ω, ‖φ (Function.eval i ω)‖ ^ 2 ∂μn = ∫ z, ‖φ z‖ ^ 2 ∂P := by
            rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
              (continuous_norm.pow 2 |>.measurable.comp hφ_meas).aestronglyMeasurable]
          change ∫ ω, ‖φ (Function.eval i ω)‖ ^ 2 ∂μn ≤ _
          rw [hint, ← hV_eq, Real.sq_sqrt hV_nn]
      have hV_prod : 0 < ((Finset.univ : Finset (Fin n)).card : ℝ) * (√V_bias) ^ 2 := by
        rw [Finset.card_univ, Fintype.card_fin, Real.sq_sqrt hV_nn]
        exact mul_pos hn_pos hV_pos
      have hu₀ : 0 ≤ u := by positivity
      have hbern := iIndepFun.measureReal_norm_sum_ge_sqrt_add_le_bernstein h_indep
        (fun i ↦ (hZ_meas i).aemeasurable) h_mean h_bound h_sq hV_prod hu₀
      simp only [Finset.card_univ, Fintype.card_fin, Real.sq_sqrt hV_nn] at hbern
      have hrate_ge : t' ≤ u ^ 2 / (2 * ((n : ℝ) * V_bias + (b * ρ) * u / 3)) := by
        have hden : 0 < 2 * ((n : ℝ) * V_bias + (b * ρ) * u / 3) := by positivity
        rw [le_div_iff₀ hden]
        set A := 2 * (n : ℝ) * V_bias * t'; set B := (2 / 3 : ℝ) * (b * ρ) * t'
        have hu_sq : u ^ 2 = A + 2 * B * √A + B ^ 2 := by
          rw [show u = √A + B from rfl, add_sq, Real.sq_sqrt (by positivity)]; ring
        have hrhs : t' * (2 * ((n : ℝ) * V_bias + b * ρ * u / 3)) = A + B * √A + B ^ 2 := by
          change t' * (2 * ((n : ℝ) * V_bias + b * ρ * (√A + B) / 3)) = _; dsimp only [A, B]; ring
        rw [hu_sq, hrhs]; nlinarith [mul_nonneg (by positivity : 0 ≤ B) (Real.sqrt_nonneg A)]
      have hexp_le : Real.exp (-(u ^ 2) / (2 * ((n : ℝ) * V_bias + (b * ρ) * u / 3))) ≤
          Real.exp (-t') := by
        apply Real.exp_le_exp.mpr; rw [neg_div]; exact neg_le_neg hrate_ge
      exact hbern.trans (hexp_le.trans hexp.le)
    · rw [hsum_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      have hlt : ‖∑ i : Fin n, Z i ω‖ < √((n : ℝ) * V_bias) + u := not_le.mp hω
      have h1 : √((n : ℝ) * V_bias) + √(2 * (n : ℝ) * V_bias * t') ≤
          √((n : ℝ) * V_bias) * (1 + √(8 * t)) := by
        have hmul : √(2 * (n : ℝ) * V_bias * t') = √((n : ℝ) * V_bias) * √(2 * t') := by
          rw [show 2 * (n : ℝ) * V_bias * t' = ((n : ℝ) * V_bias) * (2 * t') by ring,
            Real.sqrt_mul (by positivity)]
        have hsq_le : √(2 * t') ≤ √(8 * t) := Real.sqrt_le_sqrt (by linarith)
        rw [hmul]
        nlinarith [Real.sqrt_nonneg ((n : ℝ) * V_bias)]
      have h2 : (2 / 3 : ℝ) * (b * ρ) * t' ≤ 2 * (b * ρ) * (1 + t) := by
        have hmul := mul_le_mul_of_nonneg_left ht'_lin (mul_nonneg hb_nonneg hρ_nn)
        linarith
      have hnorm_sum_le : ‖∑ i : Fin n, Z i ω‖ ≤
          √((n : ℝ) * V_bias) * (1 + √(8 * t)) + 2 * (b * ρ) * (1 + t) := by
        dsimp only [u] at hlt; linarith
      set S₁ := (n : ℝ)⁻¹ * (√((n : ℝ) * V_bias) * (1 + √(8 * t)))
      set S₂ := (n : ℝ)⁻¹ * (2 * (b * ρ) * (1 + t))
      have hscaled : (n : ℝ)⁻¹ * ‖∑ i : Fin n, Z i ω‖ ≤ S₁ + S₂ := by
        calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, Z i ω‖
            ≤ (n : ℝ)⁻¹ * (√((n : ℝ) * V_bias) * (1 + √(8 * t)) + 2 * (b * ρ) * (1 + t)) :=
              mul_le_mul_of_nonneg_left hnorm_sum_le (inv_nonneg.mpr hn_pos.le)
          _ = S₁ + S₂ := by dsimp [S₁, S₂]; ring
      have h8_le : 8 * ((n : ℝ)⁻¹ * ‖∑ i : Fin n, Z i ω‖) ^ 2 ≤ 16 * S₁ ^ 2 + 16 * S₂ ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hscaled 2
        nlinarith [sq_nonneg (S₁ - S₂)]
      have halg1 : 16 * S₁ ^ 2 = 16 * V_bias * (1 + √(8 * t)) ^ 2 / (n : ℝ) := by
        dsimp only [S₁]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), inv_pow]
        field_simp [hn_pos.ne']
      have halg2 : 16 * S₂ ^ 2 = 64 * b ^ 2 * ρ ^ 2 * (1 + t) ^ 2 / ((n : ℝ) ^ 2) := by
        dsimp only [S₂]; rw [mul_pow, inv_pow]; ring
      linarith [halg1, halg2]
  · let E_bias : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) := {ω | 0 < ‖∑ i : Fin n, Z i ω‖}
    refine ⟨E_bias, measurableSet_lt measurable_const hsum_meas, ?_, fun ω hω ↦ ?_⟩
    · have hV_zero : V_bias = 0 := le_antisymm (not_lt.mp hV_pos) hV_nn
      rw [hV_zero] at hV_eq
      have hφ_ae0 : ∀ᵐ z ∂P, φ z = 0 := by
        have hsq_ae0 : (fun z ↦ ‖φ z‖ ^ 2) =ᵐ[P] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun z ↦ sq_nonneg (‖φ z‖)) hφ_sq_int).mp hV_eq.symm
        filter_upwards [hsq_ae0] with z hz
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
      have hsum_ae0 : ∀ᵐ ω ∂μn, ∑ i : Fin n, Z i ω = 0 := by
        have hall : ∀ᵐ ω ∂μn, ∀ i : Fin n, Z i ω = 0 :=
          ae_all_iff.mpr fun i ↦
            (measurePreserving_eval (fun _ : Fin n ↦ P) i).quasiMeasurePreserving.ae hφ_ae0
        filter_upwards [hall] with ω hω
        exact Finset.sum_eq_zero fun i _ ↦ hω i
      have hE_null : μn E_bias = 0 := by
        refine measure_mono_null (fun ω (hω : 0 < ‖∑ i : Fin n, Z i ω‖) ↦ ?_) hsum_ae0
        intro h0
        dsimp only [Set.mem_ofPred_eq] at h0
        rw [h0, norm_zero] at hω
        exact lt_irrefl 0 hω
      have hE_real0 : μn.real E_bias = 0 := by simp [measureReal_def, hE_null]
      rw [hE_real0]
      positivity
    · rw [hsum_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      have hnz : ‖∑ i : Fin n, Z i ω‖ = 0 := le_antisymm (not_lt.mp hω) (norm_nonneg _)
      rw [hnz, mul_zero, zero_pow (by norm_num), mul_zero]
      positivity

private lemma ols_noise_tail_bound {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
    (S : Matrix (Fin d) (Fin d) ℝ)
    (η : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (hη_meas : Measurable η)
    {σ_η : ℝ} (hσ_η_nonneg : 0 ≤ σ_η)
    (hη_int : ∀ u : ℝ, Integrable (fun z ↦ Real.exp (u * η z)) P)
    (hη_mgf : ∀ (u : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ), Measurable f →
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) → ∫ z, f z.1 * Real.exp (u * η z) ∂P ≤
        Real.exp (σ_η ^ 2 * u ^ 2 / 2) * ∫ z, f z.1 ∂P)
    {t t' : ℝ} (ht'_nn : 0 ≤ t') (ht'_lt : t' ≤ 4 * t)
    (hexp : Real.exp (-t') = (1 / 8 : ℝ) * Real.exp (-t)) :
    ∃ E_noise : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ),
      MeasurableSet E_noise ∧
      (Measure.pi fun _ : Fin n ↦ P).real E_noise ≤ (1 / 8 : ℝ) * Real.exp (-t) ∧
      ∀ ω ∉ E_noise,
        ‖ProbabilityTheory.sampleFeatureGramMatrix
          (fun i (_ : Unit) ↦ (CFC.sqrt S)⁻¹ *ᵥ (ω i).1.ofLp) () - 1‖ ≤ (1 / 2 : ℝ) →
        8 * ((fun i ↦ η (ω i)) ⬝ᵥ (whitenedDualGram
          (fun i ↦ WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ (ω i).1.ofLp)) *ᵥ (fun i ↦ η (ω i)))) ≤
          48 * σ_η ^ 2 * ((d : ℝ) + 2 * √((d : ℝ) * t) + 2 * t) / (n : ℝ) := by
  let G_X : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    {x | ‖ProbabilityTheory.sampleFeatureGramMatrix
      (fun i u ↦ (CFC.sqrt S)⁻¹ *ᵥ (u i).ofLp) x - 1‖ ≤ (1 / 2 : ℝ)}
  let K : (Fin n → EuclideanSpace ℝ (Fin d)) → Matrix (Fin n) (Fin n) ℝ :=
    fun x ↦ whitenedDualGram (fun i ↦ WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ (x i).ofLp))
  let E_noise : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
    {ω | (fun i ↦ (ω i).1) ∈ G_X ∧
      σ_η ^ 2 * ((K (fun i ↦ (ω i).1)).trace +
        2 * √(((K (fun i ↦ (ω i).1) ^ 2).trace) * t') +
        2 * ‖K (fun i ↦ (ω i).1)‖ * t') <
      (fun i ↦ η (ω i)) ⬝ᵥ (K (fun i ↦ (ω i).1) *ᵥ (fun i ↦ η (ω i)))}
  have hG_meas : MeasurableSet G_X := measurableSet_whitenedGram_sub_one_le_half S
  have hK_meas : Measurable K := measurable_whitenedDualGram S
  have hK_psd : ∀ x ∈ G_X, (K x).PosSemidef := fun x _ ↦ whitenedDualGram_posSemidef _
  have hE_meas : MeasurableSet E_noise := by
    have hproj_fst : Measurable fun ω : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
        fun i : Fin n ↦ (ω i).1 :=
      measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)
    have h1 : MeasurableSet {ω : Fin n → EuclideanSpace ℝ (Fin d) × ℝ |
        (fun i ↦ (ω i).1) ∈ G_X} := hG_meas.preimage hproj_fst
    have hK_ω : Measurable fun ω : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
        K (fun i ↦ (ω i).1) := hK_meas.comp hproj_fst
    have h_lhs : Measurable fun ω : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
        σ_η ^ 2 * ((K (fun i ↦ (ω i).1)).trace +
          2 * √(((K (fun i ↦ (ω i).1) ^ 2).trace) * t') +
          2 * ‖K (fun i ↦ (ω i).1)‖ * t') := by
      fun_prop
    have hη_i : ∀ i : Fin n, Measurable fun ω : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
        η (ω i) := fun i ↦ hη_meas.comp (measurable_pi_apply i)
    have h_rhs : Measurable fun ω : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
        (fun i ↦ η (ω i)) ⬝ᵥ (K (fun i ↦ (ω i).1) *ᵥ (fun i ↦ η (ω i))) := by
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.measurable_sum Finset.univ fun i _ ↦ (hη_i i).mul ?_
      refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
      have hKij : Measurable fun ω : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
          K (fun i ↦ (ω i).1) i j :=
        (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hK_ω)
      exact hKij.mul (hη_i j)
    exact h1.inter (measurableSet_lt h_lhs h_rhs)
  have hprob : (Measure.pi fun _ : Fin n ↦ P).real E_noise ≤ (1 / 8 : ℝ) * Real.exp (-t) :=
    (measureReal_pi_dotProduct_mulVec_gt_le_of_testFun
      hη_meas hσ_η_nonneg hη_int hη_mgf n hG_meas K hK_meas hK_psd ht'_nn).trans hexp.le
  refine ⟨E_noise, hE_meas, hprob, fun ω hω hxG ↦ ?_⟩
  have hxG' : (fun i ↦ (ω i).1) ∈ G_X := by
    dsimp only [G_X]
    rw [Set.mem_ofPred_eq, ProbabilityTheory.sampleFeatureGramMatrix_def]
    simpa only [ProbabilityTheory.sampleFeatureGramMatrix_def] using hxG
  have hle : (fun i ↦ η (ω i)) ⬝ᵥ (K (fun i ↦ (ω i).1) *ᵥ (fun i ↦ η (ω i))) ≤
      σ_η ^ 2 * ((K (fun i ↦ (ω i).1)).trace +
        2 * √(((K (fun i ↦ (ω i).1) ^ 2).trace) * t') +
        2 * ‖K (fun i ↦ (ω i).1)‖ * t') := by
    by_contra hgt
    exact hω ⟨hxG', not_le.mp hgt⟩
  have hquad := whitenedDualGram_quad_bound_of_norm_sub_one_le_half hd hn
    (w := fun i ↦ WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ (ω i).1.ofLp)) hxG (σ := σ_η) ht'_nn
  have hmul8 : 8 * ((fun i ↦ η (ω i)) ⬝ᵥ (K (fun i ↦ (ω i).1) *ᵥ (fun i ↦ η (ω i)))) ≤
      8 * ((3 / 2 : ℝ) * σ_η ^ 2 * ((d : ℝ) + 2 * √((d : ℝ) * t') + 2 * t') / (n : ℝ)) :=
    mul_le_mul_of_nonneg_left (hle.trans hquad) (by norm_num : (0 : ℝ) ≤ 8)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_le : √((d : ℝ) * t') ≤ 2 * √((d : ℝ) * t) := by
    calc √((d : ℝ) * t') ≤ √((2 : ℝ) ^ 2 * ((d : ℝ) * t)) :=
          Real.sqrt_le_sqrt (by nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
      _ = 2 * √((d : ℝ) * t) := by
          rw [Real.sqrt_mul (sq_nonneg (2 : ℝ)), Real.sqrt_sq zero_le_two]
  have hfinal : 8 * ((3 / 2 : ℝ) * σ_η ^ 2 * ((d : ℝ) + 2 * √((d : ℝ) * t') + 2 * t') /
      (n : ℝ)) ≤ 48 * σ_η ^ 2 * ((d : ℝ) + 2 * √((d : ℝ) * t) + 2 * t) / (n : ℝ) := by
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    calc 8 * ((3 / 2 : ℝ) * σ_η ^ 2 * ((d : ℝ) + 2 * √((d : ℝ) * t') + 2 * t'))
        = 12 * σ_η ^ 2 * ((d : ℝ) + 2 * √((d : ℝ) * t') + 2 * t') := by ring
      _ ≤ 12 * σ_η ^ 2 * (4 * ((d : ℝ) + 2 * √((d : ℝ) * t) + 2 * t)) :=
          mul_le_mul_of_nonneg_left
            (by have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
                linarith [Real.sqrt_nonneg ((d : ℝ) * t)])
            (by positivity)
      _ = 48 * σ_η ^ 2 * ((d : ℝ) + 2 * √((d : ℝ) * t) + 2 * t) := by ring
  exact hmul8.trans hfinal

/-- **Hsu–Kakade–Zhang Random-Design Ordinary Least Squares Excess-Risk Inequality**: there exist
universal constants $C_0, C_1, C_2, C_3 > 0$ such that for any ambient dimension $d \ge 1$, sample
size $n \ge 1$, joint probability distribution $P$ on
$\mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d) \times \mathbb{R}$ with positive-definite
population second-moment matrix $S$, almost surely $\rho$-bounded and centered
$\sigma_x$-sub-Gaussian whitened covariate $W(z) = (S^{1/2})^{-1} z_1$, best linear
predictor $\theta_*$ with measurable $b$-bounded approximation error $g$ orthogonal to the
covariates and conditionally $\sigma_\eta$-sub-Gaussian noise $\eta$, and confidence parameter
$t > 0$ satisfying the sample-size condition $n \ge C_0 \rho^2 (d + t)$, with probability at least
$1 - 2 e^{-t}$ under the $n$-fold product measure $P^{\otimes n}$, every OLS estimator
$\widehat{\theta}$ satisfies
$$\|\widehat{\theta} - \theta_*\|_S^2
  \le \frac{C_1 \,\mathbb{E}[\|g(X) X\|_{S^{-1}}^2]\,(1 + \sqrt{8t})^2}{n}
    + \frac{C_2 \sigma_\eta^2 (d + 2\sqrt{d t} + 2 t)}{n}
    + \frac{C_3 (b^2 + \sigma_\eta^2) \rho^2 (1 + t)^2}{n^2}.$$

*Literature reference*: D. Hsu, S. M. Kakade, and T. Zhang, *Random design analysis of ridge
regression*, Proceedings of the 25th Annual Conference on Learning Theory (COLT 2012), JMLR
Workshop and Conference Proceedings, vol. 23, 2012, pp. 9.1–9.24 (Theorem 11). -/
theorem hsuKakadeZhang_ols_excessRisk :
    ∃ C₀ > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ C₃ > (0 : ℝ),
      ∀ {d n : ℕ}, 1 ≤ d → 1 ≤ n →
        ∀ (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
          (S : Matrix (Fin d) (Fin d) ℝ), S.PosDef →
          (∀ i j : Fin d, ∫ z, z.1.ofLp i * z.1.ofLp j ∂P = S i j) →
          ∀ {ρ σ_x : ℝ}, 0 < ρ →
            (∀ᵐ z ∂P, ‖WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ z.1.ofLp)‖ ≤ ρ) → 0 < σ_x →
            HasSubgaussianVectorMGF (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
              WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ z.1.ofLp)) 0 σ_x P →
            ∀ (θStar : EuclideanSpace ℝ (Fin d)),
              (∀ j : Fin d, ∫ z, z.1.ofLp j * (z.2 - inner ℝ θStar z.1) ∂P = 0) →
              ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ), Measurable g →
                ∀ (η : EuclideanSpace ℝ (Fin d) × ℝ → ℝ), Measurable η →
                  (∀ z, z.2 = inner ℝ θStar z.1 + g z.1 + η z) →
                  ∀ {b σ_η : ℝ}, 0 ≤ b → (∀ᵐ z ∂P, |g z.1| ≤ b) →
                    (∀ j : Fin d, ∫ z, z.1.ofLp j * g z.1 ∂P = 0) → 0 ≤ σ_η →
                    (∀ u : ℝ, Integrable (fun z ↦ Real.exp (u * η z)) P) →
                    (∀ (u : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ), Measurable f →
                      (∀ x, 0 ≤ f x ∧ f x ≤ 1) → ∫ z, f z.1 * Real.exp (u * η z) ∂P ≤
                        Real.exp (σ_η ^ 2 * u ^ 2 / 2) * ∫ z, f z.1 ∂P) →
                    ∀ {t : ℝ}, 0 < t → C₀ * ρ ^ 2 * ((d : ℝ) + t) ≤ (n : ℝ) →
                      1 - 2 * Real.exp (-t) ≤
                        (Measure.pi fun _ : Fin n ↦ P).real
                          {ω : Fin n → EuclideanSpace ℝ (Fin d) × ℝ |
                            ∀ θHat : EuclideanSpace ℝ (Fin d),
                              IsOlsEstimator (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) θHat →
                                covWeightedNormSq S (θHat - θStar) ≤
                                  C₁ * (∫ z, covWeightedNormSq S⁻¹ (g z.1 • z.1) ∂P) *
                                    (1 + √(8 * t)) ^ 2 / (n : ℝ) +
                                  C₂ * σ_η ^ 2 *
                                    ((d : ℝ) + 2 * √((d : ℝ) * t) + 2 * t) / (n : ℝ) +
                                  C₃ * (b ^ 2 + σ_η ^ 2) * ρ ^ 2 *
                                    (1 + t) ^ 2 / ((n : ℝ) ^ 2)} := by
  refine ⟨40, by norm_num, 16, by norm_num, 48, by norm_num, 64, by norm_num, ?_⟩
  intro d n hd hn P hP S hS hS_eq ρ σ_x hρ_pos hW_bdd _hσ_x_pos _hW_subG θStar _hθStar g
    hg_meas η hη_meas hY b σ_η hb_nonneg hg_bdd hg_orth hσ_η_nonneg hη_int hη_mgf t ht hn_cond
  let μn : Measure (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) := Measure.pi fun _ : Fin n ↦ P
  by_cases ht_le : t ≤ Real.log 2
  · have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-t) := by
      have hlog : Real.exp (-Real.log 2) = (1 / 2 : ℝ) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
      exact hlog.symm.trans_le (Real.exp_le_exp.mpr (neg_le_neg ht_le))
    have hnonpos : 1 - 2 * Real.exp (-t) ≤ 0 := by linarith
    exact hnonpos.trans measureReal_nonneg
  have ht_gt : Real.log 2 < t := not_le.mp ht_le
  let t' : ℝ := t + Real.log 8
  have hlog8_pos : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have ht'_pos : 0 < t' := add_pos ht hlog8_pos
  have ht'_lt : t' < 4 * t := by
    have hlog8_eq : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    dsimp only [t']
    linarith [ht_gt]
  have ht'_lin : (2 / 3 : ℝ) * t' ≤ 2 * (1 + t) := by
    have h1 := log_eight_le_three
    dsimp only [t']
    linarith
  have hexp_t' : Real.exp (-t') = (1 / 8 : ℝ) * Real.exp (-t) := by
    dsimp only [t']
    rw [neg_add, Real.exp_add]
    simp_rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 8)]
    ring
  let E_gram_X : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    {x | (1 / 2 : ℝ) < ‖ProbabilityTheory.sampleFeatureGramMatrix
      (fun i u ↦ (CFC.sqrt S)⁻¹ *ᵥ (u i).ofLp) x - 1‖}
  let E_gram : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
    {ω | (fun i ↦ (ω i).1) ∈ E_gram_X}
  have hE_gram_meas : MeasurableSet E_gram :=
    (measurableSet_sampleFeatureGramMatrix_sub_one_gt S (1 / 2)).preimage
      (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i))
  have hE_gram_prob : μn.real E_gram ≤ (1 / 2 : ℝ) * Real.exp (-t) := by
    rw [measureReal_pi_preimage_fst P (measurableSet_sampleFeatureGramMatrix_sub_one_gt S (1 / 2))]
    exact probReal_norm_whitenedGram_sub_one_gt_le hd hn P.fst S hS
      (integral_fst_mul_coord hS_eq) hρ_pos (ae_fst_whitened_norm_le S hW_bdd) ht hn_cond
  obtain ⟨E_bias, hE_bias_meas, hE_bias_prob, hbias_good⟩ :=
    ols_bias_tail_bound hn P S hS hW_bdd g hg_meas hb_nonneg hg_bdd hg_orth
      ht'_pos ht'_lt ht'_lin hexp_t'
  obtain ⟨E_noise, hE_noise_meas, hE_noise_prob, hnoise_good⟩ :=
    ols_noise_tail_bound hd hn P S η hη_meas hσ_η_nonneg hη_int hη_mgf
      ht'_pos.le ht'_lt.le hexp_t'
  let Bad := (E_gram ∪ E_bias) ∪ E_noise
  have hBad_meas : MeasurableSet Bad := (hE_gram_meas.union hE_bias_meas).union hE_noise_meas
  have hBad_prob : μn.real Bad ≤ 2 * Real.exp (-t) := by
    have h1 : μn.real Bad ≤ μn.real (E_gram ∪ E_bias) + μn.real E_noise :=
      measureReal_union_le _ _
    have h2 : μn.real (E_gram ∪ E_bias) ≤ μn.real E_gram + μn.real E_bias :=
      measureReal_union_le _ _
    have hexp_nn : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    linarith
  have hcompl : 1 - 2 * Real.exp (-t) ≤ μn.real Badᶜ := by
    rw [probReal_compl_eq_one_sub hBad_meas]
    linarith
  refine hcompl.trans (measureReal_mono fun ω hω θHat hθ ↦ ?_)
  have hω_gram : ω ∉ E_gram := fun h ↦ hω (Or.inl (Or.inl h))
  have hω_bias : ω ∉ E_bias := fun h ↦ hω (Or.inl (Or.inr h))
  have hω_noise : ω ∉ E_noise := fun h ↦ hω (Or.inr h)
  have hgram_le : ‖ProbabilityTheory.sampleFeatureGramMatrix
      (fun i (_ : Unit) ↦ (CFC.sqrt S)⁻¹ *ᵥ (ω i).1.ofLp) () - 1‖ ≤ (1 / 2 : ℝ) := by
    have hlt : ¬ (1 / 2 : ℝ) < ‖ProbabilityTheory.sampleFeatureGramMatrix
        (fun i u ↦ (CFC.sqrt S)⁻¹ *ᵥ (u i).ofLp) (fun i ↦ (ω i).1) - 1‖ := hω_gram
    rw [ProbabilityTheory.sampleFeatureGramMatrix_def] at hlt ⊢
    exact not_lt.mp hlt
  have hsplit := ols_excessRisk_det_split hd hS
    (x := fun i ↦ (ω i).1) (y := fun i ↦ (ω i).2)
    (g_val := fun i ↦ g (ω i).1) (η_val := fun i ↦ η (ω i))
    (fun i ↦ hY (ω i)) hθ hgram_le
  have hb_good := hbias_good ω hω_bias
  have hn_good := hnoise_good ω hω_noise hgram_le
  have hC3_mono : 64 * b ^ 2 * ρ ^ 2 * (1 + t) ^ 2 / ((n : ℝ) ^ 2) ≤
      64 * (b ^ 2 + σ_η ^ 2) * ρ ^ 2 * (1 + t) ^ 2 / ((n : ℝ) ^ 2) := by
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have hnonneg : 0 ≤ 64 * ρ ^ 2 * (1 + t) ^ 2 := by positivity
    nlinarith [sq_nonneg σ_η]
  linarith

private lemma measurableSet_isUnit_olsEmpiricalGram {d n : ℕ} :
    MeasurableSet {ω : Fin n → EuclideanSpace ℝ (Fin d) × ℝ |
      IsUnit (olsEmpiricalGram fun i ↦ (ω i).1)} := by
  have heq : {ω : Fin n → EuclideanSpace ℝ (Fin d) × ℝ |
      IsUnit (olsEmpiricalGram fun i ↦ (ω i).1)} =
      (fun (ω : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) i ↦ (ω i).1) ⁻¹'
        {x : Fin n → EuclideanSpace ℝ (Fin d) |
          IsUnit (ProbabilityTheory.sampleFeatureGramMatrix (fun i u ↦ (u i).ofLp) x)} := by
    ext ω
    simp [olsEmpiricalGram_def, ProbabilityTheory.sampleFeatureGramMatrix_def]
  rw [heq]
  exact (measurableSet_isUnit_sampleFeatureGramMatrix (d := d) (n := n)).preimage
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i))

/-- **Closed-Form OLS Estimator Excess-Risk Corollary**: combining
`hsuKakadeZhang_ols_gram_isUnit` and `hsuKakadeZhang_ols_excessRisk` yields joint Gram
invertibility and excess-risk control for the canonical closed-form estimator `olsEstimator`. -/
theorem hsuKakadeZhang_ols_excessRisk_olsEstimator :
    ∃ C₀ C₁ C₂ C₃ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      ∀ {d n : ℕ}, 1 ≤ d → 1 ≤ n →
        ∀ (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
          (S : Matrix (Fin d) (Fin d) ℝ), S.PosDef →
          (∀ i j : Fin d, ∫ z, z.1.ofLp i * z.1.ofLp j ∂P = S i j) →
          ∀ {ρ σ_x : ℝ}, 0 < ρ →
            (∀ᵐ z ∂P, ‖WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ z.1.ofLp)‖ ≤ ρ) → 0 < σ_x →
            HasSubgaussianVectorMGF (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
              WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ z.1.ofLp)) 0 σ_x P →
            ∀ (θStar : EuclideanSpace ℝ (Fin d)),
              (∀ j : Fin d, ∫ z, z.1.ofLp j * (z.2 - inner ℝ θStar z.1) ∂P = 0) →
              ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ), Measurable g →
                ∀ (η : EuclideanSpace ℝ (Fin d) × ℝ → ℝ), Measurable η →
                  (∀ z, z.2 = inner ℝ θStar z.1 + g z.1 + η z) →
                  ∀ {b σ_η : ℝ}, 0 ≤ b → (∀ᵐ z ∂P, |g z.1| ≤ b) →
                    (∀ j : Fin d, ∫ z, z.1.ofLp j * g z.1 ∂P = 0) → 0 ≤ σ_η →
                    (∀ u : ℝ, Integrable (fun z ↦ Real.exp (u * η z)) P) →
                    (∀ (u : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ), Measurable f →
                      (∀ x, 0 ≤ f x ∧ f x ≤ 1) → ∫ z, f z.1 * Real.exp (u * η z) ∂P ≤
                        Real.exp (σ_η ^ 2 * u ^ 2 / 2) * ∫ z, f z.1 ∂P) →
                    ∀ {t : ℝ}, 0 < t → C₀ * ρ ^ 2 * ((d : ℝ) + t) ≤ (n : ℝ) →
                      1 - 3 * Real.exp (-t) ≤
                        (Measure.pi fun _ : Fin n ↦ P).real
                          {ω : Fin n → EuclideanSpace ℝ (Fin d) × ℝ |
                            IsUnit (olsEmpiricalGram fun i ↦ (ω i).1) ∧
                            covWeightedNormSq S
                                (olsEstimator (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) - θStar) ≤
                              C₁ * (∫ z, covWeightedNormSq S⁻¹ (g z.1 • z.1) ∂P) *
                                (1 + √(8 * t)) ^ 2 / (n : ℝ) +
                              C₂ * σ_η ^ 2 *
                                ((d : ℝ) + 2 * √((d : ℝ) * t) + 2 * t) / (n : ℝ) +
                              C₃ * (b ^ 2 + σ_η ^ 2) * ρ ^ 2 *
                                (1 + t) ^ 2 / ((n : ℝ) ^ 2)} := by
  obtain ⟨C₀_u, hC₀_u, hgram⟩ := hsuKakadeZhang_ols_gram_isUnit
  obtain ⟨C₀_r, _hC₀_r, C₁, hC₁, C₂, hC₂, C₃, hC₃, hmain⟩ := hsuKakadeZhang_ols_excessRisk
  refine ⟨max C₀_u C₀_r, C₁, C₂, C₃, lt_of_lt_of_le hC₀_u (le_max_left _ _), hC₁, hC₂, hC₃, ?_⟩
  intro d n hd hn P hP S hS hS_eq ρ σ_x hρ_pos hW_bdd hσ_x_pos hW_subG θStar hθStar g hg_meas
    η hη_meas hY b σ_η hb_nonneg hg_bdd hg_orth hσ_η_nonneg hη_int hη_mgf t ht hn_cond
  have hd_t_nn : 0 ≤ ρ ^ 2 * ((d : ℝ) + t) :=
    mul_nonneg (sq_nonneg ρ) (add_nonneg (Nat.cast_nonneg d) ht.le)
  have hn_u : C₀_u * ρ ^ 2 * ((d : ℝ) + t) ≤ (n : ℝ) :=
    (by nlinarith [le_max_left C₀_u C₀_r] :
      C₀_u * ρ ^ 2 * ((d : ℝ) + t) ≤ max C₀_u C₀_r * ρ ^ 2 * ((d : ℝ) + t)).trans hn_cond
  have hn_r : C₀_r * ρ ^ 2 * ((d : ℝ) + t) ≤ (n : ℝ) :=
    (by nlinarith [le_max_right C₀_u C₀_r] :
      C₀_r * ρ ^ 2 * ((d : ℝ) + t) ≤ max C₀_u C₀_r * ρ ^ 2 * ((d : ℝ) + t)).trans hn_cond
  have hpA := hgram hd hn P S hS hS_eq hρ_pos hW_bdd ht hn_u
  have hpB := hmain hd hn P S hS hS_eq hρ_pos hW_bdd hσ_x_pos hW_subG θStar hθStar g hg_meas η
    hη_meas hY hb_nonneg hg_bdd hg_orth hσ_η_nonneg hη_int hη_mgf ht hn_r
  let μn := Measure.pi fun _ : Fin n ↦ P
  let A : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
    {ω | IsUnit (olsEmpiricalGram fun i ↦ (ω i).1)}
  let B : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
    {ω | ∀ θHat : EuclideanSpace ℝ (Fin d),
      IsOlsEstimator (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) θHat →
        covWeightedNormSq S (θHat - θStar) ≤
          C₁ * (∫ z, covWeightedNormSq S⁻¹ (g z.1 • z.1) ∂P) * (1 + √(8 * t)) ^ 2 / (n : ℝ) +
          C₂ * σ_η ^ 2 * ((d : ℝ) + 2 * √((d : ℝ) * t) + 2 * t) / (n : ℝ) +
          C₃ * (b ^ 2 + σ_η ^ 2) * ρ ^ 2 * (1 + t) ^ 2 / ((n : ℝ) ^ 2)}
  have hsub_inter : B ⊆ (A ∩ B) ∪ Aᶜ := fun ω hωB ↦ by
    by_cases hωA : ω ∈ A
    · exact Or.inl ⟨hωA, hωB⟩
    · exact Or.inr hωA
  have hunion : μn.real B ≤ μn.real (A ∩ B) + μn.real Aᶜ :=
    (measureReal_mono hsub_inter).trans (measureReal_union_le _ _)
  have hcompl : μn.real Aᶜ = 1 - μn.real A :=
    probReal_compl_eq_one_sub measurableSet_isUnit_olsEmpiricalGram
  have hinter : 1 - 3 * Real.exp (-t) ≤ μn.real (A ∩ B) := by
    change 1 - Real.exp (-t) ≤ μn.real A at hpA
    change 1 - 2 * Real.exp (-t) ≤ μn.real B at hpB
    linarith
  exact hinter.trans (measureReal_mono fun ω ⟨hωA, hωB⟩ ↦
    ⟨hωA, hωB _ (isOlsEstimator_olsEstimator _ hωA)⟩)

private lemma exp_add_exp_neg_le_two_mul_exp_half_sq (u : ℝ) :
    Real.exp u + Real.exp (-u) ≤ 2 * Real.exp (u ^ 2 / 2) := by
  let μ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_bool, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let X : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hbdd : ∀ᵐ b ∂μ, X b ∈ Icc (-1 : ℝ) 1 :=
    Filter.Eventually.of_forall fun b ↦ by cases b <;> simp [X]
  have hμ_pt : ∀ b : Bool, μ.real {b} = 2⁻¹ := fun b ↦ by simp [μ, measureReal_def]
  have hmean : ∫ b : Bool, X b ∂μ = 0 := by
    rw [integral_fintype Integrable.of_finite]; simp [hμ_pt, X]
  have hm := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    Measurable.of_discrete.aemeasurable hbdd hmean).mgf_le u
  have hnorm : (((‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = 1 := by
    change (‖(1 : ℝ) - (-1)‖ / 2) ^ 2 = 1; norm_num
  rw [mgf, hnorm, one_mul, integral_fintype Integrable.of_finite] at hm
  simp only [Fintype.sum_bool, hμ_pt, X, Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg,
    smul_eq_mul] at hm
  linarith

/-- **Intended-Domain Joint Hypothesis Inhabitation**: for every dimension $d \ge 1$, there exists
a Borel probability measure $P$ on $\mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d) \times
\mathbb{R}$ with isotropic covariance $S = 1$, non-degenerate noise scale $\sigma_\eta = 1 > 0$,
and bounded sub-Gaussian covariates ($\rho = \sigma_x = \sqrt{d}$) satisfying all distributional
hypotheses of `hsuKakadeZhang_ols_excessRisk`. -/
theorem exists_randomDesignOls_model {d : ℕ} (hd : 1 ≤ d) :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (_ : IsProbabilityMeasure P)
      (g : EuclideanSpace ℝ (Fin d) → ℝ) (η : EuclideanSpace ℝ (Fin d) × ℝ → ℝ),
      (1 : Matrix (Fin d) (Fin d) ℝ).PosDef ∧
      (∀ i j : Fin d, ∫ z, z.1.ofLp i * z.1.ofLp j ∂P = (1 : Matrix (Fin d) (Fin d) ℝ) i j) ∧
      0 < √(d : ℝ) ∧
      (∀ᵐ z ∂P, ‖WithLp.toLp 2
        ((CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *ᵥ z.1.ofLp)‖ ≤ √(d : ℝ)) ∧
      HasSubgaussianVectorMGF
        (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
          WithLp.toLp 2 ((CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *ᵥ z.1.ofLp))
        0 (√(d : ℝ)) P ∧
      (∀ j : Fin d, ∫ z, z.1.ofLp j * (z.2 - inner ℝ (0 : EuclideanSpace ℝ (Fin d)) z.1) ∂P = 0) ∧
      Measurable g ∧ Measurable η ∧
      (∀ z : EuclideanSpace ℝ (Fin d) × ℝ,
        z.2 = inner ℝ (0 : EuclideanSpace ℝ (Fin d)) z.1 + g z.1 + η z) ∧
      (∀ᵐ z ∂P, |g z.1| ≤ 0) ∧
      (∀ j : Fin d, ∫ z, z.1.ofLp j * g z.1 ∂P = 0) ∧
      (∀ u : ℝ, Integrable (fun z ↦ Real.exp (u * η z)) P) ∧
      ∀ (u : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ),
        Measurable f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
          ∫ z, f z.1 * Real.exp (u * η z) ∂P ≤
            Real.exp ((1 : ℝ) ^ 2 * u ^ 2 / 2) * ∫ z, f z.1 ∂P := by
  let v : Bool → Fin d → EuclideanSpace ℝ (Fin d) := fun bx k ↦
    (if bx then √(d : ℝ) else -√(d : ℝ)) • EuclideanSpace.single k 1
  let φ : (Bool × Bool × Fin d) → EuclideanSpace ℝ (Fin d) × ℝ := fun p ↦
    (v p.1 p.2.2, if p.2.1 then 1 else -1)
  have hφ_meas : Measurable φ := Measurable.of_discrete
  let μ₀ : Measure (Bool × Bool × Fin d) := ((4 * d : ℕ) : ℝ≥0∞)⁻¹ • Measure.count
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have h4d_ne : ((4 * d : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : 4 * d ≠ 0)
  have hprob₀ : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, smul_eq_mul]
    have hcard : Fintype.card (Bool × Bool × Fin d) = 4 * d := by
      simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; ring
    rw [hcard, show (((4 * d : ℕ) : ℕ∞) : ℝ≥0∞) = ((4 * d : ℕ) : ℝ≥0∞) from rfl]
    exact ENNReal.inv_mul_cancel h4d_ne (ENNReal.natCast_ne_top _)⟩
  let P : Measure (EuclideanSpace ℝ (Fin d) × ℝ) := μ₀.map φ
  have hprob : IsProbabilityMeasure P :=
    ⟨by rw [Measure.map_apply hφ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hμ₀_pt : ∀ p : Bool × Bool × Fin d, μ₀.real {p} = (4 * (d : ℝ))⁻¹ := fun p ↦ by
    simp [μ₀, measureReal_def]
  have hint_P : ∀ {h : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}, Measurable h → Integrable h P :=
    fun hh ↦ (integrable_map_measure hh.aestronglyMeasurable hφ_meas.aemeasurable).mpr
      Integrable.of_finite
  have hint_eq : ∀ {h : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}, Measurable h →
      ∫ z, h z ∂P = (4 * (d : ℝ))⁻¹ * ∑ p : Bool × Bool × Fin d, h (φ p) := fun hh ↦ by
    rw [integral_map hφ_meas.aemeasurable hh.aestronglyMeasurable,
      integral_fintype Integrable.of_finite]
    simp_rw [hμ₀_pt, smul_eq_mul, ← Finset.mul_sum]
  have hW_id : ∀ z : EuclideanSpace ℝ (Fin d) × ℝ,
      WithLp.toLp 2 ((CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *ᵥ z.1.ofLp) = z.1 := fun z ↦ by
    rw [CFC.sqrt_one, inv_one, Matrix.one_mulVec]
  have hv_apply : ∀ (bx : Bool) (k i : Fin d),
      (v bx k).ofLp i = (if bx then √(d : ℝ) else -√(d : ℝ)) * if i = k then 1 else 0 :=
    fun bx k i ↦ by cases bx <;> by_cases h : i = k <;> simp [v, EuclideanSpace.single, h]
  have hm_coord : ∀ i : Fin d, Measurable fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.1.ofLp i :=
    fun i ↦
      (measurable_pi_apply i).comp ((PiLp.continuous_ofLp 2 _).measurable.comp measurable_fst)
  refine ⟨P, hprob, fun _ ↦ 0, Prod.snd, Matrix.PosDef.one, ?_, Real.sqrt_pos.mpr hd_pos, ?_, ?_,
    ?_, measurable_const, measurable_snd, fun z ↦ by simp, by simp, fun j ↦ by simp,
    fun u ↦ hint_P (by fun_prop), ?_⟩
  · intro i j
    have hm_ij : Measurable fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.1.ofLp i * z.1.ofLp j :=
      (hm_coord i).mul (hm_coord j)
    rw [hint_eq hm_ij, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, φ, hv_apply]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hij : i = j
    · subst hij
      have hsq_sum : ∀ c : ℝ,
          ∑ k : Fin d, (c * if i = k then (1 : ℝ) else 0) * (c * if i = k then 1 else 0) =
            c ^ 2 := fun c ↦ by
        rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
        simp [sq]
      simp only [Matrix.one_apply_eq, hsq_sum, neg_sq, Real.sq_sqrt hd_pos.le]
      field_simp [hd_pos.ne']; ring
    · simp only [Matrix.one_apply_ne hij]
      have h0 : ∀ c : ℝ, ∑ k : Fin d,
          (c * if i = k then (1 : ℝ) else 0) * (c * if j = k then 1 else 0) = 0 := fun c ↦
        Finset.sum_eq_zero fun k _ ↦ by
          by_cases hik : i = k
          · subst hik; simp [Ne.symm hij]
          · simp [hik]
      rw [h0, h0]; ring
  · simp_rw [hW_id]
    have hm_set : MeasurableSet {z : EuclideanSpace ℝ (Fin d) × ℝ | ‖z.1‖ ≤ √(d : ℝ)} :=
      measurableSet_le (continuous_norm.comp continuous_fst).measurable measurable_const
    rw [ae_map_iff hφ_meas.aemeasurable hm_set]
    refine Filter.Eventually.of_forall fun p ↦ ?_
    change ‖v p.1 p.2.2‖ ≤ √(d : ℝ)
    simp only [v, norm_smul, PiLp.norm_single]
    cases p.1 <;> simp [abs_of_nonneg (Real.sqrt_nonneg _)]
  · simp_rw [hW_id]
    refine ⟨Real.sqrt_nonneg _, fun α ↦ ?_⟩
    have hm_exp : Measurable fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
        Real.exp (inner ℝ α (z.1 - 0)) :=
      (Real.continuous_exp.comp (continuous_const.inner
        (continuous_fst.sub continuous_const))).measurable
    refine ⟨hint_P hm_exp, ?_⟩
    rw [hint_eq hm_exp, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [sub_zero, φ, v, Bool.false_eq_true, ↓reduceIte, real_inner_smul_right,
      EuclideanSpace.inner_single_right, one_mul]
    have hk_le : ∀ k : Fin d,
        Real.exp (√(d : ℝ) * α.ofLp k) + Real.exp (-√(d : ℝ) * α.ofLp k) ≤
          2 * Real.exp (‖α‖ ^ 2 * √(d : ℝ) ^ 2 / 2) := fun k ↦ by
      have hk_norm : α.ofLp k ^ 2 ≤ ‖α‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
        calc α.ofLp k ^ 2 = ‖α.ofLp k‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
          _ ≤ ∑ i : Fin d, ‖α.ofLp i‖ ^ 2 := Finset.single_le_sum
              (f := fun i : Fin d ↦ ‖α.ofLp i‖ ^ 2) (fun i _ ↦ sq_nonneg _) (Finset.mem_univ k)
      have h2 : (√(d : ℝ) * α.ofLp k) ^ 2 / 2 ≤ ‖α‖ ^ 2 * √(d : ℝ) ^ 2 / 2 := by
        nlinarith [sq_nonneg (√(d : ℝ))]
      calc Real.exp (√(d : ℝ) * α.ofLp k) + Real.exp (-√(d : ℝ) * α.ofLp k)
          = Real.exp (√(d : ℝ) * α.ofLp k) + Real.exp (-(√(d : ℝ) * α.ofLp k)) := by ring_nf
        _ ≤ 2 * Real.exp ((√(d : ℝ) * α.ofLp k) ^ 2 / 2) :=
            exp_add_exp_neg_le_two_mul_exp_half_sq _
        _ ≤ 2 * Real.exp (‖α‖ ^ 2 * √(d : ℝ) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) zero_le_two
    have hpair := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hk_le k
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hpair
    have hsum_le : (∑ k : Fin d, Real.exp (√(d : ℝ) * α.ofLp k) +
        ∑ k : Fin d, Real.exp (√(d : ℝ) * α.ofLp k)) +
        (∑ k : Fin d, Real.exp (-√(d : ℝ) * α.ofLp k) +
        ∑ k : Fin d, Real.exp (-√(d : ℝ) * α.ofLp k)) ≤
        4 * (d : ℝ) * Real.exp (‖α‖ ^ 2 * √(d : ℝ) ^ 2 / 2) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ (4 * (d : ℝ))⁻¹)
    rwa [← mul_assoc, inv_mul_cancel₀ (by positivity : (4 * (d : ℝ)) ≠ 0), one_mul] at hmul
  · intro j
    have hm_j : Measurable fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
        z.1.ofLp j * (z.2 - inner ℝ (0 : EuclideanSpace ℝ (Fin d)) z.1) :=
      (hm_coord j).mul (measurable_snd.sub (continuous_const.inner continuous_fst).measurable)
    rw [hint_eq hm_j, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [inner_zero_left, sub_zero, φ, Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg,
      Finset.sum_neg_distrib]
    ring
  · intro u f hf hf_bdd
    have hm1 : Measurable fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ f z.1 * Real.exp (u * z.2) :=
      (hf.comp measurable_fst).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd))
    have hm2 : Measurable fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ f z.1 := hf.comp measurable_fst
    rw [hint_eq hm1, hint_eq hm2, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [φ, Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg, one_pow, one_mul]
    have hcos := exp_add_exp_neg_le_two_mul_exp_half_sq u
    have hterm : ∀ (bx : Bool) (k : Fin d),
        f (v bx k) * Real.exp u + f (v bx k) * Real.exp (-u) ≤
          Real.exp (u ^ 2 / 2) * (f (v bx k) + f (v bx k)) := fun bx k ↦
      by nlinarith [mul_le_mul_of_nonneg_left hcos (hf_bdd (v bx k)).1]
    have hsum1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm true k
    have hsum2 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm false k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1 hsum2
    have htot : (∑ k : Fin d, f (v true k) * Real.exp u +
          ∑ k : Fin d, f (v true k) * Real.exp (-u)) +
        (∑ k : Fin d, f (v false k) * Real.exp u +
          ∑ k : Fin d, f (v false k) * Real.exp (-u)) ≤
        Real.exp (u ^ 2 / 2) * ((∑ k : Fin d, (f (v true k) + f (v true k))) +
          ∑ k : Fin d, (f (v false k) + f (v false k))) := by linarith
    simp only [Finset.sum_add_distrib] at htot
    have hmul := mul_le_mul_of_nonneg_left htot (by positivity : 0 ≤ (4 * (d : ℝ))⁻¹)
    rwa [mul_left_comm (4 * (d : ℝ))⁻¹ (Real.exp (u ^ 2 / 2))] at hmul

end RandomDesignOLSPillar

end Statistics
