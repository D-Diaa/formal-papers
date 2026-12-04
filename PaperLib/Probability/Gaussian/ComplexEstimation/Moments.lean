module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Independence.Integration

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Complex Random Vector Moments and Linear Minimum Mean-Square Error Estimation

Reusable second-moment theory for complex random vectors `Ω → ι → ℂ`, Hermitian covariance and
cross-covariance matrices, uncorrelatedness, and the complex linear minimum mean-square error
(LMMSE) estimator with exact completion-of-squares global affine optimality and uniqueness.

## Main definitions

- `PaperLib.ProbabilityTheory.cvecMean`, `PaperLib.ProbabilityTheory.cvecSecondMoment`,
  `PaperLib.ProbabilityTheory.cvecCov`, `PaperLib.ProbabilityTheory.cvecCrossCov`,
  `PaperLib.ProbabilityTheory.IsCVecUncorrelated`: coordinatewise complex mean vector, raw
  second-moment matrix, Hermitian covariance and cross-covariance matrices, and uncorrelatedness.
- `PaperLib.ProbabilityTheory.clmmseGain`, `PaperLib.ProbabilityTheory.clmmseEst`: complex LMMSE
  gain matrix and affine estimator.

## Main results

- `PaperLib.ProbabilityTheory.cvecSecondMoment_eq_cvecCov_add`,
  `PaperLib.ProbabilityTheory.integral_norm_sq_eq_re_trace_cvecSecondMoment`,
  `PaperLib.ProbabilityTheory.integral_norm_sq_sub_cvecMean_eq_re_trace_cvecCov`,
  `PaperLib.ProbabilityTheory.integral_norm_sq_sub_const_eq`: complex second-moment decomposition
  and squared Euclidean norm expectation identities.
- `PaperLib.ProbabilityTheory.cvecMean_mulVec`, `PaperLib.ProbabilityTheory.cvecCov_mulVec`,
  `PaperLib.ProbabilityTheory.cvecCov_add_of_isCVecUncorrelated`,
  `PaperLib.ProbabilityTheory.IndepFun.isCVecUncorrelated`: affine equivariance, additivity under
  uncorrelatedness, and independence-to-uncorrelatedness bridge.
- `PaperLib.ProbabilityTheory.isCVecUncorrelated_sub_clmmseEst`,
  `PaperLib.ProbabilityTheory.cvecCov_sub_clmmseEst`,
  `PaperLib.ProbabilityTheory.integral_norm_sq_sub_affine_eq`,
  `PaperLib.ProbabilityTheory.integral_norm_sq_sub_clmmseEst_le_affine`,
  `PaperLib.ProbabilityTheory.eq_clmmseGain_of_integral_norm_sq_eq`,
  `PaperLib.ProbabilityTheory.posDef_smul_add_smul_one`: orthogonality principle, Schur-complement
  error covariance, global affine MSE optimality, gain uniqueness, and regularized positive
  definiteness.

## References

- P. J. Schreier and L. L. Scharf, *Statistical Signal Processing of Complex-Valued Data*,
  Cambridge University Press, 2010, DOI `10.1017/cbo9780511815911`.
- B. Picinbono, *Second-order complex random vectors and normal distributions*, IEEE Trans. Signal
  Process. **44** (1996), no. 10, 2637–2640, DOI `10.1109/78.539051`.
-/

public section

open MeasureTheory Matrix ProbabilityTheory
open scoped ComplexOrder

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Complex vector first and second moments -/

section ComplexVectorMoments

variable {Ω ι κ : Type*} [MeasurableSpace Ω]

/-- Squared modulus identity $\|z\|^2 = \mathrm{Re}(z \overline{z})$ on `ℂ`. -/
lemma norm_sq_eq_re_mul_star (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  have h : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by simpa [RCLike.star_def] using RCLike.mul_conj z
  rw [h, Complex.ofReal_re]

/-- Matrix multiplication preserves coordinatewise $L^2(P)$ membership of complex vectors. -/
lemma memLp_cvec_mulVec {ι' : Type*} [Fintype ι] {P : Measure Ω} (A : Matrix ι' ι ℂ)
    {X : Ω → ι → ℂ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (i' : ι') :
    MemLp (fun ω ↦ (A *ᵥ X ω) i') 2 P :=
  memLp_finsetSum Finset.univ fun i _ ↦ (hX i).const_mul (A i' i)

/-- Matrix multiplication preserves coordinatewise $P$-integrability of complex vectors. -/
lemma integrable_cvec_mulVec {ι' : Type*} [Fintype ι] {P : Measure Ω} (A : Matrix ι' ι ℂ)
    {X : Ω → ι → ℂ} (hX : ∀ i, Integrable (fun ω ↦ X ω i) P) (i' : ι') :
    Integrable (fun ω ↦ (A *ᵥ X ω) i') P :=
  integrable_finsetSum Finset.univ fun i _ ↦ (hX i).const_mul (A i' i)

/-- Coordinatewise expectation vector $\mathbb{E}_P[X]_i = \int_\Omega X(\omega)_i\,dP(\omega)$
of a complex random vector. -/
noncomputable def cvecMean (P : Measure Ω) (X : Ω → ι → ℂ) : ι → ℂ := fun i ↦ ∫ ω, X ω i ∂P
/-- Definitional formula for `cvecMean P X`. -/
lemma cvecMean_def (P : Measure Ω) (X : Ω → ι → ℂ) :
    cvecMean P X = fun i ↦ ∫ ω, X ω i ∂P := by rfl
/-- Coordinate `i` of `cvecMean P X`. -/
@[simp, grind =] lemma cvecMean_apply (P : Measure Ω) (X : Ω → ι → ℂ) (i : ι) :
    cvecMean P X i = ∫ ω, X ω i ∂P := by rfl
/-- Mean vector of the identically zero complex random vector. -/
@[simp] lemma cvecMean_zero (P : Measure Ω) : cvecMean P (0 : Ω → ι → ℂ) = 0 := by
  ext i; simp [cvecMean_apply]
/-- On a probability space, the mean of a constant complex vector `c` is `c`. -/
@[simp] lemma cvecMean_const (P : Measure Ω) [IsProbabilityMeasure P] (c : ι → ℂ) :
    cvecMean P (fun _ ↦ c) = c := by ext i; simp [cvecMean_apply]
/-- Commutation of `cvecMean` with negation. -/
@[simp] lemma cvecMean_neg (P : Measure Ω) (X : Ω → ι → ℂ) :
    cvecMean P (fun ω ↦ -X ω) = -cvecMean P X := funext fun i ↦ integral_neg (fun ω ↦ X ω i)
/-- Additivity of `cvecMean` for coordinatewise $P$-integrable complex random vectors. -/
lemma cvecMean_add {P : Measure Ω} {X Y : Ω → ι → ℂ}
    (hX : ∀ i, Integrable (fun ω ↦ X ω i) P) (hY : ∀ i, Integrable (fun ω ↦ Y ω i) P) :
    cvecMean P (fun ω ↦ X ω + Y ω) = cvecMean P X + cvecMean P Y :=
  funext fun i ↦ integral_add (hX i) (hY i)
/-- Linearity of `cvecMean` under subtraction of coordinatewise $P$-integrable vectors. -/
lemma cvecMean_sub {P : Measure Ω} {X Y : Ω → ι → ℂ}
    (hX : ∀ i, Integrable (fun ω ↦ X ω i) P) (hY : ∀ i, Integrable (fun ω ↦ Y ω i) P) :
    cvecMean P (fun ω ↦ X ω - Y ω) = cvecMean P X - cvecMean P Y :=
  funext fun i ↦ integral_sub (hX i) (hY i)
/-- Complex scalar homogeneity of `cvecMean`. -/
lemma cvecMean_smul (P : Measure Ω) (c : ℂ) (X : Ω → ι → ℂ) :
    cvecMean P (fun ω ↦ c • X ω) = c • cvecMean P X :=
  funext fun i ↦ integral_smul c (fun ω ↦ X ω i)
/-- Shift of `cvecMean` by adding a deterministic constant vector on the right. -/
lemma cvecMean_add_const {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ι → ℂ}
    (hX : ∀ i, Integrable (fun ω ↦ X ω i) P) (c : ι → ℂ) :
    cvecMean P (fun ω ↦ X ω + c) = cvecMean P X + c := by
  ext i; simp [cvecMean_apply, integral_add (hX i) (integrable_const _)]
/-- Shift of `cvecMean` by adding a deterministic constant vector on the left. -/
lemma cvecMean_const_add {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ι → ℂ}
    (hX : ∀ i, Integrable (fun ω ↦ X ω i) P) (c : ι → ℂ) :
    cvecMean P (fun ω ↦ c + X ω) = c + cvecMean P X := by
  ext i; simp [cvecMean_apply, integral_add (integrable_const _) (hX i)]
/-- Shift of `cvecMean` by subtracting a deterministic constant vector. -/
lemma cvecMean_sub_const {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ι → ℂ}
    (hX : ∀ i, Integrable (fun ω ↦ X ω i) P) (c : ι → ℂ) :
    cvecMean P (fun ω ↦ X ω - c) = cvecMean P X - c := by
  ext i; simp [cvecMean_apply, integral_sub (hX i) (integrable_const _)]

/-- Raw second-moment matrix
$\mathbb{E}_P[X X^\mathrm{H}]_{i, j} = \int_\Omega X(\omega)_i \overline{X(\omega)_j}\,dP$. -/
noncomputable def cvecSecondMoment (P : Measure Ω) (X : Ω → ι → ℂ) : Matrix ι ι ℂ :=
  fun i j ↦ ∫ ω, X ω i * star (X ω j) ∂P
/-- Definitional formula for `cvecSecondMoment P X`. -/
lemma cvecSecondMoment_def (P : Measure Ω) (X : Ω → ι → ℂ) :
    cvecSecondMoment P X = fun i j ↦ ∫ ω, X ω i * star (X ω j) ∂P := by rfl
/-- Entry `(i, j)` of `cvecSecondMoment P X`. -/
@[simp, grind =] lemma cvecSecondMoment_apply (P : Measure Ω) (X : Ω → ι → ℂ) (i j : ι) :
    cvecSecondMoment P X i j = ∫ ω, X ω i * star (X ω j) ∂P := by rfl
/-- Raw second-moment matrix of the identically zero complex random vector. -/
@[simp] lemma cvecSecondMoment_zero (P : Measure Ω) :
    cvecSecondMoment P (0 : Ω → ι → ℂ) = 0 := by
  ext i j; simp [cvecSecondMoment_apply]
/-- On a probability space, `cvecSecondMoment` of a constant vector `c` is
`Matrix.vecMulVec c (star c)`. -/
@[simp] lemma cvecSecondMoment_const (P : Measure Ω) [IsProbabilityMeasure P] (c : ι → ℂ) :
    cvecSecondMoment P (fun _ ↦ c) = Matrix.vecMulVec c (star c) := by
  ext i j; simp [cvecSecondMoment_apply, Matrix.vecMulVec_apply]
/-- Hermitian property of `cvecSecondMoment P X`. -/
theorem isHermitian_cvecSecondMoment (P : Measure Ω) (X : Ω → ι → ℂ) :
    (cvecSecondMoment P X).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, cvecSecondMoment_apply]
  change (starRingEnd ℂ) (∫ ω, X ω j * star (X ω i) ∂P) = ∫ ω, X ω i * star (X ω j) ∂P
  rw [← integral_conj]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  simp [mul_comm]
/-- Positive semidefiniteness of `cvecSecondMoment P X` for coordinatewise $L^2(P)$ complex
random vectors. -/
theorem posSemidef_cvecSecondMoment [Finite ι] {P : Measure Ω} {X : Ω → ι → ℂ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) : (cvecSecondMoment P X).PosSemidef := by
  cases nonempty_fintype ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_cvecSecondMoment P X)
    fun x ↦ ?_
  have hint : ∀ i j : ι, Integrable (fun ω ↦ star (x i) * (X ω i * star (X ω j)) * x j) P :=
    fun i j ↦ (((hX i).integrable_mul (hX j).star).const_mul (star (x i))).mul_const (x j)
  have hquad : star x ⬝ᵥ (cvecSecondMoment P X *ᵥ x) =
      ∫ ω, (∑ i : ι, star (x i) * X ω i) * star (∑ j : ι, star (x j) * X ω j) ∂P := by
    have hpt : (fun ω ↦ (∑ i : ι, star (x i) * X ω i) * star (∑ j : ι, star (x j) * X ω j)) =
        fun ω ↦ ∑ i : ι, ∑ j : ι, star (x i) * (X ω i * star (X ω j)) * x j := by
      ext ω
      simp only [star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpt, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
    simp only [dotProduct, Matrix.mulVec, cvecSecondMoment_apply, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_mul_const, integral_const_mul]; ring
  rw [hquad]
  have hreal : (fun ω ↦ (∑ i : ι, star (x i) * X ω i) * star (∑ j : ι, star (x j) * X ω j)) =
      fun ω ↦ ((‖∑ i : ι, star (x i) * X ω i‖ ^ 2 : ℝ) : ℂ) := by
    ext ω; simpa [RCLike.star_def] using RCLike.mul_conj (∑ i : ι, star (x i) * X ω i)
  rw [hreal, integral_complex_ofReal, Complex.zero_le_real]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Coordinatewise Hermitian covariance matrix
$\mathrm{Cov}_P(X)_{i, j} =
\int_\Omega (X_i - \mathbb{E}[X_i])\overline{(X_j - \mathbb{E}[X_j])}\,dP$. -/
noncomputable def cvecCov (P : Measure Ω) (X : Ω → ι → ℂ) : Matrix ι ι ℂ :=
  fun i j ↦ ∫ ω, (X ω i - cvecMean P X i) * star (X ω j - cvecMean P X j) ∂P
/-- Definitional formula for `cvecCov P X`. -/
lemma cvecCov_def (P : Measure Ω) (X : Ω → ι → ℂ) :
    cvecCov P X = fun i j ↦ ∫ ω, (X ω i - cvecMean P X i) * star (X ω j - cvecMean P X j) ∂P := by
  rfl
/-- Entry `(i, j)` of `cvecCov P X`. -/
@[simp, grind =] lemma cvecCov_apply (P : Measure Ω) (X : Ω → ι → ℂ) (i j : ι) :
    cvecCov P X i j = ∫ ω, (X ω i - cvecMean P X i) * star (X ω j - cvecMean P X j) ∂P := by rfl
/-- Characterization of `cvecCov P X` as the second moment of `X - cvecMean P X`. -/
lemma cvecCov_eq_cvecSecondMoment_sub (P : Measure Ω) (X : Ω → ι → ℂ) :
    cvecCov P X = cvecSecondMoment P (fun ω ↦ X ω - cvecMean P X) := by rfl
/-- Covariance matrix of the identically zero complex random vector. -/
@[simp] lemma cvecCov_zero (P : Measure Ω) : cvecCov P (0 : Ω → ι → ℂ) = 0 := by
  ext i j; simp [cvecCov_apply]
/-- On a probability space, the covariance matrix of a constant complex vector vanishes. -/
@[simp] lemma cvecCov_const (P : Measure Ω) [IsProbabilityMeasure P] (c : ι → ℂ) :
    cvecCov P (fun _ ↦ c) = 0 := by
  ext i j; simp [cvecCov_apply]
/-- Negation invariance of `cvecCov`. -/
@[simp] lemma cvecCov_neg (P : Measure Ω) (X : Ω → ι → ℂ) :
    cvecCov P (fun ω ↦ -X ω) = cvecCov P X := by
  ext i j
  simp only [cvecCov_apply, Pi.neg_apply, cvecMean_neg]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [show -X ω i - -cvecMean P X i = -(X ω i - cvecMean P X i) by ring,
    show -X ω j - -cvecMean P X j = -(X ω j - cvecMean P X j) by ring, star_neg, neg_mul_neg]
/-- Shift invariance of `cvecCov` under addition of a constant vector on the right. -/
@[simp] lemma cvecCov_add_const {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ι → ℂ}
    (hX : ∀ i, Integrable (fun ω ↦ X ω i) P) (c : ι → ℂ) :
    cvecCov P (fun ω ↦ X ω + c) = cvecCov P X := by
  ext i j
  simp only [cvecCov_apply, cvecMean_add_const hX c, Pi.add_apply]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  simp [add_sub_add_right_eq_sub]
/-- Shift invariance of `cvecCov` under addition of a constant vector on the left. -/
@[simp] lemma cvecCov_const_add {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ι → ℂ}
    (hX : ∀ i, Integrable (fun ω ↦ X ω i) P) (c : ι → ℂ) :
    cvecCov P (fun ω ↦ c + X ω) = cvecCov P X := by
  simpa only [add_comm c] using cvecCov_add_const hX c
/-- Shift invariance of `cvecCov` under subtraction of a constant vector. -/
@[simp] lemma cvecCov_sub_const {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ι → ℂ}
    (hX : ∀ i, Integrable (fun ω ↦ X ω i) P) (c : ι → ℂ) :
    cvecCov P (fun ω ↦ X ω - c) = cvecCov P X := by
  simpa only [sub_eq_add_neg] using cvecCov_add_const hX (-c)
/-- Hermitian property of `cvecCov P X`. -/
theorem isHermitian_cvecCov (P : Measure Ω) (X : Ω → ι → ℂ) : (cvecCov P X).IsHermitian := by
  rw [cvecCov_eq_cvecSecondMoment_sub]
  exact isHermitian_cvecSecondMoment P _
/-- Positive semidefiniteness of `cvecCov P X` for coordinatewise $L^2(P)$ complex random
vectors on a finite measure space. -/
theorem posSemidef_cvecCov [Finite ι] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ι → ℂ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) : (cvecCov P X).PosSemidef := by
  rw [cvecCov_eq_cvecSecondMoment_sub]
  exact posSemidef_cvecSecondMoment fun i ↦ (hX i).sub (memLp_const _)
/-- In finite dimension, `cvecCov P X` is positive definite iff it is invertible. -/
lemma posDef_cvecCov_iff_isUnit [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ι → ℂ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) :
    (cvecCov P X).PosDef ↔ IsUnit (cvecCov P X) :=
  (posSemidef_cvecCov hX).posDef_iff_isUnit

/-- Coordinatewise complex cross-covariance matrix
$\mathrm{Cov}_P(X, Y)_{i, j} =
\int_\Omega (X_i - \mathbb{E}[X_i])\overline{(Y_j - \mathbb{E}[Y_j])}\,dP$. -/
noncomputable def cvecCrossCov (P : Measure Ω) (X : Ω → ι → ℂ) (Y : Ω → κ → ℂ) :
    Matrix ι κ ℂ :=
  fun i j ↦ ∫ ω, (X ω i - cvecMean P X i) * star (Y ω j - cvecMean P Y j) ∂P
/-- Definitional formula for `cvecCrossCov P X Y`. -/
lemma cvecCrossCov_def (P : Measure Ω) (X : Ω → ι → ℂ) (Y : Ω → κ → ℂ) :
    cvecCrossCov P X Y =
      fun i j ↦ ∫ ω, (X ω i - cvecMean P X i) * star (Y ω j - cvecMean P Y j) ∂P := by rfl
/-- Entry `(i, j)` of `cvecCrossCov P X Y`. -/
@[simp, grind =] lemma cvecCrossCov_apply (P : Measure Ω) (X : Ω → ι → ℂ) (Y : Ω → κ → ℂ)
    (i : ι) (j : κ) :
    cvecCrossCov P X Y i j = ∫ ω, (X ω i - cvecMean P X i) * star (Y ω j - cvecMean P Y j) ∂P := by
  rfl
/-- Self cross-covariance coincides with `cvecCov`. -/
@[simp] lemma cvecCrossCov_self (P : Measure Ω) (X : Ω → ι → ℂ) :
    cvecCrossCov P X X = cvecCov P X := by rfl
/-- Cross-covariance with zero on the left vanishes. -/
@[simp] lemma cvecCrossCov_zero_left (P : Measure Ω) (Y : Ω → κ → ℂ) :
    cvecCrossCov P (0 : Ω → ι → ℂ) Y = 0 := by
  ext i j; simp [cvecCrossCov_apply]
/-- Cross-covariance with zero on the right vanishes. -/
@[simp] lemma cvecCrossCov_zero_right (P : Measure Ω) (X : Ω → ι → ℂ) :
    cvecCrossCov P X (0 : Ω → κ → ℂ) = 0 := by
  ext i j; simp [cvecCrossCov_apply]
/-- On a probability space, cross-covariance with a constant vector on the left vanishes. -/
@[simp] lemma cvecCrossCov_const_left (P : Measure Ω) [IsProbabilityMeasure P] (c : ι → ℂ)
    (Y : Ω → κ → ℂ) : cvecCrossCov P (fun _ ↦ c) Y = 0 := by
  ext i j; simp [cvecCrossCov_apply]
/-- On a probability space, cross-covariance with a constant vector on the right vanishes. -/
@[simp] lemma cvecCrossCov_const_right (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ι → ℂ)
    (c : κ → ℂ) : cvecCrossCov P X (fun _ ↦ c) = 0 := by
  ext i j; simp [cvecCrossCov_apply]
/-- Conjugate-transpose symmetry $\mathrm{Cov}_P(X, Y)^\mathrm{H} = \mathrm{Cov}_P(Y, X)$. -/
theorem conjTranspose_cvecCrossCov (P : Measure Ω) (X : Ω → ι → ℂ) (Y : Ω → κ → ℂ) :
    (cvecCrossCov P X Y)ᴴ = cvecCrossCov P Y X := by
  ext j i
  simp only [Matrix.conjTranspose_apply, cvecCrossCov_apply]
  change (starRingEnd ℂ) (∫ ω, (X ω i - cvecMean P X i) * star (Y ω j - cvecMean P Y j) ∂P) =
    ∫ ω, (Y ω j - cvecMean P Y j) * star (X ω i - cvecMean P X i) ∂P
  rw [← integral_conj]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  simp [mul_comm]
/-- Left shift invariance of `cvecCrossCov` under adding a constant vector on the right. -/
@[simp] lemma cvecCrossCov_add_const_left {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ι → ℂ} (hX : ∀ i, Integrable (fun ω ↦ X ω i) P) (c : ι → ℂ) (Y : Ω → κ → ℂ) :
    cvecCrossCov P (fun ω ↦ X ω + c) Y = cvecCrossCov P X Y := by
  ext i j
  simp only [cvecCrossCov_apply, cvecMean_add_const hX c, Pi.add_apply]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  simp [add_sub_add_right_eq_sub]
/-- Left shift invariance of `cvecCrossCov` under adding a constant vector on the left. -/
@[simp] lemma cvecCrossCov_const_add_left {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ι → ℂ} (hX : ∀ i, Integrable (fun ω ↦ X ω i) P) (c : ι → ℂ) (Y : Ω → κ → ℂ) :
    cvecCrossCov P (fun ω ↦ c + X ω) Y = cvecCrossCov P X Y := by
  simpa only [add_comm c] using cvecCrossCov_add_const_left hX c Y
/-- Left shift invariance of `cvecCrossCov` under subtracting a constant vector. -/
@[simp] lemma cvecCrossCov_sub_const_left {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ι → ℂ} (hX : ∀ i, Integrable (fun ω ↦ X ω i) P) (c : ι → ℂ) (Y : Ω → κ → ℂ) :
    cvecCrossCov P (fun ω ↦ X ω - c) Y = cvecCrossCov P X Y := by
  simpa only [sub_eq_add_neg] using cvecCrossCov_add_const_left hX (-c) Y
/-- Right shift invariance of `cvecCrossCov` under adding a constant vector on the right. -/
@[simp] lemma cvecCrossCov_add_const_right {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Ω → ι → ℂ) {Y : Ω → κ → ℂ} (hY : ∀ j, Integrable (fun ω ↦ Y ω j) P) (c : κ → ℂ) :
    cvecCrossCov P X (fun ω ↦ Y ω + c) = cvecCrossCov P X Y := by
  rw [← conjTranspose_cvecCrossCov P (fun ω ↦ Y ω + c) X, cvecCrossCov_add_const_left hY c X,
    conjTranspose_cvecCrossCov]
/-- Right shift invariance of `cvecCrossCov` under adding a constant vector on the left. -/
@[simp] lemma cvecCrossCov_const_add_right {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Ω → ι → ℂ) {Y : Ω → κ → ℂ} (hY : ∀ j, Integrable (fun ω ↦ Y ω j) P) (c : κ → ℂ) :
    cvecCrossCov P X (fun ω ↦ c + Y ω) = cvecCrossCov P X Y := by
  simpa only [add_comm c] using cvecCrossCov_add_const_right X hY c
/-- Right shift invariance of `cvecCrossCov` under subtracting a constant vector. -/
@[simp] lemma cvecCrossCov_sub_const_right {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Ω → ι → ℂ) {Y : Ω → κ → ℂ} (hY : ∀ j, Integrable (fun ω ↦ Y ω j) P) (c : κ → ℂ) :
    cvecCrossCov P X (fun ω ↦ Y ω - c) = cvecCrossCov P X Y := by
  simpa only [sub_eq_add_neg] using cvecCrossCov_add_const_right X hY (-c)

/-- Pairwise coordinatewise uncorrelatedness between complex random vectors $X$ and $Y$. -/
def IsCVecUncorrelated (P : Measure Ω) (X : Ω → ι → ℂ) (Y : Ω → κ → ℂ) : Prop :=
  ∀ i : ι, ∀ j : κ, cvecCrossCov P X Y i j = 0
/-- Definitional characterization of `IsCVecUncorrelated P X Y`. -/
@[grind =] lemma isCVecUncorrelated_iff (P : Measure Ω) (X : Ω → ι → ℂ) (Y : Ω → κ → ℂ) :
    IsCVecUncorrelated P X Y ↔ ∀ i : ι, ∀ j : κ, cvecCrossCov P X Y i j = 0 := by exact Iff.rfl
/-- Vanishing of `cvecCrossCov P X Y` is equivalent to `IsCVecUncorrelated P X Y`. -/
theorem cvecCrossCov_eq_zero_iff (P : Measure Ω) (X : Ω → ι → ℂ) (Y : Ω → κ → ℂ) :
    cvecCrossCov P X Y = 0 ↔ IsCVecUncorrelated P X Y :=
  ⟨fun h i j ↦ by simpa [cvecCrossCov_apply] using congrFun (congrFun h i) j,
   fun h ↦ Matrix.ext fun i j ↦ h i j⟩
/-- Uncorrelated complex random vectors have zero cross-covariance matrix. -/
theorem cvecCrossCov_eq_zero_of_isCVecUncorrelated {P : Measure Ω} {X : Ω → ι → ℂ}
    {Y : Ω → κ → ℂ} (h : IsCVecUncorrelated P X Y) : cvecCrossCov P X Y = 0 :=
  (cvecCrossCov_eq_zero_iff P X Y).mpr h
/-- Symmetry of `IsCVecUncorrelated`. -/
lemma IsCVecUncorrelated.symm {P : Measure Ω} {X : Ω → ι → ℂ} {Y : Ω → κ → ℂ}
    (h : IsCVecUncorrelated P X Y) : IsCVecUncorrelated P Y X := by
  rw [← cvecCrossCov_eq_zero_iff, ← conjTranspose_cvecCrossCov,
    cvecCrossCov_eq_zero_of_isCVecUncorrelated h, Matrix.conjTranspose_zero]
/-- On a probability space, a constant vector on the left is uncorrelated with any vector. -/
lemma isCVecUncorrelated_const_left {P : Measure Ω} [IsProbabilityMeasure P] (c : ι → ℂ)
    (Y : Ω → κ → ℂ) : IsCVecUncorrelated P (fun _ ↦ c) Y := by
  rw [← cvecCrossCov_eq_zero_iff, cvecCrossCov_const_left]
/-- On a probability space, a constant vector on the right is uncorrelated with any vector. -/
lemma isCVecUncorrelated_const_right {P : Measure Ω} [IsProbabilityMeasure P] (X : Ω → ι → ℂ)
    (c : κ → ℂ) : IsCVecUncorrelated P X (fun _ ↦ c) := by
  rw [← cvecCrossCov_eq_zero_iff, cvecCrossCov_const_right]

end ComplexVectorMoments

/-! ### Section 2: Second-moment decomposition, norm expectations, and equivariance -/

section ComplexSecondMomentEquivariance

variable {Ω ι ι' κ κ' : Type*} [MeasurableSpace Ω]

/-- Expanded raw-minus-mean-product formula for `cvecCrossCov P X Y` on a probability space. -/
theorem cvecCrossCov_eq_sub {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ι → ℂ}
    {Y : Ω → κ → ℂ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (i : ι) (j : κ) :
    cvecCrossCov P X Y i j =
      (∫ ω, X ω i * star (Y ω j) ∂P) - cvecMean P X i * star (cvecMean P Y j) := by
  let μX : ℂ := cvecMean P X i
  let μY : ℂ := cvecMean P Y j
  have hXi : Integrable (fun ω ↦ X ω i) P := (hX i).integrable one_le_two
  have hYj_star : Integrable (fun ω ↦ star (Y ω j)) P := (hY j).star.integrable one_le_two
  have hprod : Integrable (fun ω ↦ X ω i * star (Y ω j)) P := (hX i).integrable_mul (hY j).star
  have h1 : Integrable (fun ω ↦ X ω i * star (Y ω j) - X ω i * star μY) P :=
    hprod.sub (hXi.mul_const (star μY))
  have h2 : Integrable (fun ω ↦ μX * star (Y ω j) - μX * star μY) P :=
    (hYj_star.const_mul μX).sub (integrable_const _)
  have hpt : (fun ω ↦ (X ω i - μX) * star (Y ω j - μY)) =
      fun ω ↦ (X ω i * star (Y ω j) - X ω i * star μY) - (μX * star (Y ω j) - μX * star μY) := by
    ext ω; rw [star_sub]; ring
  rw [cvecCrossCov_apply]
  change ∫ ω, (X ω i - μX) * star (Y ω j - μY) ∂P = (∫ ω, X ω i * star (Y ω j) ∂P) - μX * star μY
  rw [hpt, integral_sub h1 h2, integral_sub hprod (hXi.mul_const (star μY)),
    integral_sub (hYj_star.const_mul μX) (integrable_const _),
    integral_mul_const, integral_const_mul, integral_const, probReal_univ, one_smul]
  have hstar_int : ∫ ω, star (Y ω j) ∂P = star μY := by
    change ∫ ω, (starRingEnd ℂ) (Y ω j) ∂P = (starRingEnd ℂ) (∫ ω, Y ω j ∂P)
    exact integral_conj
  rw [hstar_int]
  change (∫ ω, X ω i * star (Y ω j) ∂P) - μX * star μY - (μX * star μY - μX * star μY) =
    (∫ ω, X ω i * star (Y ω j) ∂P) - μX * star μY
  ring

/-- Entrywise raw-minus-outer-mean formula for `cvecCov P X` on a probability space. -/
theorem cvecCov_eq_sub {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ι → ℂ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (i j : ι) :
    cvecCov P X i j = cvecSecondMoment P X i j - cvecMean P X i * star (cvecMean P X j) := by
  simpa only [cvecCrossCov_self, cvecSecondMoment_apply] using cvecCrossCov_eq_sub hX hX i j

/-- Complex second-moment decomposition
$\mathbb{E}_P[X X^\mathrm{H}] = \mathrm{Cov}_P(X) + \mathbb{E}_P[X]\mathbb{E}_P[X]^\mathrm{H}$. -/
theorem cvecSecondMoment_eq_cvecCov_add {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ι → ℂ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) :
    cvecSecondMoment P X = cvecCov P X + Matrix.vecMulVec (cvecMean P X) (star (cvecMean P X)) := by
  ext i j
  rw [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply, cvecCov_eq_sub hX i j]
  ring

/-- Expected squared Euclidean norm equals the real part of the trace of `cvecSecondMoment`. -/
theorem integral_norm_sq_eq_re_trace_cvecSecondMoment [Fintype ι] {P : Measure Ω} {X : Ω → ι → ℂ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) :
    ∫ ω, ∑ i : ι, ‖X ω i‖ ^ 2 ∂P = (cvecSecondMoment P X).trace.re := by
  have hint_norm : ∀ i : ι, Integrable (fun ω ↦ ‖X ω i‖ ^ 2) P :=
    fun i ↦ (hX i).integrable_norm_pow (by norm_num)
  have hint_prod : ∀ i : ι, Integrable (fun ω ↦ X ω i * star (X ω i)) P :=
    fun i ↦ (hX i).integrable_mul (hX i).star
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_norm i]
  simp only [Matrix.trace, Matrix.diag_apply, cvecSecondMoment_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ∫ ω, ‖X ω i‖ ^ 2 ∂P = RCLike.re (∫ ω, X ω i * star (X ω i) ∂P)
  rw [← integral_re (hint_prod i)]
  refine integral_congr_ae (.of_forall fun ω ↦ norm_sq_eq_re_mul_star (X ω i))

/-- Expected squared centered Euclidean norm equals the real part of the trace of `cvecCov`. -/
theorem integral_norm_sq_sub_cvecMean_eq_re_trace_cvecCov [Fintype ι] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ι → ℂ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) :
    ∫ ω, ∑ i : ι, ‖X ω i - cvecMean P X i‖ ^ 2 ∂P = (cvecCov P X).trace.re := by
  rw [cvecCov_eq_cvecSecondMoment_sub]
  exact integral_norm_sq_eq_re_trace_cvecSecondMoment fun i ↦ (hX i).sub (memLp_const _)

/-- Parallel-axis (Steiner) identity for the expected squared Euclidean distance to a
deterministic complex vector `c`. -/
theorem integral_norm_sq_sub_const_eq [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ι → ℂ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (c : ι → ℂ) :
    ∫ ω, ∑ i : ι, ‖X ω i - c i‖ ^ 2 ∂P =
      (cvecCov P X).trace.re + ∑ i : ι, ‖cvecMean P X i - c i‖ ^ 2 := by
  let Y : Ω → ι → ℂ := fun ω ↦ X ω - c
  have hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 P := fun i ↦ (hX i).sub (memLp_const _)
  have hXint : ∀ i, Integrable (fun ω ↦ X ω i) P := fun i ↦ (hX i).integrable one_le_two
  have hmean : cvecMean P Y = cvecMean P X - c := cvecMean_sub_const hXint c
  have hcov : cvecCov P Y = cvecCov P X := cvecCov_sub_const hXint c
  have hmom := congrArg (fun M : Matrix ι ι ℂ ↦ M.trace.re) (cvecSecondMoment_eq_cvecCov_add hY)
  rw [Matrix.trace_add, Complex.add_re, hcov, hmean, Matrix.trace_vecMulVec] at hmom
  have hdot : ((cvecMean P X - c) ⬝ᵥ star (cvecMean P X - c)).re =
      ∑ i : ι, ‖cvecMean P X i - c i‖ ^ 2 := by
    simp only [dotProduct, Pi.sub_apply, Pi.star_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (norm_sq_eq_re_mul_star _).symm
  rw [← hdot, ← hmom]
  exact integral_norm_sq_eq_re_trace_cvecSecondMoment hY

/-- Linear equivariance $\mathbb{E}_P[A X] = A \mathbb{E}_P[X]$ of `cvecMean`. -/
lemma cvecMean_mulVec [Fintype ι] {P : Measure Ω} (A : Matrix ι' ι ℂ) {X : Ω → ι → ℂ}
    (hX : ∀ i, Integrable (fun ω ↦ X ω i) P) :
    cvecMean P (fun ω ↦ A *ᵥ X ω) = A *ᵥ cvecMean P X := by
  ext i'
  simp only [cvecMean_apply, Matrix.mulVec, dotProduct]
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hX i).const_mul (A i' i)]
  exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul (A i' i) _

/-- Affine equivariance $\mathbb{E}_P[A X + b] = A \mathbb{E}_P[X] + b$ of `cvecMean`. -/
lemma cvecMean_affine [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] (A : Matrix ι' ι ℂ)
    (b : ι' → ℂ) {X : Ω → ι → ℂ} (hX : ∀ i, Integrable (fun ω ↦ X ω i) P) :
    cvecMean P (fun ω ↦ A *ᵥ X ω + b) = A *ᵥ cvecMean P X + b := by
  rw [cvecMean_add_const (integrable_cvec_mulVec A hX) b, cvecMean_mulVec A hX]

/-- Linear equivariance $\mathbb{E}_P[(A X)(A X)^\mathrm{H}] =
A\,\mathbb{E}_P[X X^\mathrm{H}]\,A^\mathrm{H}$ of `cvecSecondMoment`. -/
theorem cvecSecondMoment_mulVec [Fintype ι] {P : Measure Ω} (A : Matrix ι' ι ℂ) {X : Ω → ι → ℂ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) :
    cvecSecondMoment P (fun ω ↦ A *ᵥ X ω) = A * cvecSecondMoment P X * Aᴴ := by
  ext i' j'
  have hint : ∀ a b : ι, Integrable (fun ω ↦ A i' a * (X ω a * star (X ω b)) * star (A j' b)) P :=
    fun a b ↦ (((hX a).integrable_mul (hX b).star).const_mul (A i' a)).mul_const (star (A j' b))
  have hpt : (fun ω ↦ (A *ᵥ X ω) i' * star ((A *ᵥ X ω) j')) =
      fun ω ↦ ∑ b : ι, ∑ a : ι, A i' a * (X ω a * star (X ω b)) * star (A j' b) := by
    ext ω
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  rw [cvecSecondMoment_apply, hpt, integral_finsetSum Finset.univ fun b _ ↦
    integrable_finsetSum Finset.univ fun a _ ↦ hint a b]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, cvecSecondMoment_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun a _ ↦ hint a b]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_mul_const, integral_const_mul]

/-- Linear equivariance $\mathrm{Cov}_P(A X) = A\,\mathrm{Cov}_P(X)\,A^\mathrm{H}$ of `cvecCov`. -/
theorem cvecCov_mulVec [Fintype ι] {P : Measure Ω} [IsFiniteMeasure P] (A : Matrix ι' ι ℂ)
    {X : Ω → ι → ℂ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) :
    cvecCov P (fun ω ↦ A *ᵥ X ω) = A * cvecCov P X * Aᴴ := by
  have hXint : ∀ i, Integrable (fun ω ↦ X ω i) P := fun i ↦ (hX i).integrable one_le_two
  have hcenter : (fun ω ↦ A *ᵥ X ω - cvecMean P (fun ω ↦ A *ᵥ X ω)) =
      fun ω ↦ A *ᵥ (X ω - cvecMean P X) := by
    ext ω i'; simp only [Pi.sub_apply, cvecMean_mulVec A hXint, Matrix.mulVec_sub]
  have hsub : ∀ i, MemLp (fun ω ↦ (X ω - cvecMean P X) i) 2 P :=
    fun i ↦ (hX i).sub (memLp_const _)
  rw [cvecCov_eq_cvecSecondMoment_sub, hcenter, cvecSecondMoment_mulVec A hsub,
    cvecCov_eq_cvecSecondMoment_sub]

/-- Affine equivariance $\mathrm{Cov}_P(A X + b) = A\,\mathrm{Cov}_P(X)\,A^\mathrm{H}$ of
`cvecCov`. -/
theorem cvecCov_affine [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] (A : Matrix ι' ι ℂ)
    (b : ι' → ℂ) {X : Ω → ι → ℂ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) :
    cvecCov P (fun ω ↦ A *ᵥ X ω + b) = A * cvecCov P X * Aᴴ := by
  have hAXint : ∀ i', Integrable (fun ω ↦ (A *ᵥ X ω) i') P :=
    integrable_cvec_mulVec A fun i ↦ (hX i).integrable one_le_two
  rw [cvecCov_add_const hAXint b, cvecCov_mulVec A hX]

/-- Left linear equivariance $\mathrm{Cov}_P(A X, Y) = A\,\mathrm{Cov}_P(X, Y)$. -/
theorem cvecCrossCov_mulVec_left [Fintype ι] {P : Measure Ω} [IsFiniteMeasure P]
    (A : Matrix ι' ι ℂ) {X : Ω → ι → ℂ} {Y : Ω → κ → ℂ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) :
    cvecCrossCov P (fun ω ↦ A *ᵥ X ω) Y = A * cvecCrossCov P X Y := by
  ext i' j
  have hXint : ∀ i, Integrable (fun ω ↦ X ω i) P := fun i ↦ (hX i).integrable one_le_two
  have hint : ∀ i : ι, Integrable
      (fun ω ↦ A i' i * ((X ω i - cvecMean P X i) * star (Y ω j - cvecMean P Y j))) P :=
    fun i ↦ (((hX i).sub (memLp_const _)).integrable_mul
      ((hY j).sub (memLp_const _)).star).const_mul (A i' i)
  have hpt : (fun ω ↦ ((A *ᵥ X ω) i' - cvecMean P (fun ω ↦ A *ᵥ X ω) i') *
        star (Y ω j - cvecMean P Y j)) =
      fun ω ↦ ∑ i : ι, A i' i * ((X ω i - cvecMean P X i) * star (Y ω j - cvecMean P Y j)) := by
    ext ω
    rw [cvecMean_mulVec A hXint, ← Pi.sub_apply, ← Matrix.mulVec_sub]
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [cvecCrossCov_apply, hpt, integral_finsetSum Finset.univ fun i _ ↦ hint i]
  simp only [Matrix.mul_apply, cvecCrossCov_apply]
  exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul (A i' i) _

/-- Right linear equivariance $\mathrm{Cov}_P(X, B Y) = \mathrm{Cov}_P(X, Y)\,B^\mathrm{H}$. -/
theorem cvecCrossCov_mulVec_right [Fintype κ] {P : Measure Ω} [IsFiniteMeasure P]
    (B : Matrix κ' κ ℂ) {X : Ω → ι → ℂ} {Y : Ω → κ → ℂ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) :
    cvecCrossCov P X (fun ω ↦ B *ᵥ Y ω) = cvecCrossCov P X Y * Bᴴ := by
  rw [← conjTranspose_cvecCrossCov P (fun ω ↦ B *ᵥ Y ω) X, cvecCrossCov_mulVec_left B hY hX,
    Matrix.conjTranspose_mul, conjTranspose_cvecCrossCov]

/-- Left affine equivariance $\mathrm{Cov}_P(A X + b, Y) = A\,\mathrm{Cov}_P(X, Y)$. -/
theorem cvecCrossCov_affine_left [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Matrix ι' ι ℂ) (b : ι' → ℂ) {X : Ω → ι → ℂ} {Y : Ω → κ → ℂ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) :
    cvecCrossCov P (fun ω ↦ A *ᵥ X ω + b) Y = A * cvecCrossCov P X Y := by
  have hAXint : ∀ i', Integrable (fun ω ↦ (A *ᵥ X ω) i') P :=
    integrable_cvec_mulVec A fun i ↦ (hX i).integrable one_le_two
  rw [cvecCrossCov_add_const_left hAXint b Y, cvecCrossCov_mulVec_left A hX hY]

/-- Right affine equivariance $\mathrm{Cov}_P(X, B Y + b) = \mathrm{Cov}_P(X, Y)\,B^\mathrm{H}$. -/
theorem cvecCrossCov_affine_right [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : Matrix κ' κ ℂ) (b : κ' → ℂ) {X : Ω → ι → ℂ} {Y : Ω → κ → ℂ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) :
    cvecCrossCov P X (fun ω ↦ B *ᵥ Y ω + b) = cvecCrossCov P X Y * Bᴴ := by
  have hBYint : ∀ j', Integrable (fun ω ↦ (B *ᵥ Y ω) j') P :=
    integrable_cvec_mulVec B fun j ↦ (hY j).integrable one_le_two
  rw [cvecCrossCov_add_const_right X hBYint b, cvecCrossCov_mulVec_right B hX hY]

/-- Sesquilinearity of `cvecCrossCov` in the left argument under vector addition. -/
lemma cvecCrossCov_add_left {P : Measure Ω} [IsFiniteMeasure P] {A B : Ω → ι → ℂ} {Y : Ω → κ → ℂ}
    (hA : ∀ i, MemLp (fun ω ↦ A ω i) 2 P) (hB : ∀ i, MemLp (fun ω ↦ B ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) :
    cvecCrossCov P (fun ω ↦ A ω + B ω) Y = cvecCrossCov P A Y + cvecCrossCov P B Y := by
  ext i j
  have hintA : Integrable (fun ω ↦ (A ω i - cvecMean P A i) * star (Y ω j - cvecMean P Y j)) P :=
    ((hA i).sub (memLp_const _)).integrable_mul ((hY j).sub (memLp_const _)).star
  have hintB : Integrable (fun ω ↦ (B ω i - cvecMean P B i) * star (Y ω j - cvecMean P Y j)) P :=
    ((hB i).sub (memLp_const _)).integrable_mul ((hY j).sub (memLp_const _)).star
  have hpt : (fun ω ↦ ((A ω + B ω) i - cvecMean P (fun ω ↦ A ω + B ω) i) *
        star (Y ω j - cvecMean P Y j)) =
      fun ω ↦ (A ω i - cvecMean P A i) * star (Y ω j - cvecMean P Y j) +
        (B ω i - cvecMean P B i) * star (Y ω j - cvecMean P Y j) := by
    ext ω
    rw [cvecMean_add (fun r ↦ (hA r).integrable one_le_two) (fun r ↦ (hB r).integrable one_le_two)]
    simp only [Pi.add_apply]; ring
  rw [Matrix.add_apply, cvecCrossCov_apply, cvecCrossCov_apply, cvecCrossCov_apply, hpt,
    integral_add hintA hintB]

/-- Sesquilinearity of `cvecCrossCov` in the right argument under vector addition. -/
lemma cvecCrossCov_add_right {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ι → ℂ}
    {A B : Ω → κ → ℂ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hA : ∀ j, MemLp (fun ω ↦ A ω j) 2 P) (hB : ∀ j, MemLp (fun ω ↦ B ω j) 2 P) :
    cvecCrossCov P X (fun ω ↦ A ω + B ω) = cvecCrossCov P X A + cvecCrossCov P X B := by
  rw [← conjTranspose_cvecCrossCov P (fun ω ↦ A ω + B ω) X, cvecCrossCov_add_left hA hB hX,
    Matrix.conjTranspose_add, conjTranspose_cvecCrossCov, conjTranspose_cvecCrossCov]

/-- Negation of the left argument negates `cvecCrossCov`. -/
@[simp] lemma cvecCrossCov_neg_left (P : Measure Ω) (A : Ω → ι → ℂ) (Y : Ω → κ → ℂ) :
    cvecCrossCov P (fun ω ↦ -A ω) Y = -cvecCrossCov P A Y := by
  ext i j
  simp only [Matrix.neg_apply, cvecCrossCov_apply, Pi.neg_apply, cvecMean_neg, ← integral_neg]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_); ring

/-- Negation of the right argument negates `cvecCrossCov`. -/
@[simp] lemma cvecCrossCov_neg_right (P : Measure Ω) (X : Ω → ι → ℂ) (B : Ω → κ → ℂ) :
    cvecCrossCov P X (fun ω ↦ -B ω) = -cvecCrossCov P X B := by
  rw [← conjTranspose_cvecCrossCov P (fun ω ↦ -B ω) X, cvecCrossCov_neg_left,
    Matrix.conjTranspose_neg, conjTranspose_cvecCrossCov]

/-- Sesquilinearity of `cvecCrossCov` in the left argument under vector subtraction. -/
lemma cvecCrossCov_sub_left {P : Measure Ω} [IsFiniteMeasure P] {A B : Ω → ι → ℂ} {Y : Ω → κ → ℂ}
    (hA : ∀ i, MemLp (fun ω ↦ A ω i) 2 P) (hB : ∀ i, MemLp (fun ω ↦ B ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) :
    cvecCrossCov P (fun ω ↦ A ω - B ω) Y = cvecCrossCov P A Y - cvecCrossCov P B Y := by
  have hBneg : ∀ i, MemLp (fun ω ↦ (-B ω) i) 2 P := fun i ↦ (hB i).neg
  rw [show (fun ω ↦ A ω - B ω) = fun ω ↦ A ω + (-B ω) by ext ω i; exact sub_eq_add_neg _ _,
    cvecCrossCov_add_left hA hBneg hY, cvecCrossCov_neg_left, sub_eq_add_neg]

/-- Sesquilinearity of `cvecCrossCov` in the right argument under vector subtraction. -/
lemma cvecCrossCov_sub_right {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ι → ℂ}
    {A B : Ω → κ → ℂ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hA : ∀ j, MemLp (fun ω ↦ A ω j) 2 P) (hB : ∀ j, MemLp (fun ω ↦ B ω j) 2 P) :
    cvecCrossCov P X (fun ω ↦ A ω - B ω) = cvecCrossCov P X A - cvecCrossCov P X B := by
  have hBneg : ∀ j, MemLp (fun ω ↦ (-B ω) j) 2 P := fun j ↦ (hB j).neg
  rw [show (fun ω ↦ A ω - B ω) = fun ω ↦ A ω + (-B ω) by ext ω j; exact sub_eq_add_neg _ _,
    cvecCrossCov_add_right hX hA hBneg, cvecCrossCov_neg_right, sub_eq_add_neg]

/-- Closure of `IsCVecUncorrelated` under addition on the left. -/
lemma isCVecUncorrelated_add_left {P : Measure Ω} [IsFiniteMeasure P] {A B : Ω → ι → ℂ}
    {Y : Ω → κ → ℂ} (hA : ∀ i, MemLp (fun ω ↦ A ω i) 2 P) (hB : ∀ i, MemLp (fun ω ↦ B ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (hAY : IsCVecUncorrelated P A Y)
    (hBY : IsCVecUncorrelated P B Y) : IsCVecUncorrelated P (fun ω ↦ A ω + B ω) Y := by
  rw [← cvecCrossCov_eq_zero_iff, cvecCrossCov_add_left hA hB hY,
    cvecCrossCov_eq_zero_of_isCVecUncorrelated hAY, cvecCrossCov_eq_zero_of_isCVecUncorrelated hBY,
    add_zero]

/-- Closure of `IsCVecUncorrelated` under addition on the right. -/
lemma isCVecUncorrelated_add_right {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ι → ℂ}
    {A B : Ω → κ → ℂ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hA : ∀ j, MemLp (fun ω ↦ A ω j) 2 P) (hB : ∀ j, MemLp (fun ω ↦ B ω j) 2 P)
    (hXA : IsCVecUncorrelated P X A) (hXB : IsCVecUncorrelated P X B) :
    IsCVecUncorrelated P X (fun ω ↦ A ω + B ω) :=
  (isCVecUncorrelated_add_left hA hB hX hXA.symm hXB.symm).symm

/-- Preservation of `IsCVecUncorrelated` under negation on the left. -/
lemma isCVecUncorrelated_neg_left {P : Measure Ω} {A : Ω → ι → ℂ} {Y : Ω → κ → ℂ}
    (hAY : IsCVecUncorrelated P A Y) : IsCVecUncorrelated P (fun ω ↦ -A ω) Y := by
  rw [← cvecCrossCov_eq_zero_iff, cvecCrossCov_neg_left,
    cvecCrossCov_eq_zero_of_isCVecUncorrelated hAY, neg_zero]

/-- Preservation of `IsCVecUncorrelated` under negation on the right. -/
lemma isCVecUncorrelated_neg_right {P : Measure Ω} {X : Ω → ι → ℂ} {B : Ω → κ → ℂ}
    (hXB : IsCVecUncorrelated P X B) : IsCVecUncorrelated P X (fun ω ↦ -B ω) :=
  (isCVecUncorrelated_neg_left hXB.symm).symm

/-- Closure of `IsCVecUncorrelated` under subtraction on the left. -/
lemma isCVecUncorrelated_sub_left {P : Measure Ω} [IsFiniteMeasure P] {A B : Ω → ι → ℂ}
    {Y : Ω → κ → ℂ} (hA : ∀ i, MemLp (fun ω ↦ A ω i) 2 P) (hB : ∀ i, MemLp (fun ω ↦ B ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (hAY : IsCVecUncorrelated P A Y)
    (hBY : IsCVecUncorrelated P B Y) : IsCVecUncorrelated P (fun ω ↦ A ω - B ω) Y := by
  rw [← cvecCrossCov_eq_zero_iff, cvecCrossCov_sub_left hA hB hY,
    cvecCrossCov_eq_zero_of_isCVecUncorrelated hAY, cvecCrossCov_eq_zero_of_isCVecUncorrelated hBY,
    sub_zero]

/-- Closure of `IsCVecUncorrelated` under subtraction on the right. -/
lemma isCVecUncorrelated_sub_right {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ι → ℂ}
    {A B : Ω → κ → ℂ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hA : ∀ j, MemLp (fun ω ↦ A ω j) 2 P) (hB : ∀ j, MemLp (fun ω ↦ B ω j) 2 P)
    (hXA : IsCVecUncorrelated P X A) (hXB : IsCVecUncorrelated P X B) :
    IsCVecUncorrelated P X (fun ω ↦ A ω - B ω) :=
  (isCVecUncorrelated_sub_left hA hB hX hXA.symm hXB.symm).symm

/-- Preservation of `IsCVecUncorrelated` under left matrix-vector multiplication. -/
lemma isCVecUncorrelated_mulVec_left [Fintype ι] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ι → ℂ} {Y : Ω → κ → ℂ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (hXY : IsCVecUncorrelated P X Y)
    (A : Matrix ι' ι ℂ) : IsCVecUncorrelated P (fun ω ↦ A *ᵥ X ω) Y := by
  rw [← cvecCrossCov_eq_zero_iff, cvecCrossCov_mulVec_left A hX hY,
    cvecCrossCov_eq_zero_of_isCVecUncorrelated hXY, Matrix.mul_zero]

/-- Preservation of `IsCVecUncorrelated` under right matrix-vector multiplication. -/
lemma isCVecUncorrelated_mulVec_right [Fintype κ] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ι → ℂ} {Y : Ω → κ → ℂ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (hXY : IsCVecUncorrelated P X Y)
    (B : Matrix κ' κ ℂ) : IsCVecUncorrelated P X (fun ω ↦ B *ᵥ Y ω) :=
  (isCVecUncorrelated_mulVec_left hY hX hXY.symm B).symm

/-- Covariance expansion $\mathrm{Cov}_P(X + Y) = \mathrm{Cov}_P(X) + \mathrm{Cov}_P(X, Y) +
\mathrm{Cov}_P(Y, X) + \mathrm{Cov}_P(Y)$. -/
theorem cvecCov_add {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ι → ℂ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 P) :
    cvecCov P (fun ω ↦ X ω + Y ω) =
      cvecCov P X + cvecCrossCov P X Y + cvecCrossCov P Y X + cvecCov P Y := by
  have hXY : ∀ i, MemLp (fun ω ↦ (X ω + Y ω) i) 2 P := fun i ↦ (hX i).add (hY i)
  rw [← cvecCrossCov_self, cvecCrossCov_add_left hX hY hXY,
    cvecCrossCov_add_right hX hX hY, cvecCrossCov_add_right hY hX hY,
    cvecCrossCov_self, cvecCrossCov_self]
  abel

/-- Covariance expansion $\mathrm{Cov}_P(X - Y) = \mathrm{Cov}_P(X) - \mathrm{Cov}_P(X, Y) -
\mathrm{Cov}_P(Y, X) + \mathrm{Cov}_P(Y)$. -/
theorem cvecCov_sub {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ι → ℂ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 P) :
    cvecCov P (fun ω ↦ X ω - Y ω) =
      cvecCov P X - cvecCrossCov P X Y - cvecCrossCov P Y X + cvecCov P Y := by
  have hXY : ∀ i, MemLp (fun ω ↦ (X ω - Y ω) i) 2 P := fun i ↦ (hX i).sub (hY i)
  rw [← cvecCrossCov_self, cvecCrossCov_sub_left hX hY hXY,
    cvecCrossCov_sub_right hX hX hY, cvecCrossCov_sub_right hY hX hY,
    cvecCrossCov_self, cvecCrossCov_self]
  abel

/-- Additivity of `cvecCov` for uncorrelated coordinatewise $L^2(P)$ complex random vectors. -/
theorem cvecCov_add_of_isCVecUncorrelated {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ι → ℂ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 P)
    (hXY : IsCVecUncorrelated P X Y) :
    cvecCov P (fun ω ↦ X ω + Y ω) = cvecCov P X + cvecCov P Y := by
  rw [cvecCov_add hX hY, cvecCrossCov_eq_zero_of_isCVecUncorrelated hXY,
    cvecCrossCov_eq_zero_of_isCVecUncorrelated hXY.symm]
  simp

/-- Additivity of `cvecCov` under subtraction of uncorrelated coordinatewise $L^2(P)$ complex
random vectors. -/
theorem cvecCov_sub_of_isCVecUncorrelated {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ι → ℂ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 P)
    (hXY : IsCVecUncorrelated P X Y) :
    cvecCov P (fun ω ↦ X ω - Y ω) = cvecCov P X + cvecCov P Y := by
  rw [cvecCov_sub hX hY, cvecCrossCov_eq_zero_of_isCVecUncorrelated hXY,
    cvecCrossCov_eq_zero_of_isCVecUncorrelated hXY.symm, sub_zero, sub_zero]

/-- Independent coordinatewise $L^2(P)$ complex random vectors are uncorrelated. -/
lemma IndepFun.isCVecUncorrelated {P : Measure Ω} {X : Ω → ι → ℂ} {Y : Ω → κ → ℂ}
    (h : X ⟂ᵢ[P] Y) (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) : IsCVecUncorrelated P X Y := by
  intro i j
  by_cases h' : ∀ᵐ ω ∂P, X ω i = 0
  · rw [cvecCrossCov_apply, cvecMean_apply, integral_eq_zero_of_ae h']
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h'] with ω hω
    simp [hω]
  · have hprob : IsProbabilityMeasure P :=
      (hX i).isProbabilityMeasure_of_indepFun (fun ω ↦ X ω i) (fun ω ↦ Y ω j) (by simp) (by simp)
        h' (h.comp (measurable_pi_apply i) (measurable_pi_apply j))
    have hind : (fun ω ↦ X ω i) ⟂ᵢ[P] (fun ω ↦ star (Y ω j)) :=
      h.comp (measurable_pi_apply i) (continuous_star.measurable.comp (measurable_pi_apply j))
    rw [cvecCrossCov_eq_sub hX hY i j,
      hind.integral_fun_mul_eq_mul_integral (hX i).aestronglyMeasurable
        (hY j).star.aestronglyMeasurable]
    have hstar : ∫ ω, star (Y ω j) ∂P = star (cvecMean P Y j) := by
      change ∫ ω, (starRingEnd ℂ) (Y ω j) ∂P = (starRingEnd ℂ) (∫ ω, Y ω j ∂P)
      exact integral_conj
    rw [hstar, cvecMean_apply, cvecMean_apply, sub_self]

end ComplexSecondMomentEquivariance

/-! ### Section 3: Complex LMMSE estimator and global affine optimality -/

section ComplexLMMSE

/-- Complex LMMSE gain matrix $K(\Sigma_{XY}, \Sigma_{YY}) = \Sigma_{XY} \Sigma_{YY}^{-1}$. -/
noncomputable def clmmseGain {n m : Type*} [Fintype m] [DecidableEq m]
    (covXY : Matrix n m ℂ) (covYY : Matrix m m ℂ) : Matrix n m ℂ :=
  covXY * covYY⁻¹
/-- Definitional formula for `clmmseGain`. -/
lemma clmmseGain_def {n m : Type*} [Fintype m] [DecidableEq m]
    (covXY : Matrix n m ℂ) (covYY : Matrix m m ℂ) :
    clmmseGain covXY covYY = covXY * covYY⁻¹ := by rfl
/-- Entry `(i, j)` of `clmmseGain covXY covYY`. -/
@[simp, grind =] lemma clmmseGain_apply {n m : Type*} [Fintype m] [DecidableEq m]
    (covXY : Matrix n m ℂ) (covYY : Matrix m m ℂ) (i : n) (j : m) :
    clmmseGain covXY covYY i j = (covXY * covYY⁻¹) i j := by rfl

/-- Complex LMMSE affine estimator
$\hat{x}(y) = \mu_X + \Sigma_{XY}\Sigma_{YY}^{-1}(y - \mu_Y)$. -/
noncomputable def clmmseEst {n m : Type*} [Fintype m] [DecidableEq m]
    (μX : n → ℂ) (μY : m → ℂ) (covXY : Matrix n m ℂ) (covYY : Matrix m m ℂ)
    (y : m → ℂ) : n → ℂ :=
  μX + clmmseGain covXY covYY *ᵥ (y - μY)
/-- Definitional formula for `clmmseEst`. -/
lemma clmmseEst_def {n m : Type*} [Fintype m] [DecidableEq m]
    (μX : n → ℂ) (μY : m → ℂ) (covXY : Matrix n m ℂ) (covYY : Matrix m m ℂ) (y : m → ℂ) :
    clmmseEst μX μY covXY covYY y = μX + clmmseGain covXY covYY *ᵥ (y - μY) := by rfl
/-- Coordinate `i` of `clmmseEst μX μY covXY covYY y`. -/
@[simp, grind =] lemma clmmseEst_apply {n m : Type*} [Fintype m] [DecidableEq m]
    (μX : n → ℂ) (μY : m → ℂ) (covXY : Matrix n m ℂ) (covYY : Matrix m m ℂ)
    (y : m → ℂ) (i : n) :
    clmmseEst μX μY covXY covYY y i = μX i + (clmmseGain covXY covYY *ᵥ (y - μY)) i := by rfl

section AlgebraicGainIdentities

variable {n m : Type*} [Fintype m] [DecidableEq m]

/-- Normal-equation identity $K \Sigma_{YY} = \Sigma_{XY}$ whenever $\Sigma_{YY}$ is a unit. -/
theorem clmmseGain_mul (covXY : Matrix n m ℂ) {covYY : Matrix m m ℂ} (hU : IsUnit covYY) :
    clmmseGain covXY covYY * covYY = covXY := by
  have hinv := Matrix.nonsing_inv_mul _ (covYY.isUnit_iff_isUnit_det.mp hU)
  rw [clmmseGain_def, Matrix.mul_assoc, hinv, Matrix.mul_one]

/-- Conjugate-transpose normal-equation identity $\Sigma_{YY} K^\mathrm{H} = \Sigma_{XY}^\mathrm{H}$
whenever $\Sigma_{YY}$ is Hermitian and invertible. -/
theorem mul_conjTranspose_clmmseGain (covXY : Matrix n m ℂ) {covYY : Matrix m m ℂ}
    (hH : covYY.IsHermitian) (hU : IsUnit covYY) :
    covYY * (clmmseGain covXY covYY)ᴴ = covXYᴴ := by
  simpa only [Matrix.conjTranspose_mul, hH.eq] using
    congrArg Matrix.conjTranspose (clmmseGain_mul covXY hU)

/-- Quadratic identity $K \Sigma_{YY} K^\mathrm{H} = \Sigma_{XY} \Sigma_{YY}^{-1}
\Sigma_{XY}^\mathrm{H}$ whenever $\Sigma_{YY}$ is Hermitian and invertible. -/
theorem clmmseGain_mul_mul_conjTranspose (covXY : Matrix n m ℂ) {covYY : Matrix m m ℂ}
    (hH : covYY.IsHermitian) (hU : IsUnit covYY) :
    clmmseGain covXY covYY * covYY * (clmmseGain covXY covYY)ᴴ =
      covXY * covYY⁻¹ * covXYᴴ := by
  rw [Matrix.mul_assoc, mul_conjTranspose_clmmseGain covXY hH hU, clmmseGain_def]

end AlgebraicGainIdentities

section EstimatorProperties

variable {Ω n m : Type*} [MeasurableSpace Ω] [Fintype m] [DecidableEq m]

/-- Any affine function of a coordinatewise $L^2(P)$ complex random vector belongs to $L^2(P)$. -/
lemma memLp_clmmseEst {P : Measure Ω} [IsFiniteMeasure P] (μX : n → ℂ) (μY : m → ℂ)
    (covXY : Matrix n m ℂ) (covYY : Matrix m m ℂ) {Y : Ω → m → ℂ}
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (i : n) :
    MemLp (fun ω ↦ clmmseEst μX μY covXY covYY (Y ω) i) 2 P :=
  (memLp_const _).add (memLp_cvec_mulVec (clmmseGain covXY covYY)
    (fun j ↦ (hY j).sub (memLp_const _)) i)

/-- Unbiasedness of the complex LMMSE estimator:
$\mathbb{E}_P[\hat{X}] = \mathbb{E}_P[X]$. -/
theorem cvecMean_clmmseEst {P : Measure Ω} [IsProbabilityMeasure P] (X : Ω → n → ℂ)
    {Y : Ω → m → ℂ} (hY : ∀ j, Integrable (fun ω ↦ Y ω j) P) :
    cvecMean P (fun ω ↦ clmmseEst (cvecMean P X) (cvecMean P Y)
      (cvecCrossCov P X Y) (cvecCov P Y) (Y ω)) = cvecMean P X := by
  let Yc : Ω → m → ℂ := fun ω ↦ Y ω - cvecMean P Y
  have hsub : ∀ j, Integrable (fun ω ↦ Yc ω j) P := fun j ↦ (hY j).sub (integrable_const _)
  have hmul := integrable_cvec_mulVec (clmmseGain (cvecCrossCov P X Y) (cvecCov P Y)) hsub
  change cvecMean P (fun ω ↦ cvecMean P X +
    clmmseGain (cvecCrossCov P X Y) (cvecCov P Y) *ᵥ Yc ω) = cvecMean P X
  rw [cvecMean_const_add hmul, cvecMean_mulVec _ hsub]
  have hYc : cvecMean P Yc = 0 := by rw [cvecMean_sub_const hY, sub_self]
  rw [hYc, Matrix.mulVec_zero, add_zero]

/-- Covariance of the complex LMMSE estimator:
$\mathrm{Cov}_P(\hat{X}) = \Sigma_{XY} \Sigma_{YY}^{-1} \Sigma_{XY}^\mathrm{H}$. -/
theorem cvecCov_clmmseEst {P : Measure Ω} [IsProbabilityMeasure P] (X : Ω → n → ℂ)
    {Y : Ω → m → ℂ} (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (hYY : IsUnit (cvecCov P Y)) :
    cvecCov P (fun ω ↦ clmmseEst (cvecMean P X) (cvecMean P Y)
      (cvecCrossCov P X Y) (cvecCov P Y) (Y ω)) =
      cvecCrossCov P X Y * (cvecCov P Y)⁻¹ * (cvecCrossCov P X Y)ᴴ := by
  let Yc : Ω → m → ℂ := fun ω ↦ Y ω - cvecMean P Y
  have hYint : ∀ j, Integrable (fun ω ↦ Y ω j) P := fun j ↦ (hY j).integrable one_le_two
  have hsub : ∀ j, MemLp (fun ω ↦ Yc ω j) 2 P := fun j ↦ (hY j).sub (memLp_const _)
  have hmul_int := integrable_cvec_mulVec (clmmseGain (cvecCrossCov P X Y) (cvecCov P Y))
    (fun j ↦ (hsub j).integrable one_le_two)
  change cvecCov P (fun ω ↦ cvecMean P X +
    clmmseGain (cvecCrossCov P X Y) (cvecCov P Y) *ᵥ Yc ω) = _
  rw [cvecCov_const_add hmul_int, cvecCov_mulVec _ hsub]
  have hYc : cvecCov P Yc = cvecCov P Y := cvecCov_sub_const hYint _
  rw [hYc]
  exact clmmseGain_mul_mul_conjTranspose (cvecCrossCov P X Y) (isHermitian_cvecCov P Y) hYY

/-- Specialization of `cvecCov_clmmseEst` when `(cvecCov P Y).PosDef`. -/
theorem cvecCov_clmmseEst_of_posDef {P : Measure Ω} [IsProbabilityMeasure P] (X : Ω → n → ℂ)
    {Y : Ω → m → ℂ} (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (hYY : (cvecCov P Y).PosDef) :
    cvecCov P (fun ω ↦ clmmseEst (cvecMean P X) (cvecMean P Y)
      (cvecCrossCov P X Y) (cvecCov P Y) (Y ω)) =
      cvecCrossCov P X Y * (cvecCov P Y)⁻¹ * (cvecCrossCov P X Y)ᴴ :=
  cvecCov_clmmseEst X hY hYY.isUnit

/-- Raw second-moment matrix of the complex LMMSE estimator:
$\mathbb{E}_P[\hat{X}\hat{X}^\mathrm{H}] =
\Sigma_{XY}\Sigma_{YY}^{-1}\Sigma_{XY}^\mathrm{H} + \mu_X \mu_X^\mathrm{H}$. -/
theorem cvecSecondMoment_clmmseEst {P : Measure Ω} [IsProbabilityMeasure P] (X : Ω → n → ℂ)
    {Y : Ω → m → ℂ} (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (hYY : IsUnit (cvecCov P Y)) :
    cvecSecondMoment P (fun ω ↦ clmmseEst (cvecMean P X) (cvecMean P Y)
      (cvecCrossCov P X Y) (cvecCov P Y) (Y ω)) =
      cvecCrossCov P X Y * (cvecCov P Y)⁻¹ * (cvecCrossCov P X Y)ᴴ +
        Matrix.vecMulVec (cvecMean P X) (star (cvecMean P X)) := by
  have hEst : ∀ i, MemLp (fun ω ↦ clmmseEst (cvecMean P X) (cvecMean P Y)
      (cvecCrossCov P X Y) (cvecCov P Y) (Y ω) i) 2 P :=
    memLp_clmmseEst _ _ _ _ hY
  rw [cvecSecondMoment_eq_cvecCov_add hEst, cvecCov_clmmseEst X hY hYY,
    cvecMean_clmmseEst X fun j ↦ (hY j).integrable one_le_two]

/-- Specialization of `cvecSecondMoment_clmmseEst` when `(cvecCov P Y).PosDef`. -/
theorem cvecSecondMoment_clmmseEst_of_posDef {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Ω → n → ℂ) {Y : Ω → m → ℂ} (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P)
    (hYY : (cvecCov P Y).PosDef) :
    cvecSecondMoment P (fun ω ↦ clmmseEst (cvecMean P X) (cvecMean P Y)
      (cvecCrossCov P X Y) (cvecCov P Y) (Y ω)) =
      cvecCrossCov P X Y * (cvecCov P Y)⁻¹ * (cvecCrossCov P X Y)ᴴ +
        Matrix.vecMulVec (cvecMean P X) (star (cvecMean P X)) :=
  cvecSecondMoment_clmmseEst X hY hYY.isUnit

/-- **LMMSE orthogonality principle against the observation $Y$**: the estimation error
$X - \hat{X}$ is uncorrelated with $Y$. -/
theorem isCVecUncorrelated_sub_clmmseEst {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → n → ℂ} {Y : Ω → m → ℂ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (hYY : IsUnit (cvecCov P Y)) :
    IsCVecUncorrelated P (fun ω ↦ X ω - clmmseEst (cvecMean P X) (cvecMean P Y)
      (cvecCrossCov P X Y) (cvecCov P Y) (Y ω)) Y := by
  let K := clmmseGain (cvecCrossCov P X Y) (cvecCov P Y)
  let Yc : Ω → m → ℂ := fun ω ↦ Y ω - cvecMean P Y
  have hEst : ∀ i, MemLp (fun ω ↦ clmmseEst (cvecMean P X) (cvecMean P Y)
      (cvecCrossCov P X Y) (cvecCov P Y) (Y ω) i) 2 P :=
    memLp_clmmseEst _ _ _ _ hY
  have hYint : ∀ j, Integrable (fun ω ↦ Y ω j) P := fun j ↦ (hY j).integrable one_le_two
  have hsub : ∀ j, MemLp (fun ω ↦ Yc ω j) 2 P := fun j ↦ (hY j).sub (memLp_const _)
  have hmul_int := integrable_cvec_mulVec K (fun j ↦ (hsub j).integrable one_le_two)
  rw [← cvecCrossCov_eq_zero_iff, cvecCrossCov_sub_left hX hEst hY]
  have hcross : cvecCrossCov P (fun ω ↦ clmmseEst (cvecMean P X) (cvecMean P Y)
      (cvecCrossCov P X Y) (cvecCov P Y) (Y ω)) Y = cvecCrossCov P X Y := by
    change cvecCrossCov P (fun ω ↦ cvecMean P X + K *ᵥ Yc ω) Y = cvecCrossCov P X Y
    rw [cvecCrossCov_const_add_left hmul_int, cvecCrossCov_mulVec_left K hsub hY]
    have hYc : cvecCrossCov P Yc Y = cvecCov P Y := by
      rw [cvecCrossCov_sub_const_left hYint, cvecCrossCov_self]
    rw [hYc]
    exact clmmseGain_mul (cvecCrossCov P X Y) hYY
  rw [hcross, sub_self]

/-- Specialization of `isCVecUncorrelated_sub_clmmseEst` when `(cvecCov P Y).PosDef`. -/
theorem isCVecUncorrelated_sub_clmmseEst_of_posDef {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → n → ℂ} {Y : Ω → m → ℂ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (hYY : (cvecCov P Y).PosDef) :
    IsCVecUncorrelated P (fun ω ↦ X ω - clmmseEst (cvecMean P X) (cvecMean P Y)
      (cvecCrossCov P X Y) (cvecCov P Y) (Y ω)) Y :=
  isCVecUncorrelated_sub_clmmseEst hX hY hYY.isUnit

/-- **LMMSE orthogonality principle against the estimator $\hat{X}$**: the estimation error
$X - \hat{X}$ is uncorrelated with $\hat{X}$. -/
theorem isCVecUncorrelated_sub_clmmseEst_est {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → n → ℂ} {Y : Ω → m → ℂ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (hYY : IsUnit (cvecCov P Y)) :
    IsCVecUncorrelated P
      (fun ω ↦ X ω - clmmseEst (cvecMean P X) (cvecMean P Y)
        (cvecCrossCov P X Y) (cvecCov P Y) (Y ω))
      (fun ω ↦ clmmseEst (cvecMean P X) (cvecMean P Y)
        (cvecCrossCov P X Y) (cvecCov P Y) (Y ω)) := by
  let K := clmmseGain (cvecCrossCov P X Y) (cvecCov P Y)
  have hEst : ∀ i, MemLp (fun ω ↦ clmmseEst (cvecMean P X) (cvecMean P Y)
      (cvecCrossCov P X Y) (cvecCov P Y) (Y ω) i) 2 P :=
    memLp_clmmseEst _ _ _ _ hY
  have hErr : ∀ i, MemLp (fun ω ↦ (X ω - clmmseEst (cvecMean P X) (cvecMean P Y)
      (cvecCrossCov P X Y) (cvecCov P Y) (Y ω)) i) 2 P :=
    fun i ↦ (hX i).sub (hEst i)
  have hYint : ∀ j, Integrable (fun ω ↦ Y ω j) P := fun j ↦ (hY j).integrable one_le_two
  have hsub : ∀ j, MemLp (fun ω ↦ Y ω j - cvecMean P Y j) 2 P :=
    fun j ↦ (hY j).sub (memLp_const _)
  have hmul_int : ∀ i, Integrable (fun ω ↦ (K *ᵥ (Y ω - cvecMean P Y)) i) P :=
    integrable_cvec_mulVec K fun j ↦ (hsub j).integrable one_le_two
  have hErr_Y := isCVecUncorrelated_sub_clmmseEst hX hY hYY
  have hErr_Ysub : IsCVecUncorrelated P (fun ω ↦ X ω - clmmseEst (cvecMean P X) (cvecMean P Y)
      (cvecCrossCov P X Y) (cvecCov P Y) (Y ω)) (fun ω ↦ Y ω - cvecMean P Y) := by
    rw [← cvecCrossCov_eq_zero_iff, cvecCrossCov_sub_const_right _ hYint,
      cvecCrossCov_eq_zero_of_isCVecUncorrelated hErr_Y]
  rw [← cvecCrossCov_eq_zero_iff]
  change cvecCrossCov P _ (fun ω ↦ cvecMean P X + K *ᵥ (Y ω - cvecMean P Y)) = 0
  rw [cvecCrossCov_const_add_right _ hmul_int]
  exact cvecCrossCov_eq_zero_of_isCVecUncorrelated
    (isCVecUncorrelated_mulVec_right hErr hsub hErr_Ysub K)

/-- Specialization of `isCVecUncorrelated_sub_clmmseEst_est` when `(cvecCov P Y).PosDef`. -/
theorem isCVecUncorrelated_sub_clmmseEst_est_of_posDef {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → n → ℂ} {Y : Ω → m → ℂ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (hYY : (cvecCov P Y).PosDef) :
    IsCVecUncorrelated P
      (fun ω ↦ X ω - clmmseEst (cvecMean P X) (cvecMean P Y)
        (cvecCrossCov P X Y) (cvecCov P Y) (Y ω))
      (fun ω ↦ clmmseEst (cvecMean P X) (cvecMean P Y)
        (cvecCrossCov P X Y) (cvecCov P Y) (Y ω)) :=
  isCVecUncorrelated_sub_clmmseEst_est hX hY hYY.isUnit

/-- Error covariance of the complex LMMSE estimator (Schur complement):
$\mathrm{Cov}_P(X - \hat{X}) = \Sigma_{XX} - \Sigma_{XY}\Sigma_{YY}^{-1}\Sigma_{XY}^\mathrm{H}$. -/
theorem cvecCov_sub_clmmseEst {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → n → ℂ}
    {Y : Ω → m → ℂ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (hYY : IsUnit (cvecCov P Y)) :
    cvecCov P (fun ω ↦ X ω - clmmseEst (cvecMean P X) (cvecMean P Y)
      (cvecCrossCov P X Y) (cvecCov P Y) (Y ω)) =
      cvecCov P X - cvecCrossCov P X Y * (cvecCov P Y)⁻¹ * (cvecCrossCov P X Y)ᴴ := by
  let Xhat := fun ω ↦ clmmseEst (cvecMean P X) (cvecMean P Y)
    (cvecCrossCov P X Y) (cvecCov P Y) (Y ω)
  have hEst : ∀ i, MemLp (fun ω ↦ Xhat ω i) 2 P := memLp_clmmseEst _ _ _ _ hY
  have hErr : ∀ i, MemLp (fun ω ↦ (X ω - Xhat ω) i) 2 P := fun i ↦ (hX i).sub (hEst i)
  have hadd : cvecCov P X = cvecCov P (fun ω ↦ X ω - Xhat ω) + cvecCov P Xhat := by
    have hsplit : X = fun ω ↦ (X ω - Xhat ω) + Xhat ω := by ext ω i; simp
    conv_lhs => rw [hsplit]
    exact cvecCov_add_of_isCVecUncorrelated hErr hEst
      (isCVecUncorrelated_sub_clmmseEst_est hX hY hYY)
  rw [cvecCov_clmmseEst X hY hYY] at hadd
  exact eq_sub_of_add_eq hadd.symm

/-- Specialization of `cvecCov_sub_clmmseEst` when `(cvecCov P Y).PosDef`. -/
theorem cvecCov_sub_clmmseEst_of_posDef {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → n → ℂ}
    {Y : Ω → m → ℂ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (hYY : (cvecCov P Y).PosDef) :
    cvecCov P (fun ω ↦ X ω - clmmseEst (cvecMean P X) (cvecMean P Y)
      (cvecCrossCov P X Y) (cvecCov P Y) (Y ω)) =
      cvecCov P X - cvecCrossCov P X Y * (cvecCov P Y)⁻¹ * (cvecCrossCov P X Y)ᴴ :=
  cvecCov_sub_clmmseEst hX hY hYY.isUnit

/-- Positive semidefiniteness of the Schur-complement LMMSE error covariance
$\Sigma_{XX} - \Sigma_{XY}\Sigma_{YY}^{-1}\Sigma_{XY}^\mathrm{H}$. -/
theorem posSemidef_cvecCov_sub_clmmseEst [Finite n] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → n → ℂ} {Y : Ω → m → ℂ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (hYY : IsUnit (cvecCov P Y)) :
    (cvecCov P X - cvecCrossCov P X Y * (cvecCov P Y)⁻¹ * (cvecCrossCov P X Y)ᴴ).PosSemidef := by
  rw [← cvecCov_sub_clmmseEst hX hY hYY]
  exact posSemidef_cvecCov fun i ↦ (hX i).sub (memLp_clmmseEst _ _ _ _ hY i)

/-- Exact complex LMMSE mean-square error:
$\mathbb{E}_P[\|X - \hat{X}\|_2^2] =
\mathrm{Re}\,\mathrm{tr}(\Sigma_{XX} - \Sigma_{XY}\Sigma_{YY}^{-1}\Sigma_{XY}^\mathrm{H})$. -/
theorem integral_norm_sq_sub_clmmseEst [Fintype n] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → n → ℂ} {Y : Ω → m → ℂ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (hYY : IsUnit (cvecCov P Y)) :
    ∫ ω, ∑ i : n, ‖X ω i - clmmseEst (cvecMean P X) (cvecMean P Y)
        (cvecCrossCov P X Y) (cvecCov P Y) (Y ω) i‖ ^ 2 ∂P =
      (cvecCov P X - cvecCrossCov P X Y * (cvecCov P Y)⁻¹ * (cvecCrossCov P X Y)ᴴ).trace.re := by
  let Xhat := fun ω ↦ clmmseEst (cvecMean P X) (cvecMean P Y)
    (cvecCrossCov P X Y) (cvecCov P Y) (Y ω)
  have hEst : ∀ i, MemLp (fun ω ↦ Xhat ω i) 2 P := memLp_clmmseEst _ _ _ _ hY
  have hErr : ∀ i, MemLp (fun ω ↦ (X ω - Xhat ω) i) 2 P := fun i ↦ (hX i).sub (hEst i)
  have hmean0 : cvecMean P (fun ω ↦ X ω - Xhat ω) = 0 := by
    rw [cvecMean_sub (fun i ↦ (hX i).integrable one_le_two)
        (fun i ↦ (hEst i).integrable one_le_two),
      cvecMean_clmmseEst X fun j ↦ (hY j).integrable one_le_two, sub_self]
  have hmse := integral_norm_sq_sub_const_eq hErr 0
  simpa only [Xhat, Pi.sub_apply, Pi.zero_apply, sub_zero, hmean0, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero,
    cvecCov_sub_clmmseEst hX hY hYY] using hmse

/-- Specialization of `integral_norm_sq_sub_clmmseEst` when `(cvecCov P Y).PosDef`. -/
theorem integral_norm_sq_sub_clmmseEst_of_posDef [Fintype n] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → n → ℂ} {Y : Ω → m → ℂ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P)
    (hYY : (cvecCov P Y).PosDef) :
    ∫ ω, ∑ i : n, ‖X ω i - clmmseEst (cvecMean P X) (cvecMean P Y)
        (cvecCrossCov P X Y) (cvecCov P Y) (Y ω) i‖ ^ 2 ∂P =
      (cvecCov P X - cvecCrossCov P X Y * (cvecCov P Y)⁻¹ * (cvecCrossCov P X Y)ᴴ).trace.re :=
  integral_norm_sq_sub_clmmseEst hX hY hYY.isUnit

/-- **Exact completion-of-squares MSE identity for arbitrary affine estimators**: for any
`A : Matrix n m ℂ` and `b : n → ℂ`,
$\mathbb{E}_P[\|X - (A Y + b)\|_2^2] = \mathbb{E}_P[\|X - \hat{X}\|_2^2] +
\mathrm{Re}\,\mathrm{tr}((A - K)\Sigma_{YY}(A - K)^\mathrm{H}) + \|\mu_X - (A \mu_Y + b)\|_2^2$. -/
theorem integral_norm_sq_sub_affine_eq [Fintype n] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → n → ℂ} {Y : Ω → m → ℂ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (hYY : IsUnit (cvecCov P Y))
    (A : Matrix n m ℂ) (b : n → ℂ) :
    ∫ ω, ∑ i : n, ‖X ω i - (A *ᵥ Y ω + b) i‖ ^ 2 ∂P =
      (cvecCov P X - cvecCrossCov P X Y * (cvecCov P Y)⁻¹ * (cvecCrossCov P X Y)ᴴ).trace.re +
        ((A - clmmseGain (cvecCrossCov P X Y) (cvecCov P Y)) * cvecCov P Y *
          (A - clmmseGain (cvecCrossCov P X Y) (cvecCov P Y))ᴴ).trace.re +
        ∑ i : n, ‖(cvecMean P X - (A *ᵥ cvecMean P Y + b)) i‖ ^ 2 := by
  let μX := cvecMean P X
  let μY := cvecMean P Y
  let covXY := cvecCrossCov P X Y
  let covYY := cvecCov P Y
  let K := clmmseGain covXY covYY
  let Xhat : Ω → n → ℂ := fun ω ↦ clmmseEst μX μY covXY covYY (Y ω)
  let Z : Ω → n → ℂ := fun ω ↦ (A - K) *ᵥ (Y ω - μY)
  let ErrZ : Ω → n → ℂ := fun ω ↦ (X ω - Xhat ω) - Z ω
  let c : n → ℂ := μX - (A *ᵥ μY + b)
  let E : Ω → n → ℂ := fun ω ↦ X ω - (A *ᵥ Y ω + b)
  have hYint : ∀ j, Integrable (fun ω ↦ Y ω j) P := fun j ↦ (hY j).integrable one_le_two
  have hXint : ∀ i, Integrable (fun ω ↦ X ω i) P := fun i ↦ (hX i).integrable one_le_two
  have hEst : ∀ i, MemLp (fun ω ↦ Xhat ω i) 2 P := memLp_clmmseEst _ _ _ _ hY
  have hErr : ∀ i, MemLp (fun ω ↦ (X ω - Xhat ω) i) 2 P := fun i ↦ (hX i).sub (hEst i)
  have hYsub : ∀ j, MemLp (fun ω ↦ (Y ω - μY) j) 2 P := fun j ↦ (hY j).sub (memLp_const _)
  have hZ : ∀ i, MemLp (fun ω ↦ Z ω i) 2 P := memLp_cvec_mulVec (A - K) hYsub
  have hErrZ_int : ∀ i, Integrable (fun ω ↦ ErrZ ω i) P :=
    fun i ↦ ((hErr i).sub (hZ i)).integrable one_le_two
  have hAYb : ∀ i, MemLp (fun ω ↦ (A *ᵥ Y ω + b) i) 2 P :=
    fun i ↦ (memLp_cvec_mulVec A hY i).add (memLp_const _)
  have hE : ∀ i, MemLp (fun ω ↦ E ω i) 2 P := fun i ↦ (hX i).sub (hAYb i)
  have hE_split : E = fun ω ↦ ErrZ ω + c := by
    ext ω i
    simp only [E, ErrZ, Xhat, Z, c, clmmseEst_def, Pi.add_apply, Pi.sub_apply, Matrix.sub_mulVec,
      Matrix.mulVec_sub]
    ring
  have hE_mean : cvecMean P E = c := by
    change cvecMean P (fun ω ↦ X ω - (A *ᵥ Y ω + b)) = μX - (A *ᵥ μY + b)
    rw [cvecMean_sub hXint fun i ↦ (hAYb i).integrable one_le_two, cvecMean_affine A b hYint]
  have hUncorr_Ysub : IsCVecUncorrelated P (fun ω ↦ X ω - Xhat ω) (fun ω ↦ Y ω - μY) := by
    rw [← cvecCrossCov_eq_zero_iff, cvecCrossCov_sub_const_right _ hYint,
      cvecCrossCov_eq_zero_of_isCVecUncorrelated (isCVecUncorrelated_sub_clmmseEst hX hY hYY)]
  have hUncorr_Z : IsCVecUncorrelated P (fun ω ↦ X ω - Xhat ω) Z :=
    isCVecUncorrelated_mulVec_right hErr hYsub hUncorr_Ysub (A - K)
  have hE_cov : cvecCov P E = cvecCov P (fun ω ↦ X ω - Xhat ω) + (A - K) * covYY * (A - K)ᴴ := by
    rw [hE_split, cvecCov_add_const hErrZ_int c]
    change cvecCov P (fun ω ↦ (X ω - Xhat ω) - Z ω) = _
    rw [cvecCov_sub_of_isCVecUncorrelated hErr hZ hUncorr_Z]
    have hZcov : cvecCov P Z = (A - K) * covYY * (A - K)ᴴ := by
      rw [cvecCov_mulVec (A - K) hYsub, cvecCov_sub_const hYint]
    rw [hZcov]
  have hmse := integral_norm_sq_sub_const_eq hE 0
  have hmse' : ∫ ω, ∑ i : n, ‖E ω i‖ ^ 2 ∂P = (cvecCov P E).trace.re + ∑ i : n, ‖c i‖ ^ 2 := by
    simpa only [sub_zero, Pi.zero_apply, hE_mean] using hmse
  change ∫ ω, ∑ i : n, ‖E ω i‖ ^ 2 ∂P = _
  rw [hmse', hE_cov, cvecCov_sub_clmmseEst hX hY hYY, Matrix.trace_add, Complex.add_re]

/-- Specialization of `integral_norm_sq_sub_affine_eq` when `(cvecCov P Y).PosDef`. -/
theorem integral_norm_sq_sub_affine_eq_of_posDef [Fintype n] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → n → ℂ} {Y : Ω → m → ℂ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P)
    (hYY : (cvecCov P Y).PosDef) (A : Matrix n m ℂ) (b : n → ℂ) :
    ∫ ω, ∑ i : n, ‖X ω i - (A *ᵥ Y ω + b) i‖ ^ 2 ∂P =
      (cvecCov P X - cvecCrossCov P X Y * (cvecCov P Y)⁻¹ * (cvecCrossCov P X Y)ᴴ).trace.re +
        ((A - clmmseGain (cvecCrossCov P X Y) (cvecCov P Y)) * cvecCov P Y *
          (A - clmmseGain (cvecCrossCov P X Y) (cvecCov P Y))ᴴ).trace.re +
        ∑ i : n, ‖(cvecMean P X - (A *ᵥ cvecMean P Y + b)) i‖ ^ 2 :=
  integral_norm_sq_sub_affine_eq hX hY hYY.isUnit A b

/-- **Global affine LMMSE optimality**: `clmmseEst` minimizes the expected squared Euclidean
estimation error among all affine functions `y ↦ A *ᵥ y + b`. -/
theorem integral_norm_sq_sub_clmmseEst_le_affine [Fintype n] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → n → ℂ} {Y : Ω → m → ℂ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P)
    (hYY : IsUnit (cvecCov P Y)) (A : Matrix n m ℂ) (b : n → ℂ) :
    ∫ ω, ∑ i : n, ‖X ω i - clmmseEst (cvecMean P X) (cvecMean P Y)
        (cvecCrossCov P X Y) (cvecCov P Y) (Y ω) i‖ ^ 2 ∂P ≤
      ∫ ω, ∑ i : n, ‖X ω i - (A *ᵥ Y ω + b) i‖ ^ 2 ∂P := by
  rw [integral_norm_sq_sub_clmmseEst hX hY hYY, integral_norm_sq_sub_affine_eq hX hY hYY A b]
  have hpsd : ((A - clmmseGain (cvecCrossCov P X Y) (cvecCov P Y)) * cvecCov P Y *
      (A - clmmseGain (cvecCrossCov P X Y) (cvecCov P Y))ᴴ).PosSemidef :=
    (posSemidef_cvecCov hY).mul_mul_conjTranspose_same _
  have htr : 0 ≤ ((A - clmmseGain (cvecCrossCov P X Y) (cvecCov P Y)) * cvecCov P Y *
      (A - clmmseGain (cvecCrossCov P X Y) (cvecCov P Y))ᴴ).trace.re :=
    (Complex.nonneg_iff.mp hpsd.trace_nonneg).1
  have hnorm : 0 ≤ ∑ i : n, ‖(cvecMean P X - (A *ᵥ cvecMean P Y + b)) i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Specialization of `integral_norm_sq_sub_clmmseEst_le_affine` when `(cvecCov P Y).PosDef`. -/
theorem integral_norm_sq_sub_clmmseEst_le_affine_of_posDef [Fintype n] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → n → ℂ} {Y : Ω → m → ℂ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P)
    (hYY : (cvecCov P Y).PosDef) (A : Matrix n m ℂ) (b : n → ℂ) :
    ∫ ω, ∑ i : n, ‖X ω i - clmmseEst (cvecMean P X) (cvecMean P Y)
        (cvecCrossCov P X Y) (cvecCov P Y) (Y ω) i‖ ^ 2 ∂P ≤
      ∫ ω, ∑ i : n, ‖X ω i - (A *ᵥ Y ω + b) i‖ ^ 2 ∂P :=
  integral_norm_sq_sub_clmmseEst_le_affine hX hY hYY.isUnit A b

/-- If $\Sigma \succ 0$ and $D \Sigma D^\mathrm{H} = 0$, then $D = 0$. -/
lemma eq_zero_of_mul_posDef_mul_conjTranspose_eq_zero {n' m' : Type*} [Fintype m']
    {cov : Matrix m' m' ℂ} (hcov : cov.PosDef) {D : Matrix n' m' ℂ} (hD : D * cov * Dᴴ = 0) :
    D = 0 := by
  ext i j
  let v : m' → ℂ := fun k ↦ star (D i k)
  have hrow : v = 0 := by
    by_contra hv
    have hpos : 0 < star v ⬝ᵥ (cov *ᵥ v) := hcov.dotProduct_mulVec_pos hv
    have hdiag : (D * cov * Dᴴ) i i = star v ⬝ᵥ (cov *ᵥ v) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec, v,
        Pi.star_apply, star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hD, Matrix.zero_apply] at hdiag
    exact lt_irrefl (0 : ℂ) (hdiag ▸ hpos)
  have hvi : star (D i j) = 0 := congrFun hrow j
  simpa using congrArg star hvi

/-- If $\Sigma \succ 0$ and $\mathrm{Re}\,\mathrm{tr}(D \Sigma D^\mathrm{H}) = 0$, then $D = 0$. -/
lemma eq_zero_of_re_trace_mul_posDef_mul_conjTranspose_eq_zero {n' m' : Type*} [Fintype n']
    [Fintype m'] {cov : Matrix m' m' ℂ} (hcov : cov.PosDef) {D : Matrix n' m' ℂ}
    (htr : (D * cov * Dᴴ).trace.re = 0) : D = 0 := by
  have hpsd : (D * cov * Dᴴ).PosSemidef := hcov.posSemidef.mul_mul_conjTranspose_same D
  have htr_im : (D * cov * Dᴴ).trace.im = 0 := (Complex.nonneg_iff.mp hpsd.trace_nonneg).2.symm
  have htr0 : (D * cov * Dᴴ).trace = 0 := Complex.ext htr htr_im
  exact eq_zero_of_mul_posDef_mul_conjTranspose_eq_zero hcov (hpsd.trace_eq_zero_iff.mp htr0)

/-- **Uniqueness of the optimal LMMSE gain**: when `(cvecCov P Y).PosDef`, any affine estimator
`A *ᵥ Y + b` achieving the minimum MSE has `A = clmmseGain (cvecCrossCov P X Y) (cvecCov P Y)`. -/
theorem eq_clmmseGain_of_integral_norm_sq_eq [Fintype n] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → n → ℂ} {Y : Ω → m → ℂ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (hYY : (cvecCov P Y).PosDef)
    {A : Matrix n m ℂ} {b : n → ℂ}
    (heq : ∫ ω, ∑ i : n, ‖X ω i - (A *ᵥ Y ω + b) i‖ ^ 2 ∂P =
      ∫ ω, ∑ i : n, ‖X ω i - clmmseEst (cvecMean P X) (cvecMean P Y)
        (cvecCrossCov P X Y) (cvecCov P Y) (Y ω) i‖ ^ 2 ∂P) :
    A = clmmseGain (cvecCrossCov P X Y) (cvecCov P Y) := by
  rw [integral_norm_sq_sub_affine_eq_of_posDef hX hY hYY A b,
    integral_norm_sq_sub_clmmseEst_of_posDef hX hY hYY] at heq
  have hpsd : ((A - clmmseGain (cvecCrossCov P X Y) (cvecCov P Y)) * cvecCov P Y *
      (A - clmmseGain (cvecCrossCov P X Y) (cvecCov P Y))ᴴ).PosSemidef :=
    hYY.posSemidef.mul_mul_conjTranspose_same _
  have htr_nonneg : 0 ≤ ((A - clmmseGain (cvecCrossCov P X Y) (cvecCov P Y)) * cvecCov P Y *
      (A - clmmseGain (cvecCrossCov P X Y) (cvecCov P Y))ᴴ).trace.re :=
    (Complex.nonneg_iff.mp hpsd.trace_nonneg).1
  have hnorm_nonneg : 0 ≤ ∑ i : n, ‖(cvecMean P X - (A *ᵥ cvecMean P Y + b)) i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have htr0 : ((A - clmmseGain (cvecCrossCov P X Y) (cvecCov P Y)) * cvecCov P Y *
      (A - clmmseGain (cvecCrossCov P X Y) (cvecCov P Y))ᴴ).trace.re = 0 := by linarith
  exact sub_eq_zero.mp (eq_zero_of_re_trace_mul_posDef_mul_conjTranspose_eq_zero hYY htr0)

/-- **Full uniqueness of the optimal affine LMMSE estimator**: when `(cvecCov P Y).PosDef`,
any affine estimator `y ↦ A *ᵥ y + b` achieving the minimum MSE agrees pointwise with
`clmmseEst`. -/
theorem eq_clmmseEst_of_integral_norm_sq_eq [Fintype n] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → n → ℂ} {Y : Ω → m → ℂ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (hYY : (cvecCov P Y).PosDef)
    {A : Matrix n m ℂ} {b : n → ℂ}
    (heq : ∫ ω, ∑ i : n, ‖X ω i - (A *ᵥ Y ω + b) i‖ ^ 2 ∂P =
      ∫ ω, ∑ i : n, ‖X ω i - clmmseEst (cvecMean P X) (cvecMean P Y)
        (cvecCrossCov P X Y) (cvecCov P Y) (Y ω) i‖ ^ 2 ∂P) (y : m → ℂ) :
    A *ᵥ y + b = clmmseEst (cvecMean P X) (cvecMean P Y)
      (cvecCrossCov P X Y) (cvecCov P Y) y := by
  have hA : A = clmmseGain (cvecCrossCov P X Y) (cvecCov P Y) :=
    eq_clmmseGain_of_integral_norm_sq_eq hX hY hYY heq
  rw [integral_norm_sq_sub_affine_eq_of_posDef hX hY hYY A b,
    integral_norm_sq_sub_clmmseEst_of_posDef hX hY hYY] at heq
  have hpsd : ((A - clmmseGain (cvecCrossCov P X Y) (cvecCov P Y)) * cvecCov P Y *
      (A - clmmseGain (cvecCrossCov P X Y) (cvecCov P Y))ᴴ).PosSemidef :=
    hYY.posSemidef.mul_mul_conjTranspose_same _
  have htr_nonneg : 0 ≤ ((A - clmmseGain (cvecCrossCov P X Y) (cvecCov P Y)) * cvecCov P Y *
      (A - clmmseGain (cvecCrossCov P X Y) (cvecCov P Y))ᴴ).trace.re :=
    (Complex.nonneg_iff.mp hpsd.trace_nonneg).1
  have hsum0 : ∑ i : n, ‖(cvecMean P X - (A *ᵥ cvecMean P Y + b)) i‖ ^ 2 = 0 := by
    have hle : ∑ i : n, ‖(cvecMean P X - (A *ᵥ cvecMean P Y + b)) i‖ ^ 2 ≤ 0 := by linarith
    exact le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hb : b = cvecMean P X - clmmseGain (cvecCrossCov P X Y) (cvecCov P Y) *ᵥ cvecMean P Y := by
    ext i
    have hi : ‖(cvecMean P X - (A *ᵥ cvecMean P Y + b)) i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
    have hdiff0 : (cvecMean P X - (A *ᵥ cvecMean P Y + b)) i = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
    rw [Pi.sub_apply, Pi.add_apply, sub_eq_zero] at hdiff0
    rw [← hA]; exact eq_sub_of_add_eq' hdiff0.symm
  rw [hA, hb, clmmseEst_def, Matrix.mulVec_sub]; abel

/-- Positive definiteness of regularized Hermitian covariance matrices $q \Psi + c I$ for
$q \ge 0$, $c > 0$, and $\Psi \succeq 0$. -/
theorem posDef_smul_add_smul_one {m' : Type*} [DecidableEq m'] {Ψ : Matrix m' m' ℂ}
    (hΨ : Ψ.PosSemidef) {q c : ℝ} (hq : 0 ≤ q) (hc : 0 < c) :
    (q • Ψ + c • (1 : Matrix m' m' ℂ)).PosDef :=
  Matrix.PosDef.posSemidef_add (hΨ.smul hq) (Matrix.PosDef.one.smul hc)

end EstimatorProperties

end ComplexLMMSE

/-! ### Section 4: Concrete `Fin 2` optimality and singularity witnesses -/

section ConcreteFinTwoWitnesses

/-- **Nontrivial positive LMMSE optimality witness on `Fin 2`**: on `Bool × Bool` with uniform
probability measure, there exist genuinely complex `Fin 2`-valued random vectors `(X, Y)` with
nonzero means, nonzero complex cross-covariance, strictly positive-definite observation covariance
`Σ_YY` (with non-real off-diagonal entries), strictly positive irreducible LMMSE MSE strictly below
the naive zero-estimator MSE, orthogonality `IsCVecUncorrelated P (X - Xhat) Y`, and the
Schur-complement error covariance identity. -/
theorem exists_clmmseEst_optimal_fin_two :
    ∃ P : Measure (Bool × Bool), IsProbabilityMeasure P ∧
      ∃ X Y : Bool × Bool → Fin 2 → ℂ,
      cvecMean P X ≠ 0 ∧ cvecMean P Y ≠ 0 ∧ cvecCrossCov P X Y ≠ 0 ∧
      (cvecCov P Y).PosDef ∧
      IsCVecUncorrelated P (fun ω ↦ X ω - clmmseEst (cvecMean P X) (cvecMean P Y)
        (cvecCrossCov P X Y) (cvecCov P Y) (Y ω)) Y ∧
      cvecCov P (fun ω ↦ X ω - clmmseEst (cvecMean P X) (cvecMean P Y)
        (cvecCrossCov P X Y) (cvecCov P Y) (Y ω)) =
        cvecCov P X - cvecCrossCov P X Y * (cvecCov P Y)⁻¹ * (cvecCrossCov P X Y)ᴴ ∧
      0 < ∫ ω, ∑ i : Fin 2, ‖X ω i - clmmseEst (cvecMean P X) (cvecMean P Y)
        (cvecCrossCov P X Y) (cvecCov P Y) (Y ω) i‖ ^ 2 ∂P ∧
      ∫ ω, ∑ i : Fin 2, ‖X ω i - clmmseEst (cvecMean P X) (cvecMean P Y)
        (cvecCrossCov P X Y) (cvecCov P Y) (Y ω) i‖ ^ 2 ∂P <
        ∫ ω, ∑ i : Fin 2, ‖X ω i - ((0 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ Y ω + 0) i‖ ^ 2 ∂P := by
  let P : Measure (Bool × Bool) :=
    (1 / 4 : ENNReal) •
      (Measure.dirac (true, true) + Measure.dirac (true, false) +
       Measure.dirac (false, true) + Measure.dirac (false, false))
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, smul_apply, add_apply, Measure.dirac_apply, Set.mem_univ,
      Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
    rw [show (1 : ENNReal) + 1 + 1 + 1 = 4 by norm_num]
    exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)
  let s₁ : Bool × Bool → ℂ := fun p ↦ if p.1 then 1 else -1
  let s₂ : Bool × Bool → ℂ := fun p ↦ if p.2 then 1 else -1
  let X : Bool × Bool → Fin 2 → ℂ := fun p ↦
    ![2 - Complex.I + (1 + Complex.I) * s₁ p + s₂ p + s₁ p * s₂ p,
      3 + 2 * s₁ p - Complex.I * s₂ p]
  let Y : Bool × Bool → Fin 2 → ℂ := fun p ↦
    ![1 + Complex.I + s₁ p, Complex.I + Complex.I * s₁ p + s₂ p]
  have hP_eval_C : ∀ f : Bool × Bool → ℂ,
      ∫ ω, f ω ∂P = (1 / 4 : ℂ) * (f (true, true) + f (true, false) +
        f (false, true) + f (false, false)) := by
    intro f
    simp only [P, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, Complex.real_smul]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_dirac, integral_dirac, integral_dirac, integral_dirac]; norm_num
  have hP_eval_R : ∀ f : Bool × Bool → ℝ,
      ∫ ω, f ω ∂P = (1 / 4 : ℝ) * (f (true, true) + f (true, false) +
        f (false, true) + f (false, false)) := by
    intro f
    simp only [P, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, smul_eq_mul]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_dirac, integral_dirac, integral_dirac, integral_dirac]
  have hXlp : ∀ i : Fin 2, MemLp (fun ω ↦ X ω i) 2 P := fun _ ↦ MemLp.of_discrete
  have hYlp : ∀ j : Fin 2, MemLp (fun ω ↦ Y ω j) 2 P := fun _ ↦ MemLp.of_discrete
  have hμX : cvecMean P X = ![2 - Complex.I, 3] := by
    ext i; fin_cases i <;> · rw [cvecMean_apply, hP_eval_C]; simp [X, s₁, s₂]; ring
  have hμY : cvecMean P Y = ![1 + Complex.I, Complex.I] := by
    ext j; fin_cases j <;> · rw [cvecMean_apply, hP_eval_C]; simp [Y, s₁, s₂]; ring
  have hSYY : cvecCov P Y = !![1, -Complex.I; Complex.I, 2] := by
    (ext i j; fin_cases i <;> fin_cases j <;>
      rw [cvecCov_apply, hμY, hP_eval_C] <;> simp [Y, s₁, s₂])
    all_goals ring_nf
    norm_num [Complex.I_sq]
  have hSXY : cvecCrossCov P X Y = !![1 + Complex.I, 2 - Complex.I; 2, -3 * Complex.I] := by
    (ext i j; fin_cases i <;> fin_cases j <;>
      rw [cvecCrossCov_apply, hμX, hμY, hP_eval_C] <;> simp [X, Y, s₁, s₂])
    all_goals ring_nf
    norm_num [Complex.I_sq]; ring
  have hSXX : cvecCov P X = !![4, 2 + 3 * Complex.I; 2 - 3 * Complex.I, 5] := by
    (ext i j; fin_cases i <;> fin_cases j <;>
      rw [cvecCov_apply, hμX, hP_eval_C] <;> simp [X, s₁, s₂])
    all_goals ring_nf
    all_goals norm_num [Complex.I_sq]
  have hYY_det : (cvecCov P Y).det = 1 := by rw [hSYY, Matrix.det_fin_two]; simp; ring
  have hYY_pd : (cvecCov P Y).PosDef :=
    (posDef_cvecCov_iff_isUnit hYlp).mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hYY_det]; exact isUnit_one))
  have hYY_inv : (cvecCov P Y)⁻¹ = !![2, Complex.I; -Complex.I, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hSYY]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hμX_ne : cvecMean P X ≠ 0 := fun h ↦ by have h1 := congrFun h 1; rw [hμX] at h1; simp at h1
  have hμY_ne : cvecMean P Y ≠ 0 := fun h ↦ by have h1 := congrFun h 1; rw [hμY] at h1; simp at h1
  have hSXY_ne : cvecCrossCov P X Y ≠ 0 := fun h ↦ by
    have h10 := congrFun (congrFun h 1) 0; rw [hSXY] at h10; simp at h10
  have hmse_opt :
      ∫ ω, ∑ i : Fin 2, ‖X ω i - clmmseEst (cvecMean P X) (cvecMean P Y)
          (cvecCrossCov P X Y) (cvecCov P Y) (Y ω) i‖ ^ 2 ∂P = 1 := by
    rw [integral_norm_sq_sub_clmmseEst_of_posDef hXlp hYlp hYY_pd, hSXX, hSXY, hYY_inv]
    have hK : (!![1 + Complex.I, 2 - Complex.I; 2, -3 * Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) *
        !![2, Complex.I; -Complex.I, 1] = !![1, 1; 1, -Complex.I] := by
      (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
      all_goals ring_nf
      all_goals norm_num [Complex.I_sq]
    have hschur : (!![(4 : ℂ), 2 + 3 * Complex.I; 2 - 3 * Complex.I, 5] -
        !![1 + Complex.I, 2 - Complex.I; 2, -3 * Complex.I] * !![2, Complex.I; -Complex.I, 1] *
          (!![1 + Complex.I, 2 - Complex.I; 2, -3 * Complex.I])ᴴ) = !![1, 0; 0, 0] := by
      rw [hK]
      (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMul, dotProduct, map_ofNat])
      all_goals ring_nf
      all_goals norm_num [Complex.I_sq]
    rw [hschur, Matrix.trace_fin_two]; simp
  have hmse_zero :
      ∫ ω, ∑ i : Fin 2, ‖X ω i - ((0 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ Y ω + 0) i‖ ^ 2 ∂P = 23 := by
    simp only [Matrix.zero_mulVec, zero_add]
    rw [hP_eval_R]
    simp only [Fin.sum_univ_two, X, s₁, s₂, ↓reduceIte, Bool.false_eq_true]
    have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
      rw [norm_sq_eq_re_mul_star]; simp; ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hnorm]
    norm_num
  refine ⟨P, hP, X, Y, hμX_ne, hμY_ne, hSXY_ne, hYY_pd,
    isCVecUncorrelated_sub_clmmseEst_of_posDef hXlp hYlp hYY_pd,
    cvecCov_sub_clmmseEst_of_posDef hXlp hYlp hYY_pd, ?_, ?_⟩
  · rw [hmse_opt]; norm_num
  · rw [hmse_opt, hmse_zero]; norm_num

/-- **Singularity sharpness witness on `Fin 2`**: when `cvecCov P Y` is positive semidefinite
but singular (`¬ IsUnit (cvecCov P Y)`), the pseudoinverse-free formula `clmmseEst` (with
`Σ_YY⁻¹ = 0`) can violate both the orthogonality principle and affine MSE optimality, and optimal
affine gains need not be unique. -/
theorem exists_clmmseEst_singular_counterexample_fin_two :
    ∃ P : Measure Bool, IsProbabilityMeasure P ∧ ∃ X Y : Bool → Fin 2 → ℂ,
      (cvecCov P Y).PosSemidef ∧ ¬ IsUnit (cvecCov P Y) ∧ ¬ (cvecCov P Y).PosDef ∧
      ¬ IsCVecUncorrelated P (fun ω ↦ X ω - clmmseEst (cvecMean P X) (cvecMean P Y)
        (cvecCrossCov P X Y) (cvecCov P Y) (Y ω)) Y ∧
      (∃ A : Matrix (Fin 2) (Fin 2) ℂ, ∃ b : Fin 2 → ℂ,
        ∫ ω, ∑ i : Fin 2, ‖X ω i - (A *ᵥ Y ω + b) i‖ ^ 2 ∂P <
          ∫ ω, ∑ i : Fin 2, ‖X ω i - clmmseEst (cvecMean P X) (cvecMean P Y)
            (cvecCrossCov P X Y) (cvecCov P Y) (Y ω) i‖ ^ 2 ∂P) ∧
      (∃ A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ, A₁ ≠ A₂ ∧
        ∫ ω, ∑ i : Fin 2, ‖X ω i - (A₁ *ᵥ Y ω) i‖ ^ 2 ∂P = 0 ∧
        ∫ ω, ∑ i : Fin 2, ‖X ω i - (A₂ *ᵥ Y ω) i‖ ^ 2 ∂P = 0) := by
  let P : Measure Bool := (1 / 2 : ENNReal) • (Measure.dirac true + Measure.dirac false)
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, smul_apply, add_apply, Measure.dirac_apply, Set.mem_univ,
      Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
    rw [show (1 : ENNReal) + 1 = 2 by norm_num]
    exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)
  let s : Bool → ℂ := fun b ↦ if b then 1 else -1
  let X : Bool → Fin 2 → ℂ := fun b ↦ ![s b, 0]
  let Y : Bool → Fin 2 → ℂ := fun b ↦ ![s b, s b]
  have hP_eval_C : ∀ f : Bool → ℂ, ∫ ω, f ω ∂P = (1 / 2 : ℂ) * (f true + f false) := by
    intro f
    simp only [P, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, Complex.real_smul]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_dirac, integral_dirac]
    norm_num
  have hP_eval_R : ∀ f : Bool → ℝ, ∫ ω, f ω ∂P = (1 / 2 : ℝ) * (f true + f false) := by
    intro f
    simp only [P, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, smul_eq_mul]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_dirac, integral_dirac]
  have hYlp : ∀ j : Fin 2, MemLp (fun ω ↦ Y ω j) 2 P := fun _ ↦ MemLp.of_discrete
  have hμX : cvecMean P X = 0 := by
    ext i; fin_cases i <;> · rw [cvecMean_apply, hP_eval_C]; simp [X, s]
  have hμY : cvecMean P Y = 0 := by
    ext j; fin_cases j <;> · rw [cvecMean_apply, hP_eval_C]; simp [Y, s]
  have hSYY : cvecCov P Y = !![1, 1; 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
    · rw [cvecCov_apply, hμY, hP_eval_C]; simp [Y, s]; norm_num
  have hSXY : cvecCrossCov P X Y = !![1, 1; 0, 0] := by
    (ext i j; fin_cases i <;> fin_cases j <;>
      rw [cvecCrossCov_apply, hμX, hμY, hP_eval_C] <;> simp [X, Y, s])
    all_goals norm_num
  have hYY_det : (cvecCov P Y).det = 0 := by rw [hSYY, Matrix.det_fin_two]; simp
  have hYY_not_unit : ¬ IsUnit (cvecCov P Y) := by
    rw [Matrix.isUnit_iff_isUnit_det, hYY_det]; exact not_isUnit_zero
  have hYY_not_pd : ¬ (cvecCov P Y).PosDef := fun h ↦ hYY_not_unit h.isUnit
  have hYY_inv : (cvecCov P Y)⁻¹ = 0 :=
    Matrix.nonsing_inv_apply_not_isUnit _ (mt (Matrix.isUnit_iff_isUnit_det _).mpr hYY_not_unit)
  have hXhat0 : ∀ ω, clmmseEst (cvecMean P X) (cvecMean P Y)
      (cvecCrossCov P X Y) (cvecCov P Y) (Y ω) = 0 := by
    intro ω; simp [clmmseEst_def, clmmseGain_def, hYY_inv, hμX]
  have hnot_uncorr : ¬ IsCVecUncorrelated P (fun ω ↦ X ω - clmmseEst (cvecMean P X) (cvecMean P Y)
      (cvecCrossCov P X Y) (cvecCov P Y) (Y ω)) Y := by
    intro h
    have h00 := h 0 0
    simp only [hXhat0, sub_zero] at h00
    rw [hSXY] at h00; simp at h00
  let A₁ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  let A₂ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  have hA₁_mse : ∫ ω, ∑ i : Fin 2, ‖X ω i - (A₁ *ᵥ Y ω) i‖ ^ 2 ∂P = 0 := by
    have hzero : (fun ω ↦ ∑ i : Fin 2, ‖X ω i - (A₁ *ᵥ Y ω) i‖ ^ 2) = 0 := by
      ext ω; simp [Fin.sum_univ_two, Matrix.mulVec, dotProduct, A₁, X, Y, s]
    rw [hzero]; simp
  have hA₂_mse : ∫ ω, ∑ i : Fin 2, ‖X ω i - (A₂ *ᵥ Y ω) i‖ ^ 2 ∂P = 0 := by
    have hzero : (fun ω ↦ ∑ i : Fin 2, ‖X ω i - (A₂ *ᵥ Y ω) i‖ ^ 2) = 0 := by
      ext ω; simp [Fin.sum_univ_two, Matrix.mulVec, dotProduct, A₂, X, Y, s]
    rw [hzero]; simp
  have hA₁_ne_A₂ : A₁ ≠ A₂ := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; simp [A₁, A₂] at h00
  have hXhat_mse :
      ∫ ω, ∑ i : Fin 2, ‖X ω i - clmmseEst (cvecMean P X) (cvecMean P Y)
        (cvecCrossCov P X Y) (cvecCov P Y) (Y ω) i‖ ^ 2 ∂P = 1 := by
    simp only [hXhat0, Pi.zero_apply, sub_zero]
    rw [hP_eval_R]
    simp only [Fin.sum_univ_two, X, s]
    norm_num
  refine ⟨P, hP, X, Y, posSemidef_cvecCov hYlp, hYY_not_unit, hYY_not_pd, hnot_uncorr,
    ⟨A₁, 0, by simpa only [add_zero, hA₁_mse, hXhat_mse] using zero_lt_one⟩,
    ⟨A₁, A₂, hA₁_ne_A₂, hA₁_mse, hA₂_mse⟩⟩

/-- Concrete `Fin 2` witness for `posDef_smul_add_smul_one` with a non-diagonal complex rank-one
positive-semidefinite matrix `Ψ`. -/
theorem exists_posDef_smul_add_smul_one_fin_two :
    ∃ (Ψ : Matrix (Fin 2) (Fin 2) ℂ), Ψ.PosSemidef ∧ Ψ ≠ 0 ∧
      ((2 : ℝ) • Ψ + (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosDef := by
  let v : Fin 2 → ℂ := ![1, Complex.I]
  let Ψ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec v (star v)
  have hΨ : Ψ.PosSemidef := Matrix.posSemidef_vecMulVec_self_star v
  have hne : Ψ ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [Ψ, v] at h00
  exact ⟨Ψ, hΨ, hne, posDef_smul_add_smul_one hΨ (by norm_num) (by norm_num)⟩

end ConcreteFinTwoWitnesses

end PaperLib.ProbabilityTheory
