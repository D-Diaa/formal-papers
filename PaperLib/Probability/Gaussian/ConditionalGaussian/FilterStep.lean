module

public import Mathlib.Probability.Kernel.CondDistrib
public import PaperLib.Probability.Filtering.KalmanRecursion
import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

/-!
# Discrete-Time One-Step Conditional Gaussian Nonlinear System (CGNS) Filtering

Single-step discrete-time Conditional Gaussian Nonlinear System (CGNS) innovation, filter,
measurement-update, and backward Rauch–Tung–Striebel (RTS) smoother operators, matrix positivity,
joint Gaussian transition laws constructed from independent prior and Gaussian noises, and exact
regular conditional distribution theorems for multivariate Gaussian vectors.

## Main definitions

- `PaperLib.ProbabilityTheory.cgnsStepInnovCov`, `PaperLib.ProbabilityTheory.cgnsStepFilterGain`,
  `PaperLib.ProbabilityTheory.cgnsStepFilterMean`, `PaperLib.ProbabilityTheory.cgnsStepFilterCov`:
  one-step CGNS innovation covariance, filter gain, conditional mean, and conditional covariance,
  bridged to `ProbabilityTheory.kalmanInnovCov`, `ProbabilityTheory.kalmanFilterGain`, and
  `ProbabilityTheory.kalmanCovarianceStep`.
- `PaperLib.ProbabilityTheory.cgnsStepMeasMean`, `PaperLib.ProbabilityTheory.cgnsStepMeasCov`:
  one-step CGNS measurement-update conditional mean and covariance for $Y_0 \mid X_1$, bridged to
  `ProbabilityTheory.kalmanMeasUpdateCov`.
- `PaperLib.ProbabilityTheory.cgnsStepSmootherGain`,
  `PaperLib.ProbabilityTheory.cgnsStepSmootherMean`,
  `PaperLib.ProbabilityTheory.cgnsStepSmootherCov`: one-step backward RTS smoother gain,
  conditional mean, and conditional covariance for $Y_0 \mid Y_1$.
- `PaperLib.ProbabilityTheory.cgnsStepNoiseLaw`, `PaperLib.ProbabilityTheory.cgnsStepJointLaw`,
  `PaperLib.ProbabilityTheory.cgnsStepMeasJointLaw`,
  `PaperLib.ProbabilityTheory.cgnsStepSmootherJointLaw`: affine pushforward constructions of the
  CGNS joint distributions from independent Gaussian noises.

## Main results

- `PaperLib.ProbabilityTheory.posDef_cgnsStepInnovCov`,
  `PaperLib.ProbabilityTheory.posSemidef_cgnsStepFilterCov`,
  `PaperLib.ProbabilityTheory.posDef_cgnsStepFilterCov`,
  `PaperLib.ProbabilityTheory.posSemidef_cgnsStepMeasCov`,
  `PaperLib.ProbabilityTheory.posDef_cgnsStepMeasCov`,
  `PaperLib.ProbabilityTheory.posSemidef_cgnsStepSmootherCov`,
  `PaperLib.ProbabilityTheory.posDef_cgnsStepSmootherCov`: matrix positivity theorems.
- `PaperLib.ProbabilityTheory.map_sumEquivProd_symm_prod_multivariateGaussian`: block-product
  Gaussian law under `EuclideanSpace.sumEquivProd.symm`.
- `PaperLib.ProbabilityTheory.condDistrib_cgnsFilterStep`,
  `PaperLib.ProbabilityTheory.condDistrib_cgnsMeasStep`,
  `PaperLib.ProbabilityTheory.condDistrib_cgnsSmootherStep`,
  `PaperLib.ProbabilityTheory.condDistrib_cgnsFilterStep_of_indepFun`,
  `PaperLib.ProbabilityTheory.condDistrib_cgnsMeasStep_of_indepFun`,
  `PaperLib.ProbabilityTheory.condDistrib_cgnsSmootherStep_of_indepFun`: exact regular conditional
  distribution identities for the filter step, measurement update, and backward RTS smoother.

## References

- R. S. Liptser and A. N. Shiryayev, *Statistics of Random Processes II*, Applications of
  Mathematics 6, Springer, New York, 1978, DOI: `10.1007/978-1-4757-4293-0`.
- A. Bain and D. Crisan, *Fundamentals of Stochastic Filtering*, Stochastic Modelling and Applied
  Probability 60, Springer, New York, 2008, DOI: `10.1007/978-0-387-76896-0`.
- H. E. Rauch, F. Tung, and C. T. Striebel, *Maximum likelihood estimates of linear dynamic
  systems*, AIAA Journal 3(8), 1965, 1445–1450, DOI: `10.2514/3.3166`.
-/

public section

open Matrix MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

section SingleStepOperators

section InnovAndFilter

variable {ιX ιY : Type*}

/-- One-step CGNS innovation covariance $S_{\mathrm{innov}} = A_1 R A_1^\top + Q_X$. -/
def cgnsStepInnovCov [Fintype ιY] (A₁ : Matrix ιX ιY ℝ) (Q_X : Matrix ιX ιX ℝ)
    (R : Matrix ιY ιY ℝ) : Matrix ιX ιX ℝ :=
  A₁ * R * A₁ᵀ + Q_X

/-- Definitional unfolding of `cgnsStepInnovCov A₁ Q_X R`. -/
lemma cgnsStepInnovCov_def [Fintype ιY] (A₁ : Matrix ιX ιY ℝ) (Q_X : Matrix ιX ιX ℝ)
    (R : Matrix ιY ιY ℝ) : cgnsStepInnovCov A₁ Q_X R = A₁ * R * A₁ᵀ + Q_X := by rfl

/-- Entry `(i, j)` of `cgnsStepInnovCov A₁ Q_X R`. -/
@[grind =] lemma cgnsStepInnovCov_apply [Fintype ιY] (A₁ : Matrix ιX ιY ℝ)
    (Q_X : Matrix ιX ιX ℝ) (R : Matrix ιY ιY ℝ) (i j : ιX) :
    cgnsStepInnovCov A₁ Q_X R i j = (A₁ * R * A₁ᵀ + Q_X) i j := by rfl

/-- Exact equality between `cgnsStepInnovCov` and `kalmanInnovCov`. -/
lemma cgnsStepInnovCov_eq_kalmanInnovCov [Fintype ιY] (A₁ : Matrix ιX ιY ℝ)
    (Q_X : Matrix ιX ιX ℝ) (R : Matrix ιY ιY ℝ) :
    cgnsStepInnovCov A₁ Q_X R = kalmanInnovCov A₁ Q_X R := by
  rw [cgnsStepInnovCov_def, kalmanInnovCov_def]

/-- Symmetry of `cgnsStepInnovCov` whenever `Q_X` and `R` are symmetric. -/
lemma isSymm_cgnsStepInnovCov [Fintype ιY] (A₁ : Matrix ιX ιY ℝ) {Q_X : Matrix ιX ιX ℝ}
    {R : Matrix ιY ιY ℝ} (hQX : Q_X.IsSymm) (hR : R.IsSymm) :
    (cgnsStepInnovCov A₁ Q_X R).IsSymm := by
  rw [cgnsStepInnovCov_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hR.eq, hQX.eq, Matrix.mul_assoc]

/-- Positive definiteness of `cgnsStepInnovCov A₁ Q_X R` for $R \succeq 0$ and $Q_X \succ 0$. -/
theorem posDef_cgnsStepInnovCov [Finite ιX] [Fintype ιY] (A₁ : Matrix ιX ιY ℝ)
    {Q_X : Matrix ιX ιX ℝ} {R : Matrix ιY ιY ℝ} (hR : R.PosSemidef) (hQX : Q_X.PosDef) :
    (cgnsStepInnovCov A₁ Q_X R).PosDef := by
  rw [cgnsStepInnovCov_eq_kalmanInnovCov]
  exact posDef_kalmanInnovCov A₁ hR hQX

/-- Positivity of $\det(\mathrm{cgnsStepInnovCov}(A_1, Q_X, R))$ for $R \succeq 0$ and
$Q_X \succ 0$. -/
theorem det_cgnsStepInnovCov_pos [Fintype ιX] [DecidableEq ιX] [Fintype ιY] (A₁ : Matrix ιX ιY ℝ)
    {Q_X : Matrix ιX ιX ℝ} {R : Matrix ιY ιY ℝ} (hR : R.PosSemidef) (hQX : Q_X.PosDef) :
    0 < (cgnsStepInnovCov A₁ Q_X R).det :=
  (posDef_cgnsStepInnovCov A₁ hR hQX).det_pos

/-- Invertibility of `cgnsStepInnovCov A₁ Q_X R` for $R \succeq 0$ and $Q_X \succ 0$. -/
theorem isUnit_cgnsStepInnovCov [Fintype ιX] [DecidableEq ιX] [Fintype ιY] (A₁ : Matrix ιX ιY ℝ)
    {Q_X : Matrix ιX ιX ℝ} {R : Matrix ιY ιY ℝ} (hR : R.PosSemidef) (hQX : Q_X.PosDef) :
    IsUnit (cgnsStepInnovCov A₁ Q_X R) :=
  (posDef_cgnsStepInnovCov A₁ hR hQX).isUnit

variable [Fintype ιX] [DecidableEq ιX] [Fintype ιY]

/-- One-step CGNS filter gain
$K_{\mathrm{filt}} = a_1 R A_1^\top (A_1 R A_1^\top + Q_X)^{-1}$. -/
noncomputable def cgnsStepFilterGain (A₁ : Matrix ιX ιY ℝ) (Q_X : Matrix ιX ιX ℝ)
    (a₁ : Matrix ιY ιY ℝ) (R : Matrix ιY ιY ℝ) : Matrix ιY ιX ℝ :=
  a₁ * R * A₁ᵀ * (cgnsStepInnovCov A₁ Q_X R)⁻¹

/-- Definitional unfolding of `cgnsStepFilterGain A₁ Q_X a₁ R`. -/
lemma cgnsStepFilterGain_def (A₁ : Matrix ιX ιY ℝ) (Q_X : Matrix ιX ιX ℝ)
    (a₁ : Matrix ιY ιY ℝ) (R : Matrix ιY ιY ℝ) :
    cgnsStepFilterGain A₁ Q_X a₁ R = a₁ * R * A₁ᵀ * (cgnsStepInnovCov A₁ Q_X R)⁻¹ := by rfl

/-- Entry `(i, j)` of `cgnsStepFilterGain A₁ Q_X a₁ R`. -/
@[grind =] lemma cgnsStepFilterGain_apply (A₁ : Matrix ιX ιY ℝ) (Q_X : Matrix ιX ιX ℝ)
    (a₁ : Matrix ιY ιY ℝ) (R : Matrix ιY ιY ℝ) (i : ιY) (j : ιX) :
    cgnsStepFilterGain A₁ Q_X a₁ R i j = (a₁ * R * A₁ᵀ * (cgnsStepInnovCov A₁ Q_X R)⁻¹) i j := by
  rfl

/-- Factorization `cgnsStepFilterGain A₁ Q_X a₁ R = a₁ * kalmanFilterGain A₁ Q_X R`. -/
lemma cgnsStepFilterGain_eq_mul_kalmanFilterGain (A₁ : Matrix ιX ιY ℝ) (Q_X : Matrix ιX ιX ℝ)
    (a₁ : Matrix ιY ιY ℝ) (R : Matrix ιY ιY ℝ) :
    cgnsStepFilterGain A₁ Q_X a₁ R = a₁ * kalmanFilterGain A₁ Q_X R := by
  rw [cgnsStepFilterGain_def, cgnsStepInnovCov_def, kalmanFilterGain_def]
  simp only [Matrix.mul_assoc]

/-- One-step CGNS conditional filter mean
$a_0 + a_1 \mu + K_{\mathrm{filt}}(x - (A_0 + A_1 \mu))$. -/
noncomputable def cgnsStepFilterMean [DecidableEq ιY] (A₀ : EuclideanSpace ℝ ιX)
    (A₁ : Matrix ιX ιY ℝ) (Q_X : Matrix ιX ιX ℝ) (a₀ : EuclideanSpace ℝ ιY)
    (a₁ : Matrix ιY ιY ℝ) (μ : EuclideanSpace ℝ ιY) (R : Matrix ιY ιY ℝ)
    (x : EuclideanSpace ℝ ιX) : EuclideanSpace ℝ ιY :=
  a₀ + a₁.toEuclideanLin μ +
    (cgnsStepFilterGain A₁ Q_X a₁ R).toEuclideanLin (x - (A₀ + A₁.toEuclideanLin μ))

/-- Definitional unfolding of `cgnsStepFilterMean`. -/
lemma cgnsStepFilterMean_def [DecidableEq ιY] (A₀ : EuclideanSpace ℝ ιX)
    (A₁ : Matrix ιX ιY ℝ) (Q_X : Matrix ιX ιX ℝ) (a₀ : EuclideanSpace ℝ ιY)
    (a₁ : Matrix ιY ιY ℝ) (μ : EuclideanSpace ℝ ιY) (R : Matrix ιY ιY ℝ)
    (x : EuclideanSpace ℝ ιX) :
    cgnsStepFilterMean A₀ A₁ Q_X a₀ a₁ μ R x =
      a₀ + a₁.toEuclideanLin μ +
        (cgnsStepFilterGain A₁ Q_X a₁ R).toEuclideanLin (x - (A₀ + A₁.toEuclideanLin μ)) := by rfl

/-- Coordinate `i` of `cgnsStepFilterMean`. -/
@[grind =] lemma cgnsStepFilterMean_apply [DecidableEq ιY] (A₀ : EuclideanSpace ℝ ιX)
    (A₁ : Matrix ιX ιY ℝ) (Q_X : Matrix ιX ιX ℝ) (a₀ : EuclideanSpace ℝ ιY)
    (a₁ : Matrix ιY ιY ℝ) (μ : EuclideanSpace ℝ ιY) (R : Matrix ιY ιY ℝ)
    (x : EuclideanSpace ℝ ιX) (i : ιY) :
    cgnsStepFilterMean A₀ A₁ Q_X a₀ a₁ μ R x i =
      a₀ i + (a₁ *ᵥ μ.ofLp) i +
        (cgnsStepFilterGain A₁ Q_X a₁ R *ᵥ (x.ofLp - (A₀.ofLp + A₁ *ᵥ μ.ofLp))) i := by rfl

/-- One-step CGNS conditional filter covariance
$a_1 R a_1^\top + Q_Y - K_{\mathrm{filt}} A_1 R a_1^\top$. -/
noncomputable def cgnsStepFilterCov (A₁ : Matrix ιX ιY ℝ) (Q_X : Matrix ιX ιX ℝ)
    (a₁ Q_Y R : Matrix ιY ιY ℝ) : Matrix ιY ιY ℝ :=
  a₁ * R * a₁ᵀ + Q_Y - cgnsStepFilterGain A₁ Q_X a₁ R * A₁ * R * a₁ᵀ

/-- Definitional unfolding of `cgnsStepFilterCov`. -/
lemma cgnsStepFilterCov_def (A₁ : Matrix ιX ιY ℝ) (Q_X : Matrix ιX ιX ℝ)
    (a₁ Q_Y R : Matrix ιY ιY ℝ) :
    cgnsStepFilterCov A₁ Q_X a₁ Q_Y R =
      a₁ * R * a₁ᵀ + Q_Y - cgnsStepFilterGain A₁ Q_X a₁ R * A₁ * R * a₁ᵀ := by rfl

/-- Entry `(i, j)` of `cgnsStepFilterCov`. -/
@[grind =] lemma cgnsStepFilterCov_apply (A₁ : Matrix ιX ιY ℝ) (Q_X : Matrix ιX ιX ℝ)
    (a₁ Q_Y R : Matrix ιY ιY ℝ) (i j : ιY) :
    cgnsStepFilterCov A₁ Q_X a₁ Q_Y R i j =
      (a₁ * R * a₁ᵀ + Q_Y - cgnsStepFilterGain A₁ Q_X a₁ R * A₁ * R * a₁ᵀ) i j := by rfl

/-- Exact equality between `cgnsStepFilterCov` and the forward Kalman–Riccati operator
`kalmanCovarianceStep`. -/
theorem cgnsStepFilterCov_eq_kalmanCovarianceStep (A₁ : Matrix ιX ιY ℝ) (Q_X : Matrix ιX ιX ℝ)
    (a₁ Q_Y R : Matrix ιY ιY ℝ) :
    cgnsStepFilterCov A₁ Q_X a₁ Q_Y R = kalmanCovarianceStep a₁ A₁ Q_Y Q_X R := by
  rw [cgnsStepFilterCov_def, cgnsStepFilterGain_def, cgnsStepInnovCov_def, kalmanCovarianceStep_def]

/-- Positive semidefiniteness of `cgnsStepFilterCov` when $R \succeq 0$, $Q_X \succ 0$, and
$Q_Y \succeq 0$. -/
theorem posSemidef_cgnsStepFilterCov (A₁ : Matrix ιX ιY ℝ) {Q_X : Matrix ιX ιX ℝ}
    (a₁ : Matrix ιY ιY ℝ) {Q_Y R : Matrix ιY ιY ℝ} (hR : R.PosSemidef) (hQX : Q_X.PosDef)
    (hQY : Q_Y.PosSemidef) : (cgnsStepFilterCov A₁ Q_X a₁ Q_Y R).PosSemidef := by
  rw [cgnsStepFilterCov_eq_kalmanCovarianceStep]
  exact posSemidef_kalmanCovarianceStep a₁ A₁ hR hQY hQX

/-- Positive definiteness of `cgnsStepFilterCov` when $R \succeq 0$, $Q_X \succ 0$, and
$Q_Y \succ 0$. -/
theorem posDef_cgnsStepFilterCov (A₁ : Matrix ιX ιY ℝ) {Q_X : Matrix ιX ιX ℝ}
    (a₁ : Matrix ιY ιY ℝ) {Q_Y R : Matrix ιY ιY ℝ} (hR : R.PosSemidef) (hQX : Q_X.PosDef)
    (hQY : Q_Y.PosDef) : (cgnsStepFilterCov A₁ Q_X a₁ Q_Y R).PosDef := by
  classical
  rw [cgnsStepFilterCov_eq_kalmanCovarianceStep, kalmanCovarianceStep_eq_mul_measUpdateCov]
  have hP := (posSemidef_kalmanMeasUpdateCov A₁ hR hQX).mul_mul_conjTranspose_same a₁
  exact hQY.posSemidef_add (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hP)

end InnovAndFilter

section MeasurementUpdate

variable {ιX ιY : Type*} [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]

/-- One-step CGNS measurement-update conditional mean for $Y_0 \mid X_1 = x$:
$\mu + K_{\mathrm{meas}}(x - (A_0 + A_1 \mu))$ where $K_{\mathrm{meas}} = R A_1^\top
(A_1 R A_1^\top + Q_X)^{-1}$. -/
noncomputable def cgnsStepMeasMean (A₀ : EuclideanSpace ℝ ιX) (A₁ : Matrix ιX ιY ℝ)
    (Q_X : Matrix ιX ιX ℝ) (μ : EuclideanSpace ℝ ιY) (R : Matrix ιY ιY ℝ)
    (x : EuclideanSpace ℝ ιX) : EuclideanSpace ℝ ιY :=
  μ + (kalmanFilterGain A₁ Q_X R).toEuclideanLin (x - (A₀ + A₁.toEuclideanLin μ))

/-- Definitional unfolding of `cgnsStepMeasMean`. -/
lemma cgnsStepMeasMean_def (A₀ : EuclideanSpace ℝ ιX) (A₁ : Matrix ιX ιY ℝ)
    (Q_X : Matrix ιX ιX ℝ) (μ : EuclideanSpace ℝ ιY) (R : Matrix ιY ιY ℝ)
    (x : EuclideanSpace ℝ ιX) :
    cgnsStepMeasMean A₀ A₁ Q_X μ R x =
      μ + (kalmanFilterGain A₁ Q_X R).toEuclideanLin (x - (A₀ + A₁.toEuclideanLin μ)) := by rfl

/-- Coordinate `i` of `cgnsStepMeasMean`. -/
@[grind =] lemma cgnsStepMeasMean_apply (A₀ : EuclideanSpace ℝ ιX) (A₁ : Matrix ιX ιY ℝ)
    (Q_X : Matrix ιX ιX ℝ) (μ : EuclideanSpace ℝ ιY) (R : Matrix ιY ιY ℝ)
    (x : EuclideanSpace ℝ ιX) (i : ιY) :
    cgnsStepMeasMean A₀ A₁ Q_X μ R x i =
      μ i + (kalmanFilterGain A₁ Q_X R *ᵥ (x.ofLp - (A₀.ofLp + A₁ *ᵥ μ.ofLp))) i := by rfl

/-- One-step CGNS measurement-update conditional covariance for $Y_0 \mid X_1$:
$(I - K_{\mathrm{meas}} A_1) R$. -/
noncomputable def cgnsStepMeasCov (A₁ : Matrix ιX ιY ℝ) (Q_X : Matrix ιX ιX ℝ)
    (R : Matrix ιY ιY ℝ) : Matrix ιY ιY ℝ :=
  (1 - kalmanFilterGain A₁ Q_X R * A₁) * R

/-- Definitional unfolding of `cgnsStepMeasCov`. -/
lemma cgnsStepMeasCov_def (A₁ : Matrix ιX ιY ℝ) (Q_X : Matrix ιX ιX ℝ) (R : Matrix ιY ιY ℝ) :
    cgnsStepMeasCov A₁ Q_X R = (1 - kalmanFilterGain A₁ Q_X R * A₁) * R := by rfl

/-- Entry `(i, j)` of `cgnsStepMeasCov`. -/
@[grind =] lemma cgnsStepMeasCov_apply (A₁ : Matrix ιX ιY ℝ) (Q_X : Matrix ιX ιX ℝ)
    (R : Matrix ιY ιY ℝ) (i j : ιY) :
    cgnsStepMeasCov A₁ Q_X R i j =
      (((1 : Matrix ιY ιY ℝ) - kalmanFilterGain A₁ Q_X R * A₁) * R) i j := by rfl

/-- Exact equality between `cgnsStepMeasCov` and `kalmanMeasUpdateCov`. -/
theorem cgnsStepMeasCov_eq_kalmanMeasUpdateCov (A₁ : Matrix ιX ιY ℝ) (Q_X : Matrix ιX ιX ℝ)
    (R : Matrix ιY ιY ℝ) : cgnsStepMeasCov A₁ Q_X R = kalmanMeasUpdateCov A₁ Q_X R := by
  rw [cgnsStepMeasCov_def, kalmanMeasUpdateCov_def]

/-- Expanded subtraction form $R - R A_1^\top S_{\mathrm{innov}}^{-1} A_1 R$ of
`cgnsStepMeasCov`. -/
theorem cgnsStepMeasCov_eq_sub (A₁ : Matrix ιX ιY ℝ) (Q_X : Matrix ιX ιX ℝ) (R : Matrix ιY ιY ℝ) :
    cgnsStepMeasCov A₁ Q_X R = R - R * A₁ᵀ * (cgnsStepInnovCov A₁ Q_X R)⁻¹ * A₁ * R := by
  rw [cgnsStepMeasCov_eq_kalmanMeasUpdateCov, kalmanMeasUpdateCov_eq_sub, kalmanFilterGain_def,
    cgnsStepInnovCov_def]

/-- Factorization of the CGNS filter mean through the measurement-update mean:
$m_{\mathrm{filt}}(x) = a_0 + a_1 m_{\mathrm{meas}}(x)$. -/
theorem cgnsStepFilterMean_eq_measMean (A₀ : EuclideanSpace ℝ ιX) (A₁ : Matrix ιX ιY ℝ)
    (Q_X : Matrix ιX ιX ℝ) (a₀ : EuclideanSpace ℝ ιY) (a₁ : Matrix ιY ιY ℝ)
    (μ : EuclideanSpace ℝ ιY) (R : Matrix ιY ιY ℝ) (x : EuclideanSpace ℝ ιX) :
    cgnsStepFilterMean A₀ A₁ Q_X a₀ a₁ μ R x =
      a₀ + a₁.toEuclideanLin (cgnsStepMeasMean A₀ A₁ Q_X μ R x) := by
  rw [cgnsStepFilterMean_def, cgnsStepMeasMean_def, map_add,
    cgnsStepFilterGain_eq_mul_kalmanFilterGain]
  have hmul : (a₁ * kalmanFilterGain A₁ Q_X R).toEuclideanLin =
      a₁.toEuclideanLin.comp (kalmanFilterGain A₁ Q_X R).toEuclideanLin := by
    ext v i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hmul, LinearMap.comp_apply, add_assoc]

/-- Factorization of the CGNS filter covariance through the measurement-update covariance:
$P_{\mathrm{filt}} = a_1 P_{\mathrm{meas}} a_1^\top + Q_Y$. -/
theorem cgnsStepFilterCov_eq_mul_measCov (A₁ : Matrix ιX ιY ℝ) (Q_X : Matrix ιX ιX ℝ)
    (a₁ Q_Y R : Matrix ιY ιY ℝ) :
    cgnsStepFilterCov A₁ Q_X a₁ Q_Y R = a₁ * cgnsStepMeasCov A₁ Q_X R * a₁ᵀ + Q_Y := by
  rw [cgnsStepFilterCov_eq_kalmanCovarianceStep, kalmanCovarianceStep_eq_mul_measUpdateCov,
    cgnsStepMeasCov_eq_kalmanMeasUpdateCov]

/-- Positive semidefiniteness of `cgnsStepMeasCov` when $R \succeq 0$ and $Q_X \succ 0$. -/
theorem posSemidef_cgnsStepMeasCov (A₁ : Matrix ιX ιY ℝ) {Q_X : Matrix ιX ιX ℝ}
    {R : Matrix ιY ιY ℝ} (hR : R.PosSemidef) (hQX : Q_X.PosDef) :
    (cgnsStepMeasCov A₁ Q_X R).PosSemidef := by
  rw [cgnsStepMeasCov_eq_kalmanMeasUpdateCov]
  exact posSemidef_kalmanMeasUpdateCov A₁ hR hQX

/-- Positive definiteness of `cgnsStepMeasCov` when $R \succ 0$ and $Q_X \succ 0$. -/
theorem posDef_cgnsStepMeasCov (A₁ : Matrix ιX ιY ℝ) {Q_X : Matrix ιX ιX ℝ} {R : Matrix ιY ιY ℝ}
    (hR : R.PosDef) (hQX : Q_X.PosDef) : (cgnsStepMeasCov A₁ Q_X R).PosDef := by
  rw [cgnsStepMeasCov_eq_kalmanMeasUpdateCov]
  exact posDef_kalmanMeasUpdateCov_of_posDef A₁ hR hQX

/-- Positive definiteness of `cgnsStepFilterCov` when $R \succ 0$, $Q_X \succ 0$, $Q_Y \succeq 0$,
and the transition matrix `a₁` is invertible (`IsUnit`). -/
theorem posDef_cgnsStepFilterCov_of_isUnit (A₁ : Matrix ιX ιY ℝ) {Q_X : Matrix ιX ιX ℝ}
    {a₁ Q_Y R : Matrix ιY ιY ℝ} (hR : R.PosDef) (hQX : Q_X.PosDef) (hQY : Q_Y.PosSemidef)
    (ha₁ : IsUnit a₁) : (cgnsStepFilterCov A₁ Q_X a₁ Q_Y R).PosDef := by
  rw [cgnsStepFilterCov_eq_mul_measCov]
  have hMeas : (cgnsStepMeasCov A₁ Q_X R).PosDef := posDef_cgnsStepMeasCov A₁ hR hQX
  have hConj : (a₁ * cgnsStepMeasCov A₁ Q_X R * a₁ᵀ).PosDef := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      ha₁.posDef_star_right_conjugate_iff.mpr hMeas
  exact hConj.add_posSemidef hQY

end MeasurementUpdate

section BackwardSmoother

variable {ιY : Type*} [Fintype ιY] [DecidableEq ιY]

/-- One-step backward Rauch–Tung–Striebel (RTS) smoother gain
$C = R a_1^\top (a_1 R a_1^\top + Q_Y)^{-1}$. -/
noncomputable def cgnsStepSmootherGain (a₁ Q_Y R : Matrix ιY ιY ℝ) : Matrix ιY ιY ℝ :=
  R * a₁ᵀ * (a₁ * R * a₁ᵀ + Q_Y)⁻¹

/-- Definitional unfolding of `cgnsStepSmootherGain a₁ Q_Y R`. -/
lemma cgnsStepSmootherGain_def (a₁ Q_Y R : Matrix ιY ιY ℝ) :
    cgnsStepSmootherGain a₁ Q_Y R = R * a₁ᵀ * (a₁ * R * a₁ᵀ + Q_Y)⁻¹ := by rfl

/-- Entry `(i, j)` of `cgnsStepSmootherGain a₁ Q_Y R`. -/
@[grind =] lemma cgnsStepSmootherGain_apply (a₁ Q_Y R : Matrix ιY ιY ℝ) (i j : ιY) :
    cgnsStepSmootherGain a₁ Q_Y R i j = (R * a₁ᵀ * (a₁ * R * a₁ᵀ + Q_Y)⁻¹) i j := by rfl

/-- Exact equality between `cgnsStepSmootherGain a₁ Q_Y R` and `kalmanFilterGain a₁ Q_Y R`. -/
lemma cgnsStepSmootherGain_eq_kalmanFilterGain (a₁ Q_Y R : Matrix ιY ιY ℝ) :
    cgnsStepSmootherGain a₁ Q_Y R = kalmanFilterGain a₁ Q_Y R := by
  rw [cgnsStepSmootherGain_def, kalmanFilterGain_def]

/-- One-step backward RTS smoother conditional mean for $Y_0 \mid Y_1 = y$:
$\mu + C(y - (a_0 + a_1 \mu))$. -/
noncomputable def cgnsStepSmootherMean (a₀ : EuclideanSpace ℝ ιY) (a₁ Q_Y : Matrix ιY ιY ℝ)
    (μ : EuclideanSpace ℝ ιY) (R : Matrix ιY ιY ℝ) (y : EuclideanSpace ℝ ιY) :
    EuclideanSpace ℝ ιY :=
  μ + (cgnsStepSmootherGain a₁ Q_Y R).toEuclideanLin (y - (a₀ + a₁.toEuclideanLin μ))

/-- Definitional unfolding of `cgnsStepSmootherMean`. -/
lemma cgnsStepSmootherMean_def (a₀ : EuclideanSpace ℝ ιY) (a₁ Q_Y : Matrix ιY ιY ℝ)
    (μ : EuclideanSpace ℝ ιY) (R : Matrix ιY ιY ℝ) (y : EuclideanSpace ℝ ιY) :
    cgnsStepSmootherMean a₀ a₁ Q_Y μ R y =
      μ + (cgnsStepSmootherGain a₁ Q_Y R).toEuclideanLin (y - (a₀ + a₁.toEuclideanLin μ)) := by rfl

/-- Coordinate `i` of `cgnsStepSmootherMean`. -/
@[grind =] lemma cgnsStepSmootherMean_apply (a₀ : EuclideanSpace ℝ ιY)
    (a₁ Q_Y : Matrix ιY ιY ℝ) (μ : EuclideanSpace ℝ ιY) (R : Matrix ιY ιY ℝ)
    (y : EuclideanSpace ℝ ιY) (i : ιY) :
    cgnsStepSmootherMean a₀ a₁ Q_Y μ R y i =
      μ i + (cgnsStepSmootherGain a₁ Q_Y R *ᵥ (y.ofLp - (a₀.ofLp + a₁ *ᵥ μ.ofLp))) i := by rfl

/-- One-step backward RTS smoother conditional covariance for $Y_0 \mid Y_1$:
$(I - C a_1) R$. -/
noncomputable def cgnsStepSmootherCov (a₁ Q_Y R : Matrix ιY ιY ℝ) : Matrix ιY ιY ℝ :=
  (1 - cgnsStepSmootherGain a₁ Q_Y R * a₁) * R

/-- Definitional unfolding of `cgnsStepSmootherCov a₁ Q_Y R`. -/
lemma cgnsStepSmootherCov_def (a₁ Q_Y R : Matrix ιY ιY ℝ) :
    cgnsStepSmootherCov a₁ Q_Y R = (1 - cgnsStepSmootherGain a₁ Q_Y R * a₁) * R := by rfl

/-- Entry `(i, j)` of `cgnsStepSmootherCov a₁ Q_Y R`. -/
@[grind =] lemma cgnsStepSmootherCov_apply (a₁ Q_Y R : Matrix ιY ιY ℝ) (i j : ιY) :
    cgnsStepSmootherCov a₁ Q_Y R i j =
      (((1 : Matrix ιY ιY ℝ) - cgnsStepSmootherGain a₁ Q_Y R * a₁) * R) i j := by rfl

/-- Exact equality between `cgnsStepSmootherCov a₁ Q_Y R` and `kalmanMeasUpdateCov a₁ Q_Y R`. -/
theorem cgnsStepSmootherCov_eq_kalmanMeasUpdateCov (a₁ Q_Y R : Matrix ιY ιY ℝ) :
    cgnsStepSmootherCov a₁ Q_Y R = kalmanMeasUpdateCov a₁ Q_Y R := by
  rw [cgnsStepSmootherCov_def, cgnsStepSmootherGain_eq_kalmanFilterGain, kalmanMeasUpdateCov_def]

/-- Exact equality between `cgnsStepSmootherMean` and `cgnsStepMeasMean` with `A₀ := a₀`,
`A₁ := a₁`, `Q_X := Q_Y`. -/
theorem cgnsStepSmootherMean_eq_measMean (a₀ : EuclideanSpace ℝ ιY) (a₁ Q_Y : Matrix ιY ιY ℝ)
    (μ : EuclideanSpace ℝ ιY) (R : Matrix ιY ιY ℝ) (y : EuclideanSpace ℝ ιY) :
    cgnsStepSmootherMean a₀ a₁ Q_Y μ R y = cgnsStepMeasMean a₀ a₁ Q_Y μ R y := by
  rw [cgnsStepSmootherMean_def, cgnsStepSmootherGain_eq_kalmanFilterGain, cgnsStepMeasMean_def]

/-- Exact equality between `cgnsStepSmootherCov` and `cgnsStepMeasCov` with `A₁ := a₁`,
`Q_X := Q_Y`. -/
theorem cgnsStepSmootherCov_eq_measCov (a₁ Q_Y R : Matrix ιY ιY ℝ) :
    cgnsStepSmootherCov a₁ Q_Y R = cgnsStepMeasCov a₁ Q_Y R := by
  rw [cgnsStepSmootherCov_eq_kalmanMeasUpdateCov, cgnsStepMeasCov_eq_kalmanMeasUpdateCov]

/-- Expanded subtraction form $R - C a_1 R$ of `cgnsStepSmootherCov`. -/
theorem cgnsStepSmootherCov_eq_sub (a₁ Q_Y R : Matrix ιY ιY ℝ) :
    cgnsStepSmootherCov a₁ Q_Y R = R - cgnsStepSmootherGain a₁ Q_Y R * a₁ * R := by
  rw [cgnsStepSmootherCov_eq_kalmanMeasUpdateCov, kalmanMeasUpdateCov_eq_sub,
    cgnsStepSmootherGain_eq_kalmanFilterGain]

/-- Symmetric quadratic reduction $R - C(a_1 R a_1^\top + Q_Y) C^\top$ of
`cgnsStepSmootherCov` whenever $R, Q_Y$ are symmetric and $a_1 R a_1^\top + Q_Y$ is a unit. -/
theorem cgnsStepSmootherCov_eq_sub_quad (a₁ : Matrix ιY ιY ℝ) {Q_Y R : Matrix ιY ιY ℝ}
    (hR : R.IsSymm) (hQY : Q_Y.IsSymm) (hP : IsUnit (a₁ * R * a₁ᵀ + Q_Y)) :
    cgnsStepSmootherCov a₁ Q_Y R =
      R - cgnsStepSmootherGain a₁ Q_Y R * (a₁ * R * a₁ᵀ + Q_Y) *
        (cgnsStepSmootherGain a₁ Q_Y R)ᵀ := by
  have hS : IsUnit (kalmanInnovCov a₁ Q_Y R) := by simpa only [kalmanInnovCov_def] using hP
  have hSKT := kalmanInnovCov_mul_transpose_kalmanFilterGain a₁ hR hQY hS
  rw [cgnsStepSmootherCov_eq_sub, cgnsStepSmootherGain_eq_kalmanFilterGain,
    Matrix.mul_assoc (kalmanFilterGain a₁ Q_Y R) a₁ R]
  conv_lhs => rw [← hSKT]
  rw [kalmanInnovCov_def, ← Matrix.mul_assoc]

/-- RTS smoothed covariance identity connecting the conditional covariance `cgnsStepSmootherCov`
plus propagated posterior covariance $C P_1^s C^\top$ with the classical RTS formula
$R + C(P_1^s - (a_1 R a_1^\top + Q_Y)) C^\top$. -/
theorem cgnsStepSmootherCov_add_congr (a₁ : Matrix ιY ιY ℝ) {Q_Y R : Matrix ιY ιY ℝ}
    (P₁ : Matrix ιY ιY ℝ) (hR : R.IsSymm) (hQY : Q_Y.IsSymm)
    (hP : IsUnit (a₁ * R * a₁ᵀ + Q_Y)) :
    cgnsStepSmootherCov a₁ Q_Y R +
        cgnsStepSmootherGain a₁ Q_Y R * P₁ * (cgnsStepSmootherGain a₁ Q_Y R)ᵀ =
      R + cgnsStepSmootherGain a₁ Q_Y R * (P₁ - (a₁ * R * a₁ᵀ + Q_Y)) *
        (cgnsStepSmootherGain a₁ Q_Y R)ᵀ := by
  rw [cgnsStepSmootherCov_eq_sub_quad a₁ hR hQY hP]
  simp only [Matrix.mul_sub, Matrix.sub_mul]
  abel

/-- Positive semidefiniteness of `cgnsStepSmootherCov` whenever $R, Q_Y \succeq 0$ and
$a_1 R a_1^\top + Q_Y$ is invertible (`IsUnit`). -/
theorem posSemidef_cgnsStepSmootherCov_of_isUnit (a₁ : Matrix ιY ιY ℝ) {Q_Y R : Matrix ιY ιY ℝ}
    (hR : R.PosSemidef) (hQY : Q_Y.PosSemidef) (hP : IsUnit (a₁ * R * a₁ᵀ + Q_Y)) :
    (cgnsStepSmootherCov a₁ Q_Y R).PosSemidef := by
  have hS : IsUnit (kalmanInnovCov a₁ Q_Y R) := by simpa only [kalmanInnovCov_def] using hP
  have hJ := joseph_completion_of_squares_of_isUnit a₁ hR.isHermitian.isSymm hQY.isHermitian.isSymm
    hS (kalmanFilterGain a₁ Q_Y R)
  rw [sub_self, Matrix.zero_mul, Matrix.zero_mul, add_zero] at hJ
  rw [cgnsStepSmootherCov_eq_kalmanMeasUpdateCov, ← hJ]
  have h1 := hR.mul_mul_conjTranspose_same (1 - kalmanFilterGain a₁ Q_Y R * a₁)
  have h2 := hQY.mul_mul_conjTranspose_same (kalmanFilterGain a₁ Q_Y R)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h1.add h2

/-- Positive semidefiniteness of `cgnsStepSmootherCov` when $R, Q_Y \succeq 0$ and
$a_1 R a_1^\top + Q_Y \succ 0$. -/
theorem posSemidef_cgnsStepSmootherCov (a₁ : Matrix ιY ιY ℝ) {Q_Y R : Matrix ιY ιY ℝ}
    (hR : R.PosSemidef) (hQY : Q_Y.PosSemidef) (hP : (a₁ * R * a₁ᵀ + Q_Y).PosDef) :
    (cgnsStepSmootherCov a₁ Q_Y R).PosSemidef :=
  posSemidef_cgnsStepSmootherCov_of_isUnit a₁ hR hQY hP.isUnit

/-- Positive definiteness of `cgnsStepSmootherCov` when $R \succ 0$ and $Q_Y \succ 0$. -/
theorem posDef_cgnsStepSmootherCov (a₁ : Matrix ιY ιY ℝ) {Q_Y R : Matrix ιY ιY ℝ}
    (hR : R.PosDef) (hQY : Q_Y.PosDef) : (cgnsStepSmootherCov a₁ Q_Y R).PosDef := by
  rw [cgnsStepSmootherCov_eq_kalmanMeasUpdateCov]
  exact posDef_kalmanMeasUpdateCov_of_posDef a₁ hR hQY

end BackwardSmoother

end SingleStepOperators

section JointGaussianStepAndCondDistrib

private lemma posSemidef_fromBlocks_diag {ι κ : Type*} [Finite ι] [Finite κ]
    {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A (0 : Matrix ι κ ℝ) 0 D).PosSemidef := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext (i | i) (j | j)
    · exact hA.isHermitian.apply i j
    · simp
    · simp
    · exact hD.isHermitian.apply i j
  · rw [← Sum.elim_comp_inl_inr x, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
    simp only [Matrix.zero_mulVec, add_zero, zero_add, star_trivial]
    exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hD.dotProduct_mulVec_nonneg _)

private lemma inner_sumEquivProd_symm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (t : EuclideanSpace ℝ (ι ⊕ κ)) (x₁ : EuclideanSpace ℝ ι) (x₂ : EuclideanSpace ℝ κ) :
    ⟪t, EuclideanSpace.sumEquivProd.symm (x₁, x₂)⟫ =
      ⟪(EuclideanSpace.sumEquivProd t).1, x₁⟫ + ⟪(EuclideanSpace.sumEquivProd t).2, x₂⟫ := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, RCLike.inner_apply, conj_trivial]
  rfl

private lemma fromBlocks_diag_dotProduct_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S₁ : Matrix ι ι ℝ) (S₂ : Matrix κ κ ℝ) (t : EuclideanSpace ℝ (ι ⊕ κ)) :
    t.ofLp ⬝ᵥ (Matrix.fromBlocks S₁ 0 0 S₂ *ᵥ t.ofLp) =
      (EuclideanSpace.sumEquivProd t).1.ofLp ⬝ᵥ
          (S₁ *ᵥ (EuclideanSpace.sumEquivProd t).1.ofLp) +
        (EuclideanSpace.sumEquivProd t).2.ofLp ⬝ᵥ
          (S₂ *ᵥ (EuclideanSpace.sumEquivProd t).2.ofLp) := by
  rw [Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
  simp only [Matrix.zero_mulVec, add_zero, zero_add]
  rfl

/-- Pushing forward the product of two positive-semidefinite multivariate Gaussian measures along
`EuclideanSpace.sumEquivProd.symm` yields the joint block-diagonal multivariate Gaussian law. -/
theorem map_sumEquivProd_symm_prod_multivariateGaussian
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (m₁ : EuclideanSpace ℝ ι) (m₂ : EuclideanSpace ℝ κ)
    {S₁ : Matrix ι ι ℝ} {S₂ : Matrix κ κ ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    ((multivariateGaussian m₁ S₁).prod (multivariateGaussian m₂ S₂)).map
        EuclideanSpace.sumEquivProd.symm =
      multivariateGaussian (EuclideanSpace.sumEquivProd.symm (m₁, m₂))
        (Matrix.fromBlocks S₁ 0 0 S₂) := by
  have hBlock : (Matrix.fromBlocks S₁ (0 : Matrix ι κ ℝ) 0 S₂).PosSemidef :=
    posSemidef_fromBlocks_diag hS₁ hS₂
  apply Measure.ext_of_charFun
  funext t
  have hmap : charFun (((multivariateGaussian m₁ S₁).prod (multivariateGaussian m₂ S₂)).map
      EuclideanSpace.sumEquivProd.symm) t =
      charFun (multivariateGaussian m₁ S₁) (EuclideanSpace.sumEquivProd t).1 *
        charFun (multivariateGaussian m₂ S₂) (EuclideanSpace.sumEquivProd t).2 := by
    rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    have hpt : (fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
        Complex.exp (⟪EuclideanSpace.sumEquivProd.symm x, t⟫ * Complex.I)) =
        fun x ↦ Complex.exp (↑⟪x.1, (EuclideanSpace.sumEquivProd t).1⟫ * Complex.I) *
          Complex.exp (↑⟪x.2, (EuclideanSpace.sumEquivProd t).2⟫ * Complex.I) := by
      ext x
      rw [real_inner_comm, inner_sumEquivProd_symm, real_inner_comm x.1, real_inner_comm x.2,
        Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [hpt, integral_prod_mul (fun x₁ ↦ Complex.exp (↑⟪x₁, (EuclideanSpace.sumEquivProd t).1⟫ *
      Complex.I)) (fun x₂ ↦ Complex.exp (↑⟪x₂, (EuclideanSpace.sumEquivProd t).2⟫ * Complex.I))]
    rfl
  rw [hmap, charFun_multivariateGaussian hS₁, charFun_multivariateGaussian hS₂,
    charFun_multivariateGaussian hBlock, ← Complex.exp_add, inner_sumEquivProd_symm,
    fromBlocks_diag_dotProduct_mulVec]
  congr 1
  simp only [Complex.ofReal_add]
  ring

private lemma one_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) : (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
  simp

private lemma zero_toEuclideanLin {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) : (0 : Matrix κ ι ℝ).toEuclideanLin x = 0 := by
  ext i
  simp [Matrix.toEuclideanLin]

private lemma fromBlocks_toEuclideanLin_sumEquivProd_symm
    {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (A : Matrix κ₁ ι₁ ℝ) (B : Matrix κ₁ ι₂ ℝ) (C : Matrix κ₂ ι₁ ℝ) (D : Matrix κ₂ ι₂ ℝ)
    (x₁ : EuclideanSpace ℝ ι₁) (x₂ : EuclideanSpace ℝ ι₂) :
    (Matrix.fromBlocks A B C D).toEuclideanLin (EuclideanSpace.sumEquivProd.symm (x₁, x₂)) =
      EuclideanSpace.sumEquivProd.symm
        (A.toEuclideanLin x₁ + B.toEuclideanLin x₂, C.toEuclideanLin x₁ + D.toEuclideanLin x₂) := by
  ext (i | j)
  · simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec]; rfl
  · simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec]; rfl

private lemma fromCols_toEuclideanLin_sumEquivProd_symm
    {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (A : Matrix κ ι₁ ℝ) (B : Matrix κ ι₂ ℝ)
    (x₁ : EuclideanSpace ℝ ι₁) (x₂ : EuclideanSpace ℝ ι₂) :
    (Matrix.fromCols A B).toEuclideanLin (EuclideanSpace.sumEquivProd.symm (x₁, x₂)) =
      A.toEuclideanLin x₁ + B.toEuclideanLin x₂ := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.fromCols_mulVec]
  rfl

section AffineObsHelpers

private noncomputable def affineObsJointLaw {ιY ιObs : Type*}
    [Fintype ιY] [DecidableEq ιY] [Fintype ιObs] [DecidableEq ιObs]
    (B₀ : EuclideanSpace ℝ ιObs) (B₁ : Matrix ιObs ιY ℝ) (Q : Matrix ιObs ιObs ℝ)
    (μ : EuclideanSpace ℝ ιY) (R : Matrix ιY ιY ℝ) : Measure (EuclideanSpace ℝ (ιY ⊕ ιObs)) :=
  ((multivariateGaussian μ R).prod (multivariateGaussian 0 Q)).map
    (fun q ↦ EuclideanSpace.sumEquivProd.symm (q.1, B₀ + B₁.toEuclideanLin q.1 + q.2))

private instance isProbabilityMeasure_affineObsJointLaw {ιY ιObs : Type*}
    [Fintype ιY] [DecidableEq ιY] [Fintype ιObs] [DecidableEq ιObs]
    (B₀ : EuclideanSpace ℝ ιObs) (B₁ : Matrix ιObs ιY ℝ) (Q : Matrix ιObs ιObs ℝ)
    (μ : EuclideanSpace ℝ ιY) (R : Matrix ιY ιY ℝ) :
    IsProbabilityMeasure (affineObsJointLaw B₀ B₁ Q μ R) := by
  rw [affineObsJointLaw]
  infer_instance

private noncomputable def affineObsJointMean {ιY ιObs : Type*} [Fintype ιY]
    [DecidableEq ιY] [Fintype ιObs] (B₀ : EuclideanSpace ℝ ιObs) (B₁ : Matrix ιObs ιY ℝ)
    (μ : EuclideanSpace ℝ ιY) : EuclideanSpace ℝ (ιY ⊕ ιObs) :=
  EuclideanSpace.sumEquivProd.symm (μ, B₀ + B₁.toEuclideanLin μ)

private def affineObsJointCov {ιY ιObs : Type*} [Fintype ιY]
    (B₁ : Matrix ιObs ιY ℝ) (Q : Matrix ιObs ιObs ℝ) (R : Matrix ιY ιY ℝ) :
    Matrix (ιY ⊕ ιObs) (ιY ⊕ ιObs) ℝ :=
  Matrix.fromBlocks R (R * B₁ᵀ) (B₁ * R) (B₁ * R * B₁ᵀ + Q)

private def affineObsTransitionMatrix {ιY ιObs : Type*} [DecidableEq ιY] [DecidableEq ιObs]
    (B₁ : Matrix ιObs ιY ℝ) : Matrix (ιY ⊕ ιObs) (ιY ⊕ ιObs) ℝ :=
  Matrix.fromBlocks 1 0 B₁ 1

private lemma affineObsTransitionMatrix_mul_cov_mul_transpose {ιY ιObs : Type*}
    [Fintype ιY] [DecidableEq ιY] [Fintype ιObs] [DecidableEq ιObs]
    (B₁ : Matrix ιObs ιY ℝ) (Q : Matrix ιObs ιObs ℝ) (R : Matrix ιY ιY ℝ) :
    affineObsTransitionMatrix B₁ * Matrix.fromBlocks R 0 0 Q * (affineObsTransitionMatrix B₁)ᵀ =
      affineObsJointCov B₁ Q R := by
  rw [affineObsTransitionMatrix, affineObsJointCov, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]

private lemma posSemidef_affineObsJointCov {ιY ιObs : Type*}
    [Fintype ιY] [Finite ιObs] (B₁ : Matrix ιObs ιY ℝ) {Q : Matrix ιObs ιObs ℝ}
    {R : Matrix ιY ιY ℝ} (hR : R.PosSemidef) (hQ : Q.PosSemidef) :
    (affineObsJointCov B₁ Q R).PosSemidef := by
  classical
  let := Fintype.ofFinite ιObs
  rw [← affineObsTransitionMatrix_mul_cov_mul_transpose]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_fromBlocks_diag hR hQ).mul_mul_conjTranspose_same (affineObsTransitionMatrix B₁)

private lemma affineObsJointLaw_eq_multivariateGaussian {ιY ιObs : Type*}
    [Fintype ιY] [DecidableEq ιY] [Fintype ιObs] [DecidableEq ιObs]
    (B₀ : EuclideanSpace ℝ ιObs) (B₁ : Matrix ιObs ιY ℝ) {Q : Matrix ιObs ιObs ℝ}
    (μ : EuclideanSpace ℝ ιY) {R : Matrix ιY ιY ℝ} (hR : R.PosSemidef) (hQ : Q.PosSemidef) :
    affineObsJointLaw B₀ B₁ Q μ R =
      multivariateGaussian (affineObsJointMean B₀ B₁ μ) (affineObsJointCov B₁ Q R) := by
  let L := affineObsTransitionMatrix B₁
  let c : EuclideanSpace ℝ (ιY ⊕ ιObs) := EuclideanSpace.sumEquivProd.symm (0, B₀)
  have hmap : affineObsJointLaw B₀ B₁ Q μ R =
      (((multivariateGaussian μ R).prod (multivariateGaussian 0 Q)).map
        EuclideanSpace.sumEquivProd.symm).map (fun z ↦ L.toEuclideanLin z + c) := by
    rw [affineObsJointLaw, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext q
    dsimp only [Function.comp_apply, L, affineObsTransitionMatrix, c]
    rw [fromBlocks_toEuclideanLin_sumEquivProd_symm, one_toEuclideanLin, one_toEuclideanLin,
      zero_toEuclideanLin, add_zero, ← map_add]
    congr 1
    ext1 <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel
  rw [hmap, map_sumEquivProd_symm_prod_multivariateGaussian μ 0 hR hQ,
    TauCeti.Probability.map_affine_multivariateGaussian _ (posSemidef_fromBlocks_diag hR hQ)]
  congr 1
  · dsimp only [L, affineObsTransitionMatrix, affineObsJointMean, c]
    rw [fromBlocks_toEuclideanLin_sumEquivProd_symm, one_toEuclideanLin, one_toEuclideanLin,
      zero_toEuclideanLin, add_zero, add_zero, ← map_add]
    congr 1
    ext1 <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel
  · exact affineObsTransitionMatrix_mul_cov_mul_transpose B₁ Q R

private lemma condDistrib_of_hasLaw_affineObs {ιY ιObs Ω : Type*}
    [Fintype ιY] [DecidableEq ιY] [Fintype ιObs] [DecidableEq ιObs]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (B₀ : EuclideanSpace ℝ ιObs) (B₁ : Matrix ιObs ιY ℝ) {Q : Matrix ιObs ιObs ℝ}
    (μ : EuclideanSpace ℝ ιY) {R : Matrix ιY ιY ℝ} (hR : R.PosSemidef) (hQ : Q.PosSemidef)
    (hObs : (B₁ * R * B₁ᵀ + Q).PosDef) (Z : Ω → EuclideanSpace ℝ (ιY ⊕ ιObs))
    (hZ : HasLaw Z (affineObsJointLaw B₀ B₁ Q μ R) P) :
    condDistrib (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1)
        (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2) P =ᵐ[
      P.map (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2)]
      fun x ↦ multivariateGaussian
        (μ + (kalmanFilterGain B₁ Q R).toEuclideanLin (x - (B₀ + B₁.toEuclideanLin μ)))
        (kalmanMeasUpdateCov B₁ Q R) := by
  rw [affineObsJointLaw_eq_multivariateGaussian B₀ B₁ μ hR hQ] at hZ
  have hS := posSemidef_affineObsJointCov B₁ hR hQ
  have hcond := TauCeti.Probability.condDistrib_multivariateGaussian Z
    (affineObsJointMean B₀ B₁ μ) hZ hS
  have hSub₂₂ : (affineObsJointCov B₁ Q R).submatrix Sum.inr Sum.inr = B₁ * R * B₁ᵀ + Q := rfl
  have hS₂₂ : ((affineObsJointCov B₁ Q R).submatrix Sum.inr Sum.inr).PosDef := by
    rw [hSub₂₂]; exact hObs
  have hSub₁₁ : (affineObsJointCov B₁ Q R).submatrix Sum.inl Sum.inl = R := rfl
  have hSub₁₂ : (affineObsJointCov B₁ Q R).submatrix Sum.inl Sum.inr = R * B₁ᵀ := rfl
  have hSub₂₁ : (affineObsJointCov B₁ Q R).submatrix Sum.inr Sum.inl = B₁ * R := rfl
  have hMean₁ : (EuclideanSpace.sumEquivProd (affineObsJointMean B₀ B₁ μ)).1 = μ := by
    rw [affineObsJointMean, ContinuousLinearEquiv.apply_symm_apply]
  have hMean₂ : (EuclideanSpace.sumEquivProd (affineObsJointMean B₀ B₁ μ)).2 =
      B₀ + B₁.toEuclideanLin μ := by
    rw [affineObsJointMean, ContinuousLinearEquiv.apply_symm_apply]
  refine hcond.trans (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [EuclideanSpace.gaussianCondKernel_apply,
    EuclideanSpace.gaussianCondMean_of_posDef _ hS₂₂,
    Matrix.gaussianCondCov_of_posDef hS₂₂,
    hSub₁₁, hSub₁₂, hSub₂₁, hSub₂₂, hMean₁, hMean₂,
    ← kalmanFilterGain_def, ← Matrix.mul_assoc (kalmanFilterGain B₁ Q R) B₁ R,
    ← kalmanMeasUpdateCov_eq_sub]

private lemma hasLaw_affineObs_of_indepFun {ιY ιObs Ω : Type*}
    [Fintype ιY] [DecidableEq ιY] [Fintype ιObs] [DecidableEq ιObs]
    [MeasurableSpace Ω] {P : Measure Ω}
    (B₀ : EuclideanSpace ℝ ιObs) (B₁ : Matrix ιObs ιY ℝ) {Q : Matrix ιObs ιObs ℝ}
    (μ : EuclideanSpace ℝ ιY) {R : Matrix ιY ιY ℝ}
    {Y₀ : Ω → EuclideanSpace ℝ ιY} {W : Ω → EuclideanSpace ℝ ιObs}
    (hY₀ : HasLaw Y₀ (multivariateGaussian μ R) P)
    (hW : HasLaw W (multivariateGaussian 0 Q) P) (hInd : IndepFun Y₀ W P) :
    HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm
      (Y₀ ω, B₀ + B₁.toEuclideanLin (Y₀ ω) + W ω))
      (affineObsJointLaw B₀ B₁ Q μ R) P := by
  let : IsProbabilityMeasure P := hY₀.isProbabilityMeasure
  have hProd := hInd.hasLaw_prod hY₀ hW
  refine ⟨by fun_prop, ?_⟩
  rw [affineObsJointLaw, ← hProd.map_eq]
  exact (AEMeasurable.map_map_of_aemeasurable
    (by fun_prop : AEMeasurable (fun q : EuclideanSpace ℝ ιY × EuclideanSpace ℝ ιObs ↦
      EuclideanSpace.sumEquivProd.symm (q.1, B₀ + B₁.toEuclideanLin q.1 + q.2)) _)
    hProd.aemeasurable).symm

end AffineObsHelpers

section CGNSJointLaws

variable {ιX ιY : Type*}

/-- Mean vector of the independent CGNS noise triple $(Y_0, W_Y, W_X)$. -/
noncomputable def cgnsStepNoiseMean [Fintype ιX] [Fintype ιY] (μ : EuclideanSpace ℝ ιY) :
    EuclideanSpace ℝ ((ιY ⊕ ιY) ⊕ ιX) :=
  EuclideanSpace.sumEquivProd.symm (EuclideanSpace.sumEquivProd.symm (μ, 0), 0)

/-- Definitional unfolding of `cgnsStepNoiseMean`. -/
lemma cgnsStepNoiseMean_def [Fintype ιX] [Fintype ιY] (μ : EuclideanSpace ℝ ιY) :
    cgnsStepNoiseMean (ιX := ιX) μ =
      EuclideanSpace.sumEquivProd.symm (EuclideanSpace.sumEquivProd.symm (μ, 0), 0) := by rfl

/-- Covariance matrix of the independent CGNS noise triple $(Y_0, W_Y, W_X)$. -/
def cgnsStepNoiseCov (R Q_Y : Matrix ιY ιY ℝ) (Q_X : Matrix ιX ιX ℝ) :
    Matrix ((ιY ⊕ ιY) ⊕ ιX) ((ιY ⊕ ιY) ⊕ ιX) ℝ :=
  Matrix.fromBlocks (Matrix.fromBlocks R 0 0 Q_Y) 0 0 Q_X

/-- Definitional unfolding of `cgnsStepNoiseCov`. -/
lemma cgnsStepNoiseCov_def (R Q_Y : Matrix ιY ιY ℝ) (Q_X : Matrix ιX ιX ℝ) :
    cgnsStepNoiseCov R Q_Y Q_X = Matrix.fromBlocks (Matrix.fromBlocks R 0 0 Q_Y) 0 0 Q_X := by rfl

/-- Entry `(i, j)` of `cgnsStepNoiseCov R Q_Y Q_X`. -/
@[grind =] lemma cgnsStepNoiseCov_apply (R Q_Y : Matrix ιY ιY ℝ) (Q_X : Matrix ιX ιX ℝ)
    (i j : (ιY ⊕ ιY) ⊕ ιX) :
    cgnsStepNoiseCov R Q_Y Q_X i j =
      Matrix.fromBlocks (Matrix.fromBlocks R 0 0 Q_Y) 0 0 Q_X i j := by rfl

/-- The noise covariance `cgnsStepNoiseCov` is positive semidefinite whenever
$R, Q_Y, Q_X \succeq 0$. -/
lemma posSemidef_cgnsStepNoiseCov [Finite ιX] [Finite ιY] {R Q_Y : Matrix ιY ιY ℝ}
    {Q_X : Matrix ιX ιX ℝ} (hR : R.PosSemidef) (hQY : Q_Y.PosSemidef) (hQX : Q_X.PosSemidef) :
    (cgnsStepNoiseCov R Q_Y Q_X).PosSemidef :=
  posSemidef_fromBlocks_diag (posSemidef_fromBlocks_diag hR hQY) hQX

/-- Joint covariance block matrix of $(Y_1, X_1)$ on $(\iota_Y \oplus \iota_X) \times
(\iota_Y \oplus \iota_X)$. -/
def cgnsStepJointCov [Fintype ιY] (A₁ : Matrix ιX ιY ℝ) (Q_X : Matrix ιX ιX ℝ)
    (a₁ Q_Y R : Matrix ιY ιY ℝ) : Matrix (ιY ⊕ ιX) (ιY ⊕ ιX) ℝ :=
  Matrix.fromBlocks (a₁ * R * a₁ᵀ + Q_Y) (a₁ * R * A₁ᵀ) (A₁ * R * a₁ᵀ) (A₁ * R * A₁ᵀ + Q_X)

/-- Definitional unfolding of `cgnsStepJointCov`. -/
lemma cgnsStepJointCov_def [Fintype ιY] (A₁ : Matrix ιX ιY ℝ) (Q_X : Matrix ιX ιX ℝ)
    (a₁ Q_Y R : Matrix ιY ιY ℝ) :
    cgnsStepJointCov A₁ Q_X a₁ Q_Y R =
      Matrix.fromBlocks (a₁ * R * a₁ᵀ + Q_Y) (a₁ * R * A₁ᵀ) (A₁ * R * a₁ᵀ)
        (A₁ * R * A₁ᵀ + Q_X) := by rfl

/-- Entry `(i, j)` of `cgnsStepJointCov`. -/
@[grind =] lemma cgnsStepJointCov_apply [Fintype ιY] (A₁ : Matrix ιX ιY ℝ)
    (Q_X : Matrix ιX ιX ℝ) (a₁ Q_Y R : Matrix ιY ιY ℝ) (i j : ιY ⊕ ιX) :
    cgnsStepJointCov A₁ Q_X a₁ Q_Y R i j =
      Matrix.fromBlocks (a₁ * R * a₁ᵀ + Q_Y) (a₁ * R * A₁ᵀ) (A₁ * R * a₁ᵀ)
        (A₁ * R * A₁ᵀ + Q_X) i j := by rfl

private def cgnsStepTransitionMatrix [DecidableEq ιX] [DecidableEq ιY]
    (A₁ : Matrix ιX ιY ℝ) (a₁ : Matrix ιY ιY ℝ) : Matrix (ιY ⊕ ιX) ((ιY ⊕ ιY) ⊕ ιX) ℝ :=
  Matrix.fromBlocks (Matrix.fromCols a₁ 1) 0 (Matrix.fromCols A₁ 0) 1

private lemma cgnsStepTransitionMatrix_mul_cov_mul_transpose
    [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]
    (A₁ : Matrix ιX ιY ℝ) (Q_X : Matrix ιX ιX ℝ) (a₁ Q_Y R : Matrix ιY ιY ℝ) :
    cgnsStepTransitionMatrix A₁ a₁ * cgnsStepNoiseCov R Q_Y Q_X *
        (cgnsStepTransitionMatrix A₁ a₁)ᵀ =
      cgnsStepJointCov A₁ Q_X a₁ Q_Y R := by
  rw [cgnsStepTransitionMatrix, cgnsStepNoiseCov, cgnsStepJointCov,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
    Matrix.fromCols_mul_fromRows, Matrix.transpose_one, Matrix.transpose_zero, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]

/-- Positive semidefiniteness of `cgnsStepJointCov` whenever $R, Q_Y, Q_X \succeq 0$. -/
theorem posSemidef_cgnsStepJointCov [Finite ιX] [Fintype ιY] (A₁ : Matrix ιX ιY ℝ)
    {Q_X : Matrix ιX ιX ℝ} (a₁ : Matrix ιY ιY ℝ) {Q_Y R : Matrix ιY ιY ℝ} (hR : R.PosSemidef)
    (hQY : Q_Y.PosSemidef) (hQX : Q_X.PosSemidef) :
    (cgnsStepJointCov A₁ Q_X a₁ Q_Y R).PosSemidef := by
  classical
  let := Fintype.ofFinite ιX
  rw [← cgnsStepTransitionMatrix_mul_cov_mul_transpose]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_cgnsStepNoiseCov hR hQY hQX).mul_mul_conjTranspose_same
      (cgnsStepTransitionMatrix A₁ a₁)

/-- Joint mean of $(Y_1, X_1)$ in `EuclideanSpace ℝ (ιY ⊕ ιX)`. -/
noncomputable def cgnsStepJointMean [Fintype ιX] [Fintype ιY] [DecidableEq ιY]
    (A₀ : EuclideanSpace ℝ ιX) (A₁ : Matrix ιX ιY ℝ) (a₀ : EuclideanSpace ℝ ιY)
    (a₁ : Matrix ιY ιY ℝ) (μ : EuclideanSpace ℝ ιY) : EuclideanSpace ℝ (ιY ⊕ ιX) :=
  EuclideanSpace.sumEquivProd.symm (a₀ + a₁.toEuclideanLin μ, A₀ + A₁.toEuclideanLin μ)

/-- Definitional unfolding of `cgnsStepJointMean`. -/
lemma cgnsStepJointMean_def [Fintype ιX] [Fintype ιY] [DecidableEq ιY]
    (A₀ : EuclideanSpace ℝ ιX) (A₁ : Matrix ιX ιY ℝ) (a₀ : EuclideanSpace ℝ ιY)
    (a₁ : Matrix ιY ιY ℝ) (μ : EuclideanSpace ℝ ιY) :
    cgnsStepJointMean A₀ A₁ a₀ a₁ μ =
      EuclideanSpace.sumEquivProd.symm (a₀ + a₁.toEuclideanLin μ, A₀ + A₁.toEuclideanLin μ) := by
  rfl

/-- Joint mean of $(Y_0, X_1)$ in `EuclideanSpace ℝ (ιY ⊕ ιX)`. -/
noncomputable def cgnsStepMeasJointMean [Fintype ιX] [Fintype ιY] [DecidableEq ιY]
    (A₀ : EuclideanSpace ℝ ιX) (A₁ : Matrix ιX ιY ℝ) (μ : EuclideanSpace ℝ ιY) :
    EuclideanSpace ℝ (ιY ⊕ ιX) :=
  EuclideanSpace.sumEquivProd.symm (μ, A₀ + A₁.toEuclideanLin μ)

/-- Definitional unfolding of `cgnsStepMeasJointMean`. -/
lemma cgnsStepMeasJointMean_def [Fintype ιX] [Fintype ιY] [DecidableEq ιY]
    (A₀ : EuclideanSpace ℝ ιX) (A₁ : Matrix ιX ιY ℝ) (μ : EuclideanSpace ℝ ιY) :
    cgnsStepMeasJointMean A₀ A₁ μ =
      EuclideanSpace.sumEquivProd.symm (μ, A₀ + A₁.toEuclideanLin μ) := by rfl

/-- Joint covariance block matrix of $(Y_0, X_1)$ on $(\iota_Y \oplus \iota_X) \times
(\iota_Y \oplus \iota_X)$. -/
def cgnsStepMeasJointCov [Fintype ιY] (A₁ : Matrix ιX ιY ℝ) (Q_X : Matrix ιX ιX ℝ)
    (R : Matrix ιY ιY ℝ) : Matrix (ιY ⊕ ιX) (ιY ⊕ ιX) ℝ :=
  Matrix.fromBlocks R (R * A₁ᵀ) (A₁ * R) (A₁ * R * A₁ᵀ + Q_X)

/-- Definitional unfolding of `cgnsStepMeasJointCov`. -/
lemma cgnsStepMeasJointCov_def [Fintype ιY] (A₁ : Matrix ιX ιY ℝ) (Q_X : Matrix ιX ιX ℝ)
    (R : Matrix ιY ιY ℝ) :
    cgnsStepMeasJointCov A₁ Q_X R =
      Matrix.fromBlocks R (R * A₁ᵀ) (A₁ * R) (A₁ * R * A₁ᵀ + Q_X) := by rfl

/-- Entry `(i, j)` of `cgnsStepMeasJointCov`. -/
@[grind =] lemma cgnsStepMeasJointCov_apply [Fintype ιY] (A₁ : Matrix ιX ιY ℝ)
    (Q_X : Matrix ιX ιX ℝ) (R : Matrix ιY ιY ℝ) (i j : ιY ⊕ ιX) :
    cgnsStepMeasJointCov A₁ Q_X R i j =
      Matrix.fromBlocks R (R * A₁ᵀ) (A₁ * R) (A₁ * R * A₁ᵀ + Q_X) i j := by rfl

/-- Positive semidefiniteness of `cgnsStepMeasJointCov` whenever $R \succeq 0$ and
$Q_X \succeq 0$. -/
theorem posSemidef_cgnsStepMeasJointCov [Finite ιX] [Fintype ιY] (A₁ : Matrix ιX ιY ℝ)
    {Q_X : Matrix ιX ιX ℝ} {R : Matrix ιY ιY ℝ} (hR : R.PosSemidef) (hQX : Q_X.PosSemidef) :
    (cgnsStepMeasJointCov A₁ Q_X R).PosSemidef :=
  posSemidef_affineObsJointCov A₁ hR hQX

/-- Joint covariance block matrix of $(Y_0, Y_1)$ on $(\iota_Y \oplus \iota_Y) \times
(\iota_Y \oplus \iota_Y)$. -/
def cgnsStepSmootherJointCov [Fintype ιY] (a₁ Q_Y R : Matrix ιY ιY ℝ) :
    Matrix (ιY ⊕ ιY) (ιY ⊕ ιY) ℝ :=
  Matrix.fromBlocks R (R * a₁ᵀ) (a₁ * R) (a₁ * R * a₁ᵀ + Q_Y)

/-- Definitional unfolding of `cgnsStepSmootherJointCov`. -/
lemma cgnsStepSmootherJointCov_def [Fintype ιY] (a₁ Q_Y R : Matrix ιY ιY ℝ) :
    cgnsStepSmootherJointCov a₁ Q_Y R =
      Matrix.fromBlocks R (R * a₁ᵀ) (a₁ * R) (a₁ * R * a₁ᵀ + Q_Y) := by rfl

/-- Entry `(i, j)` of `cgnsStepSmootherJointCov`. -/
@[grind =] lemma cgnsStepSmootherJointCov_apply [Fintype ιY] (a₁ Q_Y R : Matrix ιY ιY ℝ)
    (i j : ιY ⊕ ιY) :
    cgnsStepSmootherJointCov a₁ Q_Y R i j =
      Matrix.fromBlocks R (R * a₁ᵀ) (a₁ * R) (a₁ * R * a₁ᵀ + Q_Y) i j := by rfl

/-- Positive semidefiniteness of `cgnsStepSmootherJointCov` whenever $R \succeq 0$ and
$Q_Y \succeq 0$. -/
theorem posSemidef_cgnsStepSmootherJointCov [Fintype ιY] (a₁ : Matrix ιY ιY ℝ)
    {Q_Y R : Matrix ιY ιY ℝ} (hR : R.PosSemidef) (hQY : Q_Y.PosSemidef) :
    (cgnsStepSmootherJointCov a₁ Q_Y R).PosSemidef :=
  posSemidef_affineObsJointCov a₁ hR hQY

variable [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]

/-- Joint prior-and-noise Gaussian measure on `EuclideanSpace ℝ ((ιY ⊕ ιY) ⊕ ιX)` for the
independent triple $(Y_0, W_Y, W_X)$ with $Y_0 \sim \mathcal{N}(\mu, R)$, $W_Y \sim \mathcal{N}(0,
Q_Y)$, and $W_X \sim \mathcal{N}(0, Q_X)$. -/
noncomputable def cgnsStepNoiseLaw (μ : EuclideanSpace ℝ ιY) (R Q_Y : Matrix ιY ιY ℝ)
    (Q_X : Matrix ιX ιX ℝ) : Measure (EuclideanSpace ℝ ((ιY ⊕ ιY) ⊕ ιX)) :=
  (((multivariateGaussian μ R).prod (multivariateGaussian 0 Q_Y)).prod
    (multivariateGaussian 0 Q_X)).map
    (fun q ↦ EuclideanSpace.sumEquivProd.symm (EuclideanSpace.sumEquivProd.symm q.1, q.2))

/-- Definitional unfolding of `cgnsStepNoiseLaw`. -/
lemma cgnsStepNoiseLaw_def (μ : EuclideanSpace ℝ ιY) (R Q_Y : Matrix ιY ιY ℝ)
    (Q_X : Matrix ιX ιX ℝ) :
    cgnsStepNoiseLaw μ R Q_Y Q_X =
      (((multivariateGaussian μ R).prod (multivariateGaussian 0 Q_Y)).prod
        (multivariateGaussian 0 Q_X)).map
        (fun q ↦ EuclideanSpace.sumEquivProd.symm (EuclideanSpace.sumEquivProd.symm q.1, q.2)) := by
  rfl

/-- Identification of `cgnsStepNoiseLaw` as a single multivariate Gaussian measure on
`EuclideanSpace ℝ ((ιY ⊕ ιY) ⊕ ιX)`. -/
theorem cgnsStepNoiseLaw_eq_multivariateGaussian (μ : EuclideanSpace ℝ ιY)
    {R Q_Y : Matrix ιY ιY ℝ} {Q_X : Matrix ιX ιX ℝ} (hR : R.PosSemidef)
    (hQY : Q_Y.PosSemidef) (hQX : Q_X.PosSemidef) :
    cgnsStepNoiseLaw μ R Q_Y Q_X =
      multivariateGaussian (cgnsStepNoiseMean μ) (cgnsStepNoiseCov R Q_Y Q_X) := by
  have hcomp :
      (fun q : (EuclideanSpace ℝ ιY × EuclideanSpace ℝ ιY) × EuclideanSpace ℝ ιX ↦
        EuclideanSpace.sumEquivProd.symm (EuclideanSpace.sumEquivProd.symm q.1, q.2)) =
        (EuclideanSpace.sumEquivProd.symm :
          EuclideanSpace ℝ (ιY ⊕ ιY) × EuclideanSpace ℝ ιX →
            EuclideanSpace ℝ ((ιY ⊕ ιY) ⊕ ιX)) ∘
        Prod.map EuclideanSpace.sumEquivProd.symm id := rfl
  have hm := Measure.map_prod_map
    ((multivariateGaussian μ R).prod (multivariateGaussian 0 Q_Y))
    (multivariateGaussian 0 Q_X)
    (by fun_prop : Measurable (EuclideanSpace.sumEquivProd.symm :
      EuclideanSpace ℝ ιY × EuclideanSpace ℝ ιY → EuclideanSpace ℝ (ιY ⊕ ιY)))
    measurable_id
  rw [Measure.map_id] at hm
  rw [cgnsStepNoiseLaw, hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), ← hm,
    map_sumEquivProd_symm_prod_multivariateGaussian μ 0 hR hQY,
    map_sumEquivProd_symm_prod_multivariateGaussian _ 0 (posSemidef_fromBlocks_diag hR hQY) hQX]
  rfl

/-- Joint distribution of $(Y_1, X_1)$ on `EuclideanSpace ℝ (ιY ⊕ ιX)`, constructed as the
affine pushforward of independent Gaussian laws $Y_0 \sim \mathcal{N}(\mu, R)$, $W_Y \sim
\mathcal{N}(0, Q_Y)$, and $W_X \sim \mathcal{N}(0, Q_X)$ under $Y_1 = a_0 + a_1 Y_0 + W_Y$ and
$X_1 = A_0 + A_1 Y_0 + W_X$. -/
noncomputable def cgnsStepJointLaw (A₀ : EuclideanSpace ℝ ιX) (A₁ : Matrix ιX ιY ℝ)
    (Q_X : Matrix ιX ιX ℝ) (a₀ : EuclideanSpace ℝ ιY) (a₁ Q_Y : Matrix ιY ιY ℝ)
    (μ : EuclideanSpace ℝ ιY) (R : Matrix ιY ιY ℝ) :
    Measure (EuclideanSpace ℝ (ιY ⊕ ιX)) :=
  (((multivariateGaussian μ R).prod (multivariateGaussian 0 Q_Y)).prod
    (multivariateGaussian 0 Q_X)).map
    (fun q ↦ EuclideanSpace.sumEquivProd.symm
      (a₀ + a₁.toEuclideanLin q.1.1 + q.1.2, A₀ + A₁.toEuclideanLin q.1.1 + q.2))

/-- Definitional unfolding of `cgnsStepJointLaw`. -/
lemma cgnsStepJointLaw_def (A₀ : EuclideanSpace ℝ ιX) (A₁ : Matrix ιX ιY ℝ)
    (Q_X : Matrix ιX ιX ℝ) (a₀ : EuclideanSpace ℝ ιY) (a₁ Q_Y : Matrix ιY ιY ℝ)
    (μ : EuclideanSpace ℝ ιY) (R : Matrix ιY ιY ℝ) :
    cgnsStepJointLaw A₀ A₁ Q_X a₀ a₁ Q_Y μ R =
      (((multivariateGaussian μ R).prod (multivariateGaussian 0 Q_Y)).prod
        (multivariateGaussian 0 Q_X)).map
        (fun q ↦ EuclideanSpace.sumEquivProd.symm
          (a₀ + a₁.toEuclideanLin q.1.1 + q.1.2, A₀ + A₁.toEuclideanLin q.1.1 + q.2)) := by rfl

instance isProbabilityMeasure_cgnsStepJointLaw (A₀ : EuclideanSpace ℝ ιX) (A₁ : Matrix ιX ιY ℝ)
    (Q_X : Matrix ιX ιX ℝ) (a₀ : EuclideanSpace ℝ ιY) (a₁ Q_Y : Matrix ιY ιY ℝ)
    (μ : EuclideanSpace ℝ ιY) (R : Matrix ιY ιY ℝ) :
    IsProbabilityMeasure (cgnsStepJointLaw A₀ A₁ Q_X a₀ a₁ Q_Y μ R) := by
  rw [cgnsStepJointLaw]
  infer_instance

/-- `cgnsStepJointLaw` equals the multivariate Gaussian measure with `cgnsStepJointMean` and
`cgnsStepJointCov`. -/
theorem cgnsStepJointLaw_eq_multivariateGaussian (A₀ : EuclideanSpace ℝ ιX) (A₁ : Matrix ιX ιY ℝ)
    {Q_X : Matrix ιX ιX ℝ} (a₀ : EuclideanSpace ℝ ιY) (a₁ : Matrix ιY ιY ℝ)
    {Q_Y R : Matrix ιY ιY ℝ} (μ : EuclideanSpace ℝ ιY) (hR : R.PosSemidef)
    (hQY : Q_Y.PosSemidef) (hQX : Q_X.PosSemidef) :
    cgnsStepJointLaw A₀ A₁ Q_X a₀ a₁ Q_Y μ R =
      multivariateGaussian (cgnsStepJointMean A₀ A₁ a₀ a₁ μ)
        (cgnsStepJointCov A₁ Q_X a₁ Q_Y R) := by
  let L := cgnsStepTransitionMatrix A₁ a₁
  let c : EuclideanSpace ℝ (ιY ⊕ ιX) := EuclideanSpace.sumEquivProd.symm (a₀, A₀)
  have hmap : cgnsStepJointLaw A₀ A₁ Q_X a₀ a₁ Q_Y μ R =
      (cgnsStepNoiseLaw μ R Q_Y Q_X).map (fun z ↦ L.toEuclideanLin z + c) := by
    rw [cgnsStepJointLaw, cgnsStepNoiseLaw, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext q
    dsimp only [Function.comp_apply, L, cgnsStepTransitionMatrix, c]
    rw [fromBlocks_toEuclideanLin_sumEquivProd_symm, fromCols_toEuclideanLin_sumEquivProd_symm,
      fromCols_toEuclideanLin_sumEquivProd_symm, one_toEuclideanLin, one_toEuclideanLin,
      zero_toEuclideanLin, zero_toEuclideanLin, add_zero, add_zero, ← map_add]
    congr 1
    ext1 <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel
  rw [hmap, cgnsStepNoiseLaw_eq_multivariateGaussian μ hR hQY hQX,
    TauCeti.Probability.map_affine_multivariateGaussian _ (posSemidef_cgnsStepNoiseCov hR hQY hQX)]
  congr 1
  · dsimp only [L, cgnsStepTransitionMatrix, cgnsStepNoiseMean, cgnsStepJointMean, c]
    rw [fromBlocks_toEuclideanLin_sumEquivProd_symm, fromCols_toEuclideanLin_sumEquivProd_symm,
      fromCols_toEuclideanLin_sumEquivProd_symm, one_toEuclideanLin, one_toEuclideanLin,
      zero_toEuclideanLin, zero_toEuclideanLin, add_zero, add_zero, add_zero, ← map_add]
    congr 1
    ext1 <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel
  · exact cgnsStepTransitionMatrix_mul_cov_mul_transpose A₁ Q_X a₁ Q_Y R

private lemma condDistrib_of_hasLaw_cgnsStep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (A₀ : EuclideanSpace ℝ ιX) (A₁ : Matrix ιX ιY ℝ) {Q_X : Matrix ιX ιX ℝ}
    (a₀ : EuclideanSpace ℝ ιY) (a₁ : Matrix ιY ιY ℝ) {Q_Y : Matrix ιY ιY ℝ}
    (μ : EuclideanSpace ℝ ιY) {R : Matrix ιY ιY ℝ}
    (hR : R.PosSemidef) (hQX : Q_X.PosDef) (hQY : Q_Y.PosSemidef)
    (Z : Ω → EuclideanSpace ℝ (ιY ⊕ ιX))
    (hZ : HasLaw Z (cgnsStepJointLaw A₀ A₁ Q_X a₀ a₁ Q_Y μ R) P) :
    condDistrib (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1)
        (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2) P =ᵐ[
      P.map (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2)]
      fun x ↦ multivariateGaussian (cgnsStepFilterMean A₀ A₁ Q_X a₀ a₁ μ R x)
        (cgnsStepFilterCov A₁ Q_X a₁ Q_Y R) := by
  rw [cgnsStepJointLaw_eq_multivariateGaussian A₀ A₁ a₀ a₁ μ hR hQY hQX.posSemidef] at hZ
  have hS := posSemidef_cgnsStepJointCov A₁ a₁ hR hQY hQX.posSemidef
  have hcond := TauCeti.Probability.condDistrib_multivariateGaussian Z
    (cgnsStepJointMean A₀ A₁ a₀ a₁ μ) hZ hS
  have hSub₂₂ : (cgnsStepJointCov A₁ Q_X a₁ Q_Y R).submatrix Sum.inr Sum.inr =
      cgnsStepInnovCov A₁ Q_X R := rfl
  have hS₂₂ : ((cgnsStepJointCov A₁ Q_X a₁ Q_Y R).submatrix Sum.inr Sum.inr).PosDef := by
    rw [hSub₂₂]
    exact posDef_cgnsStepInnovCov A₁ hR hQX
  have hSub₁₁ : (cgnsStepJointCov A₁ Q_X a₁ Q_Y R).submatrix Sum.inl Sum.inl =
      a₁ * R * a₁ᵀ + Q_Y := rfl
  have hSub₁₂ : (cgnsStepJointCov A₁ Q_X a₁ Q_Y R).submatrix Sum.inl Sum.inr =
      a₁ * R * A₁ᵀ := rfl
  have hSub₂₁ : (cgnsStepJointCov A₁ Q_X a₁ Q_Y R).submatrix Sum.inr Sum.inl =
      A₁ * R * a₁ᵀ := rfl
  have hMean₁ : (EuclideanSpace.sumEquivProd (cgnsStepJointMean A₀ A₁ a₀ a₁ μ)).1 =
      a₀ + a₁.toEuclideanLin μ := by
    rw [cgnsStepJointMean, ContinuousLinearEquiv.apply_symm_apply]
  have hMean₂ : (EuclideanSpace.sumEquivProd (cgnsStepJointMean A₀ A₁ a₀ a₁ μ)).2 =
      A₀ + A₁.toEuclideanLin μ := by
    rw [cgnsStepJointMean, ContinuousLinearEquiv.apply_symm_apply]
  refine hcond.trans (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [EuclideanSpace.gaussianCondKernel_apply,
    EuclideanSpace.gaussianCondMean_of_posDef _ hS₂₂,
    Matrix.gaussianCondCov_of_posDef hS₂₂,
    hSub₁₁, hSub₁₂, hSub₂₁, hSub₂₂, hMean₁, hMean₂,
    ← cgnsStepFilterGain_def, ← cgnsStepFilterMean_def]
  simp only [← Matrix.mul_assoc, ← cgnsStepFilterCov_def]

/-- Exact one-step CGNS conditional Gaussian filter theorem: for $R \succeq 0$, $Q_X \succ 0$, and
$Q_Y \succeq 0$, the regular conditional distribution of $Y_1$ given $X_1$ under
`cgnsStepJointLaw` agrees almost everywhere with $\mathcal{N}(\mathrm{cgnsStepFilterMean}(x),
\mathrm{cgnsStepFilterCov})$. -/
theorem condDistrib_cgnsFilterStep
    (A₀ : EuclideanSpace ℝ ιX) (A₁ : Matrix ιX ιY ℝ) {Q_X : Matrix ιX ιX ℝ}
    (a₀ : EuclideanSpace ℝ ιY) (a₁ : Matrix ιY ιY ℝ) {Q_Y : Matrix ιY ιY ℝ}
    (μ : EuclideanSpace ℝ ιY) {R : Matrix ιY ιY ℝ}
    (hR : R.PosSemidef) (hQX : Q_X.PosDef) (hQY : Q_Y.PosSemidef) :
    condDistrib (fun z : EuclideanSpace ℝ (ιY ⊕ ιX) ↦ (EuclideanSpace.sumEquivProd z).1)
        (fun z : EuclideanSpace ℝ (ιY ⊕ ιX) ↦ (EuclideanSpace.sumEquivProd z).2)
        (cgnsStepJointLaw A₀ A₁ Q_X a₀ a₁ Q_Y μ R) =ᵐ[
      (cgnsStepJointLaw A₀ A₁ Q_X a₀ a₁ Q_Y μ R).map
        (fun z ↦ (EuclideanSpace.sumEquivProd z).2)]
      fun x ↦ multivariateGaussian (cgnsStepFilterMean A₀ A₁ Q_X a₀ a₁ μ R x)
        (cgnsStepFilterCov A₁ Q_X a₁ Q_Y R) :=
  condDistrib_of_hasLaw_cgnsStep A₀ A₁ a₀ a₁ μ hR hQX hQY id ⟨aemeasurable_id, Measure.map_id⟩

/-! ### Measurement Update ($Y_0 \mid X_1$) and Backward RTS Smoother ($Y_0 \mid Y_1$) -/

/-- Joint distribution of $(Y_0, X_1)$ on `EuclideanSpace ℝ (ιY ⊕ ιX)`, constructed as the
affine pushforward of independent $Y_0 \sim \mathcal{N}(\mu, R)$ and
$W_X \sim \mathcal{N}(0, Q_X)$ under $X_1 = A_0 + A_1 Y_0 + W_X$. -/
noncomputable def cgnsStepMeasJointLaw (A₀ : EuclideanSpace ℝ ιX) (A₁ : Matrix ιX ιY ℝ)
    (Q_X : Matrix ιX ιX ℝ) (μ : EuclideanSpace ℝ ιY) (R : Matrix ιY ιY ℝ) :
    Measure (EuclideanSpace ℝ (ιY ⊕ ιX)) :=
  ((multivariateGaussian μ R).prod (multivariateGaussian 0 Q_X)).map
    (fun q ↦ EuclideanSpace.sumEquivProd.symm (q.1, A₀ + A₁.toEuclideanLin q.1 + q.2))

/-- Definitional unfolding of `cgnsStepMeasJointLaw`. -/
lemma cgnsStepMeasJointLaw_def (A₀ : EuclideanSpace ℝ ιX) (A₁ : Matrix ιX ιY ℝ)
    (Q_X : Matrix ιX ιX ℝ) (μ : EuclideanSpace ℝ ιY) (R : Matrix ιY ιY ℝ) :
    cgnsStepMeasJointLaw A₀ A₁ Q_X μ R =
      ((multivariateGaussian μ R).prod (multivariateGaussian 0 Q_X)).map
        (fun q ↦ EuclideanSpace.sumEquivProd.symm (q.1, A₀ + A₁.toEuclideanLin q.1 + q.2)) := by rfl

instance isProbabilityMeasure_cgnsStepMeasJointLaw (A₀ : EuclideanSpace ℝ ιX)
    (A₁ : Matrix ιX ιY ℝ) (Q_X : Matrix ιX ιX ℝ) (μ : EuclideanSpace ℝ ιY)
    (R : Matrix ιY ιY ℝ) :
    IsProbabilityMeasure (cgnsStepMeasJointLaw A₀ A₁ Q_X μ R) := by
  rw [cgnsStepMeasJointLaw]
  infer_instance

/-- `cgnsStepMeasJointLaw` equals the marginal pushforward of the full three-noise product
$(Y_0, W_Y, W_X)$ under $(y_0, w_Y, w_X) \mapsto (y_0, A_0 + A_1 y_0 + w_X)$. -/
theorem cgnsStepMeasJointLaw_eq_map_triple (A₀ : EuclideanSpace ℝ ιX) (A₁ : Matrix ιX ιY ℝ)
    (Q_X : Matrix ιX ιX ℝ) (Q_Y : Matrix ιY ιY ℝ) (μ : EuclideanSpace ℝ ιY)
    (R : Matrix ιY ιY ℝ) :
    (((multivariateGaussian μ R).prod (multivariateGaussian 0 Q_Y)).prod
        (multivariateGaussian 0 Q_X)).map
        (fun q ↦ EuclideanSpace.sumEquivProd.symm (q.1.1, A₀ + A₁.toEuclideanLin q.1.1 + q.2)) =
      cgnsStepMeasJointLaw A₀ A₁ Q_X μ R := by
  have hcomp :
      (fun q : (EuclideanSpace ℝ ιY × EuclideanSpace ℝ ιY) × EuclideanSpace ℝ ιX ↦
        EuclideanSpace.sumEquivProd.symm (q.1.1, A₀ + A₁.toEuclideanLin q.1.1 + q.2)) =
        (fun q : EuclideanSpace ℝ ιY × EuclideanSpace ℝ ιX ↦
          EuclideanSpace.sumEquivProd.symm (q.1, A₀ + A₁.toEuclideanLin q.1 + q.2)) ∘
        Prod.map Prod.fst id := rfl
  have hm := Measure.map_prod_map
    ((multivariateGaussian μ R).prod (multivariateGaussian 0 Q_Y))
    (multivariateGaussian 0 Q_X) (measurable_fst : Measurable Prod.fst) measurable_id
  rw [Measure.map_fst_prod, measure_univ, one_smul, Measure.map_id] at hm
  rw [cgnsStepMeasJointLaw, hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), ← hm]

private lemma cgnsStepMeasJointLaw_eq_affineObs (A₀ : EuclideanSpace ℝ ιX) (A₁ : Matrix ιX ιY ℝ)
    (Q_X : Matrix ιX ιX ℝ) (μ : EuclideanSpace ℝ ιY) (R : Matrix ιY ιY ℝ) :
    cgnsStepMeasJointLaw A₀ A₁ Q_X μ R = affineObsJointLaw A₀ A₁ Q_X μ R := by
  rw [cgnsStepMeasJointLaw, affineObsJointLaw]

/-- Identification of `cgnsStepMeasJointLaw` as a multivariate Gaussian measure. -/
theorem cgnsStepMeasJointLaw_eq_multivariateGaussian (A₀ : EuclideanSpace ℝ ιX)
    (A₁ : Matrix ιX ιY ℝ) {Q_X : Matrix ιX ιX ℝ} (μ : EuclideanSpace ℝ ιY) {R : Matrix ιY ιY ℝ}
    (hR : R.PosSemidef) (hQX : Q_X.PosSemidef) :
    cgnsStepMeasJointLaw A₀ A₁ Q_X μ R =
      multivariateGaussian (cgnsStepMeasJointMean A₀ A₁ μ) (cgnsStepMeasJointCov A₁ Q_X R) := by
  rw [cgnsStepMeasJointLaw_eq_affineObs]
  exact affineObsJointLaw_eq_multivariateGaussian A₀ A₁ μ hR hQX

/-- Exact one-step CGNS measurement-update theorem: for $R \succeq 0$ and $Q_X \succ 0$, the
regular conditional distribution of $Y_0$ given $X_1$ under `cgnsStepMeasJointLaw` agrees
almost everywhere with $\mathcal{N}(\mathrm{cgnsStepMeasMean}(x), \mathrm{cgnsStepMeasCov})$. -/
theorem condDistrib_cgnsMeasStep
    (A₀ : EuclideanSpace ℝ ιX) (A₁ : Matrix ιX ιY ℝ) {Q_X : Matrix ιX ιX ℝ}
    (μ : EuclideanSpace ℝ ιY) {R : Matrix ιY ιY ℝ}
    (hR : R.PosSemidef) (hQX : Q_X.PosDef) :
    condDistrib (fun z : EuclideanSpace ℝ (ιY ⊕ ιX) ↦ (EuclideanSpace.sumEquivProd z).1)
        (fun z : EuclideanSpace ℝ (ιY ⊕ ιX) ↦ (EuclideanSpace.sumEquivProd z).2)
        (cgnsStepMeasJointLaw A₀ A₁ Q_X μ R) =ᵐ[
      (cgnsStepMeasJointLaw A₀ A₁ Q_X μ R).map
        (fun z ↦ (EuclideanSpace.sumEquivProd z).2)]
      fun x ↦ multivariateGaussian (cgnsStepMeasMean A₀ A₁ Q_X μ R x)
        (cgnsStepMeasCov A₁ Q_X R) := by
  have hLaw : HasLaw (id : EuclideanSpace ℝ (ιY ⊕ ιX) → EuclideanSpace ℝ (ιY ⊕ ιX))
      (affineObsJointLaw A₀ A₁ Q_X μ R) (cgnsStepMeasJointLaw A₀ A₁ Q_X μ R) :=
    ⟨aemeasurable_id, by rw [Measure.map_id, cgnsStepMeasJointLaw_eq_affineObs]⟩
  have hcond := condDistrib_of_hasLaw_affineObs A₀ A₁ μ hR hQX.posSemidef
    (by simpa only [cgnsStepInnovCov_def] using posDef_cgnsStepInnovCov A₁ hR hQX) id hLaw
  refine hcond.trans (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [cgnsStepMeasMean_def, cgnsStepMeasCov_eq_kalmanMeasUpdateCov]

/-- Joint distribution of $(Y_0, Y_1)$ on `EuclideanSpace ℝ (ιY ⊕ ιY)`, constructed as the
affine pushforward of independent $Y_0 \sim \mathcal{N}(\mu, R)$ and
$W_Y \sim \mathcal{N}(0, Q_Y)$ under $Y_1 = a_0 + a_1 Y_0 + W_Y$. -/
noncomputable def cgnsStepSmootherJointLaw (a₀ : EuclideanSpace ℝ ιY) (a₁ Q_Y : Matrix ιY ιY ℝ)
    (μ : EuclideanSpace ℝ ιY) (R : Matrix ιY ιY ℝ) :
    Measure (EuclideanSpace ℝ (ιY ⊕ ιY)) :=
  ((multivariateGaussian μ R).prod (multivariateGaussian 0 Q_Y)).map
    (fun q ↦ EuclideanSpace.sumEquivProd.symm (q.1, a₀ + a₁.toEuclideanLin q.1 + q.2))

/-- Definitional unfolding of `cgnsStepSmootherJointLaw`. -/
lemma cgnsStepSmootherJointLaw_def (a₀ : EuclideanSpace ℝ ιY) (a₁ Q_Y : Matrix ιY ιY ℝ)
    (μ : EuclideanSpace ℝ ιY) (R : Matrix ιY ιY ℝ) :
    cgnsStepSmootherJointLaw a₀ a₁ Q_Y μ R =
      ((multivariateGaussian μ R).prod (multivariateGaussian 0 Q_Y)).map
        (fun q ↦ EuclideanSpace.sumEquivProd.symm (q.1, a₀ + a₁.toEuclideanLin q.1 + q.2)) := by rfl

instance isProbabilityMeasure_cgnsStepSmootherJointLaw (a₀ : EuclideanSpace ℝ ιY)
    (a₁ Q_Y : Matrix ιY ιY ℝ) (μ : EuclideanSpace ℝ ιY) (R : Matrix ιY ιY ℝ) :
    IsProbabilityMeasure (cgnsStepSmootherJointLaw a₀ a₁ Q_Y μ R) := by
  rw [cgnsStepSmootherJointLaw]
  infer_instance

/-- Joint mean of $(Y_0, Y_1)$ in `EuclideanSpace ℝ (ιY ⊕ ιY)`. -/
noncomputable def cgnsStepSmootherJointMean (a₀ : EuclideanSpace ℝ ιY) (a₁ : Matrix ιY ιY ℝ)
    (μ : EuclideanSpace ℝ ιY) : EuclideanSpace ℝ (ιY ⊕ ιY) :=
  EuclideanSpace.sumEquivProd.symm (μ, a₀ + a₁.toEuclideanLin μ)

/-- Definitional unfolding of `cgnsStepSmootherJointMean`. -/
lemma cgnsStepSmootherJointMean_def (a₀ : EuclideanSpace ℝ ιY) (a₁ : Matrix ιY ιY ℝ)
    (μ : EuclideanSpace ℝ ιY) :
    cgnsStepSmootherJointMean a₀ a₁ μ =
      EuclideanSpace.sumEquivProd.symm (μ, a₀ + a₁.toEuclideanLin μ) := by rfl

/-- `cgnsStepSmootherJointLaw` equals the marginal pushforward of the full three-noise product
$(Y_0, W_Y, W_X)$ under $(y_0, w_Y, w_X) \mapsto (y_0, a_0 + a_1 y_0 + w_Y)$. -/
theorem cgnsStepSmootherJointLaw_eq_map_triple (a₀ : EuclideanSpace ℝ ιY)
    (a₁ Q_Y : Matrix ιY ιY ℝ) (Q_X : Matrix ιX ιX ℝ) (μ : EuclideanSpace ℝ ιY)
    (R : Matrix ιY ιY ℝ) :
    (((multivariateGaussian μ R).prod (multivariateGaussian 0 Q_Y)).prod
        (multivariateGaussian 0 Q_X)).map
        (fun q ↦ EuclideanSpace.sumEquivProd.symm (q.1.1, a₀ + a₁.toEuclideanLin q.1.1 + q.1.2)) =
      cgnsStepSmootherJointLaw a₀ a₁ Q_Y μ R := by
  have hcomp :
      (fun q : (EuclideanSpace ℝ ιY × EuclideanSpace ℝ ιY) × EuclideanSpace ℝ ιX ↦
        EuclideanSpace.sumEquivProd.symm (q.1.1, a₀ + a₁.toEuclideanLin q.1.1 + q.1.2)) =
        (fun q : EuclideanSpace ℝ ιY × EuclideanSpace ℝ ιY ↦
          EuclideanSpace.sumEquivProd.symm (q.1, a₀ + a₁.toEuclideanLin q.1 + q.2)) ∘
        Prod.fst := rfl
  rw [cgnsStepSmootherJointLaw, hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_fst_prod, measure_univ, one_smul]

private lemma cgnsStepSmootherJointLaw_eq_affineObs (a₀ : EuclideanSpace ℝ ιY)
    (a₁ Q_Y : Matrix ιY ιY ℝ) (μ : EuclideanSpace ℝ ιY) (R : Matrix ιY ιY ℝ) :
    cgnsStepSmootherJointLaw a₀ a₁ Q_Y μ R = affineObsJointLaw a₀ a₁ Q_Y μ R := by
  rw [cgnsStepSmootherJointLaw, affineObsJointLaw]

/-- Identification of `cgnsStepSmootherJointLaw` as a multivariate Gaussian measure. -/
theorem cgnsStepSmootherJointLaw_eq_multivariateGaussian (a₀ : EuclideanSpace ℝ ιY)
    (a₁ : Matrix ιY ιY ℝ) {Q_Y : Matrix ιY ιY ℝ} (μ : EuclideanSpace ℝ ιY) {R : Matrix ιY ιY ℝ}
    (hR : R.PosSemidef) (hQY : Q_Y.PosSemidef) :
    cgnsStepSmootherJointLaw a₀ a₁ Q_Y μ R =
      multivariateGaussian (cgnsStepSmootherJointMean a₀ a₁ μ)
        (cgnsStepSmootherJointCov a₁ Q_Y R) := by
  rw [cgnsStepSmootherJointLaw_eq_affineObs]
  exact affineObsJointLaw_eq_multivariateGaussian a₀ a₁ μ hR hQY

/-- Exact one-step backward RTS smoother theorem: for $R, Q_Y \succeq 0$ with
$a_1 R a_1^\top + Q_Y \succ 0$, the regular conditional distribution of $Y_0$ given $Y_1$ under
`cgnsStepSmootherJointLaw` agrees almost everywhere with
$\mathcal{N}(\mathrm{cgnsStepSmootherMean}(y), \mathrm{cgnsStepSmootherCov})$. -/
theorem condDistrib_cgnsSmootherStep
    (a₀ : EuclideanSpace ℝ ιY) (a₁ : Matrix ιY ιY ℝ) {Q_Y : Matrix ιY ιY ℝ}
    (μ : EuclideanSpace ℝ ιY) {R : Matrix ιY ιY ℝ}
    (hR : R.PosSemidef) (hQY : Q_Y.PosSemidef) (hP : (a₁ * R * a₁ᵀ + Q_Y).PosDef) :
    condDistrib (fun z : EuclideanSpace ℝ (ιY ⊕ ιY) ↦ (EuclideanSpace.sumEquivProd z).1)
        (fun z : EuclideanSpace ℝ (ιY ⊕ ιY) ↦ (EuclideanSpace.sumEquivProd z).2)
        (cgnsStepSmootherJointLaw a₀ a₁ Q_Y μ R) =ᵐ[
      (cgnsStepSmootherJointLaw a₀ a₁ Q_Y μ R).map
        (fun z ↦ (EuclideanSpace.sumEquivProd z).2)]
      fun y ↦ multivariateGaussian (cgnsStepSmootherMean a₀ a₁ Q_Y μ R y)
        (cgnsStepSmootherCov a₁ Q_Y R) := by
  have hLaw : HasLaw (id : EuclideanSpace ℝ (ιY ⊕ ιY) → EuclideanSpace ℝ (ιY ⊕ ιY))
      (affineObsJointLaw a₀ a₁ Q_Y μ R) (cgnsStepSmootherJointLaw a₀ a₁ Q_Y μ R) :=
    ⟨aemeasurable_id, by rw [Measure.map_id, cgnsStepSmootherJointLaw_eq_affineObs]⟩
  have hcond := condDistrib_of_hasLaw_affineObs a₀ a₁ μ hR hQY hP id hLaw
  refine hcond.trans (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [cgnsStepSmootherMean_eq_measMean, cgnsStepMeasMean_def,
    cgnsStepSmootherCov_eq_kalmanMeasUpdateCov]

/-! ### Independent-Noise Realization Theorems on Arbitrary Probability Spaces -/

section ArbitrarySpaceRealizations

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- On any probability space, independent Gaussian vectors $Y_0 \sim \mathcal{N}(\mu, R)$,
$W_Y \sim \mathcal{N}(0, Q_Y)$, and $W_X \sim \mathcal{N}(0, Q_X)$ induce the CGNS joint law
`cgnsStepJointLaw` for $(Y_1, X_1)$ where $Y_1 = a_0 + a_1 Y_0 + W_Y$ and
$X_1 = A_0 + A_1 Y_0 + W_X$. -/
theorem hasLaw_cgnsStep_of_indepFun
    (A₀ : EuclideanSpace ℝ ιX) (A₁ : Matrix ιX ιY ℝ) {Q_X : Matrix ιX ιX ℝ}
    (a₀ : EuclideanSpace ℝ ιY) (a₁ : Matrix ιY ιY ℝ) {Q_Y : Matrix ιY ιY ℝ}
    (μ : EuclideanSpace ℝ ιY) {R : Matrix ιY ιY ℝ}
    {Y₀ W_Y : Ω → EuclideanSpace ℝ ιY} {W_X : Ω → EuclideanSpace ℝ ιX}
    (hY₀ : HasLaw Y₀ (multivariateGaussian μ R) P)
    (hWY : HasLaw W_Y (multivariateGaussian 0 Q_Y) P)
    (hWX : HasLaw W_X (multivariateGaussian 0 Q_X) P)
    (hIndY : IndepFun Y₀ W_Y P) (hIndX : IndepFun (fun ω ↦ (Y₀ ω, W_Y ω)) W_X P) :
    HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm
      (a₀ + a₁.toEuclideanLin (Y₀ ω) + W_Y ω, A₀ + A₁.toEuclideanLin (Y₀ ω) + W_X ω))
      (cgnsStepJointLaw A₀ A₁ Q_X a₀ a₁ Q_Y μ R) P := by
  let : IsProbabilityMeasure P := hY₀.isProbabilityMeasure
  have hProd := hIndX.hasLaw_prod (hIndY.hasLaw_prod hY₀ hWY) hWX
  refine ⟨by fun_prop, ?_⟩
  rw [cgnsStepJointLaw, ← hProd.map_eq]
  exact (AEMeasurable.map_map_of_aemeasurable
    (by fun_prop : AEMeasurable (fun q : (EuclideanSpace ℝ ιY × EuclideanSpace ℝ ιY) ×
      EuclideanSpace ℝ ιX ↦ EuclideanSpace.sumEquivProd.symm
        (a₀ + a₁.toEuclideanLin q.1.1 + q.1.2, A₀ + A₁.toEuclideanLin q.1.1 + q.2)) _)
    hProd.aemeasurable).symm

/-- Exact one-step CGNS filter conditional distribution for independent Gaussian random variables
$(Y_0, W_Y, W_X)$ on an arbitrary probability space. -/
theorem condDistrib_cgnsFilterStep_of_indepFun [IsFiniteMeasure P]
    (A₀ : EuclideanSpace ℝ ιX) (A₁ : Matrix ιX ιY ℝ) {Q_X : Matrix ιX ιX ℝ}
    (a₀ : EuclideanSpace ℝ ιY) (a₁ : Matrix ιY ιY ℝ) {Q_Y : Matrix ιY ιY ℝ}
    (μ : EuclideanSpace ℝ ιY) {R : Matrix ιY ιY ℝ}
    {Y₀ W_Y : Ω → EuclideanSpace ℝ ιY} {W_X : Ω → EuclideanSpace ℝ ιX}
    (hR : R.PosSemidef) (hQX : Q_X.PosDef) (hQY : Q_Y.PosSemidef)
    (hY₀ : HasLaw Y₀ (multivariateGaussian μ R) P)
    (hWY : HasLaw W_Y (multivariateGaussian 0 Q_Y) P)
    (hWX : HasLaw W_X (multivariateGaussian 0 Q_X) P)
    (hIndY : IndepFun Y₀ W_Y P) (hIndX : IndepFun (fun ω ↦ (Y₀ ω, W_Y ω)) W_X P) :
    condDistrib (fun ω ↦ a₀ + a₁.toEuclideanLin (Y₀ ω) + W_Y ω)
        (fun ω ↦ A₀ + A₁.toEuclideanLin (Y₀ ω) + W_X ω) P =ᵐ[
      P.map (fun ω ↦ A₀ + A₁.toEuclideanLin (Y₀ ω) + W_X ω)]
      fun x ↦ multivariateGaussian (cgnsStepFilterMean A₀ A₁ Q_X a₀ a₁ μ R x)
        (cgnsStepFilterCov A₁ Q_X a₁ Q_Y R) := by
  let : IsProbabilityMeasure P := hY₀.isProbabilityMeasure
  have hcond := condDistrib_of_hasLaw_cgnsStep A₀ A₁ a₀ a₁ μ hR hQX hQY _
    (hasLaw_cgnsStep_of_indepFun A₀ A₁ a₀ a₁ μ hY₀ hWY hWX hIndY hIndX)
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using hcond

/-- Exact one-step CGNS measurement-update conditional distribution for independent
$(Y_0, W_X)$ on an arbitrary probability space. -/
theorem condDistrib_cgnsMeasStep_of_indepFun [IsFiniteMeasure P]
    (A₀ : EuclideanSpace ℝ ιX) (A₁ : Matrix ιX ιY ℝ) {Q_X : Matrix ιX ιX ℝ}
    (μ : EuclideanSpace ℝ ιY) {R : Matrix ιY ιY ℝ}
    {Y₀ : Ω → EuclideanSpace ℝ ιY} {W_X : Ω → EuclideanSpace ℝ ιX}
    (hR : R.PosSemidef) (hQX : Q_X.PosDef)
    (hY₀ : HasLaw Y₀ (multivariateGaussian μ R) P)
    (hWX : HasLaw W_X (multivariateGaussian 0 Q_X) P) (hInd : IndepFun Y₀ W_X P) :
    condDistrib Y₀ (fun ω ↦ A₀ + A₁.toEuclideanLin (Y₀ ω) + W_X ω) P =ᵐ[
      P.map (fun ω ↦ A₀ + A₁.toEuclideanLin (Y₀ ω) + W_X ω)]
      fun x ↦ multivariateGaussian (cgnsStepMeasMean A₀ A₁ Q_X μ R x)
        (cgnsStepMeasCov A₁ Q_X R) := by
  let : IsProbabilityMeasure P := hY₀.isProbabilityMeasure
  have hcond := condDistrib_of_hasLaw_affineObs A₀ A₁ μ hR hQX.posSemidef
    (by simpa only [cgnsStepInnovCov_def] using posDef_cgnsStepInnovCov A₁ hR hQX) _
    (hasLaw_affineObs_of_indepFun A₀ A₁ μ hY₀ hWX hInd)
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hcond
  refine hcond.trans (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [cgnsStepMeasMean_def, cgnsStepMeasCov_eq_kalmanMeasUpdateCov]

/-- Exact one-step backward RTS smoother conditional distribution for independent $(Y_0, W_Y)$ on
an arbitrary probability space whenever $a_1 R a_1^\top + Q_Y \succ 0$. -/
theorem condDistrib_cgnsSmootherStep_of_indepFun [IsFiniteMeasure P]
    (a₀ : EuclideanSpace ℝ ιY) (a₁ : Matrix ιY ιY ℝ) {Q_Y : Matrix ιY ιY ℝ}
    (μ : EuclideanSpace ℝ ιY) {R : Matrix ιY ιY ℝ}
    {Y₀ W_Y : Ω → EuclideanSpace ℝ ιY}
    (hR : R.PosSemidef) (hQY : Q_Y.PosSemidef) (hP : (a₁ * R * a₁ᵀ + Q_Y).PosDef)
    (hY₀ : HasLaw Y₀ (multivariateGaussian μ R) P)
    (hWY : HasLaw W_Y (multivariateGaussian 0 Q_Y) P) (hInd : IndepFun Y₀ W_Y P) :
    condDistrib Y₀ (fun ω ↦ a₀ + a₁.toEuclideanLin (Y₀ ω) + W_Y ω) P =ᵐ[
      P.map (fun ω ↦ a₀ + a₁.toEuclideanLin (Y₀ ω) + W_Y ω)]
      fun y ↦ multivariateGaussian (cgnsStepSmootherMean a₀ a₁ Q_Y μ R y)
        (cgnsStepSmootherCov a₁ Q_Y R) := by
  let : IsProbabilityMeasure P := hY₀.isProbabilityMeasure
  have hcond := condDistrib_of_hasLaw_affineObs a₀ a₁ μ hR hQY hP _
    (hasLaw_affineObs_of_indepFun a₀ a₁ μ hY₀ hWY hInd)
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hcond
  refine hcond.trans (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [cgnsStepSmootherMean_eq_measMean, cgnsStepMeasMean_def,
    cgnsStepSmootherCov_eq_kalmanMeasUpdateCov]

end ArbitrarySpaceRealizations

end CGNSJointLaws

end JointGaussianStepAndCondDistrib

section ConcreteWitness2D

private def witnessCoupledTwoByTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1

private lemma posDef_witnessCoupledTwoByTwo : witnessCoupledTwoByTwo.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [witnessCoupledTwoByTwo], fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h
    exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  have hquad : star x ⬝ᵥ witnessCoupledTwoByTwo *ᵥ x =
      x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two,
      witnessCoupledTwoByTwo, Matrix.of_apply, Fin.isValue]
    norm_num
    ring
  rw [hquad]
  rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
  · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1)]

private def witnessA1 : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 2

private def witnessa1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 2

private def witnessQX : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ (1 : ℝ)

private lemma posDef_witnessQX : witnessQX.PosDef := by
  have h : witnessQX = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [witnessQX]
  rw [h]
  exact Matrix.PosDef.one

private lemma posDef_witnessPredY1 :
    (witnessa1 * witnessCoupledTwoByTwo * witnessa1ᵀ + witnessCoupledTwoByTwo).PosDef := by
  have h1 := posDef_witnessCoupledTwoByTwo.posSemidef.mul_mul_conjTranspose_same witnessa1
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    posDef_witnessCoupledTwoByTwo.posSemidef_add h1

/-- Concrete nontrivial 2D CGNS witness with $\iota_X = \mathrm{Fin}\,1$ and
$\iota_Y = \mathrm{Fin}\,2$, non-diagonal coupled transition and observation matrices
`a₁, A₁`, non-diagonal positive-definite covariances `Q_Y, R`, strictly positive-definite
non-diagonal posterior filter covariance `(cgnsStepFilterCov A₁ Q_X a₁ Q_Y R)`, and exact
`condDistrib_cgnsFilterStep`, `condDistrib_cgnsMeasStep`, and `condDistrib_cgnsSmootherStep`
identities. -/
private theorem exists_cgnsFilterStep_witness_fin_two_one :
    ∃ (A₀ : EuclideanSpace ℝ (Fin 1)) (A₁ : Matrix (Fin 1) (Fin 2) ℝ)
      (Q_X : Matrix (Fin 1) (Fin 1) ℝ) (a₀ : EuclideanSpace ℝ (Fin 2))
      (a₁ Q_Y : Matrix (Fin 2) (Fin 2) ℝ) (μ : EuclideanSpace ℝ (Fin 2))
      (R : Matrix (Fin 2) (Fin 2) ℝ),
      a₁ 0 1 ≠ 0 ∧ A₁ 0 0 ≠ 0 ∧ A₁ 0 1 ≠ 0 ∧ Q_Y 0 1 ≠ 0 ∧ R 0 1 ≠ 0 ∧
      R.PosSemidef ∧ Q_X.PosDef ∧ Q_Y.PosDef ∧ (a₁ * R * a₁ᵀ + Q_Y).PosDef ∧
      (cgnsStepInnovCov A₁ Q_X R).PosDef ∧
      (cgnsStepFilterCov A₁ Q_X a₁ Q_Y R).PosDef ∧
      (cgnsStepFilterCov A₁ Q_X a₁ Q_Y R) 0 1 = 1 ∧
      (cgnsStepMeasCov A₁ Q_X R).PosDef ∧
      (cgnsStepSmootherCov a₁ Q_Y R).PosDef ∧
      (condDistrib (fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) ↦ (EuclideanSpace.sumEquivProd z).1)
          (fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) ↦ (EuclideanSpace.sumEquivProd z).2)
          (cgnsStepJointLaw A₀ A₁ Q_X a₀ a₁ Q_Y μ R) =ᵐ[
        (cgnsStepJointLaw A₀ A₁ Q_X a₀ a₁ Q_Y μ R).map
          (fun z ↦ (EuclideanSpace.sumEquivProd z).2)]
        fun x ↦ multivariateGaussian (cgnsStepFilterMean A₀ A₁ Q_X a₀ a₁ μ R x)
          (cgnsStepFilterCov A₁ Q_X a₁ Q_Y R)) ∧
      (condDistrib (fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) ↦ (EuclideanSpace.sumEquivProd z).1)
          (fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) ↦ (EuclideanSpace.sumEquivProd z).2)
          (cgnsStepMeasJointLaw A₀ A₁ Q_X μ R) =ᵐ[
        (cgnsStepMeasJointLaw A₀ A₁ Q_X μ R).map
          (fun z ↦ (EuclideanSpace.sumEquivProd z).2)]
        fun x ↦ multivariateGaussian (cgnsStepMeasMean A₀ A₁ Q_X μ R x)
          (cgnsStepMeasCov A₁ Q_X R)) ∧
      (condDistrib (fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ (EuclideanSpace.sumEquivProd z).1)
          (fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ (EuclideanSpace.sumEquivProd z).2)
          (cgnsStepSmootherJointLaw a₀ a₁ Q_Y μ R) =ᵐ[
        (cgnsStepSmootherJointLaw a₀ a₁ Q_Y μ R).map
          (fun z ↦ (EuclideanSpace.sumEquivProd z).2)]
        fun y ↦ multivariateGaussian (cgnsStepSmootherMean a₀ a₁ Q_Y μ R y)
          (cgnsStepSmootherCov a₁ Q_Y R)) := by
  let A₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![3]
  let a₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hR : witnessCoupledTwoByTwo.PosSemidef := posDef_witnessCoupledTwoByTwo.posSemidef
  have hQX : witnessQX.PosDef := posDef_witnessQX
  have hQY : witnessCoupledTwoByTwo.PosDef := posDef_witnessCoupledTwoByTwo
  have hInnov : cgnsStepInnovCov witnessA1 witnessQX witnessCoupledTwoByTwo =
      Matrix.of fun _ _ ↦ (15 : ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp only [cgnsStepInnovCov_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, witnessA1, witnessCoupledTwoByTwo, witnessQX, Matrix.of_apply,
      Fin.isValue]
    norm_num
  have hInnovInv : (cgnsStepInnovCov witnessA1 witnessQX witnessCoupledTwoByTwo)⁻¹ =
      Matrix.of fun _ _ ↦ (15 : ℝ)⁻¹ := by
    rw [hInnov]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply, Matrix.one_apply_eq]
    norm_num
  have hFiltCov01 :
      (cgnsStepFilterCov witnessA1 witnessQX witnessa1 witnessCoupledTwoByTwo
        witnessCoupledTwoByTwo) 0 1 = 1 := by
    rw [cgnsStepFilterCov_apply, cgnsStepFilterGain_def, hInnovInv]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_unique, Fin.sum_univ_two, witnessa1, witnessA1, witnessCoupledTwoByTwo,
      Matrix.of_apply, Fin.isValue]
    norm_num
  exact ⟨A₀, witnessA1, witnessQX, a₀, witnessa1, witnessCoupledTwoByTwo, μ,
    witnessCoupledTwoByTwo, by simp [witnessa1], by simp [witnessA1], by simp [witnessA1],
    by simp [witnessCoupledTwoByTwo], by simp [witnessCoupledTwoByTwo], hR, hQX, hQY,
    posDef_witnessPredY1, posDef_cgnsStepInnovCov witnessA1 hR hQX,
    posDef_cgnsStepFilterCov witnessA1 witnessa1 hR hQX hQY, hFiltCov01,
    posDef_cgnsStepMeasCov witnessA1 posDef_witnessCoupledTwoByTwo hQX,
    posDef_cgnsStepSmootherCov witnessa1 posDef_witnessCoupledTwoByTwo hQY,
    condDistrib_cgnsFilterStep A₀ witnessA1 a₀ witnessa1 μ hR hQX hQY.posSemidef,
    condDistrib_cgnsMeasStep A₀ witnessA1 μ hR hQX,
    condDistrib_cgnsSmootherStep a₀ witnessa1 μ hR hQY.posSemidef posDef_witnessPredY1⟩

end ConcreteWitness2D

end PaperLib.ProbabilityTheory
