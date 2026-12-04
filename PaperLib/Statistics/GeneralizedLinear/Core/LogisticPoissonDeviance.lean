module

public import PaperLib.Statistics.GeneralizedLinear.Core.CanonicalLinkFisher
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonical-Link GLM Deviance, Bregman Divergence, Logistic and Poisson Models

This module develops deviance geometry, Bregman divergence decompositions, smoothness and
local strong convexity, maximum likelihood existence criteria, and canonical model
specializations for exponential-dispersion generalized linear models.

## Main definitions

* `PaperLib.Statistics.GeneralizedLinear.CanonicalGLM.bregmanDiv`: the Bregman divergence
  $D_b(\eta_1, \eta_2) = b(\eta_1) - b(\eta_2) - b'(\eta_2)(\eta_1 - \eta_2)$ induced by the
  log-partition function.
* `PaperLib.Statistics.GeneralizedLinear.CanonicalGLM.unitDeviance`,
  `CanonicalGLM.glmDeviance`, `CanonicalGLM.scaledGlmDeviance`: unit deviance, total GLM
  deviance, and dispersion-scaled deviance.
* `PaperLib.Statistics.GeneralizedLinear.logisticCanonicalGLM`: the Bernoulli-logistic canonical
  GLM with $b(\eta) = \log(1 + e^\eta)$ and $\varphi = 1$.
* `PaperLib.Statistics.GeneralizedLinear.NoLinearSeparation`: the Albert--Anderson strict overlap
  (no linear separation) condition for binary response data.
* `PaperLib.Statistics.GeneralizedLinear.poissonCanonicalGLM`: the Poisson log-linear canonical
  GLM with $b(\eta) = e^\eta$ and $\varphi = 1$.

## Main results

* `PaperLib.Statistics.GeneralizedLinear.unitDeviance_eq_two_bregmanDiv`,
  `PaperLib.Statistics.GeneralizedLinear.glmDeviance_eq_two_bregmanSum`: exact identification
  of unit and total GLM deviances with twice the Bregman divergence (and nonnegativity).
* `PaperLib.Statistics.GeneralizedLinear.glmDeviance_pythagorean_nested`: exact Bregman
  three-point Pythagorean decomposition and monotonicity for nested linear models.
* `PaperLib.Statistics.GeneralizedLinear.gaussianCanonicalGLM_unitDeviance`,
  `PaperLib.Statistics.GeneralizedLinear.gaussianCanonicalGLM_glmDeviance`: residual
  sum-of-squares specialization for the Gaussian canonical GLM.
* `PaperLib.Statistics.GeneralizedLinear.logisticGLM_smooth_stronglyConvex_bounded`: global
  Lipschitz gradient smoothness, quadratic upper bound, and local strong convexity on
  bounded linear-predictor regions for logistic regression.
* `PaperLib.Statistics.GeneralizedLinear.logisticMLE_exists_iff_noSeparation_criterion`:
  necessary and sufficient overlap condition for existence of the logistic regression MLE.
* `PaperLib.Statistics.GeneralizedLinear.poissonGLM_sum_mean_eq_sum_response`: exact conservation
  of fitted mean sums under an intercept column for Poisson log-linear MLEs.

## References

* P. McCullagh and J. A. Nelder, *Generalized Linear Models*, 2nd ed., Chapman & Hall, 1989,
  doi:10.1007/978-1-4899-3242-6.
* A. Albert and J. A. Anderson, *On the Existence of Maximum Likelihood Estimates in Logistic
  Regression Models*, Biometrika (1984), doi:10.1093/biomet/71.1.1.
* A. Agresti, *Categorical Data Analysis*, Wiley, 2002, doi:10.1002/0471249688.

All proofs use only standard Lean axioms.
-/

public section

namespace PaperLib.Statistics.GeneralizedLinear

open Matrix
open scoped InnerProductSpace

/-! ### Bregman divergence, unit deviance, and Pythagorean decomposition -/

namespace CanonicalGLM

/-- The Bregman divergence induced by the convex log-partition function $b$:
$D_b(\eta_1, \eta_2) = b(\eta_1) - b(\eta_2) - \mu(\eta_2)(\eta_1 - \eta_2)$. -/
noncomputable def bregmanDiv (m : CanonicalGLM) (η₁ η₂ : ℝ) : ℝ :=
  m.logPartition η₁ - m.logPartition η₂ - m.meanFn η₂ * (η₁ - η₂)

/-- Defining equation for `CanonicalGLM.bregmanDiv`. -/
theorem bregmanDiv_def (m : CanonicalGLM) (η₁ η₂ : ℝ) :
    m.bregmanDiv η₁ η₂ = m.logPartition η₁ - m.logPartition η₂ - m.meanFn η₂ * (η₁ - η₂) := by
  rfl

/-- The Bregman divergence vanishes on the diagonal. -/
@[simp]
theorem bregmanDiv_self (m : CanonicalGLM) (η : ℝ) :
    m.bregmanDiv η η = 0 := by
  rw [bregmanDiv_def]
  ring

/-- The unit deviance $d(y; \tilde{\theta}, \eta) =
2\bigl(y(\tilde{\theta} - \eta) - (b(\tilde{\theta}) - b(\eta))\bigr)$. -/
def unitDeviance (m : CanonicalGLM) (y θTilde η : ℝ) : ℝ :=
  2 * (y * (θTilde - η) - (m.logPartition θTilde - m.logPartition η))

/-- Defining equation for `CanonicalGLM.unitDeviance`. -/
theorem unitDeviance_def (m : CanonicalGLM) (y θTilde η : ℝ) :
    m.unitDeviance y θTilde η =
      2 * (y * (θTilde - η) - (m.logPartition θTilde - m.logPartition η)) := by
  rfl

/-- The unit deviance vanishes when $\eta = \tilde{\theta}$. -/
@[simp]
theorem unitDeviance_self (m : CanonicalGLM) (y η : ℝ) :
    m.unitDeviance y η η = 0 := by
  rw [unitDeviance_def]
  ring

/-- The unscaled canonical-link GLM deviance
$D(y, \tilde{\theta}, \beta) = \sum_i d(y_i; \tilde{\theta}_i, (X\beta)_i)$. -/
def glmDeviance {ι κ : Type*} [Fintype ι] [Fintype κ] (m : CanonicalGLM)
    (X : Matrix ι κ ℝ) (y θTilde : ι → ℝ) (β : κ → ℝ) : ℝ :=
  ∑ i : ι, m.unitDeviance (y i) (θTilde i) ((X *ᵥ β) i)

/-- Defining equation for `CanonicalGLM.glmDeviance`. -/
theorem glmDeviance_def {ι κ : Type*} [Fintype ι] [Fintype κ] (m : CanonicalGLM)
    (X : Matrix ι κ ℝ) (y θTilde : ι → ℝ) (β : κ → ℝ) :
    m.glmDeviance X y θTilde β = ∑ i : ι, m.unitDeviance (y i) (θTilde i) ((X *ᵥ β) i) := by
  rfl

/-- The dispersion-scaled canonical-link GLM deviance $\varphi^{-1} D(y, \tilde{\theta}, \beta)$. -/
noncomputable def scaledGlmDeviance {ι κ : Type*} [Fintype ι] [Fintype κ] (m : CanonicalGLM)
    (X : Matrix ι κ ℝ) (y θTilde : ι → ℝ) (β : κ → ℝ) : ℝ :=
  m.dispersion⁻¹ * m.glmDeviance X y θTilde β

/-- Defining equation for `CanonicalGLM.scaledGlmDeviance`. -/
theorem scaledGlmDeviance_def {ι κ : Type*} [Fintype ι] [Fintype κ] (m : CanonicalGLM)
    (X : Matrix ι κ ℝ) (y θTilde : ι → ℝ) (β : κ → ℝ) :
    m.scaledGlmDeviance X y θTilde β = m.dispersion⁻¹ * m.glmDeviance X y θTilde β := by
  rfl

end CanonicalGLM

/-- Nonnegativity of the log-partition Bregman divergence by convexity of $b$. -/
theorem bregmanDiv_nonneg (m : CanonicalGLM) (η₁ η₂ : ℝ) :
    0 ≤ m.bregmanDiv η₁ η₂ := by
  rcases lt_trichotomy η₁ η₂ with hlt | rfl | hgt
  · have hsl := (convexOn_logPartition m).slope_le_of_hasDerivAt (Set.mem_univ η₁)
      (Set.mem_univ η₂) hlt (hasDerivAt_logPartition m η₂)
    rw [slope_def_field] at hsl
    have hpos : 0 < η₂ - η₁ := sub_pos.mpr hlt
    have hmul := (div_le_iff₀ hpos).mp hsl
    rw [CanonicalGLM.bregmanDiv_def]
    linarith
  · simp
  · have hsl := (convexOn_logPartition m).le_slope_of_hasDerivAt (Set.mem_univ η₂)
      (Set.mem_univ η₁) hgt (hasDerivAt_logPartition m η₂)
    rw [slope_def_field] at hsl
    have hpos : 0 < η₁ - η₂ := sub_pos.mpr hgt
    have hmul := (le_div_iff₀ hpos).mp hsl
    rw [CanonicalGLM.bregmanDiv_def]
    linarith

/-- Exact Bregman three-point identity:
$D_b(\eta_1, \eta_3) = D_b(\eta_1, \eta_2) + D_b(\eta_2, \eta_3) +
(\mu(\eta_2) - \mu(\eta_3))(\eta_1 - \eta_2)$. -/
theorem bregmanDiv_three_point (m : CanonicalGLM) (η₁ η₂ η₃ : ℝ) :
    m.bregmanDiv η₁ η₃ =
      m.bregmanDiv η₁ η₂ + m.bregmanDiv η₂ η₃ +
        (m.meanFn η₂ - m.meanFn η₃) * (η₁ - η₂) := by
  rw [CanonicalGLM.bregmanDiv_def, CanonicalGLM.bregmanDiv_def, CanonicalGLM.bregmanDiv_def]
  ring

/-- When $\mu(\tilde{\theta}) = y$, the unit deviance equals twice the Bregman divergence
$2 D_b(\eta, \tilde{\theta})$. -/
theorem unitDeviance_eq_two_bregmanDiv (m : CanonicalGLM) {y θTilde : ℝ}
    (hθ : m.meanFn θTilde = y) (η : ℝ) :
    m.unitDeviance y θTilde η = 2 * m.bregmanDiv η θTilde := by
  rw [CanonicalGLM.unitDeviance_def, CanonicalGLM.bregmanDiv_def, hθ]
  ring

/-- Nonnegativity of the unit deviance whenever $\mu(\tilde{\theta}) = y$. -/
theorem unitDeviance_nonneg (m : CanonicalGLM) {y θTilde : ℝ}
    (hθ : m.meanFn θTilde = y) (η : ℝ) :
    0 ≤ m.unitDeviance y θTilde η := by
  rw [unitDeviance_eq_two_bregmanDiv m hθ]
  exact mul_nonneg (by norm_num) (bregmanDiv_nonneg m η θTilde)

/-- Headline deviance-Bregman identity: when $\mu(\tilde{\theta}_i) = y_i$ for all $i$,
the GLM deviance equals $2 \sum_i D_b((X\beta)_i, \tilde{\theta}_i)$ and is nonnegative. -/
theorem glmDeviance_eq_two_bregmanSum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y θTilde : ι → ℝ)
    (hθ : ∀ i : ι, m.meanFn (θTilde i) = y i) (β : κ → ℝ) :
    m.glmDeviance X y θTilde β =
      2 * ∑ i : ι, m.bregmanDiv ((X *ᵥ β) i) (θTilde i) := by
  rw [CanonicalGLM.glmDeviance_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact unitDeviance_eq_two_bregmanDiv m (hθ i) ((X *ᵥ β) i)

/-- Nonnegativity of the GLM deviance whenever $\mu(\tilde{\theta}_i) = y_i$ for all $i$. -/
theorem glmDeviance_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y θTilde : ι → ℝ)
    (hθ : ∀ i : ι, m.meanFn (θTilde i) = y i) (β : κ → ℝ) :
    0 ≤ m.glmDeviance X y θTilde β := by
  rw [glmDeviance_eq_two_bregmanSum m X y θTilde hθ β]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ bregmanDiv_nonneg m _ _)

/-- Nonnegativity of the dispersion-scaled GLM deviance whenever $\mu(\tilde{\theta}_i) = y_i$. -/
theorem scaledGlmDeviance_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y θTilde : ι → ℝ)
    (hθ : ∀ i : ι, m.meanFn (θTilde i) = y i) (β : κ → ℝ) :
    0 ≤ m.scaledGlmDeviance X y θTilde β := by
  rw [CanonicalGLM.scaledGlmDeviance_def]
  exact mul_nonneg m.inv_dispersion_pos.le (glmDeviance_nonneg m X y θTilde hθ β)

/-- Exact GLM deviance Pythagorean decomposition and monotonicity for nested linear models
$X_0 = X A$: if $\hat{\beta}$ solves the full-model normal equations
$X^{\top}\mu(X\hat{\beta}) = X^{\top} y$ and $\hat{\beta}_0$ solves the submodel normal
equations $X_0^{\top}\mu(X_0\hat{\beta}_0) = X_0^{\top} y$, then
$D(y, \tilde{\theta}, A\hat{\beta}_0) = D(y, \tilde{\theta}, \hat{\beta}) +
D(\mu(X\hat{\beta}), X\hat{\beta}, A\hat{\beta}_0)$ and
$D(y, \tilde{\theta}, \hat{\beta}) \le D(y, \tilde{\theta}, A\hat{\beta}_0)$. -/
theorem glmDeviance_pythagorean_nested {ι κ κ₀ : Type*} [Fintype ι] [Fintype κ] [Fintype κ₀]
    (m : CanonicalGLM) (X : Matrix ι κ ℝ) (A : Matrix κ κ₀ ℝ) (y θTilde : ι → ℝ)
    (βHat : κ → ℝ) (βHat₀ : κ₀ → ℝ)
    (hβHat : Xᵀ *ᵥ m.meanVec (X *ᵥ βHat) = Xᵀ *ᵥ y)
    (_hβHat₀ : (X * A)ᵀ *ᵥ m.meanVec ((X * A) *ᵥ βHat₀) = (X * A)ᵀ *ᵥ y) :
    m.glmDeviance X y θTilde (A *ᵥ βHat₀) =
      m.glmDeviance X y θTilde βHat +
        m.glmDeviance X (m.meanVec (X *ᵥ βHat)) (X *ᵥ βHat) (A *ᵥ βHat₀) ∧
      m.glmDeviance X y θTilde βHat ≤ m.glmDeviance X y θTilde (A *ᵥ βHat₀) := by
  set d : κ → ℝ := βHat - A *ᵥ βHat₀
  have horth : (y - m.meanVec (X *ᵥ βHat)) ⬝ᵥ (X *ᵥ d) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_sub, hβHat, sub_self, zero_dotProduct]
  have hpyth :
      m.glmDeviance X y θTilde (A *ᵥ βHat₀) =
        m.glmDeviance X y θTilde βHat +
          m.glmDeviance X (m.meanVec (X *ᵥ βHat)) (X *ᵥ βHat) (A *ᵥ βHat₀) := by
    rw [CanonicalGLM.glmDeviance_def, CanonicalGLM.glmDeviance_def,
      CanonicalGLM.glmDeviance_def, ← Finset.sum_add_distrib]
    have hdiff :
        ∑ i : ι, m.unitDeviance (y i) (θTilde i) ((X *ᵥ (A *ᵥ βHat₀)) i) =
          ∑ i : ι, (m.unitDeviance (y i) (θTilde i) ((X *ᵥ βHat) i) +
            m.unitDeviance (m.meanVec (X *ᵥ βHat) i) ((X *ᵥ βHat) i) ((X *ᵥ (A *ᵥ βHat₀)) i)) +
          2 * ((y - m.meanVec (X *ᵥ βHat)) ⬝ᵥ (X *ᵥ d)) := by
      rw [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hXd : (X *ᵥ βHat) i - (X *ᵥ (A *ᵥ βHat₀)) i = (X *ᵥ d) i := by
        simp [d, Matrix.mulVec_sub]
      simp only [CanonicalGLM.unitDeviance_def, CanonicalGLM.meanVec_apply, Pi.sub_apply] at hXd ⊢
      rw [← hXd]
      ring
    rw [hdiff, horth, mul_zero, add_zero]
  have hnonneg :
      0 ≤ m.glmDeviance X (m.meanVec (X *ᵥ βHat)) (X *ᵥ βHat) (A *ᵥ βHat₀) :=
    glmDeviance_nonneg m X (m.meanVec (X *ᵥ βHat)) (X *ᵥ βHat) (fun _ ↦ rfl) (A *ᵥ βHat₀)
  exact ⟨hpyth, by linarith⟩

/-! ### Gaussian deviance specialization -/

private theorem gaussianCanonicalGLM_logPartition_sub (a b : ℝ) :
    gaussianCanonicalGLM.logPartition a - gaussianCanonicalGLM.logPartition b =
      a ^ 2 / 2 - b ^ 2 / 2 := by
  let f : ℝ → ℝ := fun x ↦ gaussianCanonicalGLM.logPartition x - x ^ 2 / 2
  have hd : ∀ x : ℝ, HasDerivAt f 0 x := by
    intro x
    have h1 := hasDerivAt_logPartition gaussianCanonicalGLM x
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      simpa using (hasDerivAt_pow 2 x).div_const 2
    have hsub : HasDerivAt f (gaussianCanonicalGLM.meanFn x - x) x := h1.sub h2
    rw [gaussianCanonicalGLM_meanFn, sub_self] at hsub
    exact hsub
  have hconst : f a = f b :=
    is_const_of_deriv_eq_zero (fun x ↦ (hd x).differentiableAt) (fun x ↦ (hd x).deriv) a b
  dsimp [f] at hconst
  linarith

/-- For the Gaussian canonical GLM, the unit deviance $d(y; y, \eta)$ equals $(y - \eta)^2$. -/
theorem gaussianCanonicalGLM_unitDeviance (y η : ℝ) :
    gaussianCanonicalGLM.unitDeviance y y η = (y - η) ^ 2 := by
  rw [CanonicalGLM.unitDeviance_def, gaussianCanonicalGLM_logPartition_sub]
  ring

/-- For the Gaussian canonical GLM, the total deviance equals the residual sum of squares
$\sum_i (y_i - (X\beta)_i)^2$. -/
theorem gaussianCanonicalGLM_glmDeviance {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    gaussianCanonicalGLM.glmDeviance X y y β = ∑ i : ι, (y i - (X *ᵥ β) i) ^ 2 := by
  rw [CanonicalGLM.glmDeviance_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact gaussianCanonicalGLM_unitDeviance (y i) ((X *ᵥ β) i)

/-! ### Bernoulli-logistic canonical GLM -/

private theorem hasDerivAt_logistic_logPartition (η : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.log (1 + Real.exp x))
      (Real.exp η / (1 + Real.exp η)) η := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp x) (Real.exp η) η := by
    simpa using (Real.hasDerivAt_exp η).const_add 1
  exact h1.log (by positivity)

private theorem hasDerivAt_logistic_mean (η : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp x / (1 + Real.exp x))
      (Real.exp η / (1 + Real.exp η) ^ 2) η := by
  have h1 : HasDerivAt Real.exp (Real.exp η) η := Real.hasDerivAt_exp η
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp x) (Real.exp η) η := by
    simpa using h1.const_add 1
  have hdiv := h1.div h2 (by positivity : 1 + Real.exp η ≠ 0)
  convert hdiv using 1
  ring

/-- The Bernoulli-logistic canonical-link GLM with $b(\eta) = \log(1 + e^\eta)$ and unit
dispersion $\varphi = 1$. -/
noncomputable def logisticCanonicalGLM : CanonicalGLM where
  logPartition := fun η ↦ Real.log (1 + Real.exp η)
  dispersion := 1
  dispersion_pos := zero_lt_one
  contDiff_logPartition :=
    (contDiff_const.add Real.contDiff_exp).log fun η ↦ by positivity
  secondDeriv_nonneg := by
    intro η
    have h1 : deriv (fun x : ℝ ↦ Real.log (1 + Real.exp x)) =
        fun x : ℝ ↦ Real.exp x / (1 + Real.exp x) :=
      funext fun x ↦ (hasDerivAt_logistic_logPartition x).deriv
    rw [h1, (hasDerivAt_logistic_mean η).deriv]
    positivity

/-- The log-partition function of `logisticCanonicalGLM` is $\log(1 + e^\eta)$. -/
@[simp]
theorem logisticCanonicalGLM_logPartition (η : ℝ) :
    logisticCanonicalGLM.logPartition η = Real.log (1 + Real.exp η) := by
  rfl

/-- The dispersion parameter of `logisticCanonicalGLM` is $1$. -/
@[simp]
theorem logisticCanonicalGLM_dispersion :
    logisticCanonicalGLM.dispersion = 1 := by
  rfl

/-- The mean function of `logisticCanonicalGLM` is the logistic sigmoid
$e^\eta / (1 + e^\eta)$. -/
@[simp]
theorem logisticCanonicalGLM_meanFn (η : ℝ) :
    logisticCanonicalGLM.meanFn η = Real.exp η / (1 + Real.exp η) := by
  have hlog : logisticCanonicalGLM.logPartition = fun x : ℝ ↦ Real.log (1 + Real.exp x) :=
    funext logisticCanonicalGLM_logPartition
  rw [CanonicalGLM.meanFn_def, hlog]
  exact (hasDerivAt_logistic_logPartition η).deriv

/-- The variance function of `logisticCanonicalGLM` is $e^\eta / (1 + e^\eta)^2$. -/
@[simp]
theorem logisticCanonicalGLM_varFn (η : ℝ) :
    logisticCanonicalGLM.varFn η = Real.exp η / (1 + Real.exp η) ^ 2 := by
  rw [CanonicalGLM.varFn_def]
  have h1 : deriv logisticCanonicalGLM.logPartition =
      fun x : ℝ ↦ Real.exp x / (1 + Real.exp x) :=
    funext logisticCanonicalGLM_meanFn
  rw [h1]
  exact (hasDerivAt_logistic_mean η).deriv

/-- The logistic mean function is strictly positive everywhere. -/
theorem logisticCanonicalGLM_meanFn_pos (η : ℝ) :
    0 < logisticCanonicalGLM.meanFn η := by
  rw [logisticCanonicalGLM_meanFn]
  positivity

/-- The logistic mean function is strictly less than $1$ everywhere. -/
theorem logisticCanonicalGLM_meanFn_lt_one (η : ℝ) :
    logisticCanonicalGLM.meanFn η < 1 := by
  rw [logisticCanonicalGLM_meanFn, div_lt_one (by positivity)]
  linarith

/-- The logistic variance function is strictly positive everywhere. -/
theorem logisticCanonicalGLM_varFn_pos (η : ℝ) :
    0 < logisticCanonicalGLM.varFn η := by
  rw [logisticCanonicalGLM_varFn]
  positivity

/-- Global upper bound $V(\eta) \le 1/4$ on the logistic variance function. -/
theorem logisticCanonicalGLM_varFn_le_quarter (η : ℝ) :
    logisticCanonicalGLM.varFn η ≤ 1 / 4 := by
  rw [logisticCanonicalGLM_varFn, div_le_div_iff₀ (by positivity) (by norm_num)]
  have hsq : 0 ≤ (1 - Real.exp η) ^ 2 := sq_nonneg _
  linarith

/-- Uniform positive lower bound on the logistic variance function on $[-R, R]$:
$e^{-R} / (1 + e^{-R})^2 \le V(\eta)$ whenever $|\eta| \le R$. -/
theorem logisticCanonicalGLM_varFn_ge_of_abs_le {R η : ℝ} (hR : 0 ≤ R) (hη : |η| ≤ R) :
    Real.exp (-R) / (1 + Real.exp (-R)) ^ 2 ≤ logisticCanonicalGLM.varFn η := by
  rw [logisticCanonicalGLM_varFn]
  have hsym : Real.exp (-|η|) / (1 + Real.exp (-|η|)) ^ 2 =
      Real.exp η / (1 + Real.exp η) ^ 2 := by
    rcases le_total 0 η with h0 | h0
    · rw [abs_of_nonneg h0, Real.exp_neg]
      field_simp [Real.exp_ne_zero η]
      ring
    · rw [abs_of_nonpos h0, neg_neg]
  rw [← hsym]
  set u : ℝ := Real.exp (-|η|)
  set v : ℝ := Real.exp (-R)
  have hu_pos : 0 < u := Real.exp_pos _
  have _hv_pos : 0 < v := Real.exp_pos _
  have hvu : v ≤ u := Real.exp_le_exp.mpr (neg_le_neg hη)
  have hu_le_one : u ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg η))
  have _hv_le_one : v ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hR)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have huv : u * v ≤ 1 := by nlinarith
  have hprod : 0 ≤ (u - v) * (1 - u * v) :=
    mul_nonneg (sub_nonneg.mpr hvu) (sub_nonneg.mpr huv)
  linarith

/-- Bernoulli Kullback--Leibler unit deviance formula for $y \in (0, 1)$:
$d(y; \log(y/(1-y)), \eta) =
  2\bigl(y \log(y / p(\eta)) + (1 - y) \log((1 - y) / (1 - p(\eta)))\bigr)$. -/
theorem logisticCanonicalGLM_unitDeviance_eq_kl {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (η : ℝ) :
    logisticCanonicalGLM.unitDeviance y (Real.log (y / (1 - y))) η =
      2 * (y * Real.log (y / logisticCanonicalGLM.meanFn η) +
        (1 - y) * Real.log ((1 - y) / (1 - logisticCanonicalGLM.meanFn η))) := by
  have hy1' : 0 < 1 - y := sub_pos.mpr hy1
  have hp0 : 0 < logisticCanonicalGLM.meanFn η := logisticCanonicalGLM_meanFn_pos η
  have hp1 : 0 < 1 - logisticCanonicalGLM.meanFn η :=
    sub_pos.mpr (logisticCanonicalGLM_meanFn_lt_one η)
  have h1e_ne : 1 + Real.exp η ≠ 0 := by positivity
  have hexp_θ : 1 + Real.exp (Real.log (y / (1 - y))) = (1 - y)⁻¹ := by
    rw [Real.exp_log (div_pos hy0 hy1')]
    field_simp [hy1'.ne']
    ring
  have h1mp : 1 - logisticCanonicalGLM.meanFn η = (1 + Real.exp η)⁻¹ := by
    rw [logisticCanonicalGLM_meanFn]
    field_simp [h1e_ne]
    ring
  have hp_div : logisticCanonicalGLM.meanFn η / (1 - logisticCanonicalGLM.meanFn η) =
      Real.exp η := by
    rw [h1mp, logisticCanonicalGLM_meanFn]
    field_simp [h1e_ne]
  have hη : η = Real.log (logisticCanonicalGLM.meanFn η) -
      Real.log (1 - logisticCanonicalGLM.meanFn η) := by
    rw [← Real.log_div hp0.ne' hp1.ne', hp_div, Real.log_exp]
  have hlog1p : Real.log (1 + Real.exp η) = -Real.log (1 - logisticCanonicalGLM.meanFn η) := by
    rw [h1mp, Real.log_inv, neg_neg]
  have hsub : Real.log (y / (1 - y)) - η =
      Real.log (y / logisticCanonicalGLM.meanFn η) -
        Real.log ((1 - y) / (1 - logisticCanonicalGLM.meanFn η)) := by
    rw [Real.log_div hy0.ne' hy1'.ne', Real.log_div hy0.ne' hp0.ne',
      Real.log_div hy1'.ne' hp1.ne']
    linarith [hη]
  rw [CanonicalGLM.unitDeviance_def, logisticCanonicalGLM_logPartition,
    logisticCanonicalGLM_logPartition, hexp_θ, Real.log_inv, hlog1p, hsub,
    Real.log_div hy1'.ne' hp1.ne']
  ring

/-! ### Smoothness and local strong convexity of the logistic negative log-likelihood -/

private noncomputable def designCLM {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι :=
  (Matrix.toEuclideanLin X).toContinuousLinearMap

private theorem designCLM_apply {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (v : EuclideanSpace ℝ κ) :
    designCLM X v = WithLp.toLp 2 (X *ᵥ v.ofLp) := by
  exact Matrix.toLpLin_apply 2 2 X v

private theorem norm_designCLM_adjoint {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) :
    ‖(designCLM X).adjoint‖ = ‖designCLM X‖ :=
  ContinuousLinearMap.adjoint.norm_map (designCLM X)

private theorem gradient_logistic_sub_norm {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (β₁ β₂ : EuclideanSpace ℝ κ) :
    ‖gradient (fun w : EuclideanSpace ℝ κ ↦ logisticCanonicalGLM.negLogLik X y w.ofLp) β₁ -
        gradient (fun w : EuclideanSpace ℝ κ ↦ logisticCanonicalGLM.negLogLik X y w.ofLp) β₂‖ ≤
      (1 / 4) * ‖(Matrix.toEuclideanLin X).toContinuousLinearMap‖ ^ 2 * ‖β₁ - β₂‖ := by
  rw [gradient_negLogLik, gradient_negLogLik]
  set w : ι → ℝ :=
    logisticCanonicalGLM.meanVec (X *ᵥ β₁.ofLp) - logisticCanonicalGLM.meanVec (X *ᵥ β₂.ofLp)
  have hadj :
      WithLp.toLp 2 (Xᵀ *ᵥ (logisticCanonicalGLM.meanVec (X *ᵥ β₁.ofLp) - y)) -
        WithLp.toLp 2 (Xᵀ *ᵥ (logisticCanonicalGLM.meanVec (X *ᵥ β₂.ofLp) - y)) =
        (designCLM X).adjoint (WithLp.toLp 2 w) := by
    apply ext_inner_left ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_right, designCLM_apply,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    have hsub :
        (WithLp.toLp 2 (Xᵀ *ᵥ (logisticCanonicalGLM.meanVec (X *ᵥ β₁.ofLp) - y)) -
          WithLp.toLp 2 (Xᵀ *ᵥ (logisticCanonicalGLM.meanVec (X *ᵥ β₂.ofLp) - y))).ofLp =
          Xᵀ *ᵥ w := by
      ext k
      simp only [PiLp.sub_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, w, Pi.sub_apply]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsub]
    simp only [star_trivial]
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  rw [hadj]
  have hw_bound : ∀ i : ι, |w i| ≤ (1 / 4) * |(X *ᵥ (β₁ - β₂).ofLp) i| := by
    intro i
    simp only [w, Pi.sub_apply, CanonicalGLM.meanVec_apply]
    have hmean_diff : Differentiable ℝ logisticCanonicalGLM.meanFn :=
      differentiable_meanFn logisticCanonicalGLM
    have hderiv_le : ∀ x : ℝ, ‖deriv logisticCanonicalGLM.meanFn x‖ ≤ 1 / 4 := by
      intro x
      rw [(hasDerivAt_meanFn logisticCanonicalGLM x).deriv, Real.norm_eq_abs,
        abs_of_nonneg (varFn_nonneg logisticCanonicalGLM x)]
      exact logisticCanonicalGLM_varFn_le_quarter x
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ ↦ (hmean_diff x).hasDerivAt.hasDerivWithinAt)
      (fun x _ ↦ hderiv_le x) convex_univ
      (Set.mem_univ ((X *ᵥ β₂.ofLp) i)) (Set.mem_univ ((X *ᵥ β₁.ofLp) i))
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hlip
    have hlin : (X *ᵥ β₁.ofLp) i - (X *ᵥ β₂.ofLp) i = (X *ᵥ (β₁ - β₂).ofLp) i := by
      simp [Matrix.mulVec_sub]
    rwa [hlin] at hlip
  have hw_norm : ‖WithLp.toLp 2 w‖ ≤ (1 / 4) * ‖designCLM X (β₁ - β₂)‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    have hsq : ∑ i : ι, ‖w i‖ ^ 2 ≤ ((1 / 4) ^ 2) * ∑ i : ι, ‖(designCLM X (β₁ - β₂)) i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [Real.norm_eq_abs, sq_abs, designCLM_apply, WithLp.ofLp_toLp]
      have h1 := hw_bound i
      have h2 := sq_le_sq' (by linarith [abs_nonneg (w i), abs_nonneg ((X *ᵥ (β₁ - β₂).ofLp) i)]) h1
      rw [sq_abs, mul_pow, sq_abs] at h2
      exact h2
    calc
      √(∑ i : ι, ‖w i‖ ^ 2)
          ≤ √(((1 / 4) ^ 2) * ∑ i : ι, ‖(designCLM X (β₁ - β₂)) i‖ ^ 2) :=
            Real.sqrt_le_sqrt hsq
      _ = (1 / 4) * √(∑ i : ι, ‖(designCLM X (β₁ - β₂)) i‖ ^ 2) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  calc
    ‖(designCLM X).adjoint (WithLp.toLp 2 w)‖
        ≤ ‖(designCLM X).adjoint‖ * ‖WithLp.toLp 2 w‖ :=
          ContinuousLinearMap.le_opNorm _ _
    _ = ‖designCLM X‖ * ‖WithLp.toLp 2 w‖ := by rw [norm_designCLM_adjoint]
    _ ≤ ‖designCLM X‖ * ((1 / 4) * ‖designCLM X (β₁ - β₂)‖) :=
          mul_le_mul_of_nonneg_left hw_norm (norm_nonneg _)
    _ ≤ ‖designCLM X‖ * ((1 / 4) * (‖designCLM X‖ * ‖β₁ - β₂‖)) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by norm_num)
    _ = (1 / 4) * ‖(Matrix.toEuclideanLin X).toContinuousLinearMap‖ ^ 2 * ‖β₁ - β₂‖ := by
          dsimp [designCLM]
          ring

private theorem quadratic_upper_bound_of_lipschitz_grad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {L : ℝ}
    (hf : ∀ x : E, HasFDerivAt f (innerSL ℝ (gradient f x)) x)
    (hlip : ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (x y : E) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 := by
  set d : E := y - x
  let ψ : ℝ → ℝ := fun t ↦ f (x + t • d) - f x - t * ⟪gradient f x, d⟫_ℝ - (L / 2) * t ^ 2 * ‖d‖ ^ 2
  have hψd : ∀ t : ℝ,
      HasDerivAt ψ (⟪gradient f (x + t • d) - gradient f x, d⟫_ℝ - L * t * ‖d‖ ^ 2) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add x
    have h1 : HasDerivAt (fun s : ℝ ↦ f (x + s • d)) (⟪gradient f (x + t • d), d⟫_ℝ) t := by
      have h1' := (hf (x + t • d)).comp_hasDerivAt t hline
      rwa [innerSL_apply_apply] at h1'
    have h2 : HasDerivAt (fun s : ℝ ↦ s * ⟪gradient f x, d⟫_ℝ) (⟪gradient f x, d⟫_ℝ) t := by
      simpa using (hasDerivAt_id t).mul_const (⟪gradient f x, d⟫_ℝ)
    have h3 : HasDerivAt (fun s : ℝ ↦ (L / 2) * s ^ 2 * ‖d‖ ^ 2) (L * t * ‖d‖ ^ 2) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have h3' := (hp.const_mul (L / 2)).mul_const (‖d‖ ^ 2)
      have heq : (L / 2) * (2 * t) * ‖d‖ ^ 2 = L * t * ‖d‖ ^ 2 := by ring
      rwa [heq] at h3'
    have hsub := ((h1.sub_const (f x)).sub h2).sub h3
    have heq : ⟪gradient f (x + t • d), d⟫_ℝ - ⟪gradient f x, d⟫_ℝ - L * t * ‖d‖ ^ 2 =
        ⟪gradient f (x + t • d) - gradient f x, d⟫_ℝ - L * t * ‖d‖ ^ 2 := by
      rw [inner_sub_left]
    rwa [heq] at hsub
  have hψ_anti : AntitoneOn ψ (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hψd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hψd t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hψd t).deriv]
    have hcs : ⟪gradient f (x + t • d) - gradient f x, d⟫_ℝ ≤
        ‖gradient f (x + t • d) - gradient f x‖ * ‖d‖ :=
      real_inner_le_norm _ _
    have hgl : ‖gradient f (x + t • d) - gradient f x‖ ≤ L * ‖t • d‖ := by
      simpa using hlip (x + t • d) x
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1.le] at hgl
    have hmul : ‖gradient f (x + t • d) - gradient f x‖ * ‖d‖ ≤ L * t * ‖d‖ ^ 2 := by
      calc
        ‖gradient f (x + t • d) - gradient f x‖ * ‖d‖
            ≤ (L * (t * ‖d‖)) * ‖d‖ := mul_le_mul_of_nonneg_right hgl (norm_nonneg d)
        _ = L * t * ‖d‖ ^ 2 := by ring
    linarith
  have h10 := hψ_anti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  dsimp [ψ] at h10
  simp only [zero_smul, add_zero, sub_self, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, one_smul, one_mul, one_pow] at h10
  have hxy : x + d = y := add_sub_cancel x y
  rw [hxy] at h10
  linarith

private theorem logisticGLM_strongConvexOn_bounded {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (X : Matrix ι κ ℝ) (y : ι → ℝ) {R μX : ℝ} (hR : 0 ≤ R) (_hμX : 0 < μX)
    (hX : ∀ v : EuclideanSpace ℝ κ, μX * ‖v‖ ^ 2 ≤ ‖Matrix.toEuclideanLin X v‖ ^ 2) :
    StrongConvexOn {β : EuclideanSpace ℝ κ | ∀ i : ι, |(X *ᵥ β.ofLp) i| ≤ R}
      ((Real.exp (-R) / (1 + Real.exp (-R)) ^ 2) * μX)
      (fun β : EuclideanSpace ℝ κ ↦ logisticCanonicalGLM.negLogLik X y β.ofLp) := by
  set S : Set (EuclideanSpace ℝ κ) := {β | ∀ i : ι, |(X *ᵥ β.ofLp) i| ≤ R}
  set cR : ℝ := Real.exp (-R) / (1 + Real.exp (-R)) ^ 2
  set μ : ℝ := cR * μX
  have hcR_pos : 0 < cR := by
    dsimp [cR]
    positivity
  have hS_conv : Convex ℝ S := by
    intro β₁ hβ₁ β₂ hβ₂ a b ha hb hab i
    have hlin : (X *ᵥ (a • β₁ + b • β₂).ofLp) i =
        a * (X *ᵥ β₁.ofLp) i + b * (X *ᵥ β₂.ofLp) i := by
      simp [Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [hlin]
    calc
      |a * (X *ᵥ β₁.ofLp) i + b * (X *ᵥ β₂.ofLp) i|
          ≤ |a * (X *ᵥ β₁.ofLp) i| + |b * (X *ᵥ β₂.ofLp) i| := abs_add_le _ _
      _ = a * |(X *ᵥ β₁.ofLp) i| + b * |(X *ᵥ β₂.ofLp) i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * R + b * R :=
            add_le_add (mul_le_mul_of_nonneg_left (hβ₁ i) ha)
              (mul_le_mul_of_nonneg_left (hβ₂ i) hb)
      _ = R := by rw [← add_mul, hab, one_mul]
  rw [strongConvexOn_iff_convex]
  refine ⟨hS_conv, fun β₁ hβ₁ β₂ hβ₂ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simp
  rcases eq_or_lt_of_le ha with rfl | _ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp
  set d : EuclideanSpace ℝ κ := β₂ - β₁
  let γ : ℝ → EuclideanSpace ℝ κ := fun t ↦ β₁ + t • d
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ S := by
    intro t ht
    have hrew : γ t = (1 - t) • β₁ + t • β₂ := by
      ext k
      simp only [γ, d, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    rw [hrew]
    exact hS_conv hβ₁ hβ₂ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  let h : EuclideanSpace ℝ κ → ℝ :=
    fun β ↦ logisticCanonicalGLM.negLogLik X y β.ofLp - (μ / 2) * ‖β‖ ^ 2
  let ψ : ℝ → ℝ := fun t ↦ h (γ t)
  have hfd_h : ∀ β : EuclideanSpace ℝ κ,
      HasFDerivAt h (innerSL ℝ (gradient (fun w : EuclideanSpace ℝ κ ↦
        logisticCanonicalGLM.negLogLik X y w.ofLp) β - μ • β)) β := by
    intro β
    have h1 := negLogLik_grad_eq_design_residual logisticCanonicalGLM X y β
    rw [← gradient_negLogLik] at h1
    have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ κ ↦ (μ / 2) * ‖w‖ ^ 2)
        (innerSL ℝ (μ • β)) β := by
      have hn : HasFDerivAt (fun w : EuclideanSpace ℝ κ ↦ ‖w‖ ^ 2)
          ((2 : ℕ) • innerSL ℝ β) β := (hasStrictFDerivAt_norm_sq β).hasFDerivAt
      have h2' := hn.const_mul (μ / 2)
      have hderiv : innerSL ℝ (μ • β) = (μ / 2) • ((2 : ℕ) • innerSL ℝ β) := by
        ext v
        simp only [smul_apply, innerSL_apply_apply,
          smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, inner_smul_left, RCLike.conj_to_real]
        ring
      rw [hderiv]
      exact h2'
    have hderiv :
        innerSL ℝ (gradient (fun w : EuclideanSpace ℝ κ ↦
            logisticCanonicalGLM.negLogLik X y w.ofLp) β - μ • β) =
          innerSL ℝ (gradient (fun w : EuclideanSpace ℝ κ ↦
            logisticCanonicalGLM.negLogLik X y w.ofLp) β) - innerSL ℝ (μ • β) := by
      ext v
      simp [innerSL_apply_apply]
    rw [hderiv]
    exact h1.sub h2
  have hψd : ∀ t : ℝ,
      HasDerivAt ψ (⟪gradient (fun w : EuclideanSpace ℝ κ ↦
        logisticCanonicalGLM.negLogLik X y w.ofLp) (γ t) - μ • γ t, d⟫_ℝ) t := by
    intro t
    have hline : HasDerivAt γ d t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const d).const_add β₁
    exact (hfd_h (γ t)).comp_hasDerivAt t hline
  have hψ_conv : ConvexOn ℝ (Set.Icc 0 1) ψ := by
    refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 1)
      (fun t _ ↦ (hψd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hψd t).differentiableAt.differentiableWithinAt) ?_
    intro t₁ ht₁ t₂ ht₂ hle
    rw [interior_Icc] at ht₁ ht₂
    rw [(hψd t₁).deriv, (hψd t₂).deriv]
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    have hsub_pos : 0 < t₂ - t₁ := sub_pos.mpr hlt
    have hγ_diff : γ t₂ - γ t₁ = (t₂ - t₁) • d := by
      ext k
      simp only [γ, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hgrad_inner :
        ⟪gradient (fun w : EuclideanSpace ℝ κ ↦
            logisticCanonicalGLM.negLogLik X y w.ofLp) (γ t₂) -
          gradient (fun w : EuclideanSpace ℝ κ ↦
            logisticCanonicalGLM.negLogLik X y w.ofLp) (γ t₁), d⟫_ℝ =
          ∑ i : ι,
            (logisticCanonicalGLM.meanFn ((X *ᵥ (γ t₂).ofLp) i) -
              logisticCanonicalGLM.meanFn ((X *ᵥ (γ t₁).ofLp) i)) * (X *ᵥ d.ofLp) i := by
      rw [gradient_negLogLik, gradient_negLogLik, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial]
      have hsub :
          (WithLp.toLp 2 (Xᵀ *ᵥ (logisticCanonicalGLM.meanVec (X *ᵥ (γ t₂).ofLp) - y)) -
            WithLp.toLp 2 (Xᵀ *ᵥ (logisticCanonicalGLM.meanVec (X *ᵥ (γ t₁).ofLp) - y))).ofLp =
            Xᵀ *ᵥ (logisticCanonicalGLM.meanVec (X *ᵥ (γ t₂).ofLp) -
              logisticCanonicalGLM.meanVec (X *ᵥ (γ t₁).ofLp)) := by
        ext k
        simp only [PiLp.sub_apply, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, Pi.sub_apply]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hsub, dotProduct_comm, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
      simp only [dotProduct, Pi.sub_apply, CanonicalGLM.meanVec_apply]
    have hsum_ge :
        (t₂ - t₁) * (μ * ‖d‖ ^ 2) ≤
          ∑ i : ι,
            (logisticCanonicalGLM.meanFn ((X *ᵥ (γ t₂).ofLp) i) -
              logisticCanonicalGLM.meanFn ((X *ᵥ (γ t₁).ofLp) i)) * (X *ᵥ d.ofLp) i := by
      have hterm_ge : ∀ i : ι,
          cR * (t₂ - t₁) * ((X *ᵥ d.ofLp) i) ^ 2 ≤
            (logisticCanonicalGLM.meanFn ((X *ᵥ (γ t₂).ofLp) i) -
              logisticCanonicalGLM.meanFn ((X *ᵥ (γ t₁).ofLp) i)) * (X *ᵥ d.ofLp) i := by
        intro i
        set η₁ : ℝ := (X *ᵥ (γ t₁).ofLp) i
        set η₂ : ℝ := (X *ᵥ (γ t₂).ofLp) i
        have hη_diff : η₂ - η₁ = (t₂ - t₁) * (X *ᵥ d.ofLp) i := by
          dsimp [η₁, η₂]
          rw [← Pi.sub_apply, ← Matrix.mulVec_sub]
          change (X *ᵥ (γ t₂ - γ t₁).ofLp) i = _
          rw [hγ_diff]
          simp [Matrix.mulVec_smul]
        rcases lt_trichotomy η₁ η₂ with hlt12 | heq | hlt21
        · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope
            logisticCanonicalGLM.meanFn (deriv logisticCanonicalGLM.meanFn) hlt12
            (continuous_meanFn logisticCanonicalGLM).continuousOn
            (fun x _ ↦ (differentiable_meanFn logisticCanonicalGLM x).hasDerivAt)
          have hξ_abs : |ξ| ≤ R := by
            have h1 := hγ_mem t₁ ⟨ht₁.1.le, ht₁.2.le⟩ i
            have h2 := hγ_mem t₂ ⟨ht₂.1.le, ht₂.2.le⟩ i
            rw [abs_le] at h1 h2 ⊢
            exact ⟨by linarith [hξ_mem.1], by linarith [hξ_mem.2]⟩
          have hcR_le : cR ≤ deriv logisticCanonicalGLM.meanFn ξ := by
            rw [(hasDerivAt_meanFn logisticCanonicalGLM ξ).deriv]
            exact logisticCanonicalGLM_varFn_ge_of_abs_le hR hξ_abs
          have hslope_mul : logisticCanonicalGLM.meanFn η₂ - logisticCanonicalGLM.meanFn η₁ =
              deriv logisticCanonicalGLM.meanFn ξ * (η₂ - η₁) := by
            have := (div_eq_iff (sub_ne_zero.mpr hlt12.ne')).mp hξ_eq.symm
            linarith
          have hmul_eq :
              (logisticCanonicalGLM.meanFn η₂ - logisticCanonicalGLM.meanFn η₁) *
                (X *ᵥ d.ofLp) i =
              deriv logisticCanonicalGLM.meanFn ξ * (t₂ - t₁) * ((X *ᵥ d.ofLp) i) ^ 2 := by
            rw [hslope_mul, hη_diff]
            ring
          rw [hmul_eq]
          have hcoef : cR * (t₂ - t₁) ≤ deriv logisticCanonicalGLM.meanFn ξ * (t₂ - t₁) :=
            mul_le_mul_of_nonneg_right hcR_le hsub_pos.le
          exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
        · have hxd0 : (X *ᵥ d.ofLp) i = 0 := by
            have : (t₂ - t₁) * (X *ᵥ d.ofLp) i = 0 := by linarith
            exact (mul_eq_zero.mp this).resolve_left hsub_pos.ne'
          simp [heq, hxd0]
        · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope
            logisticCanonicalGLM.meanFn (deriv logisticCanonicalGLM.meanFn) hlt21
            (continuous_meanFn logisticCanonicalGLM).continuousOn
            (fun x _ ↦ (differentiable_meanFn logisticCanonicalGLM x).hasDerivAt)
          have hξ_abs : |ξ| ≤ R := by
            have h1 := hγ_mem t₁ ⟨ht₁.1.le, ht₁.2.le⟩ i
            have h2 := hγ_mem t₂ ⟨ht₂.1.le, ht₂.2.le⟩ i
            rw [abs_le] at h1 h2 ⊢
            exact ⟨by linarith [hξ_mem.1], by linarith [hξ_mem.2]⟩
          have hcR_le : cR ≤ deriv logisticCanonicalGLM.meanFn ξ := by
            rw [(hasDerivAt_meanFn logisticCanonicalGLM ξ).deriv]
            exact logisticCanonicalGLM_varFn_ge_of_abs_le hR hξ_abs
          have hslope_mul : logisticCanonicalGLM.meanFn η₁ - logisticCanonicalGLM.meanFn η₂ =
              deriv logisticCanonicalGLM.meanFn ξ * (η₁ - η₂) := by
            have := (div_eq_iff (sub_ne_zero.mpr hlt21.ne')).mp hξ_eq.symm
            linarith
          have hmul_eq :
              (logisticCanonicalGLM.meanFn η₂ - logisticCanonicalGLM.meanFn η₁) *
                (X *ᵥ d.ofLp) i =
              deriv logisticCanonicalGLM.meanFn ξ * (t₂ - t₁) * ((X *ᵥ d.ofLp) i) ^ 2 := by
            calc
              (logisticCanonicalGLM.meanFn η₂ - logisticCanonicalGLM.meanFn η₁) *
                  (X *ᵥ d.ofLp) i
                  = (-(deriv logisticCanonicalGLM.meanFn ξ * (η₁ - η₂))) * (X *ᵥ d.ofLp) i := by
                      rw [← hslope_mul]
                      ring
              _ = deriv logisticCanonicalGLM.meanFn ξ * (η₂ - η₁) * (X *ᵥ d.ofLp) i := by ring
              _ = deriv logisticCanonicalGLM.meanFn ξ * (t₂ - t₁) * ((X *ᵥ d.ofLp) i) ^ 2 := by
                      rw [hη_diff]
                      ring
          rw [hmul_eq]
          have hcoef : cR * (t₂ - t₁) ≤ deriv logisticCanonicalGLM.meanFn ξ * (t₂ - t₁) :=
            mul_le_mul_of_nonneg_right hcR_le hsub_pos.le
          exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
      have hsum1 : ∑ i : ι, cR * (t₂ - t₁) * ((X *ᵥ d.ofLp) i) ^ 2 =
          cR * (t₂ - t₁) * ‖Matrix.toEuclideanLin X d‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.toLpLin_apply]
        simp [Real.norm_eq_abs, sq_abs]
      calc
        (t₂ - t₁) * (μ * ‖d‖ ^ 2)
            = cR * (t₂ - t₁) * (μX * ‖d‖ ^ 2) := by
                dsimp [μ]
                ring
        _ ≤ cR * (t₂ - t₁) * ‖Matrix.toEuclideanLin X d‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (hX d) (mul_nonneg hcR_pos.le hsub_pos.le)
        _ = ∑ i : ι, cR * (t₂ - t₁) * ((X *ᵥ d.ofLp) i) ^ 2 := hsum1.symm
        _ ≤ ∑ i : ι,
              (logisticCanonicalGLM.meanFn ((X *ᵥ (γ t₂).ofLp) i) -
                logisticCanonicalGLM.meanFn ((X *ᵥ (γ t₁).ofLp) i)) * (X *ᵥ d.ofLp) i :=
              Finset.sum_le_sum fun i _ ↦ hterm_ge i
    have hμ_inner : ⟪μ • γ t₂ - μ • γ t₁, d⟫_ℝ = (t₂ - t₁) * (μ * ‖d‖ ^ 2) := by
      rw [← smul_sub, hγ_diff, smul_smul, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq]
      ring
    rw [← sub_nonneg, ← inner_sub_left]
    have hsplit : (gradient (fun w : EuclideanSpace ℝ κ ↦
          logisticCanonicalGLM.negLogLik X y w.ofLp) (γ t₂) - μ • γ t₂) -
        (gradient (fun w : EuclideanSpace ℝ κ ↦
          logisticCanonicalGLM.negLogLik X y w.ofLp) (γ t₁) - μ • γ t₁) =
        (gradient (fun w : EuclideanSpace ℝ κ ↦
          logisticCanonicalGLM.negLogLik X y w.ofLp) (γ t₂) -
          gradient (fun w : EuclideanSpace ℝ κ ↦
            logisticCanonicalGLM.negLogLik X y w.ofLp) (γ t₁)) -
        (μ • γ t₂ - μ • γ t₁) := by
      abel
    rw [hsplit, inner_sub_left, hgrad_inner, hμ_inner]
    linarith
  have h01 := hψ_conv.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    ha hb hab
  have hcomb : a * (0 : ℝ) + b * 1 = b := by ring
  have hγ0 : γ 0 = β₁ := by simp [γ]
  have hγ1 : γ 1 = β₂ := by simp [γ, d]
  have hγb : γ b = a • β₁ + b • β₂ := by
    ext k
    simp only [γ, d, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    calc
      β₁.ofLp k + b * (β₂.ofLp k - β₁.ofLp k)
          = (a + b) * β₁.ofLp k + b * (β₂.ofLp k - β₁.ofLp k) := by rw [hab, one_mul]
      _ = a * β₁.ofLp k + b * β₂.ofLp k := by ring
  simp only [smul_eq_mul] at h01
  rw [hcomb] at h01
  dsimp [ψ] at h01
  rw [hγb, hγ0, hγ1] at h01
  simpa only [smul_eq_mul] using h01

/-- Headline smoothness and local strong convexity theorem for logistic regression:
1. The Euclidean gradient of `logisticCanonicalGLM.negLogLik X y` is globally
   $(1/4)\|X\|_{\mathrm{op}}^2$-Lipschitz and satisfies the corresponding quadratic upper bound.
2. Whenever $0 \le R$, $0 < \mu_X$, and $\mu_X \|v\|^2 \le \|Xv\|^2$ for all $v$, the
   logistic negative log-likelihood is $(e^{-R}/(1+e^{-R})^2)\mu_X$-strongly convex on the
   bounded linear-predictor region $\{\beta \mid \forall i,\, |(X\beta)_i| \le R\}$. -/
theorem logisticGLM_smooth_stronglyConvex_bounded {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (X : Matrix ι κ ℝ) (y : ι → ℝ) {R μX : ℝ} (hR : 0 ≤ R) (hμX : 0 < μX)
    (hX : ∀ v : EuclideanSpace ℝ κ, μX * ‖v‖ ^ 2 ≤ ‖Matrix.toEuclideanLin X v‖ ^ 2) :
    (∀ β₁ β₂ : EuclideanSpace ℝ κ,
      ‖gradient (fun w : EuclideanSpace ℝ κ ↦ logisticCanonicalGLM.negLogLik X y w.ofLp) β₁ -
          gradient (fun w : EuclideanSpace ℝ κ ↦ logisticCanonicalGLM.negLogLik X y w.ofLp) β₂‖ ≤
        (1 / 4) * ‖(Matrix.toEuclideanLin X).toContinuousLinearMap‖ ^ 2 * ‖β₁ - β₂‖) ∧
    (∀ β₁ β₂ : EuclideanSpace ℝ κ,
      logisticCanonicalGLM.negLogLik X y β₂.ofLp ≤
        logisticCanonicalGLM.negLogLik X y β₁.ofLp +
          ⟪gradient (fun w : EuclideanSpace ℝ κ ↦
            logisticCanonicalGLM.negLogLik X y w.ofLp) β₁, β₂ - β₁⟫_ℝ +
          (((1 / 4) * ‖(Matrix.toEuclideanLin X).toContinuousLinearMap‖ ^ 2) / 2) *
            ‖β₂ - β₁‖ ^ 2) ∧
    StrongConvexOn {β : EuclideanSpace ℝ κ | ∀ i : ι, |(X *ᵥ β.ofLp) i| ≤ R}
      ((Real.exp (-R) / (1 + Real.exp (-R)) ^ 2) * μX)
      (fun β : EuclideanSpace ℝ κ ↦ logisticCanonicalGLM.negLogLik X y β.ofLp) := by
  have hlip := gradient_logistic_sub_norm X y
  have hfd : ∀ β : EuclideanSpace ℝ κ,
      HasFDerivAt (fun w : EuclideanSpace ℝ κ ↦ logisticCanonicalGLM.negLogLik X y w.ofLp)
        (innerSL ℝ (gradient (fun w : EuclideanSpace ℝ κ ↦
          logisticCanonicalGLM.negLogLik X y w.ofLp) β)) β := by
    intro β
    rw [gradient_negLogLik]
    exact negLogLik_grad_eq_design_residual logisticCanonicalGLM X y β
  exact ⟨hlip, quadratic_upper_bound_of_lipschitz_grad hfd hlip,
    logisticGLM_strongConvexOn_bounded X y hR hμX hX⟩

/-! ### Albert--Anderson overlap criterion for existence of the logistic MLE -/

/-- The Albert--Anderson strict overlap (no linear separation) condition for binary response
data: no nonzero parameter vector $\beta$ satisfies $(2 y_i - 1)(X\beta)_i \ge 0$ for all
observations $i \in \iota$. -/
def NoLinearSeparation {ι κ : Type*} [Fintype κ] (X : Matrix ι κ ℝ) (y : ι → ℝ) : Prop :=
  ∀ β : κ → ℝ, β ≠ 0 → ∃ i : ι, (2 * y i - 1) * (X *ᵥ β) i < 0

/-- Defining equation for `NoLinearSeparation`. -/
theorem noLinearSeparation_def {ι κ : Type*} [Fintype κ] (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    NoLinearSeparation X y ↔
      ∀ β : κ → ℝ, β ≠ 0 → ∃ i : ι, (2 * y i - 1) * (X *ᵥ β) i < 0 :=
  Iff.rfl

private theorem logistic_summand_nonneg_and_linear_bound {yi : ℝ} (hyi : yi = 0 ∨ yi = 1)
    (η : ℝ) :
    0 ≤ Real.log (1 + Real.exp η) - yi * η ∧
      -(2 * yi - 1) * η ≤ Real.log (1 + Real.exp η) - yi * η := by
  rcases hyi with rfl | rfl
  · simp only [zero_mul, sub_zero, mul_zero, zero_sub, neg_neg, one_mul]
    refine ⟨Real.log_nonneg (by linarith [Real.exp_pos η]), ?_⟩
    calc
      η = Real.log (Real.exp η) := (Real.log_exp η).symm
      _ ≤ Real.log (1 + Real.exp η) :=
            Real.log_le_log (Real.exp_pos η) (by linarith)
  · simp only [one_mul, mul_one]
    have hrew : Real.log (1 + Real.exp η) - η = Real.log (1 + Real.exp (-η)) := by
      rw [Real.exp_neg]
      have _hpos : 0 < 1 + (Real.exp η)⁻¹ := by positivity
      have hmul : 1 + (Real.exp η)⁻¹ = (1 + Real.exp η) / Real.exp η := by
        field_simp [Real.exp_ne_zero η]
        ring
      rw [hmul, Real.log_div (by positivity) (Real.exp_ne_zero η), Real.log_exp]
    rw [hrew]
    refine ⟨Real.log_nonneg (by linarith [Real.exp_pos (-η)]), ?_⟩
    calc
      -(2 - 1) * η = -η := by ring
      _ = Real.log (Real.exp (-η)) := (Real.log_exp (-η)).symm
      _ ≤ Real.log (1 + Real.exp (-η)) :=
            Real.log_le_log (Real.exp_pos (-η)) (by linarith)

/-- Albert--Anderson (1984) existence theorem for binary logistic regression: for binary
responses $y_i \in \{0, 1\}$ and a full-column-rank design matrix $X$, a global maximum
likelihood estimator exists if and only if the data admit no linear separation. -/
theorem logisticMLE_exists_iff_noSeparation_criterion {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (hy : ∀ i : ι, y i = 0 ∨ y i = 1)
    (hX : Function.Injective X.mulVec) :
    (∃ βHat : κ → ℝ, IsMinOn (logisticCanonicalGLM.negLogLik X y) Set.univ βHat) ↔
      NoLinearSeparation X y := by
  constructor
  · rintro ⟨βHat, hmin⟩
    have hnorm := (isMinOn_negLogLik_iff_normalEq logisticCanonicalGLM X y βHat).mp hmin
    by_contra hsep
    rw [noLinearSeparation_def] at hsep
    push Not at hsep
    obtain ⟨d, hd_ne, hd_sep⟩ := hsep
    have hXd_ne : X *ᵥ d ≠ 0 := fun h0 ↦ hd_ne (hX (by simpa using h0))
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, (X *ᵥ d) i₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hXd_ne (funext h)
    have hdot0 : (Xᵀ *ᵥ (logisticCanonicalGLM.meanVec (X *ᵥ βHat) - y)) ⬝ᵥ d = 0 := by
      rw [Matrix.mulVec_sub, hnorm, sub_self, zero_dotProduct]
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec] at hdot0
    have hterm_nonpos : ∀ i ∈ (Finset.univ : Finset ι),
        (logisticCanonicalGLM.meanFn ((X *ᵥ βHat) i) - y i) * (X *ᵥ d) i ≤ 0 := by
      intro i _
      have hpi0 := logisticCanonicalGLM_meanFn_pos ((X *ᵥ βHat) i)
      have hpi1 := logisticCanonicalGLM_meanFn_lt_one ((X *ᵥ βHat) i)
      rcases hy i with hyi | hyi
      · have hle : (X *ᵥ d) i ≤ 0 := by
          have := hd_sep i
          rw [hyi] at this
          linarith
        rw [hyi, sub_zero]
        exact mul_nonpos_of_nonneg_of_nonpos hpi0.le hle
      · have hge : 0 ≤ (X *ᵥ d) i := by
          have := hd_sep i
          rw [hyi] at this
          linarith
        rw [hyi]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hpi1.le) hge
    have hterm_neg :
        (logisticCanonicalGLM.meanFn ((X *ᵥ βHat) i₀) - y i₀) * (X *ᵥ d) i₀ < 0 := by
      have hpi0 := logisticCanonicalGLM_meanFn_pos ((X *ᵥ βHat) i₀)
      have hpi1 := logisticCanonicalGLM_meanFn_lt_one ((X *ᵥ βHat) i₀)
      rcases hy i₀ with hyi | hyi
      · have hlt : (X *ᵥ d) i₀ < 0 := by
          have := hd_sep i₀
          rw [hyi] at this
          exact lt_of_le_of_ne (by linarith) hi₀
        rw [hyi, sub_zero]
        exact mul_neg_of_pos_of_neg hpi0 hlt
      · have hgt : 0 < (X *ᵥ d) i₀ := by
          have := hd_sep i₀
          rw [hyi] at this
          exact lt_of_le_of_ne (by linarith) hi₀.symm
        rw [hyi]
        exact mul_neg_of_neg_of_pos (sub_neg.mpr hpi1) hgt
    have hsum_neg :
        ∑ i : ι, (logisticCanonicalGLM.meanFn ((X *ᵥ βHat) i) - y i) * (X *ᵥ d) i < 0 := by
      have := Finset.sum_lt_sum hterm_nonpos ⟨i₀, Finset.mem_univ i₀, hterm_neg⟩
      simpa using this
    simp only [dotProduct, Pi.sub_apply, CanonicalGLM.meanVec_apply] at hdot0
    linarith
  · intro hnosep
    classical
    rcases isEmpty_or_nonempty κ with hκ_empty | ⟨⟨k₀⟩⟩
    · refine ⟨0, fun β _ ↦ ?_⟩
      change logisticCanonicalGLM.negLogLik X y 0 ≤ logisticCanonicalGLM.negLogLik X y β
      have hβ0 : β = 0 := Subsingleton.elim β 0
      rw [hβ0]
    · have hι_ne : (Finset.univ : Finset ι).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at h
        have h10 : (EuclideanSpace.single k₀ (1 : ℝ)).ofLp ≠ 0 := by
          intro h0
          have hk := congrFun h0 k₀
          simp at hk
        have heq : X *ᵥ (EuclideanSpace.single k₀ (1 : ℝ)).ofLp = X *ᵥ (0 : κ → ℝ) := by
          ext i
          exact False.elim (h.false i)
        exact h10 (hX heq)
      let margin : EuclideanSpace ℝ κ → ℝ :=
        fun u ↦ Finset.univ.inf' hι_ne fun i ↦ (2 * y i - 1) * (X *ᵥ u.ofLp) i
      have hmargin_cont : Continuous margin := by
        have hcont : Continuous (Finset.univ.inf' hι_ne
            fun (i : ι) (u : EuclideanSpace ℝ κ) ↦ (2 * y i - 1) * (X *ᵥ u.ofLp) i) :=
          Continuous.finset_inf' hι_ne fun i _ ↦ by
            have hlin : Continuous (fun u : EuclideanSpace ℝ κ ↦ (X *ᵥ u.ofLp) i) := by
              have hc := (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp (designCLM X).continuous
              simpa [Function.comp_def, designCLM_apply] using hc
            exact continuous_const.mul hlin
        convert hcont using 1
        ext u
        exact (Finset.inf'_apply (s := Finset.univ) (H := hι_ne)
          (f := fun (i : ι) (u : EuclideanSpace ℝ κ) ↦ (2 * y i - 1) * (X *ᵥ u.ofLp) i) u).symm
      have hS_ne : (Metric.sphere (0 : EuclideanSpace ℝ κ) 1).Nonempty := by
        refine ⟨EuclideanSpace.single k₀ 1, ?_⟩
        simp
      obtain ⟨u₀, hu₀_mem, hu₀_max⟩ :=
        (isCompact_sphere (0 : EuclideanSpace ℝ κ) 1).exists_isMaxOn hS_ne hmargin_cont.continuousOn
      have hu₀_ne : u₀.ofLp ≠ 0 := by
        intro h0
        have hnorm0 : ‖u₀‖ = 0 := by
          rw [EuclideanSpace.norm_eq]
          simp [h0]
        rw [Metric.mem_sphere, dist_zero_right] at hu₀_mem
        linarith
      obtain ⟨i₀, hi₀⟩ := hnosep u₀.ofLp hu₀_ne
      have hmargin_neg : margin u₀ < 0 :=
        (Finset.inf'_le (fun i ↦ (2 * y i - 1) * (X *ᵥ u₀.ofLp) i) (Finset.mem_univ i₀)).trans_lt
          hi₀
      set δ : ℝ := -margin u₀
      have hδ_pos : 0 < δ := neg_pos.mpr hmargin_neg
      have hcoercive : ∀ β : EuclideanSpace ℝ κ,
          δ * ‖β‖ ≤ logisticCanonicalGLM.negLogLik X y β.ofLp := by
        intro β
        rcases eq_or_ne β 0 with rfl | hβ_ne
        · simp only [norm_zero, mul_zero, CanonicalGLM.negLogLik_def,
            logisticCanonicalGLM_logPartition, WithLp.ofLp_zero, Matrix.mulVec_zero,
            Pi.zero_apply, sub_zero]
          exact Finset.sum_nonneg fun _ _ ↦ Real.log_nonneg (by linarith [Real.exp_pos (0 : ℝ)])
        · have hr_pos : 0 < ‖β‖ := norm_pos_iff.mpr hβ_ne
          set u : EuclideanSpace ℝ κ := ‖β‖⁻¹ • β
          have hu_sphere : u ∈ Metric.sphere (0 : EuclideanSpace ℝ κ) 1 := by
            rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne']
          have hmu_le : margin u ≤ -δ := by
            have hmax : margin u ≤ margin u₀ := hu₀_max hu_sphere
            dsimp [δ]
            linarith
          obtain ⟨iStar, _, hiStar⟩ := Finset.exists_mem_eq_inf' hι_ne
            (fun i ↦ (2 * y i - 1) * (X *ᵥ u.ofLp) i)
          have _hsep_iStar : (2 * y iStar - 1) * (X *ᵥ u.ofLp) iStar ≤ -δ := by
            have : margin u = (2 * y iStar - 1) * (X *ᵥ u.ofLp) iStar := hiStar
            linarith
          have hβ_eq : β = ‖β‖ • u := by
            dsimp [u]
            rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
          have hlin_iStar : (X *ᵥ β.ofLp) iStar = ‖β‖ * (X *ᵥ u.ofLp) iStar := by
            conv_lhs => rw [hβ_eq]
            simp [Matrix.mulVec_smul]
          have hbound_iStar : δ * ‖β‖ ≤
              logisticCanonicalGLM.logPartition ((X *ᵥ β.ofLp) iStar) -
                y iStar * (X *ᵥ β.ofLp) iStar := by
            rw [logisticCanonicalGLM_logPartition]
            have h2 := (logistic_summand_nonneg_and_linear_bound (hy iStar)
              ((X *ᵥ β.ofLp) iStar)).2
            have h3 : δ * ‖β‖ ≤ -(2 * y iStar - 1) * (X *ᵥ β.ofLp) iStar := by
              rw [hlin_iStar]
              nlinarith
            linarith
          have hall_nn : ∀ i ∈ (Finset.univ : Finset ι),
              0 ≤ logisticCanonicalGLM.logPartition ((X *ᵥ β.ofLp) i) -
                y i * (X *ᵥ β.ofLp) i := by
            intro i _
            rw [logisticCanonicalGLM_logPartition]
            exact (logistic_summand_nonneg_and_linear_bound (hy i) ((X *ᵥ β.ofLp) i)).1
          rw [CanonicalGLM.negLogLik_def]
          exact hbound_iStar.trans
            (Finset.single_le_sum hall_nn (Finset.mem_univ iStar))
      set R : ℝ := (logisticCanonicalGLM.negLogLik X y 0 + 1) / δ
      have h0_nn : 0 ≤ logisticCanonicalGLM.negLogLik X y 0 := by
        simpa using hcoercive 0
      have hR_pos : 0 < R := div_pos (by linarith) hδ_pos
      have hball_ne : (Metric.closedBall (0 : EuclideanSpace ℝ κ) R).Nonempty :=
        ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
      have hnll_cont : Continuous (fun β : EuclideanSpace ℝ κ ↦
          logisticCanonicalGLM.negLogLik X y β.ofLp) :=
        continuous_iff_continuousAt.mpr fun β ↦
          (negLogLik_grad_eq_design_residual logisticCanonicalGLM X y β).continuousAt
      obtain ⟨βHat, _, hβHat_min⟩ :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ κ) R).exists_isMinOn hball_ne
          hnll_cont.continuousOn
      refine ⟨βHat.ofLp, fun β _ ↦ ?_⟩
      set w : EuclideanSpace ℝ κ := WithLp.toLp 2 β
      by_cases hw : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ κ) R
      · exact hβHat_min hw
      · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hw
        have h0_mem : (0 : EuclideanSpace ℝ κ) ∈ Metric.closedBall (0 : EuclideanSpace ℝ κ) R :=
          Metric.mem_closedBall_self hR_pos.le
        have hle0 : logisticCanonicalGLM.negLogLik X y βHat.ofLp ≤
            logisticCanonicalGLM.negLogLik X y 0 := hβHat_min h0_mem
        have hδR : δ * R = logisticCanonicalGLM.negLogLik X y 0 + 1 :=
          mul_div_cancel₀ _ hδ_pos.ne'
        have hltw : δ * R < δ * ‖w‖ := mul_lt_mul_of_pos_left hw hδ_pos
        have hcw := hcoercive w
        change logisticCanonicalGLM.negLogLik X y βHat.ofLp ≤
          logisticCanonicalGLM.negLogLik X y w.ofLp
        linarith

/-! ### Poisson log-linear canonical GLM -/

/-- The Poisson log-linear canonical-link GLM with $b(\eta) = e^\eta$ and unit dispersion
$\varphi = 1$. -/
noncomputable def poissonCanonicalGLM : CanonicalGLM where
  logPartition := Real.exp
  dispersion := 1
  dispersion_pos := zero_lt_one
  contDiff_logPartition := Real.contDiff_exp
  secondDeriv_nonneg := by
    intro η
    rw [Real.deriv_exp, Real.deriv_exp]
    exact (Real.exp_pos η).le

/-- The log-partition function of `poissonCanonicalGLM` is $e^\eta$. -/
@[simp]
theorem poissonCanonicalGLM_logPartition (η : ℝ) :
    poissonCanonicalGLM.logPartition η = Real.exp η := by
  rfl

/-- The dispersion parameter of `poissonCanonicalGLM` is $1$. -/
@[simp]
theorem poissonCanonicalGLM_dispersion :
    poissonCanonicalGLM.dispersion = 1 := by
  rfl

/-- The mean function of `poissonCanonicalGLM` is $e^\eta$. -/
@[simp]
theorem poissonCanonicalGLM_meanFn (η : ℝ) :
    poissonCanonicalGLM.meanFn η = Real.exp η := by
  have hlog : poissonCanonicalGLM.logPartition = Real.exp :=
    funext poissonCanonicalGLM_logPartition
  rw [CanonicalGLM.meanFn_def, hlog, Real.deriv_exp]

/-- The variance function of `poissonCanonicalGLM` is $e^\eta$. -/
@[simp]
theorem poissonCanonicalGLM_varFn (η : ℝ) :
    poissonCanonicalGLM.varFn η = Real.exp η := by
  have hlog : poissonCanonicalGLM.logPartition = Real.exp :=
    funext poissonCanonicalGLM_logPartition
  rw [CanonicalGLM.varFn_def, hlog, Real.deriv_exp, Real.deriv_exp]

/-- The Poisson variance function is strictly positive everywhere. -/
theorem poissonCanonicalGLM_varFn_pos (η : ℝ) :
    0 < poissonCanonicalGLM.varFn η := by
  rw [poissonCanonicalGLM_varFn]
  exact Real.exp_pos η

/-- For the Poisson log-linear GLM and $y > 0$, the unit deviance equals
$2\bigl(y \log(y / e^\eta) - (y - e^\eta)\bigr)$. -/
theorem poissonCanonicalGLM_unitDeviance {y : ℝ} (hy : 0 < y) (η : ℝ) :
    poissonCanonicalGLM.unitDeviance y (Real.log y) η =
      2 * (y * Real.log (y / Real.exp η) - (y - Real.exp η)) := by
  rw [CanonicalGLM.unitDeviance_def, poissonCanonicalGLM_logPartition,
    poissonCanonicalGLM_logPartition, Real.exp_log hy,
    Real.log_div hy.ne' (Real.exp_ne_zero η), Real.log_exp]

/-- Exact sum conservation for Poisson log-linear regression: whenever the design matrix $X$
contains an intercept column ($X_{i, k_0} = 1$ for all $i$) and $\hat{\beta}$ is a global MLE,
the sum of fitted means equals the sum of observed counts:
$\sum_i \mu((X\hat{\beta})_i) = \sum_i y_i$. -/
theorem poissonGLM_sum_mean_eq_sum_response {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (hIntercept : ∃ k₀ : κ, ∀ i : ι, X i k₀ = 1)
    {βHat : κ → ℝ} (hmin : IsMinOn (poissonCanonicalGLM.negLogLik X y) Set.univ βHat) :
    ∑ i : ι, poissonCanonicalGLM.meanFn ((X *ᵥ βHat) i) = ∑ i : ι, y i := by
  obtain ⟨k₀, hk₀⟩ := hIntercept
  have hnorm := (isMinOn_negLogLik_iff_normalEq poissonCanonicalGLM X y βHat).mp hmin
  have hk := congrFun hnorm k₀
  change ∑ i : ι, Xᵀ k₀ i * poissonCanonicalGLM.meanFn ((X *ᵥ βHat) i) =
    ∑ i : ι, Xᵀ k₀ i * y i at hk
  simpa [Matrix.transpose_apply, hk₀] using hk

/-! ### Concrete non-vacuity and sharpness witnesses -/

/-- Overlapping $3 \times 2$ design matrix
$\begin{pmatrix} 1 & 0 \\ 0 & 1 \\ -1 & -1 \end{pmatrix}$ for logistic regression. -/
def logisticOverlapDesign : Matrix (Fin 3) (Fin 2) ℝ :=
  ![![1, 0], ![0, 1], ![-1, -1]]

/-- All-ones binary response vector $(1, 1, 1)^{\top}$ paired with
`logisticOverlapDesign`. -/
def logisticOverlapResponse : Fin 3 → ℝ :=
  ![1, 1, 1]

/-- Positive non-vacuity witness for logistic regression: `logisticOverlapDesign` has full
column rank and satisfies `NoLinearSeparation` with `logisticOverlapResponse`, so a global
MLE exists, is unique, and equals $0$. -/
private theorem logistic_overlap_nonvacuity :
    Function.Injective logisticOverlapDesign.mulVec ∧
      NoLinearSeparation logisticOverlapDesign logisticOverlapResponse ∧
      (∃ βHat : Fin 2 → ℝ,
        IsMinOn (logisticCanonicalGLM.negLogLik logisticOverlapDesign logisticOverlapResponse)
          Set.univ βHat) ∧
      (∀ βHat : Fin 2 → ℝ,
        IsMinOn (logisticCanonicalGLM.negLogLik logisticOverlapDesign logisticOverlapResponse)
          Set.univ βHat → βHat = 0) := by
  have hinj : Function.Injective logisticOverlapDesign.mulVec := by
    intro u v huv
    have h0 := congrFun huv 0
    have h1 := congrFun huv 1
    simp [logisticOverlapDesign, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    ext i
    fin_cases i <;> assumption
  have hnosep : NoLinearSeparation logisticOverlapDesign logisticOverlapResponse := by
    intro β hβ
    by_contra hall
    push Not at hall
    have h0 := hall 0
    have h1 := hall 1
    have h2 := hall 2
    simp [logisticOverlapDesign, logisticOverlapResponse, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] at h0 h1 h2
    apply hβ
    ext i
    fin_cases i <;> simp <;> linarith
  have hex : ∃ βHat : Fin 2 → ℝ,
      IsMinOn (logisticCanonicalGLM.negLogLik logisticOverlapDesign logisticOverlapResponse)
        Set.univ βHat :=
    (logisticMLE_exists_iff_noSeparation_criterion logisticOverlapDesign
      logisticOverlapResponse (fun i ↦ by fin_cases i <;> simp [logisticOverlapResponse])
      hinj).mpr hnosep
  have hmin0 :
      IsMinOn (logisticCanonicalGLM.negLogLik logisticOverlapDesign logisticOverlapResponse)
        Set.univ (0 : Fin 2 → ℝ) := by
    rw [isMinOn_negLogLik_iff_normalEq]
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
      CanonicalGLM.meanVec_apply, Matrix.mulVec_zero, Pi.zero_apply,
      logisticCanonicalGLM_meanFn, Real.exp_zero]
    fin_cases k <;>
      norm_num [logisticOverlapDesign, logisticOverlapResponse]
  have huniq : ∀ βHat : Fin 2 → ℝ,
      IsMinOn (logisticCanonicalGLM.negLogLik logisticOverlapDesign logisticOverlapResponse)
        Set.univ βHat → βHat = 0 := fun βHat hβHat ↦
    unique_isMinOn_negLogLik logisticCanonicalGLM logisticOverlapDesign
      logisticOverlapResponse logisticCanonicalGLM_varFn_pos hinj hβHat hmin0
  exact ⟨hinj, hnosep, hex, huniq⟩

/-- Linearly separable $2 \times 2$ design matrix $\begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$
demonstrating sharpness of the Albert--Anderson overlap condition. -/
def logisticSeparableDesign : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1, 0], ![0, 1]]

/-- Binary response vector $(1, 0)^{\top}$ linearly separated by `logisticSeparableDesign`. -/
def logisticSeparableResponse : Fin 2 → ℝ :=
  ![1, 0]

/-- Negative sharpness witness for logistic regression: `logisticSeparableDesign` with
`logisticSeparableResponse` fails `NoLinearSeparation` (separated by $(1, -1)^{\top}$), hence
admits no global maximum likelihood estimator. -/
theorem logistic_separable_no_mle :
    Function.Injective logisticSeparableDesign.mulVec ∧
      ¬ NoLinearSeparation logisticSeparableDesign logisticSeparableResponse ∧
      ¬ ∃ βHat : Fin 2 → ℝ,
        IsMinOn (logisticCanonicalGLM.negLogLik logisticSeparableDesign logisticSeparableResponse)
          Set.univ βHat := by
  have hinj : Function.Injective logisticSeparableDesign.mulVec := by
    intro u v huv
    have h0 := congrFun huv 0
    have h1 := congrFun huv 1
    simp [logisticSeparableDesign, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    ext i
    fin_cases i <;> assumption
  have hnotsep : ¬ NoLinearSeparation logisticSeparableDesign logisticSeparableResponse := by
    intro hnosep
    have hne : (![1, -1] : Fin 2 → ℝ) ≠ 0 := by
      intro h0
      have hk := congrFun h0 0
      norm_num at hk
    obtain ⟨i, hi⟩ := hnosep ![1, -1] hne
    fin_cases i <;>
      simp [logisticSeparableDesign, logisticSeparableResponse, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] at hi
    norm_num at hi
  have hnomle : ¬ ∃ βHat : Fin 2 → ℝ,
      IsMinOn (logisticCanonicalGLM.negLogLik logisticSeparableDesign logisticSeparableResponse)
        Set.univ βHat := fun hex ↦
    hnotsep ((logisticMLE_exists_iff_noSeparation_criterion logisticSeparableDesign
      logisticSeparableResponse (fun i ↦ by fin_cases i <;> simp [logisticSeparableResponse])
      hinj).mp hex)
  exact ⟨hinj, hnotsep, hnomle⟩

/-- Concrete $2 \times 2$ design matrix $\begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$ with
intercept column $0$ for the Poisson log-linear witness. -/
def poissonExampleDesign : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1, 0], ![1, 1]]

/-- Count response vector $(1, 3)^{\top}$ for the Poisson log-linear witness. -/
def poissonExampleResponse : Fin 2 → ℝ :=
  ![1, 3]

/-- Exact MLE $(0, \log 3)^{\top}$ for `poissonExampleDesign` and `poissonExampleResponse`. -/
noncomputable def poissonExampleMLE : Fin 2 → ℝ :=
  ![0, Real.log 3]

/-- Concrete witness for Poisson log-linear regression: `poissonExampleMLE` is a global
MLE and satisfies exact sum conservation
$\sum_i \mu((X\hat{\beta})_i) = \sum_i y_i = 4$. -/
private theorem poisson_logLinear_nonvacuity :
    IsMinOn (poissonCanonicalGLM.negLogLik poissonExampleDesign poissonExampleResponse)
      Set.univ poissonExampleMLE ∧
      ∑ i : Fin 2, poissonCanonicalGLM.meanFn ((poissonExampleDesign *ᵥ poissonExampleMLE) i) =
        ∑ i : Fin 2, poissonExampleResponse i := by
  have hmin :
      IsMinOn (poissonCanonicalGLM.negLogLik poissonExampleDesign poissonExampleResponse)
        Set.univ poissonExampleMLE := by
    rw [isMinOn_negLogLik_iff_normalEq]
    ext k
    fin_cases k <;>
      simp [poissonExampleDesign, poissonExampleResponse, poissonExampleMLE,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  have hsum := poissonGLM_sum_mean_eq_sum_response poissonExampleDesign poissonExampleResponse
    ⟨0, fun i ↦ by fin_cases i <;> rfl⟩ hmin
  exact ⟨hmin, hsum⟩

end PaperLib.Statistics.GeneralizedLinear
