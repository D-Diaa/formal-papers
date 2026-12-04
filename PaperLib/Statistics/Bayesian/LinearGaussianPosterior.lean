/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.ReversibleDiffusion.Basic
public import PaperLib.Statistics.Bayesian.AnisotropicGaussian
public import TauCeti.Probability.Distributions.Gaussian.Density

import TauCeti.MeasureTheory.Integral.Bind

/-!
# Linear-Gaussian Bayesian Posteriors, Score Identities, and Coupled Noise Annealing

Formalization under standard Lean axioms for finite-dimensional linear-Gaussian inverse problems
$Y = A X + \eta W$ with $X \sim \pi_0$ and isotropic Gaussian noise
$W \sim \mathcal{N}(0, I_\kappa)$:

1. **Isotropic Gaussian covariance, potential, and likelihood**:
   `isotropicGaussianCovariance`, `linearGaussianPotential`, and `linearGaussianLikelihood`, with
   positive-(semi)definiteness, explicit inverse and determinant, closed-form Gaussian density, and
   reduction to `anisotropicGaussianPotential` and `anisotropicGaussianLikelihood`.
2. **Observation kernel, marginal, posterior measure, and Bayes score identity**:
   `linearGaussianObservationKernel`, `linearGaussianMarginal`, `linearGaussianMarginalDensity`,
   `linearGaussianPosterior`, `linearGaussianPosteriorKernel`, `linearGaussianPosteriorDensity`,
   the Lebesgue-density Bayes rule `linearGaussianPosterior_eq_withDensity`, and the exact score
   identity `eucGrad_log_linearGaussianPosteriorDensity`.
3. **Gaussian smoothing and coupled Gaussian noise annealing**:
   `gaussianSmoothedMeasure`, `gaussianSmoothedDensity`, `gaussianAnnealingKernel`, and the
   coupled noise-annealing identities `gaussianAnnealingKernel_comp_observationKernel` and
   `gaussianAnnealingKernel_comp_marginal`.

## Main definitions

* `ProbabilityTheory.isotropicGaussianCovariance`: isotropic covariance $\eta^2 I_\kappa$.
* `ProbabilityTheory.linearGaussianPotential`: negative log-likelihood potential
  $\|y - A x\|^2 / (2 \eta^2)$.
* `ProbabilityTheory.linearGaussianLikelihood`: normalized Gaussian likelihood density
  $\mathcal{N}(y \mid A x, \eta^2 I_\kappa)$.
* `ProbabilityTheory.linearGaussianObservationKernel`,
  `ProbabilityTheory.linearGaussianMarginal`,
  `ProbabilityTheory.linearGaussianMarginalDensity`: observation Markov kernel, marginal law,
  and marginal Lebesgue density.
* `ProbabilityTheory.linearGaussianPosterior`,
  `ProbabilityTheory.linearGaussianPosteriorKernel`,
  `ProbabilityTheory.linearGaussianPosteriorDensity`: linear-Gaussian Gibbs posterior, posterior
  Markov kernel, and Lebesgue posterior density.
* `ProbabilityTheory.gaussianSmoothedMeasure`, `ProbabilityTheory.gaussianSmoothedDensity`,
  `ProbabilityTheory.gaussianAnnealingKernel`: Gaussian smoothing and noise-annealing kernel.

## Main results

* `ProbabilityTheory.isotropicGaussianCovariance_posSemidef`,
  `ProbabilityTheory.isotropicGaussianCovariance_posDef`,
  `ProbabilityTheory.isotropicGaussianCovariance_inv`,
  `ProbabilityTheory.isotropicGaussianCovariance_det`.
* `ProbabilityTheory.linearGaussianPotential_eq_anisotropicGaussianPotential`,
  `ProbabilityTheory.linearGaussianLikelihood_eq_const_mul_exp`,
  `ProbabilityTheory.linearGaussianLikelihood_eq_const_mul_anisotropicGaussianLikelihood`.
* `ProbabilityTheory.linearGaussianPosterior_eq_withDensity`: Lebesgue-density Bayes rule.
* `ProbabilityTheory.eucGrad_linearGaussianPotential`,
  `ProbabilityTheory.eucGrad_log_linearGaussianPosteriorDensity`: exact Bayes score identity.
* `ProbabilityTheory.gaussianSmoothedMeasure_zero`,
  `ProbabilityTheory.gaussianSmoothedMeasure_eq_map_add`,
  `ProbabilityTheory.gaussianAnnealingKernel_comp_observationKernel`,
  `ProbabilityTheory.gaussianAnnealingKernel_comp_marginal`: smoothing and coupled annealing laws.

## References

* A. M. Stuart, *Inverse problems: A Bayesian perspective*, Acta Numerica **19** (2010),
  451–559, doi:10.1017/S0962492910000061.
* B. Efron, *Tweedie's formula and selection bias*, J. Amer. Statist. Assoc. **106** (2011),
  no. 496, 1602–1614, doi:10.1198/jasa.2011.tm11181.
* A. Gelman, J. B. Carlin, H. S. Stern, and D. B. Rubin, *Bayesian Data Analysis*,
  Chapman & Hall/CRC, 1995, doi:10.1201/9780429258411.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  ISBN 978-3-030-61871-1, doi:10.1007/978-3-030-61871-1.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal Matrix NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Isotropic Covariance, Linear-Gaussian Potential, and Likelihood -/

section IsotropicCovariance

variable {κ : Type*} [DecidableEq κ]

/-- The isotropic Gaussian covariance matrix $\eta^2 I_\kappa$ on $\mathbb{R}^\kappa$. -/
@[expose]
noncomputable def isotropicGaussianCovariance (η : ℝ) : Matrix κ κ ℝ :=
  η ^ 2 • (1 : Matrix κ κ ℝ)

/-- Definitional unfolding of `ProbabilityTheory.isotropicGaussianCovariance`. -/
theorem isotropicGaussianCovariance_def (η : ℝ) :
    isotropicGaussianCovariance (κ := κ) η = η ^ 2 • (1 : Matrix κ κ ℝ) := rfl

/-- Entrywise evaluation of `ProbabilityTheory.isotropicGaussianCovariance`. -/
@[simp, grind =]
theorem isotropicGaussianCovariance_apply (η : ℝ) (i j : κ) :
    isotropicGaussianCovariance η i j = if i = j then η ^ 2 else 0 := by
  rw [isotropicGaussianCovariance_def, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- `ProbabilityTheory.isotropicGaussianCovariance` is positive semidefinite for all `η : ℝ`. -/
theorem isotropicGaussianCovariance_posSemidef (η : ℝ) :
    (isotropicGaussianCovariance (κ := κ) η).PosSemidef := by
  rw [isotropicGaussianCovariance_def]
  exact Matrix.PosSemidef.one.smul (sq_nonneg η)

/-- `ProbabilityTheory.isotropicGaussianCovariance` is positive definite whenever `η ≠ 0`. -/
theorem isotropicGaussianCovariance_posDef {η : ℝ} (hη : η ≠ 0) :
    (isotropicGaussianCovariance (κ := κ) η).PosDef := by
  rw [isotropicGaussianCovariance_def]
  exact Matrix.PosDef.one.smul (sq_pos_of_ne_zero hη)

/-- Explicit inverse of `ProbabilityTheory.isotropicGaussianCovariance` for `η ≠ 0`. -/
theorem isotropicGaussianCovariance_inv [Fintype κ] {η : ℝ} (hη : η ≠ 0) :
    (isotropicGaussianCovariance (κ := κ) η)⁻¹ = (η ^ 2)⁻¹ • (1 : Matrix κ κ ℝ) := by
  rw [isotropicGaussianCovariance_def]
  simpa [Units.smul_def] using Matrix.inv_smul' (1 : Matrix κ κ ℝ)
    (Units.mk0 (η ^ 2) (pow_ne_zero 2 hη)) (by simp : IsUnit (1 : Matrix κ κ ℝ).det)

/-- Explicit determinant of `ProbabilityTheory.isotropicGaussianCovariance`. -/
theorem isotropicGaussianCovariance_det [Fintype κ] (η : ℝ) :
    (isotropicGaussianCovariance (κ := κ) η).det = (η ^ 2) ^ Fintype.card κ := by
  rw [isotropicGaussianCovariance_def, Matrix.det_smul, Matrix.det_one, mul_one]

end IsotropicCovariance

section PotentialAndLikelihood

private lemma toEuclideanLin_one_apply {κ : Type*} [Fintype κ] [DecidableEq κ]
    (v : EuclideanSpace ℝ κ) :
    (1 : Matrix κ κ ℝ).toEuclideanLin v = v := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]
  rfl

section Potential

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The linear-Gaussian negative log-likelihood potential
$\Phi_{A, \eta, y}(x) = \|y - A x\|^2 / (2 \eta^2)$. -/
@[expose]
noncomputable def linearGaussianPotential (A : Matrix κ ι ℝ) (η : ℝ)
    (y : EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ‖y - Matrix.toEuclideanLin A x‖ ^ 2 / (2 * η ^ 2)

/-- Definitional unfolding of `ProbabilityTheory.linearGaussianPotential`. -/
theorem linearGaussianPotential_def (A : Matrix κ ι ℝ) (η : ℝ) (y : EuclideanSpace ℝ κ) :
    linearGaussianPotential A η y =
      fun x ↦ ‖y - Matrix.toEuclideanLin A x‖ ^ 2 / (2 * η ^ 2) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.linearGaussianPotential`. -/
@[simp, grind =]
theorem linearGaussianPotential_apply (A : Matrix κ ι ℝ) (η : ℝ)
    (y : EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) :
    linearGaussianPotential A η y x = ‖y - Matrix.toEuclideanLin A x‖ ^ 2 / (2 * η ^ 2) := rfl

/-- Agreement of `ProbabilityTheory.linearGaussianPotential` with
`ProbabilityTheory.anisotropicGaussianPotential` at isotropic covariance $\eta^2 I_\kappa$. -/
theorem linearGaussianPotential_eq_anisotropicGaussianPotential [DecidableEq κ]
    {η : ℝ} (hη : η ≠ 0) (A : Matrix κ ι ℝ) (y : EuclideanSpace ℝ κ)
    (x : EuclideanSpace ℝ ι) :
    linearGaussianPotential A η y x =
      anisotropicGaussianPotential (isotropicGaussianCovariance η)
        (Matrix.toEuclideanLin A) y x := by
  rw [isotropicGaussianCovariance_def, anisotropicGaussianPotential_smul_one hη,
    linearGaussianPotential_apply]

/-- Nonnegativity of `ProbabilityTheory.linearGaussianPotential`. -/
theorem linearGaussianPotential_nonneg (A : Matrix κ ι ℝ) (η : ℝ)
    (y : EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) :
    0 ≤ linearGaussianPotential A η y x := by
  rw [linearGaussianPotential_apply]
  positivity

/-- Continuity of `ProbabilityTheory.linearGaussianPotential` in the latent variable `x`. -/
theorem continuous_linearGaussianPotential (A : Matrix κ ι ℝ) (η : ℝ)
    (y : EuclideanSpace ℝ κ) : Continuous (linearGaussianPotential A η y) := by
  rw [linearGaussianPotential_def]
  have hA : Continuous (Matrix.toEuclideanLin A) :=
    (Matrix.toEuclideanLin A).continuous_of_finiteDimensional
  exact (((continuous_const.sub hA).norm).pow 2).div_const _

/-- Measurability of `ProbabilityTheory.linearGaussianPotential` in the latent variable `x`. -/
theorem measurable_linearGaussianPotential (A : Matrix κ ι ℝ) (η : ℝ)
    (y : EuclideanSpace ℝ κ) : Measurable (linearGaussianPotential A η y) :=
  (continuous_linearGaussianPotential A η y).measurable

end Potential

section Likelihood

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The normalized linear-Gaussian observation likelihood density
$x \mapsto \mathcal{N}(y \mid A x, \eta^2 I_\kappa)$. -/
@[expose]
noncomputable def linearGaussianLikelihood (A : Matrix κ ι ℝ) (η : ℝ)
    (y : EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) : ℝ :=
  multivariateGaussianPDFReal (Matrix.toEuclideanLin A x) (isotropicGaussianCovariance η) y

/-- Definitional unfolding of `ProbabilityTheory.linearGaussianLikelihood`. -/
theorem linearGaussianLikelihood_def (A : Matrix κ ι ℝ) (η : ℝ) (y : EuclideanSpace ℝ κ) :
    linearGaussianLikelihood A η y =
      fun x ↦ multivariateGaussianPDFReal (Matrix.toEuclideanLin A x)
        (isotropicGaussianCovariance η) y := rfl

/-- Pointwise evaluation of `ProbabilityTheory.linearGaussianLikelihood`. -/
@[simp, grind =]
theorem linearGaussianLikelihood_apply (A : Matrix κ ι ℝ) (η : ℝ)
    (y : EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) :
    linearGaussianLikelihood A η y x =
      multivariateGaussianPDFReal (Matrix.toEuclideanLin A x)
        (isotropicGaussianCovariance η) y := rfl

/-- Closed-form exponential representation of `ProbabilityTheory.linearGaussianLikelihood`
for `0 < η`. -/
theorem linearGaussianLikelihood_eq_const_mul_exp {η : ℝ} (hη : 0 < η)
    (A : Matrix κ ι ℝ) (y : EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) :
    linearGaussianLikelihood A η y x =
      (2 * Real.pi * η ^ 2) ^ (-(Fintype.card κ : ℝ) / 2) *
        Real.exp (-linearGaussianPotential A η y x) := by
  rw [linearGaussianLikelihood_apply, multivariateGaussianPDFReal_def]
  dsimp only
  rw [isotropicGaussianCovariance_det, isotropicGaussianCovariance_inv hη.ne',
    map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply, inner_smul_right,
    real_inner_self_eq_norm_sq, linearGaussianPotential_apply]
  have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη
  have hdet_rpow : ((η ^ 2) ^ Fintype.card κ) ^ (-(1 : ℝ) / 2) =
      (η ^ 2) ^ (-(Fintype.card κ : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hη2.le]
    congr 1
    ring
  have hpref : (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) *
      (η ^ 2) ^ (-(Fintype.card κ : ℝ) / 2) =
      (2 * Real.pi * η ^ 2) ^ (-(Fintype.card κ : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) hη2.le]
  rw [hdet_rpow, hpref]
  congr 2
  field_simp [hη.ne']

/-- Nonnegativity of `ProbabilityTheory.linearGaussianLikelihood`. -/
theorem linearGaussianLikelihood_nonneg (A : Matrix κ ι ℝ) (η : ℝ)
    (y : EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) :
    0 ≤ linearGaussianLikelihood A η y x := by
  rw [linearGaussianLikelihood_apply]
  exact multivariateGaussianPDFReal_nonneg _ _ _

/-- Strict positivity of `ProbabilityTheory.linearGaussianLikelihood` for `0 < η`. -/
theorem linearGaussianLikelihood_pos {η : ℝ} (hη : 0 < η) (A : Matrix κ ι ℝ)
    (y : EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) :
    0 < linearGaussianLikelihood A η y x := by
  rw [linearGaussianLikelihood_eq_const_mul_exp hη]
  positivity

/-- Continuity of `ProbabilityTheory.linearGaussianLikelihood` in `x` for `0 < η`. -/
theorem continuous_linearGaussianLikelihood {η : ℝ} (hη : 0 < η) (A : Matrix κ ι ℝ)
    (y : EuclideanSpace ℝ κ) : Continuous (linearGaussianLikelihood A η y) := by
  have heq : linearGaussianLikelihood A η y =
      fun x ↦ (2 * Real.pi * η ^ 2) ^ (-(Fintype.card κ : ℝ) / 2) *
        Real.exp (-linearGaussianPotential A η y x) :=
    funext fun x ↦ linearGaussianLikelihood_eq_const_mul_exp hη A y x
  rw [heq]
  exact continuous_const.mul
    (Real.continuous_exp.comp (continuous_linearGaussianPotential A η y).neg)

/-- Measurability of `ProbabilityTheory.linearGaussianLikelihood` in `x`. -/
theorem measurable_linearGaussianLikelihood (A : Matrix κ ι ℝ) (η : ℝ)
    (y : EuclideanSpace ℝ κ) : Measurable (linearGaussianLikelihood A η y) := by
  rw [linearGaussianLikelihood_def]
  have hA : Continuous (Matrix.toEuclideanLin A) :=
    (Matrix.toEuclideanLin A).continuous_of_finiteDimensional
  have hS : Continuous (Matrix.toEuclideanLin (isotropicGaussianCovariance (κ := κ) η)⁻¹) :=
    (Matrix.toEuclideanLin
      (isotropicGaussianCovariance (κ := κ) η)⁻¹).continuous_of_finiteDimensional
  have hlin : Continuous (fun x : EuclideanSpace ℝ ι ↦
      (isotropicGaussianCovariance η)⁻¹.toEuclideanLin (y - Matrix.toEuclideanLin A x)) :=
    hS.comp (continuous_const.sub hA)
  have hquad : Continuous (fun x : EuclideanSpace ℝ ι ↦
      -⟪y - Matrix.toEuclideanLin A x,
        (isotropicGaussianCovariance η)⁻¹.toEuclideanLin (y - Matrix.toEuclideanLin A x)⟫ / 2) :=
    ((continuous_const.sub hA).inner hlin).neg.div_const 2
  have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦
      multivariateGaussianPDFReal (Matrix.toEuclideanLin A x)
        (isotropicGaussianCovariance η) y) := by
    simp only [multivariateGaussianPDFReal_def]
    exact continuous_const.mul (Real.continuous_exp.comp hquad)
  exact hcont.measurable

/-- Proportional relation between `ProbabilityTheory.linearGaussianLikelihood` and
`ProbabilityTheory.anisotropicGaussianLikelihood` for `0 < η`. -/
theorem linearGaussianLikelihood_eq_const_mul_anisotropicGaussianLikelihood {η : ℝ} (hη : 0 < η)
    (A : Matrix κ ι ℝ) (y : EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) :
    linearGaussianLikelihood A η y x =
      (2 * Real.pi * η ^ 2) ^ (-(Fintype.card κ : ℝ) / 2) *
        anisotropicGaussianLikelihood (isotropicGaussianCovariance η)
          (Matrix.toEuclideanLin A) y x := by
  rw [linearGaussianLikelihood_eq_const_mul_exp hη,
    linearGaussianPotential_eq_anisotropicGaussianPotential hη.ne',
    anisotropicGaussianLikelihood_apply]

end Likelihood

end PotentialAndLikelihood

/-! ### 2. Observation Kernel, Marginal, Posterior, and Bayes Score Identity -/

section PosteriorAndMarginal

section PosteriorMeasure

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The linear-Gaussian Gibbs posterior measure
$\pi_{A, \eta, y} = \mathrm{gibbsPosterior}(\pi_0, \Phi_{A, \eta, y})$. -/
@[expose]
noncomputable def linearGaussianPosterior (π₀ : Measure (EuclideanSpace ℝ ι))
    (A : Matrix κ ι ℝ) (η : ℝ) (y : EuclideanSpace ℝ κ) : Measure (EuclideanSpace ℝ ι) :=
  gibbsPosterior π₀ (linearGaussianPotential A η y)

/-- Definitional unfolding of `ProbabilityTheory.linearGaussianPosterior`. -/
theorem linearGaussianPosterior_def (π₀ : Measure (EuclideanSpace ℝ ι))
    (A : Matrix κ ι ℝ) (η : ℝ) (y : EuclideanSpace ℝ κ) :
    linearGaussianPosterior π₀ A η y = gibbsPosterior π₀ (linearGaussianPotential A η y) := rfl

/-- Set evaluation of `ProbabilityTheory.linearGaussianPosterior` on measurable sets. -/
theorem linearGaussianPosterior_apply (π₀ : Measure (EuclideanSpace ℝ ι))
    (A : Matrix κ ι ℝ) (η : ℝ) (y : EuclideanSpace ℝ κ)
    {s : Set (EuclideanSpace ℝ ι)} (hs : MeasurableSet s) :
    linearGaussianPosterior π₀ A η y s =
      ∫⁻ x in s, ENNReal.ofReal (gibbsDensity π₀ (linearGaussianPotential A η y) x) ∂π₀ := by
  rw [linearGaussianPosterior_def, gibbsPosterior_apply π₀ _ hs]

/-- Reduction of `ProbabilityTheory.linearGaussianPosterior` to the anisotropic Gaussian
Gibbs posterior at isotropic covariance $\eta^2 I_\kappa$ for `η ≠ 0`. -/
theorem linearGaussianPosterior_eq_gibbsPosterior_anisotropic [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) (A : Matrix κ ι ℝ) {η : ℝ} (hη : η ≠ 0)
    (y : EuclideanSpace ℝ κ) :
    linearGaussianPosterior π₀ A η y =
      gibbsPosterior π₀ (anisotropicGaussianPotential (isotropicGaussianCovariance η)
        (Matrix.toEuclideanLin A) y) := by
  rw [linearGaussianPosterior_def]
  congr 1
  exact funext fun x ↦ linearGaussianPotential_eq_anisotropicGaussianPotential hη A y x

/-- `ProbabilityTheory.linearGaussianPosterior` is a probability measure for any probability
prior `π₀` and `η ≠ 0`. -/
theorem isProbabilityMeasure_linearGaussianPosterior (π₀ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure π₀] (A : Matrix κ ι ℝ) {η : ℝ} (hη : η ≠ 0)
    (y : EuclideanSpace ℝ κ) :
    IsProbabilityMeasure (linearGaussianPosterior π₀ A η y) := by
  classical
  rw [linearGaussianPosterior_eq_gibbsPosterior_anisotropic π₀ A hη y]
  exact isProbabilityMeasure_gibbsPosterior_anisotropicGaussianPotential
    (isotropicGaussianCovariance_posSemidef η)
    (Matrix.toEuclideanLin A).continuous_of_finiteDimensional.measurable y

end PosteriorMeasure

section KernelMarginalDensity

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The linear-Gaussian observation Markov kernel
$x \mapsto \mathcal{N}(A x, \eta^2 I_\kappa)$. -/
@[expose]
noncomputable def linearGaussianObservationKernel (A : Matrix κ ι ℝ) (η : ℝ) :
    Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ) where
  toFun x := multivariateGaussian (Matrix.toEuclideanLin A x) (isotropicGaussianCovariance η)
  measurable' :=
    measurable_multivariateGaussian.comp
      ((Matrix.toEuclideanLin A).continuous_of_finiteDimensional.measurable.prodMk measurable_const)

/-- Definitional unfolding of `ProbabilityTheory.linearGaussianObservationKernel`. -/
theorem linearGaussianObservationKernel_def (A : Matrix κ ι ℝ) (η : ℝ) :
    (linearGaussianObservationKernel A η :
        EuclideanSpace ℝ ι → Measure (EuclideanSpace ℝ κ)) =
      fun x ↦ multivariateGaussian (Matrix.toEuclideanLin A x)
        (isotropicGaussianCovariance η) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.linearGaussianObservationKernel`. -/
@[simp, grind =]
theorem linearGaussianObservationKernel_apply (A : Matrix κ ι ℝ) (η : ℝ)
    (x : EuclideanSpace ℝ ι) :
    linearGaussianObservationKernel A η x =
      multivariateGaussian (Matrix.toEuclideanLin A x) (isotropicGaussianCovariance η) := rfl

/-- `ProbabilityTheory.linearGaussianObservationKernel` is a Markov kernel. -/
instance instIsMarkovKernelLinearGaussianObservationKernel (A : Matrix κ ι ℝ) (η : ℝ) :
    IsMarkovKernel (linearGaussianObservationKernel A η) :=
  ⟨fun _ ↦ by rw [linearGaussianObservationKernel_apply]; infer_instance⟩

/-- The marginal observation law $\nu_{\pi_0, A, \eta} = K_{A, \eta} \circ_m \pi_0$ of
$Y = A X + \eta W$ when $X \sim \pi_0$ and $W \sim \mathcal{N}(0, I_\kappa)$ independently. -/
@[expose]
noncomputable def linearGaussianMarginal (π₀ : Measure (EuclideanSpace ℝ ι))
    (A : Matrix κ ι ℝ) (η : ℝ) : Measure (EuclideanSpace ℝ κ) :=
  linearGaussianObservationKernel A η ∘ₘ π₀

/-- Definitional unfolding of `ProbabilityTheory.linearGaussianMarginal`. -/
theorem linearGaussianMarginal_def (π₀ : Measure (EuclideanSpace ℝ ι))
    (A : Matrix κ ι ℝ) (η : ℝ) :
    linearGaussianMarginal π₀ A η = linearGaussianObservationKernel A η ∘ₘ π₀ := rfl

/-- Set evaluation of `ProbabilityTheory.linearGaussianMarginal` on measurable sets. -/
theorem linearGaussianMarginal_apply (π₀ : Measure (EuclideanSpace ℝ ι))
    (A : Matrix κ ι ℝ) (η : ℝ) {s : Set (EuclideanSpace ℝ κ)} (hs : MeasurableSet s) :
    linearGaussianMarginal π₀ A η s =
      ∫⁻ x, multivariateGaussian (Matrix.toEuclideanLin A x)
        (isotropicGaussianCovariance η) s ∂π₀ := by
  rw [linearGaussianMarginal_def,
    Measure.bind_apply hs (linearGaussianObservationKernel A η).measurable.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [linearGaussianObservationKernel_apply]

/-- `ProbabilityTheory.linearGaussianMarginal` is a probability measure whenever the prior
`π₀` is a probability measure. -/
instance isProbabilityMeasure_linearGaussianMarginal (π₀ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure π₀] (A : Matrix κ ι ℝ) (η : ℝ) :
    IsProbabilityMeasure (linearGaussianMarginal π₀ A η) := by
  rw [linearGaussianMarginal_def]
  infer_instance

/-- The marginal observation density
$p_Y(y) = \int p(x)\, \mathcal{N}(y \mid A x, \eta^2 I_\kappa)\,dx$
associated with a Lebesgue prior density `p`. -/
@[expose]
noncomputable def linearGaussianMarginalDensity (p : EuclideanSpace ℝ ι → ℝ)
    (A : Matrix κ ι ℝ) (η : ℝ) (y : EuclideanSpace ℝ κ) : ℝ :=
  ∫ x, p x * linearGaussianLikelihood A η y x

/-- Definitional unfolding of `ProbabilityTheory.linearGaussianMarginalDensity`. -/
theorem linearGaussianMarginalDensity_def (p : EuclideanSpace ℝ ι → ℝ)
    (A : Matrix κ ι ℝ) (η : ℝ) :
    linearGaussianMarginalDensity p A η =
      fun y ↦ ∫ x, p x * linearGaussianLikelihood A η y x := rfl

/-- Pointwise evaluation of `ProbabilityTheory.linearGaussianMarginalDensity`. -/
@[simp, grind =]
theorem linearGaussianMarginalDensity_apply (p : EuclideanSpace ℝ ι → ℝ)
    (A : Matrix κ ι ℝ) (η : ℝ) (y : EuclideanSpace ℝ κ) :
    linearGaussianMarginalDensity p A η y =
      ∫ x, p x * linearGaussianLikelihood A η y x := rfl

/-- Nonnegativity of `ProbabilityTheory.linearGaussianMarginalDensity` for nonnegative `p`. -/
theorem linearGaussianMarginalDensity_nonneg {p : EuclideanSpace ℝ ι → ℝ}
    (hp : ∀ x, 0 ≤ p x) (A : Matrix κ ι ℝ) (η : ℝ) (y : EuclideanSpace ℝ κ) :
    0 ≤ linearGaussianMarginalDensity p A η y := by
  rw [linearGaussianMarginalDensity_apply]
  exact integral_nonneg fun x ↦ mul_nonneg (hp x) (linearGaussianLikelihood_nonneg A η y x)

/-- The linear-Gaussian Bayesian posterior Markov kernel obtained by specializing
`ProbabilityTheory.anisotropicGibbsPosteriorKernel` to isotropic covariance $\eta^2 I_\kappa$
and linear forward map $A$. -/
@[expose]
noncomputable def linearGaussianPosteriorKernel (π₀ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure π₀] (A : Matrix κ ι ℝ) (η : ℝ) :
    Kernel (EuclideanSpace ℝ κ) (EuclideanSpace ℝ ι) :=
  anisotropicGibbsPosteriorKernel π₀ (isotropicGaussianCovariance_posSemidef η)
    (Matrix.toEuclideanLin A).continuous_of_finiteDimensional.measurable

/-- Definitional unfolding of `ProbabilityTheory.linearGaussianPosteriorKernel`. -/
theorem linearGaussianPosteriorKernel_def (π₀ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure π₀] (A : Matrix κ ι ℝ) (η : ℝ) :
    linearGaussianPosteriorKernel π₀ A η =
      anisotropicGibbsPosteriorKernel π₀ (isotropicGaussianCovariance_posSemidef η)
        (Matrix.toEuclideanLin A).continuous_of_finiteDimensional.measurable := rfl

/-- Pointwise evaluation of `ProbabilityTheory.linearGaussianPosteriorKernel` for `η ≠ 0`. -/
theorem linearGaussianPosteriorKernel_apply (π₀ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure π₀] (A : Matrix κ ι ℝ) {η : ℝ} (hη : η ≠ 0)
    (y : EuclideanSpace ℝ κ) :
    linearGaussianPosteriorKernel π₀ A η y = linearGaussianPosterior π₀ A η y := by
  rw [linearGaussianPosteriorKernel_def, anisotropicGibbsPosteriorKernel_apply,
    linearGaussianPosterior_eq_gibbsPosterior_anisotropic π₀ A hη y]

/-- `ProbabilityTheory.linearGaussianPosteriorKernel` is a Markov kernel. -/
instance instIsMarkovKernelLinearGaussianPosteriorKernel (π₀ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure π₀] (A : Matrix κ ι ℝ) (η : ℝ) :
    IsMarkovKernel (linearGaussianPosteriorKernel π₀ A η) := by
  rw [linearGaussianPosteriorKernel_def]
  infer_instance

/-- The Lebesgue Bayes posterior density
$p(x \mid y) = p(x)\,\mathcal{N}(y \mid A x, \eta^2 I_\kappa) / p_Y(y)$. -/
@[expose]
noncomputable def linearGaussianPosteriorDensity (p : EuclideanSpace ℝ ι → ℝ)
    (A : Matrix κ ι ℝ) (η : ℝ) (y : EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) : ℝ :=
  p x * linearGaussianLikelihood A η y x / linearGaussianMarginalDensity p A η y

/-- Definitional unfolding of `ProbabilityTheory.linearGaussianPosteriorDensity`. -/
theorem linearGaussianPosteriorDensity_def (p : EuclideanSpace ℝ ι → ℝ)
    (A : Matrix κ ι ℝ) (η : ℝ) (y : EuclideanSpace ℝ κ) :
    linearGaussianPosteriorDensity p A η y =
      fun x ↦ p x * linearGaussianLikelihood A η y x /
        linearGaussianMarginalDensity p A η y := rfl

/-- Pointwise evaluation of `ProbabilityTheory.linearGaussianPosteriorDensity`. -/
@[simp, grind =]
theorem linearGaussianPosteriorDensity_apply (p : EuclideanSpace ℝ ι → ℝ)
    (A : Matrix κ ι ℝ) (η : ℝ) (y : EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) :
    linearGaussianPosteriorDensity p A η y x =
      p x * linearGaussianLikelihood A η y x / linearGaussianMarginalDensity p A η y := rfl

/-- **Lebesgue-density Bayes rule for linear-Gaussian posteriors**: if the prior has
integrable nonnegative Lebesgue density `p` and the marginal observation density at `y` is
strictly positive with `0 < η`, then `linearGaussianPosterior` has Lebesgue density
`linearGaussianPosteriorDensity`. -/
theorem linearGaussianPosterior_eq_withDensity {π₀ : Measure (EuclideanSpace ℝ ι)}
    {p : EuclideanSpace ℝ ι → ℝ} (hπ₀ : π₀ = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (hp_nn : ∀ x, 0 ≤ p x) (hp_int : Integrable p volume)
    (A : Matrix κ ι ℝ) {η : ℝ} (hη : 0 < η) (y : EuclideanSpace ℝ κ)
    (hZ_pos : 0 < linearGaussianMarginalDensity p A η y) :
    linearGaussianPosterior π₀ A η y =
      volume.withDensity (fun x ↦ ENNReal.ofReal (linearGaussianPosteriorDensity p A η y x)) := by
  let c : ℝ := (2 * Real.pi * η ^ 2) ^ (-(Fintype.card κ : ℝ) / 2)
  have hc_pos : 0 < c := by positivity
  have hp_aem : AEMeasurable (fun x ↦ ENNReal.ofReal (p x)) volume :=
    hp_int.aemeasurable.ennreal_ofReal
  have hp_lt_top : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ ι)), ENNReal.ofReal (p x) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  -- Step 1: relate the Gibbs partition constant to the marginal observation density.
  have hpart : gibbsPartition π₀ (linearGaussianPotential A η y) =
      ∫ x, p x * Real.exp (-linearGaussianPotential A η y x) := by
    rw [gibbsPartition_eq_integral, hπ₀,
      integral_withDensity_eq_integral_toReal_smul₀ hp_aem hp_lt_top]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hp_nn x), smul_eq_mul]
  have hmarg : linearGaussianMarginalDensity p A η y =
      c * gibbsPartition π₀ (linearGaussianPotential A η y) := by
    rw [linearGaussianMarginalDensity_apply, hpart, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [linearGaussianLikelihood_eq_const_mul_exp hη]
    ring
  have hpart_pos : 0 < gibbsPartition π₀ (linearGaussianPotential A η y) := by
    nlinarith
  -- Step 2: combine the prior and Gibbs Radon-Nikodym densities over `volume`.
  have hgd_meas : Measurable (fun x ↦
      ENNReal.ofReal (gibbsDensity π₀ (linearGaussianPotential A η y) x)) :=
    (measurable_gibbsDensity π₀ (measurable_linearGaussianPotential A η y)).ennreal_ofReal
  have hpost : linearGaussianPosterior π₀ A η y =
      π₀.withDensity (fun x ↦
        ENNReal.ofReal (gibbsDensity π₀ (linearGaussianPotential A η y) x)) := by
    rw [linearGaussianPosterior_def, gibbsPosterior_def, weightedGibbsPosterior_def]
    congr 1
    ext x
    rw [gibbsDensity_def]
  have hwd : (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))).withDensity
      (fun x ↦ ENNReal.ofReal (gibbsDensity π₀ (linearGaussianPotential A η y) x)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (p x) *
        ENNReal.ofReal (gibbsDensity π₀ (linearGaussianPotential A η y) x)) := by
    rw [← withDensity_mul₀ hp_aem hgd_meas.aemeasurable]
    rfl
  -- Step 3: match the combined density pointwise with `linearGaussianPosteriorDensity`.
  rw [hpost]
  conv_lhs => arg 1; rw [hπ₀]
  rw [hwd]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [gibbsDensity_apply, ← ENNReal.ofReal_mul (hp_nn x)]
  congr 1
  rw [linearGaussianPosteriorDensity_apply, linearGaussianLikelihood_eq_const_mul_exp hη, hmarg]
  have hpart_ne : gibbsPartition π₀ (linearGaussianPotential A η y) ≠ 0 := hpart_pos.ne'
  have hc_ne : c ≠ 0 := hc_pos.ne'
  field_simp [hpart_ne, hc_ne]
  simp only [c, neg_div]

end KernelMarginalDensity

end PosteriorAndMarginal

/-! ### 3. Exact Euclidean Gradient and Bayes Posterior Score Identity -/

section PosteriorScore

variable {d m : ℕ}

private lemma inner_toEuclideanLin_transpose (A : Matrix (Fin m) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, Matrix.toEuclideanLin A v⟫ = ⟪Matrix.toEuclideanLin Aᵀ u, v⟫ := by
  have hadj : Matrix.toEuclideanLin Aᵀ = (Matrix.toEuclideanLin A).adjoint := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
  rw [hadj, LinearMap.adjoint_inner_left]

private lemma hasFDerivAt_linearGaussianPotential (A : Matrix (Fin m) (Fin d) ℝ)
    {η : ℝ} (hη : η ≠ 0) (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (linearGaussianPotential A η y)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)))
        (-(η ^ 2)⁻¹ • Matrix.toEuclideanLin Aᵀ (y - Matrix.toEuclideanLin A x))) x := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hsub := (hasFDerivAt_const y x).sub L.hasFDerivAt
  have hnorm := hsub.norm_sq
  have hdiv := hnorm.const_mul (2 * η ^ 2)⁻¹
  have hfun : linearGaussianPotential A η y =
      fun z ↦ (2 * η ^ 2)⁻¹ * ‖((fun _ : EuclideanSpace ℝ (Fin d) ↦ y) - ⇑L) z‖ ^ 2 := by
    ext z
    rw [linearGaussianPotential_apply, div_eq_inv_mul]
    rfl
  rw [hfun]
  have hderiv :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)))
          (-(η ^ 2)⁻¹ • Matrix.toEuclideanLin Aᵀ (y - Matrix.toEuclideanLin A x)) =
        (2 * η ^ 2)⁻¹ • (2 : ℕ) •
          ((innerSL ℝ (((fun _ : EuclideanSpace ℝ (Fin d) ↦ y) - ⇑L) x)).comp
            ((0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) - L)) := by
    ext v
    simp [L, inner_toEuclideanLin_transpose]
    field_simp [hη]
    ring
  rw [hderiv]
  exact hdiv

/-- Exact Euclidean gradient of `ProbabilityTheory.linearGaussianPotential`:
$\nabla_x \Phi_{A, \eta, y}(x) = -\eta^{-2} A^\top (y - A x)$. -/
theorem eucGrad_linearGaussianPotential (A : Matrix (Fin m) (Fin d) ℝ)
    {η : ℝ} (hη : η ≠ 0) (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin d)) :
    eucGrad (linearGaussianPotential A η y) x =
      -(η ^ 2)⁻¹ • Matrix.toEuclideanLin Aᵀ (y - Matrix.toEuclideanLin A x) := by
  rw [eucGrad_def]
  dsimp only
  rw [(hasFDerivAt_linearGaussianPotential A hη y x).fderiv]
  simp

/-- **Bayes posterior score identity**: for a positive differentiable prior density `p`,
$\nabla_x \log p(x \mid y) = \nabla_x \log p(x) + \eta^{-2} A^\top (y - A x)$. -/
theorem eucGrad_log_linearGaussianPosteriorDensity {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (A : Matrix (Fin m) (Fin d) ℝ) {η : ℝ} (hη : 0 < η)
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin d))
    (hp_diff : DifferentiableAt ℝ p x) (hp_pos : 0 < p x)
    (hZ_pos : 0 < linearGaussianMarginalDensity p A η y) :
    eucGrad (fun z ↦ Real.log (linearGaussianPosteriorDensity p A η y z)) x =
      eucGrad (fun z ↦ Real.log (p z)) x +
        (η ^ 2)⁻¹ • Matrix.toEuclideanLin Aᵀ (y - Matrix.toEuclideanLin A x) := by
  let c : ℝ := (2 * Real.pi * η ^ 2) ^ (-(Fintype.card (Fin m) : ℝ) / 2)
  have hc_pos : 0 < c := by positivity
  let Z : ℝ := linearGaussianMarginalDensity p A η y
  -- Step 1: rewrite `log p(z | y)` near `x` as `log p(z) - Φ(z) + const`.
  have hlog_eq : (fun z ↦ Real.log (linearGaussianPosteriorDensity p A η y z)) =ᶠ[𝓝 x]
      fun z ↦ Real.log (p z) - linearGaussianPotential A η y z + Real.log (c / Z) := by
    filter_upwards [hp_diff.continuousAt.eventually (Ioi_mem_nhds hp_pos)] with z hz
    rw [linearGaussianPosteriorDensity_apply, linearGaussianLikelihood_eq_const_mul_exp hη]
    have hmul_pos : 0 < p z * (c * Real.exp (-linearGaussianPotential A η y z)) := by positivity
    rw [Real.log_div hmul_pos.ne' hZ_pos.ne',
      Real.log_mul hz.ne' (by positivity),
      Real.log_mul hc_pos.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_div hc_pos.ne' hZ_pos.ne']
    ring
  -- Step 2: differentiate using germ equality and substitute `∇Φ`.
  have hfderiv_eq :
      fderiv ℝ (fun z ↦ Real.log (linearGaussianPosteriorDensity p A η y z)) x =
        fderiv ℝ (fun z ↦ Real.log (p z) - linearGaussianPotential A η y z +
          Real.log (c / Z)) x := hlog_eq.fderiv_eq
  have hlogp_diff : DifferentiableAt ℝ (fun z ↦ Real.log (p z)) x :=
    hp_diff.log hp_pos.ne'
  have hpot_diff : DifferentiableAt ℝ (linearGaussianPotential A η y) x :=
    (hasFDerivAt_linearGaussianPotential A hη.ne' y x).differentiableAt
  have hfderiv_rhs :
      fderiv ℝ (fun z ↦ Real.log (p z) - linearGaussianPotential A η y z +
          Real.log (c / Z)) x =
        fderiv ℝ (fun z ↦ Real.log (p z)) x -
          fderiv ℝ (linearGaussianPotential A η y) x := by
    rw [fderiv_add_const]
    exact fderiv_sub hlogp_diff hpot_diff
  have hgrad_pot :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        (fderiv ℝ (linearGaussianPotential A η y) x) =
        eucGrad (linearGaussianPotential A η y) x := by
    rw [eucGrad_def]
  rw [eucGrad_def, eucGrad_def]
  dsimp only
  rw [hfderiv_eq, hfderiv_rhs, map_sub, hgrad_pot,
    eucGrad_linearGaussianPotential A hη.ne' y x, neg_smul, sub_neg_eq_add]

end PosteriorScore

/-! ### 4. Gaussian Smoothing and Coupled Gaussian Noise Annealing -/

section SmoothingAndAnnealing

private lemma charFun_multivariateGaussian_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    multivariateGaussian m S = (multivariateGaussian 0 S).map (fun w ↦ m + w) := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_map_const_add, charFun_multivariateGaussian hS,
    charFun_multivariateGaussian hS]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, ← Complex.exp_add,
    real_inner_comm m t]
  congr 1
  ring

private lemma multivariateGaussian_bind_multivariateGaussian {κ : Type*} [Fintype κ]
    [DecidableEq κ] (m : EuclideanSpace ℝ κ) {S₁ S₂ : Matrix κ κ ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    (multivariateGaussian m S₂).bind (fun y ↦ multivariateGaussian y S₁) =
      multivariateGaussian m (S₁ + S₂) := by
  have hK_meas : Measurable (fun y : EuclideanSpace ℝ κ ↦ multivariateGaussian y S₁) :=
    measurable_multivariateGaussian.comp (measurable_id.prodMk measurable_const)
  have hprob : IsProbabilityMeasure
      ((multivariateGaussian m S₂).bind (fun y ↦ multivariateGaussian y S₁)) := by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ hK_meas.aemeasurable]
    simp
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply, charFun_multivariateGaussian (hS₁.add hS₂)]
  have hint : Integrable (fun z : EuclideanSpace ℝ κ ↦ Complex.exp (⟪z, t⟫ * Complex.I))
      ((multivariateGaussian m S₂).bind (fun y ↦ multivariateGaussian y S₁)) := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun z ↦ ?_)
    · exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
          continuous_const)).aestronglyMeasurable
    · rw [Complex.norm_exp_ofReal_mul_I]
  rw [Measure.integral_bind hK_meas.aemeasurable hint]
  have hinner : (fun y : EuclideanSpace ℝ κ ↦
      ∫ z, Complex.exp (⟪z, t⟫ * Complex.I) ∂multivariateGaussian y S₁) =
      fun y ↦ Complex.exp (-((t ⬝ᵥ S₁ *ᵥ t : ℝ) : ℂ) / 2) *
        Complex.exp (⟪y, t⟫ * Complex.I) := by
    ext y
    rw [← charFun_apply, charFun_multivariateGaussian hS₁, ← Complex.exp_add, real_inner_comm t y]
    congr 1
    ring
  rw [hinner, integral_const_mul, ← charFun_apply, charFun_multivariateGaussian hS₂,
    ← Complex.exp_add]
  congr 1
  have hquad : t ⬝ᵥ (S₁ + S₂) *ᵥ t = t ⬝ᵥ S₁ *ᵥ t + t ⬝ᵥ S₂ *ᵥ t := by
    rw [Matrix.add_mulVec, dotProduct_add]
  rw [hquad, Complex.ofReal_add]
  ring

section Smoothing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Gaussian-smoothed measure $\pi_0 * \mathcal{N}(0, \sigma^2 I_\iota)$, defined as
`linearGaussianMarginal π₀ 1 σ`. -/
@[expose]
noncomputable def gaussianSmoothedMeasure (π₀ : Measure (EuclideanSpace ℝ ι)) (σ : ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  linearGaussianMarginal π₀ (1 : Matrix ι ι ℝ) σ

/-- Definitional unfolding of `ProbabilityTheory.gaussianSmoothedMeasure`. -/
theorem gaussianSmoothedMeasure_def (π₀ : Measure (EuclideanSpace ℝ ι)) (σ : ℝ) :
    gaussianSmoothedMeasure π₀ σ = linearGaussianMarginal π₀ (1 : Matrix ι ι ℝ) σ := rfl

/-- Set evaluation of `ProbabilityTheory.gaussianSmoothedMeasure` on measurable sets. -/
theorem gaussianSmoothedMeasure_apply (π₀ : Measure (EuclideanSpace ℝ ι)) (σ : ℝ)
    {s : Set (EuclideanSpace ℝ ι)} (hs : MeasurableSet s) :
    gaussianSmoothedMeasure π₀ σ s =
      ∫⁻ x, multivariateGaussian x (isotropicGaussianCovariance σ) s ∂π₀ := by
  rw [gaussianSmoothedMeasure_def, linearGaussianMarginal_apply π₀ _ _ hs]
  refine lintegral_congr fun x ↦ ?_
  rw [toEuclideanLin_one_apply]

/-- Zero-noise Gaussian smoothing leaves any measure unchanged. -/
theorem gaussianSmoothedMeasure_zero (π₀ : Measure (EuclideanSpace ℝ ι)) :
    gaussianSmoothedMeasure π₀ 0 = π₀ := by
  refine Measure.ext fun s hs ↦ ?_
  rw [gaussianSmoothedMeasure_apply π₀ 0 hs]
  have hcov : isotropicGaussianCovariance (κ := ι) 0 = 0 := by
    rw [isotropicGaussianCovariance_def]
    simp
  simp only [hcov, multivariateGaussian_zero_right, Measure.dirac_apply' _ hs]
  exact lintegral_indicator_one hs

/-- `ProbabilityTheory.gaussianSmoothedMeasure` is a probability measure whenever `π₀` is. -/
instance isProbabilityMeasure_gaussianSmoothedMeasure (π₀ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure π₀] (σ : ℝ) :
    IsProbabilityMeasure (gaussianSmoothedMeasure π₀ σ) := by
  rw [gaussianSmoothedMeasure_def]
  infer_instance

/-- Convolution representation of `ProbabilityTheory.gaussianSmoothedMeasure` as the law of
$X + W$ with $X \sim \pi_0$ and $W \sim \mathcal{N}(0, \sigma^2 I_\iota)$ independent. -/
theorem gaussianSmoothedMeasure_eq_map_add (π₀ : Measure (EuclideanSpace ℝ ι)) (σ : ℝ) :
    gaussianSmoothedMeasure π₀ σ =
      (π₀.prod (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ)))).map
        (fun z ↦ z.1 + z.2) := by
  refine Measure.ext fun s hs ↦ ?_
  have hadd_meas : Measurable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.1 + z.2) :=
    measurable_fst.add measurable_snd
  rw [gaussianSmoothedMeasure_apply π₀ σ hs, Measure.map_apply hadd_meas hs,
    Measure.prod_apply (hadd_meas hs)]
  refine lintegral_congr fun x ↦ ?_
  rw [← isotropicGaussianCovariance_def,
    charFun_multivariateGaussian_shift x (isotropicGaussianCovariance_posSemidef σ),
    Measure.map_apply (measurable_const_add x) hs]
  rfl

/-- The Gaussian-smoothed density $p_\sigma(x) = (p * \mathcal{N}(0, \sigma^2 I_\iota))(x)$. -/
@[expose]
noncomputable def gaussianSmoothedDensity (p : EuclideanSpace ℝ ι → ℝ) (σ : ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  linearGaussianMarginalDensity p (1 : Matrix ι ι ℝ) σ x

/-- Definitional unfolding of `ProbabilityTheory.gaussianSmoothedDensity`. -/
theorem gaussianSmoothedDensity_def (p : EuclideanSpace ℝ ι → ℝ) (σ : ℝ) :
    gaussianSmoothedDensity p σ = linearGaussianMarginalDensity p (1 : Matrix ι ι ℝ) σ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.gaussianSmoothedDensity`. -/
@[simp, grind =]
theorem gaussianSmoothedDensity_apply (p : EuclideanSpace ℝ ι → ℝ) (σ : ℝ)
    (x : EuclideanSpace ℝ ι) :
    gaussianSmoothedDensity p σ x =
      linearGaussianMarginalDensity p (1 : Matrix ι ι ℝ) σ x := rfl

end Smoothing

section Annealing

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The Gaussian noise-annealing Markov kernel transitioning from noise level `η₂` to `η₁`:
$y \mapsto \mathcal{N}(y, (\eta_1^2 - \eta_2^2) I_\kappa)$. -/
@[expose]
noncomputable def gaussianAnnealingKernel (η₁ η₂ : ℝ) :
    Kernel (EuclideanSpace ℝ κ) (EuclideanSpace ℝ κ) where
  toFun y := multivariateGaussian y ((η₁ ^ 2 - η₂ ^ 2) • (1 : Matrix κ κ ℝ))
  measurable' :=
    measurable_multivariateGaussian.comp (measurable_id.prodMk measurable_const)

/-- Definitional unfolding of `ProbabilityTheory.gaussianAnnealingKernel`. -/
theorem gaussianAnnealingKernel_def (η₁ η₂ : ℝ) :
    (gaussianAnnealingKernel (κ := κ) η₁ η₂ :
        EuclideanSpace ℝ κ → Measure (EuclideanSpace ℝ κ)) =
      fun y ↦ multivariateGaussian y ((η₁ ^ 2 - η₂ ^ 2) • (1 : Matrix κ κ ℝ)) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.gaussianAnnealingKernel`. -/
@[simp, grind =]
theorem gaussianAnnealingKernel_apply (η₁ η₂ : ℝ) (y : EuclideanSpace ℝ κ) :
    gaussianAnnealingKernel η₁ η₂ y =
      multivariateGaussian y ((η₁ ^ 2 - η₂ ^ 2) • (1 : Matrix κ κ ℝ)) := rfl

/-- `ProbabilityTheory.gaussianAnnealingKernel` is a Markov kernel. -/
instance instIsMarkovKernelGaussianAnnealingKernel (η₁ η₂ : ℝ) :
    IsMarkovKernel (gaussianAnnealingKernel (κ := κ) η₁ η₂) :=
  ⟨fun _ ↦ by rw [gaussianAnnealingKernel_apply]; infer_instance⟩

/-- **Coupled Gaussian noise-annealing kernel identity**: for `0 ≤ η₂` and `η₂ ≤ η₁`,
composing `gaussianAnnealingKernel η₁ η₂` with `linearGaussianObservationKernel A η₂`
recovers `linearGaussianObservationKernel A η₁`. -/
theorem gaussianAnnealingKernel_comp_observationKernel (A : Matrix κ ι ℝ)
    {η₁ η₂ : ℝ} (hη₂ : 0 ≤ η₂) (hη : η₂ ≤ η₁) :
    gaussianAnnealingKernel η₁ η₂ ∘ₖ linearGaussianObservationKernel A η₂ =
      linearGaussianObservationKernel A η₁ := by
  have hdiff_nn : 0 ≤ η₁ ^ 2 - η₂ ^ 2 := by nlinarith
  have hS₁ : ((η₁ ^ 2 - η₂ ^ 2) • (1 : Matrix κ κ ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hdiff_nn
  have hS₂ : (isotropicGaussianCovariance (κ := κ) η₂).PosSemidef :=
    isotropicGaussianCovariance_posSemidef η₂
  have hsum : (η₁ ^ 2 - η₂ ^ 2) • (1 : Matrix κ κ ℝ) + isotropicGaussianCovariance η₂ =
      isotropicGaussianCovariance η₁ := by
    rw [isotropicGaussianCovariance_def, isotropicGaussianCovariance_def, ← add_smul]
    congr 1
    ring
  ext x s hs
  rw [Kernel.comp_apply, linearGaussianObservationKernel_apply,
    linearGaussianObservationKernel_apply]
  change ((multivariateGaussian (Matrix.toEuclideanLin A x) (isotropicGaussianCovariance η₂)).bind
    (fun y ↦ multivariateGaussian y ((η₁ ^ 2 - η₂ ^ 2) • (1 : Matrix κ κ ℝ)))) s =
    multivariateGaussian (Matrix.toEuclideanLin A x) (isotropicGaussianCovariance η₁) s
  rw [multivariateGaussian_bind_multivariateGaussian _ hS₁ hS₂, hsum]

/-- **Coupled Gaussian noise-annealing marginal identity**: for `0 ≤ η₂` and `η₂ ≤ η₁`,
pushing the marginal law at noise level `η₂` through `gaussianAnnealingKernel η₁ η₂`
recovers the marginal law at noise level `η₁`. -/
theorem gaussianAnnealingKernel_comp_marginal (π₀ : Measure (EuclideanSpace ℝ ι))
    (A : Matrix κ ι ℝ) {η₁ η₂ : ℝ} (hη₂ : 0 ≤ η₂) (hη : η₂ ≤ η₁) :
    gaussianAnnealingKernel η₁ η₂ ∘ₘ linearGaussianMarginal π₀ A η₂ =
      linearGaussianMarginal π₀ A η₁ := by
  rw [linearGaussianMarginal_def, linearGaussianMarginal_def, Measure.comp_assoc,
    gaussianAnnealingKernel_comp_observationKernel A hη₂ hη]

end Annealing

end SmoothingAndAnnealing

end ProbabilityTheory
