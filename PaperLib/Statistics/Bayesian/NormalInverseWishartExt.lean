/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Wishart.Inverse.Basic

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Normal--Inverse-Wishart Prior Distributions

The conjugate Normal--Inverse-Wishart (NIW) distribution $\mathcal{N}\mathcal{W}^{-1}(\mu_0, \tau,
m, \Lambda)$ for an unknown mean vector $\mu \in \mathbb{R}^p$ and positive-definite covariance
matrix $\Sigma \in \mathbb{S}^p_{++}$, defined hierarchically by $\Sigma \sim W^{-1}(m, \Lambda)$
and $\mu \mid \Sigma \sim \mathcal{N}(\mu_0, \tau^{-1} \Sigma)$ with location $\mu_0 \in
\mathbb{R}^p$, precision scale $\tau > 0$, degrees of freedom $m > p - 1$, and positive-definite
scale matrix $\Lambda \in \mathbb{S}^p_{++}$.

## Main definitions

* `ProbabilityTheory.normalInverseWishartGaussianKernel`: conditional Gaussian Markov kernel
  $\Sigma \mapsto \mathcal{N}(\mu_0, \tau^{-1}\Sigma)$.
* `ProbabilityTheory.normalInverseWishartMeasure`: the joint Normal--Inverse-Wishart measure on
  $(\mu, \Sigma)$.
* `ProbabilityTheory.normalInverseWishartPDFReal`, `ProbabilityTheory.normalInverseWishartPDF`:
  real- and `ℝ≥0∞`-valued NIW joint densities against Lebesgue times `symmetricLebesgue`.

## Main results

* `ProbabilityTheory.isProbabilityMeasure_normalInverseWishartMeasure`,
  `ProbabilityTheory.normalInverseWishartMeasure_eq_withDensity`,
  `ProbabilityTheory.hasPDF_of_hasLaw_normalInverseWishartMeasure`,
  `ProbabilityTheory.rnDeriv_normalInverseWishartMeasure`: normalization and Radon--Nikodym
  density presentation.
* `ProbabilityTheory.map_snd_normalInverseWishartMeasure`,
  `ProbabilityTheory.condDistrib_fst_snd_normalInverseWishartMeasure`: marginal inverse-Wishart law
  and regular conditional Gaussian law of $\mu$ given $\Sigma$.
* `ProbabilityTheory.map_affine_normalInverseWishartMeasure`,
  `ProbabilityTheory.map_perm_normalInverseWishartMeasure`: invertible affine-congruence
  equivariance $(\mu, S) \mapsto (C \mu + b, C S C^T)$ and simultaneous coordinate/row-column
  permutation equivariance.
* `ProbabilityTheory.exists_fin_two_normalInverseWishart_witness`: concrete nontrivial
  two-dimensional witness.

## References

* A. Gelman, J. B. Carlin, H. S. Stern, and D. B. Rubin, *Bayesian Data Analysis*, Chapman &
  Hall/CRC, 1995 (DOI `10.1201/9780429258411`).
* T. W. Anderson, *An Introduction to Multivariate Statistical Analysis*, John Wiley & Sons, 2003
  (ISBN `978-0-471-36091-9`).
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021
  (DOI `10.1007/978-3-030-61871-1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix MatrixOrder

namespace ProbabilityTheory

section Definitions

variable {p : ℕ}

/-- The conditional Gaussian Markov kernel $S \mapsto \mathcal{N}(\mu_0, \tau^{-1} S)$
of the Normal--Inverse-Wishart hierarchy on `EuclideanSpace ℝ (Fin p)`. -/
@[expose]
def normalInverseWishartGaussianKernel (μ₀ : EuclideanSpace ℝ (Fin p)) (τ : ℝ) :
    Kernel (selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) (EuclideanSpace ℝ (Fin p)) where
  toFun S := multivariateGaussian μ₀ (τ⁻¹ • (S : Matrix (Fin p) (Fin p) ℝ))
  measurable' :=
    measurable_multivariateGaussian.comp
      (measurable_const.prodMk (measurable_subtype_coe.const_smul τ⁻¹))

/-- Definitional unfolding for `ProbabilityTheory.normalInverseWishartGaussianKernel`. -/
theorem normalInverseWishartGaussianKernel_def (μ₀ : EuclideanSpace ℝ (Fin p)) (τ : ℝ) :
    normalInverseWishartGaussianKernel μ₀ τ =
      ⟨fun S ↦ multivariateGaussian μ₀ (τ⁻¹ • (S : Matrix (Fin p) (Fin p) ℝ)),
        measurable_multivariateGaussian.comp
          (measurable_const.prodMk (measurable_subtype_coe.const_smul τ⁻¹))⟩ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.normalInverseWishartGaussianKernel`. -/
@[simp, grind =]
theorem normalInverseWishartGaussianKernel_apply (μ₀ : EuclideanSpace ℝ (Fin p)) (τ : ℝ)
    (S : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    normalInverseWishartGaussianKernel μ₀ τ S =
      multivariateGaussian μ₀ (τ⁻¹ • (S : Matrix (Fin p) (Fin p) ℝ)) := rfl

/-- For every location `μ₀` and precision factor `τ`,
`normalInverseWishartGaussianKernel μ₀ τ` is a Markov kernel. -/
instance instIsMarkovKernelNormalInverseWishartGaussianKernel (μ₀ : EuclideanSpace ℝ (Fin p))
    (τ : ℝ) : IsMarkovKernel (normalInverseWishartGaussianKernel μ₀ τ) where
  isProbabilityMeasure S := by
    rw [normalInverseWishartGaussianKernel_apply]
    infer_instance

/-- The joint **Normal--Inverse-Wishart measure** $\mathcal{N}\mathcal{W}^{-1}(\mu_0, \tau, m,
\Lambda)$ on `(μ, S)`. Outside the valid parameter domain `0 < τ`, `(p : ℝ) - 1 < m`, and
`Λ.PosDef`, it reduces to the zero measure. -/
@[expose]
def normalInverseWishartMeasure (μ₀ : EuclideanSpace ℝ (Fin p)) (τ m : ℝ)
    (Λ : Matrix (Fin p) (Fin p) ℝ) :
    Measure (EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :=
  if 0 < τ then
    (inverseWishartMeasure m Λ ⊗ₘ normalInverseWishartGaussianKernel μ₀ τ).map Prod.swap
  else 0

/-- Definitional unfolding of `ProbabilityTheory.normalInverseWishartMeasure`. -/
theorem normalInverseWishartMeasure_def (μ₀ : EuclideanSpace ℝ (Fin p)) (τ m : ℝ)
    (Λ : Matrix (Fin p) (Fin p) ℝ) :
    normalInverseWishartMeasure μ₀ τ m Λ =
      if 0 < τ then
        (inverseWishartMeasure m Λ ⊗ₘ normalInverseWishartGaussianKernel μ₀ τ).map Prod.swap
      else 0 := rfl

/-- On positive precision scale `0 < τ`, `normalInverseWishartMeasure` is the swapped `compProd`
of `inverseWishartMeasure` and `normalInverseWishartGaussianKernel`. -/
theorem normalInverseWishartMeasure_of_pos (μ₀ : EuclideanSpace ℝ (Fin p)) {τ : ℝ} (hτ : 0 < τ)
    (m : ℝ) (Λ : Matrix (Fin p) (Fin p) ℝ) :
    normalInverseWishartMeasure μ₀ τ m Λ =
      (inverseWishartMeasure m Λ ⊗ₘ normalInverseWishartGaussianKernel μ₀ τ).map Prod.swap := by
  rw [normalInverseWishartMeasure_def, ite_eq_left hτ]

/-- When `τ ≤ 0`, `normalInverseWishartMeasure` vanishes. -/
@[simp]
theorem normalInverseWishartMeasure_of_tau_nonpos (μ₀ : EuclideanSpace ℝ (Fin p)) {τ : ℝ}
    (hτ : τ ≤ 0) (m : ℝ) (Λ : Matrix (Fin p) (Fin p) ℝ) :
    normalInverseWishartMeasure μ₀ τ m Λ = 0 := by
  rw [normalInverseWishartMeasure_def, ite_eq_right (not_lt.mpr hτ)]

/-- When `Λ` is not positive definite, `normalInverseWishartMeasure` vanishes. -/
@[simp]
theorem normalInverseWishartMeasure_of_not_posDef (μ₀ : EuclideanSpace ℝ (Fin p)) (τ m : ℝ)
    {Λ : Matrix (Fin p) (Fin p) ℝ} (hΛ : ¬ Λ.PosDef) :
    normalInverseWishartMeasure μ₀ τ m Λ = 0 := by
  rw [normalInverseWishartMeasure_def]
  split_ifs with hτ
  · rw [inverseWishartMeasure_of_not_posDef m hΛ, Measure.compProd_zero_left, Measure.map_zero]
  · rfl

/-- When `m ≤ (p : ℝ) - 1`, `normalInverseWishartMeasure` vanishes. -/
@[simp]
theorem normalInverseWishartMeasure_of_le (μ₀ : EuclideanSpace ℝ (Fin p)) (τ : ℝ) {m : ℝ}
    (Λ : Matrix (Fin p) (Fin p) ℝ) (hm : m ≤ (p : ℝ) - 1) :
    normalInverseWishartMeasure μ₀ τ m Λ = 0 := by
  rw [normalInverseWishartMeasure_def]
  split_ifs with hτ
  · rw [inverseWishartMeasure_of_le Λ hm, Measure.compProd_zero_left, Measure.map_zero]
  · rfl

/-- The real-valued **Normal--Inverse-Wishart density** at `(μ, S)` against the product of
Lebesgue measure on `EuclideanSpace ℝ (Fin p)` and `TauCeti.symmetricLebesgue p`. It vanishes off
the positive-definite cone or outside the valid hyperparameter range. -/
@[expose]
def normalInverseWishartPDFReal (μ₀ : EuclideanSpace ℝ (Fin p)) (τ m : ℝ)
    (Λ : Matrix (Fin p) (Fin p) ℝ)
    (θ : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) : ℝ :=
  by
    classical
    exact if 0 < τ ∧ (p : ℝ) - 1 < m ∧ Λ.PosDef ∧
        (θ.2 : Matrix (Fin p) (Fin p) ℝ).PosDef then
      inverseWishartPDFReal m Λ θ.2 *
        multivariateGaussianPDFReal μ₀ (τ⁻¹ • (θ.2 : Matrix (Fin p) (Fin p) ℝ)) θ.1
    else 0

/-- Definitional unfolding of `ProbabilityTheory.normalInverseWishartPDFReal`. -/
theorem normalInverseWishartPDFReal_def (μ₀ : EuclideanSpace ℝ (Fin p)) (τ m : ℝ)
    (Λ : Matrix (Fin p) (Fin p) ℝ)
    (θ : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    normalInverseWishartPDFReal μ₀ τ m Λ θ =
      by
        classical
        exact if 0 < τ ∧ (p : ℝ) - 1 < m ∧ Λ.PosDef ∧
            (θ.2 : Matrix (Fin p) (Fin p) ℝ).PosDef then
          inverseWishartPDFReal m Λ θ.2 *
            multivariateGaussianPDFReal μ₀ (τ⁻¹ • (θ.2 : Matrix (Fin p) (Fin p) ℝ)) θ.1
        else 0 := rfl

/-- Evaluation of `normalInverseWishartPDFReal` on valid parameters and a positive-definite
covariance `θ.2`. -/
theorem normalInverseWishartPDFReal_of_posDef (μ₀ : EuclideanSpace ℝ (Fin p)) {τ m : ℝ}
    (hτ : 0 < τ) (hm : (p : ℝ) - 1 < m) {Λ : Matrix (Fin p) (Fin p) ℝ} (hΛ : Λ.PosDef)
    {θ : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    (hS : (θ.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    normalInverseWishartPDFReal μ₀ τ m Λ θ =
      inverseWishartPDFReal m Λ θ.2 *
        multivariateGaussianPDFReal μ₀ (τ⁻¹ • (θ.2 : Matrix (Fin p) (Fin p) ℝ)) θ.1 := by
  classical
  rw [normalInverseWishartPDFReal_def, ite_eq_left ⟨hτ, hm, hΛ, hS⟩]

/-- Off the positive-definite cone, `normalInverseWishartPDFReal` vanishes. -/
@[simp]
theorem normalInverseWishartPDFReal_of_not_posDef (μ₀ : EuclideanSpace ℝ (Fin p)) (τ m : ℝ)
    (Λ : Matrix (Fin p) (Fin p) ℝ)
    {θ : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    (hS : ¬ (θ.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    normalInverseWishartPDFReal μ₀ τ m Λ θ = 0 := by
  classical
  rw [normalInverseWishartPDFReal_def, ite_eq_right fun h ↦ hS h.2.2.2]

/-- Nonnegativity of `ProbabilityTheory.normalInverseWishartPDFReal` everywhere. -/
theorem normalInverseWishartPDFReal_nonneg (μ₀ : EuclideanSpace ℝ (Fin p)) (τ m : ℝ)
    (Λ : Matrix (Fin p) (Fin p) ℝ)
    (θ : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    0 ≤ normalInverseWishartPDFReal μ₀ τ m Λ θ := by
  classical
  rw [normalInverseWishartPDFReal_def]
  split_ifs with h
  · exact mul_nonneg (inverseWishartPDFReal_nonneg h.2.2.1 h.2.1 θ.2)
      (multivariateGaussianPDFReal_nonneg μ₀ _ θ.1)
  · exact le_rfl

/-- Strict positivity of `ProbabilityTheory.normalInverseWishartPDFReal` on the positive-definite
cone for valid hyperparameters. -/
theorem normalInverseWishartPDFReal_pos (μ₀ : EuclideanSpace ℝ (Fin p)) {τ m : ℝ}
    (hτ : 0 < τ) (hm : (p : ℝ) - 1 < m) {Λ : Matrix (Fin p) (Fin p) ℝ} (hΛ : Λ.PosDef)
    {θ : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    (hS : (θ.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    0 < normalInverseWishartPDFReal μ₀ τ m Λ θ := by
  rw [normalInverseWishartPDFReal_of_posDef μ₀ hτ hm hΛ hS]
  have h1 : 0 < inverseWishartPDFReal m Λ θ.2 :=
    (inverseWishartPDFReal_pos_iff hΛ hm).mpr hS
  have h2 : 0 < multivariateGaussianPDFReal μ₀ (τ⁻¹ • (θ.2 : Matrix (Fin p) (Fin p) ℝ)) θ.1 :=
    multivariateGaussianPDFReal_pos (hS.smul (inv_pos.mpr hτ)).det_pos μ₀ θ.1
  exact mul_pos h1 h2

/-- The `ℝ≥0∞`-valued **Normal--Inverse-Wishart density** companion to
`ProbabilityTheory.normalInverseWishartPDFReal`. -/
@[expose]
def normalInverseWishartPDF (μ₀ : EuclideanSpace ℝ (Fin p)) (τ m : ℝ)
    (Λ : Matrix (Fin p) (Fin p) ℝ)
    (θ : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    ℝ≥0∞ :=
  ENNReal.ofReal (normalInverseWishartPDFReal μ₀ τ m Λ θ)

/-- Definitional unfolding of `ProbabilityTheory.normalInverseWishartPDF`. -/
theorem normalInverseWishartPDF_def (μ₀ : EuclideanSpace ℝ (Fin p)) (τ m : ℝ)
    (Λ : Matrix (Fin p) (Fin p) ℝ)
    (θ : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    normalInverseWishartPDF μ₀ τ m Λ θ =
      ENNReal.ofReal (normalInverseWishartPDFReal μ₀ τ m Λ θ) := rfl

/-- Converting `normalInverseWishartPDF` back to `ℝ` recovers `normalInverseWishartPDFReal`. -/
@[simp]
theorem toReal_normalInverseWishartPDF (μ₀ : EuclideanSpace ℝ (Fin p)) (τ m : ℝ)
    (Λ : Matrix (Fin p) (Fin p) ℝ)
    (θ : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    (normalInverseWishartPDF μ₀ τ m Λ θ).toReal = normalInverseWishartPDFReal μ₀ τ m Λ θ :=
  ENNReal.toReal_ofReal (normalInverseWishartPDFReal_nonneg μ₀ τ m Λ θ)

private lemma measurable_multivariateGaussianPDFReal_smul (p : ℕ)
    (μ₀ : EuclideanSpace ℝ (Fin p)) (τ : ℝ) :
    Measurable fun q :
        selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) × EuclideanSpace ℝ (Fin p) ↦
      multivariateGaussianPDFReal μ₀ (τ⁻¹ • (q.1 : Matrix (Fin p) (Fin p) ℝ)) q.2 := by
  have hsm : Continuous fun S : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      τ⁻¹ • (S : Matrix (Fin p) (Fin p) ℝ) :=
    continuous_subtype_val.const_smul τ⁻¹
  have hinv : Measurable fun q : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ×
      EuclideanSpace ℝ (Fin p) ↦
      (τ⁻¹ • (q.1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ := by
    have hf : Measurable fun S : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        (τ⁻¹ • (S : Matrix (Fin p) (Fin p) ℝ))⁻¹ := by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv']
      exact (hsm.matrix_det.measurable.inv).smul hsm.matrix_adjugate.measurable
    exact hf.comp measurable_fst
  have hdet : Measurable fun q : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ×
      EuclideanSpace ℝ (Fin p) ↦
      (τ⁻¹ • (q.1 : Matrix (Fin p) (Fin p) ℝ)).det :=
    hsm.matrix_det.measurable.comp measurable_fst
  have hdiff : Measurable fun q : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ×
      EuclideanSpace ℝ (Fin p) ↦ q.2 - μ₀ :=
    measurable_snd.sub measurable_const
  have hlin : Measurable fun q : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ×
      EuclideanSpace ℝ (Fin p) ↦
      ((τ⁻¹ • (q.1 : Matrix (Fin p) (Fin p) ℝ))⁻¹).toEuclideanLin (q.2 - μ₀) := by
    refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦ ?_)
    change Measurable fun q : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ×
        EuclideanSpace ℝ (Fin p) ↦
        ∑ k : Fin p, (τ⁻¹ • (q.1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ i k * (q.2 - μ₀).ofLp k
    refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
    exact ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hinv)).mul
      ((measurable_pi_apply k).comp ((WithLp.measurable_ofLp 2 _).comp hdiff))
  have hquad : Measurable fun q : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ×
      EuclideanSpace ℝ (Fin p) ↦
      inner ℝ (q.2 - μ₀)
        (((τ⁻¹ • (q.1 : Matrix (Fin p) (Fin p) ℝ))⁻¹).toEuclideanLin (q.2 - μ₀)) :=
    continuous_inner.measurable.comp (hdiff.prodMk hlin)
  simp only [multivariateGaussianPDFReal_def]
  exact (measurable_const.mul (hdet.pow_const (-(1 : ℝ) / 2))).mul
    (Real.measurable_exp.comp (hquad.neg.div_const 2))

/-- Measurability of `ProbabilityTheory.normalInverseWishartPDFReal`. -/
@[fun_prop]
theorem measurable_normalInverseWishartPDFReal (μ₀ : EuclideanSpace ℝ (Fin p)) (τ m : ℝ)
    (Λ : Matrix (Fin p) (Fin p) ℝ) :
    Measurable (normalInverseWishartPDFReal μ₀ τ m Λ) := by
  classical
  by_cases hp : 0 < τ ∧ (p : ℝ) - 1 < m ∧ Λ.PosDef
  · have hfun : normalInverseWishartPDFReal μ₀ τ m Λ = fun θ ↦
        if (θ.2 : Matrix (Fin p) (Fin p) ℝ).PosDef then
          inverseWishartPDFReal m Λ θ.2 *
            multivariateGaussianPDFReal μ₀ (τ⁻¹ • (θ.2 : Matrix (Fin p) (Fin p) ℝ)) θ.1
        else 0 := by
      funext θ; simp [normalInverseWishartPDFReal_def, hp]
    rw [hfun]
    have hpos_set : MeasurableSet {S : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) |
        (S : Matrix (Fin p) (Fin p) ℝ).PosDef} := measurableSet_posDefMatrix p
    refine Measurable.ite (hpos_set.preimage measurable_snd) ?_ measurable_const
    have hgauss : Measurable fun θ : EuclideanSpace ℝ (Fin p) ×
        selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        multivariateGaussianPDFReal μ₀ (τ⁻¹ • (θ.2 : Matrix (Fin p) (Fin p) ℝ)) θ.1 :=
      (measurable_multivariateGaussianPDFReal_smul p μ₀ τ).comp measurable_swap
    exact ((measurable_inverseWishartPDFReal m Λ).comp measurable_snd).mul hgauss
  · have hfun : normalInverseWishartPDFReal μ₀ τ m Λ = 0 := by
      funext θ
      rw [normalInverseWishartPDFReal_def, ite_eq_right (fun h ↦ hp ⟨h.1, h.2.1, h.2.2.1⟩)]
      rfl
    rw [hfun]; exact measurable_const

/-- Measurability of `ProbabilityTheory.normalInverseWishartPDF`. -/
@[fun_prop]
theorem measurable_normalInverseWishartPDF (μ₀ : EuclideanSpace ℝ (Fin p)) (τ m : ℝ)
    (Λ : Matrix (Fin p) (Fin p) ℝ) :
    Measurable (normalInverseWishartPDF μ₀ τ m Λ) :=
  (measurable_normalInverseWishartPDFReal μ₀ τ m Λ).ennreal_ofReal

end Definitions

section NormalizationAndDensity

variable {p : ℕ}

/-- **The Normal--Inverse-Wishart law is a probability measure** on the valid hyperparameter range
`0 < τ`, `(p : ℝ) - 1 < m`, and `Λ.PosDef`. -/
theorem isProbabilityMeasure_normalInverseWishartMeasure (μ₀ : EuclideanSpace ℝ (Fin p))
    {τ m : ℝ} (hτ : 0 < τ) (hm : (p : ℝ) - 1 < m) {Λ : Matrix (Fin p) (Fin p) ℝ}
    (hΛ : Λ.PosDef) :
    IsProbabilityMeasure (normalInverseWishartMeasure μ₀ τ m Λ) := by
  have : IsProbabilityMeasure (inverseWishartMeasure m Λ) :=
    isProbabilityMeasure_inverseWishartMeasure hΛ hm
  rw [normalInverseWishartMeasure_of_pos μ₀ hτ m Λ]
  infer_instance

/-- **Density presentation of the Normal--Inverse-Wishart law** against the product of Lebesgue
measure on `EuclideanSpace ℝ (Fin p)` and `TauCeti.symmetricLebesgue p`. -/
theorem normalInverseWishartMeasure_eq_withDensity (μ₀ : EuclideanSpace ℝ (Fin p)) {τ m : ℝ}
    (hτ : 0 < τ) (hm : (p : ℝ) - 1 < m) {Λ : Matrix (Fin p) (Fin p) ℝ} (hΛ : Λ.PosDef) :
    normalInverseWishartMeasure μ₀ τ m Λ =
      ((volume : Measure (EuclideanSpace ℝ (Fin p))).prod (symmetricLebesgue p)).withDensity
        (normalInverseWishartPDF μ₀ τ m Λ) := by
  have : IsProbabilityMeasure (inverseWishartMeasure m Λ) :=
    isProbabilityMeasure_inverseWishartMeasure hΛ hm
  have : SigmaFinite (symmetricLebesgue p) := inferInstance
  ext A hA
  have hswap : Measurable (Prod.swap : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ×
      EuclideanSpace ℝ (Fin p) → _) := measurable_swap
  have hpdf_eq : ∀ {S : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)},
      (S : Matrix (Fin p) (Fin p) ℝ).PosDef →
      ∀ μ : EuclideanSpace ℝ (Fin p),
        inverseWishartPDF m Λ S *
            multivariateGaussianPDF μ₀ (τ⁻¹ • (S : Matrix (Fin p) (Fin p) ℝ)) μ =
          normalInverseWishartPDF μ₀ τ m Λ (μ, S) := fun hS μ ↦ by
    rw [inverseWishartPDF_def, multivariateGaussianPDF_def, normalInverseWishartPDF_def,
      ← ENNReal.ofReal_mul (inverseWishartPDFReal_nonneg hΛ hm _),
      normalInverseWishartPDFReal_of_posDef μ₀ hτ hm hΛ hS]
  -- Step 1: Disintegrate the swapped composition-product and restrict to the PD cone.
  rw [normalInverseWishartMeasure_of_pos μ₀ hτ m Λ, Measure.map_apply hswap hA,
    Measure.compProd_apply (hswap hA), withDensity_apply _ hA,
    inverseWishartMeasure_of_posDef hΛ hm, ← lintegral_indicator hA]
  have hcomp_eq : ∀ᵐ S ∂(symmetricLebesgue p).withDensity (inverseWishartPDF m Λ),
      normalInverseWishartGaussianKernel μ₀ τ S (Prod.mk S ⁻¹' (Prod.swap ⁻¹' A)) =
        ∫⁻ μ in {μ | (μ, S) ∈ A},
          multivariateGaussianPDF μ₀ (τ⁻¹ • (S : Matrix (Fin p) (Fin p) ℝ)) μ ∂volume := by
    have hpos : ∀ᵐ S : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)
        ∂(symmetricLebesgue p).withDensity (inverseWishartPDF m Λ),
        (S : Matrix (Fin p) (Fin p) ℝ).PosDef := by
      rw [← inverseWishartMeasure_of_posDef hΛ hm]
      exact ae_posDef_inverseWishartMeasure m Λ
    filter_upwards [hpos] with S hS
    rw [normalInverseWishartGaussianKernel_apply,
      multivariateGaussian_eq_withDensity (hS.smul (inv_pos.mpr hτ)) μ₀,
      withDensity_apply _ (measurable_prodMk_left (hswap hA))]
    rfl
  rw [lintegral_congr_ae hcomp_eq]
  -- Step 2: Establish measurability of the inner Gaussian fiber integral.
  have hmeas_int : Measurable fun S : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      ∫⁻ μ in {μ | (μ, S) ∈ A},
        multivariateGaussianPDF μ₀ (τ⁻¹ • (S : Matrix (Fin p) (Fin p) ℝ)) μ ∂volume := by
    have hf2 : Measurable fun (q : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ×
        EuclideanSpace ℝ (Fin p)) ↦
        multivariateGaussianPDF μ₀ (τ⁻¹ • (q.1 : Matrix (Fin p) (Fin p) ℝ)) q.2 := by
      have heq_pdf : (fun q : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ×
            EuclideanSpace ℝ (Fin p) ↦
            multivariateGaussianPDF μ₀ (τ⁻¹ • (q.1 : Matrix (Fin p) (Fin p) ℝ)) q.2) =
          fun q ↦ ENNReal.ofReal
            (multivariateGaussianPDFReal μ₀ (τ⁻¹ • (q.1 : Matrix (Fin p) (Fin p) ℝ)) q.2) :=
        funext fun q ↦ congr_fun (multivariateGaussianPDF_def _ _) q.2
      rw [heq_pdf]
      exact (measurable_multivariateGaussianPDFReal_smul p μ₀ τ).ennreal_ofReal
    have heq_int : (fun S : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
          ∫⁻ μ in {μ | (μ, S) ∈ A},
            multivariateGaussianPDF μ₀ (τ⁻¹ • (S : Matrix (Fin p) (Fin p) ℝ)) μ ∂volume) =
        fun S ↦ ∫⁻ μ, (Prod.swap ⁻¹' A).indicator
          (fun q ↦ multivariateGaussianPDF μ₀ (τ⁻¹ • (q.1 : Matrix (Fin p) (Fin p) ℝ)) q.2)
          (S, μ) ∂volume := by
      funext S
      change ∫⁻ μ in (fun μ ↦ (μ, S)) ⁻¹' A,
        multivariateGaussianPDF μ₀ (τ⁻¹ • (S : Matrix (Fin p) (Fin p) ℝ)) μ ∂volume = _
      rw [← lintegral_indicator (measurable_prodMk_right hA)]
      refine lintegral_congr fun μ ↦ ?_
      by_cases hμ : (μ, S) ∈ A
      · have hμ1 : μ ∈ (fun x ↦ (x, S)) ⁻¹' A := hμ
        have hμ2 : (S, μ) ∈ Prod.swap ⁻¹' A := hμ
        rw [Set.indicator_of_mem hμ1, Set.indicator_of_mem hμ2]
      · have hμ1 : μ ∉ (fun x ↦ (x, S)) ⁻¹' A := hμ
        have hμ2 : (S, μ) ∉ Prod.swap ⁻¹' A := hμ
        rw [Set.indicator_of_notMem hμ1, Set.indicator_of_notMem hμ2]
    rw [heq_int]
    exact (hf2.indicator (hswap hA)).lintegral_prod_right'
  -- Step 3: Apply Tonelli's theorem and match the joint NIW density.
  rw [lintegral_withDensity_eq_lintegral_mul₀ (measurable_inverseWishartPDF m Λ).aemeasurable
    hmeas_int.aemeasurable]
  simp only [Pi.mul_apply]
  have heq_set : (∫⁻ (x : EuclideanSpace ℝ (Fin p) ×
        selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)),
      A.indicator (normalInverseWishartPDF μ₀ τ m Λ) x ∂volume.prod (symmetricLebesgue p)) =
      ∫⁻ (x : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) × EuclideanSpace ℝ (Fin p)),
        (Prod.swap ⁻¹' A).indicator (fun q ↦ normalInverseWishartPDF μ₀ τ m Λ (q.2, q.1)) x
      ∂(symmetricLebesgue p).prod volume := by
    rw [← Measure.prod_swap,
      lintegral_map ((measurable_normalInverseWishartPDF μ₀ τ m Λ).indicator hA) measurable_swap]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ Prod.swap ⁻¹' A
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (by simpa using hx)]; rfl
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (by simpa using hx)]
  have hprod_meas : Measurable
      ((Prod.swap ⁻¹' A).indicator
        (fun q : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) × EuclideanSpace ℝ (Fin p) ↦
          normalInverseWishartPDF μ₀ τ m Λ (q.2, q.1))) :=
    ((measurable_normalInverseWishartPDF μ₀ τ m Λ).comp
      (measurable_snd.prodMk measurable_fst)).indicator (hswap hA)
  rw [heq_set, lintegral_prod _ hprod_meas.aemeasurable]
  refine lintegral_congr fun S ↦ ?_
  by_cases hS : (S : Matrix (Fin p) (Fin p) ℝ).PosDef
  · rw [← lintegral_const_mul _ (by fun_prop)]
    have hid : (fun μ : EuclideanSpace ℝ (Fin p) ↦
        (Prod.swap ⁻¹' A).indicator
          (fun q ↦ normalInverseWishartPDF μ₀ τ m Λ (q.2, q.1)) (S, μ)) =
        ((fun μ ↦ (μ, S)) ⁻¹' A).indicator
          (fun μ ↦ inverseWishartPDF m Λ S *
            multivariateGaussianPDF μ₀ (τ⁻¹ • (S : Matrix (Fin p) (Fin p) ℝ)) μ) := by
      funext μ
      by_cases hμ : (μ, S) ∈ A
      · have hμ1 : μ ∈ (fun x ↦ (x, S)) ⁻¹' A := hμ
        have hμ2 : (S, μ) ∈ Prod.swap ⁻¹' A := hμ
        rw [Set.indicator_of_mem hμ2, Set.indicator_of_mem hμ1, hpdf_eq hS μ]
      · have hμ1 : μ ∉ (fun x ↦ (x, S)) ⁻¹' A := hμ
        have hμ2 : (S, μ) ∉ Prod.swap ⁻¹' A := hμ
        rw [Set.indicator_of_notMem hμ2, Set.indicator_of_notMem hμ1]
    rw [hid, lintegral_indicator (measurable_prodMk_right hA)]
    rfl
  · rw [inverseWishartPDF_of_not_posDef m Λ hS, zero_mul]
    have hzero : (fun μ : EuclideanSpace ℝ (Fin p) ↦
        (Prod.swap ⁻¹' A).indicator
          (fun q ↦ normalInverseWishartPDF μ₀ τ m Λ (q.2, q.1)) (S, μ)) = 0 := by
      funext μ
      by_cases hμ : (S, μ) ∈ Prod.swap ⁻¹' A
      · rw [Set.indicator_of_mem hμ, Pi.zero_apply,
          normalInverseWishartPDF_def, normalInverseWishartPDFReal_of_not_posDef _ _ _ _ hS,
          ENNReal.ofReal_zero]
      · rw [Set.indicator_of_notMem hμ, Pi.zero_apply]
    rw [hzero]
    symm
    exact lintegral_zero

/-- A random pair `(μ, S)` distributed according to `normalInverseWishartMeasure` on the valid
hyperparameter domain has a joint probability density against `volume.prod (symmetricLebesgue p)`.
-/
theorem hasPDF_of_hasLaw_normalInverseWishartMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    {μ₀ : EuclideanSpace ℝ (Fin p)} {τ m : ℝ} (hτ : 0 < τ) (hm : (p : ℝ) - 1 < m)
    {Λ : Matrix (Fin p) (Fin p) ℝ} (hΛ : Λ.PosDef)
    (hX : HasLaw X (normalInverseWishartMeasure μ₀ τ m Λ) P) :
    HasPDF X P ((volume : Measure (EuclideanSpace ℝ (Fin p))).prod (symmetricLebesgue p)) :=
  Probability.hasPDF_of_hasLaw_withDensity
    (measurable_normalInverseWishartPDF μ₀ τ m Λ).aemeasurable
    (by rwa [← normalInverseWishartMeasure_eq_withDensity μ₀ hτ hm hΛ])

/-- The Radon--Nikodym derivative of `normalInverseWishartMeasure` against
`volume.prod (symmetricLebesgue p)` equals `normalInverseWishartPDF` almost everywhere. -/
theorem rnDeriv_normalInverseWishartMeasure (μ₀ : EuclideanSpace ℝ (Fin p)) {τ m : ℝ}
    (hτ : 0 < τ) (hm : (p : ℝ) - 1 < m) {Λ : Matrix (Fin p) (Fin p) ℝ} (hΛ : Λ.PosDef) :
    (normalInverseWishartMeasure μ₀ τ m Λ).rnDeriv
        ((volume : Measure (EuclideanSpace ℝ (Fin p))).prod (symmetricLebesgue p)) =ᵐ[
          (volume : Measure (EuclideanSpace ℝ (Fin p))).prod (symmetricLebesgue p)]
      normalInverseWishartPDF μ₀ τ m Λ := by
  rw [normalInverseWishartMeasure_eq_withDensity μ₀ hτ hm hΛ]
  exact Measure.rnDeriv_withDensity _ (measurable_normalInverseWishartPDF μ₀ τ m Λ)

end NormalizationAndDensity

section MarginalConditionalAndCongruence

variable {p : ℕ}

private lemma isFiniteMeasure_inverseWishartMeasure (p : ℕ) (m : ℝ)
    (Λ : Matrix (Fin p) (Fin p) ℝ) :
    IsFiniteMeasure (inverseWishartMeasure m Λ) := by
  by_cases hp : (p : ℝ) - 1 < m ∧ Λ.PosDef
  · have := isProbabilityMeasure_inverseWishartMeasure hp.2 hp.1; infer_instance
  · rw [not_and_or] at hp
    rcases hp with hm | hΛ
    · rw [inverseWishartMeasure_of_le Λ (not_lt.mp hm)]; infer_instance
    · rw [inverseWishartMeasure_of_not_posDef m hΛ]; infer_instance

/-- **Marginal covariance law**: under `normalInverseWishartMeasure μ₀ τ m Λ` (with `0 < τ`), the
marginal distribution of `S` is `inverseWishartMeasure m Λ`. -/
theorem map_snd_normalInverseWishartMeasure (μ₀ : EuclideanSpace ℝ (Fin p)) {τ : ℝ}
    (hτ : 0 < τ) (m : ℝ) (Λ : Matrix (Fin p) (Fin p) ℝ) :
    (normalInverseWishartMeasure μ₀ τ m Λ).map Prod.snd = inverseWishartMeasure m Λ := by
  have := isFiniteMeasure_inverseWishartMeasure p m Λ
  rw [normalInverseWishartMeasure_of_pos μ₀ hτ m Λ, Measure.map_map measurable_snd measurable_swap]
  exact Measure.fst_compProd (μ := inverseWishartMeasure m Λ)
    (κ := normalInverseWishartGaussianKernel μ₀ τ)

/-- **Conditional mean given covariance**: under `normalInverseWishartMeasure μ₀ τ m Λ`, the
regular conditional distribution of `μ` given `S` is `S ↦ N(μ₀, τ⁻¹ • S)`. -/
theorem condDistrib_fst_snd_normalInverseWishartMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P]
    (X : Ω → EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ))
    (μ₀ : EuclideanSpace ℝ (Fin p)) {τ m : ℝ} (hτ : 0 < τ) (hm : (p : ℝ) - 1 < m)
    {Λ : Matrix (Fin p) (Fin p) ℝ} (hΛ : Λ.PosDef)
    (hX : HasLaw X (normalInverseWishartMeasure μ₀ τ m Λ) P) :
    condDistrib (fun ω ↦ (X ω).1) (fun ω ↦ (X ω).2) P =ᵐ[P.map (fun ω ↦ (X ω).2)]
      normalInverseWishartGaussianKernel μ₀ τ := by
  have : IsProbabilityMeasure (inverseWishartMeasure m Λ) :=
    isProbabilityMeasure_inverseWishartMeasure hΛ hm
  have hXm := hX.aemeasurable
  have hX1 : AEMeasurable (fun ω ↦ (X ω).1) P := measurable_fst.comp_aemeasurable hXm
  have hX2 : AEMeasurable (fun ω ↦ (X ω).2) P := measurable_snd.comp_aemeasurable hXm
  have hjoint : P.map (fun ω ↦ ((X ω).2, (X ω).1)) =
      inverseWishartMeasure m Λ ⊗ₘ normalInverseWishartGaussianKernel μ₀ τ := by
    change P.map (Prod.swap ∘ X) = _
    rw [← AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable hXm, hX.map_eq,
      normalInverseWishartMeasure_of_pos μ₀ hτ m Λ, Measure.map_map measurable_swap measurable_swap]
    simp
  refine condDistrib_ae_eq_of_measure_eq_compProd hX2 hX1 ?_
  rw [hjoint, ← Measure.fst_map_prodMk₀ hX2 hX1, hjoint, Measure.fst_compProd]

/-- **Invertible affine congruence equivariance** of the Normal--Inverse-Wishart family: mapping
`(μ, S) ↦ (C μ + b, C S Cᵀ)` sends `NIW(μ₀, τ, m, Λ)` to `NIW(C μ₀ + b, τ, m, C Λ Cᵀ)`. -/
theorem map_affine_normalInverseWishartMeasure (μ₀ b : EuclideanSpace ℝ (Fin p))
    (τ m : ℝ) (Λ : Matrix (Fin p) (Fin p) ℝ) (C : Matrix.GeneralLinearGroup (Fin p) ℝ) :
    (normalInverseWishartMeasure μ₀ τ m Λ).map
        (fun θ ↦ ((C : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin θ.1 + b,
          Matrix.GeneralLinearGroup.symmetricCongruence C θ.2)) =
      normalInverseWishartMeasure ((C : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin μ₀ + b) τ m
        ((C : Matrix (Fin p) (Fin p) ℝ) * Λ * (C : Matrix (Fin p) (Fin p) ℝ)ᵀ) := by
  let M : Matrix (Fin p) (Fin p) ℝ := (C : Matrix (Fin p) (Fin p) ℝ)
  let Φ : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) →
      EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) :=
    fun θ ↦ (M.toEuclideanLin θ.1 + b, Matrix.GeneralLinearGroup.symmetricCongruence C θ.2)
  have hΦ : Measurable Φ := by
    refine Measurable.prodMk ?_
      ((Matrix.GeneralLinearGroup.symmetricCongruence C).continuous.measurable.comp measurable_snd)
    exact ((LinearMap.continuous_of_finiteDimensional _).measurable.comp measurable_fst).add
      measurable_const
  by_cases hτ : 0 < τ
  · rw [normalInverseWishartMeasure_of_pos μ₀ hτ m Λ,
      normalInverseWishartMeasure_of_pos _ hτ m _]
    have := isFiniteMeasure_inverseWishartMeasure p m Λ
    have hmap_iw := map_symmetricCongruence_inverseWishartMeasure m Λ C
    have : IsFiniteMeasure (inverseWishartMeasure m (M * Λ * Mᵀ)) := by
      change IsFiniteMeasure (inverseWishartMeasure m
        ((C : Matrix (Fin p) (Fin p) ℝ) * Λ * (C : Matrix (Fin p) (Fin p) ℝ)ᵀ))
      rw [← hmap_iw]; infer_instance
    have hC_meas : Measurable (Matrix.GeneralLinearGroup.symmetricCongruence C) :=
      (Matrix.GeneralLinearGroup.symmetricCongruence C).continuous.measurable
    ext A hA
    rw [Measure.map_apply hΦ hA, Measure.map_apply measurable_swap (hΦ hA),
      Measure.compProd_apply (measurable_swap (hΦ hA)),
      Measure.map_apply measurable_swap hA, Measure.compProd_apply (measurable_swap hA),
      ← hmap_iw, lintegral_map _ hC_meas]
    · refine lintegral_congr_ae ?_
      have hpos : ∀ᵐ S : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)
          ∂inverseWishartMeasure m Λ, (S : Matrix (Fin p) (Fin p) ℝ).PosDef :=
        ae_posDef_inverseWishartMeasure m Λ
      filter_upwards [hpos] with S hS
      have haff : (multivariateGaussian μ₀ (τ⁻¹ • (S : Matrix (Fin p) (Fin p) ℝ))).map
            (fun x ↦ M.toEuclideanLin x + b) =
          multivariateGaussian (M.toEuclideanLin μ₀ + b)
            (τ⁻¹ • ((Matrix.GeneralLinearGroup.symmetricCongruence C S :
              selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
              Matrix (Fin p) (Fin p) ℝ)) := by
        rw [map_affine_multivariateGaussian μ₀ (hS.posSemidef.smul (inv_pos.mpr hτ).le) M b,
          Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply]
        dsimp [M]
        simp only [Matrix.mul_smul, Matrix.smul_mul]
      rw [normalInverseWishartGaussianKernel_apply, normalInverseWishartGaussianKernel_apply,
        ← haff, Measure.map_apply (by fun_prop) (measurable_prodMk_left (measurable_swap hA))]
      rfl
    · exact Kernel.measurable_kernel_prodMk_left (measurable_swap hA)
  · have hτle : τ ≤ 0 := not_lt.mp hτ
    change (normalInverseWishartMeasure μ₀ τ m Λ).map Φ =
      normalInverseWishartMeasure (M.toEuclideanLin μ₀ + b) τ m (M * Λ * Mᵀ)
    rw [normalInverseWishartMeasure_of_tau_nonpos μ₀ hτle, Measure.map_zero,
      normalInverseWishartMeasure_of_tau_nonpos _ hτle]

/-- **Permutation equivariance** of the Normal--Inverse-Wishart family: simultaneously permuting
coordinates of `μ` and rows/columns of `S` transforms `(μ₀, Λ)` by the same permutation. -/
theorem map_perm_normalInverseWishartMeasure (μ₀ : EuclideanSpace ℝ (Fin p)) (τ m : ℝ)
    (Λ : Matrix (Fin p) (Fin p) ℝ) (σ : Equiv.Perm (Fin p)) :
    (normalInverseWishartMeasure μ₀ τ m Λ).map
        (fun θ ↦ (WithLp.toLp 2 (fun i ↦ θ.1 (σ.symm i)),
          ⟨(θ.2 : Matrix (Fin p) (Fin p) ℝ).submatrix σ.symm σ.symm, by
            exact (selfAdjoint.isHermitian_coe θ.2).submatrix σ.symm⟩)) =
      normalInverseWishartMeasure (WithLp.toLp 2 (fun i ↦ μ₀ (σ.symm i))) τ m
        (Λ.submatrix σ.symm σ.symm) := by
  let P : Matrix.GeneralLinearGroup (Fin p) ℝ :=
    ⟨(σ⁻¹ : Equiv.Perm (Fin p)).permMatrix ℝ, σ.permMatrix ℝ, by
      ext i j
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.toMatrix_apply,
        Matrix.one_apply], by
      ext i j
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.toMatrix_apply,
        Matrix.one_apply]⟩
  have hP_lin : ∀ v : EuclideanSpace ℝ (Fin p),
      (P : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin v =
        WithLp.toLp 2 (fun i ↦ v (σ.symm i)) := fun v ↦ by
    ext i
    simp [P, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply]
  have hP_cong : ∀ (A : Matrix (Fin p) (Fin p) ℝ),
      (P : Matrix (Fin p) (Fin p) ℝ) * A * (P : Matrix (Fin p) (Fin p) ℝ)ᵀ =
        A.submatrix σ.symm σ.symm := fun A ↦ by
    have hPT : (P : Matrix (Fin p) (Fin p) ℝ)ᵀ = σ.permMatrix ℝ := by
      ext i j
      simp only [P, Matrix.transpose_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
        Equiv.Perm.inv_def, Equiv.toPEquiv_apply]
      have hiff : (σ.symm j = i) ↔ (σ i = j) := ⟨fun h ↦ by rw [← h, σ.apply_symm_apply],
        fun h ↦ by rw [← h, σ.symm_apply_apply]⟩
      simp [hiff]
    rw [hPT]
    change (σ⁻¹ : Equiv.Perm (Fin p)).permMatrix ℝ * A * σ.permMatrix ℝ = A.submatrix σ.symm σ.symm
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
      Equiv.Perm.inv_def]
  have hP_symm : ∀ S : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
      Matrix.GeneralLinearGroup.symmetricCongruence P S =
        ⟨(S : Matrix (Fin p) (Fin p) ℝ).submatrix σ.symm σ.symm,
          (selfAdjoint.isHermitian_coe S).submatrix σ.symm⟩ := fun S ↦ by
    ext i j
    have := hP_cong (S : Matrix (Fin p) (Fin p) ℝ)
    simpa [Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply] using
      congr_fun (congr_fun this i) j
  have hmap := map_affine_normalInverseWishartMeasure μ₀ 0 τ m Λ P
  simpa [hP_lin, hP_cong, hP_symm, add_zero] using hmap

end MarginalConditionalAndCongruence

section Witness

/-- Concrete nontrivial two-dimensional witness for `ProbabilityTheory.normalInverseWishartMeasure`:
verifies probability-measure normalization, strict density positivity at `(0, I₂)`, and
distinctness of the joint density at `μ = 0` versus `μ = (1, 0)`. -/
theorem exists_fin_two_normalInverseWishart_witness :
    let μ₀ : EuclideanSpace ℝ (Fin 2) := 0
    let Λ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let I₂ : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
      ⟨(1 : Matrix (Fin 2) (Fin 2) ℝ), Matrix.isHermitian_iff_isSelfAdjoint.mp
        Matrix.isHermitian_one⟩
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    IsProbabilityMeasure (normalInverseWishartMeasure μ₀ 1 4 Λ) ∧
      0 < normalInverseWishartPDFReal μ₀ 1 4 Λ (μ₀, I₂) ∧
      normalInverseWishartPDFReal μ₀ 1 4 Λ (x₁, I₂) <
        normalInverseWishartPDFReal μ₀ 1 4 Λ (μ₀, I₂) := by
  intro μ₀ Λ I₂ x₁
  have hΛ : Λ.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hm : ((2 : ℕ) : ℝ) - 1 < 4 := by norm_num
  have hI₂ : (I₂ : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  refine ⟨isProbabilityMeasure_normalInverseWishartMeasure μ₀ one_pos hm hΛ,
    normalInverseWishartPDFReal_pos μ₀ one_pos hm hΛ hI₂, ?_⟩
  rw [normalInverseWishartPDFReal_of_posDef μ₀ one_pos hm hΛ hI₂,
    normalInverseWishartPDFReal_of_posDef μ₀ one_pos hm hΛ hI₂]
  have hiw : 0 < inverseWishartPDFReal 4 Λ I₂ :=
    (inverseWishartPDFReal_pos_iff hΛ hm).mpr hI₂
  refine mul_lt_mul_of_pos_left ?_ hiw
  have hμ₀_sub : μ₀ - μ₀ = (0 : EuclideanSpace ℝ (Fin 2)) := sub_self μ₀
  rw [multivariateGaussianPDFReal_def]
  simp only [inv_one, one_smul, I₂, Matrix.det_one, Real.one_rpow, mul_one, hμ₀_sub, map_zero,
    inner_zero_right, neg_zero, zero_div, Real.exp_zero]
  have hc_pos : 0 < (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  refine mul_lt_of_lt_one_right hc_pos ?_
  rw [Real.exp_lt_one_iff]
  have hx₁_sub : x₁ - μ₀ = x₁ := sub_zero x₁
  have hid_lin : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x₁ = x₁ := by
    ext i; simp
  have hquad : inner ℝ (x₁ - μ₀)
      ((1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (x₁ - μ₀)) = 1 := by
    rw [hx₁_sub, hid_lin, EuclideanSpace.inner_eq_star_dotProduct]
    simp [x₁, dotProduct, Fin.sum_univ_two]
  rw [hquad]
  norm_num

end Witness

end ProbabilityTheory
