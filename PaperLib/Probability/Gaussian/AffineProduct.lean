module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Joint Affine Transformations of Independent Multivariate Gaussian Laws

Let $X \sim \mathcal{N}(\mu_1, \Sigma_1)$ on $\mathbb{R}^\iota$ and
$Y \sim \mathcal{N}(\mu_2, \Sigma_2)$ on $\mathbb{R}^\kappa$ be independent multivariate Gaussian
random vectors with positive-semidefinite covariance matrices $\Sigma_1, \Sigma_2$, and let
$A \in \mathbb{R}^{\nu \times \iota}$, $B \in \mathbb{R}^{\nu \times \kappa}$, and
$b \in \mathbb{R}^\nu$. Pushing the product measure $\mathcal{N}(\mu_1, \Sigma_1) \otimes
\mathcal{N}(\mu_2, \Sigma_2)$ forward along $(x, y) \mapsto b + A x + B y$ yields the
multivariate Gaussian law
\[
  \mathcal{N}\bigl(b + A\mu_1 + B\mu_2,\; A\Sigma_1 A^\top + B\Sigma_2 B^\top\bigr).
\]
This module establishes this pushforward identity directly from single-variable Gaussian affine
pushforwards and Gaussian convolution, together with the linear specialization ($b = 0$), the
scalar-weighted combination specialization $(x, y) \mapsto b + c_1 x + c_2 y$, and random-variable
`ProbabilityTheory.HasLaw` corollaries for independent multivariate Gaussian vectors.

## Main declarations

* `ProbabilityTheory.multivariateGaussian_prod_map_affine`: pushforward of
  `(multivariateGaussian μ₁ S₁).prod (multivariateGaussian μ₂ S₂)` under
  `fun p ↦ b + A.toEuclideanLin p.1 + B.toEuclideanLin p.2`.
* `ProbabilityTheory.multivariateGaussian_prod_map_linear`: linear specialization with `b = 0`.
* `ProbabilityTheory.multivariateGaussian_prod_map_smul_add_smul`: scalar-weighted combination
  `fun p ↦ b + c₁ • p.1 + c₂ • p.2`.
* `ProbabilityTheory.IndepFun.hasLaw_affine_add_multivariateGaussian`: law of
  `fun ω ↦ b + A.toEuclideanLin (X ω) + B.toEuclideanLin (Y ω)` for independent `X` and `Y`.
* `ProbabilityTheory.multivariateGaussian_add_independent`: independent sum law for
  `X ⟂ᵢ[P] Y` with multivariate Gaussian marginals.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Matrix MatrixOrder RealInnerProductSpace

namespace ProbabilityTheory

section AffineProduct

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]

/-- Pushing the product of two independent multivariate Gaussian measures forward under a joint
rectangular affine map `(x, y) ↦ b + A x + B y` produces the multivariate Gaussian measure with
mean `b + A μ₁ + B μ₂` and covariance matrix `A * S₁ * Aᵀ + B * S₂ * Bᵀ`. -/
theorem multivariateGaussian_prod_map_affine
    (μ₁ : EuclideanSpace ℝ ι) (μ₂ : EuclideanSpace ℝ κ)
    {S₁ : Matrix ι ι ℝ} {S₂ : Matrix κ κ ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (A : Matrix ν ι ℝ) (B : Matrix ν κ ℝ) (b : EuclideanSpace ℝ ν) :
    ((multivariateGaussian μ₁ S₁).prod (multivariateGaussian μ₂ S₂)).map
        (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
          b + A.toEuclideanLin p.1 + B.toEuclideanLin p.2) =
      multivariateGaussian (b + A.toEuclideanLin μ₁ + B.toEuclideanLin μ₂)
        (A * S₁ * Aᵀ + B * S₂ * Bᵀ) := by
  let γ₁ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian μ₁ S₁
  let γ₂ : Measure (EuclideanSpace ℝ κ) := multivariateGaussian μ₂ S₂
  let f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ν := fun x ↦ A.toEuclideanLin x + b
  let g : EuclideanSpace ℝ κ → EuclideanSpace ℝ ν := fun y ↦ B.toEuclideanLin y
  have hf_meas : Measurable f := by fun_prop
  have hg_meas : Measurable g := by fun_prop
  have hadd_meas : Measurable (fun q : EuclideanSpace ℝ ν × EuclideanSpace ℝ ν ↦ q.1 + q.2) :=
    by fun_prop
  have hcomp : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
        b + A.toEuclideanLin p.1 + B.toEuclideanLin p.2) =
      (fun q : EuclideanSpace ℝ ν × EuclideanSpace ℝ ν ↦ q.1 + q.2) ∘ Prod.map f g := by
    ext p i
    simp [f, g, add_comm, add_assoc]
  rw [hcomp, ← Measure.map_map hadd_meas (hf_meas.prodMap hg_meas),
    ← Measure.map_prod_map γ₁ γ₂ hf_meas hg_meas]
  change (γ₁.map f) ∗ (γ₂.map g) = _
  have hmap₁ : γ₁.map f = multivariateGaussian (b + A.toEuclideanLin μ₁) (A * S₁ * Aᵀ) := by
    simpa [γ₁, f, add_comm] using map_affine_multivariateGaussian μ₁ hS₁ A b
  have hmap₂ : γ₂.map g = multivariateGaussian (B.toEuclideanLin μ₂) (B * S₂ * Bᵀ) := by
    simpa [γ₂, g] using map_affine_multivariateGaussian μ₂ hS₂ B 0
  have hPSD₁ : (A * S₁ * Aᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS₁.mul_mul_conjTranspose_same A
  have hPSD₂ : (B * S₂ * Bᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS₂.mul_mul_conjTranspose_same B
  rw [hmap₁, hmap₂, multivariateGaussian_conv_multivariateGaussian _ _ hPSD₁ hPSD₂, add_assoc]

/-- Pushing the product of two independent multivariate Gaussian measures forward under a joint
rectangular linear map `(x, y) ↦ A x + B y` produces
`multivariateGaussian (A μ₁ + B μ₂) (A * S₁ * Aᵀ + B * S₂ * Bᵀ)`. -/
theorem multivariateGaussian_prod_map_linear
    (μ₁ : EuclideanSpace ℝ ι) (μ₂ : EuclideanSpace ℝ κ)
    {S₁ : Matrix ι ι ℝ} {S₂ : Matrix κ κ ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (A : Matrix ν ι ℝ) (B : Matrix ν κ ℝ) :
    ((multivariateGaussian μ₁ S₁).prod (multivariateGaussian μ₂ S₂)).map
        (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
          A.toEuclideanLin p.1 + B.toEuclideanLin p.2) =
      multivariateGaussian (A.toEuclideanLin μ₁ + B.toEuclideanLin μ₂)
        (A * S₁ * Aᵀ + B * S₂ * Bᵀ) := by
  simpa only [zero_add] using
    multivariateGaussian_prod_map_affine μ₁ μ₂ hS₁ hS₂ A B (0 : EuclideanSpace ℝ ν)

/-- Pushing the product of two independent multivariate Gaussian measures on the same index space
forward under `(x, y) ↦ b + c₁ • x + c₂ • y` produces
`multivariateGaussian (b + c₁ • μ₁ + c₂ • μ₂) (c₁ ^ 2 • S₁ + c₂ ^ 2 • S₂)`. -/
theorem multivariateGaussian_prod_map_smul_add_smul
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (c₁ c₂ : ℝ) (b : EuclideanSpace ℝ ι) :
    ((multivariateGaussian μ₁ S₁).prod (multivariateGaussian μ₂ S₂)).map
        (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ b + c₁ • p.1 + c₂ • p.2) =
      multivariateGaussian (b + c₁ • μ₁ + c₂ • μ₂) (c₁ ^ 2 • S₁ + c₂ ^ 2 • S₂) := by
  let A : Matrix ι ι ℝ := c₁ • (1 : Matrix ι ι ℝ)
  let B : Matrix ι ι ℝ := c₂ • (1 : Matrix ι ι ℝ)
  have hA_lin (x : EuclideanSpace ℝ ι) : A.toEuclideanLin x = c₁ • x := by simp [A]
  have hB_lin (y : EuclideanSpace ℝ ι) : B.toEuclideanLin y = c₂ • y := by simp [B]
  have hcov₁ : A * S₁ * Aᵀ = c₁ ^ 2 • S₁ := by simp [A, sq, smul_smul]
  have hcov₂ : B * S₂ * Bᵀ = c₂ ^ 2 • S₂ := by simp [B, sq, smul_smul]
  simpa only [hA_lin, hB_lin, hcov₁, hcov₂] using
    multivariateGaussian_prod_map_affine μ₁ μ₂ hS₁ hS₂ A B b

/-- Any joint rectangular affine combination `b + A X + B Y` of two independent multivariate
Gaussian random vectors `X ~ N(μ₁, S₁)` and `Y ~ N(μ₂, S₂)` has law
`multivariateGaussian (b + A μ₁ + B μ₂) (A * S₁ * Aᵀ + B * S₂ * Bᵀ)`. -/
theorem IndepFun.hasLaw_affine_add_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ κ}
    {μ₁ : EuclideanSpace ℝ ι} {μ₂ : EuclideanSpace ℝ κ}
    {S₁ : Matrix ι ι ℝ} {S₂ : Matrix κ κ ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (multivariateGaussian μ₁ S₁) P)
    (hY : HasLaw Y (multivariateGaussian μ₂ S₂) P)
    (A : Matrix ν ι ℝ) (B : Matrix ν κ ℝ) (b : EuclideanSpace ℝ ν) :
    HasLaw (fun ω ↦ b + A.toEuclideanLin (X ω) + B.toEuclideanLin (Y ω))
      (multivariateGaussian (b + A.toEuclideanLin μ₁ + B.toEuclideanLin μ₂)
        (A * S₁ * Aᵀ + B * S₂ * Bᵀ)) P := by
  have hprod : HasLaw (fun ω ↦ (X ω, Y ω))
      ((multivariateGaussian μ₁ S₁).prod (multivariateGaussian μ₂ S₂)) P :=
    hXY.hasLaw_prod hX hY
  refine ⟨by fun_prop, ?_⟩
  have hcomp :
      (fun ω ↦ b + A.toEuclideanLin (X ω) + B.toEuclideanLin (Y ω)) =
        (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
          b + A.toEuclideanLin p.1 + B.toEuclideanLin p.2) ∘ fun ω ↦ (X ω, Y ω) := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hprod.aemeasurable,
    hprod.map_eq]
  exact multivariateGaussian_prod_map_affine μ₁ μ₂ hS₁ hS₂ A B b

/-- The sum `X + Y` of two independent random vectors with laws `multivariateGaussian μ₁ S₁`
and `multivariateGaussian μ₂ S₂` (`S₁, S₂` positive semidefinite) has law
`multivariateGaussian (μ₁ + μ₂) (S₁ + S₂)`. -/
theorem multivariateGaussian_add_independent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : Ω → EuclideanSpace ℝ ι} {μ₁ μ₂ : EuclideanSpace ℝ ι}
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (multivariateGaussian μ₁ S₁) P)
    (hY : HasLaw Y (multivariateGaussian μ₂ S₂) P) :
    HasLaw (X + Y) (multivariateGaussian (μ₁ + μ₂) (S₁ + S₂)) P := by
  have h := hXY.hasLaw_affine_add_multivariateGaussian hS₁ hS₂ hX hY
    (1 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ) (0 : EuclideanSpace ℝ ι)
  have hfn :
      (fun ω ↦ (0 : EuclideanSpace ℝ ι) +
        (1 : Matrix ι ι ℝ).toEuclideanLin (X ω) +
        (1 : Matrix ι ι ℝ).toEuclideanLin (Y ω)) = X + Y := by
    ext ω i; simp
  have hmean :
      (0 : EuclideanSpace ℝ ι) +
        (1 : Matrix ι ι ℝ).toEuclideanLin μ₁ +
        (1 : Matrix ι ι ℝ).toEuclideanLin μ₂ = μ₁ + μ₂ := by
    ext i; simp
  have hcov :
      (1 : Matrix ι ι ℝ) * S₁ * (1 : Matrix ι ι ℝ)ᵀ +
        (1 : Matrix ι ι ℝ) * S₂ * (1 : Matrix ι ι ℝ)ᵀ = S₁ + S₂ := by
    simp
  rwa [hfn, hmean, hcov] at h

end AffineProduct

end ProbabilityTheory

end
