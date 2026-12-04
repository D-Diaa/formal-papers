/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.BrownianMotion.Geometric.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Invariance
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Linear Gaussian Ornstein–Uhlenbeck Laws, Geometric Brownian Motion, and Lamperti Reduction

This module develops closed-form transition laws, ergodic stationarity, quadratic Wasserstein
contraction, geometric Brownian variance and generator formulas, and Lamperti unit-diffusion
intertwining for one-dimensional and finite-dimensional stochastic differential equations, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Ornstein–Uhlenbeck transition law, multidimensional coordinates, and variation of constants**:
   closed-form Gaussian transition law
   $\mathcal{N}(e^{-\theta t} x_0, \frac{\sigma^2}{2\theta}(1 - e^{-2\theta t}))$, exact first two
   moments, Chapman–Kolmogorov composition, product-measure coordinate means and diagonal
   covariances, and pathwise variation-of-constants semigroup and forced linear ODE identities.
2. **Stationary Gaussian invariance, detailed balance, uniqueness, and $W_2$ convergence**:
   invariance and $L^2(\pi)$-symmetry of $\pi_{\theta,\sigma} = \mathcal{N}(0, \sigma^2/(2\theta))$,
   uniqueness of $\pi_{\theta,\sigma}$ among Gaussian invariant laws, exponential variance decay,
   synchronous Gaussian coupling bounds for $W_2(P_t(x_0), P_t(y_0))$ and $W_2(P_t(x_0), \pi)$,
   and convergence $W_2(P_t(x_0), \pi) \to 0$ as $t \to \infty$.
3. **Geometric Brownian motion variance and generator actions**: exact variance of
   `TauCeti.Probability.geometricBrownianMotion` and explicit Itô generator actions on $\log$ and
   power observables.
4. **Lamperti unit-diffusion transform and generator intertwining**: unit-diffusion transform
   $h(x) = \int_{x_0}^x \sigma(u)^{-1}\,\mathrm{d}u$, first and second derivatives, strict
   monotonicity, exact reduced-drift and unit-volatility identities, and $C^2$ generator
   intertwining.

## Main definitions

* `PaperLib.Probability.SDE.ornsteinUhlenbeckKernelLaw`: closed-form Gaussian transition law
  $P_t(x_0)$ of the centered one-dimensional Ornstein–Uhlenbeck process.
* `PaperLib.Probability.SDE.multiOUKernelLaw`: multidimensional isotropic Ornstein–Uhlenbeck
  transition law on $\mathbb{R}^d$ as a product of independent coordinate transition laws.
* `PaperLib.Probability.SDE.multiOUVariationOfConstants`: pathwise variation-of-constants flow
  $X_t^i = e^{-\theta t}(x_0^i + \sigma I_t^i)$.
* `PaperLib.Probability.SDE.ornsteinUhlenbeckStationaryLaw`: stationary centered Gaussian law
  $\pi_{\theta,\sigma} = \mathcal{N}(0, \mathrm{toNNReal}(\sigma^2/(2\theta)))$.
* `PaperLib.Probability.SDE.lampertiUnitDiffusionTransform`: Lamperti variance-stabilizing
  coordinate transform $h(x) = \int_{x_0}^x \sigma(u)^{-1}\,\mathrm{d}u$.

## Main results

* `PaperLib.Probability.SDE.ornsteinUhlenbeckKernelLaw_chapmanKolmogorov`: Chapman–Kolmogorov
  semigroup consistency for `ornsteinUhlenbeckKernelLaw`.
* `PaperLib.Probability.SDE.covariance_eval_multiOUKernelLaw`: diagonal covariance of the
  multidimensional Ornstein–Uhlenbeck transition law.
* `PaperLib.Probability.SDE.hasDerivAt_multiOUVariationOfConstants`: forced linear ODE satisfied
  by `multiOUVariationOfConstants`.
* `PaperLib.Probability.SDE.ornsteinUhlenbeck_stationaryGaussian_invariance`,
  `PaperLib.Probability.SDE.ornsteinUhlenbeckKernelLaw_detailedBalance`,
  `PaperLib.Probability.SDE.ornsteinUhlenbeckKernelLaw_stationaryGaussian_unique`: invariance,
  reversibility, and Gaussian uniqueness of $\pi_{\theta,\sigma}$.
* `PaperLib.Probability.SDE.wassersteinEDist_two_ornsteinUhlenbeckKernelLaw_le`,
  `PaperLib.Probability.SDE.wassersteinEDist_two_ornsteinUhlenbeckKernelLaw_stationary_le`,
  `PaperLib.Probability.SDE.tendsto_wassersteinEDist_two_ornsteinUhlenbeckKernelLaw_stationary`:
  synchronous Gaussian coupling bounds and convergence to stationarity in $W_2$.
* `PaperLib.Probability.SDE.variance_geometricBrownianMotion`,
  `PaperLib.Probability.SDE.geometricBrownianGenerator_log`,
  `PaperLib.Probability.SDE.geometricBrownianGenerator_rpow`: variance of geometric Brownian
  motion and Itô generator identities on $\log$ and power observables.
* `PaperLib.Probability.SDE.lampertiUnitDiffusionTransform_itoDrift`,
  `PaperLib.Probability.SDE.lampertiUnitDiffusionTransform_generator_intertwining`: unit-diffusion
  drift reduction and $C^2$ generator intertwining under the Lamperti transform.

## References

* [O. Kallenberg, *Foundations of modern probability*][kallenberg2021] (2021), 3rd ed., Probability
  Theory and Stochastic Modelling **99**, Springer Nature Switzerland, Ch. 8 & Ch. 19,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61870-4.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts
  in Mathematics **113**, Springer-Verlag, New York (1991), §5.2 & §5.6.
* C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften
  **338**, Springer-Verlag, Berlin (2009), Ch. 6, doi:10.1007/978-3-540-71050-9,
  ISBN 978-3-540-71049-3.

## Tags

Ornstein-Uhlenbeck process, Wasserstein contraction, geometric Brownian motion, Lamperti transform
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace PaperLib.Probability.SDE

private lemma exp_neg_mul_sq (θ t : ℝ) : Real.exp (-θ * t) ^ 2 = Real.exp (-2 * θ * t) := by
  rw [sq, ← Real.exp_add]
  congr 1
  ring

private lemma exp_neg_mul_add (θ s t : ℝ) :
    Real.exp (-θ * (s + t)) = Real.exp (-θ * t) * Real.exp (-θ * s) := by
  rw [← Real.exp_add]
  congr 1
  ring

private lemma gaussianReal_zero_one_map_add_sqrt_mul (m : ℝ) (v : ℝ≥0) :
    (ProbabilityTheory.gaussianReal 0 1).map (fun z : ℝ ↦ m + Real.sqrt v * z) =
      ProbabilityTheory.gaussianReal m v := by
  rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
  simp only [mul_zero, add_zero, mul_one]
  congr 1
  apply NNReal.coe_injective
  simp only [NNReal.coe_mk, Real.sq_sqrt (NNReal.coe_nonneg v)]

section OrnsteinUhlenbeckTransitionLaw

/-- Closed-form Gaussian transition law
$\mathcal{N}\bigl(e^{-\theta t} x_0, \frac{\sigma^2}{2\theta}(1 - e^{-2\theta t})\bigr)$
of the centered one-dimensional Ornstein–Uhlenbeck process with mean-reversion rate $\theta$,
volatility $\sigma$, horizon $t$, and initial state $x_0$. -/
noncomputable def ornsteinUhlenbeckKernelLaw (θ σ t x₀ : ℝ) : Measure ℝ :=
  ProbabilityTheory.gaussianReal (Real.exp (-θ * t) * x₀)
    (Real.toNNReal ((σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * θ * t))))

private noncomputable def ouKernel (θ σ t : ℝ) : ProbabilityTheory.Kernel ℝ ℝ :=
  (ProbabilityTheory.Kernel.id ×ₖ
    ProbabilityTheory.Kernel.const ℝ (ProbabilityTheory.gaussianReal 0 1)).map
    (fun p : ℝ × ℝ ↦
      Real.exp (-θ * t) * p.1 +
        Real.sqrt (Real.toNNReal ((σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * θ * t)))) * p.2)

private lemma ouKernel_isMarkov (θ σ t : ℝ) : ProbabilityTheory.IsMarkovKernel (ouKernel θ σ t) :=
  ProbabilityTheory.Kernel.IsMarkovKernel.map _ (by fun_prop)

private lemma ouKernel_apply (θ σ t x₀ : ℝ) :
    ouKernel θ σ t x₀ = ornsteinUhlenbeckKernelLaw θ σ t x₀ := by
  rw [ouKernel, ProbabilityTheory.Kernel.map_apply _ (by fun_prop),
    ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.id_apply,
    ProbabilityTheory.Kernel.const_apply]
  have hprod : (Measure.dirac x₀).prod (ProbabilityTheory.gaussianReal 0 1) =
      (ProbabilityTheory.gaussianReal 0 1).map (fun z : ℝ ↦ (x₀, z)) := by
    ext s hs
    rw [Measure.prod_apply hs, lintegral_dirac, Measure.map_apply (by fun_prop) hs]
  rw [hprod, Measure.map_map (by fun_prop) (by fun_prop)]
  exact gaussianReal_zero_one_map_add_sqrt_mul (Real.exp (-θ * t) * x₀)
    (Real.toNNReal ((σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * θ * t))))

private lemma ouVar_nonneg {θ t : ℝ} (hθ : 0 < θ) (ht : 0 ≤ t) (σ : ℝ) :
    0 ≤ (σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * θ * t)) := by
  refine mul_nonneg (div_nonneg (sq_nonneg σ) (by positivity)) ?_
  have hle : -2 * θ * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) ht
  linarith [Real.exp_le_one_iff.mpr hle]

private lemma bind_gaussianReal_ornsteinUhlenbeckKernelLaw (m₀ : ℝ) (v₀ : ℝ≥0) (θ σ t : ℝ) :
    (ProbabilityTheory.gaussianReal m₀ v₀).bind (ornsteinUhlenbeckKernelLaw θ σ t) =
      ProbabilityTheory.gaussianReal (Real.exp (-θ * t) * m₀)
        (NNReal.mk (Real.exp (-2 * θ * t)) (Real.exp_nonneg _) * v₀ +
          Real.toNNReal ((σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * θ * t)))) := by
  -- Step 1: Rewrite `ornsteinUhlenbeckKernelLaw` as the affine pushforward kernel `ouKernel`.
  have hfun : ornsteinUhlenbeckKernelLaw θ σ t = ouKernel θ σ t :=
    funext fun x ↦ (ouKernel_apply θ σ t x).symm
  rw [hfun]
  let b : ℝ := Real.exp (-θ * t)
  let s_t : ℝ := Real.sqrt (Real.toNNReal ((σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * θ * t))))
  let T : ℝ × ℝ → ℝ := fun p ↦ (0 + b * p.1) + (0 + s_t * p.2)
  have hker : ouKernel θ σ t =
      (ProbabilityTheory.Kernel.id ×ₖ
        ProbabilityTheory.Kernel.const ℝ (ProbabilityTheory.gaussianReal 0 1)).map T := by
    rw [ouKernel]
    congr 1
    funext p
    dsimp [T, b, s_t]
    ring
  -- Step 2: Convert kernel composition with `N(m₀, v₀)` to convolution of affine Gaussians.
  change ouKernel θ σ t ∘ₘ ProbabilityTheory.gaussianReal m₀ v₀ = _
  rw [hker, ← Measure.map_comp _ _ (by dsimp [T]; fun_prop),
    ← Measure.compProd_eq_comp_prod, Measure.compProd_const]
  have hconv :
      ((ProbabilityTheory.gaussianReal m₀ v₀).prod (ProbabilityTheory.gaussianReal 0 1)).map T =
        ((ProbabilityTheory.gaussianReal m₀ v₀).map (fun y ↦ 0 + b * y)) ∗
          ((ProbabilityTheory.gaussianReal 0 1).map (fun z ↦ 0 + s_t * z)) := by
    rw [Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
  -- Step 3: Evaluate the Gaussian convolution parameters.
  rw [hconv, TauCeti.Probability.gaussianReal_map_const_add_const_mul,
    TauCeti.Probability.gaussianReal_map_const_add_const_mul]
  simp only [zero_add, mul_zero, mul_one, ProbabilityTheory.gaussianReal_conv_gaussianReal]
  congr 1
  · simp [b]
  · congr 1
    · apply NNReal.coe_injective
      simp only [b, NNReal.coe_mul, NNReal.coe_mk, exp_neg_mul_sq]
    · apply NNReal.coe_injective
      simp only [s_t, NNReal.coe_mk, Real.sq_sqrt (NNReal.coe_nonneg _)]

/-- Definitional formula for `PaperLib.Probability.SDE.ornsteinUhlenbeckKernelLaw`. -/
theorem ornsteinUhlenbeckKernelLaw_def (θ σ t x₀ : ℝ) :
    ornsteinUhlenbeckKernelLaw θ σ t x₀ =
      ProbabilityTheory.gaussianReal (Real.exp (-θ * t) * x₀)
        (Real.toNNReal ((σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * θ * t)))) := by
  rfl

/-- Every Ornstein–Uhlenbeck transition law is a probability measure on $\mathbb{R}$. -/
instance isProbabilityMeasure_ornsteinUhlenbeckKernelLaw (θ σ t x₀ : ℝ) :
    IsProbabilityMeasure (ornsteinUhlenbeckKernelLaw θ σ t x₀) := by
  rw [ornsteinUhlenbeckKernelLaw_def]
  infer_instance

/-- At horizon $t = 0$, the Ornstein–Uhlenbeck transition law collapses to the Dirac mass at
$x_0$. -/
@[simp]
theorem ornsteinUhlenbeckKernelLaw_zero (θ σ x₀ : ℝ) :
    ornsteinUhlenbeckKernelLaw θ σ 0 x₀ = Measure.dirac x₀ := by
  simp [ornsteinUhlenbeckKernelLaw_def, ProbabilityTheory.gaussianReal_zero_var]

/-- Mean of the identity coordinate under the Ornstein–Uhlenbeck transition law:
$\mathbb{E}[X_t \mid X_0 = x_0] = e^{-\theta t} x_0$. -/
@[simp]
theorem integral_id_ornsteinUhlenbeckKernelLaw (θ σ t x₀ : ℝ) :
    ∫ x, x ∂(ornsteinUhlenbeckKernelLaw θ σ t x₀) = Real.exp (-θ * t) * x₀ := by
  rw [ornsteinUhlenbeckKernelLaw_def, ProbabilityTheory.integral_id_gaussianReal]

/-- Variance of the identity coordinate under the Ornstein–Uhlenbeck transition law for $\theta > 0$
and $t \ge 0$: $\mathrm{Var}(X_t \mid X_0 = x_0) = \frac{\sigma^2}{2\theta}(1 - e^{-2\theta t})$. -/
theorem variance_id_ornsteinUhlenbeckKernelLaw {θ t : ℝ} (hθ : 0 < θ) (ht : 0 ≤ t)
    (σ x₀ : ℝ) :
    Var[id; ornsteinUhlenbeckKernelLaw θ σ t x₀] =
      (σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * θ * t)) := by
  rw [ornsteinUhlenbeckKernelLaw_def, ProbabilityTheory.variance_id_gaussianReal,
    Real.coe_toNNReal _ (ouVar_nonneg hθ ht σ)]

/-- Second raw moment of the Ornstein–Uhlenbeck transition law for $\theta > 0$ and $t \ge 0$:
$\mathbb{E}[X_t^2 \mid X_0 = x_0] = \frac{\sigma^2}{2\theta}(1 - e^{-2\theta t}) +
(e^{-\theta t} x_0)^2$. -/
theorem integral_sq_ornsteinUhlenbeckKernelLaw {θ t : ℝ} (hθ : 0 < θ) (ht : 0 ≤ t)
    (σ x₀ : ℝ) :
    ∫ x, x ^ 2 ∂(ornsteinUhlenbeckKernelLaw θ σ t x₀) =
      (σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * θ * t)) + (Real.exp (-θ * t) * x₀) ^ 2 := by
  rw [ornsteinUhlenbeckKernelLaw_def, TauCeti.Probability.integral_sq_gaussianReal,
    Real.coe_toNNReal _ (ouVar_nonneg hθ ht σ)]

/-- Chapman–Kolmogorov semigroup consistency for `ornsteinUhlenbeckKernelLaw`: for $\theta > 0$
and $s, t \ge 0$, integrating $P_t(y, \cdot)$ against $P_s(x_0, \mathrm{d}y)$ yields
$P_{s+t}(x_0, \cdot)$. -/
theorem ornsteinUhlenbeckKernelLaw_chapmanKolmogorov {θ s t : ℝ} (hθ : 0 < θ) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (σ x₀ : ℝ) :
    (ornsteinUhlenbeckKernelLaw θ σ s x₀).bind (ornsteinUhlenbeckKernelLaw θ σ t) =
      ornsteinUhlenbeckKernelLaw θ σ (s + t) x₀ := by
  rw [ornsteinUhlenbeckKernelLaw_def, bind_gaussianReal_ornsteinUhlenbeckKernelLaw,
    ornsteinUhlenbeckKernelLaw_def]
  congr 1
  · rw [exp_neg_mul_add]
    ring
  · apply NNReal.coe_injective
    rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk,
      Real.coe_toNNReal _ (ouVar_nonneg hθ hs σ),
      Real.coe_toNNReal _ (ouVar_nonneg hθ ht σ),
      Real.coe_toNNReal _ (ouVar_nonneg hθ (add_nonneg hs ht) σ),
      show -2 * θ * (s + t) = -(2 * θ) * (s + t) by ring, exp_neg_mul_add,
      show -(2 * θ) * t = -2 * θ * t by ring, show -(2 * θ) * s = -2 * θ * s by ring]
    ring

/-- Multidimensional isotropic Ornstein–Uhlenbeck transition law on $\mathbb{R}^d$, defined as the
product of independent one-dimensional transition laws across coordinates. -/
noncomputable def multiOUKernelLaw (d : ℕ) (θ σ t : ℝ) (x₀ : Fin d → ℝ) :
    Measure (Fin d → ℝ) :=
  MeasureTheory.Measure.pi (fun i ↦ ornsteinUhlenbeckKernelLaw θ σ t (x₀ i))

/-- Definitional formula for `PaperLib.Probability.SDE.multiOUKernelLaw`. -/
theorem multiOUKernelLaw_def (d : ℕ) (θ σ t : ℝ) (x₀ : Fin d → ℝ) :
    multiOUKernelLaw d θ σ t x₀ =
      MeasureTheory.Measure.pi (fun i ↦ ornsteinUhlenbeckKernelLaw θ σ t (x₀ i)) := by
  rfl

/-- Every multidimensional Ornstein–Uhlenbeck transition law is a probability measure on
$\mathbb{R}^d$. -/
instance isProbabilityMeasure_multiOUKernelLaw (d : ℕ) (θ σ t : ℝ) (x₀ : Fin d → ℝ) :
    IsProbabilityMeasure (multiOUKernelLaw d θ σ t x₀) := by
  rw [multiOUKernelLaw_def]
  infer_instance

/-- Coordinate-wise mean of the multidimensional Ornstein–Uhlenbeck transition law:
$\mathbb{E}[X_t^i \mid X_0 = x_0] = e^{-\theta t} x_0^i$. -/
theorem integral_eval_multiOUKernelLaw (d : ℕ) (θ σ t : ℝ) (x₀ : Fin d → ℝ) (i : Fin d) :
    ∫ x, x i ∂(multiOUKernelLaw d θ σ t x₀) = Real.exp (-θ * t) * x₀ i := by
  rw [multiOUKernelLaw_def, MeasureTheory.integral_eval,
    integral_id_ornsteinUhlenbeckKernelLaw]

/-- Diagonal covariance matrix of the multidimensional Ornstein–Uhlenbeck transition law for
$\theta > 0$ and $t \ge 0$:
$\mathrm{Cov}(X_t^i, X_t^j \mid X_0 = x_0) = \delta_{ij}\,\frac{\sigma^2}{2\theta}
(1 - e^{-2\theta t})$. -/
theorem covariance_eval_multiOUKernelLaw (d : ℕ) {θ t : ℝ} (hθ : 0 < θ) (ht : 0 ≤ t)
    (σ : ℝ) (x₀ : Fin d → ℝ) (i j : Fin d) :
    ∫ x, (x i - Real.exp (-θ * t) * x₀ i) * (x j - Real.exp (-θ * t) * x₀ j)
        ∂(multiOUKernelLaw d θ σ t x₀) =
      if i = j then (σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * θ * t)) else 0 := by
  let μ := fun k : Fin d ↦ ornsteinUhlenbeckKernelLaw θ σ t (x₀ k)
  let f : Fin d → ℝ → ℝ := fun k y ↦ y - Real.exp (-θ * t) * x₀ k
  have hm : ∀ k, Continuous (f k) := fun k ↦ by dsimp [f]; fun_prop
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, multiOUKernelLaw_def]
    simp_rw [← sq]
    have hcomp :
        ∫ x : Fin d → ℝ, (x i - Real.exp (-θ * t) * x₀ i) ^ 2 ∂(MeasureTheory.Measure.pi μ) =
          ∫ y, (y - Real.exp (-θ * t) * x₀ i) ^ 2 ∂(μ i) :=
      MeasureTheory.integral_comp_eval (μ := μ) (i := i)
        (f := fun y : ℝ ↦ (y - Real.exp (-θ * t) * x₀ i) ^ 2) (by fun_prop)
    have hvar : Var[id; μ i] = ∫ y, (y - Real.exp (-θ * t) * x₀ i) ^ 2 ∂(μ i) := by
      rw [ProbabilityTheory.variance_eq_integral measurable_id.aemeasurable]
      have hmean : (μ i)[id] = Real.exp (-θ * t) * x₀ i :=
        integral_id_ornsteinUhlenbeckKernelLaw θ σ t (x₀ i)
      rw [hmean]
      rfl
    rw [hcomp, ← hvar]
    exact variance_id_ornsteinUhlenbeckKernelLaw hθ ht σ (x₀ i)
  · simp only [hij, ↓reduceIte, multiOUKernelLaw_def]
    have hindep :
        (fun x : Fin d → ℝ ↦ f i (x i)) ⟂ᵢ[MeasureTheory.Measure.pi μ]
          (fun x : Fin d → ℝ ↦ f j (x j)) :=
      (ProbabilityTheory.iIndepFun_pi (μ := μ) (X := f)
        fun k ↦ (hm k).measurable.aemeasurable).indepFun hij
    have hint : ∀ k : Fin d, ∫ y, f k y ∂(μ k) = 0 := fun k ↦ by
      have hid : Integrable (fun y : ℝ ↦ y) (μ k) := by
        change Integrable (id : ℝ → ℝ) (μ k)
        rw [show μ k = ornsteinUhlenbeckKernelLaw θ σ t (x₀ k) from rfl,
          ornsteinUhlenbeckKernelLaw_def]
        exact (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
      dsimp [f]
      rw [MeasureTheory.integral_sub hid (integrable_const _), MeasureTheory.integral_const,
        probReal_univ, one_smul]
      have hmean : ∫ y, y ∂(μ k) = Real.exp (-θ * t) * x₀ k :=
        integral_id_ornsteinUhlenbeckKernelLaw θ σ t (x₀ k)
      linarith
    rw [hindep.integral_fun_mul_eq_mul_integral
      ((hm i).measurable.comp (measurable_pi_apply i)).aestronglyMeasurable
      ((hm j).measurable.comp (measurable_pi_apply j)).aestronglyMeasurable,
      MeasureTheory.integral_comp_eval (μ := μ) (i := i) (hm i).aestronglyMeasurable,
      MeasureTheory.integral_comp_eval (μ := μ) (i := j) (hm j).aestronglyMeasurable,
      hint i, hint j, mul_zero]

/-- Pathwise variation-of-constants solution
$X_t^i = e^{-\theta t}\bigl(x_0^i + \sigma\,I_t^i\bigr)$ driven by an integrated noise or forcing
path $I : \mathbb{R} \to \mathbb{R}^d$. -/
noncomputable def multiOUVariationOfConstants {d : ℕ} (θ σ : ℝ) (x₀ : Fin d → ℝ)
    (I : ℝ → Fin d → ℝ) (t : ℝ) (i : Fin d) : ℝ :=
  Real.exp (-θ * t) * (x₀ i + σ * I t i)

/-- Definitional formula for `PaperLib.Probability.SDE.multiOUVariationOfConstants`. -/
theorem multiOUVariationOfConstants_def {d : ℕ} (θ σ : ℝ) (x₀ : Fin d → ℝ)
    (I : ℝ → Fin d → ℝ) (t : ℝ) (i : Fin d) :
    multiOUVariationOfConstants θ σ x₀ I t i = Real.exp (-θ * t) * (x₀ i + σ * I t i) := by
  rfl

/-- At initial time $t = 0$, if $I(0) = 0$ then `multiOUVariationOfConstants` starts at $x_0$. -/
theorem multiOUVariationOfConstants_zero {d : ℕ} (θ σ : ℝ) (x₀ : Fin d → ℝ)
    {I : ℝ → Fin d → ℝ} (hI : I 0 = 0) :
    multiOUVariationOfConstants θ σ x₀ I 0 = x₀ := by
  ext i
  simp [multiOUVariationOfConstants_def, hI]

/-- Additive semigroup flow identity for `multiOUVariationOfConstants`:
$X_{s+t}^i = e^{-\theta t} X_s^i + \sigma e^{-\theta(s+t)}(I_{s+t}^i - I_s^i)$. -/
theorem multiOUVariationOfConstants_add {d : ℕ} (θ σ : ℝ) (x₀ : Fin d → ℝ)
    (I : ℝ → Fin d → ℝ) (s t : ℝ) (i : Fin d) :
    multiOUVariationOfConstants θ σ x₀ I (s + t) i =
      Real.exp (-θ * t) * multiOUVariationOfConstants θ σ x₀ I s i +
        σ * Real.exp (-θ * (s + t)) * (I (s + t) i - I s i) := by
  simp only [multiOUVariationOfConstants_def]
  rw [exp_neg_mul_add]
  ring

/-- Exact forced linear ODE for `multiOUVariationOfConstants`: whenever
$\frac{\mathrm{d}}{\mathrm{d}t} I_t^i = e^{\theta t} g(t)^i$, the path $X_t^i$ satisfies
$\frac{\mathrm{d}}{\mathrm{d}t} X_t^i = -\theta X_t^i + \sigma g(t)^i$. -/
theorem hasDerivAt_multiOUVariationOfConstants {d : ℕ} (θ σ : ℝ) (x₀ : Fin d → ℝ)
    {I g : ℝ → Fin d → ℝ} {t : ℝ} {i : Fin d}
    (hI : HasDerivAt (fun u ↦ I u i) (Real.exp (θ * t) * g t i) t) :
    HasDerivAt (fun u ↦ multiOUVariationOfConstants θ σ x₀ I u i)
      (-θ * multiOUVariationOfConstants θ σ x₀ I t i + σ * g t i) t := by
  have hexp_arg : HasDerivAt (fun u ↦ -θ * u) (-θ) t := by
    simpa using (hasDerivAt_id t).const_mul (-θ)
  have hexp : HasDerivAt (fun u ↦ Real.exp (-θ * u)) (Real.exp (-θ * t) * -θ) t :=
    hexp_arg.exp
  have hfac : HasDerivAt (fun u ↦ x₀ i + σ * I u i)
      (σ * (Real.exp (θ * t) * g t i)) t := by
    simpa using (hI.const_mul σ).const_add (x₀ i)
  have hone : Real.exp (-θ * t) * Real.exp (θ * t) = 1 := by
    rw [← Real.exp_add]
    simp
  have hderiv :
      Real.exp (-θ * t) * -θ * (x₀ i + σ * I t i) +
          Real.exp (-θ * t) * (σ * (Real.exp (θ * t) * g t i)) =
        -θ * multiOUVariationOfConstants θ σ x₀ I t i + σ * g t i := by
    rw [multiOUVariationOfConstants_def]
    calc
      Real.exp (-θ * t) * -θ * (x₀ i + σ * I t i) +
          Real.exp (-θ * t) * (σ * (Real.exp (θ * t) * g t i))
        = Real.exp (-θ * t) * -θ * (x₀ i + σ * I t i) +
            σ * (Real.exp (-θ * t) * Real.exp (θ * t)) * g t i := by ring
      _ = -θ * (Real.exp (-θ * t) * (x₀ i + σ * I t i)) + σ * g t i := by
          rw [hone]
          ring
  simpa only [multiOUVariationOfConstants, Pi.mul_def] using hderiv ▸ hexp.mul hfac

end OrnsteinUhlenbeckTransitionLaw

section StationarityReversibilityAndWasserstein

/-- Stationary centered Gaussian law
$\pi_{\theta,\sigma} = \mathcal{N}\bigl(0, \mathrm{toNNReal}(\frac{\sigma^2}{2\theta})\bigr)$
of the one-dimensional Ornstein–Uhlenbeck process. -/
noncomputable def ornsteinUhlenbeckStationaryLaw (θ σ : ℝ) : Measure ℝ :=
  ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2 / (2 * θ)))

/-- Definitional formula for
`PaperLib.Probability.SDE.ornsteinUhlenbeckStationaryLaw`. -/
theorem ornsteinUhlenbeckStationaryLaw_def (θ σ : ℝ) :
    ornsteinUhlenbeckStationaryLaw θ σ =
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2 / (2 * θ))) := by
  rfl

/-- `PaperLib.Probability.SDE.ornsteinUhlenbeckStationaryLaw` is a probability measure on
$\mathbb{R}$. -/
instance isProbabilityMeasure_ornsteinUhlenbeckStationaryLaw (θ σ : ℝ) :
    IsProbabilityMeasure (ornsteinUhlenbeckStationaryLaw θ σ) := by
  rw [ornsteinUhlenbeckStationaryLaw_def]
  infer_instance

/-- Invariance of `ornsteinUhlenbeckStationaryLaw` under `ornsteinUhlenbeckKernelLaw`: for all
$\theta > 0$, $t \ge 0$, and $\sigma \in \mathbb{R}$,
$\pi_{\theta,\sigma}.\mathrm{bind}(P_t) = \pi_{\theta,\sigma}$. -/
theorem ornsteinUhlenbeck_stationaryGaussian_invariance {θ t : ℝ} (hθ : 0 < θ) (ht : 0 ≤ t)
    (σ : ℝ) :
    (ornsteinUhlenbeckStationaryLaw θ σ).bind (ornsteinUhlenbeckKernelLaw θ σ t) =
      ornsteinUhlenbeckStationaryLaw θ σ := by
  rw [ornsteinUhlenbeckStationaryLaw_def, bind_gaussianReal_ornsteinUhlenbeckKernelLaw]
  congr 1
  · ring
  · apply NNReal.coe_injective
    have hv_nn : 0 ≤ σ ^ 2 / (2 * θ) := div_nonneg (sq_nonneg σ) (by positivity)
    rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hv_nn,
      Real.coe_toNNReal _ (ouVar_nonneg hθ ht σ)]
    ring

private lemma map_planar_reflection_gaussianReal {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)).map
      (fun p : ℝ × ℝ ↦ (c * p.1 + s * p.2, s * p.1 - c * p.2)) =
      (ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1) := by
  have hc1 : -1 ≤ c := by nlinarith [sq_nonneg s]
  have hc2 : c ≤ 1 := by nlinarith [sq_nonneg s]
  by_cases hs : 0 ≤ s
  · let α := Real.arccos c
    have hcos : Real.cos α = c := Real.cos_arccos hc1 hc2
    have hsin : Real.sin α = s := by
      rw [Real.sin_arccos, show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq hs]
    simpa only [hcos, hsin] using
      (TauCeti.Probability.measurePreserving_reflection_gaussianReal α).map_eq
  · push Not at hs
    let α := -Real.arccos c
    have hcos : Real.cos α = c := by rw [Real.cos_neg, Real.cos_arccos hc1 hc2]
    have hsin : Real.sin α = s := by
      rw [Real.sin_neg, Real.sin_arccos, show 1 - c ^ 2 = (-s) ^ 2 by linarith,
        Real.sqrt_sq (by linarith), neg_neg]
    simpa only [hcos, hsin] using
      (TauCeti.Probability.measurePreserving_reflection_gaussianReal α).map_eq

private lemma compProd_ouKernel_eq_map {θ t : ℝ} (hθ : 0 < θ) (ht : 0 ≤ t) (σ : ℝ) :
    let v_inf : ℝ := σ ^ 2 / (2 * θ)
    let c : ℝ := Real.exp (-θ * t)
    let s : ℝ := Real.sqrt (1 - Real.exp (-2 * θ * t))
    (ornsteinUhlenbeckStationaryLaw θ σ) ⊗ₘ (ouKernel θ σ t) =
      ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦ (Real.sqrt v_inf * p.1, Real.sqrt v_inf * (c * p.1 + s * p.2))) := by
  intro v_inf c s
  have : ProbabilityTheory.IsMarkovKernel (ouKernel θ σ t) := ouKernel_isMarkov θ σ t
  have hv_nonneg : 0 ≤ v_inf := div_nonneg (sq_nonneg σ) (by positivity)
  have hv_t : Real.sqrt (Real.toNNReal ((σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * θ * t)))) =
      Real.sqrt v_inf * s := by
    rw [Real.coe_toNNReal _ (ouVar_nonneg hθ ht σ), Real.sqrt_mul hv_nonneg]
  -- Step 1: Express the stationary law as a scaled standard Gaussian.
  have hπ : ornsteinUhlenbeckStationaryLaw θ σ =
      (ProbabilityTheory.gaussianReal 0 1).map (fun u : ℝ ↦ 0 + Real.sqrt v_inf * u) := by
    rw [ornsteinUhlenbeckStationaryLaw_def,
      ← gaussianReal_zero_one_map_add_sqrt_mul 0 (Real.toNNReal v_inf),
      Real.coe_toNNReal _ hv_nonneg]
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (Real.sqrt v_inf * p.1, Real.sqrt v_inf * (c * p.1 + s * p.2))
  have hΦ : Measurable Φ := by dsimp [Φ]; fun_prop
  -- Step 2: Match the composition-product with the 2D Gaussian pushforward via Tonelli.
  ext E hE
  rw [Measure.compProd_apply hE, Measure.map_apply hΦ hE]
  have hslice : ∀ x : ℝ, ouKernel θ σ t x (Prod.mk x ⁻¹' E) =
      ∫⁻ z, E.indicator 1
          (x, Real.exp (-θ * t) * x +
            Real.sqrt (Real.toNNReal ((σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * θ * t)))) * z)
        ∂(ProbabilityTheory.gaussianReal 0 1) := by
    intro x
    have hkx : ouKernel θ σ t x =
        (ProbabilityTheory.gaussianReal 0 1).map
          (fun z : ℝ ↦ Real.exp (-θ * t) * x +
            Real.sqrt (Real.toNNReal ((σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * θ * t)))) * z) := by
      rw [ouKernel_apply, ornsteinUhlenbeckKernelLaw_def,
        ← gaussianReal_zero_one_map_add_sqrt_mul]
    rw [hkx, Measure.map_apply (by fun_prop) (hE.preimage measurable_prodMk_left),
      ← lintegral_indicator_one ((hE.preimage measurable_prodMk_left).preimage (by fun_prop))]
    rfl
  simp_rw [hslice]
  have hmeas_inner : Measurable (fun x : ℝ ↦ ∫⁻ z, E.indicator 1
      (x, Real.exp (-θ * t) * x +
        Real.sqrt (Real.toNNReal ((σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * θ * t)))) * z)
      ∂(ProbabilityTheory.gaussianReal 0 1)) :=
    (measurable_const.indicator (hE.preimage (by fun_prop)) :
      Measurable fun q : ℝ × ℝ ↦ E.indicator (1 : ℝ × ℝ → ℝ≥0∞)
        (q.1, Real.exp (-θ * t) * q.1 +
          Real.sqrt (Real.toNNReal ((σ ^ 2 / (2 * θ)) * (1 -
            Real.exp (-2 * θ * t)))) * q.2)).lintegral_prod_right'
  rw [hπ, lintegral_map hmeas_inner (by fun_prop), ← lintegral_indicator_one (hE.preimage hΦ),
    MeasureTheory.lintegral_prod ((Φ ⁻¹' E).indicator (1 : ℝ × ℝ → ℝ≥0∞))
      (measurable_const.indicator (hE.preimage hΦ)).aemeasurable]
  refine lintegral_congr fun u ↦ lintegral_congr fun z ↦ ?_
  simp only [hv_t, Φ]
  have hpair : (0 + Real.sqrt v_inf * u,
      c * (0 + Real.sqrt v_inf * u) + Real.sqrt v_inf * s * z) =
      (Real.sqrt v_inf * u, Real.sqrt v_inf * (c * u + s * z)) := by ext <;> ring
  rw [hpair]
  by_cases hmem : (Real.sqrt v_inf * u, Real.sqrt v_inf * (c * u + s * z)) ∈ E
  · have hp : (u, z) ∈ (fun p : ℝ × ℝ ↦
        (Real.sqrt v_inf * p.1, Real.sqrt v_inf * (c * p.1 + s * p.2))) ⁻¹' E := hmem
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hp]
    rfl
  · have hp : (u, z) ∉ (fun p : ℝ × ℝ ↦
        (Real.sqrt v_inf * p.1, Real.sqrt v_inf * (c * p.1 + s * p.2))) ⁻¹' E := hmem
    rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hp]

private lemma map_swap_compProd_ouKernel {θ t : ℝ} (hθ : 0 < θ) (ht : 0 ≤ t) (σ : ℝ) :
    ((ornsteinUhlenbeckStationaryLaw θ σ) ⊗ₘ (ouKernel θ σ t)).map Prod.swap =
      (ornsteinUhlenbeckStationaryLaw θ σ) ⊗ₘ (ouKernel θ σ t) := by
  let v_inf : ℝ := σ ^ 2 / (2 * θ)
  let c : ℝ := Real.exp (-θ * t)
  let s : ℝ := Real.sqrt (1 - Real.exp (-2 * θ * t))
  have hs_nonneg : 0 ≤ 1 - Real.exp (-2 * θ * t) := by
    have hle : -2 * θ * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) ht
    linarith [Real.exp_le_one_iff.mpr hle]
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    rw [Real.sq_sqrt hs_nonneg, exp_neg_mul_sq]
    ring
  let γ₂ : Measure (ℝ × ℝ) :=
    (ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (Real.sqrt v_inf * p.1, Real.sqrt v_inf * (c * p.1 + s * p.2))
  let R : ℝ × ℝ → ℝ × ℝ := fun p ↦ (c * p.1 + s * p.2, s * p.1 - c * p.2)
  have hΦ : Measurable Φ := by dsimp [Φ]; fun_prop
  have hR : Measurable R := by dsimp [R]; fun_prop
  have hjoint : (ornsteinUhlenbeckStationaryLaw θ σ) ⊗ₘ (ouKernel θ σ t) = γ₂.map Φ :=
    compProd_ouKernel_eq_map hθ ht σ
  have hcomp : (Prod.swap ∘ Φ) ∘ R = Φ := by
    funext p
    dsimp [Φ, R]
    ext
    · rw [show c * (c * p.1 + s * p.2) + s * (s * p.1 - c * p.2) = (c ^ 2 + s ^ 2) * p.1 by ring,
        hcs, one_mul]
    · ring
  calc
    ((ornsteinUhlenbeckStationaryLaw θ σ) ⊗ₘ (ouKernel θ σ t)).map Prod.swap
      = (γ₂.map Φ).map Prod.swap := by rw [hjoint]
    _ = γ₂.map (Prod.swap ∘ Φ) := Measure.map_map measurable_swap hΦ
    _ = (γ₂.map R).map (Prod.swap ∘ Φ) := by rw [map_planar_reflection_gaussianReal hcs]
    _ = γ₂.map ((Prod.swap ∘ Φ) ∘ R) := Measure.map_map (measurable_swap.comp hΦ) hR
    _ = γ₂.map Φ := by rw [hcomp]
    _ = (ornsteinUhlenbeckStationaryLaw θ σ) ⊗ₘ (ouKernel θ σ t) := hjoint.symm

/-- Detailed-balance integral symmetry (reversibility) of `ornsteinUhlenbeckKernelLaw` with respect
to `ornsteinUhlenbeckStationaryLaw` for all bounded measurable observables $f, g$. -/
theorem ornsteinUhlenbeckKernelLaw_detailedBalance {θ t : ℝ} (hθ : 0 < θ) (ht : 0 ≤ t) (σ : ℝ)
    {f g : ℝ → ℝ} (hf : Measurable f) {Mf : ℝ} (hMf : ∀ x, |f x| ≤ Mf)
    (hg : Measurable g) {Mg : ℝ} (hMg : ∀ x, |g x| ≤ Mg) :
    ∫ x, g x * (∫ y, f y ∂(ornsteinUhlenbeckKernelLaw θ σ t x))
        ∂(ornsteinUhlenbeckStationaryLaw θ σ) =
      ∫ x, f x * (∫ y, g y ∂(ornsteinUhlenbeckKernelLaw θ σ t x))
        ∂(ornsteinUhlenbeckStationaryLaw θ σ) := by
  -- Step 1: Establish integrability of `G(x, y) = g(x) f(y)` and `G ∘ Prod.swap` under `π ⊗ₘ κ`.
  have : ProbabilityTheory.IsMarkovKernel (ouKernel θ σ t) := ouKernel_isMarkov θ σ t
  let π := ornsteinUhlenbeckStationaryLaw θ σ
  let κ := ouKernel θ σ t
  let G : ℝ × ℝ → ℝ := fun p ↦ g p.1 * f p.2
  have hG_meas : Measurable G := (hg.comp measurable_fst).mul (hf.comp measurable_snd)
  have hG_bound : ∀ p : ℝ × ℝ, ‖G p‖ ≤ max Mg 0 * max Mf 0 := fun p ↦ by
    dsimp [G]
    rw [abs_mul]
    exact mul_le_mul ((hMg p.1).trans (le_max_left Mg 0))
      ((hMf p.2).trans (le_max_left Mf 0)) (abs_nonneg _) (le_max_right Mg 0)
  have hG_int : Integrable G (π ⊗ₘ κ) :=
    Integrable.of_bound hG_meas.aestronglyMeasurable (max Mg 0 * max Mf 0) (ae_of_all _ hG_bound)
  have hG_swap_int : Integrable (fun p : ℝ × ℝ ↦ G p.swap) (π ⊗ₘ κ) :=
    Integrable.of_bound (hG_meas.comp measurable_swap).aestronglyMeasurable
      (max Mg 0 * max Mf 0) (ae_of_all _ fun p ↦ hG_bound p.swap)
  -- Step 2: Express both sides as integrals over `π ⊗ₘ κ` and apply swap invariance.
  have hswap := map_swap_compProd_ouKernel hθ ht σ
  have hlhs : ∫ x, g x * (∫ y, f y ∂(ornsteinUhlenbeckKernelLaw θ σ t x)) ∂π =
      ∫ p, G p ∂(π ⊗ₘ κ) := by
    rw [Measure.integral_compProd hG_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [G, κ]
    rw [integral_const_mul, ouKernel_apply]
  have hrhs : ∫ x, f x * (∫ y, g y ∂(ornsteinUhlenbeckKernelLaw θ σ t x)) ∂π =
      ∫ p, G p.swap ∂(π ⊗ₘ κ) := by
    rw [Measure.integral_compProd hG_swap_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [G, κ, Prod.swap]
    simp_rw [mul_comm (g _) (f x)]
    rw [integral_const_mul, ouKernel_apply]
  rw [hlhs, hrhs]
  calc
    ∫ p, G p ∂(π ⊗ₘ κ) = ∫ p, G p ∂((π ⊗ₘ κ).map Prod.swap) := by dsimp [π, κ]; rw [hswap]
    _ = ∫ p, G p.swap ∂(π ⊗ₘ κ) :=
        integral_map measurable_swap.aemeasurable
          (by dsimp [π, κ]; rw [hswap]; exact hG_int.aestronglyMeasurable)

/-- Uniqueness of the invariant Gaussian law: if $\mathcal{N}(m, v)$ is invariant under
`ornsteinUhlenbeckKernelLaw` at any positive time $t > 0$ with $\theta > 0$, then $m = 0$ and
$v = \frac{\sigma^2}{2\theta}$. -/
theorem ornsteinUhlenbeckKernelLaw_stationaryGaussian_unique {θ t : ℝ} (hθ : 0 < θ) (ht : 0 < t)
    (σ m : ℝ) (v : ℝ≥0)
    (hinv : (ProbabilityTheory.gaussianReal m v).bind (ornsteinUhlenbeckKernelLaw θ σ t) =
      ProbabilityTheory.gaussianReal m v) :
    m = 0 ∧ (v : ℝ) = σ ^ 2 / (2 * θ) := by
  have hker : Measurable (ornsteinUhlenbeckKernelLaw θ σ t) := by
    have hfun : ornsteinUhlenbeckKernelLaw θ σ t = ouKernel θ σ t :=
      funext fun x ↦ (ouKernel_apply θ σ t x).symm
    rw [hfun]
    exact (ouKernel θ σ t).measurable
  -- Step 1: Equating first moments forces `e^{-θ t} m = m`, hence `m = 0`.
  have hint_id :
      Integrable (id : ℝ → ℝ)
        ((ProbabilityTheory.gaussianReal m v).bind (ornsteinUhlenbeckKernelLaw θ σ t)) := by
    rw [hinv]
    exact (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
  have hmean :
      ∫ x, (∫ y, y ∂(ornsteinUhlenbeckKernelLaw θ σ t x)) ∂(ProbabilityTheory.gaussianReal m v) =
        m := by
    calc
      ∫ x, (∫ y, y ∂(ornsteinUhlenbeckKernelLaw θ σ t x)) ∂(ProbabilityTheory.gaussianReal m v)
        = ∫ y, y ∂((ProbabilityTheory.gaussianReal m v).bind
            (ornsteinUhlenbeckKernelLaw θ σ t)) :=
          (Measure.integral_bind hker.aemeasurable hint_id).symm
      _ = ∫ y, y ∂(ProbabilityTheory.gaussianReal m v) := by rw [hinv]
      _ = m := ProbabilityTheory.integral_id_gaussianReal
  have hmean_lhs :
      ∫ x, (∫ y, y ∂(ornsteinUhlenbeckKernelLaw θ σ t x)) ∂(ProbabilityTheory.gaussianReal m v) =
        Real.exp (-θ * t) * m := by
    simp_rw [integral_id_ornsteinUhlenbeckKernelLaw]
    rw [MeasureTheory.integral_const_mul, ProbabilityTheory.integral_id_gaussianReal]
  have hexp_lt : Real.exp (-θ * t) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) ht)
  have hm0 : m = 0 := by
    have hfac : (1 - Real.exp (-θ * t)) * m = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | hm
    · linarith
    · exact hm
  subst hm0
  refine ⟨rfl, ?_⟩
  -- Step 2: Equating second moments at `m = 0` determines `v = σ² / (2θ)`.
  have hint_sq :
      Integrable (fun y : ℝ ↦ y ^ 2)
        ((ProbabilityTheory.gaussianReal 0 v).bind (ornsteinUhlenbeckKernelLaw θ σ t)) := by
    rw [hinv]
    exact (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
  have hsq :
      ∫ x, (∫ y, y ^ 2 ∂(ornsteinUhlenbeckKernelLaw θ σ t x))
          ∂(ProbabilityTheory.gaussianReal 0 v) = (v : ℝ) := by
    calc
      ∫ x, (∫ y, y ^ 2 ∂(ornsteinUhlenbeckKernelLaw θ σ t x))
          ∂(ProbabilityTheory.gaussianReal 0 v)
        = ∫ y, y ^ 2
            ∂((ProbabilityTheory.gaussianReal 0 v).bind (ornsteinUhlenbeckKernelLaw θ σ t)) :=
          (Measure.integral_bind hker.aemeasurable hint_sq).symm
      _ = ∫ y, y ^ 2 ∂(ProbabilityTheory.gaussianReal 0 v) := by rw [hinv]
      _ = (v : ℝ) := by simp [TauCeti.Probability.integral_sq_gaussianReal]
  have hint_x2 : Integrable (fun x : ℝ ↦ x ^ 2) (ProbabilityTheory.gaussianReal 0 v) :=
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
  have hsq_lhs :
      ∫ x, (∫ y, y ^ 2 ∂(ornsteinUhlenbeckKernelLaw θ σ t x))
          ∂(ProbabilityTheory.gaussianReal 0 v) =
        (σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * θ * t)) + Real.exp (-2 * θ * t) * (v : ℝ) := by
    simp_rw [integral_sq_ornsteinUhlenbeckKernelLaw hθ ht.le]
    have hmul : ∀ x : ℝ, (Real.exp (-θ * t) * x) ^ 2 = Real.exp (-2 * θ * t) * x ^ 2 := fun x ↦ by
      rw [mul_pow, exp_neg_mul_sq]
    simp_rw [hmul]
    rw [MeasureTheory.integral_add (integrable_const _) (hint_x2.const_mul _),
      MeasureTheory.integral_const, probReal_univ, one_smul, MeasureTheory.integral_const_mul,
      TauCeti.Probability.integral_sq_gaussianReal]
    simp
  have hexp2_lt : Real.exp (-2 * θ * t) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith)
  have hfac2 : (1 - Real.exp (-2 * θ * t)) * ((v : ℝ) - σ ^ 2 / (2 * θ)) = 0 := by linarith
  rcases mul_eq_zero.mp hfac2 with h1 | hv
  · linarith
  · linarith

/-- Exact exponential deviation of the conditional Ornstein–Uhlenbeck variance from its
stationary limit $\frac{\sigma^2}{2\theta}$. -/
theorem abs_sub_ornsteinUhlenbeckVar_eq {θ : ℝ} (hθ : 0 < θ) (σ t : ℝ) :
    |(σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * θ * t)) - σ ^ 2 / (2 * θ)| =
      (σ ^ 2 / (2 * θ)) * Real.exp (-2 * θ * t) := by
  have hrew :
      (σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * θ * t)) - σ ^ 2 / (2 * θ) =
        -((σ ^ 2 / (2 * θ)) * Real.exp (-2 * θ * t)) := by ring
  rw [hrew, abs_neg, abs_of_nonneg (mul_nonneg (div_nonneg (sq_nonneg σ) (by positivity))
    (Real.exp_nonneg _))]

/-- Exponential convergence of the closed-form Ornstein–Uhlenbeck variance formula to
$\frac{\sigma^2}{2\theta}$ as $t \to \infty$. -/
theorem tendsto_ornsteinUhlenbeckVar_atTop {θ : ℝ} (hθ : 0 < θ) (σ : ℝ) :
    Tendsto (fun t : ℝ ↦ (σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * θ * t))) atTop
      (𝓝 (σ ^ 2 / (2 * θ))) := by
  have harg : Tendsto (fun t : ℝ ↦ (-2 * θ) * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by linarith)
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * θ * t)) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp harg).congr (fun t ↦ by simp [mul_assoc])
  have hmain : Tendsto (fun t : ℝ ↦ (σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * θ * t))) atTop
      (𝓝 ((σ ^ 2 / (2 * θ)) * (1 - 0))) :=
    (tendsto_const_nhds.sub hexp).const_mul (σ ^ 2 / (2 * θ))
  simpa using hmain

/-- Convergence of the Ornstein–Uhlenbeck transition variance $\mathrm{Var}(X_t \mid X_0 = x_0)$ to
$\frac{\sigma^2}{2\theta}$ as $t \to \infty$. -/
theorem tendsto_variance_id_ornsteinUhlenbeckKernelLaw {θ : ℝ} (hθ : 0 < θ) (σ x₀ : ℝ) :
    Tendsto (fun t : ℝ ↦ Var[id; ornsteinUhlenbeckKernelLaw θ σ t x₀]) atTop
      (𝓝 (σ ^ 2 / (2 * θ))) := by
  refine (tendsto_ornsteinUhlenbeckVar_atTop hθ σ).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (variance_id_ornsteinUhlenbeckKernelLaw hθ ht σ x₀).symm

private lemma isCoupling_synchronous_gaussianReal (m₁ m₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    TauCeti.IsCoupling
      ((ProbabilityTheory.gaussianReal 0 1).map
        fun z : ℝ ↦ (m₁ + Real.sqrt v₁ * z, m₂ + Real.sqrt v₂ * z))
      (ProbabilityTheory.gaussianReal m₁ v₁) (ProbabilityTheory.gaussianReal m₂ v₂) := by
  let φ : ℝ → ℝ × ℝ := fun z ↦ (m₁ + Real.sqrt v₁ * z, m₂ + Real.sqrt v₂ * z)
  have hφ : Measurable φ := by dsimp [φ]; fun_prop
  refine ⟨?_, ?_⟩
  · rw [Measure.fst, Measure.map_map measurable_fst hφ]
    exact gaussianReal_zero_one_map_add_sqrt_mul m₁ v₁
  · rw [Measure.snd, Measure.map_map measurable_snd hφ]
    exact gaussianReal_zero_one_map_add_sqrt_mul m₂ v₂

private lemma wassersteinEDist_two_gaussianReal_le (m₁ m₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    TauCeti.wassersteinEDist 2
        (ProbabilityTheory.gaussianReal m₁ v₁) (ProbabilityTheory.gaussianReal m₂ v₂) ≤
      ENNReal.ofReal (Real.sqrt ((m₁ - m₂) ^ 2 + (Real.sqrt v₁ - Real.sqrt v₂) ^ 2)) := by
  let φ : ℝ → ℝ × ℝ := fun z ↦ (m₁ + Real.sqrt v₁ * z, m₂ + Real.sqrt v₂ * z)
  have hφ : Measurable φ := by dsimp [φ]; fun_prop
  let π : Measure (ℝ × ℝ) := (ProbabilityTheory.gaussianReal 0 1).map φ
  have hcoup : TauCeti.IsCoupling π (ProbabilityTheory.gaussianReal m₁ v₁)
      (ProbabilityTheory.gaussianReal m₂ v₂) :=
    isCoupling_synchronous_gaussianReal m₁ m₂ v₁ v₂
  -- Step 1: Bound `W₂²` by the second moment of the synchronous Gaussian coupling `φ(Z)`.
  have hbound :
      TauCeti.wassersteinEDist 2
          (ProbabilityTheory.gaussianReal m₁ v₁) (ProbabilityTheory.gaussianReal m₂ v₂) ^ (2 : ℝ) ≤
        ENNReal.ofReal ((m₁ - m₂) ^ 2 + (Real.sqrt v₁ - Real.sqrt v₂) ^ 2) := by
    have hrpow := TauCeti.wassersteinEDist_rpow_le_lintegral (X := ℝ)
      (μ := ProbabilityTheory.gaussianReal m₁ v₁) (ν := ProbabilityTheory.gaussianReal m₂ v₂)
      measurable_edist two_ne_zero ENNReal.ofNat_ne_top hcoup
    simp only [ENNReal.toReal_ofNat] at hrpow
    refine hrpow.trans_eq ?_
    rw [lintegral_map (by fun_prop) hφ]
    let dm : ℝ := m₁ - m₂
    let ds : ℝ := Real.sqrt v₁ - Real.sqrt v₂
    have hcongr : ∀ z : ℝ, edist (φ z).1 (φ z).2 ^ (2 : ℝ) =
        ENNReal.ofReal ((dm + ds * z) ^ 2) := fun z ↦ by
      rw [edist_dist, Real.dist_eq,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
      congr 1
      dsimp [φ, dm, ds]
      ring
    rw [lintegral_congr hcongr]
    have hpoly : ∀ z : ℝ, (dm + ds * z) ^ 2 = dm ^ 2 + 2 * dm * ds * z + ds ^ 2 * z ^ 2 := by
      intro z; ring
    have hz1 : Integrable (fun z : ℝ ↦ z) (ProbabilityTheory.gaussianReal 0 1) :=
      (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
    have hz2 : Integrable (fun z : ℝ ↦ z ^ 2) (ProbabilityTheory.gaussianReal 0 1) :=
      (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
    have hint :
        Integrable (fun z : ℝ ↦ (dm + ds * z) ^ 2) (ProbabilityTheory.gaussianReal 0 1) := by
      simp_rw [hpoly]
      exact ((integrable_const _).add (hz1.const_mul _)).add (hz2.const_mul _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
    congr 1
    simp_rw [hpoly]
    have hi1 : Integrable (fun z : ℝ ↦ dm ^ 2 + 2 * dm * ds * z)
        (ProbabilityTheory.gaussianReal 0 1) := (integrable_const _).add (hz1.const_mul _)
    rw [integral_add hi1 (hz2.const_mul _), integral_add (integrable_const _) (hz1.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      ProbabilityTheory.integral_id_gaussianReal, integral_const_mul,
      TauCeti.Probability.integral_sq_gaussianReal]
    simp [dm, ds]
  -- Step 2: Take square roots in `ℝ≥0∞`.
  have hr := ENNReal.rpow_le_rpow hbound (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)] at hr
  simpa only [Real.sqrt_eq_rpow] using hr

/-- Exponential $W_2$ contraction for the one-dimensional Ornstein–Uhlenbeck transition law via
synchronous Gaussian coupling: for all $\theta, t, \sigma, x_0, y_0 \in \mathbb{R}$,
$W_2(P_t(x_0), P_t(y_0)) \le e^{-\theta t} |x_0 - y_0|$. -/
theorem wassersteinEDist_two_ornsteinUhlenbeckKernelLaw_le (θ σ t x₀ y₀ : ℝ) :
    TauCeti.wassersteinEDist 2
        (ornsteinUhlenbeckKernelLaw θ σ t x₀) (ornsteinUhlenbeckKernelLaw θ σ t y₀) ≤
      ENNReal.ofReal (Real.exp (-θ * t) * |x₀ - y₀|) := by
  rw [ornsteinUhlenbeckKernelLaw_def, ornsteinUhlenbeckKernelLaw_def]
  refine (wassersteinEDist_two_gaussianReal_le _ _ _ _).trans_eq ?_
  have hdiff :
      (Real.exp (-θ * t) * x₀ - Real.exp (-θ * t) * y₀) ^ 2 +
        (Real.sqrt (Real.toNNReal ((σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * θ * t)))) -
          Real.sqrt (Real.toNNReal ((σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * θ * t))))) ^ 2 =
        (Real.exp (-θ * t) * |x₀ - y₀|) ^ 2 := by
    rw [sub_self, zero_pow two_ne_zero, add_zero, mul_pow, sq_abs]
    ring
  rw [hdiff, Real.sqrt_sq (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))]

/-- Exponential $W_2$ convergence bound to the stationary Gaussian law via synchronous coupling: for
$\theta > 0$ and $t \ge 0$,
$W_2(P_t(x_0), \pi_{\theta,\sigma}) \le e^{-\theta t}\sqrt{x_0^2 + \frac{\sigma^2}{2\theta}}$. -/
theorem wassersteinEDist_two_ornsteinUhlenbeckKernelLaw_stationary_le {θ t : ℝ} (hθ : 0 < θ)
    (ht : 0 ≤ t) (σ x₀ : ℝ) :
    TauCeti.wassersteinEDist 2
        (ornsteinUhlenbeckKernelLaw θ σ t x₀) (ornsteinUhlenbeckStationaryLaw θ σ) ≤
      ENNReal.ofReal (Real.exp (-θ * t) * Real.sqrt (x₀ ^ 2 + σ ^ 2 / (2 * θ))) := by
  rw [ornsteinUhlenbeckKernelLaw_def, ornsteinUhlenbeckStationaryLaw_def]
  refine (wassersteinEDist_two_gaussianReal_le _ _ _ _).trans ?_
  apply ENNReal.ofReal_le_ofReal
  let v_inf : ℝ := σ ^ 2 / (2 * θ)
  let v_t : ℝ := v_inf * (1 - Real.exp (-2 * θ * t))
  have hv_inf_nn : 0 ≤ v_inf := div_nonneg (sq_nonneg σ) (by positivity)
  have hv_t_nn : 0 ≤ v_t := ouVar_nonneg hθ ht σ
  have hv_le : v_t ≤ v_inf := by
    dsimp [v_t]
    nlinarith [Real.exp_pos (-2 * θ * t)]
  -- Step 1: Bound `(√v_t - √v_inf)² ≤ (√v_inf - √v_t)(√v_inf + √v_t) = v_inf e^{-2θ t}`.
  have hsq_diff : (Real.sqrt v_t - Real.sqrt v_inf) ^ 2 ≤ v_inf * Real.exp (-2 * θ * t) := by
    have hsqrt_le : Real.sqrt v_t ≤ Real.sqrt v_inf := Real.sqrt_le_sqrt hv_le
    have hdiff_nn : 0 ≤ Real.sqrt v_inf - Real.sqrt v_t := sub_nonneg.mpr hsqrt_le
    have h1 : (Real.sqrt v_t - Real.sqrt v_inf) ^ 2 ≤
        (Real.sqrt v_inf - Real.sqrt v_t) * (Real.sqrt v_inf + Real.sqrt v_t) := by
      have hsq : (Real.sqrt v_t - Real.sqrt v_inf) ^ 2 = (Real.sqrt v_inf - Real.sqrt v_t) ^ 2 := by
        ring
      rw [hsq, sq]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg v_t]) hdiff_nn
    have h2 : (Real.sqrt v_inf - Real.sqrt v_t) * (Real.sqrt v_inf + Real.sqrt v_t) =
        v_inf - v_t := by
      calc
        (Real.sqrt v_inf - Real.sqrt v_t) * (Real.sqrt v_inf + Real.sqrt v_t)
          = Real.sqrt v_inf ^ 2 - Real.sqrt v_t ^ 2 := by ring
        _ = v_inf - v_t := by rw [Real.sq_sqrt hv_inf_nn, Real.sq_sqrt hv_t_nn]
    have h3 : v_inf - v_t = v_inf * Real.exp (-2 * θ * t) := by
      dsimp [v_t]; ring
    linarith
  -- Step 2: Combine mean and variance terms and take square roots.
  have hunder :
      (Real.exp (-θ * t) * x₀ - 0) ^ 2 +
          (Real.sqrt (Real.toNNReal v_t) - Real.sqrt (Real.toNNReal v_inf)) ^ 2 ≤
        (Real.exp (-θ * t) * Real.sqrt (x₀ ^ 2 + v_inf)) ^ 2 := by
    rw [Real.coe_toNNReal v_t hv_t_nn, Real.coe_toNNReal v_inf hv_inf_nn, sub_zero, mul_pow,
      mul_pow, exp_neg_mul_sq, Real.sq_sqrt (add_nonneg (sq_nonneg x₀) hv_inf_nn)]
    linarith
  calc
    Real.sqrt ((Real.exp (-θ * t) * x₀ - 0) ^ 2 +
        (Real.sqrt (Real.toNNReal v_t) - Real.sqrt (Real.toNNReal v_inf)) ^ 2)
      ≤ Real.sqrt ((Real.exp (-θ * t) * Real.sqrt (x₀ ^ 2 + v_inf)) ^ 2) :=
        Real.sqrt_le_sqrt hunder
    _ = Real.exp (-θ * t) * Real.sqrt (x₀ ^ 2 + v_inf) :=
        Real.sqrt_sq (mul_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _))

/-- Convergence of the Ornstein–Uhlenbeck transition law to stationarity in $W_2$: for $\theta > 0$
and any $\sigma, x_0 \in \mathbb{R}$,
$\lim_{t \to \infty} W_2(P_t(x_0), \pi_{\theta,\sigma}) = 0$. -/
theorem tendsto_wassersteinEDist_two_ornsteinUhlenbeckKernelLaw_stationary {θ : ℝ} (hθ : 0 < θ)
    (σ x₀ : ℝ) :
    Tendsto
      (fun t : ℝ ↦
        TauCeti.wassersteinEDist 2
          (ornsteinUhlenbeckKernelLaw θ σ t x₀) (ornsteinUhlenbeckStationaryLaw θ σ))
      atTop (𝓝 0) := by
  have harg : Tendsto (fun t : ℝ ↦ (-θ) * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by linarith)
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-θ * t)) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp harg).congr (fun t ↦ by simp [neg_mul])
  have hmul :
      Tendsto (fun t : ℝ ↦ Real.exp (-θ * t) * Real.sqrt (x₀ ^ 2 + σ ^ 2 / (2 * θ))) atTop
        (𝓝 (0 * Real.sqrt (x₀ ^ 2 + σ ^ 2 / (2 * θ)))) :=
    hexp.mul_const _
  have hupper :
      Tendsto
        (fun t : ℝ ↦
          ENNReal.ofReal (Real.exp (-θ * t) * Real.sqrt (x₀ ^ 2 + σ ^ 2 / (2 * θ))))
        atTop (𝓝 0) := by
    have h0 : 0 * Real.sqrt (x₀ ^ 2 + σ ^ 2 / (2 * θ)) = 0 := zero_mul _
    rw [h0] at hmul
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact wassersteinEDist_two_ornsteinUhlenbeckKernelLaw_stationary_le hθ ht σ x₀

end StationarityReversibilityAndWasserstein

section GeometricBrownianMotion

/-- Exact variance of `TauCeti.Probability.geometricBrownianMotion`:
$\mathrm{Var}(S_t) = S_0^2 e^{2\mu t}(e^{\sigma^2 t} - 1)$. -/
theorem variance_geometricBrownianMotion {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : ProbabilityTheory.IsPreBrownianReal W P) (S₀ μ σ : ℝ) (t : ℝ≥0) :
    Var[TauCeti.Probability.geometricBrownianMotion S₀ μ σ W t; P] =
      S₀ ^ 2 * Real.exp (2 * μ * (t : ℝ)) * (Real.exp (σ ^ 2 * (t : ℝ)) - 1) := by
  have hP : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hmem : MemLp (TauCeti.Probability.geometricBrownianMotion S₀ μ σ W t) 2 P :=
    hW.memLp_geometricBrownianMotion S₀ μ σ t ENNReal.ofNat_ne_top
  rw [ProbabilityTheory.variance_eq_sub hmem]
  have hsq : ∫ ω, TauCeti.Probability.geometricBrownianMotion S₀ μ σ W t ω ^ 2 ∂P =
      S₀ ^ 2 * Real.exp ((2 * μ + σ ^ 2) * (t : ℝ)) := by
    have h2 := hW.integral_rpow_geometricBrownianMotion S₀ μ σ 2 t
    simp only [Real.rpow_two] at h2
    convert h2 using 2
    ring
  change (∫ ω, TauCeti.Probability.geometricBrownianMotion S₀ μ σ W t ω ^ 2 ∂P) -
      (∫ ω, TauCeti.Probability.geometricBrownianMotion S₀ μ σ W t ω ∂P) ^ 2 = _
  rw [hsq, hW.integral_geometricBrownianMotion S₀ μ σ t, mul_pow, ← Real.exp_nat_mul]
  have hexp : Real.exp ((2 * μ + σ ^ 2) * (t : ℝ)) =
      Real.exp (2 * μ * (t : ℝ)) * Real.exp (σ ^ 2 * (t : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  push_cast
  ring

/-- Exact Itô generator action of geometric Brownian motion $(\mu x, \sigma x)$ on the logarithm
observable $x \mapsto \log x$ for $x \ne 0$:
$(\mathcal{A}_{\mathrm{GBM}} \log)(x) = \mu - \frac{1}{2}\sigma^2$. -/
theorem geometricBrownianGenerator_log (μ σ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    (μ * x) * deriv Real.log x + (1 / 2 : ℝ) * (σ * x) ^ 2 * deriv (deriv Real.log) x =
      μ - σ ^ 2 / 2 := by
  have h1 : deriv Real.log x = x⁻¹ := Real.deriv_log x
  have h2 : deriv (deriv Real.log) x = -(x ^ 2)⁻¹ := by
    rw [Real.deriv_log']
    have hinv : HasDerivAt (fun y : ℝ ↦ y⁻¹) (-1 / x ^ 2) x := (hasDerivAt_id x).inv hx
    rw [hinv.deriv]
    ring
  rw [h1, h2]
  field_simp [hx]
  ring

/-- Exact Itô generator action of geometric Brownian motion $(\mu x, \sigma x)$ on real power
observables $x \mapsto x^q$ for $x > 0$:
$(\mathcal{A}_{\mathrm{GBM}} (\cdot)^q)(x) = (q\mu + \frac{1}{2}q(q-1)\sigma^2) x^q$. -/
theorem geometricBrownianGenerator_rpow (μ σ q : ℝ) {x : ℝ} (hx : 0 < x) :
    (μ * x) * deriv (fun y : ℝ ↦ y ^ q) x +
        (1 / 2 : ℝ) * (σ * x) ^ 2 * deriv (deriv (fun y : ℝ ↦ y ^ q)) x =
      (q * μ + q * (q - 1) * σ ^ 2 / 2) * x ^ q := by
  have h1 : deriv (fun y : ℝ ↦ y ^ q) x = q * x ^ (q - 1) := Real.deriv_rpow_const x q
  have h2 : deriv (deriv (fun y : ℝ ↦ y ^ q)) x = q * ((q - 1) * x ^ (q - 2)) := by
    rw [Real.deriv_rpow_const', deriv_const_mul_field]
    rw [Real.deriv_rpow_const x (q - 1)]
    ring_nf
  have hpow1 : x * x ^ (q - 1) = x ^ q := by
    calc
      x * x ^ (q - 1) = x ^ (1 : ℝ) * x ^ (q - 1) := by rw [Real.rpow_one]
      _ = x ^ (1 + (q - 1)) := (Real.rpow_add hx 1 (q - 1)).symm
      _ = x ^ q := by ring_nf
  have hpow2 : x ^ 2 * x ^ (q - 2) = x ^ q := by
    calc
      x ^ 2 * x ^ (q - 2) = x ^ (2 : ℝ) * x ^ (q - 2) := by rw [Real.rpow_two]
      _ = x ^ (2 + (q - 2)) := (Real.rpow_add hx 2 (q - 2)).symm
      _ = x ^ q := by ring_nf
  rw [h1, h2]
  calc
    (μ * x) * (q * x ^ (q - 1)) + (1 / 2 : ℝ) * (σ * x) ^ 2 * (q * ((q - 1) * x ^ (q - 2)))
      = q * μ * (x * x ^ (q - 1)) +
          (1 / 2 : ℝ) * σ ^ 2 * q * (q - 1) * (x ^ 2 * x ^ (q - 2)) := by ring
    _ = q * μ * x ^ q + (1 / 2 : ℝ) * σ ^ 2 * q * (q - 1) * x ^ q := by rw [hpow1, hpow2]
    _ = (q * μ + q * (q - 1) * σ ^ 2 / 2) * x ^ q := by ring

end GeometricBrownianMotion

section LampertiReductionAndExamples

/-- Lamperti variance-stabilizing coordinate transformation
$h(x) = \int_{x_0}^x \sigma(u)^{-1}\,\mathrm{d}u$ for a diffusion with positive volatility
$\sigma : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def lampertiUnitDiffusionTransform (σ : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  ∫ u in x₀..x, (σ u)⁻¹

/-- Pointwise integral formula for `PaperLib.Probability.SDE.lampertiUnitDiffusionTransform`. -/
theorem lampertiUnitDiffusionTransform_apply (σ : ℝ → ℝ) (x₀ x : ℝ) :
    lampertiUnitDiffusionTransform σ x₀ x = ∫ u in x₀..x, (σ u)⁻¹ := by
  rfl

/-- At the anchor point $x_0$, `lampertiUnitDiffusionTransform` vanishes. -/
@[simp]
theorem lampertiUnitDiffusionTransform_self (σ : ℝ → ℝ) (x₀ : ℝ) :
    lampertiUnitDiffusionTransform σ x₀ x₀ = 0 := by
  rw [lampertiUnitDiffusionTransform_apply]
  exact intervalIntegral.integral_same

/-- For constant volatility $\sigma \equiv c$, `lampertiUnitDiffusionTransform` reduces to the
affine rescaling $(x - x_0)/c$. -/
theorem lampertiUnitDiffusionTransform_const (c x₀ x : ℝ) :
    lampertiUnitDiffusionTransform (fun _ ↦ c) x₀ x = (x - x₀) / c := by
  rw [lampertiUnitDiffusionTransform_apply, intervalIntegral.integral_const, smul_eq_mul,
    div_eq_mul_inv]

/-- First derivative `HasDerivAt` of `lampertiUnitDiffusionTransform`: for
$\sigma \in C^1(\mathbb{R})$ with $\sigma > 0$ everywhere, $h'(x) = 1 / \sigma(x)$. -/
theorem hasDerivAt_lampertiUnitDiffusionTransform {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (hσ_pos : ∀ u, 0 < σ u) (x₀ x : ℝ) :
    HasDerivAt (lampertiUnitDiffusionTransform σ x₀) (1 / σ x) x := by
  have hcont : Continuous (fun u ↦ (σ u)⁻¹) := hσ.continuous.inv₀ fun u ↦ (hσ_pos u).ne'
  have h := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable x₀ x)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt
  rw [one_div]
  exact h

/-- Second derivative `HasDerivAt` of `lampertiUnitDiffusionTransform`: for
$\sigma \in C^1(\mathbb{R})$ with $\sigma > 0$ everywhere, $h''(x) = -\sigma'(x) / \sigma(x)^2$. -/
theorem hasDerivAt_deriv_lampertiUnitDiffusionTransform {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (hσ_pos : ∀ u, 0 < σ u) (x₀ x : ℝ) :
    HasDerivAt (deriv (lampertiUnitDiffusionTransform σ x₀)) (-deriv σ x / σ x ^ 2) x := by
  have hd1 : deriv (lampertiUnitDiffusionTransform σ x₀) = fun u ↦ (σ u)⁻¹ := funext fun u ↦ by
    rw [(hasDerivAt_lampertiUnitDiffusionTransform hσ hσ_pos x₀ u).deriv, one_div]
  rw [hd1]
  have hdσ : HasDerivAt σ (deriv σ x) x := (hσ.differentiable one_ne_zero x).hasDerivAt
  have hinv := hdσ.inv (hσ_pos x).ne'
  simpa only [Pi.inv_def, neg_div] using hinv

/-- Strict monotonicity of `lampertiUnitDiffusionTransform` when $\sigma \in C^1(\mathbb{R})$ and
$\sigma > 0$ everywhere. -/
theorem strictMono_lampertiUnitDiffusionTransform {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (hσ_pos : ∀ u, 0 < σ u) (x₀ : ℝ) :
    StrictMono (lampertiUnitDiffusionTransform σ x₀) := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [(hasDerivAt_lampertiUnitDiffusionTransform hσ hσ_pos x₀ x).deriv]
  exact one_div_pos.mpr (hσ_pos x)

/-- Lamperti unit-diffusion drift and volatility reduction identity: for
$\sigma \in C^2(\mathbb{R})$ with $\sigma > 0$ everywhere,
$b(x) h'(x) + \frac{1}{2}\sigma(x)^2 h''(x) = \frac{b(x)}{\sigma(x)} - \frac{1}{2}\sigma'(x)$
and $\sigma(x) h'(x) = 1$. -/
theorem lampertiUnitDiffusionTransform_itoDrift (b : ℝ → ℝ) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ 2 σ) (hσ_pos : ∀ u, 0 < σ u) (x₀ x : ℝ) :
    b x * deriv (lampertiUnitDiffusionTransform σ x₀) x +
      (1 / 2 : ℝ) * σ x ^ 2 *
        deriv (deriv (lampertiUnitDiffusionTransform σ x₀)) x =
      b x / σ x - (1 / 2 : ℝ) * deriv σ x ∧
    σ x * deriv (lampertiUnitDiffusionTransform σ x₀) x = 1 := by
  have hσ1 : ContDiff ℝ 1 σ := hσ.of_le (by norm_num)
  have hd1 : deriv (lampertiUnitDiffusionTransform σ x₀) x = 1 / σ x :=
    (hasDerivAt_lampertiUnitDiffusionTransform hσ1 hσ_pos x₀ x).deriv
  have hd2 : deriv (deriv (lampertiUnitDiffusionTransform σ x₀)) x = -deriv σ x / σ x ^ 2 :=
    (hasDerivAt_deriv_lampertiUnitDiffusionTransform hσ1 hσ_pos x₀ x).deriv
  have hne : σ x ≠ 0 := (hσ_pos x).ne'
  refine ⟨?_, ?_⟩
  · rw [hd1, hd2]
    field_simp [hne]
    ring
  · rw [hd1]
    field_simp [hne]

/-- Itô generator intertwining under `lampertiUnitDiffusionTransform`: for any
$g \in C^2(\mathbb{R})$ and $\sigma \in C^2(\mathbb{R})$ with $\sigma > 0$, transforming
$x \mapsto h(x)$ converts the generator with coefficients $(b, \sigma)$ into the unit-volatility
generator with reduced drift $b(x)/\sigma(x) - \frac{1}{2}\sigma'(x)$. -/
theorem lampertiUnitDiffusionTransform_generator_intertwining (b : ℝ → ℝ) {σ g : ℝ → ℝ}
    (hσ : ContDiff ℝ 2 σ) (hσ_pos : ∀ u, 0 < σ u) (hg : ContDiff ℝ 2 g) (x₀ x : ℝ) :
    let h := lampertiUnitDiffusionTransform σ x₀
    b x * deriv (g ∘ h) x + (1 / 2 : ℝ) * σ x ^ 2 * deriv (deriv (g ∘ h)) x =
      (b x / σ x - (1 / 2 : ℝ) * deriv σ x) * deriv g (h x) +
        (1 / 2 : ℝ) * deriv (deriv g) (h x) := by
  intro h
  have hσ1 : ContDiff ℝ 1 σ := hσ.of_le (by norm_num)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hg_diff : ∀ y : ℝ, HasDerivAt g (deriv g y) y := fun y ↦
    (hg1.differentiable one_ne_zero y).hasDerivAt
  have hdg_cont : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
  have hdg_diff : HasDerivAt (deriv g) (deriv (deriv g) (h x)) (h x) :=
    (hdg_cont.differentiable one_ne_zero (h x)).hasDerivAt
  have hh1 : ∀ u : ℝ, HasDerivAt h (1 / σ u) u := fun u ↦
    hasDerivAt_lampertiUnitDiffusionTransform hσ1 hσ_pos x₀ u
  have hh2 : HasDerivAt (deriv h) (-deriv σ x / σ x ^ 2) x :=
    hasDerivAt_deriv_lampertiUnitDiffusionTransform hσ1 hσ_pos x₀ x
  have hgh1 : ∀ u : ℝ, deriv (g ∘ h) u = deriv g (h u) * deriv h u := fun u ↦ by
    have hcomp := (hg_diff (h u)).comp u (hh1 u)
    rw [hcomp.deriv, (hh1 u).deriv]
  have hgh2 : HasDerivAt (deriv (g ∘ h))
      (deriv (deriv g) (h x) * (1 / σ x) * deriv h x +
        deriv g (h x) * (-deriv σ x / σ x ^ 2)) x := by
    have heq : deriv (g ∘ h) = fun u ↦ deriv g (h u) * deriv h u := funext hgh1
    rw [heq]
    exact (hdg_diff.comp x (hh1 x)).mul hh2
  have hne : σ x ≠ 0 := (hσ_pos x).ne'
  rw [hgh1 x, hgh2.deriv, (hh1 x).deriv]
  field_simp [hne]
  ring

-- Standard Ornstein–Uhlenbeck example (`θ = 1`, `σ = √2`): stationary law `N(0, 1)`, Lamperti
-- transform `x ↦ x / √2`, and reduced drift `-x / √2`.
example (x : ℝ) :
    ornsteinUhlenbeckStationaryLaw 1 (Real.sqrt 2) = ProbabilityTheory.gaussianReal 0 1 ∧
      lampertiUnitDiffusionTransform (fun _ ↦ Real.sqrt 2) 0 x = x / Real.sqrt 2 ∧
      (fun y : ℝ ↦ -y) x * deriv (lampertiUnitDiffusionTransform (fun _ ↦ Real.sqrt 2) 0) x +
        (1 / 2 : ℝ) * (Real.sqrt 2) ^ 2 *
          deriv (deriv (lampertiUnitDiffusionTransform (fun _ ↦ Real.sqrt 2) 0)) x =
        -x / Real.sqrt 2 := by
  have hstat :
      ornsteinUhlenbeckStationaryLaw 1 (Real.sqrt 2) = ProbabilityTheory.gaussianReal 0 1 := by
    rw [ornsteinUhlenbeckStationaryLaw_def]
    congr 1
    apply NNReal.coe_injective
    have hval : (Real.sqrt 2) ^ 2 / (2 * (1 : ℝ)) = 1 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hval, Real.coe_toNNReal 1 zero_le_one]
    simp
  have hlam : lampertiUnitDiffusionTransform (fun _ ↦ Real.sqrt 2) 0 x = x / Real.sqrt 2 := by
    rw [lampertiUnitDiffusionTransform_const, sub_zero]
  have hdrift := (lampertiUnitDiffusionTransform_itoDrift (fun y : ℝ ↦ -y)
    (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ ↦ Real.sqrt 2))
    (fun _ ↦ Real.sqrt_pos.mpr (by norm_num)) 0 x).1
  have hdconst : deriv (fun _ : ℝ ↦ Real.sqrt 2) x = 0 := deriv_const x (Real.sqrt 2)
  rw [hdconst, mul_zero, sub_zero] at hdrift
  exact ⟨hstat, hlam, by simpa [neg_div] using hdrift⟩

-- Exponential-volatility Lamperti example (`σ(x) = exp x`, `b(x) = x`): unit-diffusion
-- transform `1 - exp (-x)` and reduced drift `x * exp (-x) - (1/2) * exp x`.
example (x : ℝ) :
    lampertiUnitDiffusionTransform Real.exp 0 x = 1 - Real.exp (-x) ∧
      x * deriv (lampertiUnitDiffusionTransform Real.exp 0) x +
        (1 / 2 : ℝ) * Real.exp x ^ 2 *
          deriv (deriv (lampertiUnitDiffusionTransform Real.exp 0)) x =
        x / Real.exp x - (1 / 2 : ℝ) * Real.exp x := by
  have htrans : lampertiUnitDiffusionTransform Real.exp 0 x = 1 - Real.exp (-x) := by
    rw [lampertiUnitDiffusionTransform_apply]
    have hinv : (fun u : ℝ ↦ (Real.exp u)⁻¹) = fun u : ℝ ↦ Real.exp (-u) := by
      ext u
      rw [Real.exp_neg]
    rw [hinv]
    have hd : ∀ u ∈ Set.uIcc 0 x,
        HasDerivAt (fun r : ℝ ↦ -Real.exp (-r)) (Real.exp (-u)) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ -r) (-1) u := (hasDerivAt_id u).neg
      have h2 := h1.exp.neg
      simpa only [Pi.neg_def, mul_neg, mul_one, neg_neg] using h2
    have hint : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-u)) volume 0 x :=
      (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp
    ring
  have hdrift := (lampertiUnitDiffusionTransform_itoDrift (fun y : ℝ ↦ y)
    Real.contDiff_exp Real.exp_pos 0 x).1
  rw [Real.deriv_exp] at hdrift
  exact ⟨htrans, hdrift⟩

-- Non-stationary Gaussian sharpness example: `N(1, v)` is never invariant under `P_t`.
example {θ t : ℝ} (hθ : 0 < θ) (ht : 0 < t) (σ : ℝ) (v : ℝ≥0) :
    (ProbabilityTheory.gaussianReal 1 v).bind (ornsteinUhlenbeckKernelLaw θ σ t) ≠
      ProbabilityTheory.gaussianReal 1 v := by
  intro hinv
  have huniq := ornsteinUhlenbeckKernelLaw_stationaryGaussian_unique hθ ht σ 1 v hinv
  norm_num at huniq

end LampertiReductionAndExamples

end PaperLib.Probability.SDE
