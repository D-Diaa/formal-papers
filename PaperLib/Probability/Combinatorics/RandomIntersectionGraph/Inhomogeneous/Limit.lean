module

public import PaperLib.Probability.Combinatorics.RandomIntersectionGraph.Inhomogeneous.Basic
public import PaperLib.Probability.Distributions.CountConvergence

import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Inhomogeneous Random Intersection Graphs: Limit Degree Distribution

This module defines the compound mixed-Poisson limiting degree distribution $d_*$ of the
inhomogeneous random intersection graph $G(P_1, P_2, n, m)$ (Bloznelis–Damarackas 2013,
Theorem 1(ii); Bloznelis 2019, Equations (1)–(2), `\label{d*1}` and `\label{d*1++}`):
$$d_* = \sum_{j = 1}^{\Lambda_1} \tau_j,$$
where $\Lambda_i \sim \mathrm{MixedPoisson}(\lambda_i)$ with
$\lambda_1 = Y_1 a_1 \sqrt{\beta}$, $\lambda_2 = X_1 b_1 \beta^{-1/2}$, and
$\tau_j \sim \mathrm{shiftedNatSizeBias}(\Lambda_2)$.

A key design feature is that `inhomogeneousRIGLimitLaw P₁ P₂ β` is defined unconditionally as
`compoundCountMeasure (inhomogeneousRIGLambda1 P₁ P₂ β) (inhomogeneousRIGTau P₁ P₂ β)`,
which equals `Measure.dirac 0` whenever $a_1 = 0$ or $b_1 = 0$ (even though
`shiftedNatSizeBias (Measure.dirac 0) = 0`), requiring zero non-degeneracy assumptions on the
first moments $a_1, b_1$.

## Main declarations

- `ProbabilityTheory.inhomogeneousRIGLambda1RateLaw`,
  `ProbabilityTheory.inhomogeneousRIGLambda2RateLaw`,
  `ProbabilityTheory.inhomogeneousRIGLambda1`,
  `ProbabilityTheory.inhomogeneousRIGLambda2`,
  `ProbabilityTheory.inhomogeneousRIGTau`,
  `ProbabilityTheory.inhomogeneousRIGLimitLaw`.
- `ProbabilityTheory.inhomogeneousRIGLambda1_real_singleton`,
  `ProbabilityTheory.inhomogeneousRIGLambda2_real_singleton`,
  `ProbabilityTheory.inhomogeneousRIGTau_real_singleton`,
  `ProbabilityTheory.isProbabilityMeasure_inhomogeneousRIGLimitLaw`.
- `ProbabilityTheory.pgf_inhomogeneousRIGLimitLaw`: closed-form generating function
  $$\int \exp\Bigl(y \sqrt{\beta} \int x
    (e^{(t - 1) x b_1 / \sqrt{\beta}} - 1)\,\mathrm{d}P_1\Bigr)\,\mathrm{d}P_2,$$
  holding unconditionally for all $t \in [0, 1]$ including $a_1 = 0$ or $b_1 = 0$.
- `ProbabilityTheory.iIndepFun.hasLaw_sum_range_inhomogeneousRIGLimitLaw`: random-sum
  realization $d_* = \sum_{j = 1}^{\Lambda_1} \tau_j$ (including the degenerate $a_1 = 0$ or
  $b_1 = 0$ regimes via `Measure.dirac 0`).
- `ProbabilityTheory.tendsto_inhomogeneousRIGLimitLaw_truncUpper`: single-truncation continuity
  of `inhomogeneousRIGLimitLaw (P₁.map (fun x ↦ if x ≤ M then x else 0)) P₂ β` as $M \to \infty$
  under finite first moments $\mathbb{E}[X_0] < \infty$ and $\mathbb{E}[Y_0] < \infty$ alone.
- `ProbabilityTheory.inhomogeneousRIGLimitLaw_dirac_zero_left`,
  `ProbabilityTheory.inhomogeneousRIGLimitLaw_dirac_one_real_zero`: degenerate and nontrivial
  explicit witnesses.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal NNReal Nat Topology

namespace ProbabilityTheory

/-! ### 1. Rate Laws, Mixed-Poisson Components, and Compound Limit Distribution -/

section LimitDefinitions

/-- Nonnegative mixing rate law for $\lambda_1 = Y_1 a_1 \sqrt{\beta}$ on `ℝ≥0`, where
$a_1 = \int x\,\mathrm{d}P_1(x)$. -/
noncomputable def inhomogeneousRIGLambda1RateLaw (P₁ P₂ : Measure ℝ) (β : ℝ) : Measure ℝ≥0 :=
  P₂.map fun y ↦ (y * (∫ x : ℝ, x ∂P₁) * Real.sqrt β).toNNReal

/-- Definitional unfolding of `ProbabilityTheory.inhomogeneousRIGLambda1RateLaw`. -/
theorem inhomogeneousRIGLambda1RateLaw_def (P₁ P₂ : Measure ℝ) (β : ℝ) :
    inhomogeneousRIGLambda1RateLaw P₁ P₂ β =
      P₂.map fun y ↦ (y * (∫ x : ℝ, x ∂P₁) * Real.sqrt β).toNNReal := rfl

/-- Nonnegative mixing rate law for $\lambda_2 = X_1 b_1 \beta^{-1/2}$ on `ℝ≥0`, where
$b_1 = \int y\,\mathrm{d}P_2(y)$. -/
noncomputable def inhomogeneousRIGLambda2RateLaw (P₁ P₂ : Measure ℝ) (β : ℝ) : Measure ℝ≥0 :=
  P₁.map fun x ↦ (x * (∫ y : ℝ, y ∂P₂) / Real.sqrt β).toNNReal

/-- Definitional unfolding of `ProbabilityTheory.inhomogeneousRIGLambda2RateLaw`. -/
theorem inhomogeneousRIGLambda2RateLaw_def (P₁ P₂ : Measure ℝ) (β : ℝ) :
    inhomogeneousRIGLambda2RateLaw P₁ P₂ β =
      P₁.map fun x ↦ (x * (∫ y : ℝ, y ∂P₂) / Real.sqrt β).toNNReal := rfl

/-- Mixed-Poisson distribution of $\Lambda_1$ with random rate
$\lambda_1 = Y_1 a_1 \sqrt{\beta}$. -/
noncomputable def inhomogeneousRIGLambda1 (P₁ P₂ : Measure ℝ) (β : ℝ) : Measure ℕ :=
  TauCeti.Probability.mixedPoissonMeasure (inhomogeneousRIGLambda1RateLaw P₁ P₂ β)

/-- Definitional unfolding of `ProbabilityTheory.inhomogeneousRIGLambda1`. -/
theorem inhomogeneousRIGLambda1_def (P₁ P₂ : Measure ℝ) (β : ℝ) :
    inhomogeneousRIGLambda1 P₁ P₂ β =
      TauCeti.Probability.mixedPoissonMeasure (inhomogeneousRIGLambda1RateLaw P₁ P₂ β) := rfl

/-- Mixed-Poisson distribution of $\Lambda_2$ with random rate
$\lambda_2 = X_1 b_1 \beta^{-1/2}$. -/
noncomputable def inhomogeneousRIGLambda2 (P₁ P₂ : Measure ℝ) (β : ℝ) : Measure ℕ :=
  TauCeti.Probability.mixedPoissonMeasure (inhomogeneousRIGLambda2RateLaw P₁ P₂ β)

/-- Definitional unfolding of `ProbabilityTheory.inhomogeneousRIGLambda2`. -/
theorem inhomogeneousRIGLambda2_def (P₁ P₂ : Measure ℝ) (β : ℝ) :
    inhomogeneousRIGLambda2 P₁ P₂ β =
      TauCeti.Probability.mixedPoissonMeasure (inhomogeneousRIGLambda2RateLaw P₁ P₂ β) := rfl

/-- Shifted size-biased jump law $\tau_1$ of $\Lambda_2$:
$\mathbb{P}(\tau_1 = r) = \frac{r + 1}{\mathbb{E}[\Lambda_2]} \mathbb{P}(\Lambda_2 = r + 1)$. -/
noncomputable def inhomogeneousRIGTau (P₁ P₂ : Measure ℝ) (β : ℝ) : Measure ℕ :=
  shiftedNatSizeBias (inhomogeneousRIGLambda2 P₁ P₂ β)

/-- Definitional unfolding of `ProbabilityTheory.inhomogeneousRIGTau`. -/
theorem inhomogeneousRIGTau_def (P₁ P₂ : Measure ℝ) (β : ℝ) :
    inhomogeneousRIGTau P₁ P₂ β = shiftedNatSizeBias (inhomogeneousRIGLambda2 P₁ P₂ β) := rfl

/-- Canonical limiting degree distribution of $d_* = \sum_{j = 1}^{\Lambda_1} \tau_j$ for the
inhomogeneous random intersection graph $G(P_1, P_2, n, m)$ with $m / n \to \beta > 0$. -/
noncomputable def inhomogeneousRIGLimitLaw (P₁ P₂ : Measure ℝ) (β : ℝ) : Measure ℕ :=
  compoundCountMeasure (inhomogeneousRIGLambda1 P₁ P₂ β) (inhomogeneousRIGTau P₁ P₂ β)

/-- Definitional unfolding of `ProbabilityTheory.inhomogeneousRIGLimitLaw`. -/
theorem inhomogeneousRIGLimitLaw_def (P₁ P₂ : Measure ℝ) (β : ℝ) :
    inhomogeneousRIGLimitLaw P₁ P₂ β =
      compoundCountMeasure (inhomogeneousRIGLambda1 P₁ P₂ β) (inhomogeneousRIGTau P₁ P₂ β) := rfl

instance isProbabilityMeasure_inhomogeneousRIGLambda1RateLaw (P₁ P₂ : Measure ℝ)
    [IsProbabilityMeasure P₂] (β : ℝ) :
    IsProbabilityMeasure (inhomogeneousRIGLambda1RateLaw P₁ P₂ β) := by
  rw [inhomogeneousRIGLambda1RateLaw_def]; infer_instance

instance isProbabilityMeasure_inhomogeneousRIGLambda2RateLaw (P₁ P₂ : Measure ℝ)
    [IsProbabilityMeasure P₁] (β : ℝ) :
    IsProbabilityMeasure (inhomogeneousRIGLambda2RateLaw P₁ P₂ β) := by
  rw [inhomogeneousRIGLambda2RateLaw_def]; infer_instance

instance isProbabilityMeasure_inhomogeneousRIGLambda1 (P₁ P₂ : Measure ℝ)
    [IsProbabilityMeasure P₂] (β : ℝ) :
    IsProbabilityMeasure (inhomogeneousRIGLambda1 P₁ P₂ β) := by
  rw [inhomogeneousRIGLambda1_def]; infer_instance

instance isProbabilityMeasure_inhomogeneousRIGLambda2 (P₁ P₂ : Measure ℝ)
    [IsProbabilityMeasure P₁] (β : ℝ) :
    IsProbabilityMeasure (inhomogeneousRIGLambda2 P₁ P₂ β) := by
  rw [inhomogeneousRIGLambda2_def]; infer_instance

end LimitDefinitions

/-! ### 2. Singleton Masses, Integrability, Degenerate Regimes, and Normalization -/

section LimitProperties

private lemma integral_nonneg_of_Iio_zero {P : Measure ℝ} (hP : P (Set.Iio 0) = 0) :
    0 ≤ ∫ x : ℝ, x ∂P := by
  have hae : ∀ᵐ x ∂P, 0 ≤ x := by
    rw [ae_iff]; convert hP using 2; ext x; simp
  exact integral_nonneg_of_ae hae

private lemma ae_nonneg_of_Iio_zero {P : Measure ℝ} (hP : P (Set.Iio 0) = 0) :
    ∀ᵐ x ∂P, 0 ≤ x := by
  rw [ae_iff]; convert hP using 2; ext x; simp

/-- Real singleton probability of $\Lambda_1$:
$\mathbb{P}(\Lambda_1 = r) = \int e^{-\lambda_1(y)} \lambda_1(y)^r / r!\,\mathrm{d}P_2(y)$
when $P_1, P_2$ are supported on $[0, \infty)$ and $\beta \ge 0$. -/
theorem inhomogeneousRIGLambda1_real_singleton {P₁ P₂ : Measure ℝ}
    (hP₁ : P₁ (Set.Iio 0) = 0) (hP₂ : P₂ (Set.Iio 0) = 0) (β : ℝ) (r : ℕ) :
    (inhomogeneousRIGLambda1 P₁ P₂ β).real {r} =
      ∫ y : ℝ, Real.exp (-(y * (∫ x : ℝ, x ∂P₁) * Real.sqrt β)) *
        (y * (∫ x : ℝ, x ∂P₁) * Real.sqrt β) ^ r / (r ! : ℝ) ∂P₂ := by
  have ha1 : 0 ≤ ∫ x : ℝ, x ∂P₁ := integral_nonneg_of_Iio_zero hP₁
  rw [inhomogeneousRIGLambda1_def, TauCeti.Probability.mixedPoissonMeasure_real_singleton,
    inhomogeneousRIGLambda1RateLaw_def,
    integral_map (by fun_prop) (by fun_prop)]
  refine integral_congr_ae ((ae_nonneg_of_Iio_zero hP₂).mono fun y hy ↦ ?_)
  have hnn : 0 ≤ y * (∫ x : ℝ, x ∂P₁) * Real.sqrt β := by positivity
  simp only [Real.coe_toNNReal _ hnn]

/-- Real singleton probability of $\Lambda_2$:
$\mathbb{P}(\Lambda_2 = r) = \int e^{-\lambda_2(x)} \lambda_2(x)^r / r!\,\mathrm{d}P_1(x)$
when $P_1, P_2$ are supported on $[0, \infty)$ and $\beta \ge 0$. -/
theorem inhomogeneousRIGLambda2_real_singleton {P₁ P₂ : Measure ℝ}
    (hP₁ : P₁ (Set.Iio 0) = 0) (hP₂ : P₂ (Set.Iio 0) = 0) (β : ℝ) (r : ℕ) :
    (inhomogeneousRIGLambda2 P₁ P₂ β).real {r} =
      ∫ x : ℝ, Real.exp (-(x * (∫ y : ℝ, y ∂P₂) / Real.sqrt β)) *
        (x * (∫ y : ℝ, y ∂P₂) / Real.sqrt β) ^ r / (r ! : ℝ) ∂P₁ := by
  have hb1 : 0 ≤ ∫ y : ℝ, y ∂P₂ := integral_nonneg_of_Iio_zero hP₂
  rw [inhomogeneousRIGLambda2_def, TauCeti.Probability.mixedPoissonMeasure_real_singleton,
    inhomogeneousRIGLambda2RateLaw_def,
    integral_map (by fun_prop) (by fun_prop)]
  refine integral_congr_ae ((ae_nonneg_of_Iio_zero hP₁).mono fun x hx ↦ ?_)
  have hnn : 0 ≤ x * (∫ y : ℝ, y ∂P₂) / Real.sqrt β := by positivity
  simp only [Real.coe_toNNReal _ hnn]

/-- Integrability of the rate under `inhomogeneousRIGLambda2RateLaw` follows from first-moment
integrability of `P₁`. -/
theorem integrable_coe_inhomogeneousRIGLambda2RateLaw {P₁ P₂ : Measure ℝ}
    (hP₁ : P₁ (Set.Iio 0) = 0) (hP₂ : P₂ (Set.Iio 0) = 0)
    (h1 : Integrable (fun x : ℝ ↦ x) P₁) (β : ℝ) :
    Integrable (fun z : ℝ≥0 ↦ (z : ℝ)) (inhomogeneousRIGLambda2RateLaw P₁ P₂ β) := by
  have hb1 : 0 ≤ ∫ y : ℝ, y ∂P₂ := integral_nonneg_of_Iio_zero hP₂
  rw [inhomogeneousRIGLambda2RateLaw_def,
    integrable_map_measure (by fun_prop) (by fun_prop)]
  refine ((h1.mul_const (∫ y : ℝ, y ∂P₂)).div_const (Real.sqrt β)).congr ?_
  filter_upwards [ae_nonneg_of_Iio_zero hP₁] with x hx
  have hnn : 0 ≤ x * (∫ y : ℝ, y ∂P₂) / Real.sqrt β := by positivity
  exact (Real.coe_toNNReal _ hnn).symm

/-- Mean of $\Lambda_2$ equals $a_1 b_1 / \sqrt{\beta}$. -/
theorem integral_natCast_inhomogeneousRIGLambda2 {P₁ P₂ : Measure ℝ}
    (hP₁ : P₁ (Set.Iio 0) = 0) (hP₂ : P₂ (Set.Iio 0) = 0) (β : ℝ) :
    ∫ k : ℕ, (k : ℝ) ∂inhomogeneousRIGLambda2 P₁ P₂ β =
      (∫ x : ℝ, x ∂P₁) * (∫ y : ℝ, y ∂P₂) / Real.sqrt β := by
  have hb1 : 0 ≤ ∫ y : ℝ, y ∂P₂ := integral_nonneg_of_Iio_zero hP₂
  rw [inhomogeneousRIGLambda2_def, TauCeti.Probability.integral_natCast_mixedPoissonMeasure,
    inhomogeneousRIGLambda2RateLaw_def, integral_map (by fun_prop) (by fun_prop)]
  have hae : (fun x : ℝ ↦ ((x * (∫ y : ℝ, y ∂P₂) / Real.sqrt β).toNNReal : ℝ)) =ᵐ[P₁]
      fun x : ℝ ↦ x * (∫ y : ℝ, y ∂P₂) / Real.sqrt β :=
    (ae_nonneg_of_Iio_zero hP₁).mono fun x hx ↦ Real.coe_toNNReal _ (by positivity)
  rw [integral_congr_ae hae, integral_div, integral_mul_const]

/-- Integrability of `k ↦ (k : ℝ)` under $\Lambda_2$. -/
theorem integrable_natCast_inhomogeneousRIGLambda2 {P₁ P₂ : Measure ℝ}
    (hP₁ : P₁ (Set.Iio 0) = 0) (hP₂ : P₂ (Set.Iio 0) = 0)
    (h1 : Integrable (fun x : ℝ ↦ x) P₁) (β : ℝ) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (inhomogeneousRIGLambda2 P₁ P₂ β) :=
  TauCeti.Probability.integrable_natCast_mixedPoissonMeasure_iff.mpr
    (integrable_coe_inhomogeneousRIGLambda2RateLaw hP₁ hP₂ h1 β)

/-- Exact singleton mass formula (Equation (2), `\label{d*1++}`) for $\tau_1$:
$\mathbb{P}(\tau_1 = r) = \frac{r + 1}{\mathbb{E}[\Lambda_2]} \mathbb{P}(\Lambda_2 = r + 1)$. -/
theorem inhomogeneousRIGTau_real_singleton {P₁ P₂ : Measure ℝ}
    (hP₁ : P₁ (Set.Iio 0) = 0) (hP₂ : P₂ (Set.Iio 0) = 0)
    (h1 : Integrable (fun x : ℝ ↦ x) P₁) (β : ℝ) (r : ℕ) :
    (inhomogeneousRIGTau P₁ P₂ β).real {r} =
      ((r + 1 : ℕ) : ℝ) * (inhomogeneousRIGLambda2 P₁ P₂ β).real {r + 1} /
        ∫ k : ℕ, (k : ℝ) ∂inhomogeneousRIGLambda2 P₁ P₂ β :=
  shiftedNatSizeBias_real_singleton_of_integrable
    (integrable_natCast_inhomogeneousRIGLambda2 hP₁ hP₂ h1 β) r

/-- When $a_1 > 0$, $b_1 > 0$, and $\beta > 0$ with $P_1$ integrable, `inhomogeneousRIGTau` is a
probability measure on `ℕ`. -/
theorem isProbabilityMeasure_inhomogeneousRIGTau {P₁ P₂ : Measure ℝ}
    (hP₁ : P₁ (Set.Iio 0) = 0) (hP₂ : P₂ (Set.Iio 0) = 0)
    (h1 : Integrable (fun x : ℝ ↦ x) P₁)
    (ha : 0 < ∫ x : ℝ, x ∂P₁) (hb : 0 < ∫ y : ℝ, y ∂P₂) {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (inhomogeneousRIGTau P₁ P₂ β) := by
  refine isProbabilityMeasure_shiftedNatSizeBias_of_integrable
    (integrable_natCast_inhomogeneousRIGLambda2 hP₁ hP₂ h1 β) ?_
  rw [integral_natCast_inhomogeneousRIGLambda2 hP₁ hP₂ β]
  positivity

/-- When $a_1 = 0$, $\Lambda_1 = \delta_0$. -/
theorem inhomogeneousRIGLambda1_eq_dirac_zero_of_integral_left_eq_zero {P₁ P₂ : Measure ℝ}
    [IsProbabilityMeasure P₂] (ha : ∫ x : ℝ, x ∂P₁ = 0) (β : ℝ) :
    inhomogeneousRIGLambda1 P₁ P₂ β = Measure.dirac 0 := by
  have hrate : inhomogeneousRIGLambda1RateLaw P₁ P₂ β = Measure.dirac 0 := by
    rw [inhomogeneousRIGLambda1RateLaw_def]
    simp [ha]
  rw [inhomogeneousRIGLambda1_def, hrate, TauCeti.Probability.mixedPoissonMeasure_dirac,
    TauCeti.Probability.poissonMeasure_zero]

/-- When $P_2$ is supported on $[0, \infty)$ with finite vanishing mean $b_1 = 0$,
$\Lambda_1 = \delta_0$. -/
theorem inhomogeneousRIGLambda1_eq_dirac_zero_of_integral_right_eq_zero {P₁ P₂ : Measure ℝ}
    [IsProbabilityMeasure P₂] (hP₂ : P₂ (Set.Iio 0) = 0)
    (h2 : Integrable (fun y : ℝ ↦ y) P₂) (hb : ∫ y : ℝ, y ∂P₂ = 0) (β : ℝ) :
    inhomogeneousRIGLambda1 P₁ P₂ β = Measure.dirac 0 := by
  have hy0 : (fun y : ℝ ↦ y) =ᵐ[P₂] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_nonneg_of_Iio_zero hP₂) h2).mp hb
  have hrate : inhomogeneousRIGLambda1RateLaw P₁ P₂ β = Measure.dirac 0 := by
    rw [inhomogeneousRIGLambda1RateLaw_def]
    have hae : (fun y : ℝ ↦ (y * (∫ x : ℝ, x ∂P₁) * Real.sqrt β).toNNReal) =ᵐ[P₂]
        fun _ ↦ (0 : ℝ≥0) := hy0.mono fun y hy ↦ by simp [hy]
    rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]
  rw [inhomogeneousRIGLambda1_def, hrate, TauCeti.Probability.mixedPoissonMeasure_dirac,
    TauCeti.Probability.poissonMeasure_zero]

/-- Degenerate collapse when $a_1 = 0$: `inhomogeneousRIGLimitLaw P₁ P₂ β = Measure.dirac 0`. -/
theorem inhomogeneousRIGLimitLaw_eq_dirac_zero_of_integral_left_eq_zero {P₁ P₂ : Measure ℝ}
    [IsProbabilityMeasure P₂] (ha : ∫ x : ℝ, x ∂P₁ = 0) (β : ℝ) :
    inhomogeneousRIGLimitLaw P₁ P₂ β = Measure.dirac 0 := by
  rw [inhomogeneousRIGLimitLaw_def,
    inhomogeneousRIGLambda1_eq_dirac_zero_of_integral_left_eq_zero ha β,
    compoundCountMeasure_dirac_zero_left]

/-- Degenerate collapse when $b_1 = 0$: `inhomogeneousRIGLimitLaw P₁ P₂ β = Measure.dirac 0`. -/
theorem inhomogeneousRIGLimitLaw_eq_dirac_zero_of_integral_right_eq_zero {P₁ P₂ : Measure ℝ}
    [IsProbabilityMeasure P₂] (hP₂ : P₂ (Set.Iio 0) = 0)
    (h2 : Integrable (fun y : ℝ ↦ y) P₂) (hb : ∫ y : ℝ, y ∂P₂ = 0) (β : ℝ) :
    inhomogeneousRIGLimitLaw P₁ P₂ β = Measure.dirac 0 := by
  rw [inhomogeneousRIGLimitLaw_def,
    inhomogeneousRIGLambda1_eq_dirac_zero_of_integral_right_eq_zero hP₂ h2 hb β,
    compoundCountMeasure_dirac_zero_left]

/-- **Unconditional normalization**: whenever $P_1, P_2$ are nonnegative measures with $P_2$ a
probability measure, finite first moments, and $\beta > 0$, `inhomogeneousRIGLimitLaw P₁ P₂ β` is
a probability measure on `ℕ` (with no assumption $a_1 > 0$ or $b_1 > 0$). -/
theorem isProbabilityMeasure_inhomogeneousRIGLimitLaw {P₁ P₂ : Measure ℝ}
    [IsProbabilityMeasure P₂]
    (hP₁ : P₁ (Set.Iio 0) = 0) (hP₂ : P₂ (Set.Iio 0) = 0)
    (h1 : Integrable (fun x : ℝ ↦ x) P₁) (h2 : Integrable (fun y : ℝ ↦ y) P₂)
    {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (inhomogeneousRIGLimitLaw P₁ P₂ β) := by
  rcases (integral_nonneg_of_Iio_zero hP₁).eq_or_lt with ha0 | ha_pos
  · rw [inhomogeneousRIGLimitLaw_eq_dirac_zero_of_integral_left_eq_zero ha0.symm β]
    infer_instance
  rcases (integral_nonneg_of_Iio_zero hP₂).eq_or_lt with hb0 | hb_pos
  · rw [inhomogeneousRIGLimitLaw_eq_dirac_zero_of_integral_right_eq_zero hP₂ h2 hb0.symm β]
    infer_instance
  have hτ : IsProbabilityMeasure (inhomogeneousRIGTau P₁ P₂ β) :=
    isProbabilityMeasure_inhomogeneousRIGTau hP₁ hP₂ h1 ha_pos hb_pos hβ
  rw [inhomogeneousRIGLimitLaw_def]
  infer_instance

/-! ### 3. Unconditional Probability Generating Function -/

/-- For every nonnegative $P_1$ with finite first moment, $b \ge 0$, $\beta \in \mathbb{R}$, and
$|t| \le 1$, the cluster exponent integrand
$x \mapsto x (\exp((t - 1) x b / \sqrt{\beta}) - 1)$ is $P_1$-integrable. -/
theorem integrable_cluster_exponent {P₁ : Measure ℝ} (hP₁ : P₁ (Set.Iio 0) = 0)
    (h1 : Integrable (fun x : ℝ ↦ x) P₁) {b β t : ℝ} (hb : 0 ≤ b) (ht : |t| ≤ 1) :
    Integrable (fun x : ℝ ↦ x * (Real.exp ((t - 1) * x * b / Real.sqrt β) - 1)) P₁ := by
  have ht1 : t - 1 ≤ 0 := sub_nonpos.mpr (abs_le.mp ht).2
  refine h1.mono' (by fun_prop) ((ae_nonneg_of_Iio_zero hP₁).mono fun x hx ↦ ?_)
  have harg : (t - 1) * x * b / Real.sqrt β ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ht1 hx) hb)
      (Real.sqrt_nonneg β)
  have hexp_le : Real.exp ((t - 1) * x * b / Real.sqrt β) ≤ 1 := Real.exp_le_one_iff.mpr harg
  have hexp_pos : 0 < Real.exp ((t - 1) * x * b / Real.sqrt β) := Real.exp_pos _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx]
  have habs : |Real.exp ((t - 1) * x * b / Real.sqrt β) - 1| ≤ 1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hexp_le)]; linarith
  exact mul_le_of_le_one_right hx habs

/-- **Closed-form PGF of `inhomogeneousRIGLimitLaw`**: for all nonnegative probability laws
$P_1, P_2$ with finite first moments, $\beta > 0$, and $t \in [0, 1]$ (including the degenerate
cases $a_1 = 0$ or $b_1 = 0$),
$$\mathrm{pgf}(d_*, t) = \int \exp\Bigl(y \sqrt{\beta} \int x
\bigl(e^{(t - 1) x b_1 / \sqrt{\beta}} - 1\bigr)\,\mathrm{d}P_1(x)\Bigr)\,\mathrm{d}P_2(y).$$ -/
theorem pgf_inhomogeneousRIGLimitLaw {P₁ P₂ : Measure ℝ}
    [IsProbabilityMeasure P₂]
    (hP₁ : P₁ (Set.Iio 0) = 0) (hP₂ : P₂ (Set.Iio 0) = 0)
    (h1 : Integrable (fun x : ℝ ↦ x) P₁) (h2 : Integrable (fun y : ℝ ↦ y) P₂)
    {β t : ℝ} (hβ : 0 < β) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    TauCeti.Probability.pgf id (inhomogeneousRIGLimitLaw P₁ P₂ β) t =
      ∫ y : ℝ, Real.exp (y * Real.sqrt β *
        ∫ x : ℝ, x * (Real.exp ((t - 1) * x * (∫ z : ℝ, z ∂P₂) / Real.sqrt β) - 1) ∂P₁) ∂P₂ := by
  have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith, ht1⟩
  rcases (integral_nonneg_of_Iio_zero hP₁).eq_or_lt with ha0 | ha_pos
  · have hx0 : (fun x : ℝ ↦ x) =ᵐ[P₁] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_nonneg_of_Iio_zero hP₁) h1).mp ha0.symm
    have hinner :
        ∫ x : ℝ, x * (Real.exp ((t - 1) * x * (∫ z : ℝ, z ∂P₂) / Real.sqrt β) - 1) ∂P₁ = 0 := by
      have hae : (fun x : ℝ ↦
            x * (Real.exp ((t - 1) * x * (∫ z : ℝ, z ∂P₂) / Real.sqrt β) - 1)) =ᵐ[P₁]
          fun _ ↦ (0 : ℝ) := hx0.mono fun x hx ↦ by simp [hx]
      rw [integral_congr_ae hae, integral_zero]
    rw [inhomogeneousRIGLimitLaw_eq_dirac_zero_of_integral_left_eq_zero ha0.symm β, hinner]
    simp [TauCeti.Probability.pgf_def]
  rcases (integral_nonneg_of_Iio_zero hP₂).eq_or_lt with hb0 | hb_pos
  · rw [inhomogeneousRIGLimitLaw_eq_dirac_zero_of_integral_right_eq_zero hP₂ h2 hb0.symm β, ← hb0]
    simp [TauCeti.Probability.pgf_def]
  set a₁ : ℝ := ∫ x : ℝ, x ∂P₁
  set b₁ : ℝ := ∫ y : ℝ, y ∂P₂
  have hτ_prob : IsProbabilityMeasure (inhomogeneousRIGTau P₁ P₂ β) :=
    isProbabilityMeasure_inhomogeneousRIGTau hP₁ hP₂ h1 ha_pos hb_pos hβ
  have hrate2_int := integrable_coe_inhomogeneousRIGLambda2RateLaw hP₁ hP₂ h1 β
  have hrate2_mean : ∫ z : ℝ≥0, (z : ℝ) ∂inhomogeneousRIGLambda2RateLaw P₁ P₂ β =
      a₁ * b₁ / Real.sqrt β := by
    rw [← TauCeti.Probability.integral_natCast_mixedPoissonMeasure, ← inhomogeneousRIGLambda2_def]
    exact integral_natCast_inhomogeneousRIGLambda2 hP₁ hP₂ β
  have hrate2_pos : 0 < ∫ z : ℝ≥0, (z : ℝ) ∂inhomogeneousRIGLambda2RateLaw P₁ P₂ β := by
    rw [hrate2_mean]; positivity
  have hpgf_tau : TauCeti.Probability.pgf id (inhomogeneousRIGTau P₁ P₂ β) t =
      (∫ x : ℝ, x * Real.exp ((t - 1) * x * b₁ / Real.sqrt β) ∂P₁) / a₁ := by
    rw [inhomogeneousRIGTau_def, inhomogeneousRIGLambda2_def,
      pgf_shiftedNatSizeBias_mixedPoissonMeasure hrate2_int hrate2_pos ht_abs, hrate2_mean,
      inhomogeneousRIGLambda2RateLaw_def, integral_map (by fun_prop) (by fun_prop)]
    have hae : (fun x : ℝ ↦ ((x * b₁ / Real.sqrt β).toNNReal : ℝ) *
          Real.exp ((t - 1) * ((x * b₁ / Real.sqrt β).toNNReal : ℝ))) =ᵐ[P₁]
        fun x : ℝ ↦ (b₁ / Real.sqrt β) * (x * Real.exp ((t - 1) * x * b₁ / Real.sqrt β)) := by
      filter_upwards [ae_nonneg_of_Iio_zero hP₁] with x hx
      have hnn : 0 ≤ x * b₁ / Real.sqrt β := by positivity
      rw [Real.coe_toNNReal _ hnn]
      have harg : (t - 1) * (x * b₁ / Real.sqrt β) = (t - 1) * x * b₁ / Real.sqrt β := by ring
      rw [harg]; ring
    rw [integral_congr_ae hae, integral_const_mul]
    set I : ℝ := ∫ x : ℝ, x * Real.exp ((t - 1) * x * b₁ / Real.sqrt β) ∂P₁
    have hsqrt_ne : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
    have hb_ne : b₁ ≠ 0 := hb_pos.ne'
    have ha_ne : a₁ ≠ 0 := ha_pos.ne'
    field_simp
  have hpgf_tau_nn : 0 ≤ TauCeti.Probability.pgf id (inhomogeneousRIGTau P₁ P₂ β) t := by
    rw [TauCeti.Probability.pgf_def]
    exact integral_nonneg fun k ↦ pow_nonneg ht0 k
  have hsub : a₁ * (TauCeti.Probability.pgf id (inhomogeneousRIGTau P₁ P₂ β) t - 1) =
      ∫ x : ℝ, x * (Real.exp ((t - 1) * x * b₁ / Real.sqrt β) - 1) ∂P₁ := by
    have hint_exp : Integrable (fun x : ℝ ↦ x * Real.exp ((t - 1) * x * b₁ / Real.sqrt β)) P₁ := by
      refine h1.mono' (by fun_prop) ((ae_nonneg_of_Iio_zero hP₁).mono fun x hx ↦ ?_)
      have hle : Real.exp ((t - 1) * x * b₁ / Real.sqrt β) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx)
            hb_pos.le)
          (Real.sqrt_nonneg β))
      rw [Real.norm_of_nonneg (mul_nonneg hx (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right hx hle
    have hsplit : (fun x : ℝ ↦ x * (Real.exp ((t - 1) * x * b₁ / Real.sqrt β) - 1)) =
        fun x : ℝ ↦ x * Real.exp ((t - 1) * x * b₁ / Real.sqrt β) - x := by funext x; ring
    rw [hsplit, integral_sub hint_exp h1, hpgf_tau]
    have ha_ne : a₁ ≠ 0 := ha_pos.ne'
    set I : ℝ := ∫ x : ℝ, x * Real.exp ((t - 1) * x * b₁ / Real.sqrt β) ∂P₁
    change a₁ * (I / a₁ - 1) = I - a₁
    field_simp
  rw [inhomogeneousRIGLimitLaw_def, pgf_compoundCountMeasure_of_abs_le_one _ _ ht_abs,
    inhomogeneousRIGLambda1_def,
    TauCeti.Probability.pgf_mixedPoissonMeasure _ hpgf_tau_nn, mgf,
    inhomogeneousRIGLambda1RateLaw_def, integral_map (by fun_prop) (by fun_prop)]
  refine integral_congr_ae ((ae_nonneg_of_Iio_zero hP₂).mono fun y hy ↦ ?_)
  dsimp only
  have hnn : 0 ≤ y * a₁ * Real.sqrt β := by positivity
  change Real.exp ((TauCeti.Probability.pgf id (inhomogeneousRIGTau P₁ P₂ β) t - 1) *
      ((y * a₁ * Real.sqrt β).toNNReal : ℝ)) =
    Real.exp (y * Real.sqrt β *
      ∫ x : ℝ, x * (Real.exp ((t - 1) * x * b₁ / Real.sqrt β) - 1) ∂P₁)
  rw [Real.coe_toNNReal _ hnn]
  congr 1
  calc (TauCeti.Probability.pgf id (inhomogeneousRIGTau P₁ P₂ β) t - 1) * (y * a₁ * Real.sqrt β)
      = y * Real.sqrt β *
          (a₁ * (TauCeti.Probability.pgf id (inhomogeneousRIGTau P₁ P₂ β) t - 1)) := by ring
    _ = y * Real.sqrt β *
          ∫ x : ℝ, x * (Real.exp ((t - 1) * x * b₁ / Real.sqrt β) - 1) ∂P₁ := by
        rw [hsub]

/-! ### 4. Compound Random-Sum Realization -/

/-- Random-sum realization of `inhomogeneousRIGLimitLaw` (Equation (1), `\label{d*1}`): if
$\tau_0, \tau_1, \dots$ are i.i.d. with law `inhomogeneousRIGTau P₁ P₂ β` and independent of
$\Lambda_1 \sim \mathrm{inhomogeneousRIGLambda1}\;P_1\;P_2\;\beta$, then
$\sum_{j = 0}^{\Lambda_1 - 1} \tau_j$ has law `inhomogeneousRIGLimitLaw P₁ P₂ β`. -/
theorem iIndepFun.hasLaw_sum_range_inhomogeneousRIGLimitLaw {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P₁ P₂ : Measure ℝ} {β : ℝ}
    {Λ₁ : Ω → ℕ} {τ : ℕ → Ω → ℕ}
    (hτ_indep : iIndepFun τ μ)
    (hτ_law : ∀ j : ℕ, HasLaw (τ j) (inhomogeneousRIGTau P₁ P₂ β) μ)
    (hΛ₁ : HasLaw Λ₁ (inhomogeneousRIGLambda1 P₁ P₂ β) μ)
    (hind : IndepFun Λ₁ (fun ω j ↦ τ j ω) μ) :
    HasLaw (fun ω ↦ ∑ j ∈ Finset.range (Λ₁ ω), τ j ω)
      (inhomogeneousRIGLimitLaw P₁ P₂ β) μ := by
  rw [inhomogeneousRIGLimitLaw_def, compoundCountMeasure_def]
  exact hτ_indep.hasLaw_sum_range_bind hτ_law hΛ₁ hind

/-- Unconditional existence of a probability space carrying a compound random sum
$d_* = \sum_{j = 0}^{\Lambda_1 - 1} \tau_j$ with law `inhomogeneousRIGLimitLaw P₁ P₂ β`,
covering both positive-mean and degenerate ($a_1 = 0$ or $b_1 = 0$) regimes. -/
theorem exists_compoundSum_hasLaw_inhomogeneousRIGLimitLaw {P₁ P₂ : Measure ℝ}
    [IsProbabilityMeasure P₂]
    (hP₁ : P₁ (Set.Iio 0) = 0) (hP₂ : P₂ (Set.Iio 0) = 0)
    (h1 : Integrable (fun x : ℝ ↦ x) P₁) (h2 : Integrable (fun y : ℝ ↦ y) P₂)
    {β : ℝ} (hβ : 0 < β) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Λ₁ : Ω → ℕ) (τ : ℕ → Ω → ℕ),
      iIndepFun τ μ ∧ IndepFun Λ₁ (fun ω j ↦ τ j ω) μ ∧
      HasLaw Λ₁ (inhomogeneousRIGLambda1 P₁ P₂ β) μ ∧
      (0 < ∫ x : ℝ, x ∂P₁ → 0 < ∫ y : ℝ, y ∂P₂ →
        ∀ j : ℕ, HasLaw (τ j) (inhomogeneousRIGTau P₁ P₂ β) μ) ∧
      HasLaw (fun ω ↦ ∑ j ∈ Finset.range (Λ₁ ω), τ j ω)
        (inhomogeneousRIGLimitLaw P₁ P₂ β) μ := by
  classical
  let ξ : Measure ℕ :=
    if 0 < ∫ x : ℝ, x ∂P₁ ∧ 0 < ∫ y : ℝ, y ∂P₂ then inhomogeneousRIGTau P₁ P₂ β
    else Measure.dirac 0
  have hξ_prob : IsProbabilityMeasure ξ := by
    dsimp only [ξ]; split_ifs with hpos
    · exact isProbabilityMeasure_inhomogeneousRIGTau hP₁ hP₂ h1 hpos.1 hpos.2 hβ
    · infer_instance
  let μ : Measure (ℕ × (ℕ → ℕ)) :=
    (inhomogeneousRIGLambda1 P₁ P₂ β).prod (Measure.infinitePi fun _ : ℕ ↦ ξ)
  let Λ₁ : ℕ × (ℕ → ℕ) → ℕ := Prod.fst
  let τ : ℕ → ℕ × (ℕ → ℕ) → ℕ := fun j ω ↦ ω.2 j
  have hΛ₁ : HasLaw Λ₁ (inhomogeneousRIGLambda1 P₁ P₂ β) μ :=
    (measurePreserving_fst (μ := inhomogeneousRIGLambda1 P₁ P₂ β)
      (ν := Measure.infinitePi fun _ : ℕ ↦ ξ)).hasLaw
  have hind_seq : IndepFun Λ₁ (fun ω j ↦ τ j ω) μ :=
    indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have hseq_law : HasLaw (fun ω : ℕ × (ℕ → ℕ) ↦ ω.2) (Measure.infinitePi fun _ : ℕ ↦ ξ) μ :=
    (measurePreserving_snd (μ := inhomogeneousRIGLambda1 P₁ P₂ β)
      (ν := Measure.infinitePi fun _ : ℕ ↦ ξ)).hasLaw
  have hτ_indep : iIndepFun τ μ := by
    have hbase : iIndepFun (fun j (f : ℕ → ℕ) ↦ f j) (Measure.infinitePi fun _ : ℕ ↦ ξ) :=
      iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
    have hmp := measurePreserving_snd (μ := inhomogeneousRIGLambda1 P₁ P₂ β)
      (ν := Measure.infinitePi fun _ : ℕ ↦ ξ)
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hbase ⊢
    intro S sets hsets
    have hpre : (⋂ i ∈ S, τ i ⁻¹' sets i) =
        Prod.snd ⁻¹' (⋂ i ∈ S, (fun f : ℕ → ℕ ↦ f i) ⁻¹' sets i) := by
      ext ω; simp [τ]
    have hms : MeasurableSet (⋂ i ∈ S, (fun f : ℕ → ℕ ↦ f i) ⁻¹' sets i) :=
      Finset.measurableSet_biInter S fun i hi ↦ (measurable_pi_apply i) (hsets i hi)
    rw [hpre, show μ = (inhomogeneousRIGLambda1 P₁ P₂ β).prod (Measure.infinitePi fun _ : ℕ ↦ ξ)
        from rfl,
      hmp.measure_preimage hms.nullMeasurableSet, hbase S hsets]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hpre_i : τ i ⁻¹' sets i = Prod.snd ⁻¹' ((fun f : ℕ → ℕ ↦ f i) ⁻¹' sets i) := rfl
    rw [hpre_i]
    exact (hmp.measure_preimage ((measurable_pi_apply i) (hsets i hi)).nullMeasurableSet).symm
  have hτ_ξ (j : ℕ) : HasLaw (τ j) ξ μ :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ξ) j).hasLaw.fun_comp hseq_law
  have hsum_ξ : HasLaw (fun ω ↦ ∑ j ∈ Finset.range (Λ₁ ω), τ j ω)
      (compoundCountMeasure (inhomogeneousRIGLambda1 P₁ P₂ β) ξ) μ := by
    rw [compoundCountMeasure_def]
    exact hτ_indep.hasLaw_sum_range_bind hτ_ξ hΛ₁ hind_seq
  have hlaw_eq : compoundCountMeasure (inhomogeneousRIGLambda1 P₁ P₂ β) ξ =
      inhomogeneousRIGLimitLaw P₁ P₂ β := by
    by_cases hpos : 0 < ∫ x : ℝ, x ∂P₁ ∧ 0 < ∫ y : ℝ, y ∂P₂
    · simp only [ξ, hpos, and_self, ↓reduceIte, inhomogeneousRIGLimitLaw_def]
    · rcases (integral_nonneg_of_Iio_zero hP₁).eq_or_lt with ha0 | ha_pos
      · rw [inhomogeneousRIGLambda1_eq_dirac_zero_of_integral_left_eq_zero ha0.symm β,
          compoundCountMeasure_dirac_zero_left,
          inhomogeneousRIGLimitLaw_eq_dirac_zero_of_integral_left_eq_zero ha0.symm β]
      · have hb0 : ∫ y : ℝ, y ∂P₂ = 0 := by
          rcases (integral_nonneg_of_Iio_zero hP₂).eq_or_lt with hb | hb
          · exact hb.symm
          · exact absurd ⟨ha_pos, hb⟩ hpos
        rw [inhomogeneousRIGLambda1_eq_dirac_zero_of_integral_right_eq_zero hP₂ h2 hb0 β,
          compoundCountMeasure_dirac_zero_left,
          inhomogeneousRIGLimitLaw_eq_dirac_zero_of_integral_right_eq_zero hP₂ h2 hb0 β]
  refine ⟨ℕ × (ℕ → ℕ), inferInstance, μ, inferInstance, Λ₁, τ, hτ_indep, hind_seq, hΛ₁,
    fun ha hb j ↦ ?_, hlaw_eq ▸ hsum_ξ⟩
  simpa only [ξ, ha, hb, and_self, ↓reduceIte] using hτ_ξ j

/-! ### 5. Single-Truncation Continuity of the Limit Law under First Moments -/

/-- **Single-truncation continuity of `inhomogeneousRIGLimitLaw`**: replacing the feature weight
law `P₁` by the pushforward of `x ↦ if x ≤ M then x else 0` converges weakly in
`ProbabilityMeasure ℕ` (hence also in `tvDist`, singleton PMF, and upper tails) as $M \to \infty$,
assuming only finite first moments of $P_1$ and $P_2$. -/
theorem tendsto_inhomogeneousRIGLimitLaw_truncUpper {P₁ P₂ : Measure ℝ}
    [IsProbabilityMeasure P₂]
    (hP₁ : P₁ (Set.Iio 0) = 0) (hP₂ : P₂ (Set.Iio 0) = 0)
    (h1 : Integrable (fun x : ℝ ↦ x) P₁) (h2 : Integrable (fun y : ℝ ↦ y) P₂)
    {β : ℝ} (hβ : 0 < β) :
    let P₁Trunc : ℝ → Measure ℝ := fun M ↦ P₁.map fun x ↦ if x ≤ M then x else 0
    have hprob : ∀ M : ℝ, IsProbabilityMeasure (inhomogeneousRIGLimitLaw (P₁Trunc M) P₂ β) := by
      intro M
      have hm : Measurable (fun x : ℝ ↦ if x ≤ M then x else 0) :=
        measurable_id.ite measurableSet_Iic measurable_const
      have hP1M : (P₁Trunc M) (Set.Iio 0) = 0 := by
        rw [Measure.map_apply hm measurableSet_Iio]
        refine measure_mono_null ?_ hP₁
        intro x hx; simp only [Set.mem_preimage, Set.mem_Iio] at hx ⊢
        split_ifs at hx with hle
        · exact hx
        · exact absurd hx (lt_irrefl 0)
      have h1M : Integrable (fun x : ℝ ↦ x) (P₁Trunc M) := by
        rw [integrable_map_measure (by fun_prop) hm.aemeasurable]
        refine h1.mono' hm.aestronglyMeasurable ((ae_nonneg_of_Iio_zero hP₁).mono fun x hx ↦ ?_)
        simp only [Function.comp_apply]
        split_ifs
        · rw [Real.norm_of_nonneg hx]
        · simpa using hx
      exact isProbabilityMeasure_inhomogeneousRIGLimitLaw hP1M hP₂ h1M h2 hβ
    have hprobLim : IsProbabilityMeasure (inhomogeneousRIGLimitLaw P₁ P₂ β) :=
      isProbabilityMeasure_inhomogeneousRIGLimitLaw hP₁ hP₂ h1 h2 hβ
    let μSeq : ℝ → ProbabilityMeasure ℕ := fun M ↦
      ⟨inhomogeneousRIGLimitLaw (P₁Trunc M) P₂ β, hprob M⟩
    let μLim : ProbabilityMeasure ℕ := ⟨inhomogeneousRIGLimitLaw P₁ P₂ β, hprobLim⟩
    Tendsto μSeq atTop (𝓝 μLim) := by
  intro P₁Trunc hprob hprobLim μSeq μLim
  refine tendsto_probabilityMeasure_nat_of_tendsto_pgf_Ioo ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
  simp only [μSeq, μLim, ProbabilityMeasure.coe_mk]
  set b₁ : ℝ := ∫ z : ℝ, z ∂P₂
  have hb₁ : 0 ≤ b₁ := integral_nonneg_of_Iio_zero hP₂
  have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
  let g : ℝ → ℝ := fun x ↦ x * (Real.exp ((t - 1) * x * b₁ / Real.sqrt β) - 1)
  have hg_meas : Measurable g := by dsimp only [g]; fun_prop
  have hg_int : Integrable g P₁ := integrable_cluster_exponent hP₁ h1 hb₁ ht_abs
  have hg_nonpos : ∀ᵐ x ∂P₁, g x ≤ 0 := (ae_nonneg_of_Iio_zero hP₁).mono fun x hx ↦ by
    have harg : (t - 1) * x * b₁ / Real.sqrt β ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) hx)
          hb₁)
        (Real.sqrt_nonneg β)
    exact mul_nonpos_of_nonneg_of_nonpos hx (sub_nonpos.mpr (Real.exp_le_one_iff.mpr harg))
  have hinner_eq (M : ℝ) :
      ∫ x : ℝ, g x ∂P₁Trunc M = ∫ x : ℝ, (if x ≤ M then g x else 0) ∂P₁ := by
    have hm : Measurable (fun x : ℝ ↦ if x ≤ M then x else 0) :=
      measurable_id.ite measurableSet_Iic measurable_const
    rw [integral_map hm.aemeasurable hg_meas.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    split_ifs <;> simp [g]
  have hinner_tend :
      Tendsto (fun M : ℝ ↦ ∫ x : ℝ, g x ∂P₁Trunc M) atTop (𝓝 (∫ x : ℝ, g x ∂P₁)) := by
    simp_rw [hinner_eq]
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖g x‖)
      (Eventually.of_forall fun M ↦
        (hg_meas.ite measurableSet_Iic measurable_const).aestronglyMeasurable)
      (Eventually.of_forall fun M ↦ ae_of_all _ fun x ↦ by
        split_ifs
        · exact le_rfl
        · simp)
      hg_int.norm (ae_of_all _ fun x ↦ ?_)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨x, fun M hM ↦ ?_⟩)
    simp [hM]
  have hpgf_eq (M : ℝ) :
      TauCeti.Probability.pgf id (inhomogeneousRIGLimitLaw (P₁Trunc M) P₂ β) t =
        ∫ y : ℝ, Real.exp (y * Real.sqrt β * ∫ x : ℝ, g x ∂P₁Trunc M) ∂P₂ := by
    have hm : Measurable (fun x : ℝ ↦ if x ≤ M then x else 0) :=
      measurable_id.ite measurableSet_Iic measurable_const
    have hP1M : (P₁Trunc M) (Set.Iio 0) = 0 := by
      rw [Measure.map_apply hm measurableSet_Iio]
      refine measure_mono_null ?_ hP₁
      intro x hx; simp only [Set.mem_preimage, Set.mem_Iio] at hx ⊢
      split_ifs at hx with hle
      · exact hx
      · exact absurd hx (lt_irrefl 0)
    have h1M : Integrable (fun x : ℝ ↦ x) (P₁Trunc M) := by
      rw [integrable_map_measure (by fun_prop) hm.aemeasurable]
      refine h1.mono' hm.aestronglyMeasurable ((ae_nonneg_of_Iio_zero hP₁).mono fun x hx ↦ ?_)
      simp only [Function.comp_apply]
      split_ifs
      · rw [Real.norm_of_nonneg hx]
      · simpa using hx
    exact pgf_inhomogeneousRIGLimitLaw hP1M hP₂ h1M h2 hβ ht.1.le ht.2.le
  simp_rw [hpgf_eq]
  rw [pgf_inhomogeneousRIGLimitLaw hP₁ hP₂ h1 h2 hβ ht.1.le ht.2.le]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
    (Eventually.of_forall fun M ↦ (by fun_prop : Measurable fun y : ℝ ↦
      Real.exp (y * Real.sqrt β * ∫ x : ℝ, g x ∂P₁Trunc M)).aestronglyMeasurable)
    (Eventually.of_forall fun M ↦ (ae_nonneg_of_Iio_zero hP₂).mono fun y hy ↦ ?_)
    (integrable_const (1 : ℝ))
    (ae_of_all _ fun y ↦ (Real.continuous_exp.tendsto _).comp
      (tendsto_const_nhds.mul hinner_tend))
  have hinner_nonpos : ∫ x : ℝ, g x ∂P₁Trunc M ≤ 0 := by
    rw [hinner_eq]
    refine integral_nonpos_of_ae (hg_nonpos.mono fun x hx ↦ ?_)
    dsimp only
    split_ifs
    · exact hx
    · exact le_rfl
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hy (Real.sqrt_nonneg β)) hinner_nonpos)

/-! ### 6. Explicit Degenerate and Nontrivial Witnesses -/

/-- Degenerate witness: when $P_1 = \delta_0$, `inhomogeneousRIGLimitLaw` collapses to
$\delta_0$. -/
@[simp]
theorem inhomogeneousRIGLimitLaw_dirac_zero_left (P₂ : Measure ℝ) [IsProbabilityMeasure P₂]
    (β : ℝ) : inhomogeneousRIGLimitLaw (Measure.dirac 0) P₂ β = Measure.dirac 0 :=
  inhomogeneousRIGLimitLaw_eq_dirac_zero_of_integral_left_eq_zero (by simp) β

/-- Nontrivial witness: when $P_1 = P_2 = \delta_1$ and $\beta = 1$, the limit law is compound
Poisson $\mathrm{CP}(1, \mathrm{Pois}(1))$ with zero-atom probability $\exp(e^{-1} - 1) < 1$. -/
theorem inhomogeneousRIGLimitLaw_dirac_one_real_zero :
    (inhomogeneousRIGLimitLaw (Measure.dirac (1 : ℝ)) (Measure.dirac (1 : ℝ)) 1).real {0} =
      Real.exp (Real.exp (-1) - 1) := by
  have hIio : (Measure.dirac (1 : ℝ)) (Set.Iio 0) = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Iio]; simp
  have h1 : Integrable (fun x : ℝ ↦ x) (Measure.dirac (1 : ℝ)) := integrable_dirac (by simp)
  have hprob : IsProbabilityMeasure
      (inhomogeneousRIGLimitLaw (Measure.dirac (1 : ℝ)) (Measure.dirac (1 : ℝ)) 1) :=
    isProbabilityMeasure_inhomogeneousRIGLimitLaw hIio hIio h1 h1 zero_lt_one
  have hpgf0 := pgf_inhomogeneousRIGLimitLaw hIio hIio h1 h1 (β := 1) (t := 0)
    zero_lt_one le_rfl zero_le_one
  rw [TauCeti.Probability.pgf_zero] at hpgf0
  simpa using hpgf0

end LimitProperties

end ProbabilityTheory
