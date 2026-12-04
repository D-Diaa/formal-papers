/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import PaperLib.Statistics.HighDimensional.MinimaxRisk
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Stochastic First-Order Oracles, Sequential Interaction Laws, and Noisy Binary Search Bounds

Reusable optimization-oracle and sequential information-theoretic foundations for minimax oracle
complexity lower bounds in smooth and locally Polyak–Łojasiewicz stochastic optimization:

1. **Stochastic first-order oracle predicates (`PaperLib.Optimization.IsBatchSmoothOracle`,
   `PaperLib.Optimization.IsBoundedGradOracle`)**: unbiased mean-squared batch-smooth stochastic
   gradient oracles and uniformly bounded stochastic gradient oracles on real normed spaces,
   together with monotonicity, Lipschitz expectation bounds, and the inner-product-space
   variance inequality `∫ z, ‖gv x z - g x‖ ^ 2 ∂PZ ≤ G ^ 2`.
2. **Adaptive sequential interaction laws and KL chain rule
   (`PaperLib.ProbabilityTheory.seqObsLaw`)**: inductive $T$-round adaptive query-observation joint
   laws via `MeasureTheory.Measure.compProd` (`⊗ₘ`), the exact one-step relative-entropy chain rule
   (`PaperLib.ProbabilityTheory.klDiv_seqObsLaw_succ`), time-additive and a.e.-localized KL upper
   bounds (`PaperLib.ProbabilityTheory.klDiv_seqObsLaw_le`), and scalar additive Gaussian query
   bounds (`PaperLib.ProbabilityTheory.klDiv_gaussianReal_seqObsLaw_le`).
3. **Noisy binary search lower bound (`PaperLib.ProbabilityTheory.nbsKernel`,
   `PaperLib.ProbabilityTheory.noisyBinarySearch_lower_bound`)**: Bernoulli comparison oracle kernel
   on `Fin N`, quadratic and mutual-information KL bounds via `InformationTheory.binaryKL`, and
   Fano-based lower bounds `((1 - δ) * Real.log N - Real.log 2) / (16 * p ^ 2) ≤ T` for both
   `p ∈ Set.Ioo 0 (1 / 4]` and `p ∈ Set.Ioo 0 (1 / 2)`.
4. **Non-vacuity & sharpness witnesses**: private concrete `[Nontrivial E]` witness on
   `EuclideanSpace ℝ (Fin 2)` satisfying both `IsBatchSmoothOracle` and `IsBoundedGradOracle`
   with strict sharpness failures, plus private concrete `Fin 4` adaptive noisy binary search
   witnesses.

## Main declarations

- **Oracle predicates**: `PaperLib.Optimization.IsBatchSmoothOracle`,
  `PaperLib.Optimization.isBatchSmoothOracle_def`,
  `PaperLib.Optimization.isBatchSmoothOracle_iff`, `PaperLib.Optimization.IsBatchSmoothOracle.mono`,
  `PaperLib.Optimization.IsBatchSmoothOracle.norm_grad_sub_le`,
  `PaperLib.Optimization.IsBoundedGradOracle`, `PaperLib.Optimization.isBoundedGradOracle_def`,
  `PaperLib.Optimization.isBoundedGradOracle_iff`, `PaperLib.Optimization.IsBoundedGradOracle.mono`,
  `PaperLib.Optimization.variance_le_sq_of_isBoundedGradOracle`.
- **Sequential interaction & KL bounds**: `PaperLib.ProbabilityTheory.seqHistEquiv`,
  `PaperLib.ProbabilityTheory.seqObsLaw`, `PaperLib.ProbabilityTheory.seqObsLaw_zero`,
  `PaperLib.ProbabilityTheory.seqObsLaw_succ`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_seqObsLaw`,
  `PaperLib.ProbabilityTheory.klDiv_seqObsLaw_succ`,
  `PaperLib.ProbabilityTheory.klDiv_seqObsLaw_le_sum`,
  `PaperLib.ProbabilityTheory.klDiv_seqObsLaw_le`,
  `PaperLib.ProbabilityTheory.gaussianObsKernel`,
  `PaperLib.ProbabilityTheory.klDiv_gaussianReal_seqObsLaw_le_of_ae`,
  `PaperLib.ProbabilityTheory.klDiv_gaussianReal_seqObsLaw_le`.
- **Noisy binary search**: `PaperLib.ProbabilityTheory.nbsKernel`,
  `PaperLib.ProbabilityTheory.nbsKernel_def`, `PaperLib.ProbabilityTheory.nbsKernel_apply`,
  `PaperLib.ProbabilityTheory.klDiv_nbsKernel_le_of_mem_Ioo`,
  `PaperLib.ProbabilityTheory.klDiv_nbsKernel_le`,
  `PaperLib.ProbabilityTheory.noisyBinarySearch_lower_bound`,
  `PaperLib.ProbabilityTheory.noisyBinarySearch_lower_bound_log_two`,
  `PaperLib.ProbabilityTheory.noisyBinarySearch_lower_bound_of_mem_Ioo`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal InnerProductSpace

/-! ### 1. Stochastic First-Order Oracle Predicates -/

namespace PaperLib.Optimization

section StochasticOracles

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [MeasurableSpace Z]

/-- A stochastic gradient oracle `gv : E → Z → E` over `(Z, PZ)` is `(σ, Ltilde)`-batch-smooth
for deterministic map `g : E → E` if `PZ` is a probability measure, each `gv x` is measurable,
unbiased (`∫ z, gv x z ∂PZ = g x`), has second-moment variance at most `σ ^ 2`, and is
`Ltilde`-Lipschitz in mean square (`∫ z, ‖gv x z - gv y z‖ ^ 2 ∂PZ ≤ Ltilde ^ 2 * ‖x - y‖ ^ 2`).
-/
def IsBatchSmoothOracle (g : E → E) (σ Ltilde : ℝ) (gv : E → Z → E) (PZ : Measure Z) : Prop :=
  0 ≤ σ ∧ 0 ≤ Ltilde ∧ IsProbabilityMeasure PZ ∧ (∀ x, Measurable (gv x)) ∧
    (∀ x, Integrable (gv x) PZ ∧ ∫ z, gv x z ∂PZ = g x) ∧
    (∀ x, Integrable (fun z ↦ ‖gv x z - g x‖ ^ 2) PZ ∧
      ∫ z, ‖gv x z - g x‖ ^ 2 ∂PZ ≤ σ ^ 2) ∧
    (∀ x y, Integrable (fun z ↦ ‖gv x z - gv y z‖ ^ 2) PZ ∧
      ∫ z, ‖gv x z - gv y z‖ ^ 2 ∂PZ ≤ Ltilde ^ 2 * ‖x - y‖ ^ 2)

/-- Definitional unfolding of `PaperLib.Optimization.IsBatchSmoothOracle`. -/
theorem isBatchSmoothOracle_def (g : E → E) (σ Ltilde : ℝ) (gv : E → Z → E) (PZ : Measure Z) :
    IsBatchSmoothOracle g σ Ltilde gv PZ =
      (0 ≤ σ ∧ 0 ≤ Ltilde ∧ IsProbabilityMeasure PZ ∧ (∀ x, Measurable (gv x)) ∧
        (∀ x, Integrable (gv x) PZ ∧ ∫ z, gv x z ∂PZ = g x) ∧
        (∀ x, Integrable (fun z ↦ ‖gv x z - g x‖ ^ 2) PZ ∧
          ∫ z, ‖gv x z - g x‖ ^ 2 ∂PZ ≤ σ ^ 2) ∧
        (∀ x y, Integrable (fun z ↦ ‖gv x z - gv y z‖ ^ 2) PZ ∧
          ∫ z, ‖gv x z - gv y z‖ ^ 2 ∂PZ ≤ Ltilde ^ 2 * ‖x - y‖ ^ 2)) := by rfl

/-- Characterization of `PaperLib.Optimization.IsBatchSmoothOracle`. -/
theorem isBatchSmoothOracle_iff {g : E → E} {σ Ltilde : ℝ} {gv : E → Z → E} {PZ : Measure Z} :
    IsBatchSmoothOracle g σ Ltilde gv PZ ↔
      0 ≤ σ ∧ 0 ≤ Ltilde ∧ IsProbabilityMeasure PZ ∧ (∀ x, Measurable (gv x)) ∧
        (∀ x, Integrable (gv x) PZ ∧ ∫ z, gv x z ∂PZ = g x) ∧
        (∀ x, Integrable (fun z ↦ ‖gv x z - g x‖ ^ 2) PZ ∧
          ∫ z, ‖gv x z - g x‖ ^ 2 ∂PZ ≤ σ ^ 2) ∧
        (∀ x y, Integrable (fun z ↦ ‖gv x z - gv y z‖ ^ 2) PZ ∧
          ∫ z, ‖gv x z - gv y z‖ ^ 2 ∂PZ ≤ Ltilde ^ 2 * ‖x - y‖ ^ 2) := by rfl

namespace IsBatchSmoothOracle

variable {g : E → E} {σ Ltilde : ℝ} {gv : E → Z → E} {PZ : Measure Z}

/-- Nonnegativity of the variance bound `σ` extracted from `IsBatchSmoothOracle`. -/
theorem sigma_nonneg (h : IsBatchSmoothOracle g σ Ltilde gv PZ) : 0 ≤ σ := by exact h.1

/-- Nonnegativity of the smoothness constant `Ltilde` extracted from `IsBatchSmoothOracle`. -/
theorem smoothness_nonneg (h : IsBatchSmoothOracle g σ Ltilde gv PZ) : 0 ≤ Ltilde := by exact h.2.1

/-- Probability-measure property of `PZ` extracted from `IsBatchSmoothOracle`. -/
theorem isProbabilityMeasure (h : IsBatchSmoothOracle g σ Ltilde gv PZ) :
    IsProbabilityMeasure PZ := by exact h.2.2.1

/-- Measurability of `gv x` extracted from `IsBatchSmoothOracle`. -/
theorem measurable (h : IsBatchSmoothOracle g σ Ltilde gv PZ) (x : E) : Measurable (gv x) := by
  exact h.2.2.2.1 x

/-- Integrability of `gv x` under `PZ` extracted from `IsBatchSmoothOracle`. -/
theorem integrable (h : IsBatchSmoothOracle g σ Ltilde gv PZ) (x : E) : Integrable (gv x) PZ := by
  exact (h.2.2.2.2.1 x).1

/-- Unbiasedness `∫ z, gv x z ∂PZ = g x` extracted from `IsBatchSmoothOracle`. -/
theorem integral_eq (h : IsBatchSmoothOracle g σ Ltilde gv PZ) (x : E) :
    ∫ z, gv x z ∂PZ = g x := by exact (h.2.2.2.2.1 x).2

/-- Integrability of `z ↦ ‖gv x z - g x‖ ^ 2` extracted from `IsBatchSmoothOracle`. -/
theorem integrable_norm_sub_sq (h : IsBatchSmoothOracle g σ Ltilde gv PZ) (x : E) :
    Integrable (fun z ↦ ‖gv x z - g x‖ ^ 2) PZ := by exact (h.2.2.2.2.2.1 x).1

/-- Variance bound `∫ z, ‖gv x z - g x‖ ^ 2 ∂PZ ≤ σ ^ 2` extracted from
`IsBatchSmoothOracle`. -/
theorem variance_le (h : IsBatchSmoothOracle g σ Ltilde gv PZ) (x : E) :
    ∫ z, ‖gv x z - g x‖ ^ 2 ∂PZ ≤ σ ^ 2 := by exact (h.2.2.2.2.2.1 x).2

/-- Integrability of `z ↦ ‖gv x z - gv y z‖ ^ 2` extracted from `IsBatchSmoothOracle`. -/
theorem integrable_norm_diff_sq (h : IsBatchSmoothOracle g σ Ltilde gv PZ) (x y : E) :
    Integrable (fun z ↦ ‖gv x z - gv y z‖ ^ 2) PZ := by exact (h.2.2.2.2.2.2 x y).1

/-- Mean-squared smoothness `∫ z, ‖gv x z - gv y z‖ ^ 2 ∂PZ ≤ Ltilde ^ 2 * ‖x - y‖ ^ 2`
extracted from `IsBatchSmoothOracle`. -/
theorem mean_sq_diff_le (h : IsBatchSmoothOracle g σ Ltilde gv PZ) (x y : E) :
    ∫ z, ‖gv x z - gv y z‖ ^ 2 ∂PZ ≤ Ltilde ^ 2 * ‖x - y‖ ^ 2 := by exact (h.2.2.2.2.2.2 x y).2

/-- Monotonicity of `IsBatchSmoothOracle` in `(σ, Ltilde)`. -/
theorem mono (h : IsBatchSmoothOracle g σ Ltilde gv PZ) {σ' Ltilde' : ℝ}
    (hσ : σ ≤ σ') (hL : Ltilde ≤ Ltilde') : IsBatchSmoothOracle g σ' Ltilde' gv PZ := by
  exact ⟨h.sigma_nonneg.trans hσ, h.smoothness_nonneg.trans hL,
    h.isProbabilityMeasure, h.measurable,
    fun x ↦ ⟨h.integrable x, h.integral_eq x⟩,
    fun x ↦ ⟨h.integrable_norm_sub_sq x,
      (h.variance_le x).trans (pow_le_pow_left₀ h.sigma_nonneg hσ 2)⟩,
    fun x y ↦ ⟨h.integrable_norm_diff_sq x y,
      (h.mean_sq_diff_le x y).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.smoothness_nonneg hL 2) (sq_nonneg _))⟩⟩

/-- Batch smoothness implies that the expected gradient map `g` is `Ltilde`-Lipschitz:
`‖g x - g y‖ ≤ Ltilde * ‖x - y‖`. -/
theorem norm_grad_sub_le (h : IsBatchSmoothOracle g σ Ltilde gv PZ) (x y : E) :
    ‖g x - g y‖ ≤ Ltilde * ‖x - y‖ := by
  have hPZ := h.isProbabilityMeasure
  let φ : Z → E := fun z ↦ gv x z - gv y z
  have hφ_int : Integrable φ PZ := (h.integrable x).sub (h.integrable y)
  have hu_int : Integrable (fun z ↦ ‖φ z‖) PZ := hφ_int.norm
  have hu2_int : Integrable (fun z ↦ ‖φ z‖ ^ 2) PZ := h.integrable_norm_diff_sq x y
  set m : ℝ := ∫ z, ‖φ z‖ ∂PZ
  have hg_le : ‖g x - g y‖ ≤ m := by
    rw [← h.integral_eq x, ← h.integral_eq y, ← integral_sub (h.integrable x) (h.integrable y)]
    exact norm_integral_le_integral_norm φ
  have hm_sq : m ^ 2 ≤ ∫ z, ‖φ z‖ ^ 2 ∂PZ := by
    have hvar : 0 ≤ ∫ z, (‖φ z‖ - m) ^ 2 ∂PZ := integral_nonneg fun _ ↦ sq_nonneg _
    have hsub_int : Integrable (fun z ↦ ‖φ z‖ ^ 2 - 2 * m * ‖φ z‖) PZ :=
      hu2_int.sub (hu_int.const_mul (2 * m))
    have hexp : (fun z ↦ (‖φ z‖ - m) ^ 2) = fun z ↦ (‖φ z‖ ^ 2 - 2 * m * ‖φ z‖) + m ^ 2 := by
      ext z; ring
    rw [hexp, integral_add hsub_int (integrable_const (m ^ 2)),
      integral_sub hu2_int (hu_int.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, smul_eq_mul, one_mul] at hvar
    change 0 ≤ (∫ z, ‖φ z‖ ^ 2 ∂PZ) - 2 * m * m + m ^ 2 at hvar
    linarith
  have hsq_le : ‖g x - g y‖ ^ 2 ≤ (Ltilde * ‖x - y‖) ^ 2 := calc
    ‖g x - g y‖ ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hg_le 2
    _ ≤ ∫ z, ‖φ z‖ ^ 2 ∂PZ := hm_sq
    _ ≤ Ltilde ^ 2 * ‖x - y‖ ^ 2 := h.mean_sq_diff_le x y
    _ = (Ltilde * ‖x - y‖) ^ 2 := by ring
  exact le_of_sq_le_sq hsq_le (mul_nonneg h.smoothness_nonneg (norm_nonneg _))

end IsBatchSmoothOracle

/-- A stochastic gradient oracle `gv : E → Z → E` over `(Z, PZ)` is `G`-bounded for `g : E → E`
if `0 ≤ G`, `PZ` is a probability measure, each `gv x` is measurable and unbiased
(`∫ z, gv x z ∂PZ = g x`), and `‖gv x z‖ ≤ G` everywhere. -/
def IsBoundedGradOracle (g : E → E) (G : ℝ) (gv : E → Z → E) (PZ : Measure Z) : Prop :=
  0 ≤ G ∧ IsProbabilityMeasure PZ ∧ (∀ x, Measurable (gv x)) ∧
    (∀ x, Integrable (gv x) PZ ∧ ∫ z, gv x z ∂PZ = g x) ∧
    (∀ x z, ‖gv x z‖ ≤ G)

/-- Definitional unfolding of `PaperLib.Optimization.IsBoundedGradOracle`. -/
theorem isBoundedGradOracle_def (g : E → E) (G : ℝ) (gv : E → Z → E) (PZ : Measure Z) :
    IsBoundedGradOracle g G gv PZ =
      (0 ≤ G ∧ IsProbabilityMeasure PZ ∧ (∀ x, Measurable (gv x)) ∧
        (∀ x, Integrable (gv x) PZ ∧ ∫ z, gv x z ∂PZ = g x) ∧
        (∀ x z, ‖gv x z‖ ≤ G)) := by rfl

/-- Characterization of `PaperLib.Optimization.IsBoundedGradOracle`. -/
theorem isBoundedGradOracle_iff {g : E → E} {G : ℝ} {gv : E → Z → E} {PZ : Measure Z} :
    IsBoundedGradOracle g G gv PZ ↔
      0 ≤ G ∧ IsProbabilityMeasure PZ ∧ (∀ x, Measurable (gv x)) ∧
        (∀ x, Integrable (gv x) PZ ∧ ∫ z, gv x z ∂PZ = g x) ∧
        (∀ x z, ‖gv x z‖ ≤ G) := by rfl

namespace IsBoundedGradOracle

variable {g : E → E} {G : ℝ} {gv : E → Z → E} {PZ : Measure Z}

/-- Nonnegativity of the norm bound `G` extracted from `IsBoundedGradOracle`. -/
theorem bound_nonneg (h : IsBoundedGradOracle g G gv PZ) : 0 ≤ G := by exact h.1

/-- Probability-measure property of `PZ` extracted from `IsBoundedGradOracle`. -/
theorem isProbabilityMeasure (h : IsBoundedGradOracle g G gv PZ) : IsProbabilityMeasure PZ := by
  exact h.2.1

/-- Measurability of `gv x` extracted from `IsBoundedGradOracle`. -/
theorem measurable (h : IsBoundedGradOracle g G gv PZ) (x : E) : Measurable (gv x) := by
  exact h.2.2.1 x

/-- Integrability of `gv x` under `PZ` extracted from `IsBoundedGradOracle`. -/
theorem integrable (h : IsBoundedGradOracle g G gv PZ) (x : E) : Integrable (gv x) PZ := by
  exact (h.2.2.2.1 x).1

/-- Unbiasedness `∫ z, gv x z ∂PZ = g x` extracted from `IsBoundedGradOracle`. -/
theorem integral_eq (h : IsBoundedGradOracle g G gv PZ) (x : E) : ∫ z, gv x z ∂PZ = g x := by
  exact (h.2.2.2.1 x).2

/-- Pointwise norm bound `‖gv x z‖ ≤ G` extracted from `IsBoundedGradOracle`. -/
theorem norm_le (h : IsBoundedGradOracle g G gv PZ) (x : E) (z : Z) : ‖gv x z‖ ≤ G := by
  exact h.2.2.2.2 x z

/-- Monotonicity of `IsBoundedGradOracle` in the bound `G`. -/
theorem mono (h : IsBoundedGradOracle g G gv PZ) {G' : ℝ} (hG : G ≤ G') :
    IsBoundedGradOracle g G' gv PZ := by
  exact ⟨h.bound_nonneg.trans hG, h.isProbabilityMeasure, h.measurable,
    fun x ↦ ⟨h.integrable x, h.integral_eq x⟩, fun x z ↦ (h.norm_le x z).trans hG⟩

/-- Expected-gradient norm bound `‖g x‖ ≤ G` implied by `IsBoundedGradOracle`. -/
theorem norm_expected_le (h : IsBoundedGradOracle g G gv PZ) (x : E) : ‖g x‖ ≤ G := by
  have hPZ := h.isProbabilityMeasure
  rw [← h.integral_eq x]
  calc ‖∫ z, gv x z ∂PZ‖
      ≤ ∫ z, ‖gv x z‖ ∂PZ := norm_integral_le_integral_norm _
    _ ≤ ∫ _z, G ∂PZ := integral_mono (h.integrable x).norm (integrable_const G) (h.norm_le x)
    _ = G := by simp

private lemma integrable_norm_sq (h : IsBoundedGradOracle g G gv PZ) (x : E) :
    Integrable (fun z ↦ ‖gv x z‖ ^ 2) PZ := by
  have hPZ := h.isProbabilityMeasure
  refine (integrable_const (G ^ 2)).mono'
    ((h.integrable x).aestronglyMeasurable.norm.pow 2) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.norm_le x z) 2

/-- Square-integrability of the centered gradient noise `z ↦ ‖gv x z - g x‖ ^ 2` under
`IsBoundedGradOracle`. -/
theorem integrable_norm_sub_sq (h : IsBoundedGradOracle g G gv PZ) (x : E) :
    Integrable (fun z ↦ ‖gv x z - g x‖ ^ 2) PZ := by
  have hPZ := h.isProbabilityMeasure
  refine (integrable_const ((2 * G) ^ 2)).mono'
    (((h.integrable x).aestronglyMeasurable.sub aestronglyMeasurable_const).norm.pow 2)
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  calc ‖gv x z - g x‖
      ≤ ‖gv x z‖ + ‖g x‖ := norm_sub_le _ _
    _ ≤ G + G := add_le_add (h.norm_le x z) (h.norm_expected_le x)
    _ = 2 * G := by ring

end IsBoundedGradOracle

end StochasticOracles

/-- **Variance bound for bounded stochastic gradients**: in any real inner product space `E`, a
`G`-bounded unbiased stochastic gradient oracle has centered variance at most `G ^ 2`. -/
theorem variance_le_sq_of_isBoundedGradOracle {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [MeasurableSpace Z]
    {g : E → E} {G : ℝ} {gv : E → Z → E} {PZ : Measure Z}
    (h : IsBoundedGradOracle g G gv PZ) (x : E) :
    ∫ z, ‖gv x z - g x‖ ^ 2 ∂PZ ≤ G ^ 2 := by
  have hPZ := h.isProbabilityMeasure
  have hsq_le : ∫ z, ‖gv x z‖ ^ 2 ∂PZ ≤ G ^ 2 := by
    calc ∫ z, ‖gv x z‖ ^ 2 ∂PZ
        ≤ ∫ _z, G ^ 2 ∂PZ := integral_mono (h.integrable_norm_sq x) (integrable_const (G ^ 2))
          fun z ↦ pow_le_pow_left₀ (norm_nonneg _) (h.norm_le x z) 2
      _ = G ^ 2 := by simp
  by_cases hE : CompleteSpace E
  · have hlin_int : Integrable (fun z ↦ ⟪gv x z, g x⟫_ℝ) PZ :=
      ((innerSL ℝ (g x)).integrable_comp (h.integrable x)).congr
        (ae_of_all _ fun z ↦
          (innerSL_apply_apply (𝕜 := ℝ) (g x) (gv x z)).trans (real_inner_comm _ _))
    have hlin_val : ∫ z, ⟪gv x z, g x⟫_ℝ ∂PZ = ‖g x‖ ^ 2 := by
      have hcomm := (innerSL ℝ (g x)).integral_comp_comm (h.integrable x)
      simp only [innerSL_apply_apply, h.integral_eq x, real_inner_self_eq_norm_sq] at hcomm
      simpa only [real_inner_comm] using hcomm
    have hexp : (fun z ↦ ‖gv x z - g x‖ ^ 2) =
        fun z ↦ (‖gv x z‖ ^ 2 - 2 * ⟪gv x z, g x⟫_ℝ) + ‖g x‖ ^ 2 :=
      funext fun z ↦ by exact norm_sub_sq_real _ _
    rw [hexp,
      integral_add (f := fun z ↦ ‖gv x z‖ ^ 2 - 2 * ⟪gv x z, g x⟫_ℝ)
        ((h.integrable_norm_sq x).sub (hlin_int.const_mul 2)) (integrable_const (‖g x‖ ^ 2)),
      integral_sub (f := fun z ↦ ‖gv x z‖ ^ 2) (g := fun z ↦ 2 * ⟪gv x z, g x⟫_ℝ)
        (h.integrable_norm_sq x) (hlin_int.const_mul 2),
      integral_const_mul, hlin_val, integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith [sq_nonneg ‖g x‖]
  · have hg0 : g x = 0 := by rw [← h.integral_eq x, integral_of_not_completeSpace hE]
    simpa only [hg0, sub_zero] using hsq_le

end PaperLib.Optimization

/-! ### 2. Adaptive Sequential Interaction Laws and KL Chain Rule -/

namespace PaperLib.ProbabilityTheory

section SequentialLaws

/-- Canonical measurable equivalence identifying `((Ω₀ × (Fin t → Y)) × Y)` with
`(Ω₀ × (Fin (t + 1) → Y))` by appending the round-`t` observation via `Fin.snoc`. -/
def seqHistEquiv (Ω₀ Y : Type*) [MeasurableSpace Ω₀] [MeasurableSpace Y] (t : ℕ) :
    (Ω₀ × (Fin t → Y)) × Y ≃ᵐ Ω₀ × (Fin (t + 1) → Y) where
  toFun p := (p.1.1, Fin.snoc p.1.2 p.2)
  invFun p := ((p.1, Fin.init p.2), p.2 (Fin.last t))
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun := by
    refine measurable_fst.fst.prodMk (measurable_pi_iff.2 fun i ↦ ?_)
    induction i using Fin.lastCases with
    | last => simpa using measurable_snd
    | cast j =>
      simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply j).comp measurable_fst.snd
  measurable_invFun :=
    (measurable_fst.prodMk
      (measurable_pi_iff.2 fun j ↦ (measurable_pi_apply j.castSucc).comp measurable_snd)).prodMk
      ((measurable_pi_apply (Fin.last t)).comp measurable_snd)

/-- Forward evaluation of `PaperLib.ProbabilityTheory.seqHistEquiv`. -/
@[simp, grind =]
theorem seqHistEquiv_apply {Ω₀ Y : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Y] (t : ℕ)
    (p : (Ω₀ × (Fin t → Y)) × Y) :
    seqHistEquiv Ω₀ Y t p = (p.1.1, Fin.snoc p.1.2 p.2) := by rfl

/-- Inverse evaluation of `PaperLib.ProbabilityTheory.seqHistEquiv`. -/
@[simp, grind =]
theorem seqHistEquiv_symm_apply {Ω₀ Y : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Y] (t : ℕ)
    (p : Ω₀ × (Fin (t + 1) → Y)) :
    (seqHistEquiv Ω₀ Y t).symm p = ((p.1, Fin.init p.2), p.2 (Fin.last t)) := by rfl

/-- Joint law of the initial seed `(Ω₀, μ₀)` and the first `t` observations under adaptive
measurable queries `query s : Ω₀ × (Fin s → Y) → Q` and observation kernel `K : Kernel Q Y`,
defined inductively via composition-products (`⊗ₘ`). -/
noncomputable def seqObsLaw {Ω₀ Q Y : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Q]
    [MeasurableSpace Y] (query : (t : ℕ) → (Ω₀ × (Fin t → Y)) → Q)
    (hquery : ∀ t, Measurable (query t)) (K : Kernel Q Y) (μ₀ : Measure Ω₀) :
    (t : ℕ) → Measure (Ω₀ × (Fin t → Y))
  | 0 => μ₀.prod (Measure.dirac Fin.elim0)
  | t + 1 =>
    ((seqObsLaw query hquery K μ₀ t) ⊗ₘ (K.comap (query t) (hquery t))).map
      (seqHistEquiv Ω₀ Y t)

/-- Base-case unfolding of `PaperLib.ProbabilityTheory.seqObsLaw` at `t = 0`. -/
@[simp, grind =]
theorem seqObsLaw_zero {Ω₀ Q Y : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Q]
    [MeasurableSpace Y] (query : (t : ℕ) → (Ω₀ × (Fin t → Y)) → Q)
    (hquery : ∀ t, Measurable (query t)) (K : Kernel Q Y) (μ₀ : Measure Ω₀) :
    seqObsLaw query hquery K μ₀ 0 = μ₀.prod (Measure.dirac Fin.elim0) := by rfl

/-- Inductive step unfolding of `PaperLib.ProbabilityTheory.seqObsLaw` at `t + 1`. -/
@[simp, grind =]
theorem seqObsLaw_succ {Ω₀ Q Y : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Q]
    [MeasurableSpace Y] (query : (t : ℕ) → (Ω₀ × (Fin t → Y)) → Q)
    (hquery : ∀ t, Measurable (query t)) (K : Kernel Q Y) (μ₀ : Measure Ω₀) (t : ℕ) :
    seqObsLaw query hquery K μ₀ (t + 1) =
      ((seqObsLaw query hquery K μ₀ t) ⊗ₘ (K.comap (query t) (hquery t))).map
        (seqHistEquiv Ω₀ Y t) := by rfl

/-- The `t`-step adaptive sequential interaction law `seqObsLaw` is a probability measure whenever
`μ₀` is a probability measure and `K` is a Markov kernel. -/
instance instIsProbabilityMeasureSeqObsLaw {Ω₀ Q Y : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Q] [MeasurableSpace Y] (query : (t : ℕ) → (Ω₀ × (Fin t → Y)) → Q)
    (hquery : ∀ t, Measurable (query t)) (K : Kernel Q Y) [IsMarkovKernel K] (μ₀ : Measure Ω₀)
    [IsProbabilityMeasure μ₀] (t : ℕ) :
    IsProbabilityMeasure (seqObsLaw query hquery K μ₀ t) := by
  induction t with
  | zero => rw [seqObsLaw_zero]; infer_instance
  | succ t _ =>
    rw [seqObsLaw_succ]
    exact (Measure.isProbabilityMeasure_map_iff (seqHistEquiv Ω₀ Y t).measurable.aemeasurable).mpr
      inferInstance

/-- Named probability-measure theorem for `PaperLib.ProbabilityTheory.seqObsLaw`. -/
theorem isProbabilityMeasure_seqObsLaw {Ω₀ Q Y : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Q] [MeasurableSpace Y] (query : (t : ℕ) → (Ω₀ × (Fin t → Y)) → Q)
    (hquery : ∀ t, Measurable (query t)) (K : Kernel Q Y) [IsMarkovKernel K] (μ₀ : Measure Ω₀)
    [IsProbabilityMeasure μ₀] (t : ℕ) :
    IsProbabilityMeasure (seqObsLaw query hquery K μ₀ t) := inferInstance

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

/-- **Exact one-step adaptive KL chain rule**: for a countably generated observation space `Y`
(in particular any `StandardBorelSpace Y`), probability seed laws `μ₀, μ₁`, and Markov observation
kernels `K₀, K₁`, the relative entropy at step `t + 1` splits into the step-`t` divergence plus
the expected conditional divergence at the queried point `query t p`. -/
theorem klDiv_seqObsLaw_succ {Ω₀ Q Y : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Q]
    [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    (query : (t : ℕ) → (Ω₀ × (Fin t → Y)) → Q) (hquery : ∀ t, Measurable (query t))
    (K₀ K₁ : Kernel Q Y) [IsMarkovKernel K₀] [IsMarkovKernel K₁]
    (μ₀ μ₁ : Measure Ω₀) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] (t : ℕ) :
    klDiv (seqObsLaw query hquery K₀ μ₀ (t + 1)) (seqObsLaw query hquery K₁ μ₁ (t + 1)) =
      klDiv (seqObsLaw query hquery K₀ μ₀ t) (seqObsLaw query hquery K₁ μ₁ t) +
        ∫⁻ p, klDiv (K₀ (query t p)) (K₁ (query t p)) ∂(seqObsLaw query hquery K₀ μ₀ t) := by
  rw [seqObsLaw_succ, seqObsLaw_succ, klDiv_map_measurableEquiv,
    TauCeti.klDiv_compProd_eq_add_lintegral]
  rfl

/-- **Adaptive sequential KL sum bound**: if at each step `t < T` the conditional KL divergence
`klDiv (K₀ (query t p)) (K₁ (query t p))` is at most `C t` almost everywhere under the `K₀`
interaction law at step `t`, then the `T`-step joint KL divergence is at most
`∑ t ∈ Finset.range T, C t`. -/
theorem klDiv_seqObsLaw_le_sum {Ω₀ Q Y : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Q]
    [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    (query : (t : ℕ) → (Ω₀ × (Fin t → Y)) → Q) (hquery : ∀ t, Measurable (query t))
    (K₀ K₁ : Kernel Q Y) [IsMarkovKernel K₀] [IsMarkovKernel K₁]
    (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀] {T : ℕ} {C : ℕ → ℝ≥0∞}
    (hC : ∀ t < T, ∀ᵐ p ∂(seqObsLaw query hquery K₀ μ₀ t),
      klDiv (K₀ (query t p)) (K₁ (query t p)) ≤ C t) :
    klDiv (seqObsLaw query hquery K₀ μ₀ T) (seqObsLaw query hquery K₁ μ₀ T) ≤
      ∑ t ∈ Finset.range T, C t := by
  induction T with
  | zero => rw [seqObsLaw_zero, seqObsLaw_zero, Finset.range_zero, Finset.sum_empty, klDiv_self]
  | succ T ih =>
    rw [klDiv_seqObsLaw_succ, Finset.sum_range_succ]
    refine add_le_add (ih fun t ht ↦ hC t (Nat.lt_succ_of_lt ht)) ?_
    calc ∫⁻ p, klDiv (K₀ (query T p)) (K₁ (query T p)) ∂(seqObsLaw query hquery K₀ μ₀ T)
        ≤ ∫⁻ _p, C T ∂(seqObsLaw query hquery K₀ μ₀ T) :=
          lintegral_mono_ae (hC T (Nat.lt_succ_self T))
      _ = C T := by simp

/-- **Uniform/a.e. adaptive sequential KL bound**: if at each step `t < T` the conditional KL
divergence `klDiv (K₀ (query t p)) (K₁ (query t p))` is at most `C` almost everywhere under the
`K₀` interaction law at step `t`, then the `T`-step joint KL divergence is at most `(T : ℝ≥0∞) * C`.
In particular, this applies both when `∀ q, klDiv (K₀ q) (K₁ q) ≤ C` and when queries stay almost
surely inside a localized region where `klDiv (K₀ q) (K₁ q) ≤ C`. -/
theorem klDiv_seqObsLaw_le {Ω₀ Q Y : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Q]
    [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    (query : (t : ℕ) → (Ω₀ × (Fin t → Y)) → Q) (hquery : ∀ t, Measurable (query t))
    (K₀ K₁ : Kernel Q Y) [IsMarkovKernel K₀] [IsMarkovKernel K₁]
    (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀] {T : ℕ} {C : ℝ≥0∞}
    (hC : ∀ t < T, ∀ᵐ p ∂(seqObsLaw query hquery K₀ μ₀ t),
      klDiv (K₀ (query t p)) (K₁ (query t p)) ≤ C) :
    klDiv (seqObsLaw query hquery K₀ μ₀ T) (seqObsLaw query hquery K₁ μ₀ T) ≤
      (T : ℝ≥0∞) * C := by
  simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
    klDiv_seqObsLaw_le_sum query hquery K₀ K₁ μ₀ (C := fun _ ↦ C) hC

/-- Markov observation kernel returning a scalar Gaussian `gaussianReal (m q) v` at query `q`. -/
noncomputable def gaussianObsKernel {Q : Type*} [MeasurableSpace Q] (m : Q → ℝ)
    (hm : Measurable m) (v : ℝ≥0) : Kernel Q ℝ where
  toFun q := gaussianReal (m q) v
  measurable' := measurable_gaussianReal.comp (hm.prodMk measurable_const)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.gaussianObsKernel`. -/
theorem gaussianObsKernel_def {Q : Type*} [MeasurableSpace Q] (m : Q → ℝ) (hm : Measurable m)
    (v : ℝ≥0) (q : Q) :
    gaussianObsKernel m hm v q = gaussianReal (m q) v := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.gaussianObsKernel` at a query `q`. -/
@[simp, grind =]
theorem gaussianObsKernel_apply {Q : Type*} [MeasurableSpace Q] (m : Q → ℝ) (hm : Measurable m)
    (v : ℝ≥0) (q : Q) :
    gaussianObsKernel m hm v q = gaussianReal (m q) v := by rfl

/-- `PaperLib.ProbabilityTheory.gaussianObsKernel` is a Markov kernel. -/
instance instIsMarkovKernelGaussianObsKernel {Q : Type*} [MeasurableSpace Q] (m : Q → ℝ)
    (hm : Measurable m) (v : ℝ≥0) : IsMarkovKernel (gaussianObsKernel m hm v) :=
  ⟨fun q ↦ by rw [gaussianObsKernel_apply]; infer_instance⟩

/-- **Localized adaptive sequential Gaussian KL bound**: for scalar additive Gaussian observations
`gaussianReal (mᵢ q) (σ ^ 2)` (`σ > 0`), if `|m₀ (query t p) - m₁ (query t p)| ≤ Δ` almost
everywhere under `m₀` at every round `t < T`, then the `T`-step joint KL divergence is at most
`ENNReal.ofReal ((T : ℝ) * Δ ^ 2 / (2 * σ ^ 2))`. -/
theorem klDiv_gaussianReal_seqObsLaw_le_of_ae {Ω₀ Q : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Q] (query : (t : ℕ) → (Ω₀ × (Fin t → ℝ)) → Q)
    (hquery : ∀ t, Measurable (query t)) (m₀ m₁ : Q → ℝ) (hm₀ : Measurable m₀)
    (hm₁ : Measurable m₁) {σ : ℝ} (hσ : 0 < σ) (Δ : ℝ) (μ₀ : Measure Ω₀)
    [IsProbabilityMeasure μ₀] {T : ℕ}
    (hΔ : ∀ t < T,
      ∀ᵐ p ∂(seqObsLaw query hquery (gaussianObsKernel m₀ hm₀ ⟨σ ^ 2, sq_nonneg σ⟩) μ₀ t),
        |m₀ (query t p) - m₁ (query t p)| ≤ Δ) :
    klDiv (seqObsLaw query hquery (gaussianObsKernel m₀ hm₀ ⟨σ ^ 2, sq_nonneg σ⟩) μ₀ T)
        (seqObsLaw query hquery (gaussianObsKernel m₁ hm₁ ⟨σ ^ 2, sq_nonneg σ⟩) μ₀ T) ≤
      ENNReal.ofReal ((T : ℝ) * Δ ^ 2 / (2 * σ ^ 2)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := fun h0 ↦ hσ.ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal h0))
  have hstep : ∀ t < T,
      ∀ᵐ p ∂(seqObsLaw query hquery (gaussianObsKernel m₀ hm₀ v) μ₀ t),
        klDiv (gaussianObsKernel m₀ hm₀ v (query t p))
            (gaussianObsKernel m₁ hm₁ v (query t p)) ≤
          ENNReal.ofReal (Δ ^ 2 / (2 * σ ^ 2)) := fun t ht ↦ by
    filter_upwards [hΔ t ht] with p hp
    rw [gaussianObsKernel_apply, gaussianObsKernel_apply,
      InformationTheory.klDiv_gaussianReal_same_var (m₀ (query t p)) (m₁ (query t p)) hv]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity))
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hp 2
  refine (klDiv_seqObsLaw_le query hquery (gaussianObsKernel m₀ hm₀ v)
    (gaussianObsKernel m₁ hm₁ v) μ₀ hstep).trans_eq ?_
  rw [← ENNReal.ofReal_natCast T, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_div_assoc]

/-- **Global adaptive sequential Gaussian KL bound**: for scalar additive Gaussian observations
`gaussianReal (mᵢ q) (σ ^ 2)` (`σ > 0`) satisfying `|m₀ q - m₁ q| ≤ Δ` everywhere, the `T`-step
joint KL divergence is at most `ENNReal.ofReal ((T : ℝ) * Δ ^ 2 / (2 * σ ^ 2))`. -/
theorem klDiv_gaussianReal_seqObsLaw_le {Ω₀ Q : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Q] (query : (t : ℕ) → (Ω₀ × (Fin t → ℝ)) → Q)
    (hquery : ∀ t, Measurable (query t)) (m₀ m₁ : Q → ℝ) (hm₀ : Measurable m₀)
    (hm₁ : Measurable m₁) {σ : ℝ} (hσ : 0 < σ) {Δ : ℝ} (hΔ : ∀ q, |m₀ q - m₁ q| ≤ Δ)
    (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀] (T : ℕ) :
    klDiv (seqObsLaw query hquery (gaussianObsKernel m₀ hm₀ ⟨σ ^ 2, sq_nonneg σ⟩) μ₀ T)
        (seqObsLaw query hquery (gaussianObsKernel m₁ hm₁ ⟨σ ^ 2, sq_nonneg σ⟩) μ₀ T) ≤
      ENNReal.ofReal ((T : ℝ) * Δ ^ 2 / (2 * σ ^ 2)) :=
  klDiv_gaussianReal_seqObsLaw_le_of_ae query hquery m₀ m₁ hm₀ hm₁ hσ Δ μ₀
    fun _ _ ↦ ae_of_all _ fun p ↦ hΔ (query _ p)

end SequentialLaws

/-! ### 3. Information-Theoretic Noisy Binary Search Lower Bound -/

section NoisyBinarySearch

private noncomputable def halfPlusUnit (p : ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (1 / 2 + p)

private noncomputable def halfMinusUnit (p : ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (1 / 2 - p)

private noncomputable def halfUnit : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private lemma halfPlusUnit_symm (p : ℝ) :
    unitInterval.symm (halfPlusUnit p) = halfMinusUnit p := by
  ext
  rw [unitInterval.coe_symm_eq, halfPlusUnit, halfMinusUnit, Set.coe_projIcc, Set.coe_projIcc]
  rcases le_total (1 / 2 + p) 0 with h0 | h0 <;> rcases le_total (1 / 2 + p) 1 with h1 | h1 <;>
    simp [min_def, max_def] <;> split_ifs <;> linarith

private lemma halfPlusUnit_coe_of_abs_le {p : ℝ} (hp : |p| ≤ 1 / 2) :
    (halfPlusUnit p : ℝ) = 1 / 2 + p := by
  rw [abs_le] at hp
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩)

private lemma halfMinusUnit_coe_of_abs_le {p : ℝ} (hp : |p| ≤ 1 / 2) :
    (halfMinusUnit p : ℝ) = 1 / 2 - p := by
  rw [abs_le] at hp
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩)

/-- Noisy binary search comparison oracle kernel on `Fin N`: querying index `q : Fin N` when the
hidden target is `jStar : Fin N` returns `true` with probability `1 / 2 + p` when `jStar < q` and
`1 / 2 - p` when `q ≤ jStar` (clamped to `[0, 1]` outside `|p| ≤ 1 / 2`). -/
noncomputable def nbsKernel (N : ℕ) (p : ℝ) (jStar : Fin N) : Kernel (Fin N) Bool :=
  Kernel.ofFunOfCountable fun q ↦
    bernoulliMeasure true false
      (if jStar.1 < q.1 then Set.projIcc 0 1 zero_le_one (1 / 2 + p)
        else Set.projIcc 0 1 zero_le_one (1 / 2 - p))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.nbsKernel`. -/
theorem nbsKernel_def (N : ℕ) (p : ℝ) (jStar q : Fin N) :
    nbsKernel N p jStar q = bernoulliMeasure true false
      (if jStar.1 < q.1 then Set.projIcc 0 1 zero_le_one (1 / 2 + p)
        else Set.projIcc 0 1 zero_le_one (1 / 2 - p)) := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.nbsKernel` at a query `q`. -/
@[simp, grind =]
theorem nbsKernel_apply (N : ℕ) (p : ℝ) (jStar q : Fin N) :
    nbsKernel N p jStar q = bernoulliMeasure true false
      (if jStar.1 < q.1 then Set.projIcc 0 1 zero_le_one (1 / 2 + p)
        else Set.projIcc 0 1 zero_le_one (1 / 2 - p)) := by rfl

/-- `PaperLib.ProbabilityTheory.nbsKernel N p jStar` is a Markov kernel. -/
instance instIsMarkovKernelNbsKernel (N : ℕ) (p : ℝ) (jStar : Fin N) :
    IsMarkovKernel (nbsKernel N p jStar) := ⟨fun q ↦ by rw [nbsKernel_apply]; infer_instance⟩

private lemma binaryKL_halfPlus_halfMinus_le {p : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2) :
    binaryKL (halfPlusUnit p) (halfMinusUnit p) ≤ ENNReal.ofReal (8 * p ^ 2 / (1 - 2 * p)) := by
  have habs : |p| ≤ 1 / 2 := abs_le.2 ⟨by linarith, hp12.le⟩
  have hplus_coe := halfPlusUnit_coe_of_abs_le habs
  have hminus_coe := halfMinusUnit_coe_of_abs_le habs
  have hm0 : 0 < (halfMinusUnit p : ℝ) := by rw [hminus_coe]; linarith
  have hm1 : (halfMinusUnit p : ℝ) < 1 := by rw [hminus_coe]; linarith
  rw [binaryKL_of_pos_of_lt_one (halfPlusUnit p) hm0 hm1, hplus_coe, hminus_coe]
  refine ENNReal.ofReal_le_ofReal ?_
  have h12m : 0 < 1 / 2 - p := by linarith
  have h1sub : 1 - (1 / 2 + p) = 1 / 2 - p := by ring
  have h1sub' : 1 - (1 / 2 - p) = 1 / 2 + p := by ring
  rw [h1sub, h1sub',
    show (1 / 2 - p) / (1 / 2 + p) = ((1 / 2 + p) / (1 / 2 - p))⁻¹ from (inv_div _ _).symm,
    Real.log_inv, show (1 / 2 + p) * Real.log ((1 / 2 + p) / (1 / 2 - p)) +
      (1 / 2 - p) * -Real.log ((1 / 2 + p) / (1 / 2 - p)) =
      2 * p * Real.log ((1 / 2 + p) / (1 / 2 - p)) by ring]
  have hlog : Real.log ((1 / 2 + p) / (1 / 2 - p)) ≤ 4 * p / (1 - 2 * p) := by
    have hle := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 1 / 2 + p) h12m)
    have hEq : (1 / 2 + p) / (1 / 2 - p) - 1 = 4 * p / (1 - 2 * p) := by
      field_simp [h12m.ne', (show 1 - 2 * p ≠ 0 by linarith)]; ring
    linarith
  calc 2 * p * Real.log ((1 / 2 + p) / (1 / 2 - p))
      ≤ 2 * p * (4 * p / (1 - 2 * p)) := mul_le_mul_of_nonneg_left hlog (by linarith)
    _ = 8 * p ^ 2 / (1 - 2 * p) := by ring

/-- Exact `1 / (1 - 2 * p)` KL divergence bound between two NBS comparison hypotheses when
`p ∈ Set.Ioo 0 (1 / 2)`. -/
theorem klDiv_nbsKernel_le_of_mem_Ioo {N : ℕ} {p : ℝ} (hp : p ∈ Set.Ioo 0 (1 / 2))
    (jStar kStar q : Fin N) :
    klDiv (nbsKernel N p jStar q) (nbsKernel N p kStar q) ≤
      ENNReal.ofReal (8 * p ^ 2 / (1 - 2 * p)) := by
  have hbd := binaryKL_halfPlus_halfMinus_le hp.1 hp.2
  have hsymm : binaryKL (halfMinusUnit p) (halfPlusUnit p) =
      binaryKL (halfPlusUnit p) (halfMinusUnit p) := by
    rw [← halfPlusUnit_symm p, ← binaryKL_symm (halfPlusUnit p), unitInterval.symm_symm]
  simp only [nbsKernel_apply]
  change klDiv
    (bernoulliMeasure true false (if jStar.1 < q.1 then halfPlusUnit p else halfMinusUnit p))
    (bernoulliMeasure true false (if kStar.1 < q.1 then halfPlusUnit p else halfMinusUnit p)) ≤ _
  split_ifs
  · simp
  · exact (binaryKL_def (halfPlusUnit p) (halfMinusUnit p)).symm ▸ hbd
  · exact (binaryKL_def (halfMinusUnit p) (halfPlusUnit p)).symm ▸ (hsymm ▸ hbd)
  · simp

/-- Quadratic KL divergence bound
`klDiv (nbsKernel N p jStar q) (nbsKernel N p kStar q) ≤ ENNReal.ofReal (16 * p ^ 2)` for
`p ∈ Set.Ioc 0 (1 / 4)`. -/
theorem klDiv_nbsKernel_le {N : ℕ} {p : ℝ} (hp : p ∈ Set.Ioc 0 (1 / 4))
    (jStar kStar q : Fin N) :
    klDiv (nbsKernel N p jStar q) (nbsKernel N p kStar q) ≤ ENNReal.ofReal (16 * p ^ 2) := by
  refine (klDiv_nbsKernel_le_of_mem_Ioo ⟨hp.1, hp.2.trans_lt (by norm_num)⟩ jStar kStar q).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hden : (1 / 2 : ℝ) ≤ 1 - 2 * p := by linarith [hp.2]
  calc 8 * p ^ 2 / (1 - 2 * p)
      ≤ 8 * p ^ 2 / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
    _ = 16 * p ^ 2 := by ring

private lemma binaryKL_half_le_log_two (r : unitInterval) :
    binaryKL r halfUnit ≤ ENNReal.ofReal (Real.log 2) := by
  rw [binaryKL_of_pos_of_lt_one r (by norm_num [halfUnit]) (by norm_num [halfUnit])]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcoe : (halfUnit : ℝ) = 2⁻¹ := by norm_num [halfUnit]
  have h1coe : 1 - (halfUnit : ℝ) = (halfUnit : ℝ) := by norm_num [halfUnit]
  have hterm : ∀ x : ℝ, x * Real.log (x / (halfUnit : ℝ)) =
      x * Real.log 2 + x * Real.log x := fun x ↦ by
    rw [hcoe, div_inv_eq_mul]
    rcases eq_or_ne x 0 with rfl | hx <;> [simp; (rw [Real.log_mul hx (by norm_num)]; ring)]
  rw [hterm (r : ℝ), h1coe, hterm (1 - (r : ℝ))]
  have hbin : 0 ≤ Real.binEntropy (r : ℝ) := Real.binEntropy_nonneg r.2.1 r.2.2
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def] at hbin
  dsimp only at hbin
  linarith

private lemma noisyBinarySearch_lower_bound_of_klDiv_le {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {N T : ℕ} (hN : 2 ≤ N) {p δ C : ℝ} (hC : 0 < C)
    (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    (query : (t : ℕ) → (Ω₀ × (Fin t → Bool)) → Fin N) (hquery : ∀ t, Measurable (query t))
    (jHat : Ω₀ × (Fin T → Bool) → Fin N) (hjHat : Measurable jHat)
    (ν : Measure (Ω₀ × (Fin T → Bool))) [IsProbabilityMeasure ν]
    (hkl : ∀ jStar : Fin N,
      klDiv (seqObsLaw query hquery (nbsKernel N p jStar) μ₀ T) ν ≤ ENNReal.ofReal ((T : ℝ) * C))
    (hsuc : ∀ jStar : Fin N,
      1 - δ ≤ (seqObsLaw query hquery (nbsKernel N p jStar) μ₀ T).real {x | jHat x = jStar}) :
    ((1 - δ) * Real.log N - Real.log 2) / C ≤ (T : ℝ) := by
  let I : Finset (Fin N) := Finset.univ
  have hI : 2 ≤ I.card := by simpa [I] using hN
  let A : Fin N → Set (Ω₀ × (Fin T → Bool)) := fun jStar ↦ {x | jHat x = jStar}
  have hdisj : (I : Set (Fin N)).PairwiseDisjoint A := fun j _ k _ hjk ↦
    Set.disjoint_left.mpr fun x hxj hxk ↦ hjk (hxj.symm.trans hxk)
  have hmeas : ∀ j ∈ I, MeasurableSet (A j) := fun j _ ↦ hjHat (measurableSet_singleton j)
  let Q : Fin N → Measure (Ω₀ × (Fin T → Bool)) :=
    fun jStar ↦ seqObsLaw query hquery (nbsKernel N p jStar) μ₀ T
  have hQ : ∀ j ∈ I, IsProbabilityMeasure (Q j) := fun _ _ ↦ inferInstance
  have hkl_ne_top : ∀ j ∈ I, klDiv (Q j) ν ≠ ⊤ :=
    fun j _ ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hkl j)
  have hfano := InformationTheory.avg_measureReal_mul_log_sub_log_two_le_avg_klDiv
    hI hdisj hmeas hQ ν hkl_ne_top
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogN_nonneg : 0 ≤ Real.log N := (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).le
  have hcard : (I.card : ℝ) = N := by simp [I]
  have hp_ge : 1 - δ ≤ (∑ j ∈ I, (Q j).real (A j)) / N := by
    rw [← hcard, le_div_iff₀ (by simpa [I] using hNpos)]
    calc (1 - δ) * (I.card : ℝ) = ∑ _j ∈ I, (1 - δ) := by simp; ring
      _ ≤ ∑ j ∈ I, (Q j).real (A j) := Finset.sum_le_sum fun j _ ↦ hsuc j
  have hd_le : (∑ j ∈ I, (klDiv (Q j) ν).toReal) / N ≤ (T : ℝ) * C := by
    rw [← hcard, div_le_iff₀ (by simpa [I] using hNpos)]
    calc ∑ j ∈ I, (klDiv (Q j) ν).toReal
        ≤ ∑ _j ∈ I, (T : ℝ) * C := Finset.sum_le_sum fun j _ ↦ by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hkl j)
          rwa [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hC.le)] at this
      _ = (T : ℝ) * C * I.card := by simp; ring
  rw [hcard] at hfano
  have hmul : (1 - δ) * Real.log N - Real.log 2 ≤ (T : ℝ) * C := by
    linarith [mul_le_mul_of_nonneg_right hp_ge hlogN_nonneg]
  exact (div_le_iff₀ hC).mpr hmul

/-- **Mutual-information / `log 2` noisy binary search lower bound**: any `T`-query adaptive
algorithm identifying a target in `Fin N` (`N ≥ 2`) from `nbsKernel N p jStar` with uniform success
probability at least `1 - δ` satisfies `((1 - δ) * Real.log N - Real.log 2) / Real.log 2 ≤ T`
(for arbitrary `p : ℝ`, including the high-bias regime `p ∈ Set.Ioo 0 (1 / 2)`). -/
theorem noisyBinarySearch_lower_bound_log_two {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {N T : ℕ} (hN : 2 ≤ N) (p : ℝ) {δ : ℝ} (_hδ : δ ∈ Set.Ico 0 1)
    (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    (query : (t : ℕ) → (Ω₀ × (Fin t → Bool)) → Fin N) (hquery : ∀ t, Measurable (query t))
    (jHat : Ω₀ × (Fin T → Bool) → Fin N) (hjHat : Measurable jHat)
    (hsuc : ∀ jStar : Fin N,
      1 - δ ≤ (seqObsLaw query hquery (nbsKernel N p jStar) μ₀ T).real {x | jHat x = jStar}) :
    ((1 - δ) * Real.log N - Real.log 2) / Real.log 2 ≤ (T : ℝ) := by
  let K_unif : Kernel (Fin N) Bool := Kernel.const (Fin N) (bernoulliMeasure true false halfUnit)
  let ν : Measure (Ω₀ × (Fin T → Bool)) := seqObsLaw query hquery K_unif μ₀ T
  refine noisyBinarySearch_lower_bound_of_klDiv_le hN (Real.log_pos one_lt_two) μ₀ query hquery
    jHat hjHat ν (fun jStar ↦ ?_) hsuc
  have hstep : ∀ t < T,
      ∀ᵐ path ∂(seqObsLaw query hquery (nbsKernel N p jStar) μ₀ t),
        klDiv (nbsKernel N p jStar (query t path)) (K_unif (query t path)) ≤
          ENNReal.ofReal (Real.log 2) := fun _ _ ↦ ae_of_all _ fun path ↦ by
    simp only [nbsKernel_apply, K_unif, Kernel.const_apply]
    exact (binaryKL_def _ halfUnit).symm ▸ binaryKL_half_le_log_two _
  refine (klDiv_seqObsLaw_le query hquery (nbsKernel N p jStar) K_unif μ₀ hstep).trans_eq ?_
  rw [← ENNReal.ofReal_natCast T, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

/-- **Information-theoretic noisy binary search lower bound (`p ∈ (0, 1 / 4]`)**: for `N ≥ 2`,
`p ∈ Set.Ioc 0 (1 / 4)`, `δ ∈ Set.Ico 0 1`, and any `T`-query adaptive algorithm `(query, jHat)`
achieving success probability at least `1 - δ` for every target `jStar : Fin N`,
`((1 - δ) * Real.log N - Real.log 2) / (16 * p ^ 2) ≤ T`. -/
theorem noisyBinarySearch_lower_bound {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {N T : ℕ} (hN : 2 ≤ N) {p δ : ℝ} (hp : p ∈ Set.Ioc 0 (1 / 4)) (_hδ : δ ∈ Set.Ico 0 1)
    (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    (query : (t : ℕ) → (Ω₀ × (Fin t → Bool)) → Fin N) (hquery : ∀ t, Measurable (query t))
    (jHat : Ω₀ × (Fin T → Bool) → Fin N) (hjHat : Measurable jHat)
    (hsuc : ∀ jStar : Fin N,
      1 - δ ≤ (seqObsLaw query hquery (nbsKernel N p jStar) μ₀ T).real {x | jHat x = jStar}) :
    ((1 - δ) * Real.log N - Real.log 2) / (16 * p ^ 2) ≤ (T : ℝ) := by
  let j₀ : Fin N := ⟨0, by omega⟩
  let ν : Measure (Ω₀ × (Fin T → Bool)) := seqObsLaw query hquery (nbsKernel N p j₀) μ₀ T
  have hC : 0 < 16 * p ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hp.1)
  refine noisyBinarySearch_lower_bound_of_klDiv_le hN hC μ₀ query hquery jHat hjHat ν
    (fun jStar ↦ ?_) hsuc
  have hstep : ∀ t < T,
      ∀ᵐ path ∂(seqObsLaw query hquery (nbsKernel N p jStar) μ₀ t),
        klDiv (nbsKernel N p jStar (query t path)) (nbsKernel N p j₀ (query t path)) ≤
          ENNReal.ofReal (16 * p ^ 2) :=
    fun _ _ ↦ ae_of_all _ fun path ↦ klDiv_nbsKernel_le hp jStar j₀ (query _ path)
  refine (klDiv_seqObsLaw_le query hquery
    (nbsKernel N p jStar) (nbsKernel N p j₀) μ₀ hstep).trans_eq ?_
  rw [← ENNReal.ofReal_natCast T, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

/-- **Information-theoretic noisy binary search lower bound (`p ∈ (0, 1 / 2)`)**: extending the
`16 * p ^ 2` denominator across the full sub-deterministic bias range `p ∈ Set.Ioo 0 (1 / 2)` by
combining `noisyBinarySearch_lower_bound` on `(0, 1 / 4]` with
`noisyBinarySearch_lower_bound_log_two` (`Real.log 2 < 1 < 16 * p ^ 2`) on `(1 / 4, 1 / 2)`. -/
theorem noisyBinarySearch_lower_bound_of_mem_Ioo {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {N T : ℕ} (hN : 2 ≤ N) {p δ : ℝ} (hp : p ∈ Set.Ioo 0 (1 / 2)) (hδ : δ ∈ Set.Ico 0 1)
    (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    (query : (t : ℕ) → (Ω₀ × (Fin t → Bool)) → Fin N) (hquery : ∀ t, Measurable (query t))
    (jHat : Ω₀ × (Fin T → Bool) → Fin N) (hjHat : Measurable jHat)
    (hsuc : ∀ jStar : Fin N,
      1 - δ ≤ (seqObsLaw query hquery (nbsKernel N p jStar) μ₀ T).real {x | jHat x = jStar}) :
    ((1 - δ) * Real.log N - Real.log 2) / (16 * p ^ 2) ≤ (T : ℝ) := by
  rcases le_or_gt p (1 / 4) with hp14 | hp14
  · exact noisyBinarySearch_lower_bound hN ⟨hp.1, hp14⟩ hδ μ₀ query hquery jHat hjHat hsuc
  · have hlog2 := noisyBinarySearch_lower_bound_log_two hN p hδ μ₀ query hquery jHat hjHat hsuc
    have hp2_gt : 1 < 16 * p ^ 2 := by nlinarith
    have hlog_lt : Real.log 2 < 16 * p ^ 2 := Real.log_two_lt_d9.trans (by linarith)
    rcases le_or_gt ((1 - δ) * Real.log N - Real.log 2) 0 with hnum | hnum
    · exact (div_nonpos_of_nonpos_of_nonneg hnum (by positivity)).trans (Nat.cast_nonneg T)
    · refine le_trans ?_ hlog2
      exact div_le_div_of_nonneg_left hnum.le (Real.log_pos one_lt_two) hlog_lt.le

end NoisyBinarySearch

end PaperLib.ProbabilityTheory

/-! ### 4. Non-Vacuity & Sharpness Witnesses -/

section Witnesses

namespace PaperLib.Optimization

/-- Concrete `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)` simultaneously instantiating
`IsBatchSmoothOracle` (with `σ = 1`, `Ltilde = 1`) and `IsBoundedGradOracle` (with `G = 2`),
together with non-constancy, genuine noise, and sharpness failures for smaller `(σ, G)`. -/
private theorem exists_nontrivial_stochasticOracle_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (gv : EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2))
        (PZ : Measure Bool),
        g 0 ≠ g (EuclideanSpace.single 0 1) ∧
        gv 0 true ≠ gv 0 false ∧
        IsBatchSmoothOracle g 1 1 gv PZ ∧
        IsBoundedGradOracle g 2 gv PZ ∧
        ¬ IsBatchSmoothOracle g (1 / 2) 1 gv PZ ∧
        ¬ IsBoundedGradOracle g (3 / 2) gv PZ := by
  let E := EuclideanSpace ℝ (Fin 2)
  let e₀ : E := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [show e₀ = PiLp.single 2 0 (1 : ℝ) from rfl, PiLp.norm_single, norm_one]
  let g : E → E := fun x ↦ (Set.projIcc (-1 : ℝ) 1 (by norm_num) ⟪e₀, x⟫_ℝ : ℝ) • e₀
  let gv : E → Bool → E := fun x b ↦ g x + (if b then (1 : ℝ) else -1) • e₀
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let PZ : Measure Bool := bernoulliMeasure true false half
  have hg0 : g 0 = 0 := by
    change (Set.projIcc (-1 : ℝ) 1 (by norm_num) ⟪e₀, (0 : E)⟫_ℝ : ℝ) • e₀ = 0
    rw [inner_zero_right, Set.projIcc_of_mem (by norm_num) ⟨by norm_num, by norm_num⟩, zero_smul]
  have hge₀ : g e₀ = e₀ := by
    have hinn : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
    change (Set.projIcc (-1 : ℝ) 1 (by norm_num) ⟪e₀, e₀⟫_ℝ : ℝ) • e₀ = e₀
    rw [hinn, Set.projIcc_of_mem (by norm_num) ⟨by norm_num, by norm_num⟩, one_smul]
  have hg_ne : g 0 ≠ g e₀ := by
    rw [hg0, hge₀]; intro h0; have hnorm := congrArg norm h0; simp [he₀_norm] at hnorm
  have hgv_ne : gv 0 true ≠ gv 0 false := by
    intro h0
    have hsub := congrArg (fun v : E ↦ ‖v‖) (congrArg (fun v : E ↦ v - gv 0 false) h0)
    have hdiff : gv 0 true - gv 0 false = (2 : ℝ) • e₀ := by
      simp only [gv, ↓reduceIte, Bool.false_eq_true]; module
    rw [sub_self, norm_zero, hdiff, norm_smul, Real.norm_ofNat, he₀_norm, mul_one] at hsub
    norm_num at hsub
  have hPZ : IsProbabilityMeasure PZ := inferInstance
  have hmeas : ∀ x : E, Measurable (gv x) := fun _ ↦ measurable_of_countable _
  have hint : ∀ x : E, Integrable (gv x) PZ := fun _ ↦ integrable_bernoulliMeasure _ _ _ _
  have hunb : ∀ x : E, ∫ z, gv x z ∂PZ = g x := fun x ↦ by
    rw [integral_bernoulliMeasure]; simp only [half, ↓reduceIte, Bool.false_eq_true, gv]; module
  have hvar_int : ∀ x : E, Integrable (fun z ↦ ‖gv x z - g x‖ ^ 2) PZ :=
    fun _ ↦ integrable_bernoulliMeasure _ _ _ _
  have hvar_eq : ∀ x : E, ∫ z, ‖gv x z - g x‖ ^ 2 ∂PZ = 1 := fun x ↦ by
    have hnorm_sq : ∀ z : Bool, ‖gv x z - g x‖ ^ 2 = 1 := fun z ↦ by
      have hsub : gv x z - g x = (if z then (1 : ℝ) else -1) • e₀ := by simp [gv]
      rw [hsub, norm_smul, he₀_norm, mul_one]; cases z <;> norm_num
    simp_rw [hnorm_sq, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hdiff_int : ∀ x y : E, Integrable (fun z ↦ ‖gv x z - gv y z‖ ^ 2) PZ :=
    fun _ _ ↦ integrable_bernoulliMeasure _ _ _ _
  have hdiff_le : ∀ x y : E, ∫ z, ‖gv x z - gv y z‖ ^ 2 ∂PZ ≤ 1 ^ 2 * ‖x - y‖ ^ 2 := fun x y ↦ by
    have hsub_gv : ∀ z : Bool, ‖gv x z - gv y z‖ ^ 2 = ‖g x - g y‖ ^ 2 := fun z ↦ by
      rw [show gv x z - gv y z = g x - g y by simp only [gv]; module]
    have hg_lip : ‖g x - g y‖ ≤ ‖x - y‖ := by
      have hg_diff : g x - g y =
          ((Set.projIcc (-1 : ℝ) 1 (by norm_num) ⟪e₀, x⟫_ℝ : ℝ) -
            (Set.projIcc (-1 : ℝ) 1 (by norm_num) ⟪e₀, y⟫_ℝ : ℝ)) • e₀ := by simp only [g, sub_smul]
      rw [hg_diff, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
      calc |(Set.projIcc (-1 : ℝ) 1 (by norm_num) ⟪e₀, x⟫_ℝ : ℝ) -
              (Set.projIcc (-1 : ℝ) 1 (by norm_num) ⟪e₀, y⟫_ℝ : ℝ)|
          ≤ |⟪e₀, x⟫_ℝ - ⟪e₀, y⟫_ℝ| := Set.abs_projIcc_sub_projIcc (by norm_num)
        _ = |⟪e₀, x - y⟫_ℝ| := by rw [← inner_sub_right]
        _ ≤ ‖e₀‖ * ‖x - y‖ := abs_real_inner_le_norm e₀ (x - y)
        _ = ‖x - y‖ := by rw [he₀_norm, one_mul]
    simp only [hsub_gv, integral_const, probReal_univ, smul_eq_mul, one_mul, one_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hg_lip 2
  have hbdd : ∀ x z, ‖gv x z‖ ≤ 2 := fun x z ↦ by
    have hgx : ‖g x‖ ≤ 1 := by
      rw [show g x = (Set.projIcc (-1 : ℝ) 1 (by norm_num) ⟪e₀, x⟫_ℝ : ℝ) • e₀ from rfl,
        norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
      exact abs_le.2 (Set.projIcc (-1 : ℝ) 1 (by norm_num) ⟪e₀, x⟫_ℝ).2
    have hnoise : ‖(if z then (1 : ℝ) else -1) • e₀‖ = 1 := by
      rw [norm_smul, he₀_norm, mul_one]; cases z <;> norm_num
    linarith [norm_add_le (g x) ((if z then (1 : ℝ) else -1) • e₀)]
  refine ⟨inferInstance, g, gv, PZ, hg_ne, hgv_ne,
    ⟨by norm_num, by norm_num, hPZ, hmeas, fun x ↦ ⟨hint x, hunb x⟩,
      fun x ↦ ⟨hvar_int x, by rw [hvar_eq x]; norm_num⟩,
      fun x y ↦ ⟨hdiff_int x y, hdiff_le x y⟩⟩,
    ⟨by norm_num, hPZ, hmeas, fun x ↦ ⟨hint x, hunb x⟩, hbdd⟩,
    fun h ↦ by have hle := h.variance_le 0; rw [hvar_eq 0] at hle; norm_num at hle,
    fun h ↦ by
      have hle := h.norm_le e₀ true
      have heval : gv e₀ true = (2 : ℝ) • e₀ := by simp only [gv, hge₀, ↓reduceIte]; module
      rw [heval, norm_smul, Real.norm_ofNat, he₀_norm, mul_one] at hle; norm_num at hle⟩

end PaperLib.Optimization

namespace PaperLib.ProbabilityTheory

private lemma toNNReal_projIcc_eq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (unitInterval.toNNReal (Set.projIcc 0 1 zero_le_one x) : ℝ≥0∞) = ENNReal.ofReal x := by
  rw [← ENNReal.ofReal_coe_nnreal]
  change ENNReal.ofReal (Set.projIcc 0 1 zero_le_one x : ℝ) = ENNReal.ofReal x
  rw [Set.projIcc_of_mem zero_le_one hx]

private lemma toNNReal_symm_projIcc_eq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (unitInterval.toNNReal (unitInterval.symm (Set.projIcc 0 1 zero_le_one x)) : ℝ≥0∞) =
      ENNReal.ofReal (1 - x) := by
  rw [← ENNReal.ofReal_coe_nnreal]
  change ENNReal.ofReal (unitInterval.symm (Set.projIcc 0 1 zero_le_one x) : ℝ) = _
  rw [unitInterval.coe_symm_eq, Set.projIcc_of_mem zero_le_one hx]

private lemma lintegral_nbs_bool {N : ℕ} {p : ℝ} (hp : |p| ≤ 1 / 2)
    (jStar q : Fin N) (f : Bool → ℝ≥0∞) :
    ∫⁻ b, f b ∂(nbsKernel N p jStar q) =
      (if jStar.1 < q.1 then ENNReal.ofReal (1 / 2 + p) else ENNReal.ofReal (1 / 2 - p)) *
        f true +
      (if jStar.1 < q.1 then ENNReal.ofReal (1 / 2 - p) else ENNReal.ofReal (1 / 2 + p)) *
        f false := by
  rw [nbsKernel_apply, bernoulliMeasure_def, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac, ENNReal.smul_def, ENNReal.smul_def,
    smul_eq_mul, smul_eq_mul]
  rw [abs_le] at hp
  have hp1 : 1 / 2 + p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hm1 : 1 / 2 - p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  by_cases hlt : jStar.1 < q.1
  · simp only [hlt, ↓reduceIte, toNNReal_projIcc_eq hp1, toNNReal_symm_projIcc_eq hp1,
      show 1 - (1 / 2 + p) = 1 / 2 - p by ring]
  · simp only [hlt, ↓reduceIte, toNNReal_projIcc_eq hm1, toNNReal_symm_projIcc_eq hm1,
      show 1 - (1 / 2 - p) = 1 / 2 + p by ring]

/-- Joint intended-domain non-vacuity witness on `Fin 4`: a genuinely adaptive 2-query binary
search algorithm `(query, jHat)` under `p = 1 / 4` achieves success probability `9 / 16` for every
`jStar : Fin 4` (`δ = 7 / 16`), instantiating every hypothesis of `noisyBinarySearch_lower_bound`
with strictly positive bound `0 < ((1 - δ) * Real.log 4 - Real.log 2) / (16 * p ^ 2) ≤ 2`. -/
private theorem exists_fin4_noisyBinarySearch_witness :
    ∃ (query : (t : ℕ) → (Unit × (Fin t → Bool)) → Fin 4)
      (hquery : ∀ t, Measurable (query t)) (jHat : Unit × (Fin 2 → Bool) → Fin 4),
      Measurable jHat ∧ query 1 ((), fun _ ↦ true) ≠ query 1 ((), fun _ ↦ false) ∧
      (∀ jStar : Fin 4, 1 - (7 / 16 : ℝ) ≤
        (seqObsLaw query hquery (nbsKernel 4 (1 / 4) jStar) (Measure.dirac ()) 2).real
          {x | jHat x = jStar}) ∧
      0 < ((1 - (7 / 16 : ℝ)) * Real.log (4 : ℕ) - Real.log 2) / (16 * (1 / 4 : ℝ) ^ 2) ∧
      ((1 - (7 / 16 : ℝ)) * Real.log (4 : ℕ) - Real.log 2) / (16 * (1 / 4 : ℝ) ^ 2) ≤ 2 := by
  let query : (t : ℕ) → (Unit × (Fin t → Bool)) → Fin 4 := fun t x ↦
    match t, x with | 0, _ => 2 | 1, (_, obs) => if obs 0 then 1 else 3 | _ + 2, _ => 0
  have hquery : ∀ t, Measurable (query t) := fun t ↦ by
    rcases t with _ | _ | t <;> [exact measurable_const; exact measurable_of_finite _;
      exact measurable_const]
  let jHat : Unit × (Fin 2 → Bool) → Fin 4 := fun (_, obs) ↦
    if obs 0 then (if obs 1 then 0 else 1) else (if obs 1 then 2 else 3)
  have hjHat : Measurable jHat := measurable_of_finite _
  have hadapt : query 1 ((), fun _ ↦ true) ≠ query 1 ((), fun _ ↦ false) := by decide
  have hsuc : ∀ jStar : Fin 4, 1 - (7 / 16 : ℝ) ≤
      (seqObsLaw query hquery (nbsKernel 4 (1 / 4) jStar) (Measure.dirac ()) 2).real
        {x | jHat x = jStar} := fun jStar ↦ by
    let A : Set (Unit × (Fin 2 → Bool)) := {x | jHat x = jStar}
    have hA : MeasurableSet A := hjHat (measurableSet_singleton jStar)
    let f2 : (Unit × (Fin 2 → Bool)) → ℝ≥0∞ := A.indicator 1
    have hsnoc_eval : ∀ b₀ b₁ : Bool,
        (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → Bool) b₀ : Fin 1 → Bool) b₁ :
          Fin 2 → Bool) 0 = b₀ ∧
        (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → Bool) b₀ : Fin 1 → Bool) b₁ :
          Fin 2 → Bool) 1 = b₁ := fun b₀ b₁ ↦ by cases b₀ <;> cases b₁ <;> decide
    have hjHat_eval : ∀ b₀ b₁ : Bool,
        jHat ((), Fin.snoc (Fin.snoc Fin.elim0 b₀) b₁) =
          if b₀ then (if b₁ then 0 else 1) else (if b₁ then 2 else 3) := fun b₀ b₁ ↦ by
      simp only [jHat, (hsnoc_eval b₀ b₁).1, (hsnoc_eval b₀ b₁).2]
    have hP2_eq : seqObsLaw query hquery (nbsKernel 4 (1 / 4) jStar) (Measure.dirac ()) 2 A =
        ENNReal.ofReal (3 / 4) * ENNReal.ofReal (3 / 4) := by
      have hP2 : seqObsLaw query hquery (nbsKernel 4 (1 / 4) jStar) (Measure.dirac ()) 2 A =
          ∫⁻ x, f2 x ∂(seqObsLaw query hquery (nbsKernel 4 (1 / 4) jStar) (Measure.dirac ()) 2) :=
        (lintegral_indicator_one hA).symm
      rw [hP2, seqObsLaw_succ,
        lintegral_map (measurable_one.indicator hA) (seqHistEquiv Unit Bool 1).measurable,
        Measure.lintegral_compProd (f := fun p ↦ f2 (seqHistEquiv Unit Bool 1 p))
          ((measurable_one.indicator hA).comp (seqHistEquiv Unit Bool 1).measurable),
        seqObsLaw_succ,
        lintegral_map (measurable_of_finite _) (seqHistEquiv Unit Bool 0).measurable,
        Measure.lintegral_compProd (f := fun p ↦ ∫⁻ b₁,
          f2 (seqHistEquiv Unit Bool 1 (seqHistEquiv Unit Bool 0 p, b₁)) ∂
            ((nbsKernel 4 (1 / 4) jStar).comap (query 1) (hquery 1) (seqHistEquiv Unit Bool 0 p)))
          (measurable_of_finite _),
        seqObsLaw_zero, Measure.dirac_prod_dirac, lintegral_dirac]
      simp only [Kernel.comap_apply, seqHistEquiv_apply]
      rw [lintegral_nbs_bool (by norm_num : |(1 / 4 : ℝ)| ≤ 1 / 2)]
      simp only [lintegral_nbs_bool (by norm_num : |(1 / 4 : ℝ)| ≤ 1 / 2),
        f2, A, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hjHat_eval]
      have hq0 : (query 0 ((), Fin.elim0)).1 = 2 := rfl
      have hq1_t : (query 1 ((), Fin.snoc Fin.elim0 true)).1 = 1 := rfl
      have hq1_f : (query 1 ((), Fin.snoc Fin.elim0 false)).1 = 3 := rfl
      rw [hq0, hq1_t, hq1_f, show (1 / 2 + 1 / 4 : ℝ) = 3 / 4 by norm_num,
        show (1 / 2 - 1 / 4 : ℝ) = 1 / 4 by norm_num]
      fin_cases jStar <;> simp [Fin.ext_iff]
    rw [measureReal_def, hP2_eq, ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hlog4 : Real.log (4 : ℕ) = 2 * Real.log 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
  have hpos : 0 < ((1 - (7 / 16 : ℝ)) * Real.log (4 : ℕ) - Real.log 2) /
      (16 * (1 / 4 : ℝ) ^ 2) := by
    rw [hlog4]; have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two; nlinarith
  exact ⟨query, hquery, jHat, hjHat, hadapt, hsuc, hpos,
    noisyBinarySearch_lower_bound (by norm_num : 2 ≤ 4) (p := 1 / 4) (δ := 7 / 16)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (Measure.dirac ())
      query hquery jHat hjHat hsuc⟩

/-- Concrete `Fin 4` sharpness & impossibility witness: for `N = 4`, `p = 1 / 8`, and `δ = 1 / 4`,
the lower bound exceeds `1` (`1 < ((1 - δ) * Real.log 4 - Real.log 2) / (16 * p ^ 2)`), so no
`1`-query adaptive algorithm can achieve success probability `≥ 3 / 4` across all `4` targets. -/
private theorem exists_fin4_noisyBinarySearch_impossibility_witness :
    (1 : ℝ) < ((1 - (1 / 4 : ℝ)) * Real.log (4 : ℕ) - Real.log 2) / (16 * (1 / 8 : ℝ) ^ 2) ∧
    ∀ {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
      (query : (t : ℕ) → (Ω₀ × (Fin t → Bool)) → Fin 4) (hquery : ∀ t, Measurable (query t))
      (jHat : Ω₀ × (Fin 1 → Bool) → Fin 4), Measurable jHat →
      ¬ (∀ jStar : Fin 4, 1 - (1 / 4 : ℝ) ≤
        (seqObsLaw query hquery (nbsKernel 4 (1 / 8) jStar) μ₀ 1).real {x | jHat x = jStar}) := by
  have hlog4 : Real.log (4 : ℕ) = 2 * Real.log 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
  have heq : ((1 - (1 / 4 : ℝ)) * Real.log (4 : ℕ) - Real.log 2) / (16 * (1 / 8 : ℝ) ^ 2) =
      2 * Real.log 2 := by rw [hlog4]; ring
  have hgt1 : (1 : ℝ) < 2 * Real.log 2 := by
    have hlog := Real.log_lt_log (Real.exp_pos 1)
      (Real.exp_one_lt_d9.trans (by norm_num : _ < (4 : ℝ)))
    rwa [Real.log_exp, show (4 : ℝ) = (4 : ℕ) by norm_num, hlog4] at hlog
  refine ⟨heq ▸ hgt1, fun μ₀ _ query hquery jHat hjHat hsuc ↦ ?_⟩
  have hlb := noisyBinarySearch_lower_bound (by norm_num : 2 ≤ 4)
    (p := 1 / 8) (δ := 1 / 4) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    μ₀ query hquery jHat hjHat hsuc
  rw [heq, Nat.cast_one] at hlb
  linarith

end PaperLib.ProbabilityTheory

end Witnesses
