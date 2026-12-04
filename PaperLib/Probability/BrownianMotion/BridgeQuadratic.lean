module

public import PaperLib.Probability.BrownianMotion.BridgeSupremum
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Probability.Independence.Map

/-!
# Weighted Quadratic and Linear Functionals of the Brownian Bridge

This module establishes the distributional regularity of weighted quadratic, drift-perturbed
quadratic, and linear integral functionals of the standard Brownian bridge on `C(unitInterval, ℝ)`
under `ProbabilityTheory.stdBrownianBridgeMeasure`, together with `HasLaw` transfers:

1. **Midpoint orthogonal decomposition (`PaperLib.ProbabilityTheory.bridgeMidpointTent`,
   `PaperLib.ProbabilityTheory.bridgeMidpointEval`,
   `PaperLib.ProbabilityTheory.bridgeMidpointResidual`)**:
   `τ(u) = min (2 * u) (2 * (1 - u))` decomposes `γ = bridgeMidpointResidual γ +
   bridgeMidpointEval γ • τ`. Under `stdBrownianBridgeMeasure`, `bridgeMidpointEval` follows
   `gaussianReal 0 (1 / 4)`, `bridgeMidpointResidual` is a centered Gaussian process vanishing
   almost surely at `0`, `1 / 2`, `1` with zero cross-covariance against `bridgeMidpointEval`, and
   `bridgeMidpointResidual` is independent of `bridgeMidpointEval`.
2. **Shifted weighted quadratic functionals, atomlessness, and null CDF strict monotonicity
   (`PaperLib.ProbabilityTheory.evalBridgeReal`, `PaperLib.ProbabilityTheory.shiftedBridgeQuad`,
   `PaperLib.ProbabilityTheory.bridgeQuad`, `PaperLib.ProbabilityTheory.bridgeDriftQuad`)**:
   for `μ_w : Measure ℝ` with `[IsFiniteMeasure (μ_w.restrict (Set.Ioo 0 1))]` and
   `μ_w (Set.Ioo 0 1) ≠ 0`, and `MemLp v 2 (μ_w.restrict (Set.Ioo 0 1))`, `shiftedBridgeQuad μ_w v`,
   `bridgeQuad μ_w`, and `bridgeDriftQuad μ_w w c` push `stdBrownianBridgeMeasure` forward to
   atomless real laws (`NullSingletonClass`) with continuous CDFs. The null law `ν₀` of
   `bridgeQuad μ_w` satisfies `cdf ν₀ t = 0` for `t ≤ 0`, `0 < cdf ν₀ t < 1` for `t > 0`, and
   `StrictMonoOn (cdf ν₀) (Set.Ici 0)`, yielding a unique positive `(1 - α)`-quantile for
   `α ∈ (0, 1)`.
3. **Banach-space Gaussianity and linear bridge functionals
   (`PaperLib.ProbabilityTheory.isGaussian_stdBrownianBridgeMeasure`,
   `PaperLib.ProbabilityTheory.bridgeLinear`, `PaperLib.ProbabilityTheory.bridgeLinearVar`)**:
   Bernstein polynomial approximation shows `IsGaussian` for `stdBrownianBridgeMeasure` on
   `C(unitInterval, ℝ)`. For `IntegrableOn ψ (Set.Ioo 0 1) μ_w`, `bridgeLinear μ_w ψ` is continuous,
   centered, has variance `bridgeLinearVar μ_w ψ ≥ 0`, and follows
   `gaussianReal 0 ⟨bridgeLinearVar μ_w ψ, _⟩`.

## Main declarations

* `PaperLib.ProbabilityTheory.bridgeMidpointTent`, `PaperLib.ProbabilityTheory.bridgeMidpointEval`,
  `PaperLib.ProbabilityTheory.bridgeMidpointResidual`,
  `PaperLib.ProbabilityTheory.eq_bridgeMidpointResidual_add`,
  `PaperLib.ProbabilityTheory.ae_bridgeMidpointResidual_endpoints`,
  `PaperLib.ProbabilityTheory.hasLaw_bridgeMidpointEval`,
  `PaperLib.ProbabilityTheory.isGaussianProcess_bridgeMidpointResidual`,
  `PaperLib.ProbabilityTheory.covariance_bridgeMidpointResidual_eval_eq_zero`,
  `PaperLib.ProbabilityTheory.indepFun_bridgeMidpointResidual_bridgeMidpointEval`.
* `PaperLib.ProbabilityTheory.evalBridgeReal`, `PaperLib.ProbabilityTheory.shiftedBridgeQuad`,
  `PaperLib.ProbabilityTheory.bridgeQuad`, `PaperLib.ProbabilityTheory.bridgeDriftQuad`,
  `PaperLib.ProbabilityTheory.continuous_shiftedBridgeQuad`,
  `PaperLib.ProbabilityTheory.continuous_bridgeQuad`,
  `PaperLib.ProbabilityTheory.continuous_bridgeDriftQuad`,
  `PaperLib.ProbabilityTheory.bridgeDriftQuad_add_sq_eq_shiftedBridgeQuad`,
  `PaperLib.ProbabilityTheory.setIntegral_bridgeMidpointTent_sq_pos`,
  `PaperLib.ProbabilityTheory.nullSingletonClass_map_shiftedBridgeQuad`,
  `PaperLib.ProbabilityTheory.continuous_cdf_map_shiftedBridgeQuad`,
  `PaperLib.ProbabilityTheory.nullSingletonClass_map_bridgeQuad`,
  `PaperLib.ProbabilityTheory.continuous_cdf_map_bridgeQuad`,
  `PaperLib.ProbabilityTheory.nullSingletonClass_map_bridgeDriftQuad`,
  `PaperLib.ProbabilityTheory.continuous_cdf_map_bridgeDriftQuad`,
  `PaperLib.ProbabilityTheory.cdf_map_bridgeQuad_of_nonpos`,
  `PaperLib.ProbabilityTheory.cdf_map_bridgeQuad_pos`,
  `PaperLib.ProbabilityTheory.cdf_map_bridgeQuad_lt_one`,
  `PaperLib.ProbabilityTheory.strictMonoOn_cdf_map_bridgeQuad`,
  `PaperLib.ProbabilityTheory.cdf_map_bridgeQuad_quantile`.
* `PaperLib.ProbabilityTheory.isGaussian_stdBrownianBridgeMeasure`,
  `PaperLib.ProbabilityTheory.bridgeLinear`, `PaperLib.ProbabilityTheory.bridgeLinearVar`,
  `PaperLib.ProbabilityTheory.continuous_bridgeLinear`,
  `PaperLib.ProbabilityTheory.integral_bridgeLinear_eq_zero`,
  `PaperLib.ProbabilityTheory.variance_bridgeLinear_eq`,
  `PaperLib.ProbabilityTheory.bridgeLinearVar_nonneg`,
  `PaperLib.ProbabilityTheory.hasLaw_bridgeLinear`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

private lemma isProb_map {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf).mpr inferInstance

private abbrev vQuarter : ℝ≥0 := ⟨1 / 4, by norm_num⟩

private lemma vQuarter_ne_zero : vQuarter ≠ 0 := fun h ↦ by
  have hc : (1 / 4 : ℝ) = 0 := congrArg Subtype.val h; norm_num at hc

/-! ### 1. Midpoint Orthogonal Decomposition of the Brownian Bridge -/

section MidpointDecomposition

/-- **Midpoint tent function** on `unitInterval`: `u ↦ min (2 * u) (2 * (1 - u))`. -/
def bridgeMidpointTent : C(unitInterval, ℝ) :=
  ⟨fun u ↦ min (2 * (u : ℝ)) (2 * (1 - (u : ℝ))),
    (continuous_const.mul continuous_subtype_val).min
      (continuous_const.mul (continuous_const.sub continuous_subtype_val))⟩

/-- Definitional unfolding of `bridgeMidpointTent`. -/
theorem bridgeMidpointTent_def :
    bridgeMidpointTent =
      ⟨fun u ↦ min (2 * (u : ℝ)) (2 * (1 - (u : ℝ))),
        (continuous_const.mul continuous_subtype_val).min
          (continuous_const.mul (continuous_const.sub continuous_subtype_val))⟩ := by rfl

@[simp, grind =] theorem bridgeMidpointTent_apply (u : unitInterval) :
    bridgeMidpointTent u = min (2 * (u : ℝ)) (2 * (1 - (u : ℝ))) := by rfl

/-- The midpoint tent vanishes at `0`. -/
@[grind =] theorem bridgeMidpointTent_zero : bridgeMidpointTent 0 = 0 := by simp

/-- The midpoint tent vanishes at `1`. -/
@[grind =] theorem bridgeMidpointTent_one : bridgeMidpointTent 1 = 0 := by simp

/-- The midpoint tent attains `1` at `1 / 2`. -/
@[grind =] theorem bridgeMidpointTent_half :
    bridgeMidpointTent ⟨1 / 2, by norm_num⟩ = 1 := by rw [bridgeMidpointTent_apply]; norm_num

/-- Nonnegativity of `bridgeMidpointTent` on `unitInterval`. -/
theorem bridgeMidpointTent_nonneg (u : unitInterval) : 0 ≤ bridgeMidpointTent u :=
  le_min (by linarith [u.2.1]) (by linarith [u.2.2])

/-- Unit upper bound `bridgeMidpointTent u ≤ 1` on `unitInterval`. -/
theorem bridgeMidpointTent_le_one (u : unitInterval) : bridgeMidpointTent u ≤ 1 := by
  rw [bridgeMidpointTent_apply]
  rcases le_total (u : ℝ) (1 / 2) with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

/-- Every value of `bridgeMidpointTent` lies in `Set.Icc (0 : ℝ) 1`. -/
theorem bridgeMidpointTent_mem_Icc (u : unitInterval) :
    bridgeMidpointTent u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨bridgeMidpointTent_nonneg u, bridgeMidpointTent_le_one u⟩

/-- Strict positivity of `bridgeMidpointTent u` on `(0, 1)`. -/
theorem bridgeMidpointTent_pos {u : unitInterval} (hu : (u : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    0 < bridgeMidpointTent u := by
  rw [bridgeMidpointTent_apply]; exact lt_min (by linarith [hu.1]) (by linarith [hu.2])

/-- The uniform norm of `bridgeMidpointTent` on `unitInterval` equals `1`. -/
@[simp] theorem norm_bridgeMidpointTent : ‖bridgeMidpointTent‖ = 1 := by
  refine le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr fun u ↦ ?_) ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (bridgeMidpointTent_nonneg u)]
    exact bridgeMidpointTent_le_one u
  · have h := bridgeMidpointTent.norm_coe_le_norm ⟨1 / 2, by norm_num⟩
    rw [Real.norm_eq_abs, bridgeMidpointTent_half, abs_one] at h; exact h

/-- **Midpoint coordinate evaluation** `γ ↦ γ (1 / 2)` on `C(unitInterval, ℝ)`. -/
def bridgeMidpointEval (γ : C(unitInterval, ℝ)) : ℝ := γ ⟨1 / 2, by norm_num⟩

/-- Definitional unfolding of `bridgeMidpointEval`. -/
theorem bridgeMidpointEval_def (γ : C(unitInterval, ℝ)) :
    bridgeMidpointEval γ = γ ⟨1 / 2, by norm_num⟩ := by rfl

@[simp, grind =] theorem bridgeMidpointEval_zero : bridgeMidpointEval 0 = 0 := by rfl

@[simp, grind =] theorem bridgeMidpointEval_add (γ₁ γ₂ : C(unitInterval, ℝ)) :
    bridgeMidpointEval (γ₁ + γ₂) = bridgeMidpointEval γ₁ + bridgeMidpointEval γ₂ := by rfl

@[simp, grind =] theorem bridgeMidpointEval_smul (c : ℝ) (γ : C(unitInterval, ℝ)) :
    bridgeMidpointEval (c • γ) = c * bridgeMidpointEval γ := by rfl

/-- `bridgeMidpointEval` is continuous on `C(unitInterval, ℝ)`. -/
@[fun_prop] theorem continuous_bridgeMidpointEval : Continuous bridgeMidpointEval :=
  continuous_eval_const (⟨1 / 2, by norm_num⟩ : unitInterval)

/-- `bridgeMidpointEval` is Borel-measurable on `C(unitInterval, ℝ)`. -/
@[fun_prop] theorem measurable_bridgeMidpointEval : Measurable bridgeMidpointEval :=
  continuous_bridgeMidpointEval.measurable

/-- **Midpoint residual path** `γ - bridgeMidpointEval γ • bridgeMidpointTent` in
`C(unitInterval, ℝ)`. -/
def bridgeMidpointResidual (γ : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  γ - bridgeMidpointEval γ • bridgeMidpointTent

/-- Definitional unfolding of `bridgeMidpointResidual`. -/
theorem bridgeMidpointResidual_def (γ : C(unitInterval, ℝ)) :
    bridgeMidpointResidual γ = γ - bridgeMidpointEval γ • bridgeMidpointTent := by rfl

@[simp, grind =] theorem bridgeMidpointResidual_apply (γ : C(unitInterval, ℝ)) (u : unitInterval) :
    bridgeMidpointResidual γ u = γ u - bridgeMidpointEval γ * bridgeMidpointTent u := by rfl

/-- Pathwise midpoint decomposition `γ = bridgeMidpointResidual γ + bridgeMidpointEval γ • τ`. -/
theorem eq_bridgeMidpointResidual_add (γ : C(unitInterval, ℝ)) :
    γ = bridgeMidpointResidual γ + bridgeMidpointEval γ • bridgeMidpointTent := by
  rw [bridgeMidpointResidual_def, sub_add_cancel]

/-- At `0`, `bridgeMidpointResidual γ 0 = γ 0`. -/
theorem bridgeMidpointResidual_zero_apply (γ : C(unitInterval, ℝ)) :
    bridgeMidpointResidual γ 0 = γ 0 := by simp

/-- At `1`, `bridgeMidpointResidual γ 1 = γ 1`. -/
theorem bridgeMidpointResidual_one_apply (γ : C(unitInterval, ℝ)) :
    bridgeMidpointResidual γ 1 = γ 1 := by simp

/-- At the midpoint `1 / 2`, `bridgeMidpointResidual γ` vanishes identically. -/
theorem bridgeMidpointResidual_half_apply (γ : C(unitInterval, ℝ)) :
    bridgeMidpointResidual γ ⟨1 / 2, by norm_num⟩ = 0 := by
  rw [bridgeMidpointResidual_apply, bridgeMidpointEval_def, bridgeMidpointTent_half, mul_one,
    sub_self]

/-- `bridgeMidpointResidual` is continuous on `C(unitInterval, ℝ)`. -/
@[fun_prop] theorem continuous_bridgeMidpointResidual : Continuous bridgeMidpointResidual :=
  continuous_id.sub (continuous_bridgeMidpointEval.smul continuous_const)

/-- `bridgeMidpointResidual` is Borel-measurable on `C(unitInterval, ℝ)`. -/
@[fun_prop] theorem measurable_bridgeMidpointResidual : Measurable bridgeMidpointResidual :=
  continuous_bridgeMidpointResidual.measurable

private lemma ae_eval_endpoint_zero {t : unitInterval} (ht : (t : ℝ) * (1 - (t : ℝ)) = 0) :
    ∀ᵐ γ ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)), γ t = 0 := by
  have hlaw := hasLaw_eval_stdBrownianBridgeMeasure t
  have hzero : gaussianReal 0 ⟨(t : ℝ) * (1 - (t : ℝ)),
      mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2)⟩ = gaussianReal 0 0 := by congr 1; ext; exact ht
  rw [hzero, gaussianReal_zero_var] at hlaw; exact hlaw.ae_eq_of_dirac

/-- Almost surely under `stdBrownianBridgeMeasure`, `bridgeMidpointResidual γ` vanishes at `0`,
`1 / 2`, and `1`. -/
theorem ae_bridgeMidpointResidual_endpoints :
    ∀ᵐ γ ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
      bridgeMidpointResidual γ 0 = 0 ∧
        bridgeMidpointResidual γ ⟨1 / 2, by norm_num⟩ = 0 ∧
        bridgeMidpointResidual γ 1 = 0 := by
  filter_upwards [ae_eval_endpoint_zero (t := 0) (by simp),
    ae_eval_endpoint_zero (t := 1) (by simp)] with γ h0 h1
  exact ⟨by simp [h0], bridgeMidpointResidual_half_apply γ, by simp [h1]⟩

/-- Under `stdBrownianBridgeMeasure`, `bridgeMidpointEval` has law `gaussianReal 0 (1 / 4)`. -/
theorem hasLaw_bridgeMidpointEval :
    HasLaw bridgeMidpointEval (gaussianReal 0 ⟨1 / 4, by norm_num⟩) stdBrownianBridgeMeasure := by
  let thalf : unitInterval := ⟨1 / 2, by norm_num⟩
  have heq : gaussianReal 0 ⟨(thalf : ℝ) * (1 - (thalf : ℝ)),
      mul_nonneg thalf.2.1 (sub_nonneg.mpr thalf.2.2)⟩ = gaussianReal 0 ⟨1 / 4, by norm_num⟩ := by
    congr 1; ext; dsimp [thalf]; norm_num
  exact heq ▸ hasLaw_eval_stdBrownianBridgeMeasure thalf

/-- `bridgeMidpointEval` has zero expectation under `stdBrownianBridgeMeasure`. -/
theorem integral_bridgeMidpointEval_eq_zero :
    ∫ γ, bridgeMidpointEval γ ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) = 0 :=
  integral_eval_stdBrownianBridgeMeasure ⟨1 / 2, by norm_num⟩

private lemma isGaussianProcess_joint_midpoint :
    IsGaussianProcess
      (Sum.elim (fun (u : unitInterval) γ ↦ bridgeMidpointResidual γ u)
        (fun (_ : Unit) γ ↦ bridgeMidpointEval γ))
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) := by
  classical
  let thalf : unitInterval := ⟨1 / 2, by norm_num⟩
  refine isGaussianProcess_eval_stdBrownianBridgeMeasure.of_isGaussianProcess ?_
  rintro (u | _)
  · exact ⟨{u, thalf},
      ContinuousLinearMap.proj (R := ℝ) ⟨u, by simp⟩ -
        bridgeMidpointTent u • ContinuousLinearMap.proj (R := ℝ) ⟨thalf, by simp⟩,
      fun γ ↦ by simp [bridgeMidpointEval_def, thalf, mul_comm]⟩
  · exact ⟨{thalf}, ContinuousLinearMap.proj (R := ℝ) ⟨thalf, by simp⟩,
      fun γ ↦ by simp [bridgeMidpointEval_def, thalf]⟩

/-- Coordinate evaluations of `bridgeMidpointResidual` form a Gaussian process under
`stdBrownianBridgeMeasure`. -/
theorem isGaussianProcess_bridgeMidpointResidual :
    IsGaussianProcess (fun (u : unitInterval) γ ↦ bridgeMidpointResidual γ u)
      stdBrownianBridgeMeasure :=
  isGaussianProcess_joint_midpoint.comp_right Sum.inl

/-- Every coordinate evaluation of `bridgeMidpointResidual` has zero expectation under
`stdBrownianBridgeMeasure`. -/
theorem integral_bridgeMidpointResidual_eval_eq_zero (u : unitInterval) :
    ∫ γ, bridgeMidpointResidual γ u ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) =
      0 := by
  let P₀ : Measure C(unitInterval, ℝ) := stdBrownianBridgeMeasure
  have hu := (isGaussianProcess_eval_stdBrownianBridgeMeasure.hasGaussianLaw_eval u).integrable
  have hhalf : Integrable bridgeMidpointEval P₀ :=
    (isGaussianProcess_eval_stdBrownianBridgeMeasure.hasGaussianLaw_eval
      ⟨1 / 2, by norm_num⟩).integrable
  simp only [bridgeMidpointResidual_apply]
  rw [integral_sub hu (hhalf.mul_const (bridgeMidpointTent u)), integral_mul_const,
    integral_eval_stdBrownianBridgeMeasure, integral_bridgeMidpointEval_eq_zero, zero_mul, sub_zero]

/-- **Midpoint covariance orthogonality**: for every `u : unitInterval`,
`bridgeMidpointResidual · u` and `bridgeMidpointEval` have zero covariance under
`stdBrownianBridgeMeasure`. -/
theorem covariance_bridgeMidpointResidual_eval_eq_zero (u : unitInterval) :
    cov[fun γ ↦ bridgeMidpointResidual γ u, bridgeMidpointEval;
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))] = 0 := by
  let P₀ : Measure C(unitInterval, ℝ) := stdBrownianBridgeMeasure
  let thalf : unitInterval := ⟨1 / 2, by norm_num⟩
  have hL2 (t : unitInterval) : MemLp (fun γ : C(unitInterval, ℝ) ↦ γ t) 2 P₀ :=
    (isGaussianProcess_eval_stdBrownianBridgeMeasure.hasGaussianLaw_eval t).memLp_two
  have heq : (fun γ ↦ bridgeMidpointResidual γ u) =
      fun γ ↦ γ u - bridgeMidpointTent u * γ thalf := by
    ext γ; simp [bridgeMidpointEval_def, thalf, mul_comm]
  rw [heq, show bridgeMidpointEval = fun γ : C(unitInterval, ℝ) ↦ γ thalf by rfl,
    covariance_fun_sub_left (hL2 u) ((hL2 thalf).const_mul _) (hL2 thalf),
    covariance_const_mul_left, covariance_eval_stdBrownianBridgeMeasure u thalf,
    covariance_eval_stdBrownianBridgeMeasure thalf thalf, bridgeMidpointTent_apply]
  change min (u : ℝ) (1 / 2) - (u : ℝ) * (1 / 2) -
      min (2 * (u : ℝ)) (2 * (1 - (u : ℝ))) * (min (1 / 2 : ℝ) (1 / 2) - (1 / 2) * (1 / 2)) = 0
  rcases le_total (u : ℝ) (1 / 2) with h | h
  · rw [min_eq_left h, min_eq_left (by linarith : 2 * (u : ℝ) ≤ 2 * (1 - (u : ℝ))), min_self]
    ring
  · rw [min_eq_right h, min_eq_right (by linarith : 2 * (1 - (u : ℝ)) ≤ 2 * (u : ℝ)), min_self]
    ring

/-- Second-moment orthogonality `𝔼[Y_u * ξ] = 0` for every `u : unitInterval`. -/
theorem integral_bridgeMidpointResidual_mul_bridgeMidpointEval_eq_zero (u : unitInterval) :
    ∫ γ, bridgeMidpointResidual γ u * bridgeMidpointEval γ
      ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) = 0 := by
  let P₀ : Measure C(unitInterval, ℝ) := stdBrownianBridgeMeasure
  have hY : MemLp (fun γ ↦ bridgeMidpointResidual γ u) 2 P₀ :=
    (isGaussianProcess_bridgeMidpointResidual.hasGaussianLaw_eval u).memLp_two
  have hZ : MemLp bridgeMidpointEval 2 P₀ :=
    (isGaussianProcess_eval_stdBrownianBridgeMeasure.hasGaussianLaw_eval
      ⟨1 / 2, by norm_num⟩).memLp_two
  have hcov := covariance_eq_sub hY hZ
  rw [covariance_bridgeMidpointResidual_eval_eq_zero u,
    integral_bridgeMidpointResidual_eval_eq_zero u, integral_bridgeMidpointEval_eq_zero,
    zero_mul, sub_zero] at hcov
  exact hcov.symm

/-- **Midpoint orthogonal decomposition independence**: `bridgeMidpointResidual` and
`bridgeMidpointEval` are stochastically independent under `stdBrownianBridgeMeasure`. -/
theorem indepFun_bridgeMidpointResidual_bridgeMidpointEval :
    IndepFun bridgeMidpointResidual bridgeMidpointEval
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) := by
  have hind_pi := isGaussianProcess_joint_midpoint.indepFun_of_covariance_eq_zero
    (fun u ↦ ((ContinuousMap.measurable_eval u).comp
      measurable_bridgeMidpointResidual).aemeasurable)
    (fun _ ↦ measurable_bridgeMidpointEval.aemeasurable)
    (fun u _ ↦ covariance_bridgeMidpointResidual_eval_eq_zero u)
  have hcomap_left : MeasurableSpace.comap bridgeMidpointResidual inferInstance ≤
      MeasurableSpace.comap (fun γ (u : unitInterval) ↦ bridgeMidpointResidual γ u)
        inferInstance := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup, iSup_le_iff]
    intro u; rw [MeasurableSpace.comap_comp]
    have heq : ((fun f : C(unitInterval, ℝ) ↦ f u) ∘ bridgeMidpointResidual) =
        (fun g : unitInterval → ℝ ↦ g u) ∘
          fun γ (v : unitInterval) ↦ bridgeMidpointResidual γ v := rfl
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply u).comap_le
  have hcomap_right : MeasurableSpace.comap bridgeMidpointEval inferInstance ≤
      MeasurableSpace.comap (fun γ (_ : Unit) ↦ bridgeMidpointEval γ) inferInstance := by
    have heq : bridgeMidpointEval =
        (fun g : Unit → ℝ ↦ g ()) ∘ fun γ (_ : Unit) ↦ bridgeMidpointEval γ := rfl
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply ()).comap_le
  rw [IndepFun_iff_Indep] at hind_pi ⊢
  exact indep_of_indep_of_le hind_pi hcomap_left hcomap_right

section MidpointTransfers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Ω → C(unitInterval, ℝ)}

/-- Transfer of `hasLaw_bridgeMidpointEval` to any `B` with law `stdBrownianBridgeMeasure`. -/
theorem HasLaw.hasLaw_bridgeMidpointEval (hB : HasLaw B stdBrownianBridgeMeasure P) :
    HasLaw (fun ω ↦ bridgeMidpointEval (B ω)) (gaussianReal 0 ⟨1 / 4, by norm_num⟩) P :=
  PaperLib.ProbabilityTheory.hasLaw_bridgeMidpointEval.fun_comp hB

/-- Transfer of `ae_bridgeMidpointResidual_endpoints` to any `B` with law
`stdBrownianBridgeMeasure`. -/
theorem HasLaw.ae_bridgeMidpointResidual_endpoints (hB : HasLaw B stdBrownianBridgeMeasure P) :
    ∀ᵐ ω ∂P,
      bridgeMidpointResidual (B ω) 0 = 0 ∧
        bridgeMidpointResidual (B ω) ⟨1 / 2, by norm_num⟩ = 0 ∧
        bridgeMidpointResidual (B ω) 1 = 0 := by
  have h0 : ∀ᵐ ω ∂P, B ω 0 = 0 :=
    (hB.ae_iff (measurableSet_setOfPred.mp
      (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const))).mpr
      (ae_eval_endpoint_zero (by simp))
  have h1 : ∀ᵐ ω ∂P, B ω 1 = 0 :=
    (hB.ae_iff (measurableSet_setOfPred.mp
      (measurableSet_eq_fun (ContinuousMap.measurable_eval 1) measurable_const))).mpr
      (ae_eval_endpoint_zero (by simp))
  filter_upwards [h0, h1] with ω hω0 hω1
  exact ⟨by simp [hω0], bridgeMidpointResidual_half_apply (B ω), by simp [hω1]⟩

/-- Transfer of `covariance_bridgeMidpointResidual_eval_eq_zero` to any `B` with law
`stdBrownianBridgeMeasure`. -/
theorem HasLaw.covariance_bridgeMidpointResidual_eval_eq_zero
    (hB : HasLaw B stdBrownianBridgeMeasure P) (u : unitInterval) :
    cov[fun ω ↦ bridgeMidpointResidual (B ω) u, fun ω ↦ bridgeMidpointEval (B ω); P] = 0 := by
  rw [hB.covariance_fun_comp (f := fun γ ↦ bridgeMidpointResidual γ u) (g := bridgeMidpointEval)
    ((ContinuousMap.measurable_eval u).comp measurable_bridgeMidpointResidual).aemeasurable
    measurable_bridgeMidpointEval.aemeasurable]
  exact PaperLib.ProbabilityTheory.covariance_bridgeMidpointResidual_eval_eq_zero u

/-- Transfer of `indepFun_bridgeMidpointResidual_bridgeMidpointEval` to any `B` with law
`stdBrownianBridgeMeasure`. -/
theorem HasLaw.indepFun_bridgeMidpointResidual_bridgeMidpointEval
    (hB : HasLaw B stdBrownianBridgeMeasure P) :
    IndepFun (fun ω ↦ bridgeMidpointResidual (B ω)) (fun ω ↦ bridgeMidpointEval (B ω)) P := by
  change IndepFun (bridgeMidpointResidual ∘ B) (bridgeMidpointEval ∘ B) P
  rw [← indepFun_map_iff_comp hB.aemeasurable
    (hB.map_eq.symm ▸ measurable_bridgeMidpointResidual.aemeasurable)
    (hB.map_eq.symm ▸ measurable_bridgeMidpointEval.aemeasurable), hB.map_eq]
  exact PaperLib.ProbabilityTheory.indepFun_bridgeMidpointResidual_bridgeMidpointEval

end MidpointTransfers

end MidpointDecomposition

/-! ### 2. Shifted Weighted Quadratic Functionals, Atomlessness, and Null CDF Strict Monotonicity -/

section ShiftedQuadraticDefs

/-- Clamped extension of `γ : C(unitInterval, ℝ)` to `ℝ` via `Set.projIcc 0 1 zero_le_one`. -/
def evalBridgeReal (γ : C(unitInterval, ℝ)) (u : ℝ) : ℝ := γ (Set.projIcc 0 1 zero_le_one u)

/-- Definitional unfolding of `evalBridgeReal`. -/
theorem evalBridgeReal_def (γ : C(unitInterval, ℝ)) (u : ℝ) :
    evalBridgeReal γ u = γ (Set.projIcc 0 1 zero_le_one u) := by rfl

@[simp, grind =]
theorem evalBridgeReal_coe (γ : C(unitInterval, ℝ)) (u : unitInterval) :
    evalBridgeReal γ (u : ℝ) = γ u := by rw [evalBridgeReal_def, Set.projIcc_val]

/-- On `Set.Icc (0 : ℝ) 1`, `evalBridgeReal γ u` agrees with `γ ⟨u, hu⟩`. -/
theorem evalBridgeReal_of_mem_Icc (γ : C(unitInterval, ℝ)) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    evalBridgeReal γ u = γ ⟨u, hu⟩ := by rw [evalBridgeReal_def, Set.projIcc_of_mem zero_le_one hu]

/-- On `Set.Ioo (0 : ℝ) 1`, `evalBridgeReal γ u` agrees with `γ ⟨u, ⟨hu.1.le, hu.2.le⟩⟩`. -/
theorem evalBridgeReal_of_mem_Ioo (γ : C(unitInterval, ℝ)) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    evalBridgeReal γ u = γ ⟨u, ⟨hu.1.le, hu.2.le⟩⟩ :=
  evalBridgeReal_of_mem_Icc γ ⟨hu.1.le, hu.2.le⟩

@[simp, grind =] theorem evalBridgeReal_zero_path (u : ℝ) : evalBridgeReal 0 u = 0 := by rfl

@[simp, grind =] theorem evalBridgeReal_add (γ₁ γ₂ : C(unitInterval, ℝ)) (u : ℝ) :
    evalBridgeReal (γ₁ + γ₂) u = evalBridgeReal γ₁ u + evalBridgeReal γ₂ u := by rfl

@[simp, grind =] theorem evalBridgeReal_sub (γ₁ γ₂ : C(unitInterval, ℝ)) (u : ℝ) :
    evalBridgeReal (γ₁ - γ₂) u = evalBridgeReal γ₁ u - evalBridgeReal γ₂ u := by rfl

@[simp, grind =] theorem evalBridgeReal_smul (c : ℝ) (γ : C(unitInterval, ℝ)) (u : ℝ) :
    evalBridgeReal (c • γ) u = c * evalBridgeReal γ u := by rfl

/-- For every `γ : C(unitInterval, ℝ)`, `evalBridgeReal γ` is globally continuous on `ℝ`. -/
@[fun_prop] theorem continuous_evalBridgeReal (γ : C(unitInterval, ℝ)) :
    Continuous (evalBridgeReal γ) :=
  γ.continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one))

/-- Joint continuity of `(γ, u) ↦ evalBridgeReal γ u` on `C(unitInterval, ℝ) × ℝ`. -/
@[fun_prop] theorem continuous_evalBridgeReal_uncurry :
    Continuous (fun p : C(unitInterval, ℝ) × ℝ ↦ evalBridgeReal p.1 p.2) :=
  continuous_eval.comp (continuous_fst.prodMk
    ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp continuous_snd))

/-- Global supremum bound `|evalBridgeReal γ u| ≤ ‖γ‖` for all `u : ℝ`. -/
theorem abs_evalBridgeReal_le_norm (γ : C(unitInterval, ℝ)) (u : ℝ) : |evalBridgeReal γ u| ≤ ‖γ‖ :=
  by simpa only [Real.norm_eq_abs, evalBridgeReal_def] using
    γ.norm_coe_le_norm (Set.projIcc 0 1 zero_le_one u)

/-- **Shifted weighted quadratic bridge functional**. -/
def shiftedBridgeQuad (μ_w : Measure ℝ) (v : ℝ → ℝ) (γ : C(unitInterval, ℝ)) : ℝ :=
  ∫ u in Set.Ioo (0 : ℝ) 1, (evalBridgeReal γ u + v u) ^ 2 ∂μ_w

/-- Definitional unfolding of `shiftedBridgeQuad`. -/
theorem shiftedBridgeQuad_def (μ_w : Measure ℝ) (v : ℝ → ℝ) (γ : C(unitInterval, ℝ)) :
    shiftedBridgeQuad μ_w v γ =
      ∫ u in Set.Ioo (0 : ℝ) 1, (evalBridgeReal γ u + v u) ^ 2 ∂μ_w := by rfl

/-- **Unshifted weighted quadratic bridge functional**. -/
def bridgeQuad (μ_w : Measure ℝ) (γ : C(unitInterval, ℝ)) : ℝ :=
  ∫ u in Set.Ioo (0 : ℝ) 1, (evalBridgeReal γ u) ^ 2 ∂μ_w

/-- Definitional unfolding of `bridgeQuad`. -/
theorem bridgeQuad_def (μ_w : Measure ℝ) (γ : C(unitInterval, ℝ)) :
    bridgeQuad μ_w γ = ∫ u in Set.Ioo (0 : ℝ) 1, (evalBridgeReal γ u) ^ 2 ∂μ_w := by rfl

@[simp, grind =] theorem shiftedBridgeQuad_zero (μ_w : Measure ℝ) (γ : C(unitInterval, ℝ)) :
    shiftedBridgeQuad μ_w 0 γ = bridgeQuad μ_w γ := by simp [shiftedBridgeQuad_def, bridgeQuad_def]

/-- Nonnegativity of `shiftedBridgeQuad`. -/
theorem shiftedBridgeQuad_nonneg (μ_w : Measure ℝ) (v : ℝ → ℝ) (γ : C(unitInterval, ℝ)) :
    0 ≤ shiftedBridgeQuad μ_w v γ := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `bridgeQuad`. -/
theorem bridgeQuad_nonneg (μ_w : Measure ℝ) (γ : C(unitInterval, ℝ)) : 0 ≤ bridgeQuad μ_w γ :=
  setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _

/-- **Drift-perturbed weighted quadratic bridge functional**. -/
def bridgeDriftQuad (μ_w : Measure ℝ) (w : ℝ → ℝ) (c : ℝ) (γ : C(unitInterval, ℝ)) : ℝ :=
  bridgeQuad μ_w γ + 2 * c * ∫ u in Set.Ioo (0 : ℝ) 1, evalBridgeReal γ u * w u ∂μ_w

/-- Definitional unfolding of `bridgeDriftQuad`. -/
theorem bridgeDriftQuad_def (μ_w : Measure ℝ) (w : ℝ → ℝ) (c : ℝ) (γ : C(unitInterval, ℝ)) :
    bridgeDriftQuad μ_w w c γ =
      bridgeQuad μ_w γ + 2 * c * ∫ u in Set.Ioo (0 : ℝ) 1, evalBridgeReal γ u * w u ∂μ_w := by rfl

@[simp, grind =] theorem bridgeDriftQuad_zero_drift (μ_w : Measure ℝ) (w : ℝ → ℝ)
    (γ : C(unitInterval, ℝ)) : bridgeDriftQuad μ_w w 0 γ = bridgeQuad μ_w γ := by
  simp [bridgeDriftQuad_def]

/-- **Weighted linear integral functional** of a continuous bridge path. -/
def bridgeLinear (μ_w : Measure ℝ) (ψ : ℝ → ℝ) (γ : C(unitInterval, ℝ)) : ℝ :=
  ∫ u in Set.Ioo (0 : ℝ) 1, evalBridgeReal γ u * ψ u ∂μ_w

/-- Definitional unfolding of `bridgeLinear`. -/
theorem bridgeLinear_def (μ_w : Measure ℝ) (ψ : ℝ → ℝ) (γ : C(unitInterval, ℝ)) :
    bridgeLinear μ_w ψ γ = ∫ u in Set.Ioo (0 : ℝ) 1, evalBridgeReal γ u * ψ u ∂μ_w := by rfl

@[simp, grind =] theorem bridgeLinear_zero_right (μ_w : Measure ℝ) (ψ : ℝ → ℝ) :
    bridgeLinear μ_w ψ 0 = 0 := by simp [bridgeLinear_def]

@[simp, grind =] theorem bridgeLinear_zero_left (μ_w : Measure ℝ) (γ : C(unitInterval, ℝ)) :
    bridgeLinear μ_w 0 γ = 0 := by simp [bridgeLinear_def]

/-- Scalar homogeneity of `bridgeLinear` in the path argument. -/
@[simp, grind =] theorem bridgeLinear_smul (μ_w : Measure ℝ) (ψ : ℝ → ℝ) (c : ℝ)
    (γ : C(unitInterval, ℝ)) : bridgeLinear μ_w ψ (c • γ) = c * bridgeLinear μ_w ψ γ := by
  simp only [bridgeLinear_def, evalBridgeReal_smul, mul_assoc, integral_const_mul]

/-- Additivity of `bridgeLinear` in the path argument when `IntegrableOn ψ (Set.Ioo 0 1) μ_w`. -/
theorem bridgeLinear_add {μ_w : Measure ℝ} {ψ : ℝ → ℝ}
    (hψ : IntegrableOn ψ (Set.Ioo (0 : ℝ) 1) μ_w) (γ₁ γ₂ : C(unitInterval, ℝ)) :
    bridgeLinear μ_w ψ (γ₁ + γ₂) = bridgeLinear μ_w ψ γ₁ + bridgeLinear μ_w ψ γ₂ := by
  have hint (γ : C(unitInterval, ℝ)) :
      IntegrableOn (fun u ↦ evalBridgeReal γ u * ψ u) (Set.Ioo (0 : ℝ) 1) μ_w :=
    (hψ.norm.const_mul ‖γ‖).mono'
      ((continuous_evalBridgeReal γ).aestronglyMeasurable.mul hψ.aestronglyMeasurable)
      (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_evalBridgeReal_le_norm γ u) (abs_nonneg _))
  simp only [bridgeLinear_def, evalBridgeReal_add, add_mul]
  exact integral_add (hint γ₁) (hint γ₂)

/-- Representation of `bridgeDriftQuad` in terms of `bridgeQuad` and `bridgeLinear`. -/
theorem bridgeDriftQuad_eq_bridgeQuad_add_two_mul_bridgeLinear
    (μ_w : Measure ℝ) (w : ℝ → ℝ) (c : ℝ) (γ : C(unitInterval, ℝ)) :
    bridgeDriftQuad μ_w w c γ = bridgeQuad μ_w γ + 2 * c * bridgeLinear μ_w w γ := by rfl

/-- Operator norm bound `|bridgeLinear μ_w ψ γ| ≤ (∫ u in Set.Ioo 0 1, |ψ u| ∂μ_w) * ‖γ‖`. -/
theorem abs_bridgeLinear_le_integral_abs_mul_norm {μ_w : Measure ℝ} {ψ : ℝ → ℝ}
    (hψ : IntegrableOn ψ (Set.Ioo (0 : ℝ) 1) μ_w) (γ : C(unitInterval, ℝ)) :
    |bridgeLinear μ_w ψ γ| ≤ (∫ u in Set.Ioo (0 : ℝ) 1, |ψ u| ∂μ_w) * ‖γ‖ := by
  rw [bridgeLinear_def, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (hψ.abs.mul_const ‖γ‖)
    (Eventually.of_forall fun u ↦ ?_)).trans_eq (integral_mul_const _ _))
  dsimp only; rw [Real.norm_eq_abs, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (abs_evalBridgeReal_le_norm γ u) (abs_nonneg _)

private def bridgeLinearCLM {μ_w : Measure ℝ} {ψ : ℝ → ℝ}
    (hψ : IntegrableOn ψ (Set.Ioo (0 : ℝ) 1) μ_w) : C(unitInterval, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := bridgeLinear μ_w ψ, map_add' := bridgeLinear_add hψ,
      map_smul' := fun c γ ↦ by simp [bridgeLinear_smul] }
    (∫ u in Set.Ioo (0 : ℝ) 1, |ψ u| ∂μ_w)
    (fun γ ↦ by rw [Real.norm_eq_abs]; exact abs_bridgeLinear_le_integral_abs_mul_norm hψ γ)

/-- **Continuity of `bridgeLinear`** when `IntegrableOn ψ (Set.Ioo 0 1) μ_w`. -/
@[fun_prop]
theorem continuous_bridgeLinear {μ_w : Measure ℝ} {ψ : ℝ → ℝ}
    (hψ : IntegrableOn ψ (Set.Ioo (0 : ℝ) 1) μ_w) : Continuous (bridgeLinear μ_w ψ) :=
  (bridgeLinearCLM hψ).continuous

end ShiftedQuadraticDefs

section ShiftedQuadraticRegularity

variable {μ_w : Measure ℝ} [IsFiniteMeasure (μ_w.restrict (Set.Ioo (0 : ℝ) 1))]

private lemma memLp_evalBridgeReal_restrict (γ : C(unitInterval, ℝ)) (p : ℝ≥0∞) :
    MemLp (evalBridgeReal γ) p (μ_w.restrict (Set.Ioo (0 : ℝ) 1)) :=
  MemLp.of_bound (continuous_evalBridgeReal γ).aestronglyMeasurable ‖γ‖
    (Eventually.of_forall fun u ↦ by rw [Real.norm_eq_abs]; exact abs_evalBridgeReal_le_norm γ u)

/-- Uniform norm upper bound `bridgeQuad μ_w γ ≤ ‖γ‖ ^ 2 * μ_w.real (Set.Ioo 0 1)`. -/
theorem bridgeQuad_le_sq_norm_mul_measureReal (γ : C(unitInterval, ℝ)) :
    bridgeQuad μ_w γ ≤ ‖γ‖ ^ 2 * μ_w.real (Set.Ioo (0 : ℝ) 1) := by
  rw [bridgeQuad_def]
  have hint : IntegrableOn (fun u ↦ (evalBridgeReal γ u) ^ 2) (Set.Ioo (0 : ℝ) 1) μ_w :=
    (memLp_evalBridgeReal_restrict γ 2).integrable_sq
  calc
    ∫ u in Set.Ioo (0 : ℝ) 1, (evalBridgeReal γ u) ^ 2 ∂μ_w
        ≤ ∫ _ in Set.Ioo (0 : ℝ) 1, ‖γ‖ ^ 2 ∂μ_w :=
          setIntegral_mono_on hint (integrable_const _) measurableSet_Ioo fun u _ ↦
            sq_le_sq.mpr ((abs_evalBridgeReal_le_norm γ u).trans_eq
              (abs_of_nonneg (norm_nonneg γ)).symm)
    _ = ‖γ‖ ^ 2 * μ_w.real (Set.Ioo (0 : ℝ) 1) := by rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- **Continuity of `shiftedBridgeQuad`** when `μ_w.restrict (Set.Ioo 0 1)` is finite and
`MemLp v 2 (μ_w.restrict (Set.Ioo 0 1))`. -/
@[fun_prop]
theorem continuous_shiftedBridgeQuad {v : ℝ → ℝ}
    (hv : MemLp v 2 (μ_w.restrict (Set.Ioo (0 : ℝ) 1))) :
    Continuous (shiftedBridgeQuad μ_w v) := by
  rw [continuous_iff_continuousAt]; intro γ₀
  let μ_r : Measure ℝ := μ_w.restrict (Set.Ioo (0 : ℝ) 1)
  have hmeas : ∀ γ : C(unitInterval, ℝ),
      AEStronglyMeasurable (fun u ↦ (evalBridgeReal γ u + v u) ^ 2) μ_r := fun γ ↦
    ((continuous_evalBridgeReal γ).aestronglyMeasurable.add hv.aestronglyMeasurable).pow 2
  have hbound : ∀ᶠ γ in 𝓝 γ₀, ∀ᵐ u ∂μ_r,
      ‖(evalBridgeReal γ u + v u) ^ 2‖ ≤ 2 * (‖γ₀‖ + 1) ^ 2 + 2 * v u ^ 2 := by
    filter_upwards [Metric.ball_mem_nhds γ₀ zero_lt_one] with γ hγ
    refine Eventually.of_forall fun u ↦ ?_
    have hnorm : ‖γ‖ ≤ ‖γ₀‖ + 1 := by
      have hd : ‖γ - γ₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hγ
      linarith [norm_sub_norm_le γ γ₀]
    have hsq_u : (evalBridgeReal γ u) ^ 2 ≤ (‖γ₀‖ + 1) ^ 2 :=
      sq_le_sq.mpr (((abs_evalBridgeReal_le_norm γ u).trans hnorm).trans_eq
        (abs_of_nonneg (by positivity)).symm)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (evalBridgeReal γ u - v u)]
  exact continuousAt_of_dominated (Eventually.of_forall hmeas) hbound
    ((integrable_const _).add (hv.integrable_sq.const_mul 2))
    (Eventually.of_forall fun u ↦
      (((continuous_eval_const (Set.projIcc 0 1 zero_le_one u)).add continuous_const).pow
        2).continuousAt)

variable (μ_w) in
/-- **Continuity of `bridgeQuad`** when `μ_w.restrict (Set.Ioo 0 1)` is finite. -/
@[fun_prop]
theorem continuous_bridgeQuad : Continuous (bridgeQuad μ_w) := by
  have h0 : bridgeQuad μ_w = shiftedBridgeQuad μ_w 0 :=
    funext fun γ ↦ (shiftedBridgeQuad_zero μ_w γ).symm
  rw [h0]; exact continuous_shiftedBridgeQuad MemLp.zero

/-- **Completing the square** for `bridgeDriftQuad`. -/
theorem bridgeDriftQuad_add_sq_eq_shiftedBridgeQuad {w : ℝ → ℝ}
    (hw : MemLp w 2 (μ_w.restrict (Set.Ioo (0 : ℝ) 1))) (c : ℝ) (γ : C(unitInterval, ℝ)) :
    bridgeDriftQuad μ_w w c γ + c ^ 2 * ∫ u in Set.Ioo (0 : ℝ) 1, w u ^ 2 ∂μ_w =
      shiftedBridgeQuad μ_w (fun u ↦ c * w u) γ := by
  let μ_r : Measure ℝ := μ_w.restrict (Set.Ioo (0 : ℝ) 1)
  have hγ : MemLp (evalBridgeReal γ) 2 μ_r := memLp_evalBridgeReal_restrict γ 2
  have h1 : Integrable (fun u ↦ (evalBridgeReal γ u) ^ 2) μ_r := hγ.integrable_sq
  have h2 : Integrable (fun u ↦ 2 * c * (evalBridgeReal γ u * w u)) μ_r :=
    (hγ.integrable_mul hw).const_mul (2 * c)
  have h3 : Integrable (fun u ↦ c ^ 2 * w u ^ 2) μ_r := hw.integrable_sq.const_mul (c ^ 2)
  rw [shiftedBridgeQuad_def, bridgeDriftQuad_def, bridgeQuad_def]; symm
  calc
    (∫ u, (evalBridgeReal γ u + c * w u) ^ 2 ∂μ_r)
        = ∫ u, (((evalBridgeReal γ u) ^ 2 + 2 * c * (evalBridgeReal γ u * w u)) +
            c ^ 2 * w u ^ 2) ∂μ_r :=
          integral_congr_ae (Eventually.of_forall fun u ↦ by dsimp only; ring)
    _ = (∫ u, ((evalBridgeReal γ u) ^ 2 + 2 * c * (evalBridgeReal γ u * w u)) ∂μ_r) +
          ∫ u, c ^ 2 * w u ^ 2 ∂μ_r := integral_add (h1.add h2) h3
    _ = (∫ u, (evalBridgeReal γ u) ^ 2 ∂μ_r) + 2 * c * (∫ u, evalBridgeReal γ u * w u ∂μ_r) +
          c ^ 2 * ∫ u, w u ^ 2 ∂μ_r := by
          rw [integral_add h1 h2, integral_const_mul, integral_const_mul]

/-- **Continuity of `bridgeDriftQuad`** when `μ_w.restrict (Set.Ioo 0 1)` is finite and
`MemLp w 2 (μ_w.restrict (Set.Ioo 0 1))`. -/
@[fun_prop]
theorem continuous_bridgeDriftQuad {w : ℝ → ℝ}
    (hw : MemLp w 2 (μ_w.restrict (Set.Ioo (0 : ℝ) 1))) (c : ℝ) :
    Continuous (bridgeDriftQuad μ_w w c) :=
  (continuous_bridgeQuad μ_w).add
    (continuous_const.mul (continuous_bridgeLinear (hw.integrable one_le_two)))

/-- **Strict positivity of the integrated squared tent function** on `Set.Ioo 0 1`. -/
theorem setIntegral_bridgeMidpointTent_sq_pos (hpos : μ_w (Set.Ioo (0 : ℝ) 1) ≠ 0) :
    0 < ∫ u in Set.Ioo (0 : ℝ) 1, (evalBridgeReal bridgeMidpointTent u) ^ 2 ∂μ_w := by
  have hint :
      IntegrableOn (fun u ↦ (evalBridgeReal bridgeMidpointTent u) ^ 2) (Set.Ioo (0 : ℝ) 1) μ_w :=
    (memLp_evalBridgeReal_restrict bridgeMidpointTent 2).integrable_sq
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hint]
  have hsupp :
      Function.support (fun u ↦ (evalBridgeReal bridgeMidpointTent u) ^ 2) ∩ Set.Ioo (0 : ℝ) 1 =
        Set.Ioo (0 : ℝ) 1 := by
    refine Set.inter_eq_self_of_subset_right fun u hu ↦ ?_
    rw [Function.mem_support, ne_eq, sq_eq_zero_iff, evalBridgeReal_of_mem_Ioo _ hu]
    exact (bridgeMidpointTent_pos hu).ne'
  rw [hsupp]; exact pos_iff_ne_zero.mpr hpos

private lemma continuous_crossCoeff {v : ℝ → ℝ}
    (hv : MemLp v 2 (μ_w.restrict (Set.Ioo (0 : ℝ) 1))) :
    Continuous (fun y : C(unitInterval, ℝ) ↦
      ∫ u in Set.Ioo (0 : ℝ) 1,
        evalBridgeReal bridgeMidpointTent u * (evalBridgeReal y u + v u) ∂μ_w) := by
  have hτ : MemLp (evalBridgeReal bridgeMidpointTent) 2 (μ_w.restrict (Set.Ioo (0 : ℝ) 1)) :=
    memLp_evalBridgeReal_restrict bridgeMidpointTent 2
  have heq : (fun y : C(unitInterval, ℝ) ↦
      ∫ u in Set.Ioo (0 : ℝ) 1,
        evalBridgeReal bridgeMidpointTent u * (evalBridgeReal y u + v u) ∂μ_w) =
      fun y ↦ bridgeLinear μ_w (evalBridgeReal bridgeMidpointTent) y +
        ∫ u in Set.Ioo (0 : ℝ) 1, evalBridgeReal bridgeMidpointTent u * v u ∂μ_w := by
    ext y; rw [bridgeLinear_def]
    have hyτ : IntegrableOn (fun u ↦ evalBridgeReal y u * evalBridgeReal bridgeMidpointTent u)
        (Set.Ioo (0 : ℝ) 1) μ_w := (memLp_evalBridgeReal_restrict y 2).integrable_mul hτ
    have hτv : IntegrableOn (fun u ↦ evalBridgeReal bridgeMidpointTent u * v u)
        (Set.Ioo (0 : ℝ) 1) μ_w := hτ.integrable_mul hv
    symm; calc
      (∫ u in Set.Ioo (0 : ℝ) 1, evalBridgeReal y u * evalBridgeReal bridgeMidpointTent u ∂μ_w) +
          ∫ u in Set.Ioo (0 : ℝ) 1, evalBridgeReal bridgeMidpointTent u * v u ∂μ_w
          = ∫ u in Set.Ioo (0 : ℝ) 1, (evalBridgeReal y u * evalBridgeReal bridgeMidpointTent u +
              evalBridgeReal bridgeMidpointTent u * v u) ∂μ_w := (integral_add hyτ hτv).symm
      _ = ∫ u in Set.Ioo (0 : ℝ) 1,
            evalBridgeReal bridgeMidpointTent u * (evalBridgeReal y u + v u) ∂μ_w :=
            integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  rw [heq]; exact (continuous_bridgeLinear (hτ.integrable one_le_two)).add continuous_const

private lemma shiftedBridgeQuad_eq_quadratic_decomp {v : ℝ → ℝ}
    (hv : MemLp v 2 (μ_w.restrict (Set.Ioo (0 : ℝ) 1))) (γ : C(unitInterval, ℝ)) :
    shiftedBridgeQuad μ_w v γ =
      bridgeQuad μ_w bridgeMidpointTent * (bridgeMidpointEval γ) ^ 2 +
        2 * (∫ u in Set.Ioo (0 : ℝ) 1, evalBridgeReal bridgeMidpointTent u *
          (evalBridgeReal (bridgeMidpointResidual γ) u + v u) ∂μ_w) * bridgeMidpointEval γ +
        shiftedBridgeQuad μ_w v (bridgeMidpointResidual γ) := by
  let μ_r : Measure ℝ := μ_w.restrict (Set.Ioo (0 : ℝ) 1)
  let y := bridgeMidpointResidual γ
  let z := bridgeMidpointEval γ
  have hτ : MemLp (evalBridgeReal bridgeMidpointTent) 2 μ_r :=
    memLp_evalBridgeReal_restrict bridgeMidpointTent 2
  have hy : MemLp (fun u ↦ evalBridgeReal y u + v u) 2 μ_r :=
    (memLp_evalBridgeReal_restrict y 2).add hv
  have h2_int : Integrable (fun u ↦ (evalBridgeReal bridgeMidpointTent u) ^ 2 * z ^ 2) μ_r :=
    hτ.integrable_sq.mul_const (z ^ 2)
  have h1_int : Integrable (fun u ↦
      2 * z * (evalBridgeReal bridgeMidpointTent u * (evalBridgeReal y u + v u))) μ_r :=
    (hτ.integrable_mul hy).const_mul (2 * z)
  rw [shiftedBridgeQuad_def, shiftedBridgeQuad_def, bridgeQuad_def]
  calc
    (∫ u, (evalBridgeReal γ u + v u) ^ 2 ∂μ_r)
        = ∫ u, (((evalBridgeReal bridgeMidpointTent u) ^ 2 * z ^ 2 +
            2 * z * (evalBridgeReal bridgeMidpointTent u * (evalBridgeReal y u + v u))) +
            (evalBridgeReal y u + v u) ^ 2) ∂μ_r := by
          refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
          dsimp only [y, z]
          have hdecomp : evalBridgeReal γ u = evalBridgeReal (bridgeMidpointResidual γ) u +
              bridgeMidpointEval γ * evalBridgeReal bridgeMidpointTent u := by
            conv_lhs => rw [eq_bridgeMidpointResidual_add γ]
            simp
          rw [hdecomp]; ring
    _ = (∫ u, ((evalBridgeReal bridgeMidpointTent u) ^ 2 * z ^ 2 +
            2 * z * (evalBridgeReal bridgeMidpointTent u * (evalBridgeReal y u + v u))) ∂μ_r) +
          ∫ u, (evalBridgeReal y u + v u) ^ 2 ∂μ_r :=
          integral_add (h2_int.add h1_int) hy.integrable_sq
    _ = (∫ u, (evalBridgeReal bridgeMidpointTent u) ^ 2 ∂μ_r) * z ^ 2 +
          2 * (∫ u, evalBridgeReal bridgeMidpointTent u * (evalBridgeReal y u + v u) ∂μ_r) * z +
          ∫ u, (evalBridgeReal y u + v u) ^ 2 ∂μ_r := by
          rw [integral_add h2_int h1_int, integral_mul_const, integral_const_mul]; ring

private lemma quadratic_roots_subset_pair {a b d : ℝ} (ha : a ≠ 0) :
    ∃ r₁ r₂ : ℝ, {z : ℝ | a * z ^ 2 + b * z + d = 0} ⊆ {r₁, r₂} := by
  by_cases hne : {z : ℝ | a * z ^ 2 + b * z + d = 0}.Nonempty
  · obtain ⟨r₁, hr₁⟩ := hne
    refine ⟨r₁, -b / a - r₁, fun z hz ↦ ?_⟩
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    have hdiff : (z - r₁) * (a * (z + r₁) + b) = 0 := by
      have h0 : (a * z ^ 2 + b * z + d) - (a * r₁ ^ 2 + b * r₁ + d) = 0 := by rw [hz, hr₁, sub_self]
      linarith [show (z - r₁) * (a * (z + r₁) + b) =
        (a * z ^ 2 + b * z + d) - (a * r₁ ^ 2 + b * r₁ + d) by ring]
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · have hsum : z + r₁ = -b / a := (eq_div_iff ha).mpr (by linarith)
      exact Or.inr (by linarith)
  · rw [Set.not_nonempty_iff_eq_empty] at hne; exact ⟨0, 0, hne ▸ Set.empty_subset _⟩

private lemma measure_quadratic_eq_zero {ν : Measure ℝ} [NullSingletonClass ν]
    {a b d r : ℝ} (ha : a ≠ 0) :
    ν {z : ℝ | a * z ^ 2 + b * z + d = r} = 0 := by
  have hset : {z : ℝ | a * z ^ 2 + b * z + d = r} = {z : ℝ | a * z ^ 2 + b * z + (d - r) = 0} := by
    ext z; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [hset]
  obtain ⟨r₁, r₂, hsub⟩ := quadratic_roots_subset_pair (b := b) (d := d - r) ha
  exact measure_mono_null hsub (measure_union_null (measure_singleton r₁) (measure_singleton r₂))

private lemma map_shiftedBridgeQuad_apply_eq_lintegral {v : ℝ → ℝ}
    (hv : MemLp v 2 (μ_w.restrict (Set.Ioo (0 : ℝ) 1))) {S : Set ℝ} (hS : MeasurableSet S) :
    ((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map (shiftedBridgeQuad μ_w v)) S =
      ∫⁻ y, gaussianReal 0 vQuarter
        {z : ℝ | bridgeQuad μ_w bridgeMidpointTent * z ^ 2 +
          2 * (∫ u in Set.Ioo (0 : ℝ) 1,
            evalBridgeReal bridgeMidpointTent u * (evalBridgeReal y u + v u) ∂μ_w) * z +
          shiftedBridgeQuad μ_w v y ∈ S}
        ∂((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map bridgeMidpointResidual) := by
  let P₀ : Measure C(unitInterval, ℝ) := stdBrownianBridgeMeasure
  let P_Y : Measure C(unitInterval, ℝ) := P₀.map bridgeMidpointResidual
  have hpair_law :
      HasLaw (fun γ ↦ (bridgeMidpointResidual γ, bridgeMidpointEval γ))
        (P_Y.prod (gaussianReal 0 vQuarter)) P₀ :=
    indepFun_bridgeMidpointResidual_bridgeMidpointEval.hasLaw_prod
      (hasLaw_map measurable_bridgeMidpointResidual.aemeasurable) hasLaw_bridgeMidpointEval
  let q : C(unitInterval, ℝ) × ℝ → ℝ := fun p ↦
    bridgeQuad μ_w bridgeMidpointTent * p.2 ^ 2 +
      2 * (∫ u in Set.Ioo (0 : ℝ) 1,
        evalBridgeReal bridgeMidpointTent u * (evalBridgeReal p.1 u + v u) ∂μ_w) * p.2 +
      shiftedBridgeQuad μ_w v p.1
  have hq_cont : Continuous q :=
    ((continuous_const.mul (continuous_snd.pow 2)).add
      ((continuous_const.mul ((continuous_crossCoeff hv).comp continuous_fst)).mul
        continuous_snd)).add
      ((continuous_shiftedBridgeQuad hv).comp continuous_fst)
  have hpre : shiftedBridgeQuad μ_w v ⁻¹' S =
      (fun γ ↦ (bridgeMidpointResidual γ, bridgeMidpointEval γ)) ⁻¹' (q ⁻¹' S) := by
    ext γ; simp only [Set.mem_preimage, q]; rw [shiftedBridgeQuad_eq_quadratic_decomp hv γ]
  have hq_meas : MeasurableSet (q ⁻¹' S) := hq_cont.measurable hS
  rw [Measure.map_apply (continuous_shiftedBridgeQuad hv).measurable hS, hpre,
    ← Measure.map_apply (measurable_bridgeMidpointResidual.prodMk measurable_bridgeMidpointEval)
      hq_meas,
    hpair_law.map_eq, Measure.prod_apply hq_meas]
  rfl

/-- **Atomlessness of shifted weighted quadratic bridge functionals** under
`stdBrownianBridgeMeasure`. -/
theorem nullSingletonClass_map_shiftedBridgeQuad (hpos : μ_w (Set.Ioo (0 : ℝ) 1) ≠ 0)
    {v : ℝ → ℝ} (hv : MemLp v 2 (μ_w.restrict (Set.Ioo (0 : ℝ) 1))) :
    NullSingletonClass
      ((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map (shiftedBridgeQuad μ_w v)) := by
  have : NullSingletonClass (gaussianReal 0 vQuarter) :=
    nullSingletonClass_gaussianReal vQuarter_ne_zero
  refine ⟨fun r ↦ ?_⟩
  rw [map_shiftedBridgeQuad_apply_eq_lintegral hv (measurableSet_singleton r)]
  refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun y ↦ ?_)
  exact measure_quadratic_eq_zero (ν := gaussianReal 0 vQuarter)
    (a := bridgeQuad μ_w bridgeMidpointTent)
    (b := 2 * ∫ u in Set.Ioo (0 : ℝ) 1,
      evalBridgeReal bridgeMidpointTent u * (evalBridgeReal y u + v u) ∂μ_w)
    (d := shiftedBridgeQuad μ_w v y) (r := r) (setIntegral_bridgeMidpointTent_sq_pos hpos).ne'

/-- **Global continuity of the CDF of `shiftedBridgeQuad`** under `stdBrownianBridgeMeasure`. -/
theorem continuous_cdf_map_shiftedBridgeQuad (hpos : μ_w (Set.Ioo (0 : ℝ) 1) ≠ 0)
    {v : ℝ → ℝ} (hv : MemLp v 2 (μ_w.restrict (Set.Ioo (0 : ℝ) 1))) :
    Continuous
      (cdf ((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map
        (shiftedBridgeQuad μ_w v))) := by
  have := isProb_map (μ := (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)))
    (continuous_shiftedBridgeQuad hv).aemeasurable
  have := nullSingletonClass_map_shiftedBridgeQuad hpos hv
  exact Measure.continuous_cdf_of_noAtoms _

/-- **Atomlessness of `bridgeQuad`** under `stdBrownianBridgeMeasure`. -/
theorem nullSingletonClass_map_bridgeQuad (hpos : μ_w (Set.Ioo (0 : ℝ) 1) ≠ 0) :
    NullSingletonClass
      ((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map (bridgeQuad μ_w)) := by
  have h0 : bridgeQuad μ_w = shiftedBridgeQuad μ_w 0 :=
    funext fun γ ↦ (shiftedBridgeQuad_zero μ_w γ).symm
  rw [h0]; exact nullSingletonClass_map_shiftedBridgeQuad hpos MemLp.zero

/-- **Global continuity of the null CDF** `cdf (stdBrownianBridgeMeasure.map (bridgeQuad μ_w))`. -/
theorem continuous_cdf_map_bridgeQuad (hpos : μ_w (Set.Ioo (0 : ℝ) 1) ≠ 0) :
    Continuous
      (cdf ((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map (bridgeQuad μ_w))) := by
  have h0 : bridgeQuad μ_w = shiftedBridgeQuad μ_w 0 :=
    funext fun γ ↦ (shiftedBridgeQuad_zero μ_w γ).symm
  rw [h0]; exact continuous_cdf_map_shiftedBridgeQuad hpos MemLp.zero

/-- **Atomlessness of `bridgeDriftQuad`** under `stdBrownianBridgeMeasure`. -/
theorem nullSingletonClass_map_bridgeDriftQuad (hpos : μ_w (Set.Ioo (0 : ℝ) 1) ≠ 0)
    {w : ℝ → ℝ} (hw : MemLp w 2 (μ_w.restrict (Set.Ioo (0 : ℝ) 1))) (c : ℝ) :
    NullSingletonClass
      ((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map (bridgeDriftQuad μ_w w c)) := by
  refine ⟨fun r ↦ ?_⟩
  rw [Measure.map_apply (continuous_bridgeDriftQuad hw c).measurable (measurableSet_singleton r)]
  have hpre : bridgeDriftQuad μ_w w c ⁻¹' {r} =
      shiftedBridgeQuad μ_w (fun u ↦ c * w u) ⁻¹'
        {r + c ^ 2 * ∫ u in Set.Ioo (0 : ℝ) 1, w u ^ 2 ∂μ_w} := by
    ext γ; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor <;> intro h <;> linarith [bridgeDriftQuad_add_sq_eq_shiftedBridgeQuad hw c γ]
  have hns := nullSingletonClass_map_shiftedBridgeQuad hpos (hw.const_mul c)
  rw [hpre, ← Measure.map_apply (continuous_shiftedBridgeQuad (hw.const_mul c)).measurable
    (measurableSet_singleton _)]
  exact @measure_singleton ℝ _ _ hns _

/-- **Global continuity of the CDF of `bridgeDriftQuad`** under `stdBrownianBridgeMeasure`. -/
theorem continuous_cdf_map_bridgeDriftQuad (hpos : μ_w (Set.Ioo (0 : ℝ) 1) ≠ 0)
    {w : ℝ → ℝ} (hw : MemLp w 2 (μ_w.restrict (Set.Ioo (0 : ℝ) 1))) (c : ℝ) :
    Continuous
      (cdf ((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map
        (bridgeDriftQuad μ_w w c))) := by
  have := isProb_map (μ := (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)))
    (continuous_bridgeDriftQuad hw c).aemeasurable
  have := nullSingletonClass_map_bridgeDriftQuad hpos hw c
  exact Measure.continuous_cdf_of_noAtoms _

/-- On `(-∞, 0]`, the null CDF `cdf (stdBrownianBridgeMeasure.map (bridgeQuad μ_w))` vanishes. -/
theorem cdf_map_bridgeQuad_of_nonpos (hpos : μ_w (Set.Ioo (0 : ℝ) 1) ≠ 0) {t : ℝ} (ht : t ≤ 0) :
    cdf ((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map (bridgeQuad μ_w)) t = 0 := by
  let ν₀ := (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map (bridgeQuad μ_w)
  have : IsProbabilityMeasure ν₀ := isProb_map (continuous_bridgeQuad μ_w).aemeasurable
  have : NullSingletonClass ν₀ := nullSingletonClass_map_bridgeQuad hpos
  have hIio : ν₀ (Set.Iio 0) = 0 := by
    rw [Measure.map_apply (continuous_bridgeQuad μ_w).measurable measurableSet_Iio]
    have hempty : bridgeQuad μ_w ⁻¹' Set.Iio 0 = ∅ :=
      Set.eq_empty_of_forall_notMem fun γ hγ ↦ not_lt.mpr (bridgeQuad_nonneg μ_w γ) hγ
    rw [hempty, measure_empty]
  have h0 : cdf ν₀ 0 = 0 := Measure.cdf_eq_zero_of_measure_Iio_eq_zero ν₀ hIio
  exact le_antisymm ((monotone_cdf ν₀ ht).trans_eq h0) (cdf_nonneg ν₀ t)

/-- **Strict monotonicity of the null CDF on `[0, ∞)`**. -/
theorem strictMonoOn_cdf_map_bridgeQuad (hpos : μ_w (Set.Ioo (0 : ℝ) 1) ≠ 0) :
    StrictMonoOn
      (cdf ((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map (bridgeQuad μ_w)))
      (Set.Ici 0) := by
  intro t₁ ht₁ t₂ _ ht₁₂
  let P₀ : Measure C(unitInterval, ℝ) := stdBrownianBridgeMeasure
  let ν₀ : Measure ℝ := P₀.map (bridgeQuad μ_w)
  have : IsProbabilityMeasure ν₀ := isProb_map (continuous_bridgeQuad μ_w).aemeasurable
  rw [← Measure.measure_Ioc_pos_iff_cdf_lt ν₀]
  refine lt_of_lt_of_le ?_ (measure_mono Set.Ioo_subset_Ioc_self)
  let s : ℝ := (t₁ + t₂) / 2
  have hs_pos : 0 < s := by dsimp [s]; linarith [Set.mem_Ici.mp ht₁]
  have hts₁ : t₁ < s := by dsimp [s]; linarith
  have hts₂ : s < t₂ := by dsimp [s]; linarith
  have hμ_fin : μ_w (Set.Ioo (0 : ℝ) 1) ≠ ∞ := by
    have hlt : (μ_w.restrict (Set.Ioo (0 : ℝ) 1)) Set.univ < ∞ := measure_lt_top _ _
    rw [Measure.restrict_apply_univ] at hlt; exact hlt.ne
  have hμ_real_pos : 0 < μ_w.real (Set.Ioo (0 : ℝ) 1) := ENNReal.toReal_pos hpos hμ_fin
  let ε : ℝ := Real.sqrt (s / (2 * μ_w.real (Set.Ioo (0 : ℝ) 1)))
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (by positivity)
  have hsmall_ball : 0 < P₀ {γ | bridgeQuad μ_w γ < s} := by
    have hball_real : 0 < P₀.real {γ | ‖γ‖ ≤ ε} := by
      rw [stdBrownianBridgeMeasure_norm_le_eq_kolmogorovSmirnovCdf]
      exact kolmogorovSmirnovCdf_pos_of_pos hε_pos
    have hball_pos : 0 < P₀ {γ | ‖γ‖ ≤ ε} :=
      pos_iff_ne_zero.mpr fun h0 ↦ hball_real.ne' (by simp [Measure.real, h0])
    refine hball_pos.trans_le (measure_mono fun γ hγ ↦ ?_)
    have hle : ‖γ‖ ^ 2 ≤ ε ^ 2 := sq_le_sq' (by linarith [norm_nonneg γ, hε_pos]) hγ
    have hε_sq : ε ^ 2 * μ_w.real (Set.Ioo (0 : ℝ) 1) = s / 2 := by
      dsimp [ε]; rw [Real.sq_sqrt (by positivity)]; field_simp [hμ_real_pos.ne']
    exact (bridgeQuad_le_sq_norm_mul_measureReal γ).trans_lt
      (((mul_le_mul_of_nonneg_right hle hμ_real_pos.le).trans_eq hε_sq).trans_lt
        (half_lt_self hs_pos))
  let P_Y : Measure C(unitInterval, ℝ) := P₀.map bridgeMidpointResidual
  have : (gaussianReal 0 vQuarter).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 vQuarter_ne_zero).isOpenPosMeasure
  let A₂ : ℝ := bridgeQuad μ_w bridgeMidpointTent
  have hA₂_pos : 0 < A₂ := setIntegral_bridgeMidpointTent_sq_pos hpos
  let A₁ : C(unitInterval, ℝ) → ℝ := fun y ↦
    ∫ u in Set.Ioo (0 : ℝ) 1, evalBridgeReal bridgeMidpointTent u * (evalBridgeReal y u + 0) ∂μ_w
  let m : C(unitInterval, ℝ) → ℝ := fun y ↦ shiftedBridgeQuad μ_w 0 y - (A₁ y) ^ 2 / A₂
  let q : C(unitInterval, ℝ) × ℝ → ℝ :=
    fun p ↦ A₂ * p.2 ^ 2 + 2 * A₁ p.1 * p.2 + shiftedBridgeQuad μ_w 0 p.1
  have hq_cont : Continuous q :=
    ((continuous_const.mul (continuous_snd.pow 2)).add
      ((continuous_const.mul ((continuous_crossCoeff MemLp.zero).comp continuous_fst)).mul
        continuous_snd)).add
      ((continuous_shiftedBridgeQuad MemLp.zero).comp continuous_fst)
  have hm_cont : Continuous m :=
    (continuous_shiftedBridgeQuad MemLp.zero).sub
      (((continuous_crossCoeff MemLp.zero).pow 2).div_const A₂)
  have hq_sq : ∀ (y : C(unitInterval, ℝ)) (z : ℝ),
      q (y, z) = A₂ * (z + A₁ y / A₂) ^ 2 + m y := fun y z ↦ by
    dsimp only [q, m]; field_simp [hA₂_pos.ne']; ring
  have hPY_pos : 0 < P_Y {y | m y < s} := by
    rw [Measure.map_apply measurable_bridgeMidpointResidual
      (isOpen_lt hm_cont continuous_const).measurableSet]
    refine hsmall_ball.trans_le (measure_mono fun γ (hγ : bridgeQuad μ_w γ < s) ↦ ?_)
    rw [Set.mem_preimage, Set.mem_ofPred_eq]
    have hmin_le : m (bridgeMidpointResidual γ) ≤ bridgeQuad μ_w γ := by
      rw [← shiftedBridgeQuad_zero μ_w γ, shiftedBridgeQuad_eq_quadratic_decomp MemLp.zero γ]
      change m (bridgeMidpointResidual γ) ≤ q (bridgeMidpointResidual γ, bridgeMidpointEval γ)
      rw [hq_sq]
      linarith [mul_nonneg hA₂_pos.le
        (sq_nonneg (bridgeMidpointEval γ + A₁ (bridgeMidpointResidual γ) / A₂))]
    exact hmin_le.trans_lt hγ
  have hslice_pos : ∀ y : C(unitInterval, ℝ), m y < s →
      0 < gaussianReal 0 vQuarter {z : ℝ | q (y, z) ∈ Set.Ioo t₁ t₂} := fun y hy ↦ by
    let z₁ : ℝ := -A₁ y / A₂ + Real.sqrt ((s - m y) / A₂)
    have hz₁_val : q (y, z₁) = s := by
      rw [hq_sq, show z₁ + A₁ y / A₂ = Real.sqrt ((s - m y) / A₂) by dsimp [z₁]; ring,
        Real.sq_sqrt (div_nonneg (sub_pos.mpr hy).le hA₂_pos.le)]
      field_simp [hA₂_pos.ne']; ring
    have hopen : IsOpen {z : ℝ | q (y, z) ∈ Set.Ioo t₁ t₂} :=
      isOpen_Ioo.preimage (hq_cont.comp (continuous_const.prodMk continuous_id))
    exact hopen.measure_pos _ ⟨z₁, by rw [Set.mem_ofPred_eq, hz₁_val]; exact ⟨hts₁, hts₂⟩⟩
  have h0_eq : bridgeQuad μ_w = shiftedBridgeQuad μ_w 0 :=
    funext fun γ ↦ (shiftedBridgeQuad_zero μ_w γ).symm
  have hν₀_eq : ν₀ (Set.Ioo t₁ t₂) =
      ∫⁻ y, gaussianReal 0 vQuarter (Prod.mk y ⁻¹' (q ⁻¹' Set.Ioo t₁ t₂)) ∂P_Y := by
    dsimp only [ν₀, P₀]; rw [h0_eq]
    exact map_shiftedBridgeQuad_apply_eq_lintegral MemLp.zero measurableSet_Ioo
  rw [hν₀_eq]
  by_contra! hle
  have hae_zero :=
    (lintegral_eq_zero_iff (measurable_measure_prodMk_left
      (hq_cont.measurable measurableSet_Ioo))).mp (nonpos_iff_eq_zero.mp hle)
  exact hPY_pos.ne' (measure_mono_null (fun y hy ↦ (hslice_pos y hy).ne') (ae_iff.mp hae_zero))

/-- Strict positivity `0 < cdf (stdBrownianBridgeMeasure.map (bridgeQuad μ_w)) t` for `0 < t`. -/
theorem cdf_map_bridgeQuad_pos (hpos : μ_w (Set.Ioo (0 : ℝ) 1) ≠ 0) {t : ℝ} (ht : 0 < t) :
    0 < cdf ((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map (bridgeQuad μ_w)) t := by
  have h0 := cdf_map_bridgeQuad_of_nonpos hpos le_rfl
  exact h0 ▸ strictMonoOn_cdf_map_bridgeQuad hpos (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht.le ht

/-- Strict upper bound `cdf (stdBrownianBridgeMeasure.map (bridgeQuad μ_w)) t < 1` for `t : ℝ`. -/
theorem cdf_map_bridgeQuad_lt_one (hpos : μ_w (Set.Ioo (0 : ℝ) 1) ≠ 0) (t : ℝ) :
    cdf ((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map (bridgeQuad μ_w)) t < 1 :=
  Measure.cdf_lt_one_of_strictMonoOn_Ici _ (strictMonoOn_cdf_map_bridgeQuad hpos) t

/-- **Positivity, exact inversion, and uniqueness of critical quantiles** of the null quadratic
bridge law `ν₀ = stdBrownianBridgeMeasure.map (bridgeQuad μ_w)` for `α ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem cdf_map_bridgeQuad_quantile (hpos : μ_w (Set.Ioo (0 : ℝ) 1) ≠ 0)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let ν₀ := (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map (bridgeQuad μ_w)
    0 < ν₀.quantile (1 - α) ∧
      cdf ν₀ (ν₀.quantile (1 - α)) = 1 - α ∧
      ∀ c : ℝ, cdf ν₀ c = 1 - α ↔ c = ν₀.quantile (1 - α) := by
  intro ν₀
  have : IsProbabilityMeasure ν₀ := isProb_map (continuous_bridgeQuad μ_w).aemeasurable
  have hu : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hae_nonneg : ∀ᵐ y ∂ν₀, y ∈ Set.Ici (0 : ℝ) := by
    have hlaw : HasLaw (bridgeQuad μ_w) ν₀ stdBrownianBridgeMeasure :=
      hasLaw_map (continuous_bridgeQuad μ_w).aemeasurable
    exact (hlaw.ae_iff (measurableSet_setOfPred.mp measurableSet_Ici)).mp
      (Eventually.of_forall fun γ ↦ bridgeQuad_nonneg μ_w γ)
  have hchar := fun x : ℝ ↦
    Measure.quantile_eq_iff_of_ae_mem_of_strictMonoOn ν₀ ordConnected_Ici hae_nonneg
      (continuous_cdf_map_bridgeQuad hpos) (strictMonoOn_cdf_map_bridgeQuad hpos) hu (x := x)
  obtain ⟨hq_nonneg, hcdf_q⟩ := (hchar (ν₀.quantile (1 - α))).mp rfl
  have hq_pos : 0 < ν₀.quantile (1 - α) := by
    refine lt_of_le_of_ne hq_nonneg fun h0 ↦ ?_
    rw [← h0, cdf_map_bridgeQuad_of_nonpos hpos le_rfl] at hcdf_q; linarith [hu.1]
  refine ⟨hq_pos, hcdf_q, fun c ↦ ⟨fun hc ↦ ?_, fun hc ↦ hc ▸ hcdf_q⟩⟩
  have hc_nonneg : c ∈ Set.Ici (0 : ℝ) := by
    rw [Set.mem_Ici]; by_contra! hc_neg
    rw [cdf_map_bridgeQuad_of_nonpos hpos hc_neg.le] at hc; linarith [hu.1]
  exact ((hchar c).mpr ⟨hc_nonneg, hc⟩).symm

section ShiftedQuadraticTransfers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Ω → C(unitInterval, ℝ)}

private lemma map_comp_eq_of_continuous (hB : HasLaw B stdBrownianBridgeMeasure P)
    {F : C(unitInterval, ℝ) → ℝ} (hF : Continuous F) :
    P.map (fun ω ↦ F (B ω)) = (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map F :=
  ((hasLaw_map hF.aemeasurable).fun_comp hB).map_eq

/-- Transfer of `nullSingletonClass_map_shiftedBridgeQuad` to any `B` with law
`stdBrownianBridgeMeasure`. -/
theorem HasLaw.nullSingletonClass_map_shiftedBridgeQuad (hB : HasLaw B stdBrownianBridgeMeasure P)
    (hpos : μ_w (Set.Ioo (0 : ℝ) 1) ≠ 0) {v : ℝ → ℝ}
    (hv : MemLp v 2 (μ_w.restrict (Set.Ioo (0 : ℝ) 1))) :
    NullSingletonClass (P.map (fun ω ↦ shiftedBridgeQuad μ_w v (B ω))) :=
  map_comp_eq_of_continuous hB (continuous_shiftedBridgeQuad hv) ▸
    PaperLib.ProbabilityTheory.nullSingletonClass_map_shiftedBridgeQuad hpos hv

/-- Transfer of `continuous_cdf_map_shiftedBridgeQuad` to any `B` with law
`stdBrownianBridgeMeasure`. -/
theorem HasLaw.continuous_cdf_map_shiftedBridgeQuad (hB : HasLaw B stdBrownianBridgeMeasure P)
    (hpos : μ_w (Set.Ioo (0 : ℝ) 1) ≠ 0) {v : ℝ → ℝ}
    (hv : MemLp v 2 (μ_w.restrict (Set.Ioo (0 : ℝ) 1))) :
    Continuous (cdf (P.map (fun ω ↦ shiftedBridgeQuad μ_w v (B ω)))) :=
  map_comp_eq_of_continuous hB (continuous_shiftedBridgeQuad hv) ▸
    PaperLib.ProbabilityTheory.continuous_cdf_map_shiftedBridgeQuad hpos hv

/-- Transfer of `nullSingletonClass_map_bridgeQuad` to any `B` with law
`stdBrownianBridgeMeasure`. -/
theorem HasLaw.nullSingletonClass_map_bridgeQuad (hB : HasLaw B stdBrownianBridgeMeasure P)
    (hpos : μ_w (Set.Ioo (0 : ℝ) 1) ≠ 0) :
    NullSingletonClass (P.map (fun ω ↦ bridgeQuad μ_w (B ω))) :=
  map_comp_eq_of_continuous hB (continuous_bridgeQuad μ_w) ▸
    PaperLib.ProbabilityTheory.nullSingletonClass_map_bridgeQuad hpos

/-- Transfer of `continuous_cdf_map_bridgeQuad` to any `B` with law
`stdBrownianBridgeMeasure`. -/
theorem HasLaw.continuous_cdf_map_bridgeQuad (hB : HasLaw B stdBrownianBridgeMeasure P)
    (hpos : μ_w (Set.Ioo (0 : ℝ) 1) ≠ 0) :
    Continuous (cdf (P.map (fun ω ↦ bridgeQuad μ_w (B ω)))) :=
  map_comp_eq_of_continuous hB (continuous_bridgeQuad μ_w) ▸
    PaperLib.ProbabilityTheory.continuous_cdf_map_bridgeQuad hpos

/-- Transfer of `nullSingletonClass_map_bridgeDriftQuad` to any `B` with law
`stdBrownianBridgeMeasure`. -/
theorem HasLaw.nullSingletonClass_map_bridgeDriftQuad (hB : HasLaw B stdBrownianBridgeMeasure P)
    (hpos : μ_w (Set.Ioo (0 : ℝ) 1) ≠ 0) {w : ℝ → ℝ}
    (hw : MemLp w 2 (μ_w.restrict (Set.Ioo (0 : ℝ) 1))) (c : ℝ) :
    NullSingletonClass (P.map (fun ω ↦ bridgeDriftQuad μ_w w c (B ω))) :=
  map_comp_eq_of_continuous hB (continuous_bridgeDriftQuad hw c) ▸
    PaperLib.ProbabilityTheory.nullSingletonClass_map_bridgeDriftQuad hpos hw c

/-- Transfer of `continuous_cdf_map_bridgeDriftQuad` to any `B` with law
`stdBrownianBridgeMeasure`. -/
theorem HasLaw.continuous_cdf_map_bridgeDriftQuad (hB : HasLaw B stdBrownianBridgeMeasure P)
    (hpos : μ_w (Set.Ioo (0 : ℝ) 1) ≠ 0) {w : ℝ → ℝ}
    (hw : MemLp w 2 (μ_w.restrict (Set.Ioo (0 : ℝ) 1))) (c : ℝ) :
    Continuous (cdf (P.map (fun ω ↦ bridgeDriftQuad μ_w w c (B ω)))) :=
  map_comp_eq_of_continuous hB (continuous_bridgeDriftQuad hw c) ▸
    PaperLib.ProbabilityTheory.continuous_cdf_map_bridgeDriftQuad hpos hw c

/-- Transfer of `strictMonoOn_cdf_map_bridgeQuad` to any `B` with law
`stdBrownianBridgeMeasure`. -/
theorem HasLaw.strictMonoOn_cdf_map_bridgeQuad (hB : HasLaw B stdBrownianBridgeMeasure P)
    (hpos : μ_w (Set.Ioo (0 : ℝ) 1) ≠ 0) :
    StrictMonoOn (cdf (P.map (fun ω ↦ bridgeQuad μ_w (B ω)))) (Set.Ici 0) :=
  map_comp_eq_of_continuous hB (continuous_bridgeQuad μ_w) ▸
    PaperLib.ProbabilityTheory.strictMonoOn_cdf_map_bridgeQuad hpos

/-- Transfer of `cdf_map_bridgeQuad_quantile` to any `B` with law `stdBrownianBridgeMeasure`. -/
theorem HasLaw.cdf_map_bridgeQuad_quantile (hB : HasLaw B stdBrownianBridgeMeasure P)
    (hpos : μ_w (Set.Ioo (0 : ℝ) 1) ≠ 0) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let ν := P.map (fun ω ↦ bridgeQuad μ_w (B ω))
    0 < ν.quantile (1 - α) ∧ cdf ν (ν.quantile (1 - α)) = 1 - α ∧
      ∀ c : ℝ, cdf ν c = 1 - α ↔ c = ν.quantile (1 - α) :=
  map_comp_eq_of_continuous hB (continuous_bridgeQuad μ_w) ▸
    PaperLib.ProbabilityTheory.cdf_map_bridgeQuad_quantile hpos hα

end ShiftedQuadraticTransfers

end ShiftedQuadraticRegularity

/-! ### 3. Banach-Space Gaussianity and Linear Functionals of the Brownian Bridge -/

section LinearBridgeFunctionals

/-- **Banach-space Gaussianity of `stdBrownianBridgeMeasure`**: every continuous linear functional
on `C(unitInterval, ℝ)` has a real Gaussian distribution under `stdBrownianBridgeMeasure`. -/
instance isGaussian_stdBrownianBridgeMeasure :
    IsGaussian (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) := by
  classical
  let P₀ : Measure C(unitInterval, ℝ) := stdBrownianBridgeMeasure
  refine isGaussian_of_map_eq_gaussianReal fun L ↦ ?_
  let Ln : ℕ → C(unitInterval, ℝ) → ℝ := fun n γ ↦ L (bernsteinApproximation n γ)
  have hLn_eq : ∀ n (γ : C(unitInterval, ℝ)),
      Ln n γ = ∑ k : Fin (n + 1), L (bernstein n k) * γ (bernstein.z k) := fun n γ ↦ by
    dsimp only [Ln, bernsteinApproximation]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsmul : bernstein n k • ContinuousMap.const unitInterval (γ (bernstein.z k)) =
        γ (bernstein.z k) • bernstein n k := by ext x; simp [mul_comm]
    rw [hsmul, L.map_smul, smul_eq_mul, mul_comm]
  have hLn_gauss : ∀ n, HasGaussianLaw (Ln n) P₀ := fun n ↦ by
    let In : Finset unitInterval := Finset.univ.image (bernstein.z (n := n))
    let Kn : (In → ℝ) →L[ℝ] ℝ :=
      ∑ k : Fin (n + 1), L (bernstein n k) • ContinuousLinearMap.proj (R := ℝ)
        ⟨bernstein.z k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
    have hcomp : Ln n = Kn ∘ fun γ ↦ In.restrict (fun t ↦ γ t) := by
      ext γ; rw [hLn_eq]; simp [Kn, In]
    rw [hcomp]
    exact (isGaussianProcess_eval_stdBrownianBridgeMeasure.hasGaussianLaw In).map Kn
  have hLn_mean : ∀ n, P₀[Ln n] = 0 := fun n ↦ by
    simp_rw [hLn_eq n]
    rw [integral_finsetSum _ fun k _ ↦
      ((isGaussianProcess_eval_stdBrownianBridgeMeasure.hasGaussianLaw_eval
        (bernstein.z k)).integrable.const_mul _)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [integral_const_mul, integral_eval_stdBrownianBridgeMeasure, mul_zero]
  let vn : ℕ → ℝ≥0 := fun n ↦ (Var[Ln n; P₀]).toNNReal
  have hLn_map : ∀ n, P₀.map (Ln n) = gaussianReal 0 (vn n) := fun n ↦ by
    rw [(hLn_gauss n).map_eq_gaussianReal, hLn_mean n]
  have htd : TendstoInDistribution Ln atTop L (fun _ ↦ P₀) P₀ :=
    tendstoInDistribution_of_ae_tendsto (fun n ↦ (hLn_gauss n).aemeasurable)
      L.continuous.measurable.aemeasurable
      (Eventually.of_forall fun γ ↦
        (L.continuous.tendsto γ).comp (bernsteinApproximation_uniform γ))
  have hcf_lim : ∀ t : ℝ,
      Tendsto (fun n ↦ charFun (P₀.map (Ln n)) t) atTop (𝓝 (charFun (P₀.map L) t)) :=
    htd.tendsto_charFun
  have : IsProbabilityMeasure (P₀.map L) := isProb_map L.continuous.aemeasurable
  have hcf0 : (1 / 2 : ℝ) < (charFun (P₀.map L) 0).re := by simp; norm_num
  have hcont_re : Continuous (fun t : ℝ ↦ (charFun (P₀.map L) t).re) :=
    Complex.continuous_re.comp continuous_charFun
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.mem_nhds_iff.mp (hcont_re.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hcf0))
  let t₀ : ℝ := δ / 2
  have ht₀_pos : 0 < t₀ := half_pos hδ_pos
  have hr₀_gt : 1 / 2 < (charFun (P₀.map L) t₀).re := hδ_ball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]; exact half_lt_self hδ_pos
  let r₀ : ℝ := (charFun (P₀.map L) t₀).re
  have hr₀_pos : 0 < r₀ := by linarith
  have hexp_lim : Tendsto (fun n ↦ Real.exp (-(vn n : ℝ) * t₀ ^ 2 / 2)) atTop (𝓝 r₀) := by
    refine ((Complex.continuous_re.tendsto _).comp (hcf_lim t₀)).congr fun n ↦ ?_
    change (charFun (P₀.map (Ln n)) t₀).re = Real.exp (-(vn n : ℝ) * t₀ ^ 2 / 2)
    rw [hLn_map n, charFun_gaussianReal]
    have harg : (t₀ : ℂ) * (0 : ℝ) * Complex.I - (vn n : ℂ) * (t₀ : ℂ) ^ 2 / 2 =
        ((-(vn n : ℝ) * t₀ ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [harg, ← Complex.ofReal_exp, Complex.ofReal_re]
  have hr₀_le_one : r₀ ≤ 1 := le_of_tendsto hexp_lim (Eventually.of_forall fun n ↦ by
    rw [Real.exp_le_one_iff]; nlinarith [NNReal.coe_nonneg (vn n), sq_nonneg t₀])
  let v_lim : ℝ := -2 / t₀ ^ 2 * Real.log r₀
  have hv_lim_nonneg : 0 ≤ v_lim :=
    mul_nonneg_of_nonpos_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_pos_of_pos ht₀_pos).le)
      (Real.log_nonpos hr₀_pos.le hr₀_le_one)
  have hvn_lim : Tendsto (fun n ↦ (vn n : ℝ)) atTop (𝓝 v_lim) := by
    refine (((Real.continuousAt_log hr₀_pos.ne').tendsto.comp hexp_lim).const_mul
      (-2 / t₀ ^ 2)).congr fun n ↦ ?_
    change -2 / t₀ ^ 2 * Real.log (Real.exp (-(vn n : ℝ) * t₀ ^ 2 / 2)) = (vn n : ℝ)
    rw [Real.log_exp]; field_simp [ht₀_pos.ne']
  refine ⟨0, v_lim.toNNReal, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  have hcont_exp :
      Continuous (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (0 : ℝ) * Complex.I -
        (x : ℂ) * (t : ℂ) ^ 2 / 2)) := by fun_prop
  have hcf_target :
      Tendsto (fun n ↦ charFun (P₀.map (Ln n)) t) atTop
        (𝓝 (charFun (gaussianReal 0 v_lim.toNNReal) t)) := by
    rw [charFun_gaussianReal, Real.coe_toNNReal v_lim hv_lim_nonneg]
    refine ((hcont_exp.tendsto v_lim).comp hvn_lim).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [hLn_map n, charFun_gaussianReal]
  exact tendsto_nhds_unique (hcf_lim t) hcf_target

/-- **Double-integral covariance variance** of `bridgeLinear μ_w ψ` under the Brownian bridge. -/
def bridgeLinearVar (μ_w : Measure ℝ) (ψ : ℝ → ℝ) : ℝ :=
  ∫ u₁ in Set.Ioo (0 : ℝ) 1,
    ∫ u₂ in Set.Ioo (0 : ℝ) 1, (min u₁ u₂ - u₁ * u₂) * ψ u₁ * ψ u₂ ∂μ_w ∂μ_w

/-- Definitional unfolding of `bridgeLinearVar`. -/
theorem bridgeLinearVar_def (μ_w : Measure ℝ) (ψ : ℝ → ℝ) :
    bridgeLinearVar μ_w ψ =
      ∫ u₁ in Set.Ioo (0 : ℝ) 1,
        ∫ u₂ in Set.Ioo (0 : ℝ) 1, (min u₁ u₂ - u₁ * u₂) * ψ u₁ * ψ u₂ ∂μ_w ∂μ_w := by rfl

section LinearBridgeGaussian

variable {μ_w : Measure ℝ} [IsFiniteMeasure (μ_w.restrict (Set.Ioo (0 : ℝ) 1))] {ψ : ℝ → ℝ}

/-- **Zero expectation of `bridgeLinear`** under `stdBrownianBridgeMeasure`. -/
theorem integral_bridgeLinear_eq_zero (hψ : IntegrableOn ψ (Set.Ioo (0 : ℝ) 1) μ_w) :
    ∫ γ, bridgeLinear μ_w ψ γ ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) = 0 := by
  let P₀ : Measure C(unitInterval, ℝ) := stdBrownianBridgeMeasure
  let μ_r : Measure ℝ := μ_w.restrict (Set.Ioo (0 : ℝ) 1)
  have hnorm1 : Integrable (fun γ : C(unitInterval, ℝ) ↦ ‖γ‖) P₀ :=
    (IsGaussian.memLp_id P₀ 1 (by simp)).integrable le_rfl |>.norm
  have hprod_int :
      Integrable (fun p : C(unitInterval, ℝ) × ℝ ↦ evalBridgeReal p.1 p.2 * ψ p.2)
        (P₀.prod μ_r) := by
    refine (hnorm1.mul_prod hψ.norm).mono'
      (continuous_evalBridgeReal_uncurry.aestronglyMeasurable.mul
        hψ.aestronglyMeasurable.comp_snd)
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_evalBridgeReal_le_norm p.1 p.2) (abs_nonneg _)
  change ∫ γ, (∫ u, evalBridgeReal γ u * ψ u ∂μ_r) ∂P₀ = 0
  rw [integral_integral_swap hprod_int]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only [Pi.zero_apply]; rw [integral_mul_const]
  simp_rw [evalBridgeReal_def]; rw [integral_eval_stdBrownianBridgeMeasure, zero_mul]

/-- **Double-integral variance formula for `bridgeLinear`** under `stdBrownianBridgeMeasure`. -/
theorem variance_bridgeLinear_eq (hψ : IntegrableOn ψ (Set.Ioo (0 : ℝ) 1) μ_w) :
    Var[bridgeLinear μ_w ψ; (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))] =
      bridgeLinearVar μ_w ψ := by
  let P₀ : Measure C(unitInterval, ℝ) := stdBrownianBridgeMeasure
  let μ_r : Measure ℝ := μ_w.restrict (Set.Ioo (0 : ℝ) 1)
  rw [variance_of_integral_eq_zero (continuous_bridgeLinear hψ).measurable.aemeasurable
    (integral_bridgeLinear_eq_zero hψ)]
  have hnorm2 : Integrable (fun γ : C(unitInterval, ℝ) ↦ ‖γ‖ ^ 2) P₀ :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp
      (IsGaussian.memLp_id P₀ 2 (by simp))
  have hψ2 : Integrable (fun q : ℝ × ℝ ↦ ‖ψ q.1‖ * ‖ψ q.2‖) (μ_r.prod μ_r) :=
    hψ.norm.mul_prod hψ.norm
  have heval_pair_cont : Continuous (fun p : C(unitInterval, ℝ) × (ℝ × ℝ) ↦
      evalBridgeReal p.1 p.2.1 * evalBridgeReal p.1 p.2.2) :=
    (continuous_evalBridgeReal_uncurry.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).mul
      (continuous_evalBridgeReal_uncurry.comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  have hψ_pair_meas := hψ.aestronglyMeasurable.comp_fst.mul hψ.aestronglyMeasurable.comp_snd
  have htriple_int : Integrable (fun p : C(unitInterval, ℝ) × (ℝ × ℝ) ↦
      (evalBridgeReal p.1 p.2.1 * evalBridgeReal p.1 p.2.2) * (ψ p.2.1 * ψ p.2.2))
      (P₀.prod (μ_r.prod μ_r)) :=
    (hnorm2.mul_prod hψ2).mono'
      (heval_pair_cont.aestronglyMeasurable.mul hψ_pair_meas.comp_snd)
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs, sq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (abs_evalBridgeReal_le_norm p.1 p.2.1)
          (abs_evalBridgeReal_le_norm p.1 p.2.2) (abs_nonneg _) (norm_nonneg _))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
  have hsq_eq (γ : C(unitInterval, ℝ)) : (bridgeLinear μ_w ψ γ) ^ 2 =
      ∫ q : ℝ × ℝ, (evalBridgeReal γ q.1 * evalBridgeReal γ q.2) * (ψ q.1 * ψ q.2)
        ∂(μ_r.prod μ_r) := by
    rw [sq, bridgeLinear_def, ← integral_prod_mul (μ := μ_r) (ν := μ_r)
      (fun u ↦ evalBridgeReal γ u * ψ u) (fun u ↦ evalBridgeReal γ u * ψ u)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  let clamp (u : ℝ) : ℝ := (Set.projIcc 0 1 zero_le_one u : ℝ)
  have hclamp : Continuous clamp :=
    continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one))
  let K : ℝ × ℝ → ℝ := fun q ↦ min (clamp q.1) (clamp q.2) - clamp q.1 * clamp q.2
  have hK_cont : Continuous K :=
    ((hclamp.comp continuous_fst).min (hclamp.comp continuous_snd)).sub
      ((hclamp.comp continuous_fst).mul (hclamp.comp continuous_snd))
  have hK_le : ∀ q : ℝ × ℝ, |K q| ≤ 1 := fun q ↦ by
    let t₁ := Set.projIcc 0 1 zero_le_one q.1
    let t₂ := Set.projIcc 0 1 zero_le_one q.2
    have hnn : 0 ≤ min (t₁ : ℝ) (t₂ : ℝ) - (t₁ : ℝ) * (t₂ : ℝ) := by
      rcases le_total (t₁ : ℝ) (t₂ : ℝ) with h | h
      · rw [min_eq_left h]; nlinarith [t₁.2.1, t₂.2.2]
      · rw [min_eq_right h]; nlinarith [t₂.2.1, t₁.2.2]
    change |min (t₁ : ℝ) (t₂ : ℝ) - (t₁ : ℝ) * (t₂ : ℝ)| ≤ 1
    rw [abs_of_nonneg hnn]
    nlinarith [min_le_left (t₁ : ℝ) (t₂ : ℝ), t₁.2.2, mul_nonneg t₁.2.1 t₂.2.1]
  have heval_cov (u₁ u₂ : ℝ) : ∫ γ, evalBridgeReal γ u₁ * evalBridgeReal γ u₂ ∂P₀ = K (u₁, u₂) := by
    let t₁ : unitInterval := Set.projIcc 0 1 zero_le_one u₁
    let t₂ : unitInterval := Set.projIcc 0 1 zero_le_one u₂
    have hcov := covariance_eq_sub
      (isGaussianProcess_eval_stdBrownianBridgeMeasure.hasGaussianLaw_eval t₁).memLp_two
      (isGaussianProcess_eval_stdBrownianBridgeMeasure.hasGaussianLaw_eval t₂).memLp_two
    rw [covariance_eval_stdBrownianBridgeMeasure t₁ t₂, integral_eval_stdBrownianBridgeMeasure t₁,
      integral_eval_stdBrownianBridgeMeasure t₂, mul_zero, sub_zero] at hcov
    exact hcov.symm
  have hpair_int : Integrable (fun q : ℝ × ℝ ↦ K q * (ψ q.1 * ψ q.2)) (μ_r.prod μ_r) :=
    hψ2.mono' (hK_cont.aestronglyMeasurable.mul hψ_pair_meas) (Eventually.of_forall fun q ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (hK_le q)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (one_mul _))
  calc
    (∫ γ, (bridgeLinear μ_w ψ γ) ^ 2 ∂P₀)
        = ∫ γ, (∫ q : ℝ × ℝ, (evalBridgeReal γ q.1 * evalBridgeReal γ q.2) * (ψ q.1 * ψ q.2)
            ∂(μ_r.prod μ_r)) ∂P₀ := by simp_rw [hsq_eq]
    _ = ∫ q : ℝ × ℝ, (∫ γ, (evalBridgeReal γ q.1 * evalBridgeReal γ q.2) * (ψ q.1 * ψ q.2) ∂P₀)
          ∂(μ_r.prod μ_r) := integral_integral_swap htriple_int
    _ = ∫ q : ℝ × ℝ, K q * (ψ q.1 * ψ q.2) ∂(μ_r.prod μ_r) :=
          integral_congr_ae (Eventually.of_forall fun q ↦ by
            dsimp only; rw [integral_mul_const, heval_cov q.1 q.2])
    _ = ∫ u₁, ∫ u₂, K (u₁, u₂) * (ψ u₁ * ψ u₂) ∂μ_r ∂μ_r := integral_prod _ hpair_int
    _ = bridgeLinearVar μ_w ψ := by
          rw [bridgeLinearVar_def]
          refine setIntegral_congr_fun measurableSet_Ioo fun u₁ hu₁ ↦
            setIntegral_congr_fun measurableSet_Ioo fun u₂ hu₂ ↦ ?_
          dsimp only [K, clamp]
          rw [Set.projIcc_of_mem zero_le_one ⟨hu₁.1.le, hu₁.2.le⟩,
            Set.projIcc_of_mem zero_le_one ⟨hu₂.1.le, hu₂.2.le⟩]
          ring

/-- Nonnegativity of `bridgeLinearVar μ_w ψ`. -/
theorem bridgeLinearVar_nonneg (hψ : IntegrableOn ψ (Set.Ioo (0 : ℝ) 1) μ_w) :
    0 ≤ bridgeLinearVar μ_w ψ := by
  rw [← variance_bridgeLinear_eq hψ]; exact variance_nonneg _ _

/-- **Centered Gaussian law of linear Brownian bridge functionals**. -/
theorem hasLaw_bridgeLinear (hψ : IntegrableOn ψ (Set.Ioo (0 : ℝ) 1) μ_w) :
    HasLaw (bridgeLinear μ_w ψ)
      (gaussianReal 0 ⟨bridgeLinearVar μ_w ψ, bridgeLinearVar_nonneg hψ⟩)
      stdBrownianBridgeMeasure := by
  let P₀ : Measure C(unitInterval, ℝ) := stdBrownianBridgeMeasure
  let L : C(unitInterval, ℝ) →L[ℝ] ℝ := bridgeLinearCLM hψ
  refine ⟨(continuous_bridgeLinear hψ).measurable.aemeasurable, ?_⟩
  have hmap := IsGaussian.map_eq_gaussianReal (μ := P₀) L
  have hcoe : (L : C(unitInterval, ℝ) → ℝ) = bridgeLinear μ_w ψ := rfl
  rw [hcoe, integral_bridgeLinear_eq_zero hψ, variance_bridgeLinear_eq hψ] at hmap
  rw [hmap]; congr 1; ext; exact Real.coe_toNNReal _ (bridgeLinearVar_nonneg hψ)

section LinearBridgeTransfers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Ω → C(unitInterval, ℝ)}

/-- Transfer of `hasLaw_bridgeLinear` to any `B` with law `stdBrownianBridgeMeasure`. -/
theorem HasLaw.hasLaw_bridgeLinear (hB : HasLaw B stdBrownianBridgeMeasure P)
    (hψ : IntegrableOn ψ (Set.Ioo (0 : ℝ) 1) μ_w) :
    HasLaw (fun ω ↦ bridgeLinear μ_w ψ (B ω))
      (gaussianReal 0 ⟨bridgeLinearVar μ_w ψ, bridgeLinearVar_nonneg hψ⟩) P :=
  (PaperLib.ProbabilityTheory.hasLaw_bridgeLinear hψ).fun_comp hB

/-- Transfer of `integral_bridgeLinear_eq_zero` to any `B` with law `stdBrownianBridgeMeasure`. -/
theorem HasLaw.integral_bridgeLinear_eq_zero (hB : HasLaw B stdBrownianBridgeMeasure P)
    (hψ : IntegrableOn ψ (Set.Ioo (0 : ℝ) 1) μ_w) :
    ∫ ω, bridgeLinear μ_w ψ (B ω) ∂P = 0 := by
  change P[bridgeLinear μ_w ψ ∘ B] = 0
  rw [hB.integral_comp (continuous_bridgeLinear hψ).aestronglyMeasurable]
  exact PaperLib.ProbabilityTheory.integral_bridgeLinear_eq_zero hψ

/-- Transfer of `variance_bridgeLinear_eq` to any `B` with law `stdBrownianBridgeMeasure`. -/
theorem HasLaw.variance_bridgeLinear_eq (hB : HasLaw B stdBrownianBridgeMeasure P)
    (hψ : IntegrableOn ψ (Set.Ioo (0 : ℝ) 1) μ_w) :
    Var[fun ω ↦ bridgeLinear μ_w ψ (B ω); P] = bridgeLinearVar μ_w ψ := by
  let v : ℝ≥0 := ⟨bridgeLinearVar μ_w ψ, bridgeLinearVar_nonneg hψ⟩
  have hlaw : HasLaw (fun ω ↦ bridgeLinear μ_w ψ (B ω)) (gaussianReal 0 v) P :=
    HasLaw.hasLaw_bridgeLinear hB hψ
  rw [hlaw.variance_eq, variance_id_gaussianReal]; rfl

end LinearBridgeTransfers

end LinearBridgeGaussian

end LinearBridgeFunctionals

/-! ### 4. Intended-Domain Cramér–von Mises Witness and Zero-Measure Sharpness -/

section BenchmarkWitnesses

/-- **Cramér–von Mises Lebesgue witness and zero-measure sharpness**:
under `volume` on `Set.Ioo (0 : ℝ) 1`, `bridgeQuad volume` has an atomless law with strictly
positive `0.95`-quantile and `bridgeLinear volume 1` follows `gaussianReal 0 (1 / 12)`, whereas
`bridgeQuad 0` maps `stdBrownianBridgeMeasure` to `Measure.dirac 0` and fails
`NullSingletonClass`. -/
private theorem cramerVonMises_and_zero_measure_witnesses :
    NullSingletonClass
        ((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map (bridgeQuad volume)) ∧
      0 < ((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map
        (bridgeQuad volume)).quantile (19 / 20) ∧
      bridgeLinearVar volume (fun _ ↦ 1) = 1 / 12 ∧
      HasLaw (bridgeLinear volume (fun _ ↦ 1))
        (gaussianReal 0 ⟨1 / 12, by norm_num⟩) stdBrownianBridgeMeasure ∧
      ¬ NullSingletonClass
        ((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map (bridgeQuad 0)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; simp⟩
  have hpos : (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1) ≠ 0 := by rw [Real.volume_Ioo]; norm_num
  have hns := nullSingletonClass_map_bridgeQuad (μ_w := volume) hpos
  have hquant := (cdf_map_bridgeQuad_quantile (μ_w := volume) hpos
    (α := 1 / 20) ⟨by norm_num, by norm_num⟩).1
  rw [show (1 : ℝ) - 1 / 20 = 19 / 20 by norm_num] at hquant
  have hvar : bridgeLinearVar volume (fun _ ↦ 1) = 1 / 12 := by
    rw [bridgeLinearVar_def]
    have dinner : ∀ u₁ ∈ Set.Ioo (0 : ℝ) 1,
        ∫ u₂ in Set.Ioo (0 : ℝ) 1, (min u₁ u₂ - u₁ * u₂) * 1 * 1 = u₁ * (1 - u₁) / 2 := by
      intro u₁ hu₁; simp only [mul_one]
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one]
      have hci : ∀ a b : ℝ, IntervalIntegrable (fun u₂ : ℝ ↦ min u₁ u₂ - u₁ * u₂) volume a b :=
        fun a b ↦ ((continuous_const.min continuous_id).sub
          (continuous_const.mul continuous_id)).intervalIntegrable a b
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals (hci 0 u₁) (hci u₁ 1)).symm
      have hleft : (∫ u₂ in (0 : ℝ)..u₁, (min u₁ u₂ - u₁ * u₂)) =
          ∫ u₂ in (0 : ℝ)..u₁, (1 - u₁) * u₂ := by
        refine intervalIntegral.integral_congr fun u₂ hu₂ ↦ ?_
        rw [Set.uIcc_of_le hu₁.1.le] at hu₂; rw [min_eq_right hu₂.2]; ring
      have hright : (∫ u₂ in u₁..1, (min u₁ u₂ - u₁ * u₂)) =
          ∫ u₂ in u₁..1, (u₁ - u₁ * u₂) := by
        refine intervalIntegral.integral_congr fun u₂ hu₂ ↦ ?_
        rw [Set.uIcc_of_le hu₁.2.le] at hu₂; rw [min_eq_left hu₂.1]
      have hp1 : ∀ x ∈ Set.uIcc (0 : ℝ) u₁, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := fun x _ ↦
        ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
      have hp2 : ∀ x ∈ Set.uIcc u₁ 1,
          HasDerivAt (fun t : ℝ ↦ u₁ * t - u₁ * t ^ 2 / 2) (u₁ - u₁ * x) x := fun x _ ↦
        (((hasDerivAt_id x).const_mul u₁).sub
          (((hasDerivAt_pow 2 x).const_mul u₁).div_const 2)).congr_deriv (by ring)
      rw [hsplit, hleft, hright, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hp1 (continuous_id.intervalIntegrable _ _),
        intervalIntegral.integral_eq_sub_of_hasDerivAt hp2
          ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo dinner,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hp : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t ^ 2 / 4 - t ^ 3 / 6) (x * (1 - x) / 2) x := fun x _ ↦
      (((hasDerivAt_pow 2 x).div_const 4).sub
        ((hasDerivAt_pow 3 x).div_const 6)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hp
      (((continuous_id.mul (continuous_const.sub continuous_id)).div_const 2).intervalIntegrable
        _ _)]
    norm_num
  have h1_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo (0 : ℝ) 1) volume :=
    integrable_const 1
  have hlaw := hasLaw_bridgeLinear h1_int
  have hv_eq :
      gaussianReal 0 ⟨bridgeLinearVar volume (fun _ ↦ 1), bridgeLinearVar_nonneg h1_int⟩ =
        gaussianReal 0 ⟨1 / 12, by norm_num⟩ := by
    congr 1; ext; exact hvar
  have hnot_ns :
      ¬ NullSingletonClass
        ((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map (bridgeQuad 0)) := by
    intro hbad
    have hbq0 : bridgeQuad 0 = fun _ : C(unitInterval, ℝ) ↦ (0 : ℝ) := by
      ext γ; simp [bridgeQuad_def]
    have hsing := @measure_singleton ℝ _
      ((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map (bridgeQuad 0)) hbad 0
    rw [hbq0, Measure.map_const, measure_univ, one_smul,
      Measure.dirac_apply_of_mem (Set.mem_singleton 0)] at hsing
    exact one_ne_zero hsing
  exact ⟨hns, hquant, hvar, hv_eq ▸ hlaw, hnot_ns⟩

end BenchmarkWitnesses

end PaperLib.ProbabilityTheory
