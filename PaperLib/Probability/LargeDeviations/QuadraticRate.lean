module

public import PaperLib.Probability.LargeDeviations.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.CovarianceBilin
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Quadratic Rate Functionals, Scaled Sample Means, and Local Exponential Asymptotics

Rate-function transfer along closed topological embeddings and the analytic infrastructure for
finite-dimensional Euclidean moderate deviation principles:

1. **Closed-embedding transfer**: `IsGoodRateFunction.comp_isClosedEmbedding` and
   `HasLDP.of_isClosedEmbedding_map`.
2. **Quadratic Legendre–Fenchel rate and scaled sample means**:
   `quadraticRate μ x := ⨆ θ, ENNReal.ofReal (⟪θ, x⟫_ℝ - (1 / 2) * Var[⟪θ, ·⟫_ℝ; μ])` and
   `scaledSampleMean a n x := Real.sqrt ((n + 1) / a n) • ((n + 1)⁻¹ • ∑ i, x i)`, with
   lower semicontinuity, convexity, translation invariance, goodness, zero-locus characterization,
   and spectral attainment of `∫ y, ⟪θ₀, y⟫_ℝ • y ∂μ = x` even for singular covariance operators.
3. **Local exponential integrability and second-order MGF/CGF asymptotics**:
   uniform radial exponential integrability on a neighborhood of `0`, quadratic MGF/CGF expansion
   `Real.log (∫ exp (ε n * ⟪θ, y⟫_ℝ) ∂μ) / (ε n)^2 → (1 / 2) * Var[⟪θ, ·⟫_ℝ; μ]`, tilted
   scaled mean convergence `(ε n)⁻¹ • ∫ y ∂(μ.tilted (ε n * ⟪θ, ·⟫_ℝ)) → ∫ ⟪θ, y⟫_ℝ • y ∂μ`,
   and uniform tilted second-moment bounds.

## Main declarations

- `TauCeti.Probability.IsGoodRateFunction.comp_isClosedEmbedding`,
  `TauCeti.Probability.HasLDP.of_isClosedEmbedding_map`
- `ProbabilityTheory.quadraticRate`, `ProbabilityTheory.scaledSampleMean`,
  `ProbabilityTheory.lowerSemicontinuous_quadraticRate`,
  `ProbabilityTheory.convexOn_quadraticRate`,
  `ProbabilityTheory.quadraticRate_map_sub_const`,
  `ProbabilityTheory.isGoodRateFunction_quadraticRate`,
  `ProbabilityTheory.exists_dual_eq_and_quadraticRate_eq`,
  `ProbabilityTheory.quadraticRate_eq_zero_iff`
- `ProbabilityTheory.integrable_exp_mul_norm_of_zero_mem_interior`,
  `ProbabilityTheory.tendsto_cgf_div_sq`,
  `ProbabilityTheory.tendsto_inv_smul_integral_tilted`,
  `ProbabilityTheory.integral_norm_sq_tilted_le`
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal InnerProductSpace ProbabilityTheory

namespace TauCeti.Probability

/-! ### 1. Closed-embedding transfer for rate goodness and full LDPs -/

section ClosedEmbeddingTransfer

variable {ι E F : Type*}

/-- Pulling back a good rate function along a closed topological embedding preserves goodness. -/
theorem IsGoodRateFunction.comp_isClosedEmbedding [TopologicalSpace E] [TopologicalSpace F]
    {e : F → E} (he : IsClosedEmbedding e) {I : E → ℝ≥0∞} (hI : IsGoodRateFunction I) :
    IsGoodRateFunction (I ∘ e) := by
  refine ⟨hI.lowerSemicontinuous.comp he.continuous, fun α hα ↦ ?_⟩
  simpa [Function.comp_def, Set.preimage] using
    he.isCompact_preimage (hI.isCompact_sublevel α hα)

/-- Pulling back a full LDP along a measurable closed embedding when the ambient rate is `∞`
outside `Set.range e`. -/
theorem HasLDP.of_isClosedEmbedding_map [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [TopologicalSpace F] [MeasurableSpace F]
    {l : Filter ι} {ε : ι → ℝ≥0} {e : F → E} (he : IsClosedEmbedding e) (hm : Measurable e)
    {ν : ι → Measure F} {I : E → ℝ≥0∞}
    (hLDP : HasLDP l ε (fun i ↦ (ν i).map e) I) (hI_out : ∀ x ∉ Set.range e, I x = ∞) :
    HasLDP l ε ν (I ∘ e) := by
  refine ⟨hLDP.lowerSemicontinuous.comp he.continuous, fun G hG ↦ ?_, fun C hC ↦ ?_⟩
  · obtain ⟨U, hU, rfl⟩ := he.isInducing.isOpen_iff.mp hG
    have h_eq : (⨅ x ∈ U, I x) = ⨅ y ∈ e ⁻¹' U, (I ∘ e) y := by
      refine le_antisymm ?_ ?_
      · exact le_iInf₂ fun y hy ↦ iInf₂_le (e y) hy
      · refine le_iInf₂ fun x hx ↦ ?_
        by_cases hx_mem : x ∈ Set.range e
        · rcases hx_mem with ⟨y, rfl⟩
          exact iInf₂_le y hx
        · rw [hI_out x hx_mem]
          exact le_top
    have h_meas : ∀ i, ((ν i).map e) U = ν i (e ⁻¹' U) := fun i ↦
      Measure.map_apply hm hU.measurableSet
    simpa only [h_eq, h_meas] using hLDP.lower_bound U hU
  · have hC_closed : IsClosed (e '' C) := he.isClosedMap C hC
    have h_eq : (⨅ x ∈ e '' C, I x) = ⨅ y ∈ C, (I ∘ e) y := by
      refine le_antisymm ?_ ?_
      · exact le_iInf₂ fun y hy ↦ iInf₂_le (e y) ⟨y, hy, rfl⟩
      · refine le_iInf₂ fun x hx ↦ ?_
        rcases hx with ⟨y, hy, rfl⟩
        exact iInf₂_le y hy
    have h_meas : ∀ i, ((ν i).map e) (e '' C) = ν i C := fun i ↦ by
      rw [Measure.map_apply hm hC_closed.measurableSet, he.injective.preimage_image]
    simpa only [h_eq, h_meas] using hLDP.upper_bound (e '' C) hC_closed

end ClosedEmbeddingTransfer

end TauCeti.Probability

open TauCeti.Probability

namespace ProbabilityTheory

/-! ### 2. Quadratic rate function and scaled sample means on inner product spaces -/

section QuadraticRateDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Quadratic Legendre–Fenchel rate functional associated to a measure `μ` on an inner product
space `E`:
`I(x) = sup_{θ ∈ E} (⟪θ, x⟫_ℝ - (1 / 2) * Var[⟪θ, ·⟫; μ])`. -/
def quadraticRate (μ : Measure E) (x : E) : ℝ≥0∞ :=
  ⨆ θ : E, ENNReal.ofReal (⟪θ, x⟫_ℝ - (1 / 2 : ℝ) * Var[fun y ↦ ⟪θ, y⟫_ℝ; μ])

/-- Definitional expansion of `quadraticRate`. -/
theorem quadraticRate_def (μ : Measure E) (x : E) :
    quadraticRate μ x =
      ⨆ θ : E, ENNReal.ofReal (⟪θ, x⟫_ℝ - (1 / 2 : ℝ) * Var[fun y ↦ ⟪θ, y⟫_ℝ; μ]) := rfl

/-- Pointwise variational lower bound for `quadraticRate`. -/
theorem le_quadraticRate (μ : Measure E) (θ x : E) :
    ENNReal.ofReal (⟪θ, x⟫_ℝ - (1 / 2 : ℝ) * Var[fun y ↦ ⟪θ, y⟫_ℝ; μ]) ≤ quadraticRate μ x :=
  le_iSup (fun η : E ↦ ENNReal.ofReal (⟪η, x⟫_ℝ - (1 / 2 : ℝ) * Var[fun y ↦ ⟪η, y⟫_ℝ; μ])) θ

/-- `quadraticRate μ` is lower semicontinuous. -/
theorem lowerSemicontinuous_quadraticRate (μ : Measure E) :
    LowerSemicontinuous (quadraticRate μ) := by
  refine lowerSemicontinuous_iSup fun θ ↦ Continuous.lowerSemicontinuous ?_
  exact ENNReal.continuous_ofReal.comp ((continuous_const.inner continuous_id).sub continuous_const)

/-- Convexity inequality for `quadraticRate μ` in `ℝ≥0∞` with `a + b = 1` in `ℝ≥0`. -/
theorem quadraticRate_combo_le (μ : Measure E) {a b : ℝ≥0} (hab : a + b = 1) (x y : E) :
    quadraticRate μ ((a : ℝ) • x + (b : ℝ) • y) ≤
      (a : ℝ≥0∞) * quadraticRate μ x + (b : ℝ≥0∞) * quadraticRate μ y := by
  rw [quadraticRate_def]; refine iSup_le fun θ ↦ ?_
  have habR : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have hsplit : ⟪θ, (a : ℝ) • x + (b : ℝ) • y⟫_ℝ - (1 / 2 : ℝ) * Var[fun u ↦ ⟪θ, u⟫_ℝ; μ] =
      (a : ℝ) * (⟪θ, x⟫_ℝ - (1 / 2 : ℝ) * Var[fun u ↦ ⟪θ, u⟫_ℝ; μ]) +
      (b : ℝ) * (⟪θ, y⟫_ℝ - (1 / 2 : ℝ) * Var[fun u ↦ ⟪θ, u⟫_ℝ; μ]) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    linear_combination ((1 / 2 : ℝ) * Var[fun u ↦ ⟪θ, u⟫_ℝ; μ]) * habR
  calc ENNReal.ofReal (⟪θ, (a : ℝ) • x + (b : ℝ) • y⟫_ℝ - (1 / 2 : ℝ) * Var[fun u ↦ ⟪θ, u⟫_ℝ; μ])
    _ ≤ ENNReal.ofReal ((a : ℝ) * (⟪θ, x⟫_ℝ - (1 / 2 : ℝ) * Var[fun u ↦ ⟪θ, u⟫_ℝ; μ])) +
          ENNReal.ofReal ((b : ℝ) * (⟪θ, y⟫_ℝ - (1 / 2 : ℝ) * Var[fun u ↦ ⟪θ, u⟫_ℝ; μ])) :=
        hsplit ▸ ENNReal.ofReal_add_le
    _ = (a : ℝ≥0∞) * ENNReal.ofReal (⟪θ, x⟫_ℝ - (1 / 2 : ℝ) * Var[fun u ↦ ⟪θ, u⟫_ℝ; μ]) +
          (b : ℝ≥0∞) * ENNReal.ofReal (⟪θ, y⟫_ℝ - (1 / 2 : ℝ) * Var[fun u ↦ ⟪θ, u⟫_ℝ; μ]) := by
        rw [ENNReal.ofReal_mul a.coe_nonneg, ENNReal.ofReal_mul b.coe_nonneg,
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    _ ≤ (a : ℝ≥0∞) * quadraticRate μ x + (b : ℝ≥0∞) * quadraticRate μ y := by
        gcongr <;> exact le_quadraticRate μ θ _

/-- `quadraticRate μ` is convex (`ConvexOn ℝ≥0 univ`). -/
theorem convexOn_quadraticRate (μ : Measure E) : ConvexOn ℝ≥0 univ (quadraticRate μ) :=
  ⟨convex_univ, fun _ _ _ _ _ _ _ _ hab ↦ by
    rw [ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
    exact quadraticRate_combo_le μ hab _ _⟩

/-- `quadraticRate μ` vanishes at `0`. -/
@[simp, grind =] theorem quadraticRate_zero (μ : Measure E) : quadraticRate μ 0 = 0 := by
  rw [quadraticRate_def]; refine le_antisymm (iSup_le fun θ ↦ ?_) bot_le
  simp only [inner_zero_right, zero_sub]
  exact (ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr
    (mul_nonneg (by norm_num) (variance_nonneg _ _)))).le

/-- Translation by a constant vector `m` leaves `quadraticRate` invariant for probability
measures. -/
theorem quadraticRate_map_sub_const [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsProbabilityMeasure μ] (m x : E) :
    quadraticRate (μ.map (fun y ↦ y - m)) x = quadraticRate μ x := by
  rw [quadraticRate_def, quadraticRate_def]
  refine iSup_congr fun θ ↦ ?_
  have hvar : Var[fun y ↦ ⟪θ, y⟫_ℝ; μ.map (fun y ↦ y - m)] = Var[fun y ↦ ⟪θ, y⟫_ℝ; μ] := by
    rw [variance_map (by fun_prop) (by fun_prop)]
    have hfun : ((fun y : E ↦ ⟪θ, y⟫_ℝ) ∘ (fun y ↦ y - m)) = fun y ↦ ⟪θ, y⟫_ℝ - ⟪θ, m⟫_ℝ := by
      ext y; simp [inner_sub_right]
    rw [hfun]
    exact variance_sub_const (by fun_prop) ⟪θ, m⟫_ℝ
  rw [hvar]

omit [MeasurableSpace E] in
/-- Moderately scaled empirical sample mean
`Real.sqrt ((n + 1 : ℝ) / a n) • (((n + 1 : ℝ))⁻¹ • ∑ i, x i)` of `n + 1` points in `E`. -/
def scaledSampleMean (a : ℕ → ℝ) (n : ℕ) (x : Fin (n + 1) → E) : E :=
  Real.sqrt ((n + 1 : ℝ) / a n) • (((n + 1 : ℝ))⁻¹ • ∑ i : Fin (n + 1), x i)

omit [MeasurableSpace E] in
/-- Definitional expansion of `scaledSampleMean`. -/
theorem scaledSampleMean_def (a : ℕ → ℝ) (n : ℕ) (x : Fin (n + 1) → E) :
    scaledSampleMean a n x =
      Real.sqrt ((n + 1 : ℝ) / a n) • (((n + 1 : ℝ))⁻¹ • ∑ i : Fin (n + 1), x i) := rfl

omit [MeasurableSpace E] in
/-- Continuity of `scaledSampleMean a n`. -/
theorem continuous_scaledSampleMean (a : ℕ → ℝ) (n : ℕ) :
    Continuous (scaledSampleMean (E := E) a n) := by
  rw [funext (scaledSampleMean_def (E := E) a n)]; fun_prop

/-- Measurability of `scaledSampleMean a n` under a Borel space. -/
theorem measurable_scaledSampleMean [BorelSpace E] [SecondCountableTopology E] (a : ℕ → ℝ) (n : ℕ) :
    Measurable (scaledSampleMean (E := E) a n) :=
  (continuous_scaledSampleMean a n).measurable

omit [MeasurableSpace E] in
/-- Inner product of `θ` with `scaledSampleMean a n x`. -/
@[simp, grind =] theorem inner_scaledSampleMean (a : ℕ → ℝ) (n : ℕ) (θ : E)
    (x : Fin (n + 1) → E) :
    ⟪θ, scaledSampleMean a n x⟫_ℝ =
      Real.sqrt ((n + 1 : ℝ) / a n) * (((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), ⟪θ, x i⟫_ℝ) := by
  rw [scaledSampleMean_def, inner_smul_right, inner_smul_right, inner_sum]

omit [MeasurableSpace E] in
/-- `scaledSampleMean` written as `Real.sqrt (((n + 1 : ℝ) * a n)⁻¹) • ∑ i, x i`. -/
theorem scaledSampleMean_eq_inv_sqrt_smul_sum {a : ℕ → ℝ} {n : ℕ} (ha : 0 ≤ a n)
    (x : Fin (n + 1) → E) :
    scaledSampleMean a n x =
      Real.sqrt (((n + 1 : ℝ) * a n)⁻¹) • ∑ i : Fin (n + 1), x i := by
  rw [scaledSampleMean_def, smul_smul]; congr 1
  have hn : (0 : ℝ) < n + 1 := by positivity
  calc Real.sqrt ((n + 1 : ℝ) / a n) * ((n + 1 : ℝ))⁻¹
      = Real.sqrt ((n + 1 : ℝ) / a n) * Real.sqrt (((n + 1 : ℝ) ^ 2)⁻¹) := by
          rw [Real.sqrt_inv, Real.sqrt_sq hn.le]
    _ = Real.sqrt (((n + 1 : ℝ) / a n) * (((n + 1 : ℝ) ^ 2)⁻¹)) := by
          rw [← Real.sqrt_mul (div_nonneg hn.le ha)]
    _ = Real.sqrt (((n + 1 : ℝ) * a n)⁻¹) := by
          congr 1; by_cases ha0 : a n = 0
          · simp [ha0]
          · field_simp [hn.ne', ha0]

end QuadraticRateDefs

section QuadraticRateSpectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
/-- On a finite-dimensional inner product space `E`, `quadraticRate μ` is unconditionally a good
rate function. -/
theorem isGoodRateFunction_quadraticRate (μ : Measure E) :
    IsGoodRateFunction (quadraticRate μ) := by
  refine ⟨lowerSemicontinuous_quadraticRate μ, fun α hα ↦ ?_⟩
  lift α to ℝ≥0 using hα
  let b := stdOrthonormalBasis ℝ E
  let d := Module.finrank ℝ E
  let R : ℝ := ∑ i : Fin d, ((α : ℝ) + (1 / 2 : ℝ) * Var[fun y ↦ ⟪b i, y⟫_ℝ; μ])
  refine (isCompact_closedBall (0 : E) R).of_isClosed_subset
    ((lowerSemicontinuous_quadraticRate μ).isClosed_preimage _) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm_le : ‖x‖ ≤ ∑ i : Fin d, |⟪b i, x⟫_ℝ| := by
    refine (sq_le_sq₀ (norm_nonneg x) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp ?_
    calc ‖x‖ ^ 2 = ∑ i : Fin d, ‖⟪b i, x⟫_ℝ‖ ^ 2 := by rw [← b.sum_sq_norm_inner_right]
      _ = ∑ i : Fin d, |⟪b i, x⟫_ℝ| ^ 2 := by simp [Real.norm_eq_abs]
      _ ≤ (∑ i : Fin d, |⟪b i, x⟫_ℝ|) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
  refine hnorm_le.trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hpos_i : ⟪b i, x⟫_ℝ - (1 / 2 : ℝ) * Var[fun y ↦ ⟪b i, y⟫_ℝ; μ] ≤ (α : ℝ) := by
    have hle := (le_quadraticRate μ (b i) x).trans hx
    rw [← ENNReal.ofReal_coe_nnreal] at hle
    exact (le_total _ 0).elim (fun h ↦ h.trans α.coe_nonneg)
      fun _ ↦ (ENNReal.ofReal_le_ofReal_iff α.coe_nonneg).mp hle
  have hneg_i : ⟪-b i, x⟫_ℝ - (1 / 2 : ℝ) * Var[fun y ↦ ⟪-b i, y⟫_ℝ; μ] ≤ (α : ℝ) := by
    have hle := (le_quadraticRate μ (-b i) x).trans hx
    rw [← ENNReal.ofReal_coe_nnreal] at hle
    exact (le_total _ 0).elim (fun h ↦ h.trans α.coe_nonneg)
      fun _ ↦ (ENNReal.ofReal_le_ofReal_iff α.coe_nonneg).mp hle
  have hvar_neg : Var[fun y ↦ ⟪-b i, y⟫_ℝ; μ] = Var[fun y ↦ ⟪b i, y⟫_ℝ; μ] := by
    simp_rw [inner_neg_left]; exact variance_fun_neg
  rw [inner_neg_left, hvar_neg] at hneg_i
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Variance of `y ↦ ⟪θ, y⟫_ℝ` equals the quadratic form of `covarianceOperator μ`. -/
theorem variance_inner_eq_inner_covarianceOperator {μ : Measure E} [IsProbabilityMeasure μ]
    (hmean : ∫ y, y ∂μ = 0) (hμ : MemLp id 2 μ) (θ : E) :
    Var[fun y ↦ ⟪θ, y⟫_ℝ; μ] = ⟪covarianceOperator μ θ, θ⟫_ℝ := by
  have hint_id : Integrable (id : E → E) μ := hμ.integrable one_le_two
  have hmean_inner : μ[fun y ↦ ⟪θ, y⟫_ℝ] = 0 := by
    simpa [hmean] using integral_inner hint_id θ
  rw [variance_of_integral_eq_zero (by fun_prop) hmean_inner, covarianceOperator_inner hμ θ θ]
  refine integral_congr_ae (.of_forall fun y ↦ ?_); ring

/-- Spectral attainment for `quadraticRate`: when `μ` has mean `0`, `MemLp id 2 μ`, and
`quadraticRate μ x < ∞`, there exists `θ₀ : E` solving `∫ y, ⟪θ₀, y⟫_ℝ • y ∂μ = x` with
`quadraticRate μ x = ENNReal.ofReal ((1 / 2 : ℝ) * ⟪θ₀, x⟫_ℝ)`. -/
theorem exists_dual_eq_and_quadraticRate_eq {μ : Measure E} [IsProbabilityMeasure μ]
    (hmean : ∫ y, y ∂μ = 0) (hμ : MemLp id 2 μ) {x : E} (hx : quadraticRate μ x < ∞) :
    ∃ θ₀ : E, (∫ y, ⟪θ₀, y⟫_ℝ • y ∂μ = x) ∧
      quadraticRate μ x = ENNReal.ofReal ((1 / 2 : ℝ) * ⟪θ₀, x⟫_ℝ) := by
  let T : E →ₗ[ℝ] E := (covarianceOperator μ).toLinearMap
  have hTpos : T.IsPositive := isPositive_covarianceOperator
  have hTsymm : T.IsSymmetric := hTpos.isSymmetric
  let b := hTsymm.eigenvectorBasis rfl
  let ev := hTsymm.eigenvalues rfl
  have hker_orth : ∀ i, ev i = 0 → ⟪b i, x⟫_ℝ = 0 := fun i hi ↦ by
    have hvar0 : Var[fun y ↦ ⟪b i, y⟫_ℝ; μ] = 0 := by
      rw [variance_inner_eq_inner_covarianceOperator hmean hμ]
      change ⟪T (b i), b i⟫_ℝ = 0
      have hi0 : hTsymm.eigenvalues rfl i = 0 := hi
      dsimp only [T, b]
      simp [hi0]
    by_contra hne
    obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, quadraticRate μ x ≤ M :=
      ⟨(quadraticRate μ x).toNNReal, by simp [hx.ne]⟩
    let t : ℝ := ((M : ℝ) + 1) / ⟪b i, x⟫_ℝ
    have hle := (le_quadraticRate μ (t • b i) x).trans hM
    have hvar_t : Var[fun y ↦ ⟪t • b i, y⟫_ℝ; μ] = 0 := by
      simp_rw [inner_smul_left, conj_trivial]
      rw [variance_const_mul, hvar0, mul_zero]
    rw [inner_smul_left, conj_trivial, hvar_t, mul_zero, sub_zero,
      show t * ⟪b i, x⟫_ℝ = (M : ℝ) + 1 from div_mul_cancel₀ _ hne,
      ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff M.coe_nonneg] at hle
    linarith
  let θ₀ : E := ∑ i : Fin (Module.finrank ℝ E),
    (if ev i = 0 then (0 : ℝ) else ⟪b i, x⟫_ℝ / ev i) • b i
  have hTθ₀ : T θ₀ = x := by
    have hsum : T θ₀ = ∑ i, (if ev i = 0 then (0 : ℝ) else ⟪b i, x⟫_ℝ) • b i := by
      simp only [θ₀, map_sum, map_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : ev i = 0
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        have hi' : hTsymm.eigenvalues rfl i ≠ 0 := hi
        dsimp only [b, ev]
        rw [hTsymm.apply_eigenvectorBasis rfl i, smul_smul]
        simp [div_mul_cancel₀ _ hi']
    rw [hsum]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (b.sum_repr' x)
    by_cases hi : ev i = 0
    · simp [hi, hker_orth i hi]
    · simp [hi]
  have hcov_θ₀ : ∫ y, ⟪θ₀, y⟫_ℝ • y ∂μ = x := by
    rw [← covarianceOperator_apply hμ θ₀]; exact hTθ₀
  refine ⟨θ₀, hcov_θ₀, le_antisymm ?_ ?_⟩
  · refine iSup_le fun θ ↦ ENNReal.ofReal_le_ofReal ?_
    rw [variance_inner_eq_inner_covarianceOperator hmean hμ]
    change ⟪θ, x⟫_ℝ - (1 / 2 : ℝ) * ⟪T θ, θ⟫_ℝ ≤ (1 / 2 : ℝ) * ⟪θ₀, x⟫_ℝ
    have hx_eq : x = T θ₀ := hTθ₀.symm
    have h0 : 0 ≤ ⟪T (θ - θ₀), θ - θ₀⟫_ℝ := hTpos.inner_nonneg_left (θ - θ₀)
    have hid : ⟪θ, T θ₀⟫_ℝ - (1 / 2 : ℝ) * ⟪T θ, θ⟫_ℝ =
        (1 / 2 : ℝ) * ⟪θ₀, T θ₀⟫_ℝ - (1 / 2 : ℝ) * ⟪T (θ - θ₀), θ - θ₀⟫_ℝ := by
      have h1 : ⟪T (θ - θ₀), θ - θ₀⟫_ℝ =
          ⟪T θ, θ⟫_ℝ - ⟪T θ, θ₀⟫_ℝ - ⟪T θ₀, θ⟫_ℝ + ⟪T θ₀, θ₀⟫_ℝ := by
        rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]; ring
      have h2 : ⟪T θ, θ₀⟫_ℝ = ⟪θ, T θ₀⟫_ℝ := hTsymm θ θ₀
      have h3 : ⟪T θ₀, θ⟫_ℝ = ⟪θ, T θ₀⟫_ℝ := real_inner_comm _ _
      have h4 : ⟪T θ₀, θ₀⟫_ℝ = ⟪θ₀, T θ₀⟫_ℝ := real_inner_comm _ _
      linarith
    rw [hx_eq, hid]; linarith
  · have hle := le_quadraticRate μ θ₀ x
    rw [variance_inner_eq_inner_covarianceOperator hmean hμ] at hle
    have hT_eq : ⟪covarianceOperator μ θ₀, θ₀⟫_ℝ = ⟪θ₀, x⟫_ℝ := by
      change ⟪T θ₀, θ₀⟫_ℝ = ⟪θ₀, x⟫_ℝ
      rw [hTθ₀, real_inner_comm]
    rw [hT_eq] at hle
    rwa [show ⟪θ₀, x⟫_ℝ - (1 / 2 : ℝ) * ⟪θ₀, x⟫_ℝ = (1 / 2 : ℝ) * ⟪θ₀, x⟫_ℝ by ring] at hle

/-- Under `∫ y, y ∂μ = 0` and `MemLp id 2 μ`, `quadraticRate μ x = 0 ↔ x = 0`. -/
theorem quadraticRate_eq_zero_iff {μ : Measure E} [IsProbabilityMeasure μ]
    (hmean : ∫ y, y ∂μ = 0) (hμ : MemLp id 2 μ) (x : E) :
    quadraticRate μ x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hx ↦ hx ▸ quadraticRate_zero μ⟩
  obtain ⟨θ₀, hcov, hrate⟩ :=
    exists_dual_eq_and_quadraticRate_eq hmean hμ (h0 ▸ ENNReal.zero_lt_top)
  rw [h0, eq_comm, ENNReal.ofReal_eq_zero] at hrate
  have hT_eq : ⟪covarianceOperator μ θ₀, θ₀⟫_ℝ = ⟪θ₀, x⟫_ℝ := by
    rw [covarianceOperator_apply hμ θ₀, hcov, real_inner_comm]
  have hvar0 : Var[fun y ↦ ⟪θ₀, y⟫_ℝ; μ] = 0 := by
    rw [variance_inner_eq_inner_covarianceOperator hmean hμ, hT_eq]
    exact le_antisymm (by linarith) (hT_eq ▸ isPositive_covarianceOperator.inner_nonneg_left θ₀)
  have hident : ∫ y, ⟪θ₀, y⟫_ℝ ^ 2 ∂μ = 0 := by
    have hint_id : Integrable (id : E → E) μ := hμ.integrable one_le_two
    have hmean_inner : μ[fun y ↦ ⟪θ₀, y⟫_ℝ] = 0 := by
      simpa [hmean] using integral_inner hint_id θ₀
    rwa [← variance_of_integral_eq_zero (by fun_prop) hmean_inner]
  have hsq_int : Integrable (fun y : E ↦ ⟪θ₀, y⟫_ℝ ^ 2) μ :=
    ((innerSL ℝ θ₀).comp_memLp' hμ).integrable_sq
  have hae : (fun y : E ↦ ⟪θ₀, y⟫_ℝ ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsq_int).mp hident
  have hae_vec : (fun y : E ↦ ⟪θ₀, y⟫_ℝ • y) =ᵐ[μ] 0 := by
    filter_upwards [hae] with y hy
    have h0' : ⟪θ₀, y⟫_ℝ = 0 := sq_eq_zero_iff.mp hy
    simp [h0']
  rw [← hcov, integral_congr_ae hae_vec]
  simp

end QuadraticRateSpectral

/-! ### 3. Local exponential integrability and second-order MGF/CGF asymptotics -/

section LocalExponentialAsymptotics

private lemma abs_exp_sub_one_le_mul_exp_abs (w : ℝ) :
    |Real.exp w - 1| ≤ |w| * Real.exp |w| := by
  rcases le_total 0 w with hw | hw
  · have h1 : -w + 1 ≤ Real.exp (-w) := Real.add_one_le_exp (-w)
    have h2 : Real.exp w - 1 ≤ w * Real.exp w := by
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos w).le
      rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      linarith
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hw)), abs_of_nonneg hw]
    exact h2
  · have h1 : w + 1 ≤ Real.exp w := Real.add_one_le_exp w
    have h2 : 1 - Real.exp w ≤ -w := by linarith
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hw)), neg_sub, abs_of_nonpos hw]
    exact h2.trans (le_mul_of_one_le_right (neg_nonneg.mpr hw)
      (Real.one_le_exp (neg_nonneg.mpr hw)))

private lemma abs_exp_sub_one_sub_id_le_three_mul_sq_mul_exp_abs (w : ℝ) :
    |Real.exp w - 1 - w| ≤ 3 * w ^ 2 * Real.exp |w| := by
  by_cases hw : |w| ≤ 1
  · calc |Real.exp w - 1 - w| ≤ w ^ 2 := Real.abs_exp_sub_one_sub_id_le hw
      _ ≤ 3 * w ^ 2 * Real.exp |w| := by
          nlinarith [sq_nonneg w, Real.one_le_exp (abs_nonneg w)]
  · have hw1 : 1 < |w| := not_le.mp hw
    have hw_sq : 1 ≤ w ^ 2 := by nlinarith [abs_nonneg w, sq_abs w]
    have h_abs_le_sq : |w| ≤ w ^ 2 := by nlinarith [abs_nonneg w, sq_abs w]
    have h_exp_le : Real.exp w ≤ Real.exp |w| := Real.exp_le_exp.mpr (le_abs_self w)
    have h1 : 1 ≤ Real.exp |w| := Real.one_le_exp (abs_nonneg w)
    have htri : |Real.exp w - 1 - w| ≤ Real.exp w + 1 + |w| := by
      calc |Real.exp w - 1 - w| ≤ |Real.exp w - 1| + |w| :=
            (abs_sub_le (Real.exp w - 1) 0 w).trans_eq (by simp)
        _ ≤ (|Real.exp w| + |(1 : ℝ)|) + |w| := by
            gcongr; exact (abs_sub_le (Real.exp w) 0 1).trans_eq (by simp)
        _ = Real.exp w + 1 + |w| := by rw [abs_of_pos (Real.exp_pos w), abs_one]
    calc |Real.exp w - 1 - w| ≤ Real.exp w + 1 + |w| := htri
      _ ≤ w ^ 2 * Real.exp |w| + w ^ 2 * Real.exp |w| + w ^ 2 * Real.exp |w| := by
          gcongr
          · exact h_exp_le.trans (le_mul_of_one_le_left (Real.exp_pos _).le hw_sq)
          · exact hw_sq.trans (le_mul_of_one_le_right (sq_nonneg w) h1)
          · exact h_abs_le_sq.trans (le_mul_of_one_le_right (sq_nonneg w) h1)
      _ = 3 * w ^ 2 * Real.exp |w| := by ring

private lemma tendsto_exp_sub_one_sub_mul_div_sq (u : ℝ) :
    Tendsto (fun t : ℝ ↦ (Real.exp (t * u) - 1 - t * u) / t ^ 2) (𝓝[≠] 0)
      (𝓝 ((1 / 2 : ℝ) * u ^ 2)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let M : ℝ := |u| ^ 3 * (4 / 18) + 1
  have hM : 0 < M := by positivity
  refine ⟨min (1 / (|u| + 1)) (ε / M), lt_min (by positivity) (div_pos hε hM), fun t ht_ne ht ↦ ?_⟩
  rw [Real.dist_eq] at ht
  have ht_abs : |t| < min (1 / (|u| + 1)) (ε / M) := by simpa using ht
  have htu : |t * u| ≤ 1 := by
    rw [abs_mul]
    have ht1 : |t| < 1 / (|u| + 1) := lt_of_lt_of_le ht_abs (min_le_left _ _)
    calc |t| * |u| ≤ (1 / (|u| + 1)) * |u| := mul_le_mul_of_nonneg_right ht1.le (abs_nonneg u)
      _ ≤ 1 := by rw [one_div_mul_eq_div, div_le_one (by positivity)]; linarith [abs_nonneg u]
  have hbd := Real.exp_bound htu (n := 3) (by decide)
  have hsum : ∑ m ∈ Finset.range 3, (t * u) ^ m / m.factorial =
      1 + t * u + (t * u) ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hbd
  have hfact : ((Nat.succ 3 : ℝ) / ((Nat.factorial 3 : ℝ) * ((3 : ℕ) : ℝ))) = 4 / 18 := by
    norm_num [Nat.factorial]
  rw [hfact] at hbd
  have ht0 : t ≠ 0 := ht_ne
  have hdiff : (Real.exp (t * u) - 1 - t * u) / t ^ 2 - (1 / 2 : ℝ) * u ^ 2 =
      (Real.exp (t * u) - (1 + t * u + (t * u) ^ 2 / 2)) / t ^ 2 := by
    field_simp [ht0]; ring
  rw [Real.dist_eq, hdiff, abs_div, abs_sq]
  have ht_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
  calc |Real.exp (t * u) - (1 + t * u + (t * u) ^ 2 / 2)| / t ^ 2
      ≤ (|t * u| ^ 3 * (4 / 18)) / t ^ 2 := div_le_div_of_nonneg_right hbd ht_pos.le
    _ = |t| * (|u| ^ 3 * (4 / 18)) := by
        rw [abs_mul, mul_pow, show |t| ^ 3 = |t| * t ^ 2 by rw [← sq_abs t]; ring]
        field_simp [ht0]
    _ ≤ |t| * M := mul_le_mul_of_nonneg_left (by dsimp only [M]; linarith) (abs_nonneg t)
    _ < ε := by
        have ht2 : |t| < ε / M := lt_of_lt_of_le ht_abs (min_le_right _ _)
        exact (mul_lt_mul_of_pos_right ht2 hM).trans_eq (div_mul_cancel₀ ε hM.ne')

/-- If `0 ∈ interior {θ | Integrable (fun y ↦ Real.exp ⟪θ, y⟫_ℝ) μ}`, there exists `r₀ > 0`
such that `exp (2 * r₀ * ‖y‖)`, `exp (r₀ * ‖y‖)`, `‖y‖ * exp (r₀ * ‖y‖)`, and
`‖y‖ ^ 2 * exp (r₀ * ‖y‖)` are all `μ`-integrable. -/
theorem integrable_exp_mul_norm_of_zero_mem_interior
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    (h0 : (0 : E) ∈ interior {θ : E | Integrable (fun y ↦ Real.exp ⟪θ, y⟫_ℝ) μ}) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      Integrable (fun y : E ↦ Real.exp (2 * r₀ * ‖y‖)) μ ∧
      Integrable (fun y : E ↦ Real.exp (r₀ * ‖y‖)) μ ∧
      Integrable (fun y : E ↦ ‖y‖ * Real.exp (r₀ * ‖y‖)) μ ∧
      Integrable (fun y : E ↦ ‖y‖ ^ 2 * Real.exp (r₀ * ‖y‖)) μ := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  let b := stdOrthonormalBasis ℝ E
  let r₀ : ℝ := r / (4 * (Real.sqrt (Module.finrank ℝ E) + 1))
  have hr₀ : 0 < r₀ := by positivity
  have hnorm_le : ∀ y : E, ‖y‖ ≤ ∑ i : Fin (Module.finrank ℝ E), |⟪b i, y⟫_ℝ| := fun y ↦ by
    refine (sq_le_sq₀ (norm_nonneg y) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp ?_
    calc ‖y‖ ^ 2 = ∑ i : Fin (Module.finrank ℝ E), ‖⟪b i, y⟫_ℝ‖ ^ 2 := by
          rw [← b.sum_sq_norm_inner_right]
      _ = ∑ i : Fin (Module.finrank ℝ E), |⟪b i, y⟫_ℝ| ^ 2 := by simp [Real.norm_eq_abs]
      _ ≤ (∑ i : Fin (Module.finrank ℝ E), |⟪b i, y⟫_ℝ|) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
  let θ_of : Finset (Fin (Module.finrank ℝ E)) → E := fun t ↦
    (2 * r₀) • ∑ i : Fin (Module.finrank ℝ E), (if i ∈ t then (1 : ℝ) else (-1 : ℝ)) • b i
  have hθ_int : ∀ t : Finset (Fin (Module.finrank ℝ E)),
      Integrable (fun y ↦ Real.exp ⟪θ_of t, y⟫_ℝ) μ := fun t ↦ by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    let v : E := ∑ i : Fin (Module.finrank ℝ E), (if i ∈ t then (1 : ℝ) else (-1 : ℝ)) • b i
    have hinner_v : ∀ k : Fin (Module.finrank ℝ E), ⟪b k, v⟫_ℝ = if k ∈ t then 1 else -1 :=
      fun k ↦ by
        dsimp only [v]
        rw [inner_sum]
        simp only [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hsq : ‖v‖ ^ 2 = (Module.finrank ℝ E : ℝ) := by
      rw [← b.sum_sq_norm_inner_right]
      simp only [hinner_v, Real.norm_eq_abs, sq_abs]
      have hterm : ∀ k : Fin (Module.finrank ℝ E),
          (if k ∈ t then (1 : ℝ) else -1) ^ 2 = 1 := fun k ↦ by split_ifs <;> norm_num
      simp [hterm]
    have hnorm : ‖v‖ = Real.sqrt (Module.finrank ℝ E) := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    change 2 * r₀ * ‖v‖ < r
    rw [hnorm]
    have hden : 0 < Real.sqrt (Module.finrank ℝ E) + 1 := by positivity
    calc 2 * r₀ * Real.sqrt (Module.finrank ℝ E)
        = r * (Real.sqrt (Module.finrank ℝ E) / (2 * (Real.sqrt (Module.finrank ℝ E) + 1))) := by
            dsimp only [r₀]; field_simp [hden.ne']; ring
      _ < r * 1 := by
          refine mul_lt_mul_of_pos_left ?_ hr
          rw [div_lt_one (by positivity)]
          linarith [Real.sqrt_nonneg (Module.finrank ℝ E)]
      _ = r := mul_one r
  have hsum_int :
      Integrable (fun y : E ↦ ∑ t : Finset (Fin (Module.finrank ℝ E)), Real.exp ⟪θ_of t, y⟫_ℝ)
        μ :=
    integrable_finsetSum Finset.univ fun t _ ↦ hθ_int t
  have hexp2 : Integrable (fun y : E ↦ Real.exp (2 * r₀ * ‖y‖)) μ := by
    refine hsum_int.mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hprod_eq :
        ∏ i : Fin (Module.finrank ℝ E),
            (Real.exp (2 * r₀ * ⟪b i, y⟫_ℝ) + Real.exp (-(2 * r₀ * ⟪b i, y⟫_ℝ))) =
          ∑ t : Finset (Fin (Module.finrank ℝ E)), Real.exp ⟪θ_of t, y⟫_ℝ := by
      rw [Fintype.prod_add]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
      congr 1
      simp only [θ_of, inner_smul_left, conj_trivial]
      rw [sum_inner, Finset.mul_sum]
      have hsum_split := (Finset.sum_add_sum_compl t (fun i : Fin (Module.finrank ℝ E) ↦
        2 * r₀ * ⟪(if i ∈ t then (1 : ℝ) else (-1 : ℝ)) • b i, y⟫_ℝ)).symm
      rw [hsum_split]; congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_; simp [hi]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hnot : i ∉ t := Finset.mem_compl.mp hi
        simp [hnot]
    calc Real.exp (2 * r₀ * ‖y‖)
        ≤ Real.exp (∑ i : Fin (Module.finrank ℝ E), 2 * r₀ * |⟪b i, y⟫_ℝ|) := by
          refine Real.exp_le_exp.mpr ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hnorm_le y) (by positivity)
      _ = ∏ i : Fin (Module.finrank ℝ E), Real.exp (2 * r₀ * |⟪b i, y⟫_ℝ|) := Real.exp_sum _ _
      _ ≤ ∏ i : Fin (Module.finrank ℝ E),
            (Real.exp (2 * r₀ * ⟪b i, y⟫_ℝ) + Real.exp (-(2 * r₀ * ⟪b i, y⟫_ℝ))) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i _ ↦ ?_
          rcases le_total 0 ⟪b i, y⟫_ℝ with h | h
          · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-(2 * r₀ * ⟪b i, y⟫_ℝ))]
          · rw [abs_of_nonpos h, mul_neg]; linarith [Real.exp_pos (2 * r₀ * ⟪b i, y⟫_ℝ)]
      _ = ∑ t : Finset (Fin (Module.finrank ℝ E)), Real.exp ⟪θ_of t, y⟫_ℝ := hprod_eq
  have hexp1 : Integrable (fun y : E ↦ Real.exp (r₀ * ‖y‖)) μ :=
    hexp2.mono' (by fun_prop) (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      nlinarith [norm_nonneg y])
  have hlin : Integrable (fun y : E ↦ ‖y‖ * Real.exp (r₀ * ‖y‖)) μ :=
    (hexp2.const_mul (r₀⁻¹)).mono' (by fun_prop) (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
      have h1 : r₀ * ‖y‖ + 1 ≤ Real.exp (r₀ * ‖y‖) := Real.add_one_le_exp _
      have h2 : r₀ * ‖y‖ ≤ Real.exp (r₀ * ‖y‖) := by linarith
      calc ‖y‖ * Real.exp (r₀ * ‖y‖) = r₀⁻¹ * ((r₀ * ‖y‖) * Real.exp (r₀ * ‖y‖)) := by
            field_simp [hr₀.ne']
        _ ≤ r₀⁻¹ * (Real.exp (r₀ * ‖y‖) * Real.exp (r₀ * ‖y‖)) := by
            gcongr
        _ = r₀⁻¹ * Real.exp (2 * r₀ * ‖y‖) := by
            rw [← Real.exp_add]; congr 2; ring)
  have hsq : Integrable (fun y : E ↦ ‖y‖ ^ 2 * Real.exp (r₀ * ‖y‖)) μ :=
    (hexp2.const_mul (2 / r₀ ^ 2)).mono' (by fun_prop) (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      have ht_nn : 0 ≤ r₀ * ‖y‖ := mul_nonneg hr₀.le (norm_nonneg y)
      have h_sq_exp : (r₀ * ‖y‖) ^ 2 / 2 ≤ Real.exp (r₀ * ‖y‖) := by
        simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (r₀ * ‖y‖) ht_nn 2
      have h2 : ‖y‖ ^ 2 ≤ (2 / r₀ ^ 2) * Real.exp (r₀ * ‖y‖) := by
        have h' : (r₀ * ‖y‖) ^ 2 ≤ 2 * Real.exp (r₀ * ‖y‖) := by linarith
        rw [mul_pow] at h'
        calc ‖y‖ ^ 2 = (r₀ ^ 2 * ‖y‖ ^ 2) / r₀ ^ 2 := by field_simp [hr₀.ne']
          _ ≤ (2 * Real.exp (r₀ * ‖y‖)) / r₀ ^ 2 := div_le_div_of_nonneg_right h' (sq_nonneg r₀)
          _ = (2 / r₀ ^ 2) * Real.exp (r₀ * ‖y‖) := by ring
      calc ‖y‖ ^ 2 * Real.exp (r₀ * ‖y‖)
          ≤ ((2 / r₀ ^ 2) * Real.exp (r₀ * ‖y‖)) * Real.exp (r₀ * ‖y‖) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = (2 / r₀ ^ 2) * Real.exp (2 * r₀ * ‖y‖) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
  exact ⟨r₀, hr₀, hexp2, hexp1, hlin, hsq⟩

/-- Exponential integrability of `exp ⟪θ, y⟫_ℝ` for `‖θ‖ ≤ r₀` from radial bound
`Integrable (fun y ↦ Real.exp (r₀ * ‖y‖)) μ`. -/
theorem integrable_exp_of_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {r₀ : ℝ}
    (hexp : Integrable (fun y : E ↦ Real.exp (r₀ * ‖y‖)) μ) {θ : E} (hθ : ‖θ‖ ≤ r₀) :
    Integrable (fun y : E ↦ Real.exp ⟪θ, y⟫_ℝ) μ := by
  refine hexp.mono'
    (Real.continuous_exp.comp (continuous_const.inner continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm θ y).trans
    (mul_le_mul_of_nonneg_right hθ (norm_nonneg y)))

private lemma tendsto_mgf_inner_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hexp : Integrable (fun y : E ↦ Real.exp (r₀ * ‖y‖)) μ)
    {ε : ℕ → ℝ} (hε0 : Tendsto ε atTop (𝓝 0)) (θ : E) :
    Tendsto (fun n : ℕ ↦ ∫ y : E, Real.exp (ε n * ⟪θ, y⟫_ℝ) ∂μ) atTop (𝓝 1) := by
  have hev : ∀ᶠ n in atTop, |ε n| * ‖θ‖ ≤ r₀ := by
    have hnorm : Tendsto (fun n ↦ |ε n| * ‖θ‖) atTop (𝓝 0) := by
      simpa using hε0.abs.mul_const ‖θ‖
    exact hnorm.eventually_le_const hr₀
  have hlim : Tendsto (fun n : ℕ ↦ ∫ y : E, Real.exp (ε n * ⟪θ, y⟫_ℝ) ∂μ) atTop
      (𝓝 (∫ _y : E, (1 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ Real.exp (r₀ * ‖y‖))
      (Eventually.of_forall fun n ↦
        (by fun_prop : Continuous fun y ↦ Real.exp (ε n * ⟪θ, y⟫_ℝ)).aestronglyMeasurable)
      (hev.mono fun n hn ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
        calc ε n * ⟪θ, y⟫_ℝ ≤ |ε n * ⟪θ, y⟫_ℝ| := le_abs_self _
          _ = |ε n| * |⟪θ, y⟫_ℝ| := abs_mul _ _
          _ ≤ |ε n| * (‖θ‖ * ‖y‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm θ y) (abs_nonneg _)
          _ = (|ε n| * ‖θ‖) * ‖y‖ := by ring
          _ ≤ r₀ * ‖y‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg y))
      hexp (ae_of_all _ fun y ↦ by
        have hmul : Tendsto (fun n ↦ ε n * ⟪θ, y⟫_ℝ) atTop (𝓝 0) := by
          simpa using hε0.mul_const ⟪θ, y⟫_ℝ
        have hcomp := (Real.continuous_exp.tendsto 0).comp hmul
        simpa [Function.comp_def] using hcomp)
  simpa using hlim

private lemma tendsto_mgf_sub_one_div_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] (hmean : ∫ y, y ∂μ = 0) (hμ : MemLp id 2 μ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsq : Integrable (fun y : E ↦ ‖y‖ ^ 2 * Real.exp (r₀ * ‖y‖)) μ)
    (hexp : Integrable (fun y : E ↦ Real.exp (r₀ * ‖y‖)) μ)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0)) (θ : E) :
    Tendsto (fun n : ℕ ↦ ((∫ y : E, Real.exp (ε n * ⟪θ, y⟫_ℝ) ∂μ) - 1) / (ε n) ^ 2) atTop
      (𝓝 ((1 / 2 : ℝ) * Var[fun y ↦ ⟪θ, y⟫_ℝ; μ])) := by
  have hint_id : Integrable (id : E → E) μ := hμ.integrable one_le_two
  have hint_inner : Integrable (fun y : E ↦ ⟪θ, y⟫_ℝ) μ := (innerSL ℝ θ).integrable_comp hint_id
  have hmean_inner : ∫ y : E, ⟪θ, y⟫_ℝ ∂μ = 0 := by
    simpa [hmean] using integral_inner hint_id θ
  have hev_le : ∀ᶠ n in atTop, |ε n| * ‖θ‖ ≤ r₀ := by
    have hnorm : Tendsto (fun n ↦ |ε n| * ‖θ‖) atTop (𝓝 0) := by
      simpa using hε0.abs.mul_const ‖θ‖
    exact hnorm.eventually_le_const hr₀
  have heq : (fun n : ℕ ↦ ((∫ y : E, Real.exp (ε n * ⟪θ, y⟫_ℝ) ∂μ) - 1) / (ε n) ^ 2) =ᶠ[atTop]
      fun n : ℕ ↦ ∫ y : E, (Real.exp (ε n * ⟪θ, y⟫_ℝ) - 1 - ε n * ⟪θ, y⟫_ℝ) / (ε n) ^ 2 ∂μ := by
    filter_upwards [hε_pos, hev_le] with n _ hn_le
    have hθn : ‖ε n • θ‖ ≤ r₀ := by
      rw [norm_smul, Real.norm_eq_abs]; exact hn_le
    have hexp_n : Integrable (fun y : E ↦ Real.exp (ε n * ⟪θ, y⟫_ℝ)) μ := by
      simpa [inner_smul_left] using integrable_exp_of_norm_le hexp hθn
    have h1 : (∫ y : E, (1 : ℝ) ∂μ) = 1 := by simp
    have hlin : Integrable (fun y : E ↦ ε n * ⟪θ, y⟫_ℝ) μ := hint_inner.const_mul (ε n)
    calc ((∫ y : E, Real.exp (ε n * ⟪θ, y⟫_ℝ) ∂μ) - 1) / (ε n) ^ 2
        = ((∫ y : E, Real.exp (ε n * ⟪θ, y⟫_ℝ) ∂μ - ∫ y : E, (1 : ℝ) ∂μ) -
              ∫ y : E, ε n * ⟪θ, y⟫_ℝ ∂μ) / (ε n) ^ 2 := by
            rw [h1, integral_const_mul, hmean_inner, mul_zero, sub_zero]
      _ = (∫ y : E, Real.exp (ε n * ⟪θ, y⟫_ℝ) - 1 - ε n * ⟪θ, y⟫_ℝ ∂μ) / (ε n) ^ 2 := by
            have hsub1 : ∫ y : E, Real.exp (ε n * ⟪θ, y⟫_ℝ) ∂μ - ∫ y : E, (1 : ℝ) ∂μ =
                ∫ y : E, (Real.exp (ε n * ⟪θ, y⟫_ℝ) - 1) ∂μ :=
              (integral_sub hexp_n (integrable_const 1)).symm
            have hsub2 : ∫ y : E, (Real.exp (ε n * ⟪θ, y⟫_ℝ) - 1) ∂μ -
                  ∫ y : E, ε n * ⟪θ, y⟫_ℝ ∂μ =
                ∫ y : E, (Real.exp (ε n * ⟪θ, y⟫_ℝ) - 1 - ε n * ⟪θ, y⟫_ℝ) ∂μ :=
              (integral_sub (hexp_n.sub (integrable_const 1)) hlin).symm
            rw [hsub1, hsub2]
      _ = ∫ y : E, (Real.exp (ε n * ⟪θ, y⟫_ℝ) - 1 - ε n * ⟪θ, y⟫_ℝ) / (ε n) ^ 2 ∂μ := by
            rw [← integral_div]
  rw [tendsto_congr' heq]
  have hlim_var : ∫ y : E, (1 / 2 : ℝ) * ⟪θ, y⟫_ℝ ^ 2 ∂μ =
      (1 / 2 : ℝ) * Var[fun y ↦ ⟪θ, y⟫_ℝ; μ] := by
    rw [integral_const_mul, variance_of_integral_eq_zero (by fun_prop) hmean_inner]
  rw [← hlim_var]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y : E ↦ 3 * ‖θ‖ ^ 2 * (‖y‖ ^ 2 * Real.exp (r₀ * ‖y‖)))
    (Eventually.of_forall fun n ↦ (by fun_prop : Continuous fun y : E ↦
      (Real.exp (ε n * ⟪θ, y⟫_ℝ) - 1 - ε n * ⟪θ, y⟫_ℝ) / (ε n) ^ 2).aestronglyMeasurable)
    ((hε_pos.and hev_le).mono fun n ⟨hn_pos, hn_le⟩ ↦ ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_sq, div_le_iff₀ (sq_pos_of_ne_zero hn_pos.ne')]
      have h1 := abs_exp_sub_one_sub_id_le_three_mul_sq_mul_exp_abs (ε n * ⟪θ, y⟫_ℝ)
      have h2 : |ε n * ⟪θ, y⟫_ℝ| ≤ r₀ * ‖y‖ := by
        rw [abs_mul]
        calc |ε n| * |⟪θ, y⟫_ℝ| ≤ |ε n| * (‖θ‖ * ‖y‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm θ y) (abs_nonneg _)
          _ = (|ε n| * ‖θ‖) * ‖y‖ := by ring
          _ ≤ r₀ * ‖y‖ := mul_le_mul_of_nonneg_right hn_le (norm_nonneg y)
      have h3 : ⟪θ, y⟫_ℝ ^ 2 ≤ ‖θ‖ ^ 2 * ‖y‖ ^ 2 := by
        rw [← sq_abs ⟪θ, y⟫_ℝ, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm θ y) 2
      calc |Real.exp (ε n * ⟪θ, y⟫_ℝ) - 1 - ε n * ⟪θ, y⟫_ℝ|
          ≤ 3 * (ε n * ⟪θ, y⟫_ℝ) ^ 2 * Real.exp |ε n * ⟪θ, y⟫_ℝ| := h1
        _ ≤ 3 * ((ε n) ^ 2 * (‖θ‖ ^ 2 * ‖y‖ ^ 2)) * Real.exp (r₀ * ‖y‖) := by
            gcongr; rw [mul_pow]; exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
        _ = 3 * ‖θ‖ ^ 2 * (‖y‖ ^ 2 * Real.exp (r₀ * ‖y‖)) * (ε n) ^ 2 := by ring)
    (hsq.const_mul _)
    (ae_of_all _ fun y ↦ by
      have hε_nhds : Tendsto ε atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨hε0, hε_pos.mono fun _ hn ↦ hn.ne'⟩
      exact (tendsto_exp_sub_one_sub_mul_div_sq ⟪θ, y⟫_ℝ).comp hε_nhds)

/-- Second-order cumulant-generating expansion along `ε n → 0`:
`Real.log (∫ y, Real.exp (ε n * ⟪θ, y⟫_ℝ) ∂μ) / (ε n) ^ 2 → (1 / 2) * Var[⟪θ, ·⟫_ℝ; μ]`. -/
theorem tendsto_cgf_div_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] (hmean : ∫ y, y ∂μ = 0) (hμ : MemLp id 2 μ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsq : Integrable (fun y : E ↦ ‖y‖ ^ 2 * Real.exp (r₀ * ‖y‖)) μ)
    (hexp : Integrable (fun y : E ↦ Real.exp (r₀ * ‖y‖)) μ)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0)) (θ : E) :
    Tendsto (fun n : ℕ ↦ Real.log (∫ y : E, Real.exp (ε n * ⟪θ, y⟫_ℝ) ∂μ) / (ε n) ^ 2) atTop
      (𝓝 ((1 / 2 : ℝ) * Var[fun y ↦ ⟪θ, y⟫_ℝ; μ])) := by
  let logQuot : ℝ → ℝ := fun s ↦ if s = 0 then 1 else Real.log (1 + s) / s
  have hlog_eq : ∀ s : ℝ, Real.log (1 + s) = s * logQuot s := fun s ↦ by
    by_cases hs : s = 0 <;> simp [logQuot, hs, mul_div_cancel₀]
  have hcont : ContinuousAt logQuot 0 := by
    have hderiv : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) 1 0 := by
      have hd : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 0 := (hasDerivAt_id 0).const_add 1
      simpa using hd.log (by norm_num)
    have hslope := hderiv.tendsto_slope_zero
    simp only [zero_add, smul_eq_mul] at hslope
    have hwithin : Tendsto logQuot (𝓝[≠] 0) (𝓝 1) := by
      refine hslope.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
      have hs0 : s ≠ 0 := hs
      simp [logQuot, hs0, div_eq_inv_mul]
    rw [ContinuousAt, show logQuot 0 = 1 by simp [logQuot]]
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hwithin ε hε
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun s hs ↦ ?_⟩
    by_cases hs0 : s = 0
    · simpa [hs0, logQuot, Real.dist_eq] using hε
    · exact hball hs0 (by simpa [Real.dist_eq] using hs)
  have hmgf_one : Tendsto (fun n ↦ (∫ y : E, Real.exp (ε n * ⟪θ, y⟫_ℝ) ∂μ) - 1) atTop (𝓝 0) := by
    simpa using (tendsto_mgf_inner_one hr₀ hexp hε0 θ).sub_const 1
  have hq :
      Tendsto (fun n ↦ logQuot ((∫ y : E, Real.exp (ε n * ⟪θ, y⟫_ℝ) ∂μ) - 1)) atTop (𝓝 1) := by
    have hcont' : Tendsto logQuot (𝓝 0) (𝓝 1) := by simpa [logQuot] using hcont.tendsto
    exact hcont'.comp hmgf_one
  have hratio := tendsto_mgf_sub_one_div_sq hmean hμ hr₀ hsq hexp hε_pos hε0 θ
  have hprod := hq.mul hratio
  rw [one_mul] at hprod
  refine hprod.congr fun n ↦ ?_
  have hadd : ∫ y : E, Real.exp (ε n * ⟪θ, y⟫_ℝ) ∂μ =
      1 + ((∫ y : E, Real.exp (ε n * ⟪θ, y⟫_ℝ) ∂μ) - 1) := by ring
  conv_rhs => rw [hadd, hlog_eq]
  ring

/-- Scaled tilted mean convergence along `ε n → 0`:
`(ε n)⁻¹ • ∫ y, y ∂(μ.tilted (fun y ↦ ε n * ⟪θ, y⟫_ℝ)) → ∫ y, ⟪θ, y⟫_ℝ • y ∂μ`. -/
theorem tendsto_inv_smul_integral_tilted {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hmean : ∫ y, y ∂μ = 0) (hμ : MemLp id 2 μ)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hlin : Integrable (fun y : E ↦ ‖y‖ * Real.exp (r₀ * ‖y‖)) μ)
    (hsq : Integrable (fun y : E ↦ ‖y‖ ^ 2 * Real.exp (r₀ * ‖y‖)) μ)
    (hexp : Integrable (fun y : E ↦ Real.exp (r₀ * ‖y‖)) μ)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0)) (θ : E) :
    Tendsto (fun n : ℕ ↦
        (ε n)⁻¹ • ∫ y : E, y ∂(μ.tilted (fun y ↦ ε n * ⟪θ, y⟫_ℝ))) atTop
      (𝓝 (∫ y : E, ⟪θ, y⟫_ℝ • y ∂μ)) := by
  have hint_id : Integrable (id : E → E) μ := hμ.integrable one_le_two
  have hev_le : ∀ᶠ n in atTop, |ε n| * ‖θ‖ ≤ r₀ := by
    have hnorm : Tendsto (fun n ↦ |ε n| * ‖θ‖) atTop (𝓝 0) := by
      simpa using hε0.abs.mul_const ‖θ‖
    exact hnorm.eventually_le_const hr₀
  have hnum : Tendsto (fun n : ℕ ↦
        (ε n)⁻¹ • ∫ y : E, Real.exp (ε n * ⟪θ, y⟫_ℝ) • y ∂μ) atTop
      (𝓝 (∫ y : E, ⟪θ, y⟫_ℝ • y ∂μ)) := by
    have heq : (fun n : ℕ ↦ (ε n)⁻¹ • ∫ y : E, Real.exp (ε n * ⟪θ, y⟫_ℝ) • y ∂μ) =ᶠ[atTop]
        fun n : ℕ ↦ ∫ y : E, ((Real.exp (ε n * ⟪θ, y⟫_ℝ) - 1) / ε n) • y ∂μ := by
      filter_upwards [hε_pos, hev_le] with n _ hn_le
      have hsmul_int : Integrable (fun y : E ↦ Real.exp (ε n * ⟪θ, y⟫_ℝ) • y) μ := by
        refine hlin.mono' (Continuous.smul (by fun_prop) continuous_id).aestronglyMeasurable
          (ae_of_all _ fun y ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg y)
        rw [Real.exp_le_exp]
        calc ε n * ⟪θ, y⟫_ℝ ≤ |ε n * ⟪θ, y⟫_ℝ| := le_abs_self _
          _ = |ε n| * |⟪θ, y⟫_ℝ| := abs_mul _ _
          _ ≤ |ε n| * (‖θ‖ * ‖y‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm θ y) (abs_nonneg _)
          _ = (|ε n| * ‖θ‖) * ‖y‖ := by ring
          _ ≤ r₀ * ‖y‖ := mul_le_mul_of_nonneg_right hn_le (norm_nonneg y)
      calc (ε n)⁻¹ • ∫ y : E, Real.exp (ε n * ⟪θ, y⟫_ℝ) • y ∂μ
          = (ε n)⁻¹ • (∫ y : E, Real.exp (ε n * ⟪θ, y⟫_ℝ) • y ∂μ - ∫ y : E, id y ∂μ) := by
              rw [show ∫ y : E, id y ∂μ = ∫ y : E, y ∂μ from rfl, hmean, sub_zero]
        _ = (ε n)⁻¹ • ∫ y : E, (Real.exp (ε n * ⟪θ, y⟫_ℝ) • y - y) ∂μ := by
              rw [← integral_sub hsmul_int hint_id]; rfl
        _ = ∫ y : E, (ε n)⁻¹ • (Real.exp (ε n * ⟪θ, y⟫_ℝ) • y - y) ∂μ := by
              rw [← integral_smul]
        _ = ∫ y : E, ((Real.exp (ε n * ⟪θ, y⟫_ℝ) - 1) / ε n) • y ∂μ := by
              refine integral_congr_ae (.of_forall fun y ↦ ?_)
              have hy : (ε n)⁻¹ • (Real.exp (ε n * ⟪θ, y⟫_ℝ) • y - (1 : ℝ) • y) =
                  ((Real.exp (ε n * ⟪θ, y⟫_ℝ) - 1) / ε n) • y := by
                rw [← sub_smul, smul_smul, div_eq_inv_mul]
              simpa [one_smul] using hy
    rw [tendsto_congr' heq]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y : E ↦ ‖θ‖ * (‖y‖ ^ 2 * Real.exp (r₀ * ‖y‖)))
      (Eventually.of_forall fun n ↦
        (Continuous.smul (by fun_prop) continuous_id).aestronglyMeasurable)
      ((hε_pos.and hev_le).mono fun n ⟨hn_pos, hn_le⟩ ↦ ae_of_all _ fun y ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hn_pos, div_mul_eq_mul_div,
          div_le_iff₀ hn_pos]
        have h1 := abs_exp_sub_one_le_mul_exp_abs (ε n * ⟪θ, y⟫_ℝ)
        have h2 : |ε n * ⟪θ, y⟫_ℝ| ≤ r₀ * ‖y‖ := by
          rw [abs_mul]
          calc |ε n| * |⟪θ, y⟫_ℝ| ≤ |ε n| * (‖θ‖ * ‖y‖) :=
                mul_le_mul_of_nonneg_left (abs_real_inner_le_norm θ y) (abs_nonneg _)
            _ = (|ε n| * ‖θ‖) * ‖y‖ := by ring
            _ ≤ r₀ * ‖y‖ := mul_le_mul_of_nonneg_right hn_le (norm_nonneg y)
        calc |Real.exp (ε n * ⟪θ, y⟫_ℝ) - 1| * ‖y‖
            ≤ (|ε n * ⟪θ, y⟫_ℝ| * Real.exp |ε n * ⟪θ, y⟫_ℝ|) * ‖y‖ :=
              mul_le_mul_of_nonneg_right h1 (norm_nonneg y)
          _ ≤ (ε n * (‖θ‖ * ‖y‖) * Real.exp (r₀ * ‖y‖)) * ‖y‖ := by
              gcongr
              rw [abs_mul, abs_of_pos hn_pos]
              exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm θ y) hn_pos.le
          _ = ‖θ‖ * (‖y‖ ^ 2 * Real.exp (r₀ * ‖y‖)) * ε n := by ring)
      (hsq.const_mul _)
      (ae_of_all _ fun y ↦ by
        have hderiv : HasDerivAt (fun t : ℝ ↦ Real.exp (t * ⟪θ, y⟫_ℝ)) ⟪θ, y⟫_ℝ 0 := by
          have hd : HasDerivAt (fun t : ℝ ↦ t * ⟪θ, y⟫_ℝ) ⟪θ, y⟫_ℝ 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).mul_const ⟪θ, y⟫_ℝ
          simpa using hd.exp
        have hslope := hderiv.tendsto_slope_zero
        simp only [zero_mul, Real.exp_zero, smul_eq_mul] at hslope
        have hε_nhds : Tendsto ε atTop (𝓝[≠] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨hε0, hε_pos.mono fun _ hn ↦ hn.ne'⟩
        have hcoeff : Tendsto (fun n ↦ (Real.exp (ε n * ⟪θ, y⟫_ℝ) - 1) / ε n) atTop
            (𝓝 ⟪θ, y⟫_ℝ) := by
          refine (hslope.comp hε_nhds).congr fun n ↦ ?_
          simp [div_eq_inv_mul]
        exact hcoeff.smul_const y)
  have hden := tendsto_mgf_inner_one hr₀ hexp hε0 θ
  have hratio : Tendsto (fun n ↦
        (∫ y : E, Real.exp (ε n * ⟪θ, y⟫_ℝ) ∂μ)⁻¹ •
          ((ε n)⁻¹ • ∫ y : E, Real.exp (ε n * ⟪θ, y⟫_ℝ) • y ∂μ)) atTop
      (𝓝 ((1 : ℝ)⁻¹ • ∫ y : E, ⟪θ, y⟫_ℝ • y ∂μ)) :=
    (hden.inv₀ one_ne_zero).smul hnum
  rw [inv_one, one_smul] at hratio
  refine hratio.congr' (hev_le.mono fun n _ ↦ ?_)
  dsimp only
  rw [integral_tilted, smul_smul, mul_comm, ← smul_smul, ← integral_smul]
  congr 1; refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only; rw [smul_smul, div_eq_inv_mul]

/-- Uniform second-moment bound under exponential tilting for `‖θ‖ ≤ r₀`. -/
theorem integral_norm_sq_tilted_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hmean : ∫ y, y ∂μ = 0) (hμ : MemLp id 2 μ)
    {r₀ : ℝ} (hsq : Integrable (fun y : E ↦ ‖y‖ ^ 2 * Real.exp (r₀ * ‖y‖)) μ)
    (hexp : Integrable (fun y : E ↦ Real.exp (r₀ * ‖y‖)) μ)
    {θ : E} (hθ : ‖θ‖ ≤ r₀) :
    ∫ y : E, ‖y‖ ^ 2 ∂(μ.tilted (fun y ↦ ⟪θ, y⟫_ℝ)) ≤
      ∫ y : E, ‖y‖ ^ 2 * Real.exp (r₀ * ‖y‖) ∂μ := by
  have hint_id : Integrable (id : E → E) μ := hμ.integrable one_le_two
  have hexp_θ : Integrable (fun y : E ↦ Real.exp ⟪θ, y⟫_ℝ) μ := integrable_exp_of_norm_le hexp hθ
  have hZ_ge : 1 ≤ ∫ y : E, Real.exp ⟪θ, y⟫_ℝ ∂μ := by
    have hint_in : Integrable (fun y : E ↦ ⟪θ, y⟫_ℝ) μ := (innerSL ℝ θ).integrable_comp hint_id
    have hmean_in : ∫ y : E, ⟪θ, y⟫_ℝ ∂μ = 0 := by simpa [hmean] using integral_inner hint_id θ
    calc (1 : ℝ) = Real.exp (∫ y : E, ⟪θ, y⟫_ℝ ∂μ) := by rw [hmean_in, Real.exp_zero]
      _ ≤ ∫ y : E, Real.exp ⟪θ, y⟫_ℝ ∂μ :=
          convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
            (ae_of_all _ fun _ ↦ mem_univ _) hint_in hexp_θ
  rw [integral_tilted]
  simp_rw [smul_eq_mul, div_eq_inv_mul, mul_assoc, integral_const_mul]
  calc (∫ y : E, Real.exp ⟪θ, y⟫_ℝ ∂μ)⁻¹ * ∫ y : E, Real.exp ⟪θ, y⟫_ℝ * ‖y‖ ^ 2 ∂μ
      ≤ 1 * ∫ y : E, Real.exp ⟪θ, y⟫_ℝ * ‖y‖ ^ 2 ∂μ := by
          refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ ↦ by positivity)
          exact inv_le_one_of_one_le₀ hZ_ge
    _ = ∫ y : E, Real.exp ⟪θ, y⟫_ℝ * ‖y‖ ^ 2 ∂μ := one_mul _
    _ ≤ ∫ y : E, ‖y‖ ^ 2 * Real.exp (r₀ * ‖y‖) ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity) hsq ?_
          filter_upwards with y
          rw [mul_comm (Real.exp ⟪θ, y⟫_ℝ)]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [Real.exp_le_exp]
          exact (le_abs_self _).trans ((abs_real_inner_le_norm θ y).trans
            (mul_le_mul_of_nonneg_right hθ (norm_nonneg y)))

end LocalExponentialAsymptotics

end ProbabilityTheory
