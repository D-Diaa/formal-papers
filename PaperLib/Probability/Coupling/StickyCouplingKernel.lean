module

public import PaperLib.Probability.Coupling.MarkovianCoupling
public import PaperLib.Probability.Coupling.MaximalCoupling
public import PaperLib.Probability.MarkovProcess.WeightedErgodicity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.MeasureTheory.Measure.Lattice
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Sticky Coupling Kernel for Discrete-Time Gaussian Steps

This module formalizes the discrete-time sticky coupling of multivariate Gaussian transition steps
with arbitrary measurable drifts, proves marginal preservation and maximal-coupling optimality in
total variation (including the non-vacuity witness in `d = 1`), and refutes the sign-flipped
`+ g` variant of the acceptance probability via an explicit 1D counterexample, following Durmus,
Eberle, Enfroy, Guillin, and Monmarché (2021), *Discrete sticky couplings of functional
autoregressive processes* (unpublished preprint), under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Set Filter TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

private lemma measurable_map_of_prod {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure β) [SFinite μ] (f : α → β → γ)
    (hf : Measurable (fun p : α × β ↦ f p.1 p.2)) : Measurable (fun a ↦ μ.map (f a)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hpair : Measurable (fun p : α × β ↦ s.indicator (1 : γ → ℝ≥0∞) (f p.1 p.2)) :=
    (measurable_const.indicator hs).comp hf
  have hmap : (fun a ↦ (μ.map (f a)) s) =
      fun a ↦ ∫⁻ b, s.indicator (1 : γ → ℝ≥0∞) (f a b) ∂μ := by
    ext a
    have hfa : Measurable (f a) := hf.comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hfa hs, ← lintegral_indicator_one (hfa hs)]; rfl
  rw [hmap]
  exact hpair.lintegral_prod_right'

/-! ### 1. Discrete-Time Gaussian Step Kernel -/

section GaussianStepKernel

/-- Discrete-time Gaussian transition kernel pushing `stdGaussian` along `g ↦ drift x + σ • g`. -/
def gaussianStepKernel (d : ℕ) (drift : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hdrift : Measurable drift) (σ : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) where
  toFun x := (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ drift x + σ • g)
  measurable' := measurable_map_of_prod _ _
    ((hdrift.comp measurable_fst).add (measurable_snd.const_smul σ))

/-- Definitional unfolding of `ProbabilityTheory.gaussianStepKernel`. -/
theorem gaussianStepKernel_def (d : ℕ) (drift : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hdrift : Measurable drift) (σ : ℝ) :
    (gaussianStepKernel d drift hdrift σ :
        EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))) =
      fun x ↦ (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ drift x + σ • g) := by
  ext x : 1; rw [gaussianStepKernel]; rfl

/-- Pointwise evaluation of `ProbabilityTheory.gaussianStepKernel`. -/
@[simp, grind =]
theorem gaussianStepKernel_apply (d : ℕ)
    (drift : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hdrift : Measurable drift) (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianStepKernel d drift hdrift σ x =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ drift x + σ • g) := by
  rw [gaussianStepKernel]; rfl

/-- `gaussianStepKernel` is a Markov kernel for any measurable drift and noise scale `σ : ℝ`. -/
instance isMarkovKernel_gaussianStepKernel (d : ℕ)
    (drift : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hdrift : Measurable drift) (σ : ℝ) :
    IsMarkovKernel (gaussianStepKernel d drift hdrift σ) :=
  ⟨fun x ↦ by
    rw [gaussianStepKernel_apply]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance⟩

/-- `gaussianStepKernel` evaluates to the multivariate Gaussian `N(drift x, σ² I)`. -/
theorem gaussianStepKernel_eq_multivariateGaussian (d : ℕ)
    (drift : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hdrift : Measurable drift) (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianStepKernel d drift hdrift σ x =
      multivariateGaussian (drift x) (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [gaussianStepKernel_apply, ← multivariateGaussian_zero_one]
  simpa using map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one (drift x) σ

/-- When `σ ≠ 0`, `gaussianStepKernel` has density `multivariateGaussianPDF (drift x) (σ² • 1)`. -/
theorem gaussianStepKernel_eq_withDensity (d : ℕ)
    (drift : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hdrift : Measurable drift) {σ : ℝ} (hσ : σ ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianStepKernel d drift hdrift σ x =
      volume.withDensity
        (multivariateGaussianPDF (drift x) (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  rw [gaussianStepKernel_eq_multivariateGaussian]
  exact multivariateGaussian_eq_withDensity (Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)) _

end GaussianStepKernel

/-! ### 2. Difference Vector, Unit Direction, and Sticky Acceptance Probabilities -/

section AcceptanceProbability

/-- Discrete drifted difference vector `driftY y - driftX x`. -/
def discreteDiffVec {E : Type*} [Sub E] (driftX driftY : E → E) (x y : E) : E :=
  driftY y - driftX x

/-- Definitional unfolding of `ProbabilityTheory.discreteDiffVec`. -/
theorem discreteDiffVec_def {E : Type*} [Sub E] (driftX driftY : E → E) :
    discreteDiffVec driftX driftY = fun x y ↦ driftY y - driftX x := by
  ext x y; rw [discreteDiffVec]

/-- Pointwise evaluation of `ProbabilityTheory.discreteDiffVec`. -/
@[simp, grind =]
theorem discreteDiffVec_apply {E : Type*} [Sub E] (driftX driftY : E → E) (x y : E) :
    discreteDiffVec driftX driftY x y = driftY y - driftX x := by rw [discreteDiffVec]

/-- The difference vector of a single drift evaluated at the same point vanishes. -/
theorem discreteDiffVec_self {E : Type*} [AddGroup E] (drift : E → E) (x : E) :
    discreteDiffVec drift drift x x = 0 := by rw [discreteDiffVec_apply, sub_self]

/-- Unit direction vector `‖v‖⁻¹ • v` (vanishing at `v = 0` since `0⁻¹ = 0`). -/
def normalizedDiffVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) : E :=
  ‖v‖⁻¹ • v

/-- Definitional unfolding of `ProbabilityTheory.normalizedDiffVec`. -/
theorem normalizedDiffVec_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (normalizedDiffVec : E → E) = fun v ↦ ‖v‖⁻¹ • v := by ext v; rw [normalizedDiffVec]

/-- Pointwise evaluation of `ProbabilityTheory.normalizedDiffVec`. -/
@[simp, grind =]
theorem normalizedDiffVec_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    normalizedDiffVec v = ‖v‖⁻¹ • v := by rw [normalizedDiffVec]

/-- Piecewise form of `ProbabilityTheory.normalizedDiffVec` with explicit zero case. -/
theorem normalizedDiffVec_eq_ite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] (v : E) : normalizedDiffVec v = if v = 0 then 0 else ‖v‖⁻¹ • v := by
  rw [normalizedDiffVec_apply]; split_ifs with hv <;> simp [hv]

/-- Normalization of the zero vector is zero. -/
theorem normalizedDiffVec_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    normalizedDiffVec (0 : E) = 0 := by simp

/-- Normalization of a nonzero vector `v` equals `‖v‖⁻¹ • v`. -/
theorem normalizedDiffVec_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} (_hv : v ≠ 0) : normalizedDiffVec v = ‖v‖⁻¹ • v := normalizedDiffVec_apply v

/-- The normalized direction vector always has norm at most `1`. -/
theorem norm_normalizedDiffVec_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) : ‖normalizedDiffVec v‖ ≤ 1 := by
  rw [normalizedDiffVec_apply, norm_smul, norm_inv, norm_norm]
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- A nonzero vector normalizes to unit norm. -/
theorem norm_normalizedDiffVec_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} (hv : v ≠ 0) : ‖normalizedDiffVec v‖ = 1 := by
  rw [normalizedDiffVec_apply, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Multiplying the normalized direction by `‖v‖` recovers `v`. -/
theorem smul_normalizedDiffVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    ‖v‖ • normalizedDiffVec v = v := by
  rw [normalizedDiffVec_apply, smul_smul]
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]

/-- Inner product identity `‖v‖ * inner ℝ g (normalizedDiffVec v) = inner ℝ g v`. -/
theorem norm_mul_inner_normalizedDiffVec {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v g : E) :
    ‖v‖ * inner ℝ g (normalizedDiffVec v) = inner ℝ g v := by
  rw [← real_inner_smul_right, smul_normalizedDiffVec]

/-- Closed form of the standard multivariate Gaussian density `multivariateGaussianPDFReal 0 1`. -/
theorem multivariateGaussianPDFReal_zero_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    multivariateGaussianPDFReal 0 (1 : Matrix (Fin d) (Fin d) ℝ) x =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) := by
  rw [multivariateGaussianPDFReal_def]; simp

/-- Symmetry of the standard multivariate Gaussian density under negation. -/
theorem multivariateGaussianPDFReal_zero_one_neg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    multivariateGaussianPDFReal 0 (1 : Matrix (Fin d) (Fin d) ℝ) (-x) =
      multivariateGaussianPDFReal 0 (1 : Matrix (Fin d) (Fin d) ℝ) x := by
  simp [multivariateGaussianPDFReal_zero_one]

/-- Invariance of the standard multivariate Gaussian density under Householder reflection. -/
theorem multivariateGaussianPDFReal_zero_one_mirrorMap {d : ℕ} (v g : EuclideanSpace ℝ (Fin d)) :
    multivariateGaussianPDFReal 0 (1 : Matrix (Fin d) (Fin d) ℝ)
        (mirrorMap LinearIsometry.id v g) =
      multivariateGaussianPDFReal 0 (1 : Matrix (Fin d) (Fin d) ℝ) g := by
  rw [multivariateGaussianPDFReal_zero_one, multivariateGaussianPDFReal_zero_one, norm_mirrorMap]

/-- `stdGaussian (EuclideanSpace ℝ (Fin d))` has density `multivariateGaussianPDF 0 1`. -/
theorem stdGaussian_eq_withDensity_multivariateGaussianPDF (d : ℕ) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) =
      volume.withDensity (multivariateGaussianPDF 0 (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [← multivariateGaussian_zero_one]
  exact multivariateGaussian_eq_withDensity Matrix.PosDef.one 0

/-- Repaired sticky acceptance probability `min 1 (φ_d(σ⁻¹ • v - g) / φ_d(g))`.
The sign `- g` (rather than `+ g`) ensures exact preservation of the second Gaussian marginal. -/
def gaussianStickyAcceptProb {d : ℕ} (σ : ℝ) (v g : EuclideanSpace ℝ (Fin d)) : ℝ :=
  min 1 (multivariateGaussianPDFReal 0 1 (σ⁻¹ • v - g) / multivariateGaussianPDFReal 0 1 g)

/-- Definitional unfolding of `ProbabilityTheory.gaussianStickyAcceptProb`. -/
theorem gaussianStickyAcceptProb_def {d : ℕ} (σ : ℝ) :
    gaussianStickyAcceptProb (d := d) σ = fun v g ↦ min 1
      (multivariateGaussianPDFReal 0 1 (σ⁻¹ • v - g) / multivariateGaussianPDFReal 0 1 g) := by
  ext v g; rw [gaussianStickyAcceptProb]

/-- Pointwise evaluation of `ProbabilityTheory.gaussianStickyAcceptProb`. -/
@[simp, grind =]
theorem gaussianStickyAcceptProb_apply {d : ℕ} (σ : ℝ) (v g : EuclideanSpace ℝ (Fin d)) :
    gaussianStickyAcceptProb σ v g = min 1
      (multivariateGaussianPDFReal 0 1 (σ⁻¹ • v - g) / multivariateGaussianPDFReal 0 1 g) := by
  rw [gaussianStickyAcceptProb]

/-- Exponential ratio form of `gaussianStickyAcceptProb`. -/
theorem gaussianStickyAcceptProb_eq_min_exp {d : ℕ} (σ : ℝ) (v g : EuclideanSpace ℝ (Fin d)) :
    gaussianStickyAcceptProb σ v g = min 1 (Real.exp (-((‖σ⁻¹ • v - g‖ ^ 2 - ‖g‖ ^ 2) / 2))) := by
  rw [gaussianStickyAcceptProb_apply, multivariateGaussianPDFReal_zero_one,
    multivariateGaussianPDFReal_zero_one]
  have hπ : (2 * Real.pi) ^ (-(d : ℝ) / 2) ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hπ, ← Real.exp_sub]; congr 2; ring

/-- Joint measurability of `gaussianStickyAcceptProb σ` in `(v, g)`. -/
@[fun_prop]
theorem measurable_gaussianStickyAcceptProb (d : ℕ) (σ : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      gaussianStickyAcceptProb σ p.1 p.2) := by
  simp_rw [gaussianStickyAcceptProb_eq_min_exp]
  exact measurable_const.min (Real.continuous_exp.measurable.comp (by fun_prop))

/-- Measurability of `gaussianStickyAcceptProb σ v` in `g`. -/
@[fun_prop]
theorem measurable_gaussianStickyAcceptProb_right {d : ℕ} (σ : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    Measurable (gaussianStickyAcceptProb σ v) :=
  (measurable_gaussianStickyAcceptProb d σ).comp (measurable_const.prodMk measurable_id)

/-- The sticky acceptance probability is always nonnegative. -/
theorem gaussianStickyAcceptProb_nonneg {d : ℕ} (σ : ℝ) (v g : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gaussianStickyAcceptProb σ v g := by
  rw [gaussianStickyAcceptProb_eq_min_exp]; exact le_min zero_le_one (Real.exp_nonneg _)

/-- The sticky acceptance probability is always at most `1`. -/
theorem gaussianStickyAcceptProb_le_one {d : ℕ} (σ : ℝ) (v g : EuclideanSpace ℝ (Fin d)) :
    gaussianStickyAcceptProb σ v g ≤ 1 := min_le_left _ _

/-- At zero difference vector `v = 0`, the sticky acceptance probability equals `1`. -/
theorem gaussianStickyAcceptProb_zero_vec {d : ℕ} (σ : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    gaussianStickyAcceptProb σ 0 g = 1 := by rw [gaussianStickyAcceptProb_eq_min_exp]; simp

/-- At `σ = 0`, `σ⁻¹ • v = 0`, so the sticky acceptance probability equals `1`. -/
theorem gaussianStickyAcceptProb_zero_sigma {d : ℕ} (v g : EuclideanSpace ℝ (Fin d)) :
    gaussianStickyAcceptProb 0 v g = 1 := by rw [gaussianStickyAcceptProb_eq_min_exp]; simp

/-- Equivalence of the `d`-dimensional sticky acceptance probability with its one-dimensional
radial projection formula along `normalizedDiffVec v`. -/
theorem gaussianStickyAcceptProb_eq_min_oneD {d : ℕ} (σ : ℝ) (v g : EuclideanSpace ℝ (Fin d)) :
    gaussianStickyAcceptProb σ v g =
      min 1 (gaussianPDFReal 0 1 (σ⁻¹ * ‖v‖ - inner ℝ g (normalizedDiffVec v)) /
        gaussianPDFReal 0 1 (inner ℝ g (normalizedDiffVec v))) := by
  have hnorm : ‖σ⁻¹ • v - g‖ ^ 2 - ‖g‖ ^ 2 =
      (σ⁻¹ * ‖v‖ - inner ℝ g (normalizedDiffVec v)) ^ 2 -
        (inner ℝ g (normalizedDiffVec v)) ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      show inner ℝ (σ⁻¹ • v) g = σ⁻¹ * (‖v‖ * inner ℝ g (normalizedDiffVec v)) by
        rw [real_inner_smul_left, real_inner_comm, norm_mul_inner_normalizedDiffVec]]
    ring
  rw [gaussianStickyAcceptProb_eq_min_exp, gaussianPDFReal_zero_one, gaussianPDFReal_zero_one]
  have hc : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hc, ← Real.exp_sub, hnorm]; congr 2; ring

/-- Nonnegative-`σ` variant of `gaussianStickyAcceptProb_eq_min_oneD` written with `|σ|⁻¹ * ‖v‖`. -/
theorem gaussianStickyAcceptProb_eq_min_oneD_of_nonneg {d : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (v g : EuclideanSpace ℝ (Fin d)) :
    gaussianStickyAcceptProb σ v g =
      min 1 (gaussianPDFReal 0 1 (|σ|⁻¹ * ‖v‖ - inner ℝ g (normalizedDiffVec v)) /
        gaussianPDFReal 0 1 (inner ℝ g (normalizedDiffVec v))) := by
  rw [abs_of_nonneg hσ, gaussianStickyAcceptProb_eq_min_oneD]

/-- Sign-flipped (`+ g`) sticky acceptance probability formula, included to refute its marginal
preservation (`exists_stickyCouplingKernelLiteral_not_isCoupling`). -/
def gaussianStickyAcceptProbLiteral {d : ℕ} (σ : ℝ) (v g : EuclideanSpace ℝ (Fin d)) : ℝ :=
  min 1 (multivariateGaussianPDFReal 0 1 (σ⁻¹ • v + g) / multivariateGaussianPDFReal 0 1 g)

/-- Definitional unfolding of `ProbabilityTheory.gaussianStickyAcceptProbLiteral`. -/
theorem gaussianStickyAcceptProbLiteral_def {d : ℕ} (σ : ℝ) :
    gaussianStickyAcceptProbLiteral (d := d) σ = fun v g ↦ min 1
      (multivariateGaussianPDFReal 0 1 (σ⁻¹ • v + g) / multivariateGaussianPDFReal 0 1 g) := by
  ext v g; rw [gaussianStickyAcceptProbLiteral]

/-- Pointwise evaluation of `ProbabilityTheory.gaussianStickyAcceptProbLiteral`. -/
@[simp, grind =]
theorem gaussianStickyAcceptProbLiteral_apply {d : ℕ} (σ : ℝ) (v g : EuclideanSpace ℝ (Fin d)) :
    gaussianStickyAcceptProbLiteral σ v g = min 1
      (multivariateGaussianPDFReal 0 1 (σ⁻¹ • v + g) / multivariateGaussianPDFReal 0 1 g) := by
  rw [gaussianStickyAcceptProbLiteral]

/-- Exponential ratio form of `gaussianStickyAcceptProbLiteral`. -/
theorem gaussianStickyAcceptProbLiteral_eq_min_exp {d : ℕ} (σ : ℝ)
    (v g : EuclideanSpace ℝ (Fin d)) :
    gaussianStickyAcceptProbLiteral σ v g =
      min 1 (Real.exp (-((‖σ⁻¹ • v + g‖ ^ 2 - ‖g‖ ^ 2) / 2))) := by
  rw [gaussianStickyAcceptProbLiteral_apply, multivariateGaussianPDFReal_zero_one,
    multivariateGaussianPDFReal_zero_one]
  have hπ : (2 * Real.pi) ^ (-(d : ℝ) / 2) ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hπ, ← Real.exp_sub]; congr 2; ring

/-- Joint measurability of `gaussianStickyAcceptProbLiteral σ` in `(v, g)`. -/
@[fun_prop]
theorem measurable_gaussianStickyAcceptProbLiteral (d : ℕ) (σ : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      gaussianStickyAcceptProbLiteral σ p.1 p.2) := by
  simp_rw [gaussianStickyAcceptProbLiteral_eq_min_exp]
  exact measurable_const.min (Real.continuous_exp.measurable.comp (by fun_prop))

/-- The literal `+ g` sticky acceptance probability is always nonnegative. -/
theorem gaussianStickyAcceptProbLiteral_nonneg {d : ℕ} (σ : ℝ) (v g : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gaussianStickyAcceptProbLiteral σ v g := by
  rw [gaussianStickyAcceptProbLiteral_eq_min_exp]; exact le_min zero_le_one (Real.exp_nonneg _)

/-- The literal `+ g` sticky acceptance probability is always at most `1`. -/
theorem gaussianStickyAcceptProbLiteral_le_one {d : ℕ} (σ : ℝ) (v g : EuclideanSpace ℝ (Fin d)) :
    gaussianStickyAcceptProbLiteral σ v g ≤ 1 := min_le_left _ _

/-- At zero difference vector `v = 0`, `gaussianStickyAcceptProbLiteral` equals `1`. -/
theorem gaussianStickyAcceptProbLiteral_zero_vec {d : ℕ} (σ : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    gaussianStickyAcceptProbLiteral σ 0 g = 1 := by
  rw [gaussianStickyAcceptProbLiteral_eq_min_exp]; simp

end AcceptanceProbability

/-! ### 3. Sticky Coupling Kernel, Marginal Preservation, and Maximal Coupling -/

section StickyCouplingKernel

private lemma isProbabilityMeasure_unitInterval :
    IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) := by
  refine ⟨?_⟩; rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num

private lemma unitInterval_snd_ae {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    ∀ᵐ gu : α × ℝ ∂(μ.prod ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))),
      gu.2 ∈ Icc (0 : ℝ) 1 :=
  (Measure.quasiMeasurePreserving_snd (μ := μ)
    (ν := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))).ae (ae_restrict_mem measurableSet_Icc)

private lemma unitInterval_Iic {p : ℝ} (hp1 : p ≤ 1) :
    ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) (Iic p) = ENNReal.ofReal p := by
  rw [Measure.restrict_apply measurableSet_Iic,
    show Iic p ∩ Icc (0 : ℝ) 1 = Icc 0 p from
      Set.ext fun u ↦ ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hp1⟩⟩,
    Real.volume_Icc, sub_zero]

private lemma unitInterval_Iic_compl {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) (Iic p)ᶜ = ENNReal.ofReal (1 - p) := by
  have := isProbabilityMeasure_unitInterval
  rw [measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ,
    unitInterval_Iic hp1, ← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hp0]

private lemma measurable_mirrorMap_pair (d : ℕ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      mirrorMap LinearIsometry.id p.1 p.2) := by
  rw [show (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      mirrorMap LinearIsometry.id p.1 p.2) =
      fun p ↦ p.2 - (2 * inner ℝ p.1 p.2 / ‖p.1‖ ^ 2) • p.1 from
    funext fun p ↦ by rw [mirrorMap_apply_eq, LinearIsometry.id_apply]]
  have hinner : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      inner ℝ p.1 p.2) := continuous_inner.measurable
  fun_prop

private lemma mirrorMap_id_smul_self {d : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    mirrorMap LinearIsometry.id v (c • v) = -(c • v) := by
  rw [map_smul]
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · rw [mirrorMap_eq_neg_of_apply (LinearIsometry.id_apply v), smul_neg]

private lemma measurableEquiv_inf_univ {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : Measure α) : (μ.map e ⊓ ν.map e) univ = (μ ⊓ ν) univ := by
  rw [Measure.inf_apply_measurable _ _ MeasurableSet.univ,
    Measure.inf_apply_measurable _ _ MeasurableSet.univ]
  refine le_antisymm (le_iInf₂ fun F hF ↦ ?_) (le_iInf₂ fun E hE ↦ ?_)
  · refine (iInf₂_le (e.symm ⁻¹' F) (e.symm.measurable hF)).trans_eq ?_
    simp only [inter_univ]
    rw [Measure.map_apply e.measurable (e.symm.measurable hF),
      Measure.map_apply e.measurable (MeasurableSet.univ.diff (e.symm.measurable hF)),
      show e ⁻¹' (e.symm ⁻¹' F) = F from Set.ext fun _ ↦ by simp,
      show e ⁻¹' (univ \ e.symm ⁻¹' F) = univ \ F from Set.ext fun _ ↦ by simp]
  · refine (iInf₂_le (e ⁻¹' E) (e.measurable hE)).trans_eq ?_
    simp only [inter_univ]
    rw [Measure.map_apply e.measurable hE,
      Measure.map_apply e.measurable (MeasurableSet.univ.diff hE),
      show e ⁻¹' (univ \ E) = univ \ e ⁻¹' E from Set.ext fun _ ↦ by simp]

private def stickyCouplingStepOf (d : ℕ)
    (acceptProb : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (driftX driftY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (gu : EuclideanSpace ℝ (Fin d) × ℝ) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (driftX z.1 + σ • gu.1,
    if gu.2 ≤ acceptProb σ (discreteDiffVec driftX driftY z.1 z.2) gu.1 then driftX z.1 + σ • gu.1
    else driftY z.2 + σ • mirrorMap LinearIsometry.id (discreteDiffVec driftX driftY z.1 z.2) gu.1)

private lemma measurable_stickyCouplingStepOf (d : ℕ)
    (acceptProb : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (driftX driftY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable driftX) (hy : Measurable driftY) (σ : ℝ)
    (haccept : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      acceptProb σ p.1 p.2)) :
    Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      stickyCouplingStepOf d acceptProb driftX driftY σ q.1 q.2) := by
  unfold stickyCouplingStepOf
  have hv : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × ℝ) ↦ discreteDiffVec driftX driftY q.1.1 q.1.2) :=
    (hy.comp (measurable_snd.comp measurable_fst)).sub
      (hx.comp (measurable_fst.comp measurable_fst))
  have hx' : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × ℝ) ↦ driftX q.1.1 + σ • q.2.1) :=
    (hx.comp (measurable_fst.comp measurable_fst)).add
      ((measurable_fst.comp measurable_snd).const_smul σ)
  have hcond := measurableSet_le (measurable_snd.comp measurable_snd)
    (haccept.comp (hv.prodMk (measurable_fst.comp measurable_snd)))
  have hmir := (measurable_mirrorMap_pair d).comp (hv.prodMk (measurable_fst.comp measurable_snd))
  exact hx'.prodMk (Measurable.ite hcond hx'
    ((hy.comp (measurable_snd.comp measurable_fst)).add (hmir.const_smul σ)))

private def stickyCouplingKernelOf (d : ℕ)
    (acceptProb : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (driftX driftY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable driftX) (hy : Measurable driftY) (σ : ℝ)
    (haccept : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      acceptProb σ p.1 p.2)) :
    Kernel (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) where
  toFun z := ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
    ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))).map
    (stickyCouplingStepOf d acceptProb driftX driftY σ z)
  measurable' := by
    have := isProbabilityMeasure_unitInterval
    exact measurable_map_of_prod _ _
      (measurable_stickyCouplingStepOf d acceptProb driftX driftY hx hy σ haccept)

private lemma isMarkovKernel_stickyCouplingKernelOf (d : ℕ)
    (acceptProb : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (driftX driftY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable driftX) (hy : Measurable driftY) (σ : ℝ)
    (haccept : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      acceptProb σ p.1 p.2)) :
    IsMarkovKernel (stickyCouplingKernelOf d acceptProb driftX driftY hx hy σ haccept) :=
  ⟨fun z ↦ by
    have := isProbabilityMeasure_unitInterval
    have hstep : Measurable (stickyCouplingStepOf d acceptProb driftX driftY σ z) :=
      (measurable_stickyCouplingStepOf d acceptProb driftX driftY hx hy σ haccept).comp
        (measurable_const.prodMk measurable_id)
    rw [stickyCouplingKernelOf]
    exact (Measure.isProbabilityMeasure_map_iff hstep.aemeasurable).mpr inferInstance⟩

private lemma stickyCouplingKernelOf_map_fst (d : ℕ)
    (acceptProb : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (driftX driftY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable driftX) (hy : Measurable driftY) (σ : ℝ)
    (haccept : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      acceptProb σ p.1 p.2))
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (stickyCouplingKernelOf d acceptProb driftX driftY hx hy σ haccept z).map Prod.fst =
      gaussianStepKernel d driftX hx σ z.1 := by
  have := isProbabilityMeasure_unitInterval
  have hstep : Measurable (stickyCouplingStepOf d acceptProb driftX driftY σ z) :=
    (measurable_stickyCouplingStepOf d acceptProb driftX driftY hx hy σ haccept).comp
      (measurable_const.prodMk measurable_id)
  rw [stickyCouplingKernelOf]
  change ((_ : Measure _).map (stickyCouplingStepOf d acceptProb driftX driftY σ z)).map
    Prod.fst = _
  rw [Measure.map_map measurable_fst hstep,
    show Prod.fst ∘ stickyCouplingStepOf d acceptProb driftX driftY σ z =
      (fun g ↦ driftX z.1 + σ • g) ∘ Prod.fst from rfl,
    ← Measure.map_map (by fun_prop) measurable_fst]
  change (Measure.fst _).map _ = _
  rw [Measure.fst_prod, gaussianStepKernel_apply]

private lemma stickyCouplingKernelOf_map_snd_apply (d : ℕ)
    (acceptProb : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (driftX driftY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable driftX) (hy : Measurable driftY) (σ : ℝ)
    (haccept : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      acceptProb σ p.1 p.2))
    (h0 : ∀ v g, 0 ≤ acceptProb σ v g) (h1 : ∀ v g, acceptProb σ v g ≤ 1)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    ((stickyCouplingKernelOf d acceptProb driftX driftY hx hy σ haccept z).map Prod.snd) B =
      ∫⁻ g, B.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (driftX z.1 + σ • g) *
          ENNReal.ofReal (acceptProb σ (discreteDiffVec driftX driftY z.1 z.2) g) +
        B.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
          (driftY z.2 + σ • mirrorMap LinearIsometry.id
            (discreteDiffVec driftX driftY z.1 z.2) g) *
          ENNReal.ofReal (1 - acceptProb σ (discreteDiffVec driftX driftY z.1 z.2) g)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  classical
  have := isProbabilityMeasure_unitInterval
  let E := EuclideanSpace ℝ (Fin d)
  let v := discreteDiffVec driftX driftY z.1 z.2
  let x' : E → E := fun g ↦ driftX z.1 + σ • g
  let y_r : E → E := fun g ↦ driftY z.2 + σ • mirrorMap LinearIsometry.id v g
  let p := acceptProb σ v
  have hp_meas : Measurable p := haccept.comp (measurable_const.prodMk measurable_id)
  have hx'_meas : Measurable x' := measurable_const.add (measurable_id.const_smul σ)
  have hyr_meas : Measurable y_r := measurable_const.add
    (((measurable_mirrorMap_pair d).comp (measurable_const.prodMk measurable_id)).const_smul σ)
  have hsnd_meas : Measurable (fun gu : E × ℝ ↦ if gu.2 ≤ p gu.1 then x' gu.1 else y_r gu.1) :=
    Measurable.ite (measurableSet_le measurable_snd (hp_meas.comp measurable_fst))
      (hx'_meas.comp measurable_fst) (hyr_meas.comp measurable_fst)
  have hstep : Measurable (stickyCouplingStepOf d acceptProb driftX driftY σ z) :=
    (measurable_stickyCouplingStepOf d acceptProb driftX driftY hx hy σ haccept).comp
      (measurable_const.prodMk measurable_id)
  rw [stickyCouplingKernelOf]
  change (((_ : Measure _).map
    (stickyCouplingStepOf d acceptProb driftX driftY σ z)).map Prod.snd) B = _
  rw [Measure.map_map measurable_snd hstep]
  change ((_ : Measure _).map (fun gu : E × ℝ ↦ if gu.2 ≤ p gu.1 then x' gu.1 else y_r gu.1)) B = _
  rw [Measure.map_apply hsnd_meas hB, ← lintegral_indicator_one (hsnd_meas hB)]
  have hB_ind : Measurable (B.indicator (1 : E → ℝ≥0∞)) := measurable_const.indicator hB
  have hprod :
      (∫⁻ gu : E × ℝ,
          ((fun gu : E × ℝ ↦ if gu.2 ≤ p gu.1 then x' gu.1 else y_r gu.1) ⁻¹' B).indicator
            (1 : E × ℝ → ℝ≥0∞) gu
          ∂((stdGaussian E).prod ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)))) =
        ∫⁻ g : E, ∫⁻ u : ℝ, B.indicator (1 : E → ℝ≥0∞) (if u ≤ p g then x' g else y_r g)
          ∂((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) ∂stdGaussian E := by
    refine (lintegral_prod _ ?_).trans (lintegral_congr fun g ↦ lintegral_congr fun u ↦ ?_)
    · rw [show ((fun gu : E × ℝ ↦ if gu.2 ≤ p gu.1 then x' gu.1 else y_r gu.1) ⁻¹' B).indicator
          (1 : E × ℝ → ℝ≥0∞) =
          fun gu : E × ℝ ↦ B.indicator (1 : E → ℝ≥0∞) (if gu.2 ≤ p gu.1 then x' gu.1 else y_r gu.1)
          from funext fun _ ↦ by simp [indicator_apply]]
      exact (hB_ind.comp hsnd_meas).aemeasurable
    · simp [indicator_apply]
  rw [hprod]
  refine lintegral_congr fun g ↦ ?_
  have hIic_m : Measurable ((Iic (p g)).indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞))) :=
    measurable_const.indicator measurableSet_Iic
  have hIic_cm : Measurable ((Iic (p g))ᶜ.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞))) :=
    measurable_const.indicator measurableSet_Iic.compl
  rw [show (fun u : ℝ ↦ B.indicator (1 : E → ℝ≥0∞) (if u ≤ p g then x' g else y_r g)) =
      fun u : ℝ ↦ B.indicator (1 : E → ℝ≥0∞) (x' g) * (Iic (p g)).indicator (fun _ ↦ 1) u +
        B.indicator (1 : E → ℝ≥0∞) (y_r g) * (Iic (p g))ᶜ.indicator (fun _ ↦ 1) u from
      funext fun u ↦ by
        by_cases hu : u ≤ p g
        · simp [hu]
        · have hgt := lt_of_not_ge hu; simp [hu, hgt],
    lintegral_add_left (hIic_m.const_mul _), lintegral_const_mul _ hIic_m,
    lintegral_const_mul _ hIic_cm, lintegral_indicator_const measurableSet_Iic,
    lintegral_indicator_const measurableSet_Iic.compl, one_mul, one_mul,
    unitInterval_Iic (h1 v g), unitInterval_Iic_compl (h0 v g) (h1 v g)]

/-- Discrete-time sticky reflection-or-coalescence Markov kernel coupling
`gaussianStepKernel d driftX hx σ` and `gaussianStepKernel d driftY hy σ`. -/
def stickyCouplingKernel (d : ℕ)
    (driftX driftY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable driftX) (hy : Measurable driftY) (σ : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  stickyCouplingKernelOf d gaussianStickyAcceptProb driftX driftY hx hy σ
    (measurable_gaussianStickyAcceptProb d σ)

/-- Definitional unfolding of `ProbabilityTheory.stickyCouplingKernel`. -/
theorem stickyCouplingKernel_def (d : ℕ)
    (driftX driftY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable driftX) (hy : Measurable driftY) (σ : ℝ) :
    (stickyCouplingKernel d driftX driftY hx hy σ :
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
          Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) = fun z ↦
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))).map
        (fun gu ↦ let v := discreteDiffVec driftX driftY z.1 z.2; let x' := driftX z.1 + σ • gu.1
          (x', if gu.2 ≤ gaussianStickyAcceptProb σ v gu.1 then x'
            else driftY z.2 + σ • mirrorMap LinearIsometry.id v gu.1)) := by
  ext z : 1; dsimp only [stickyCouplingKernel, stickyCouplingKernelOf, stickyCouplingStepOf]; rfl

/-- Pointwise evaluation of `ProbabilityTheory.stickyCouplingKernel`. -/
@[simp, grind =]
theorem stickyCouplingKernel_apply (d : ℕ)
    (driftX driftY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable driftX) (hy : Measurable driftY) (σ : ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    stickyCouplingKernel d driftX driftY hx hy σ z =
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))).map
        (fun gu ↦ let v := discreteDiffVec driftX driftY z.1 z.2; let x' := driftX z.1 + σ • gu.1
          (x', if gu.2 ≤ gaussianStickyAcceptProb σ v gu.1 then x'
            else driftY z.2 + σ • mirrorMap LinearIsometry.id v gu.1)) := by
  dsimp only [stickyCouplingKernel, stickyCouplingKernelOf, stickyCouplingStepOf]; rfl

/-- `stickyCouplingKernel` is a Markov kernel for any measurable drifts and `σ : ℝ`. -/
instance isMarkovKernel_stickyCouplingKernel (d : ℕ)
    (driftX driftY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable driftX) (hy : Measurable driftY) (σ : ℝ) :
    IsMarkovKernel (stickyCouplingKernel d driftX driftY hx hy σ) :=
  isMarkovKernel_stickyCouplingKernelOf d gaussianStickyAcceptProb driftX driftY hx hy σ
    (measurable_gaussianStickyAcceptProb d σ)

/-- The first marginal of `stickyCouplingKernel` is `gaussianStepKernel d driftX hx σ`. -/
theorem stickyCouplingKernel_map_fst (d : ℕ)
    (driftX driftY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable driftX) (hy : Measurable driftY) (σ : ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (stickyCouplingKernel d driftX driftY hx hy σ z).map Prod.fst =
      gaussianStepKernel d driftX hx σ z.1 :=
  stickyCouplingKernelOf_map_fst d gaussianStickyAcceptProb driftX driftY hx hy σ
    (measurable_gaussianStickyAcceptProb d σ) z

private lemma pdf_mul_acceptProb {d : ℕ} (σ : ℝ) (v g : EuclideanSpace ℝ (Fin d)) :
    multivariateGaussianPDFReal 0 1 g * gaussianStickyAcceptProb σ v g =
      min (multivariateGaussianPDFReal 0 1 g)
        (multivariateGaussianPDFReal 0 1 (σ⁻¹ • v - g)) := by
  have hpos : 0 < multivariateGaussianPDFReal 0 (1 : Matrix (Fin d) (Fin d) ℝ) g :=
    multivariateGaussianPDFReal_pos Matrix.PosDef.one.det_pos 0 g
  rw [gaussianStickyAcceptProb_apply, mul_min_of_nonneg _ _ hpos.le, mul_one,
    mul_div_cancel₀ _ hpos.ne']

private lemma pdf_mul_one_sub_acceptProb {d : ℕ} (σ : ℝ) (v g : EuclideanSpace ℝ (Fin d)) :
    multivariateGaussianPDFReal 0 1 g * (1 - gaussianStickyAcceptProb σ v g) =
      multivariateGaussianPDFReal 0 1 g - min (multivariateGaussianPDFReal 0 1 g)
        (multivariateGaussianPDFReal 0 1 (σ⁻¹ • v - g)) := by
  rw [mul_sub, mul_one, pdf_mul_acceptProb]

private lemma pdf_mirrorMap_sub {d : ℕ} (σ : ℝ) (v h : EuclideanSpace ℝ (Fin d)) :
    multivariateGaussianPDFReal 0 (1 : Matrix (Fin d) (Fin d) ℝ)
        (σ⁻¹ • v - mirrorMap LinearIsometry.id v h) =
      multivariateGaussianPDFReal 0 1 (h + σ⁻¹ • v) := by
  rw [show σ⁻¹ • v - mirrorMap LinearIsometry.id v h =
      -(mirrorMap LinearIsometry.id v (h + σ⁻¹ • v)) by
      rw [map_add, mirrorMap_id_smul_self]; abel,
    multivariateGaussianPDFReal_zero_one_neg, multivariateGaussianPDFReal_zero_one_mirrorMap]

private lemma gaussianStepKernel_eval (d : ℕ)
    (drift : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hdrift : Measurable drift) (σ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    gaussianStepKernel d drift hdrift σ x B =
      ∫⁻ g, B.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (drift x + σ • g)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have hm : Measurable (fun g : EuclideanSpace ℝ (Fin d) ↦ drift x + σ • g) := by fun_prop
  rw [gaussianStepKernel_apply, Measure.map_apply hm hB, ← lintegral_indicator_one (hm hB)]; rfl

/-- For any nonzero scale `σ ≠ 0`, the second marginal of `stickyCouplingKernel` is
`gaussianStepKernel d driftY hy σ`. -/
theorem stickyCouplingKernel_map_snd (d : ℕ)
    (driftX driftY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable driftX) (hy : Measurable driftY) {σ : ℝ} (hσ : σ ≠ 0)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (stickyCouplingKernel d driftX driftY hx hy σ z).map Prod.snd =
      gaussianStepKernel d driftY hy σ z.2 := by
  let E := EuclideanSpace ℝ (Fin d)
  let v := discreteDiffVec driftX driftY z.1 z.2
  let x' : E → E := fun g ↦ driftX z.1 + σ • g
  let y_r : E → E := fun g ↦ driftY z.2 + σ • mirrorMap LinearIsometry.id v g
  let p := gaussianStickyAcceptProb σ v
  have hp_meas : Measurable p := measurable_gaussianStickyAcceptProb_right σ v
  have hx'_meas : Measurable x' := measurable_const.add (measurable_id.const_smul σ)
  have hyr_meas : Measurable y_r := measurable_const.add
    (((measurable_mirrorMap_pair d).comp (measurable_const.prodMk measurable_id)).const_smul σ)
  refine Measure.ext fun B hB ↦ ?_
  have hB_ind : Measurable (B.indicator (1 : E → ℝ≥0∞)) := measurable_const.indicator hB
  rw [stickyCouplingKernel, stickyCouplingKernelOf_map_snd_apply d gaussianStickyAcceptProb
    driftX driftY hx hy σ (measurable_gaussianStickyAcceptProb d σ)
    (gaussianStickyAcceptProb_nonneg σ) (gaussianStickyAcceptProb_le_one σ) z hB,
    stdGaussian_eq_withDensity_multivariateGaussianPDF d,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_multivariateGaussianPDF 0 1)]
  swap
  · exact ((hB_ind.comp hx'_meas).mul (ENNReal.measurable_ofReal.comp hp_meas)).add
      ((hB_ind.comp hyr_meas).mul (ENNReal.measurable_ofReal.comp (measurable_const.sub hp_meas)))
  have hpt :
      (fun g ↦ multivariateGaussianPDF 0 (1 : Matrix (Fin d) (Fin d) ℝ) g *
          (B.indicator (1 : E → ℝ≥0∞) (x' g) * ENNReal.ofReal (p g) +
            B.indicator (1 : E → ℝ≥0∞) (y_r g) * ENNReal.ofReal (1 - p g))) =
        fun g ↦ B.indicator (1 : E → ℝ≥0∞) (x' g) * ENNReal.ofReal
            (min (multivariateGaussianPDFReal 0 1 g)
              (multivariateGaussianPDFReal 0 1 (σ⁻¹ • v - g))) +
          B.indicator (1 : E → ℝ≥0∞) (y_r g) * ENNReal.ofReal
            (multivariateGaussianPDFReal 0 1 g -
              min (multivariateGaussianPDFReal 0 1 g)
                (multivariateGaussianPDFReal 0 1 (σ⁻¹ • v - g))) := by
    ext g; rw [multivariateGaussianPDF_def]; dsimp only
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_comm (ENNReal.ofReal _),
      mul_comm (ENNReal.ofReal _), mul_assoc (B.indicator _ _), mul_assoc (B.indicator _ _),
      ← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ _),
      pdf_mul_acceptProb, pdf_mul_one_sub_acceptProb]
  dsimp only [Pi.mul_apply]
  rw [hpt, lintegral_add_left]
  swap
  · exact (hB_ind.comp hx'_meas).mul (ENNReal.measurable_ofReal.comp
      ((measurable_multivariateGaussianPDFReal 0 1).min
        ((measurable_multivariateGaussianPDFReal 0 1).comp (measurable_const.sub measurable_id))))
  have hT1 :
      (∫⁻ g, B.indicator (1 : E → ℝ≥0∞) (x' g) * ENNReal.ofReal
          (min (multivariateGaussianPDFReal 0 1 g)
            (multivariateGaussianPDFReal 0 1 (σ⁻¹ • v - g))) ∂volume) =
        ∫⁻ h, B.indicator (1 : E → ℝ≥0∞) (driftY z.2 + σ • h) * ENNReal.ofReal
          (min (multivariateGaussianPDFReal 0 1 (h + σ⁻¹ • v))
            (multivariateGaussianPDFReal 0 1 h)) ∂volume := by
    rw [← lintegral_add_right_eq_self _ (σ⁻¹ • v)]
    refine lintegral_congr fun h ↦ ?_
    have hx_shift : x' (h + σ⁻¹ • v) = driftY z.2 + σ • h := by
      simp only [x', smul_add, smul_smul, mul_inv_cancel₀ hσ, one_smul, v, discreteDiffVec_apply]
      abel
    rw [hx_shift, show σ⁻¹ • v - (h + σ⁻¹ • v) = -h by abel,
      multivariateGaussianPDFReal_zero_one_neg]
  have hT2 :
      (∫⁻ g, B.indicator (1 : E → ℝ≥0∞) (y_r g) * ENNReal.ofReal
          (multivariateGaussianPDFReal 0 1 g -
            min (multivariateGaussianPDFReal 0 1 g)
              (multivariateGaussianPDFReal 0 1 (σ⁻¹ • v - g))) ∂volume) =
        ∫⁻ h, B.indicator (1 : E → ℝ≥0∞) (driftY z.2 + σ • h) * ENNReal.ofReal
          (multivariateGaussianPDFReal 0 1 h -
            min (multivariateGaussianPDFReal 0 1 h)
              (multivariateGaussianPDFReal 0 1 (h + σ⁻¹ • v))) ∂volume := by
    let R := mirrorMapEquiv (LinearIsometryEquiv.refl ℝ E) v
    rw [← (R.measurePreserving : MeasurePreserving R volume volume).lintegral_comp_emb
      R.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
    refine lintegral_congr fun h ↦ ?_
    have hR : R h = mirrorMap LinearIsometry.id v h := by
      rw [mirrorMapEquiv_apply, mirrorMap_apply]; rfl
    rw [show y_r (R h) = driftY z.2 + σ • h by simp only [y_r, hR, mirrorMap_id_involutive], hR,
      multivariateGaussianPDFReal_zero_one_mirrorMap, pdf_mirrorMap_sub]
  rw [hT1, hT2, ← lintegral_add_left]
  swap
  · exact (hB_ind.comp (measurable_const.add (measurable_id.const_smul σ))).mul
      (ENNReal.measurable_ofReal.comp
        (((measurable_multivariateGaussianPDFReal 0 1).comp (measurable_id.add_const _)).min
          (measurable_multivariateGaussianPDFReal 0 1)))
  have hsum :
      (fun h ↦ B.indicator (1 : E → ℝ≥0∞) (driftY z.2 + σ • h) * ENNReal.ofReal
            (min (multivariateGaussianPDFReal 0 1 (h + σ⁻¹ • v))
              (multivariateGaussianPDFReal 0 1 h)) +
          B.indicator (1 : E → ℝ≥0∞) (driftY z.2 + σ • h) * ENNReal.ofReal
            (multivariateGaussianPDFReal 0 1 h -
              min (multivariateGaussianPDFReal 0 1 h)
                (multivariateGaussianPDFReal 0 1 (h + σ⁻¹ • v)))) =
        fun h ↦ multivariateGaussianPDF 0 (1 : Matrix (Fin d) (Fin d) ℝ) h *
          B.indicator (1 : E → ℝ≥0∞) (driftY z.2 + σ • h) := funext fun h ↦ by
    rw [← mul_add, ← ENNReal.ofReal_add (le_min (multivariateGaussianPDFReal_nonneg _ _ _)
        (multivariateGaussianPDFReal_nonneg _ _ _)) (sub_nonneg.mpr (min_le_left _ _)),
      min_comm (multivariateGaussianPDFReal 0 1 (h + σ⁻¹ • v)), add_sub_cancel,
      multivariateGaussianPDF_def]
    dsimp only; rw [mul_comm]
  rw [hsum, gaussianStepKernel_eval d driftY hy σ z.2 hB,
    stdGaussian_eq_withDensity_multivariateGaussianPDF d]
  change _ = ∫⁻ g, (B.indicator (1 : E → ℝ≥0∞) ∘ fun g ↦ driftY z.2 + σ • g) g
    ∂volume.withDensity (multivariateGaussianPDF 0 1)
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_multivariateGaussianPDF 0 1)
    (hB_ind.comp (by fun_prop))]
  rfl

/-- For `σ ≠ 0`, `stickyCouplingKernel` is a genuine coupling of the two Gaussian step kernels. -/
theorem isCoupling_stickyCouplingKernel (d : ℕ)
    (driftX driftY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable driftX) (hy : Measurable driftY) {σ : ℝ} (hσ : σ ≠ 0)
    (x y : EuclideanSpace ℝ (Fin d)) :
    IsCoupling (stickyCouplingKernel d driftX driftY hx hy σ (x, y))
      (gaussianStepKernel d driftX hx σ x) (gaussianStepKernel d driftY hy σ y) :=
  ⟨stickyCouplingKernel_map_fst d driftX driftY hx hy σ (x, y),
    stickyCouplingKernel_map_snd d driftX driftY hx hy hσ (x, y)⟩

/-- Extended Lebesgue integral of the sticky acceptance probability against `stdGaussian` equals
the lattice meet overlap mass `(μ ⊓ ν) Set.univ` of the two Gaussian step distributions. -/
theorem lintegral_gaussianStickyAcceptProb_stdGaussian (d : ℕ)
    (driftX driftY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable driftX) (hy : Measurable driftY) {σ : ℝ} (hσ : σ ≠ 0)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ g, ENNReal.ofReal (gaussianStickyAcceptProb σ (discreteDiffVec driftX driftY x y) g)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      (gaussianStepKernel d driftX hx σ x ⊓ gaussianStepKernel d driftY hy σ y) univ := by
  let E := EuclideanSpace ℝ (Fin d)
  let v := discreteDiffVec driftX driftY x y
  let e : E ≃ᵐ E :=
    { toFun := fun g ↦ driftX x + σ • g
      invFun := fun z ↦ σ⁻¹ • (z - driftX x)
      left_inv := fun g ↦ by simp [smul_smul, inv_mul_cancel₀ hσ]
      right_inv := fun z ↦ by simp [smul_smul, mul_inv_cancel₀ hσ]
      measurable_toFun := measurable_const.add (measurable_id.const_smul σ)
      measurable_invFun := (measurable_id.sub_const _).const_smul σ⁻¹ }
  let μ₀ := volume.withDensity (multivariateGaussianPDF 0 (1 : Matrix (Fin d) (Fin d) ℝ))
  let ν₀ := volume.withDensity
    (fun g ↦ multivariateGaussianPDF 0 (1 : Matrix (Fin d) (Fin d) ℝ) (g - σ⁻¹ • v))
  have hμ : gaussianStepKernel d driftX hx σ x = μ₀.map e := by
    rw [gaussianStepKernel_apply, stdGaussian_eq_withDensity_multivariateGaussianPDF d]; rfl
  have hν : gaussianStepKernel d driftY hy σ y = ν₀.map e := by
    have hshift : (stdGaussian E).map (fun h ↦ h + σ⁻¹ • v) = ν₀ := by
      rw [stdGaussian_eq_withDensity_multivariateGaussianPDF d, Measure.map_add_right_withDensity]
    have hcomp : (fun h : E ↦ driftY y + σ • h) = (e : E → E) ∘ fun h ↦ h + σ⁻¹ • v := funext
      fun h ↦ by
        change driftY y + σ • h = driftX x + σ • (h + σ⁻¹ • v)
        rw [smul_add, smul_smul, mul_inv_cancel₀ hσ, one_smul]
        simp only [v, discreteDiffVec_apply]; abel
    have hf : Measurable (fun h : E ↦ h + σ⁻¹ • v) := measurable_id.add_const _
    rw [gaussianStepKernel_apply, hcomp, ← Measure.map_map e.measurable hf, hshift]
  have hinf : μ₀ ⊓ ν₀ =
      volume.withDensity (multivariateGaussianPDF 0 (1 : Matrix (Fin d) (Fin d) ℝ) ⊓
        fun g ↦ multivariateGaussianPDF 0 (1 : Matrix (Fin d) (Fin d) ℝ) (g - σ⁻¹ • v)) :=
    Measure.withDensity_inf volume (measurable_multivariateGaussianPDF 0 1)
      ((measurable_multivariateGaussianPDF 0 1).comp (measurable_id.sub_const _))
  rw [hμ, hν, measurableEquiv_inf_univ e μ₀ ν₀, hinf, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ, stdGaussian_eq_withDensity_multivariateGaussianPDF d]
  change ∫⁻ g, (ENNReal.ofReal ∘ gaussianStickyAcceptProb σ v) g
    ∂volume.withDensity (multivariateGaussianPDF 0 (1 : Matrix (Fin d) (Fin d) ℝ)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_multivariateGaussianPDF 0 1)
    (ENNReal.measurable_ofReal.comp (measurable_gaussianStickyAcceptProb_right σ v))]
  refine lintegral_congr fun g ↦ ?_
  have hneg : multivariateGaussianPDFReal 0 (1 : Matrix (Fin d) (Fin d) ℝ) (g - σ⁻¹ • v) =
      multivariateGaussianPDFReal 0 1 (σ⁻¹ • v - g) := by
    rw [← neg_sub (σ⁻¹ • v) g, multivariateGaussianPDFReal_zero_one_neg]
  dsimp only [Pi.mul_apply, Pi.inf_apply, Function.comp_apply]
  rw [multivariateGaussianPDF_def]; dsimp only
  rw [← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ _), pdf_mul_acceptProb, ← hneg]
  exact ENNReal.ofReal_min _ _

/-- Exact overlap identity: the expected sticky acceptance probability equals
`1 - 2⁻¹ * tvDist (gaussianStepKernel ... x) (gaussianStepKernel ... y)`. -/
theorem integral_gaussianStickyAcceptProb_stdGaussian (d : ℕ)
    (driftX driftY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable driftX) (hy : Measurable driftY) {σ : ℝ} (hσ : σ ≠ 0)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ∫ g, gaussianStickyAcceptProb σ (discreteDiffVec driftX driftY x y) g
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      1 - 2⁻¹ * tvDist (gaussianStepKernel d driftX hx σ x)
        (gaussianStepKernel d driftY hy σ y) := by
  let v := discreteDiffVec driftX driftY x y
  rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (gaussianStickyAcceptProb_nonneg σ v))
      (measurable_gaussianStickyAcceptProb_right σ v).aestronglyMeasurable,
    lintegral_gaussianStickyAcceptProb_stdGaussian d driftX driftY hx hy hσ x y,
    tvDist_eq_two_mul_real_univ_sub_inf_real_univ (by simp),
    show (gaussianStepKernel d driftX hx σ x).real univ = 1 by simp, measureReal_def]
  ring

/-- Weighted total-variation formulation of `integral_gaussianStickyAcceptProb_stdGaussian` with
unit weight `fun _ ↦ 1`. -/
theorem integral_gaussianStickyAcceptProb_stdGaussian_eq_one_sub_half_weightedTVDist (d : ℕ)
    (driftX driftY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable driftX) (hy : Measurable driftY) {σ : ℝ} (hσ : σ ≠ 0)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ∫ g, gaussianStickyAcceptProb σ (discreteDiffVec driftX driftY x y) g
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      1 - 2⁻¹ * weightedTVDist (fun _ ↦ 1) (gaussianStepKernel d driftX hx σ x)
        (gaussianStepKernel d driftY hy σ y) := by
  rw [weightedTVDist_one, integral_gaussianStickyAcceptProb_stdGaussian d driftX driftY hx hy hσ]

/-- Diagonal coalescence probability of `stickyCouplingKernel` equals the exact lattice meet mass
`(gaussianStepKernel d driftX hx σ x ⊓ gaussianStepKernel d driftY hy σ y) Set.univ`. -/
theorem stickyCouplingKernel_diagonal (d : ℕ)
    (driftX driftY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable driftX) (hy : Measurable driftY) {σ : ℝ} (hσ : σ ≠ 0)
    (x y : EuclideanSpace ℝ (Fin d)) :
    stickyCouplingKernel d driftX driftY hx hy σ (x, y) (diagonal (EuclideanSpace ℝ (Fin d))) =
      (gaussianStepKernel d driftX hx σ x ⊓ gaussianStepKernel d driftY hy σ y) univ := by
  refine le_antisymm
    (measure_diagonal_le_inf_univ (isCoupling_stickyCouplingKernel d driftX driftY hx hy hσ x y)) ?_
  rw [← lintegral_gaussianStickyAcceptProb_stdGaussian d driftX driftY hx hy hσ x y]
  have := isProbabilityMeasure_unitInterval
  let E := EuclideanSpace ℝ (Fin d)
  let p := gaussianStickyAcceptProb σ (discreteDiffVec driftX driftY x y)
  let base := (stdGaussian E).prod ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))
  have hstep :
      Measurable (stickyCouplingStepOf d gaussianStickyAcceptProb driftX driftY σ (x, y)) :=
    (measurable_stickyCouplingStepOf d gaussianStickyAcceptProb driftX driftY hx hy σ
      (measurable_gaussianStickyAcceptProb d σ)).comp (measurable_const.prodMk measurable_id)
  rw [stickyCouplingKernel]
  change _ ≤ (base.map (stickyCouplingStepOf d gaussianStickyAcceptProb driftX driftY σ (x, y)))
    (diagonal E)
  rw [Measure.map_apply hstep measurableSet_diagonal,
    ← lintegral_indicator_one (hstep measurableSet_diagonal)]
  have hset : MeasurableSet {gu : E × ℝ | gu.2 ≤ p gu.1} := measurableSet_le measurable_snd
    ((measurable_gaussianStickyAcceptProb_right σ _).comp measurable_fst)
  have hprod_eq :
      (∫⁻ gu : E × ℝ, {gu : E × ℝ | gu.2 ≤ p gu.1}.indicator (1 : E × ℝ → ℝ≥0∞) gu ∂base) =
        ∫⁻ g : E, ∫⁻ u : ℝ, {gu : E × ℝ | gu.2 ≤ p gu.1}.indicator (1 : E × ℝ → ℝ≥0∞) (g, u)
          ∂((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) ∂stdGaussian E :=
    lintegral_prod _ (measurable_const.indicator hset).aemeasurable
  have hacc :
      (∫⁻ g, ENNReal.ofReal (p g) ∂stdGaussian E) ≤
        ∫⁻ gu : E × ℝ, {gu : E × ℝ | gu.2 ≤ p gu.1}.indicator (1 : E × ℝ → ℝ≥0∞) gu ∂base := by
    rw [hprod_eq]
    refine le_of_eq (lintegral_congr fun g ↦ ?_)
    have hslice : (fun u : ℝ ↦ {gu : E × ℝ | gu.2 ≤ p gu.1}.indicator (1 : E × ℝ → ℝ≥0∞) (g, u)) =
        (Iic (p g)).indicator (1 : ℝ → ℝ≥0∞) := by
      ext u; by_cases hu : u ≤ p g <;> simp [hu]
    rw [hslice, lintegral_indicator_one measurableSet_Iic,
      unitInterval_Iic (gaussianStickyAcceptProb_le_one σ _ g)]
  refine le_trans hacc (lintegral_mono fun gu ↦ ?_)
  by_cases hgu : gu.2 ≤ p gu.1
  · have hmem : stickyCouplingStepOf d gaussianStickyAcceptProb driftX driftY σ (x, y) gu ∈
        diagonal E := by
      dsimp only [stickyCouplingStepOf]
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hgu hnot, mem_diagonal_iff]
    change ({gu : E × ℝ | gu.2 ≤ p gu.1}.indicator (1 : E × ℝ → ℝ≥0∞)) gu ≤
      ((stickyCouplingStepOf d gaussianStickyAcceptProb driftX driftY σ (x, y)) ⁻¹'
        diagonal E).indicator (1 : E × ℝ → ℝ≥0∞) gu
    rw [indicator_of_mem hgu, indicator_of_mem (Set.mem_preimage.mpr hmem)]
  · change ({gu : E × ℝ | gu.2 ≤ p gu.1}.indicator (1 : E × ℝ → ℝ≥0∞)) gu ≤ _
    rw [indicator_of_notMem hgu]
    exact zero_le

/-- Optimality theorem: for `σ ≠ 0`, `stickyCouplingKernel` is a maximal coupling of
`gaussianStepKernel d driftX hx σ x` and `gaussianStepKernel d driftY hy σ y`. -/
theorem isMaximalCoupling_stickyCouplingKernel (d : ℕ)
    (driftX driftY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable driftX) (hy : Measurable driftY) {σ : ℝ} (hσ : σ ≠ 0)
    (x y : EuclideanSpace ℝ (Fin d)) :
    IsMaximalCoupling (stickyCouplingKernel d driftX driftY hx hy σ (x, y))
      (gaussianStepKernel d driftX hx σ x) (gaussianStepKernel d driftY hy σ y) :=
  isMaximalCoupling_iff.mpr
    ⟨isCoupling_stickyCouplingKernel d driftX driftY hx hy hσ x y,
      stickyCouplingKernel_diagonal d driftX driftY hx hy hσ x y⟩

/-- Along the diagonal `(x, x)` with common drift `drift`, `stickyCouplingKernel` reduces to the
diagonal coupling of `gaussianStepKernel d drift hx σ x`. -/
theorem stickyCouplingKernel_self (d : ℕ)
    (drift : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable drift) (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    stickyCouplingKernel d drift drift hx hx σ (x, x) =
      (gaussianStepKernel d drift hx σ x).diagonalCoupling := by
  have := isProbabilityMeasure_unitInterval
  let E := EuclideanSpace ℝ (Fin d)
  let base := (stdGaussian E).prod ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))
  have hae : ∀ᵐ gu : E × ℝ ∂base,
      stickyCouplingStepOf d gaussianStickyAcceptProb drift drift σ (x, x) gu =
        (drift x + σ • gu.1, drift x + σ • gu.1) := by
    filter_upwards [unitInterval_snd_ae (stdGaussian E)] with gu hgu
    simp only [stickyCouplingStepOf, discreteDiffVec_self, gaussianStickyAcceptProb_zero_vec]
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hgu.2 hnot]
  rw [stickyCouplingKernel]
  change base.map (stickyCouplingStepOf d gaussianStickyAcceptProb drift drift σ (x, x)) = _
  rw [Measure.map_congr hae,
    show (fun gu : E × ℝ ↦ (drift x + σ • gu.1, drift x + σ • gu.1)) =
      (fun z : E ↦ (z, z)) ∘ (fun g ↦ drift x + σ • g) ∘ Prod.fst from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_map (by fun_prop) measurable_fst]
  change ((base.fst).map (fun g ↦ drift x + σ • g)).map (fun z ↦ (z, z)) = _
  rw [Measure.fst_prod, ← gaussianStepKernel_apply d drift hx σ x,
    ← (gaussianStepKernel d drift hx σ x).measurePreserving_diagonal.map_eq]

/-- Non-vacuity witness for `isMaximalCoupling_stickyCouplingKernel` in `d = 1`. -/
theorem exists_isMaximalCoupling_stickyCouplingKernel_witness :
    ∃ x y : EuclideanSpace ℝ (Fin 1), x ≠ y ∧
      IsMaximalCoupling (stickyCouplingKernel 1 id id measurable_id measurable_id 1 (x, y))
        (gaussianStepKernel 1 id measurable_id 1 x)
        (gaussianStepKernel 1 id measurable_id 1 y) := by
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have hne : (0 : EuclideanSpace ℝ (Fin 1)) ≠ y := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h; norm_num [y] at h0
  exact ⟨0, y, hne,
    isMaximalCoupling_stickyCouplingKernel 1 id id measurable_id measurable_id one_ne_zero 0 y⟩

end StickyCouplingKernel

/-! ### 4. Concrete Counterexample Refuting the Literal `+ g` Formula -/

section LiteralSignCounterexample

/-- Sticky coupling kernel constructed with the literal `+ g` acceptance formula
`gaussianStickyAcceptProbLiteral`. This fails to preserve the second Gaussian marginal
(`stickyCouplingKernelLiteral_one_map_snd_ne`). -/
def stickyCouplingKernelLiteral (d : ℕ)
    (driftX driftY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable driftX) (hy : Measurable driftY) (σ : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  stickyCouplingKernelOf d gaussianStickyAcceptProbLiteral driftX driftY hx hy σ
    (measurable_gaussianStickyAcceptProbLiteral d σ)

/-- Definitional unfolding of `ProbabilityTheory.stickyCouplingKernelLiteral`. -/
theorem stickyCouplingKernelLiteral_def (d : ℕ)
    (driftX driftY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable driftX) (hy : Measurable driftY) (σ : ℝ) :
    (stickyCouplingKernelLiteral d driftX driftY hx hy σ :
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
          Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) = fun z ↦
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))).map
        (fun gu ↦ let v := discreteDiffVec driftX driftY z.1 z.2; let x' := driftX z.1 + σ • gu.1
          (x', if gu.2 ≤ gaussianStickyAcceptProbLiteral σ v gu.1 then x'
            else driftY z.2 + σ • mirrorMap LinearIsometry.id v gu.1)) := by
  ext z : 1
  dsimp only [stickyCouplingKernelLiteral, stickyCouplingKernelOf, stickyCouplingStepOf]; rfl

/-- Pointwise evaluation of `ProbabilityTheory.stickyCouplingKernelLiteral`. -/
@[simp, grind =]
theorem stickyCouplingKernelLiteral_apply (d : ℕ)
    (driftX driftY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable driftX) (hy : Measurable driftY) (σ : ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    stickyCouplingKernelLiteral d driftX driftY hx hy σ z =
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))).map
        (fun gu ↦ let v := discreteDiffVec driftX driftY z.1 z.2; let x' := driftX z.1 + σ • gu.1
          (x', if gu.2 ≤ gaussianStickyAcceptProbLiteral σ v gu.1 then x'
            else driftY z.2 + σ • mirrorMap LinearIsometry.id v gu.1)) := by
  dsimp only [stickyCouplingKernelLiteral, stickyCouplingKernelOf, stickyCouplingStepOf]; rfl

/-- `stickyCouplingKernelLiteral` is a Markov kernel. -/
instance isMarkovKernel_stickyCouplingKernelLiteral (d : ℕ)
    (driftX driftY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable driftX) (hy : Measurable driftY) (σ : ℝ) :
    IsMarkovKernel (stickyCouplingKernelLiteral d driftX driftY hx hy σ) :=
  isMarkovKernel_stickyCouplingKernelOf d gaussianStickyAcceptProbLiteral driftX driftY hx hy σ
    (measurable_gaussianStickyAcceptProbLiteral d σ)

/-- Explicit `d = 1`, `σ = 1` counterexample showing that `stickyCouplingKernelLiteral` fails to
preserve the second Gaussian marginal (`id` drifts, `x = 0`, `y = e₀`). -/
theorem stickyCouplingKernelLiteral_one_map_snd_ne :
    (stickyCouplingKernelLiteral 1 id id measurable_id measurable_id 1
        (0, WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))).map Prod.snd ≠
      gaussianStepKernel 1 id measurable_id 1 (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) := by
  let E₁ := EuclideanSpace ℝ (Fin 1)
  let y : E₁ := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let B : Set E₁ := {z : E₁ | 2 < z 0}
  let C : Set E₁ := {g : E₁ | 1 < g 0}
  let U : Set E₁ := {g : E₁ | 1 < g 0 ∧ g 0 < 2}
  have hcont0 : Continuous fun z : E₁ ↦ z 0 := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hB : MeasurableSet B := (isOpen_lt continuous_const hcont0).measurableSet
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const hcont0).inter (isOpen_lt hcont0 continuous_const)
  have hlhs_le :
      ((stickyCouplingKernelLiteral 1 id id measurable_id measurable_id 1 (0, y)).map Prod.snd)
          B ≤ stdGaussian E₁ B := by
    rw [stickyCouplingKernelLiteral, stickyCouplingKernelOf_map_snd_apply 1
      gaussianStickyAcceptProbLiteral id id measurable_id measurable_id 1
      (measurable_gaussianStickyAcceptProbLiteral 1 1)
      (gaussianStickyAcceptProbLiteral_nonneg 1) (gaussianStickyAcceptProbLiteral_le_one 1)
      (0, y) hB]
    refine (lintegral_mono fun g ↦ ?_).trans_eq (lintegral_indicator_one hB)
    have hv : discreteDiffVec id id (0 : E₁) y = y := by simp
    have hrej : B.indicator (1 : E₁ → ℝ≥0∞) (y + (1 : ℝ) • mirrorMap LinearIsometry.id y g) *
        ENNReal.ofReal (1 - gaussianStickyAcceptProbLiteral 1 y g) = 0 := by
      by_cases hmem : y + (1 : ℝ) • mirrorMap LinearIsometry.id y g ∈ B
      · have hnorm_y : ‖y‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [y]
        have hinner_yg : inner ℝ y g = g 0 := by rw [PiLp.inner_apply]; simp [y]
        have hmir0 : (mirrorMap LinearIsometry.id y g) 0 = -g 0 := by
          rw [mirrorMap_apply_eq, LinearIsometry.id_apply, hnorm_y, hinner_yg]
          change g.ofLp 0 - (2 * g.ofLp 0 / 1) * (1 : ℝ) = -g.ofLp 0; ring
        have hmem' : 2 < (y + (1 : ℝ) • mirrorMap LinearIsometry.id y g) 0 := hmem
        change 2 < y 0 + 1 * (mirrorMap LinearIsometry.id y g) 0 at hmem'
        rw [hmir0] at hmem'
        have hy0 : y 0 = 1 := rfl
        have hg0 : g 0 < -1 := by linarith
        have hdiff : ‖(1 : ℝ)⁻¹ • y + g‖ ^ 2 - ‖g‖ ^ 2 = 1 + 2 * g 0 := by
          rw [inv_one, one_smul, norm_add_sq_real, hnorm_y, hinner_yg]; ring
        have hp1 : gaussianStickyAcceptProbLiteral 1 y g = 1 := by
          rw [gaussianStickyAcceptProbLiteral_eq_min_exp, hdiff]
          exact min_eq_left (Real.one_le_exp (by linarith))
        rw [hp1, sub_self, ENNReal.ofReal_zero, mul_zero]
      · rw [indicator_of_notMem hmem, zero_mul]
    simp only [id_eq] at hv ⊢
    rw [hv, hrej, add_zero, zero_add, one_smul]
    exact mul_le_of_le_one_right'
      (ENNReal.ofReal_le_one.mpr (gaussianStickyAcceptProbLiteral_le_one 1 y g))
  have hrhs_eq : (gaussianStepKernel 1 id measurable_id 1 y) B = stdGaussian E₁ C := by
    rw [gaussianStepKernel_apply, Measure.map_apply (by fun_prop) hB]
    congr 1; ext g
    change 2 < y 0 + 1 * g 0 ↔ 1 < g 0
    have hy0 : y 0 = 1 := rfl
    constructor <;> intro h <;> linarith
  have hU_pos : 0 < stdGaussian E₁ U := by
    by_contra h0
    have hzero : stdGaussian E₁ U = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have hnot : WithLp.toLp 2 (fun _ : Fin 1 ↦ (3 / 2 : ℝ)) ∉ (stdGaussian E₁).support :=
      Measure.notMem_support_iff.mpr
        (Eventually.mono (Filter.eventually_smallSets_subset.mpr
          (hU_open.mem_nhds (by simp [U]; norm_num))) fun s hs ↦ measure_mono_null hs hzero)
    exact hnot (by rw [support_stdGaussian]; trivial)
  have hBU_sub : B ∪ U ⊆ C := fun g hg ↦ by
    rcases hg with hg | hg
    · exact lt_trans (by norm_num) (show 2 < g 0 from hg)
    · exact hg.1
  have hdisj : Disjoint B U := Set.disjoint_left.mpr fun g hgB hgU ↦ by
    linarith [show 2 < g 0 from hgB, hgU.2]
  have hlt : stdGaussian E₁ B < stdGaussian E₁ C :=
    lt_of_lt_of_le (ENNReal.lt_add_right (measure_ne_top _ _) hU_pos.ne')
      ((measure_union hdisj hU_open.measurableSet).symm ▸ measure_mono hBU_sub)
  intro heq
  exact absurd ((congrArg (fun μ : Measure E₁ ↦ μ B) heq |>.trans hrhs_eq).symm.trans_le hlhs_le)
    (not_le_of_gt hlt)

/-- Refutation of the literal `+ g` acceptance formula: there exist drifts, nonzero `σ`, and points
`x, y` for which `stickyCouplingKernelLiteral` fails to be a coupling. -/
theorem exists_stickyCouplingKernelLiteral_not_isCoupling :
    ∃ (driftX driftY : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (hx : Measurable driftX) (hy : Measurable driftY)
      (σ : ℝ) (_ : σ ≠ 0) (x y : EuclideanSpace ℝ (Fin 1)),
      ¬ IsCoupling (stickyCouplingKernelLiteral 1 driftX driftY hx hy σ (x, y))
        (gaussianStepKernel 1 driftX hx σ x) (gaussianStepKernel 1 driftY hy σ y) :=
  ⟨id, id, measurable_id, measurable_id, 1, one_ne_zero, 0,
    WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)),
    fun hcoup ↦ stickyCouplingKernelLiteral_one_map_snd_ne hcoup.snd_eq⟩

end LiteralSignCounterexample
end ProbabilityTheory
