module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.SteinMethod.ZeroBias.Wasserstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Quantitative `W₁` Gaussian Approximation for Rademacher Convolution Powers

This module develops quantitative first-Wasserstein (`W₁`) normal approximation, rank-one
multivariate Gaussian pushforward identities, exact scaling laws, exponential quadratic moment
bounds, weak convergence, and sharpness results for convolution powers of symmetric Rademacher
step measures, proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.rademacherStepMeasure`: the symmetric two-point probability measure
  `2⁻¹ • δ_t + 2⁻¹ • δ_{-t}` on a measurable additive group `E`, together with its
  `IsProbabilityMeasure` instance, Bochner integration formula, symmetry, finite moments, and
  linear pushforward law.
* `ProbabilityTheory.rademacherConvPower`: the `k`-fold additive convolution power
  `(rademacherStepMeasure t).convolutionPower k`, together with its recursion, additivity,
  symmetry, finite moments, linear pushforward law, and rank-one reduction from `ℝ`.
* `ProbabilityTheory.posSemidef_rankOne_vecMulVec` and
  `ProbabilityTheory.multivariateGaussian_rankOne_eq_map`: positive semidefiniteness of the
  rank-one outer product `c • Matrix.vecMulVec t t` and identification of the centered rank-one
  multivariate Gaussian `multivariateGaussian 0 ((k : ℝ) • Matrix.vecMulVec t t)` as the
  pushforward of `gaussianReal 0 (k : ℝ≥0)` along `s ↦ s • t`.
* `ProbabilityTheory.wassersteinEDist_rademacherConvPower_real_le` and
  `ProbabilityTheory.wassersteinEDist_rademacherConvPower_real`: universal `W₁` Stein bound
  `W₁(rademacherConvPower k t, N(0, k t²)) ≤ 3 |t|` on `ℝ` for every `k : ℕ` and `t : ℝ`.
* `ProbabilityTheory.wassersteinEDist_rademacherConvPower_euclidean_le` and
  `ProbabilityTheory.wassersteinEDist_rademacherConvPower_euclidean`: universal `W₁` Stein bound
  `W₁(rademacherConvPower k t, N(0, k · t tᵀ)) ≤ 3 ‖t‖` on `EuclideanSpace ℝ (Fin d)`.
* `ProbabilityTheory.integral_exp_mul_rademacherConvPower_one`,
  `ProbabilityTheory.integral_exp_mul_rademacherConvPower_real_le`, and
  `ProbabilityTheory.integral_exp_mul_norm_sq_rademacherConvPower_le`: exact MGF, Hoeffding
  sub-Gaussian MGF bound, and uniform sub-Gaussian quadratic exponential moment bound
  `∫ exp(β ‖x‖²) d(rademacherConvPower k t) ≤ (1 - 2 β k ‖t‖²)⁻¹/²`.
* `ProbabilityTheory.tendsto_rademacherConvPower_multivariateGaussian`: convergence in
  distribution of `rademacherConvPower n (n⁻¹/² • t)` to
  `multivariateGaussian 0 (Matrix.vecMulVec t t)`.
* `ProbabilityTheory.wassersteinEDist_rademacherConvPower_real_eq_mul_abs`,
  `ProbabilityTheory.wassersteinEDist_rademacherConvPower_euclidean_eq_mul_norm`,
  `ProbabilityTheory.wassersteinEDist_rademacherConvPower_one_pos`, and
  `ProbabilityTheory.wassersteinEDist_rademacherConvPower_euclidean_one_pos`: exact linear
  scaling laws and strict positivity of `W₁` at `k = 1` for every nonzero step `t`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal MeasureTheory NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Symmetric Rademacher Step Measures and Convolution Powers -/

section StepAndConvPower

variable {E : Type*} [AddGroup E] [MeasurableSpace E]

/-- The symmetric Rademacher step probability measure at `t : E`, assigning equal mass `1 / 2`
to `t` and `-t`. -/
def rademacherStepMeasure (t : E) : Measure E :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac t + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-t)

/-- Definitional formula for `rademacherStepMeasure`. -/
theorem rademacherStepMeasure_def (t : E) :
    rademacherStepMeasure t =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac t + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-t) := by
  rfl

/-- Evaluation of `rademacherStepMeasure t` on a set `s`. -/
@[simp]
theorem rademacherStepMeasure_apply (t : E) (s : Set E) :
    rademacherStepMeasure t s =
      (2 : ℝ≥0∞)⁻¹ * Measure.dirac t s + (2 : ℝ≥0∞)⁻¹ * Measure.dirac (-t) s := by
  rfl

/-- The symmetric Rademacher step measure is a probability measure. -/
instance instIsProbabilityMeasureRademacherStepMeasure (t : E) :
    IsProbabilityMeasure (rademacherStepMeasure t) := by
  refine ⟨?_⟩
  rw [rademacherStepMeasure_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.inv_two_add_inv_two

/-- Every function into a normed additive commutative group is integrable against
`rademacherStepMeasure t`. -/
theorem integrable_rademacherStepMeasure {F : Type*} [NormedAddCommGroup F]
    [MeasurableSingletonClass E] (t : E) (f : E → F) :
    Integrable f (rademacherStepMeasure t) := by
  have h2 : (2 : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  rw [rademacherStepMeasure_def]
  exact ((integrable_dirac (eNorm_lt_top (x := f t))).smul_measure h2).add_measure
    ((integrable_dirac (eNorm_lt_top (x := f (-t)))).smul_measure h2)

/-- Bochner integral against `rademacherStepMeasure t`. -/
theorem integral_rademacherStepMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [MeasurableSingletonClass E] (t : E) (f : E → F) :
    ∫ x, f x ∂rademacherStepMeasure t = (2⁻¹ : ℝ) • f t + (2⁻¹ : ℝ) • f (-t) := by
  have h2 : (2 : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  rw [rademacherStepMeasure_def,
    integral_add_measure
      ((integrable_dirac (eNorm_lt_top (x := f t))).smul_measure h2)
      ((integrable_dirac (eNorm_lt_top (x := f (-t)))).smul_measure h2),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]

/-- Any measurable additive homomorphism pushes `rademacherStepMeasure t` forward to
`rademacherStepMeasure (f t)`. -/
theorem map_rademacherStepMeasure_addMonoidHom {F : Type*} [AddGroup F] [MeasurableSpace F]
    (f : E →+ F) (hf : Measurable f) (t : E) :
    (rademacherStepMeasure t).map f = rademacherStepMeasure (f t) := by
  rw [rademacherStepMeasure_def, rademacherStepMeasure_def, Measure.map_add _ _ hf,
    Measure.map_smul, Measure.map_smul, Measure.map_dirac' hf, Measure.map_dirac' hf, map_neg]
  · exact hf.aemeasurable
  · exact hf.aemeasurable

/-- Any measurable `ℝ`-linear map pushes `rademacherStepMeasure t` forward to
`rademacherStepMeasure (f t)`. -/
theorem map_rademacherStepMeasure {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [MeasurableSpace V] [AddCommGroup W] [Module ℝ W] [MeasurableSpace W]
    (f : V →ₗ[ℝ] W) (hf : Measurable f) (t : V) :
    (rademacherStepMeasure t).map f = rademacherStepMeasure (f t) :=
  map_rademacherStepMeasure_addMonoidHom f.toAddMonoidHom hf t

/-- On `ℝ`, the unit step `rademacherStepMeasure (1 : ℝ)` coincides with
`TauCeti.Probability.rademacherMeasure`. -/
theorem rademacherStepMeasure_one_eq_rademacherMeasure :
    rademacherStepMeasure (1 : ℝ) = TauCeti.Probability.rademacherMeasure := by
  rw [rademacherStepMeasure_def, TauCeti.Probability.rademacherMeasure_eq, add_comm]
  have hcoeff : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0)]
    simp
  simp_rw [ENNReal.smul_def, hcoeff]

/-- The `k`-fold additive convolution power of the symmetric Rademacher step measure at `t`. -/
def rademacherConvPower (k : ℕ) (t : E) : Measure E :=
  (rademacherStepMeasure t).convolutionPower k

/-- Definitional formula for `rademacherConvPower`. -/
theorem rademacherConvPower_def (k : ℕ) (t : E) :
    rademacherConvPower k t = (rademacherStepMeasure t).convolutionPower k := by
  rfl

/-- The zeroth Rademacher convolution power is the point mass at `0`. -/
@[simp]
theorem rademacherConvPower_zero (t : E) :
    rademacherConvPower 0 t = Measure.dirac 0 :=
  Measure.convolutionPower_zero _

/-- The `(k + 1)`-th Rademacher convolution power appends one Rademacher step. -/
@[simp]
theorem rademacherConvPower_succ (k : ℕ) (t : E) :
    rademacherConvPower (k + 1) t = rademacherConvPower k t ∗ rademacherStepMeasure t :=
  Measure.convolutionPower_succ _ k

/-- Every Rademacher convolution power is a probability measure. -/
instance instIsProbabilityMeasureRademacherConvPower [MeasurableAdd₂ E] (k : ℕ) (t : E) :
    IsProbabilityMeasure (rademacherConvPower k t) := by
  induction k with
  | zero => rw [rademacherConvPower_zero]; infer_instance
  | succ n ih =>
      rw [rademacherConvPower_succ, Measure.conv]
      exact ⟨by rw [Measure.map_apply measurable_add MeasurableSet.univ]; simp⟩

/-- The first Rademacher convolution power is the single Rademacher step measure. -/
theorem rademacherConvPower_one [MeasurableAdd₂ E] (t : E) :
    rademacherConvPower 1 t = rademacherStepMeasure t :=
  Measure.convolutionPower_one _

/-- Rademacher convolution powers convert addition of step counts into convolution. -/
theorem rademacherConvPower_add [MeasurableAdd₂ E] (m n : ℕ) (t : E) :
    rademacherConvPower (m + n) t = rademacherConvPower m t ∗ rademacherConvPower n t :=
  Measure.convolutionPower_add _ m n

/-- At `t = 0`, `rademacherStepMeasure 0` is the Dirac mass at `0`. -/
@[simp]
theorem rademacherStepMeasure_zero :
    rademacherStepMeasure (0 : E) = Measure.dirac 0 := by
  rw [rademacherStepMeasure_def, neg_zero, ← add_smul, ENNReal.inv_two_add_inv_two, one_smul]

/-- `rademacherStepMeasure` is symmetric under negation of the step vector. -/
@[simp]
theorem rademacherStepMeasure_neg (t : E) :
    rademacherStepMeasure (-t) = rademacherStepMeasure t := by
  rw [rademacherStepMeasure_def, rademacherStepMeasure_def, neg_neg, add_comm]

/-- With zero step `t = 0`, every Rademacher convolution power is the Dirac mass at `0`. -/
@[simp]
theorem rademacherConvPower_zero_step [MeasurableAdd₂ E] (k : ℕ) :
    rademacherConvPower k (0 : E) = Measure.dirac 0 := by
  rw [rademacherConvPower_def, rademacherStepMeasure_zero, Measure.convolutionPower_dirac_zero]

/-- `rademacherConvPower` is symmetric under negation of the step vector. -/
@[simp]
theorem rademacherConvPower_neg (k : ℕ) (t : E) :
    rademacherConvPower k (-t) = rademacherConvPower k t := by
  rw [rademacherConvPower_def, rademacherConvPower_def, rademacherStepMeasure_neg]

/-- A measurable additive homomorphism transports `rademacherConvPower k t` to
`rademacherConvPower k (f t)`. -/
theorem map_rademacherConvPower_addMonoidHom {F : Type*} [AddGroup F] [MeasurableSpace F]
    [MeasurableAdd₂ E] [MeasurableAdd₂ F] (f : E →+ F) (hf : Measurable f) (k : ℕ) (t : E) :
    (rademacherConvPower k t).map f = rademacherConvPower k (f t) := by
  rw [rademacherConvPower_def, rademacherConvPower_def,
    Measure.map_convolutionPower _ f hf k, map_rademacherStepMeasure_addMonoidHom f hf t]

/-- A measurable `ℝ`-linear map transports `rademacherConvPower k t` to
`rademacherConvPower k (f t)`. -/
theorem map_rademacherConvPower {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [MeasurableSpace V] [MeasurableAdd₂ V] [AddCommGroup W] [Module ℝ W]
    [MeasurableSpace W] [MeasurableAdd₂ W]
    (f : V →ₗ[ℝ] W) (hf : Measurable f) (k : ℕ) (t : V) :
    (rademacherConvPower k t).map f = rademacherConvPower k (f t) :=
  map_rademacherConvPower_addMonoidHom f.toAddMonoidHom hf k t

/-- Any Rademacher convolution power in a real measurable vector space is the pushforward along
scalar multiplication of the unit real Rademacher convolution power
`rademacherConvPower k (1 : ℝ)`. -/
theorem rademacherConvPower_eq_map_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    [MeasurableSpace V] [MeasurableAdd₂ V] (k : ℕ) (t : V)
    (ht : Measurable (fun s : ℝ ↦ s • t)) :
    rademacherConvPower k t = (rademacherConvPower k (1 : ℝ)).map (fun s : ℝ ↦ s • t) := by
  let L : ℝ →ₗ[ℝ] V := LinearMap.toSpanSingleton ℝ V t
  have hL : (L : ℝ → V) = fun s : ℝ ↦ s • t := by
    ext s; simp [L]
  have hmap := map_rademacherConvPower L (hL.symm ▸ ht) k (1 : ℝ)
  simpa [L, hL] using hmap.symm

private lemma ae_mem_closedBall_rademacherStepMeasure {V : Type*} [NormedAddCommGroup V]
    [MeasurableSpace V] [OpensMeasurableSpace V] (t : V) :
    ∀ᵐ y ∂rademacherStepMeasure t, y ∈ Metric.closedBall (0 : V) ‖t‖ := by
  rw [ae_iff, rademacherStepMeasure_apply]
  have hms : MeasurableSet {a : V | a ∉ Metric.closedBall (0 : V) ‖t‖} :=
    measurableSet_closedBall.compl
  rw [Measure.dirac_apply' _ hms, Measure.dirac_apply' _ hms]
  have h1 : t ∉ {a : V | a ∉ Metric.closedBall (0 : V) ‖t‖} := by simp
  have h2 : -t ∉ {a : V | a ∉ Metric.closedBall (0 : V) ‖t‖} := by simp
  change (2 : ℝ≥0∞)⁻¹ * {a : V | a ∉ Metric.closedBall (0 : V) ‖t‖}.indicator 1 t +
      (2 : ℝ≥0∞)⁻¹ * {a : V | a ∉ Metric.closedBall (0 : V) ‖t‖}.indicator 1 (-t) = 0
  rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  simp

/-- Every `rademacherStepMeasure t` in a normed additive commutative group has finite `p`-th
moment for every `p : ℝ≥0∞`. -/
theorem hasFiniteMoment_rademacherStepMeasure {V : Type*} [NormedAddCommGroup V]
    [MeasurableSpace V] [OpensMeasurableSpace V] (p : ℝ≥0∞) (t : V) :
    TauCeti.HasFiniteMoment p (rademacherStepMeasure t) :=
  TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : V)
    (Metric.isBounded_closedBall (x := (0 : V)) (r := ‖t‖))
    (ae_mem_closedBall_rademacherStepMeasure t)

/-- Every `rademacherConvPower k t` in a second-countable normed additive commutative group has
finite `p`-th moment for every `p : ℝ≥0∞` (in fact, it is supported inside the closed ball of
radius `k * ‖t‖`). -/
theorem hasFiniteMoment_rademacherConvPower {V : Type*} [NormedAddCommGroup V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] (p : ℝ≥0∞) (k : ℕ) (t : V) :
    TauCeti.HasFiniteMoment p (rademacherConvPower k t) := by
  have hstep := ae_mem_closedBall_rademacherStepMeasure t
  have hsupp : ∀ᵐ x ∂rademacherConvPower k t, x ∈ Metric.closedBall (0 : V) ((k : ℝ) * ‖t‖) := by
    induction k with
    | zero =>
        rw [rademacherConvPower_zero]
        simp
    | succ m ihm =>
        rw [rademacherConvPower_succ, Measure.conv]
        have hadd_meas : Measurable (fun q : V × V ↦ q.1 + q.2) := by fun_prop
        have hms :
            MeasurableSet {x : V | x ∈ Metric.closedBall (0 : V) (((m + 1 : ℕ) : ℝ) * ‖t‖)} :=
          measurableSet_closedBall
        rw [ae_map_iff hadd_meas.aemeasurable hms]
        have h1 : ∀ᵐ q : V × V ∂(rademacherConvPower m t).prod (rademacherStepMeasure t),
            q.1 ∈ Metric.closedBall (0 : V) ((m : ℝ) * ‖t‖) :=
          Measure.quasiMeasurePreserving_fst.ae ihm
        have h2 : ∀ᵐ q : V × V ∂(rademacherConvPower m t).prod (rademacherStepMeasure t),
            q.2 ∈ Metric.closedBall (0 : V) ‖t‖ :=
          Measure.quasiMeasurePreserving_snd.ae hstep
        filter_upwards [h1, h2] with q hq1 hq2
        simp only [Metric.mem_closedBall, dist_zero_right] at hq1 hq2 ⊢
        calc
          ‖q.1 + q.2‖ ≤ ‖q.1‖ + ‖q.2‖ := norm_add_le q.1 q.2
          _ ≤ (m : ℝ) * ‖t‖ + ‖t‖ := add_le_add hq1 hq2
          _ = ((m + 1 : ℕ) : ℝ) * ‖t‖ := by push_cast; ring
  exact TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : V)
    (Metric.isBounded_closedBall (x := (0 : V)) (r := (k : ℝ) * ‖t‖)) hsupp

end StepAndConvPower

/-! ### Rank-One Multivariate Gaussian Pushforward -/

section RankOneGaussian

variable {d : ℕ}

/-- For every `c ≥ 0` and vector `t : EuclideanSpace ℝ (Fin d)`, the scaled rank-one outer
product `c • Matrix.vecMulVec t t` is positive semidefinite. -/
theorem posSemidef_rankOne_vecMulVec {c : ℝ} (hc : 0 ≤ c) (t : EuclideanSpace ℝ (Fin d)) :
    (c • Matrix.vecMulVec t.ofLp t.ofLp).PosSemidef := by
  have h1 : (Matrix.vecMulVec t.ofLp t.ofLp).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star t.ofLp
  exact h1.smul hc

/-- The centered rank-one multivariate Gaussian with covariance `(k : ℝ) • Matrix.vecMulVec t t`
is the pushforward of the one-dimensional centered Gaussian `gaussianReal 0 (k : ℝ≥0)` along
`s ↦ s • t`. -/
theorem multivariateGaussian_rankOne_eq_map (k : ℕ) (t : EuclideanSpace ℝ (Fin d)) :
    multivariateGaussian 0 ((k : ℝ) • Matrix.vecMulVec t.ofLp t.ofLp) =
      (gaussianReal 0 (k : ℝ≥0)).map (fun s : ℝ ↦ s • t) := by
  have hS : ((k : ℝ) • Matrix.vecMulVec t.ofLp t.ofLp).PosSemidef :=
    posSemidef_rankOne_vecMulVec (Nat.cast_nonneg k) t
  have hsmul_meas : Measurable (fun s : ℝ ↦ s • t) := by fun_prop
  have : IsProbabilityMeasure ((gaussianReal 0 (k : ℝ≥0)).map (fun s : ℝ ↦ s • t)) :=
    ⟨by rw [Measure.map_apply hsmul_meas MeasurableSet.univ]; simp⟩
  refine Measure.ext_of_charFun (funext fun x ↦ ?_)
  rw [charFun_multivariateGaussian hS]
  have hmap_cf :
      charFun ((gaussianReal 0 (k : ℝ≥0)).map (fun s : ℝ ↦ s • t)) x =
        charFun (gaussianReal 0 (k : ℝ≥0)) ⟪t, x⟫ := by
    rw [charFun_apply, integral_map hsmul_meas.aemeasurable (by fun_prop), charFun_apply_real]
    congr 1 with s
    rw [real_inner_smul_left, mul_comm s ⟪t, x⟫, Complex.ofReal_mul]
  rw [hmap_cf, charFun_gaussianReal]
  have hquad : x.ofLp ⬝ᵥ (((k : ℝ) • Matrix.vecMulVec t.ofLp t.ofLp).mulVec x.ofLp) =
      (k : ℝ) * ⟪t, x⟫ ^ 2 := by
    have hmul : (((k : ℝ) • Matrix.vecMulVec t.ofLp t.ofLp).mulVec x.ofLp) =
        ((k : ℝ) * ⟪t, x⟫) • t.ofLp := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Pi.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      calc
        ∑ j : Fin d, (k : ℝ) * (t.ofLp i * t.ofLp j) * x.ofLp j
          = ((k : ℝ) * t.ofLp i) * ∑ j : Fin d, x.ofLp j * t.ofLp j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
        _ = (k : ℝ) * (∑ j : Fin d, x.ofLp j * t.ofLp j) * t.ofLp i := by ring
    rw [hmul, dotProduct_smul, smul_eq_mul,
      show x.ofLp ⬝ᵥ t.ofLp = ⟪t, x⟫ by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [star_trivial]]
    ring
  rw [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub,
    mul_zero, zero_mul, zero_sub, hquad]
  push_cast
  ring

end RankOneGaussian

/-! ### Quantitative `W₁` Stein Bound on `ℝ` and `EuclideanSpace` -/

section WassersteinBounds

/-- Universal `W₁` Stein bound in `ℝ≥0∞` on `ℝ`: for every `k : ℕ` and `t : ℝ`,
`W₁(rademacherConvPower k t, gaussianReal 0 (k * t ^ 2).toNNReal) ≤ ENNReal.ofReal (3 * |t|)`. -/
theorem wassersteinEDist_rademacherConvPower_real_le (k : ℕ) (t : ℝ) :
    TauCeti.wassersteinEDist 1 (rademacherConvPower k t)
        (gaussianReal 0 ((k : ℝ) * t ^ 2).toNNReal) ≤
      ENNReal.ofReal (3 * |t|) := by
  by_cases hk : k = 0
  · subst hk
    simp only [rademacherConvPower_zero, Nat.cast_zero, zero_mul, Real.toNNReal_zero,
      gaussianReal_zero_var, TauCeti.wassersteinEDist_self, zero_le]
  by_cases ht : t = 0
  · subst ht
    simp only [rademacherConvPower_zero_step, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, Real.toNNReal_zero, gaussianReal_zero_var,
      TauCeti.wassersteinEDist_self, zero_le]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hrad := rademacherStepMeasure_one_eq_rademacherMeasure
  have hm : ∫ x : ℝ, x ∂TauCeti.Probability.rademacherMeasure = 0 :=
    TauCeti.Probability.integral_id_rademacherMeasure
  have h3_int : Integrable (fun x : ℝ ↦ |x| ^ 3) TauCeti.Probability.rademacherMeasure :=
    TauCeti.Probability.integrable_rademacherMeasure _
  have h3_val : ∫ x : ℝ, |x| ^ 3 ∂TauCeti.Probability.rademacherMeasure = 1 := by
    rw [TauCeti.Probability.integral_rademacherMeasure]
    norm_num
  have hvar : (1 : ℝ) ^ 2 = ∫ x : ℝ, x ^ 2 ∂TauCeti.Probability.rademacherMeasure := by
    rw [TauCeti.Probability.integral_rademacherMeasure]
    norm_num
  have hunit := wassersteinEDist_one_convolutionPower_gaussianReal_le hm h3_int
    zero_lt_one hvar hk
  rw [h3_val] at hunit
  simp only [one_mul, one_pow, mul_one] at hunit
  set c : ℝ := t * Real.sqrt (k : ℝ)
  have hc_lip : LipschitzWith ‖c‖₊ (fun y : ℝ ↦ c * y) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, coe_nnNorm, Real.norm_eq_abs]
  have hpush_rad :
      ((TauCeti.Probability.rademacherMeasure.convolutionPower k).map
        (fun s : ℝ ↦ s / Real.sqrt (k : ℝ))).map (fun y : ℝ ↦ c * y) =
      rademacherConvPower k t := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp : ((fun y : ℝ ↦ c * y) ∘ fun s : ℝ ↦ s / Real.sqrt (k : ℝ)) =
        fun s : ℝ ↦ s • t := by
      ext s
      simp only [Function.comp_apply, smul_eq_mul, c]
      field_simp [hsqrt_pos.ne']
    rw [hcomp, ← hrad, ← rademacherConvPower_def,
      ← rademacherConvPower_eq_map_one k t (by fun_prop)]
  have hpush_gauss :
      (gaussianReal 0 1).map (fun y : ℝ ↦ c * y) =
        gaussianReal 0 ((k : ℝ) * t ^ 2).toNNReal := by
    rw [gaussianReal_map_const_mul c, mul_zero, mul_one]
    congr 1
    ext
    simp only [NNReal.coe_mk, Real.coe_toNNReal', c, mul_pow, Real.sq_sqrt hk_pos.le]
    rw [max_eq_left (by positivity)]
    ring
  have : IsProbabilityMeasure
      ((TauCeti.Probability.rademacherMeasure.convolutionPower k).map
        (fun s : ℝ ↦ s / Real.sqrt (k : ℝ))) :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp⟩
  have hstep := TauCeti.wassersteinEDist_map_le_mul (p := 1) measurable_edist
    (by fun_prop) hc_lip
    ((TauCeti.Probability.rademacherMeasure.convolutionPower k).map
      (fun s : ℝ ↦ s / Real.sqrt (k : ℝ)))
    (gaussianReal 0 1)
  rw [hpush_rad, hpush_gauss] at hstep
  have hcoe_c : (‖c‖₊ : ℝ≥0∞) = ENNReal.ofReal |c| := by
    rw [ENNReal.ofReal_eq_coe_nnreal (abs_nonneg c)]
    congr 1
  calc
    TauCeti.wassersteinEDist 1 (rademacherConvPower k t)
        (gaussianReal 0 ((k : ℝ) * t ^ 2).toNNReal)
      ≤ (‖c‖₊ : ℝ≥0∞) *
          TauCeti.wassersteinEDist 1
            ((TauCeti.Probability.rademacherMeasure.convolutionPower k).map
              (fun s : ℝ ↦ s / Real.sqrt (k : ℝ)))
            (gaussianReal 0 1) := hstep
    _ ≤ (‖c‖₊ : ℝ≥0∞) * ENNReal.ofReal (3 / Real.sqrt (k : ℝ)) := by
        gcongr
    _ = ENNReal.ofReal (|c| * (3 / Real.sqrt (k : ℝ))) := by
        rw [hcoe_c, ← ENNReal.ofReal_mul (abs_nonneg c)]
    _ = ENNReal.ofReal (3 * |t|) := by
        congr 1
        rw [show |c| = |t| * Real.sqrt (k : ℝ) by
          rw [abs_mul, abs_of_pos hsqrt_pos]]
        field_simp [hsqrt_pos.ne']

/-- Universal `W₁` Stein bound in `ℝ` on `ℝ`: for every `k : ℕ` and `t : ℝ`,
`(TauCeti.wassersteinEDist 1 (rademacherConvPower k t)
  (gaussianReal 0 ((k : ℝ) * t ^ 2).toNNReal)).toReal ≤ 3 * |t|`. -/
theorem wassersteinEDist_rademacherConvPower_real (k : ℕ) (t : ℝ) :
    (TauCeti.wassersteinEDist 1 (rademacherConvPower k t)
        (gaussianReal 0 ((k : ℝ) * t ^ 2).toNNReal)).toReal ≤
      3 * |t| := by
  have h := wassersteinEDist_rademacherConvPower_real_le k t
  have hfin : ENNReal.ofReal (3 * |t|) ≠ ∞ := ENNReal.ofReal_ne_top
  exact (ENNReal.toReal_mono hfin h).trans_eq (ENNReal.toReal_ofReal (by positivity))

/-- Universal `W₁` Stein bound in `ℝ≥0∞` on `EuclideanSpace ℝ (Fin d)`: for every `k : ℕ`
and `t : EuclideanSpace ℝ (Fin d)`,
`W₁(rademacherConvPower k t, multivariateGaussian 0 ((k : ℝ) • Matrix.vecMulVec t t))
  ≤ ENNReal.ofReal (3 * ‖t‖)`. -/
theorem wassersteinEDist_rademacherConvPower_euclidean_le {d : ℕ} (k : ℕ)
    (t : EuclideanSpace ℝ (Fin d)) :
    TauCeti.wassersteinEDist 1 (rademacherConvPower k t)
        (multivariateGaussian 0 ((k : ℝ) • Matrix.vecMulVec t.ofLp t.ofLp)) ≤
      ENNReal.ofReal (3 * ‖t‖) := by
  rw [rademacherConvPower_eq_map_one k t (by fun_prop),
    multivariateGaussian_rankOne_eq_map k t]
  have hlip : LipschitzWith ‖t‖₊ (fun s : ℝ ↦ s • t) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, ← Real.dist_eq, mul_comm]
      exact le_rfl
  have hpush := TauCeti.wassersteinEDist_map_le_mul (p := 1) measurable_edist
    (by fun_prop) hlip (rademacherConvPower k (1 : ℝ)) (gaussianReal 0 (k : ℝ≥0))
  have h1d := wassersteinEDist_rademacherConvPower_real_le k (1 : ℝ)
  have hvar : ((k : ℝ) * (1 : ℝ) ^ 2).toNNReal = (k : ℝ≥0) := by
    ext; simp
  rw [hvar, abs_one, mul_one] at h1d
  have hcoe_t : (‖t‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖t‖ := by
    rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg t)]
    congr 1
  calc
    TauCeti.wassersteinEDist 1
        ((rademacherConvPower k (1 : ℝ)).map (fun s : ℝ ↦ s • t))
        ((gaussianReal 0 (k : ℝ≥0)).map (fun s : ℝ ↦ s • t))
      ≤ (‖t‖₊ : ℝ≥0∞) *
          TauCeti.wassersteinEDist 1 (rademacherConvPower k (1 : ℝ)) (gaussianReal 0 (k : ℝ≥0)) :=
        hpush
    _ ≤ (‖t‖₊ : ℝ≥0∞) * ENNReal.ofReal 3 := by gcongr
    _ = ENNReal.ofReal (3 * ‖t‖) := by
        rw [hcoe_t, ← ENNReal.ofReal_mul (norm_nonneg t), mul_comm]

/-- Universal `W₁` Stein bound in `ℝ` on `EuclideanSpace ℝ (Fin d)`: for every `k : ℕ`
and `t : EuclideanSpace ℝ (Fin d)`,
`(TauCeti.wassersteinEDist 1 (rademacherConvPower k t)
  (multivariateGaussian 0 ((k : ℝ) • Matrix.vecMulVec t t))).toReal ≤ 3 * ‖t‖`. -/
theorem wassersteinEDist_rademacherConvPower_euclidean {d : ℕ} (k : ℕ)
    (t : EuclideanSpace ℝ (Fin d)) :
    (TauCeti.wassersteinEDist 1 (rademacherConvPower k t)
        (multivariateGaussian 0 ((k : ℝ) • Matrix.vecMulVec t.ofLp t.ofLp))).toReal ≤
      3 * ‖t‖ := by
  have h := wassersteinEDist_rademacherConvPower_euclidean_le k t
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end WassersteinBounds

/-! ### Uniform Sub-Gaussian Moment Bounds -/

section SubGaussianBounds

private lemma integrable_exp_mul_rademacherConvPower_one (k : ℕ) (u : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (u * x)) (rademacherConvPower k (1 : ℝ)) := by
  induction k with
  | zero =>
      rw [rademacherConvPower_zero]
      exact integrable_dirac (by simp)
  | succ m ihm =>
      rw [rademacherConvPower_succ, Measure.conv,
        integrable_map_measure (by fun_prop) (by fun_prop)]
      have hstep : Integrable (fun y : ℝ ↦ Real.exp (u * y)) (rademacherStepMeasure (1 : ℝ)) :=
        integrable_rademacherStepMeasure (1 : ℝ) _
      have hprod := ihm.mul_prod hstep
      refine hprod.congr (ae_of_all _ fun p ↦ ?_)
      simp [Function.comp_apply, mul_add, Real.exp_add]

/-- Moment generating function of `rademacherConvPower k (1 : ℝ)`:
`∫ x, exp (u * x) ∂(rademacherConvPower k 1) = (Real.cosh u) ^ k`. -/
theorem integral_exp_mul_rademacherConvPower_one (k : ℕ) (u : ℝ) :
    ∫ x : ℝ, Real.exp (u * x) ∂rademacherConvPower k (1 : ℝ) = Real.cosh u ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hconv : rademacherConvPower (k + 1) (1 : ℝ) =
          rademacherConvPower k (1 : ℝ) ∗ rademacherStepMeasure (1 : ℝ) :=
        rademacherConvPower_succ k (1 : ℝ)
      rw [hconv]
      have hprod_int : Integrable (fun p : ℝ × ℝ ↦ Real.exp (u * (p.1 + p.2)))
          ((rademacherConvPower k (1 : ℝ)).prod (rademacherStepMeasure (1 : ℝ))) := by
        have h1 := integrable_exp_mul_rademacherConvPower_one k u
        have h2 := integrable_rademacherStepMeasure (1 : ℝ) (fun y : ℝ ↦ Real.exp (u * y))
        refine (h1.mul_prod h2).congr (ae_of_all _ fun p ↦ ?_)
        simp [mul_add, Real.exp_add]
      rw [Measure.conv, integral_map (by fun_prop) (by fun_prop),
        integral_prod _ hprod_int]
      have hinner : ∀ x : ℝ,
          ∫ y : ℝ, Real.exp (u * (x + y)) ∂rademacherStepMeasure (1 : ℝ) =
            Real.exp (u * x) * Real.cosh u := fun x ↦ by
        rw [integral_rademacherStepMeasure]
        simp only [smul_eq_mul, mul_add, Real.exp_add, mul_one, mul_neg, Real.cosh_eq]
        ring
      simp_rw [hinner, integral_mul_const, ih, pow_succ]

/-- Hoeffding MGF bound for the unit real Rademacher convolution power:
`∫ x, exp (u * x) ∂(rademacherConvPower k 1) ≤ exp (k * u ^ 2 / 2)`. -/
theorem integral_exp_mul_rademacherConvPower_real_le (k : ℕ) (u : ℝ) :
    ∫ x : ℝ, Real.exp (u * x) ∂rademacherConvPower k (1 : ℝ) ≤
      Real.exp ((k : ℝ) * u ^ 2 / 2) := by
  rw [integral_exp_mul_rademacherConvPower_one]
  calc
    Real.cosh u ^ k ≤ Real.exp (u ^ 2 / 2) ^ k :=
      pow_le_pow_left₀ (Real.cosh_pos u).le (Real.cosh_le_exp_half_sq u) k
    _ = Real.exp ((k : ℝ) * u ^ 2 / 2) := by
      rw [← Real.exp_nat_mul]
      ring_nf

/-- Uniform sub-Gaussian quadratic exponential moment bound for Rademacher convolution powers in
any normed real vector space `E`: whenever `0 < β` and `2 * β * k * ‖t‖ ^ 2 < 1`,
`∫ x, exp (β * ‖x‖ ^ 2) ∂(rademacherConvPower k t) ≤ (1 - 2 * β * k * ‖t‖ ^ 2) ^ (-(1 / 2 : ℝ))`. -/
theorem integral_exp_mul_norm_sq_rademacherConvPower_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (k : ℕ) (t : E) {β : ℝ} (hβ : 0 < β)
    (hβk : 2 * β * (k : ℝ) * ‖t‖ ^ 2 < 1) :
    ∫ x : E, Real.exp (β * ‖x‖ ^ 2) ∂rademacherConvPower k t ≤
      (1 - 2 * β * (k : ℝ) * ‖t‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
  rw [rademacherConvPower_eq_map_one k t (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  set a : ℝ := β * ‖t‖ ^ 2
  have ha_nonneg : 0 ≤ a := by positivity
  have h1sub_pos : 0 < 1 - 2 * (k : ℝ) * a := by
    dsimp only [a]; linarith
  have hgauss_lin : ∀ s : ℝ,
      Real.exp (β * ‖s • t‖ ^ 2) =
        ∫ z : ℝ, Real.exp (Real.sqrt (2 * a) * s * z) ∂gaussianReal 0 1 := fun s ↦ by
    have hnorm : β * ‖s • t‖ ^ 2 = a * s ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      dsimp only [a]; ring
    rw [hnorm]
    have hmgf := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (Real.sqrt (2 * a) * s)
    simp only [mgf, id_eq, zero_mul, zero_add, NNReal.coe_one, one_mul] at hmgf
    rw [hmgf]
    congr 1
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * a)]
    ring
  simp_rw [hgauss_lin]
  have hmeas_prod : Measurable (fun p : ℝ × ℝ ↦
      Real.exp (Real.sqrt (2 * a) * p.1 * p.2)) := by fun_prop
  have htonelli :
      ∫⁻ s : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (Real.sqrt (2 * a) * s * z))
          ∂gaussianReal 0 1 ∂rademacherConvPower k (1 : ℝ) =
      ∫⁻ z : ℝ, ∫⁻ s : ℝ, ENNReal.ofReal (Real.exp (Real.sqrt (2 * a) * s * z))
          ∂rademacherConvPower k (1 : ℝ) ∂gaussianReal 0 1 :=
    lintegral_lintegral_swap (ENNReal.measurable_ofReal.comp hmeas_prod).aemeasurable
  have hinner_z : ∀ z : ℝ,
      ∫⁻ s : ℝ, ENNReal.ofReal (Real.exp (Real.sqrt (2 * a) * s * z))
          ∂rademacherConvPower k (1 : ℝ) ≤
      ENNReal.ofReal (Real.exp ((k : ℝ) * a * z ^ 2)) := fun z ↦ by
    have h_int_s := integrable_exp_mul_rademacherConvPower_one k (Real.sqrt (2 * a) * z)
    have h_rew : (fun s : ℝ ↦ ENNReal.ofReal (Real.exp (Real.sqrt (2 * a) * s * z))) =
        fun s : ℝ ↦ ENNReal.ofReal (Real.exp (Real.sqrt (2 * a) * z * s)) := by
      ext s; ring_nf
    rw [h_rew, ← ofReal_integral_eq_lintegral_ofReal h_int_s
      (ae_of_all _ fun s ↦ (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (integral_exp_mul_rademacherConvPower_real_le k (Real.sqrt (2 * a) * z)).trans_eq ?_
    congr 1
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * a)]
    ring
  have hpdf_mul : ∀ z : ℝ,
      gaussianPDFReal 0 1 z * Real.exp ((k : ℝ) * a * z ^ 2) =
        (Real.sqrt (2 * π))⁻¹ * Real.exp (-((1 - 2 * (k : ℝ) * a) / 2) * z ^ 2) := fun z ↦ by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hgauss_int :
      ∫ z : ℝ, Real.exp ((k : ℝ) * a * z ^ 2) ∂gaussianReal 0 1 =
        (1 - 2 * (k : ℝ) * a) ^ (-(1 / 2 : ℝ)) := by
    rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
    simp_rw [smul_eq_mul, hpdf_mul]
    rw [integral_const_mul, integral_gaussian ((1 - 2 * (k : ℝ) * a) / 2)]
    have hpi_pos : 0 < π := Real.pi_pos
    have h2pi_pos : 0 < 2 * π := by positivity
    have hval :
        (Real.sqrt (2 * π))⁻¹ * Real.sqrt (π / ((1 - 2 * (k : ℝ) * a) / 2)) =
          (Real.sqrt (1 - 2 * (k : ℝ) * a))⁻¹ := by
      have hdiv_eq : π / ((1 - 2 * (k : ℝ) * a) / 2) = (2 * π) / (1 - 2 * (k : ℝ) * a) := by
        field_simp [h1sub_pos.ne']
      rw [hdiv_eq, Real.sqrt_div h2pi_pos.le]
      field_simp [(Real.sqrt_pos.mpr h2pi_pos).ne', (Real.sqrt_pos.mpr h1sub_pos).ne']
    rw [hval, Real.sqrt_eq_rpow, ← Real.rpow_neg h1sub_pos.le]
  have hgauss_integrable :
      Integrable (fun z : ℝ ↦ Real.exp ((k : ℝ) * a * z ^ 2)) (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
      integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    have hdom : Integrable
        (fun z : ℝ ↦ (Real.sqrt (2 * π))⁻¹ * Real.exp (-((1 - 2 * (k : ℝ) * a) / 2) * z ^ 2))
        volume :=
      (integrable_exp_neg_mul_sq (by linarith : 0 < (1 - 2 * (k : ℝ) * a) / 2)).const_mul _
    refine hdom.congr (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [toReal_gaussianPDF, mul_comm (Real.exp _), hpdf_mul]
  have hlint_le :
      ∫⁻ s : ℝ, ENNReal.ofReal
          (∫ z : ℝ, Real.exp (Real.sqrt (2 * a) * s * z) ∂gaussianReal 0 1)
          ∂rademacherConvPower k (1 : ℝ) ≤
        ENNReal.ofReal ((1 - 2 * (k : ℝ) * a) ^ (-(1 / 2 : ℝ))) := by
    calc
      ∫⁻ s : ℝ, ENNReal.ofReal
            (∫ z : ℝ, Real.exp (Real.sqrt (2 * a) * s * z) ∂gaussianReal 0 1)
            ∂rademacherConvPower k (1 : ℝ)
        = ∫⁻ s : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (Real.sqrt (2 * a) * s * z))
            ∂gaussianReal 0 1 ∂rademacherConvPower k (1 : ℝ) := by
          refine lintegral_congr fun s ↦ ?_
          exact ofReal_integral_eq_lintegral_ofReal
            (integrable_exp_mul_gaussianReal (Real.sqrt (2 * a) * s))
            (ae_of_all _ fun z ↦ (Real.exp_pos _).le)
      _ = ∫⁻ z : ℝ, ∫⁻ s : ℝ, ENNReal.ofReal (Real.exp (Real.sqrt (2 * a) * s * z))
            ∂rademacherConvPower k (1 : ℝ) ∂gaussianReal 0 1 := htonelli
      _ ≤ ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp ((k : ℝ) * a * z ^ 2)) ∂gaussianReal 0 1 :=
          lintegral_mono hinner_z
      _ = ENNReal.ofReal (∫ z : ℝ, Real.exp ((k : ℝ) * a * z ^ 2) ∂gaussianReal 0 1) :=
          (ofReal_integral_eq_lintegral_ofReal hgauss_integrable
            (ae_of_all _ fun z ↦ (Real.exp_pos _).le)).symm
      _ = ENNReal.ofReal ((1 - 2 * (k : ℝ) * a) ^ (-(1 / 2 : ℝ))) := by rw [hgauss_int]
  have h_lhs_int : Integrable
      (fun s : ℝ ↦ ∫ z : ℝ, Real.exp (Real.sqrt (2 * a) * s * z) ∂gaussianReal 0 1)
      (rademacherConvPower k (1 : ℝ)) := by
    have hmeas_lhs : Measurable
        (fun s : ℝ ↦ ∫ z : ℝ, Real.exp (Real.sqrt (2 * a) * s * z) ∂gaussianReal 0 1) := by
      have : (fun s : ℝ ↦ ∫ z : ℝ, Real.exp (Real.sqrt (2 * a) * s * z) ∂gaussianReal 0 1) =
          fun s : ℝ ↦ Real.exp (β * ‖s • t‖ ^ 2) := funext fun s ↦ (hgauss_lin s).symm
      rw [this]; fun_prop
    refine ⟨hmeas_lhs.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun s ↦
      integral_nonneg fun z ↦ (Real.exp_pos _).le)]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal h_lhs_int
    (ae_of_all _ fun s ↦ integral_nonneg fun z ↦ (Real.exp_pos _).le)] at hlint_le
  have hrhs_eq : 1 - 2 * (k : ℝ) * a = 1 - 2 * β * (k : ℝ) * ‖t‖ ^ 2 := by
    dsimp only [a]; ring
  rw [hrhs_eq] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (by linarith) _)).mp hlint_le

end SubGaussianBounds

/-! ### Weak Convergence and Sharpness -/

section ConvergenceAndSharpness

/-- Convergence in distribution of scaled Rademacher convolution powers on
`EuclideanSpace ℝ (Fin d)`: as `n → ∞`, `rademacherConvPower n ((n : ℝ) ^ (-(1 / 2 : ℝ)) • t)`
converges weakly to the rank-one Gaussian `multivariateGaussian 0 (Matrix.vecMulVec t t)`. -/
theorem tendsto_rademacherConvPower_multivariateGaussian {d : ℕ}
    (t : EuclideanSpace ℝ (Fin d)) :
    Tendsto
      (fun n : ℕ ↦
        (rademacherConvPower n (((n : ℝ) ^ (-(1 / 2 : ℝ))) • t)).toProbabilityMeasure)
      atTop
      (𝓝 (multivariateGaussian 0 (Matrix.vecMulVec t.ofLp t.ofLp)).toProbabilityMeasure) := by
  have hLP_tendsto :
      Tendsto
        (fun n : ℕ ↦
          LevyProkhorov.ofMeasure
            (rademacherConvPower n (((n : ℝ) ^ (-(1 / 2 : ℝ))) • t)).toProbabilityMeasure)
        atTop
        (𝓝 (LevyProkhorov.ofMeasure (multivariateGaussian 0
          (Matrix.vecMulVec t.ofLp t.ofLp)).toProbabilityMeasure)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((3 * ‖t‖ / (ε / 2) ^ 2) ^ 2)
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_of_max_le_right hn))
    have hcov :
        (n : ℝ) • Matrix.vecMulVec ((((n : ℝ) ^ (-(1 / 2 : ℝ))) • t).ofLp)
            ((((n : ℝ) ^ (-(1 / 2 : ℝ))) • t).ofLp) =
          Matrix.vecMulVec t.ofLp t.ofLp := by
      ext i j
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul]
      have hsq : ((n : ℝ) ^ (-(1 / 2 : ℝ))) * ((n : ℝ) ^ (-(1 / 2 : ℝ))) = (n : ℝ)⁻¹ := by
        rw [← Real.rpow_add hn_pos]
        norm_num
        exact Real.rpow_neg_one (n : ℝ)
      calc
        (n : ℝ) * (((n : ℝ) ^ (-(1 / 2 : ℝ)) * t.ofLp i) *
            ((n : ℝ) ^ (-(1 / 2 : ℝ)) * t.ofLp j))
          = (n : ℝ) * (((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) *
              (t.ofLp i * t.ofLp j)) := by ring
        _ = (n : ℝ) * ((n : ℝ)⁻¹ * (t.ofLp i * t.ofLp j)) := by rw [hsq]
        _ = t.ofLp i * t.ofLp j := by field_simp [hn_pos.ne']
    have hW := wassersteinEDist_rademacherConvPower_euclidean_le n
      (((n : ℝ) ^ (-(1 / 2 : ℝ))) • t)
    rw [hcov] at hW
    have hnorm : ‖((n : ℝ) ^ (-(1 / 2 : ℝ))) • t‖ = (Real.sqrt (n : ℝ))⁻¹ * ‖t‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn_pos _),
        Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
    rw [hnorm] at hW
    have hbound_lt : 3 * ((Real.sqrt (n : ℝ))⁻¹ * ‖t‖) < (ε / 2) * (ε / 2) := by
      have hε2 : 0 < ε / 2 := half_pos hε
      have hsqrt_gt : 3 * ‖t‖ / (ε / 2) ^ 2 < Real.sqrt (n : ℝ) := by
        have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_of_max_le_left hn)
        have hlt : (3 * ‖t‖ / (ε / 2) ^ 2) ^ 2 < (n : ℝ) := hN.trans_le hle
        have hnn : 0 ≤ 3 * ‖t‖ / (ε / 2) ^ 2 := by positivity
        calc
          3 * ‖t‖ / (ε / 2) ^ 2 = Real.sqrt ((3 * ‖t‖ / (ε / 2) ^ 2) ^ 2) :=
            (Real.sqrt_sq hnn).symm
          _ < Real.sqrt (n : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
      have hmul : 3 * ‖t‖ < Real.sqrt (n : ℝ) * (ε / 2) ^ 2 :=
        (div_lt_iff₀ (sq_pos_of_pos hε2)).mp hsqrt_gt
      have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      calc
        3 * ((Real.sqrt (n : ℝ))⁻¹ * ‖t‖) = (3 * ‖t‖) / Real.sqrt (n : ℝ) := by ring
        _ < (Real.sqrt (n : ℝ) * (ε / 2) ^ 2) / Real.sqrt (n : ℝ) :=
          div_lt_div_of_pos_right hmul hsqrt_pos
        _ = (ε / 2) * (ε / 2) := by
            rw [mul_div_cancel_left₀ _ hsqrt_pos.ne', sq]
    have hW_lt :
        TauCeti.wassersteinEDist 1
            (rademacherConvPower n (((n : ℝ) ^ (-(1 / 2 : ℝ))) • t))
            (multivariateGaussian 0 (Matrix.vecMulVec t.ofLp t.ofLp)) <
          ENNReal.ofReal (ε / 2) * ENNReal.ofReal (ε / 2) := by
      rw [← ENNReal.ofReal_mul (half_pos hε).le]
      exact lt_of_le_of_lt hW
        ((ENNReal.ofReal_lt_ofReal_iff (mul_pos (half_pos hε) (half_pos hε))).mpr hbound_lt)
    have hLP := TauCeti.levyProkhorovEDist_le_of_wassersteinEDist_lt_mul_self
      measurable_edist le_rfl hW_lt
    rw [LevyProkhorov.dist_probabilityMeasure_def, levyProkhorovDist]
    simp only [Measure.coe_toProbabilityMeasure]
    calc
      (levyProkhorovEDist
          (rademacherConvPower n (((n : ℝ) ^ (-(1 / 2 : ℝ))) • t))
          (multivariateGaussian 0 (Matrix.vecMulVec t.ofLp t.ofLp))).toReal
        ≤ (ENNReal.ofReal (ε / 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hLP
      _ = ε / 2 := ENNReal.toReal_ofReal (half_pos hε).le
      _ < ε := half_lt_self hε
  exact (LevyProkhorov.continuous_toMeasure_probabilityMeasure.continuousAt.tendsto).comp
    hLP_tendsto

/-- Exact scaling identity on `ℝ`: the `W₁` distance between `rademacherConvPower k t` and
`gaussianReal 0 ((k : ℝ) * t ^ 2).toNNReal` scales linearly with `|t|`. -/
theorem wassersteinEDist_rademacherConvPower_real_eq_mul_abs (k : ℕ) (t : ℝ) :
    TauCeti.wassersteinEDist 1 (rademacherConvPower k t)
        (gaussianReal 0 ((k : ℝ) * t ^ 2).toNNReal) =
      ENNReal.ofReal |t| *
        TauCeti.wassersteinEDist 1 (rademacherConvPower k (1 : ℝ))
          (gaussianReal 0 (k : ℝ≥0)) := by
  by_cases ht : t = 0
  · subst ht
    simp only [rademacherConvPower_zero_step, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, Real.toNNReal_zero, gaussianReal_zero_var,
      TauCeti.wassersteinEDist_self, abs_zero, ENNReal.ofReal_zero, zero_mul]
  have hrad_t :
      rademacherConvPower k t = (rademacherConvPower k (1 : ℝ)).map (fun s : ℝ ↦ t * s) := by
    simpa [smul_eq_mul, mul_comm] using rademacherConvPower_eq_map_one k t (by fun_prop)
  have hgauss_t :
      gaussianReal 0 ((k : ℝ) * t ^ 2).toNNReal =
        (gaussianReal 0 (k : ℝ≥0)).map (fun s : ℝ ↦ t * s) := by
    rw [gaussianReal_map_const_mul t, mul_zero]
    congr 1
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_natCast, Real.coe_toNNReal',
      max_eq_left (by positivity : (0 : ℝ) ≤ (k : ℝ) * t ^ 2)]
    ring
  have hrad_1 : rademacherConvPower k (1 : ℝ) =
      (rademacherConvPower k t).map (fun s : ℝ ↦ t⁻¹ * s) := by
    rw [hrad_t, Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp : ((fun s : ℝ ↦ t⁻¹ * s) ∘ fun s : ℝ ↦ t * s) = id := by
      ext s; simp [Function.comp_apply, inv_mul_cancel_left₀ ht]
    rw [hcomp, Measure.map_id]
  have hgauss_1 : gaussianReal 0 (k : ℝ≥0) =
      (gaussianReal 0 ((k : ℝ) * t ^ 2).toNNReal).map (fun s : ℝ ↦ t⁻¹ * s) := by
    rw [hgauss_t, Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp : ((fun s : ℝ ↦ t⁻¹ * s) ∘ fun s : ℝ ↦ t * s) = id := by
      ext s; simp [Function.comp_apply, inv_mul_cancel_left₀ ht]
    rw [hcomp, Measure.map_id]
  have hlip_t : LipschitzWith ‖t‖₊ (fun s : ℝ ↦ t * s) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, coe_nnNorm, Real.norm_eq_abs]
  have hlip_inv : LipschitzWith ‖t⁻¹‖₊ (fun s : ℝ ↦ t⁻¹ * s) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, coe_nnNorm, Real.norm_eq_abs]
  have hcoe_t : (‖t‖₊ : ℝ≥0∞) = ENNReal.ofReal |t| := by
    rw [ENNReal.ofReal_eq_coe_nnreal (abs_nonneg t)]; congr 1
  have hcoe_inv : (‖t⁻¹‖₊ : ℝ≥0∞) = (ENNReal.ofReal |t|)⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos (abs_pos.mpr ht),
      ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr (abs_nonneg t))]
    congr 1; ext; simp [Real.norm_eq_abs]
  have hle : TauCeti.wassersteinEDist 1 (rademacherConvPower k t)
      (gaussianReal 0 ((k : ℝ) * t ^ 2).toNNReal) ≤
      ENNReal.ofReal |t| *
        TauCeti.wassersteinEDist 1 (rademacherConvPower k (1 : ℝ))
          (gaussianReal 0 (k : ℝ≥0)) := by
    rw [hrad_t, hgauss_t, ← hcoe_t]
    exact TauCeti.wassersteinEDist_map_le_mul (p := 1) measurable_edist (by fun_prop) hlip_t _ _
  have hge : ENNReal.ofReal |t| *
      TauCeti.wassersteinEDist 1 (rademacherConvPower k (1 : ℝ)) (gaussianReal 0 (k : ℝ≥0)) ≤
      TauCeti.wassersteinEDist 1 (rademacherConvPower k t)
        (gaussianReal 0 ((k : ℝ) * t ^ 2).toNNReal) := by
    have hinv_le := TauCeti.wassersteinEDist_map_le_mul (p := 1) measurable_edist
      (by fun_prop) hlip_inv (rademacherConvPower k t) (gaussianReal 0 ((k : ℝ) * t ^ 2).toNNReal)
    rw [← hrad_1, ← hgauss_1, hcoe_inv] at hinv_le
    have ht_pos : ENNReal.ofReal |t| ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (abs_pos.mpr ht)).ne'
    calc
      ENNReal.ofReal |t| *
          TauCeti.wassersteinEDist 1 (rademacherConvPower k (1 : ℝ)) (gaussianReal 0 (k : ℝ≥0))
        ≤ ENNReal.ofReal |t| *
            ((ENNReal.ofReal |t|)⁻¹ *
              TauCeti.wassersteinEDist 1 (rademacherConvPower k t)
                (gaussianReal 0 ((k : ℝ) * t ^ 2).toNNReal)) := by gcongr
      _ = TauCeti.wassersteinEDist 1 (rademacherConvPower k t)
            (gaussianReal 0 ((k : ℝ) * t ^ 2).toNNReal) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel ht_pos ENNReal.ofReal_ne_top, one_mul]
  exact le_antisymm hle hge

/-- Exact scaling identity on `EuclideanSpace ℝ (Fin d)`: the `W₁` distance between
`rademacherConvPower k t` and `multivariateGaussian 0 ((k : ℝ) • Matrix.vecMulVec t t)` equals
`‖t‖` times the unit-step 1D `W₁` distance. -/
theorem wassersteinEDist_rademacherConvPower_euclidean_eq_mul_norm {d : ℕ} (k : ℕ)
    (t : EuclideanSpace ℝ (Fin d)) :
    TauCeti.wassersteinEDist 1 (rademacherConvPower k t)
        (multivariateGaussian 0 ((k : ℝ) • Matrix.vecMulVec t.ofLp t.ofLp)) =
      ENNReal.ofReal ‖t‖ *
        TauCeti.wassersteinEDist 1 (rademacherConvPower k (1 : ℝ))
          (gaussianReal 0 (k : ℝ≥0)) := by
  by_cases ht : t = 0
  · subst ht
    simp only [rademacherConvPower_zero_step, norm_zero, ENNReal.ofReal_zero, zero_mul]
    have h0 : ((k : ℝ) • Matrix.vecMulVec (0 : EuclideanSpace ℝ (Fin d)).ofLp
        (0 : EuclideanSpace ℝ (Fin d)).ofLp) = 0 := by
      ext i j; simp
    rw [h0]
    have hmg : multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 0 = Measure.dirac 0 := by
      have h1 := multivariateGaussian_rankOne_eq_map k (0 : EuclideanSpace ℝ (Fin d))
      rw [h0] at h1
      rw [h1]
      have hconst : (fun s : ℝ ↦ s • (0 : EuclideanSpace ℝ (Fin d))) = fun _ ↦ 0 := by
        ext s; simp
      rw [hconst, Measure.map_const]
      simp
    rw [hmg, TauCeti.wassersteinEDist_self]
  have hnorm_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht
  set u : EuclideanSpace ℝ (Fin d) := ‖t‖⁻¹ • t
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hiso : Isometry (fun s : ℝ ↦ s • u) :=
    Isometry.of_dist_eq fun x y ↦ by
      rw [dist_eq_norm, ← sub_smul, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, Real.dist_eq]
  have hmeas_emb : MeasurableEmbedding (fun s : ℝ ↦ s • u) :=
    hiso.isClosedEmbedding.measurableEmbedding
  have hrad_comp :
      rademacherConvPower k t =
        (rademacherConvPower k ‖t‖).map (fun s : ℝ ↦ s • u) := by
    rw [rademacherConvPower_eq_map_one k t (by fun_prop),
      rademacherConvPower_eq_map_one k ‖t‖ (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext s
    simp only [Function.comp_apply, smul_eq_mul, u, smul_smul]
    rw [mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', mul_one]
  have hgauss_comp :
      multivariateGaussian 0 ((k : ℝ) • Matrix.vecMulVec t.ofLp t.ofLp) =
        (gaussianReal 0 ((k : ℝ) * ‖t‖ ^ 2).toNNReal).map (fun s : ℝ ↦ s • u) := by
    rw [multivariateGaussian_rankOne_eq_map k t]
    have hg_scale :
        gaussianReal 0 ((k : ℝ) * ‖t‖ ^ 2).toNNReal =
          (gaussianReal 0 (k : ℝ≥0)).map (fun s : ℝ ↦ ‖t‖ * s) := by
      rw [gaussianReal_map_const_mul ‖t‖, mul_zero]
      congr 1; ext
      simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_natCast, Real.coe_toNNReal',
        max_eq_left (by positivity : (0 : ℝ) ≤ (k : ℝ) * ‖t‖ ^ 2)]
      ring
    rw [hg_scale, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext s
    simp only [Function.comp_apply, u, smul_smul]
    rw [mul_comm ‖t‖ s, mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', mul_one]
  rw [hrad_comp, hgauss_comp, TauCeti.wassersteinEDist_map_eq hmeas_emb hiso,
    wassersteinEDist_rademacherConvPower_real_eq_mul_abs, abs_of_pos hnorm_pos]

/-- Sharpness check on `ℝ`: for `k = 1` and any nonzero step `t ≠ 0`, the `W₁` distance
between `rademacherConvPower 1 t` and `gaussianReal 0 (t ^ 2).toNNReal` is strictly positive. -/
theorem wassersteinEDist_rademacherConvPower_one_pos {t : ℝ} (ht : t ≠ 0) :
    0 < TauCeti.wassersteinEDist 1 (rademacherConvPower 1 t)
      (gaussianReal 0 (t ^ 2).toNNReal) := by
  by_contra h
  rw [not_lt, nonpos_iff_eq_zero] at h
  have heq : rademacherConvPower 1 t = gaussianReal 0 (t ^ 2).toNNReal :=
    TauCeti.eq_of_wassersteinEDist_eq_zero one_ne_zero _ _ h
  have hv_ne : (t ^ 2).toNNReal ≠ 0 := by
    intro hv0
    have h0 : ((t ^ 2).toNNReal : ℝ) = 0 := by exact_mod_cast hv0
    rw [Real.coe_toNNReal _ (sq_nonneg t)] at h0
    exact ht (sq_eq_zero_iff.mp h0)
  have hsing : rademacherConvPower 1 t {t} = gaussianReal 0 (t ^ 2).toNNReal {t} :=
    congrArg (fun μ : Measure ℝ ↦ μ {t}) heq
  have hgauss_zero : gaussianReal 0 (t ^ 2).toNNReal {t} = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) hv_ne
    exact measure_singleton t
  have hrad_pos : (2 : ℝ≥0∞)⁻¹ ≤ rademacherConvPower 1 t {t} := by
    rw [rademacherConvPower_one, rademacherStepMeasure_apply,
      Measure.dirac_apply' _ (measurableSet_singleton t), Set.indicator_of_mem rfl,
      Pi.one_apply, mul_one]
    exact le_self_add
  rw [hgauss_zero] at hsing
  have hle : (2 : ℝ≥0∞)⁻¹ ≤ 0 := hrad_pos.trans_eq hsing
  exact (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top) (nonpos_iff_eq_zero.mp hle)

/-- Sharpness check on `EuclideanSpace ℝ (Fin d)`: for `k = 1` and any nonzero step `t ≠ 0`,
the `W₁` distance between `rademacherConvPower 1 t` and
`multivariateGaussian 0 ((1 : ℝ) • Matrix.vecMulVec t t)` is strictly positive. -/
theorem wassersteinEDist_rademacherConvPower_euclidean_one_pos {d : ℕ}
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ≠ 0) :
    0 < TauCeti.wassersteinEDist 1 (rademacherConvPower 1 t)
      (multivariateGaussian 0 ((1 : ℝ) • Matrix.vecMulVec t.ofLp t.ofLp)) := by
  have hscale := wassersteinEDist_rademacherConvPower_euclidean_eq_mul_norm 1 t
  simp only [Nat.cast_one] at hscale
  rw [hscale]
  have h1 :
      0 < TauCeti.wassersteinEDist 1 (rademacherConvPower 1 (1 : ℝ)) (gaussianReal 0 1) := by
    simpa using wassersteinEDist_rademacherConvPower_one_pos (t := (1 : ℝ)) one_ne_zero
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr ht)).ne' h1.ne'

end ConvergenceAndSharpness

end ProbabilityTheory
