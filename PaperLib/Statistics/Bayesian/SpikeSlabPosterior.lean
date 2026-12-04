module

public import PaperLib.Statistics.OptimalDesign.BayesianLinear
public import PaperLib.Analysis.Matrix.SubmatrixNorms
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Analysis.Matrix.SchurComplement

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Bayesian Spike-and-Slab Linear Regression Posterior and Support Decomposition

Exact measure-theoretic formulation of Bayesian linear regression with an independent
Bernoulli–Gaussian spike-and-slab prior $\pi_q = \bigotimes_{i \in \iota}
\bigl((1 - q_i)\delta_0 + q_i \mathcal{N}(0, 1)\bigr)$ and isotropic Gaussian likelihood
$y \mid \theta \sim \mathcal{N}(X\theta, \sigma^2 I_\kappa)$.

## Main declarations

* `ProbabilityTheory.spikeSlabCoordPrior`, `ProbabilityTheory.spikeSlabPrior`,
  `ProbabilityTheory.embedSupport`, `ProbabilityTheory.spikeSlabSupportPriorWeight`,
  `ProbabilityTheory.spikeSlabPrior_eq_sum_support`: coordinatewise spike-and-slab prior, product
  prior on `ι → ℝ`, zero-padding embedding from `S → ℝ`, support weights, and exact finite mixture
  decomposition over supports `S : Finset ι`.
* `ProbabilityTheory.gaussianLinRegUnnormLik`, `ProbabilityTheory.spikeSlabPosterior`,
  `ProbabilityTheory.isProbabilityMeasure_spikeSlabPosterior`,
  `ProbabilityTheory.spikeSlabPosterior_lintegral_isBayesPosterior`,
  `ProbabilityTheory.spikeSlabPosterior_isBayesPosterior`: unnormalized Gaussian linear-regression
  likelihood, normalized spike-and-slab posterior measure, well-posedness as a probability
  measure, and exact Bayesian disintegration under the joint generative model.
* `ProbabilityTheory.sasPostPrecisionSub`, `ProbabilityTheory.sasPostInfoSub`,
  `ProbabilityTheory.sasSupportUnnormWeight`, `ProbabilityTheory.sasSupportPosterior`,
  `ProbabilityTheory.spikeSlabPosterior_eq_sum_support`,
  `ProbabilityTheory.spikeSlabPosterior_real_support_eq`,
  `ProbabilityTheory.spikeSlabPosterior_cond_on_support`,
  `ProbabilityTheory.cond_spikeSlabPosterior_support`: closed-form active-support precision
  matrices $A_S = \sigma^{-2} (X^\top X)_{S,S} + I_S$, information vectors
  $b_S = \sigma^{-2} (X^\top y)_S$, exact posterior support probabilities, posterior mixture
  representation, exact support mass formula, and conditional Gaussian posterior on each support.
* `ProbabilityTheory.sasSupportPosterior_finOne_witness`,
  `ProbabilityTheory.sasSupportPosterior_finTwo_witness`: concrete non-vacuity witnesses on
  `Fin 1` and `Fin 2`.
-/

public section

noncomputable section

open MeasureTheory Real TauCeti.Probability
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal ProbabilityTheory RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Spike-and-Slab Prior and Finite Support Decomposition -/

section SpikeAndSlabPrior

/-- Coordinatewise Bernoulli–Gaussian spike-and-slab prior on `ℝ` with inclusion weight `q`. -/
def spikeSlabCoordPrior (q : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - q) • Measure.dirac 0 + ENNReal.ofReal q • gaussianReal 0 1

/-- Definitional unfolding of `ProbabilityTheory.spikeSlabCoordPrior`. -/
theorem spikeSlabCoordPrior_def (q : ℝ) :
    spikeSlabCoordPrior q =
      ENNReal.ofReal (1 - q) • Measure.dirac 0 + ENNReal.ofReal q • gaussianReal 0 1 := by rfl

/-- Evaluation of `ProbabilityTheory.spikeSlabCoordPrior` on any set `s : Set ℝ`. -/
theorem spikeSlabCoordPrior_apply (q : ℝ) (s : Set ℝ) :
    spikeSlabCoordPrior q s =
      ENNReal.ofReal (1 - q) * Measure.dirac 0 s + ENNReal.ofReal q * gaussianReal 0 1 s := by rfl

/-- Every `ProbabilityTheory.spikeSlabCoordPrior q` is a finite measure. -/
instance instIsFiniteMeasureSpikeSlabCoordPrior (q : ℝ) :
    IsFiniteMeasure (spikeSlabCoordPrior q) where
  measure_univ_lt_top := by
    rw [spikeSlabCoordPrior_apply, measure_univ, measure_univ, mul_one, mul_one]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

/-- For `q ∈ [0, 1]`, `ProbabilityTheory.spikeSlabCoordPrior q` is a probability measure. -/
theorem isProbabilityMeasure_spikeSlabCoordPrior {q : ℝ} (hq : q ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (spikeSlabCoordPrior q) where
  measure_univ := by
    have hq1 : 0 ≤ 1 - q := sub_nonneg.mpr hq.2
    rw [spikeSlabCoordPrior_apply, measure_univ, measure_univ, mul_one, mul_one,
      ← ENNReal.ofReal_add hq1 hq.1, sub_add_cancel, ENNReal.ofReal_one]

section ProductPrior

variable {ι : Type*} [Fintype ι]

/-- Product Bernoulli–Gaussian spike-and-slab prior on `ι → ℝ` with inclusion vector `q`. -/
def spikeSlabPrior (q : ι → ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun i ↦ spikeSlabCoordPrior (q i)

/-- Definitional unfolding of `ProbabilityTheory.spikeSlabPrior`. -/
theorem spikeSlabPrior_def (q : ι → ℝ) :
    spikeSlabPrior q = Measure.pi fun i ↦ spikeSlabCoordPrior (q i) := by rfl

/-- Evaluation of `ProbabilityTheory.spikeSlabPrior` on any set `s : Set (ι → ℝ)`. -/
theorem spikeSlabPrior_apply (q : ι → ℝ) (s : Set (ι → ℝ)) :
    spikeSlabPrior q s = (Measure.pi fun i ↦ spikeSlabCoordPrior (q i)) s := by rfl

/-- Every `ProbabilityTheory.spikeSlabPrior q` is a finite measure. -/
instance instIsFiniteMeasureSpikeSlabPrior (q : ι → ℝ) :
    IsFiniteMeasure (spikeSlabPrior q) := by
  rw [spikeSlabPrior_def]; infer_instance

/-- Rectangle formula for `ProbabilityTheory.spikeSlabPrior`. -/
theorem spikeSlabPrior_pi (q : ι → ℝ) (s : ι → Set ℝ) :
    spikeSlabPrior q (Set.univ.pi s) = ∏ i, spikeSlabCoordPrior (q i) (s i) := by
  rw [spikeSlabPrior_def, Measure.pi_pi]

/-- When `∀ i, q i ∈ [0, 1]`, `ProbabilityTheory.spikeSlabPrior q` is a probability measure. -/
theorem isProbabilityMeasure_spikeSlabPrior {q : ι → ℝ} (hq : ∀ i, q i ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (spikeSlabPrior q) := by
  have : ∀ i, IsProbabilityMeasure (spikeSlabCoordPrior (q i)) :=
    fun i ↦ isProbabilityMeasure_spikeSlabCoordPrior (hq i)
  rw [spikeSlabPrior_def]; infer_instance

end ProductPrior

section SupportEmbedding

variable {ι : Type*} [DecidableEq ι]

/-- Zero-padded coordinate embedding `embedSupport S : (S → ℝ) → (ι → ℝ)` of an active
support `S : Finset ι`. -/
def embedSupport (S : Finset ι) (u : S → ℝ) (i : ι) : ℝ :=
  if h : i ∈ S then u ⟨i, h⟩ else 0

/-- Definitional unfolding of `ProbabilityTheory.embedSupport`. -/
theorem embedSupport_def (S : Finset ι) (u : S → ℝ) :
    embedSupport S u = fun i ↦ if h : i ∈ S then u ⟨i, h⟩ else 0 := by rfl

/-- Coordinatewise evaluation of `ProbabilityTheory.embedSupport`. -/
@[simp]
theorem embedSupport_apply (S : Finset ι) (u : S → ℝ) (i : ι) :
    embedSupport S u i = if h : i ∈ S then u ⟨i, h⟩ else 0 := by rfl

/-- On an active index `i ∈ S`, `embedSupport S u i = u ⟨i, hi⟩`. -/
theorem embedSupport_of_mem (S : Finset ι) (u : S → ℝ) {i : ι} (hi : i ∈ S) :
    embedSupport S u i = u ⟨i, hi⟩ := by simp [hi]

/-- Off the active support `i ∉ S`, `embedSupport S u i = 0`. -/
theorem embedSupport_of_notMem (S : Finset ι) (u : S → ℝ) {i : ι} (hi : i ∉ S) :
    embedSupport S u i = 0 := by simp [hi]

/-- `embedSupport S` is injective. -/
theorem embedSupport_injective (S : Finset ι) : Function.Injective (embedSupport S) := by
  intro u v h
  ext ⟨i, hi⟩
  have h' := congr_fun h i
  simpa [hi] using h'

/-- `embedSupport S : (S → ℝ) → (ι → ℝ)` is continuous. -/
theorem continuous_embedSupport (S : Finset ι) : Continuous (embedSupport S) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i ∈ S
  · rw [show (fun u : S → ℝ ↦ embedSupport S u i) = fun u ↦ u ⟨i, hi⟩ from
      funext fun u ↦ embedSupport_of_mem S u hi]
    exact continuous_apply (⟨i, hi⟩ : S)
  · rw [show (fun u : S → ℝ ↦ embedSupport S u i) = fun _ ↦ 0 from
      funext fun u ↦ embedSupport_of_notMem S u hi]
    exact continuous_const

/-- `embedSupport S : (S → ℝ) → (ι → ℝ)` is measurable. -/
@[fun_prop]
theorem measurable_embedSupport (S : Finset ι) : Measurable (embedSupport S) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases hi : i ∈ S
  · rw [show (fun u : S → ℝ ↦ embedSupport S u i) = fun u ↦ u ⟨i, hi⟩ from
      funext fun u ↦ embedSupport_of_mem S u hi]
    exact measurable_pi_apply (⟨i, hi⟩ : S)
  · rw [show (fun u : S → ℝ ↦ embedSupport S u i) = fun _ ↦ 0 from
      funext fun u ↦ embedSupport_of_notMem S u hi]
    exact measurable_const

private lemma map_embedSupport_multivariateGaussian_one (S : Finset ι) :
    (multivariateGaussian (0 : EuclideanSpace ℝ S) (1 : Matrix S S ℝ)).map
        (fun u ↦ embedSupport S u.ofLp) =
      (Measure.pi fun _ : S ↦ gaussianReal 0 1).map (embedSupport S) := by
  have hf : Measurable (WithLp.toLp 2 : (S → ℝ) → EuclideanSpace ℝ S) := by fun_prop
  have hg : Measurable (fun u : EuclideanSpace ℝ S ↦ embedSupport S u.ofLp) :=
    (measurable_embedSupport S).comp (by fun_prop)
  rw [multivariateGaussian_one_eq_map_pi, Measure.map_map hg hf]
  simp only [PiLp.zero_apply]
  rfl

end SupportEmbedding

section SupportDecomposition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Prior inclusion-exclusion weight `∏ i ∈ S, q i * ∏ i ∈ Sᶜ, (1 - q i)` of support `S`. -/
def spikeSlabSupportPriorWeight (q : ι → ℝ) (S : Finset ι) : ℝ :=
  (∏ i ∈ S, q i) * ∏ i ∈ Sᶜ, (1 - q i)

/-- Definitional unfolding of `ProbabilityTheory.spikeSlabSupportPriorWeight`. -/
theorem spikeSlabSupportPriorWeight_def (q : ι → ℝ) :
    spikeSlabSupportPriorWeight q = fun S ↦ (∏ i ∈ S, q i) * ∏ i ∈ Sᶜ, (1 - q i) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.spikeSlabSupportPriorWeight`. -/
@[simp]
theorem spikeSlabSupportPriorWeight_apply (q : ι → ℝ) (S : Finset ι) :
    spikeSlabSupportPriorWeight q S = (∏ i ∈ S, q i) * ∏ i ∈ Sᶜ, (1 - q i) := by rfl

/-- Nonnegativity of `spikeSlabSupportPriorWeight q S` when `∀ i, q i ∈ [0, 1]`. -/
theorem spikeSlabSupportPriorWeight_nonneg {q : ι → ℝ} (hq : ∀ i, q i ∈ Set.Icc 0 1)
    (S : Finset ι) : 0 ≤ spikeSlabSupportPriorWeight q S := by
  rw [spikeSlabSupportPriorWeight_apply]
  exact mul_nonneg (Finset.prod_nonneg fun i _ ↦ (hq i).1)
    (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hq i).2)

/-- Strict positivity of `spikeSlabSupportPriorWeight q S` when `∀ i, q i ∈ (0, 1)`. -/
theorem spikeSlabSupportPriorWeight_pos {q : ι → ℝ} (hq : ∀ i, q i ∈ Set.Ioo 0 1)
    (S : Finset ι) : 0 < spikeSlabSupportPriorWeight q S := by
  rw [spikeSlabSupportPriorWeight_apply]
  exact mul_pos (Finset.prod_pos fun i _ ↦ (hq i).1)
    (Finset.prod_pos fun i _ ↦ sub_pos.mpr (hq i).2)

private lemma measure_finset_sum_apply {α β : Type*} [MeasurableSpace α]
    (T : Finset β) (μ : β → Measure α) (s : Set α) :
    (∑ b ∈ T, μ b) s = ∑ b ∈ T, μ b s := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

private lemma map_embedSupport_pi_gaussianReal_univ_pi (S : Finset ι) {s : ι → Set ℝ}
    (hs : ∀ i, MeasurableSet (s i)) :
    ((Measure.pi fun _ : S ↦ gaussianReal 0 1).map (embedSupport S)) (Set.univ.pi s) =
      (∏ i ∈ S, gaussianReal 0 1 (s i)) * ∏ i ∈ Sᶜ, Measure.dirac (0 : ℝ) (s i) := by
  have hem : Measurable (embedSupport S) := measurable_embedSupport S
  rw [Measure.map_apply hem (MeasurableSet.univ_pi hs)]
  by_cases h0 : ∀ i ∈ Sᶜ, (0 : ℝ) ∈ s i
  · have hpre : embedSupport S ⁻¹' Set.univ.pi s = Set.univ.pi (fun j : S ↦ s j.1) := by
      ext u
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, embedSupport_apply]
      constructor
      · intro hu j
        simpa [j.2] using hu j.1
      · intro hu i
        by_cases hi : i ∈ S
        · simpa [hi] using hu ⟨i, hi⟩
        · simp only [hi, ↓reduceDIte]
          exact h0 i (Finset.mem_compl.mpr hi)
    have hdir : ∏ i ∈ Sᶜ, Measure.dirac (0 : ℝ) (s i) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by simp [h0 i hi]
    have hprod : ∏ j : S, gaussianReal 0 1 (s j.1) = ∏ i ∈ S, gaussianReal 0 1 (s i) := by
      simpa using (Finset.prod_coe_sort S fun i ↦ gaussianReal 0 1 (s i))
    rw [hpre, Measure.pi_pi, hprod, hdir, mul_one]
  · push Not at h0
    obtain ⟨i₀, hi₀, hnot⟩ := h0
    have hi₀_not : i₀ ∉ S := Finset.mem_compl.mp hi₀
    have hpre : embedSupport S ⁻¹' Set.univ.pi s = ∅ := by
      ext u
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const,
        Set.mem_empty_iff_false, iff_false]
      intro hu
      have := hu i₀
      rw [embedSupport_of_notMem S u hi₀_not] at this
      exact hnot this
    have hdir : ∏ i ∈ Sᶜ, Measure.dirac (0 : ℝ) (s i) = 0 :=
      Finset.prod_eq_zero hi₀ (by simp [hnot])
    rw [hpre, measure_empty, hdir, mul_zero]

/-- **Spike-and-slab prior support mixture decomposition**: for `∀ i, q i ∈ [0, 1]`,
`spikeSlabPrior q` equals the finite mixture over active supports `S : Finset ι` of the
zero-padded standard Gaussian laws on `S` weighted by `spikeSlabSupportPriorWeight q S`. -/
theorem spikeSlabPrior_eq_sum_support {q : ι → ℝ} (hq : ∀ i, q i ∈ Set.Icc 0 1) :
    spikeSlabPrior q =
      ∑ S : Finset ι, ENNReal.ofReal (spikeSlabSupportPriorWeight q S) •
        ((multivariateGaussian (0 : EuclideanSpace ℝ S) (1 : Matrix S S ℝ)).map
          (fun u ↦ embedSupport S u.ofLp)) := by
  rw [spikeSlabPrior_def]
  refine Measure.pi_eq fun s hs ↦ ?_
  have hsum_apply :
      (∑ S : Finset ι, ENNReal.ofReal (spikeSlabSupportPriorWeight q S) •
        ((multivariateGaussian (0 : EuclideanSpace ℝ S) (1 : Matrix S S ℝ)).map
          (fun u ↦ embedSupport S u.ofLp))) (Set.univ.pi s) =
        ∑ S : Finset ι, ENNReal.ofReal (spikeSlabSupportPriorWeight q S) *
          ((multivariateGaussian (0 : EuclideanSpace ℝ S) (1 : Matrix S S ℝ)).map
            (fun u ↦ embedSupport S u.ofLp)) (Set.univ.pi s) := by
    rw [measure_finset_sum_apply]
    simp [smul_apply, smul_eq_mul]
  rw [hsum_apply]
  have hprod :
      ∏ i : ι, spikeSlabCoordPrior (q i) (s i) =
        ∑ S : Finset ι, (∏ i ∈ S, ENNReal.ofReal (q i) * gaussianReal 0 1 (s i)) *
          ∏ i ∈ Sᶜ, ENNReal.ofReal (1 - q i) * Measure.dirac (0 : ℝ) (s i) := by
    simp_rw [spikeSlabCoordPrior_apply, add_comm]
    exact Fintype.prod_add (fun i ↦ ENNReal.ofReal (q i) * gaussianReal 0 1 (s i))
      (fun i ↦ ENNReal.ofReal (1 - q i) * Measure.dirac (0 : ℝ) (s i))
  rw [hprod]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hwt : ENNReal.ofReal (spikeSlabSupportPriorWeight q S) =
      (∏ i ∈ S, ENNReal.ofReal (q i)) * ∏ i ∈ Sᶜ, ENNReal.ofReal (1 - q i) := by
    rw [spikeSlabSupportPriorWeight_apply,
      ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ (hq i).1),
      ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (hq i).1),
      ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ sub_nonneg.mpr (hq i).2)]
  rw [map_embedSupport_multivariateGaussian_one S,
    map_embedSupport_pi_gaussianReal_univ_pi S hs,
    hwt, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring

end SupportDecomposition

end SpikeAndSlabPrior

/-! ### 2. Gaussian Linear-Regression Likelihood, Posterior, and Disintegration -/

section LikelihoodAndPosterior

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Unnormalized isotropic Gaussian linear-regression likelihood
`exp (-(1 / (2 * σ²)) * ∑ r, (y r - (X *ᵥ θ) r) ^ 2)` in `ℝ≥0∞`. -/
def gaussianLinRegUnnormLik (σ : ℝ) (X : Matrix κ ι ℝ) (y : κ → ℝ) (θ : ι → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(1 / (2 * σ ^ 2)) * ∑ r : κ, (y r - (X *ᵥ θ) r) ^ 2))

/-- Definitional unfolding of `ProbabilityTheory.gaussianLinRegUnnormLik`. -/
theorem gaussianLinRegUnnormLik_def (σ : ℝ) (X : Matrix κ ι ℝ) (y : κ → ℝ) :
    gaussianLinRegUnnormLik σ X y = fun θ ↦
      ENNReal.ofReal (Real.exp (-(1 / (2 * σ ^ 2)) * ∑ r : κ, (y r - (X *ᵥ θ) r) ^ 2)) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.gaussianLinRegUnnormLik`. -/
theorem gaussianLinRegUnnormLik_apply (σ : ℝ) (X : Matrix κ ι ℝ) (y : κ → ℝ) (θ : ι → ℝ) :
    gaussianLinRegUnnormLik σ X y θ =
      ENNReal.ofReal (Real.exp (-(1 / (2 * σ ^ 2)) * ∑ r : κ, (y r - (X *ᵥ θ) r) ^ 2)) := by rfl

/-- `gaussianLinRegUnnormLik σ X y θ` is strictly positive everywhere. -/
theorem gaussianLinRegUnnormLik_pos (σ : ℝ) (X : Matrix κ ι ℝ) (y : κ → ℝ) (θ : ι → ℝ) :
    0 < gaussianLinRegUnnormLik σ X y θ := by
  rw [gaussianLinRegUnnormLik_apply, ENNReal.ofReal_pos]
  exact Real.exp_pos _

/-- `gaussianLinRegUnnormLik σ X y θ` is bounded above by `1`. -/
theorem gaussianLinRegUnnormLik_le_one (σ : ℝ) (X : Matrix κ ι ℝ) (y : κ → ℝ) (θ : ι → ℝ) :
    gaussianLinRegUnnormLik σ X y θ ≤ 1 := by
  rw [gaussianLinRegUnnormLik_apply, ENNReal.ofReal_le_one]
  refine Real.exp_le_one_iff.mpr ?_
  have hsum : 0 ≤ ∑ r : κ, (y r - (X *ᵥ θ) r) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcoef : 0 ≤ 1 / (2 * σ ^ 2) := by positivity
  nlinarith

/-- `gaussianLinRegUnnormLik σ X y θ` is finite (`≠ ⊤`). -/
theorem gaussianLinRegUnnormLik_ne_top (σ : ℝ) (X : Matrix κ ι ℝ) (y : κ → ℝ) (θ : ι → ℝ) :
    gaussianLinRegUnnormLik σ X y θ ≠ ⊤ := by
  rw [gaussianLinRegUnnormLik_apply]; exact ENNReal.ofReal_ne_top

/-- Measurability of `gaussianLinRegUnnormLik σ X y` in `θ`. -/
@[fun_prop]
theorem measurable_gaussianLinRegUnnormLik (σ : ℝ) (X : Matrix κ ι ℝ) (y : κ → ℝ) :
    Measurable (gaussianLinRegUnnormLik σ X y) := by
  rw [gaussianLinRegUnnormLik_def]
  refine Measurable.ennreal_ofReal (Real.continuous_exp.measurable.comp ?_)
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ ↦ ?_)
  refine (measurable_const.sub ?_).pow_const 2
  exact Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)

/-- Joint measurability of `(y, θ) ↦ gaussianLinRegUnnormLik σ X y θ`. -/
theorem measurable_uncurry_gaussianLinRegUnnormLik (σ : ℝ) (X : Matrix κ ι ℝ) :
    Measurable (fun p : (κ → ℝ) × (ι → ℝ) ↦ gaussianLinRegUnnormLik σ X p.1 p.2) := by
  simp_rw [gaussianLinRegUnnormLik_apply]
  refine Measurable.ennreal_ofReal (Real.continuous_exp.measurable.comp ?_)
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ ↦ ?_)
  refine (((measurable_pi_apply r).comp measurable_fst).sub ?_).pow_const 2
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.mul ((measurable_pi_apply i).comp measurable_snd)

/-- Normalized Bayesian spike-and-slab posterior measure on `ι → ℝ` given noise level `σ`,
design matrix `X`, and response vector `y`. -/
def spikeSlabPosterior (q : ι → ℝ) (σ : ℝ) (X : Matrix κ ι ℝ) (y : κ → ℝ) : Measure (ι → ℝ) :=
  let unnorm := (spikeSlabPrior q).withDensity (gaussianLinRegUnnormLik σ X y)
  (unnorm Set.univ)⁻¹ • unnorm

/-- Definitional unfolding of `ProbabilityTheory.spikeSlabPosterior`. -/
theorem spikeSlabPosterior_def (q : ι → ℝ) (σ : ℝ) (X : Matrix κ ι ℝ) (y : κ → ℝ) :
    spikeSlabPosterior q σ X y =
      ((spikeSlabPrior q).withDensity (gaussianLinRegUnnormLik σ X y) Set.univ)⁻¹ •
        (spikeSlabPrior q).withDensity (gaussianLinRegUnnormLik σ X y) := by rfl

/-- Evaluation of `ProbabilityTheory.spikeSlabPosterior` on any set `s : Set (ι → ℝ)`. -/
theorem spikeSlabPosterior_apply (q : ι → ℝ) (σ : ℝ) (X : Matrix κ ι ℝ) (y : κ → ℝ)
    (s : Set (ι → ℝ)) :
    spikeSlabPosterior q σ X y s =
      ((spikeSlabPrior q).withDensity (gaussianLinRegUnnormLik σ X y) Set.univ)⁻¹ *
        (spikeSlabPrior q).withDensity (gaussianLinRegUnnormLik σ X y) s := by rfl

/-- The unnormalized posterior total mass is strictly positive whenever `∀ i, q i ∈ [0, 1]`. -/
theorem unnorm_spikeSlabPosterior_univ_pos {q : ι → ℝ} (hq : ∀ i, q i ∈ Set.Icc 0 1)
    (σ : ℝ) (X : Matrix κ ι ℝ) (y : κ → ℝ) :
    0 < ((spikeSlabPrior q).withDensity (gaussianLinRegUnnormLik σ X y)) Set.univ := by
  have : IsProbabilityMeasure (spikeSlabPrior q) := isProbabilityMeasure_spikeSlabPrior hq
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero] at h0
  have hae : gaussianLinRegUnnormLik σ X y =ᵐ[spikeSlabPrior q] 0 :=
    (lintegral_eq_zero_iff (measurable_gaussianLinRegUnnormLik σ X y)).mp h0
  obtain ⟨θ, hθ⟩ := hae.exists
  exact (gaussianLinRegUnnormLik_pos σ X y θ).ne' hθ

/-- The unnormalized posterior total mass is at most `1` whenever `∀ i, q i ∈ [0, 1]`. -/
theorem unnorm_spikeSlabPosterior_univ_le_one {q : ι → ℝ} (hq : ∀ i, q i ∈ Set.Icc 0 1)
    (σ : ℝ) (X : Matrix κ ι ℝ) (y : κ → ℝ) :
    ((spikeSlabPrior q).withDensity (gaussianLinRegUnnormLik σ X y)) Set.univ ≤ 1 := by
  have : IsProbabilityMeasure (spikeSlabPrior q) := isProbabilityMeasure_spikeSlabPrior hq
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  calc
    ∫⁻ θ, gaussianLinRegUnnormLik σ X y θ ∂spikeSlabPrior q
      ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂spikeSlabPrior q :=
        lintegral_mono fun θ ↦ gaussianLinRegUnnormLik_le_one σ X y θ
    _ = 1 := by simp

/-- Well-posedness: `spikeSlabPosterior q σ X y` is a probability measure whenever
`∀ i, q i ∈ [0, 1]` (in particular for all `σ > 0` and all `σ : ℝ`). -/
theorem isProbabilityMeasure_spikeSlabPosterior {q : ι → ℝ} (hq : ∀ i, q i ∈ Set.Icc 0 1)
    (σ : ℝ) (X : Matrix κ ι ℝ) (y : κ → ℝ) :
    IsProbabilityMeasure (spikeSlabPosterior q σ X y) where
  measure_univ := by
    have hpos := (unnorm_spikeSlabPosterior_univ_pos hq σ X y).ne'
    have hle := unnorm_spikeSlabPosterior_univ_le_one hq σ X y
    have htop : ((spikeSlabPrior q).withDensity (gaussianLinRegUnnormLik σ X y)) Set.univ ≠ ⊤ :=
      (lt_of_le_of_lt hle ENNReal.one_lt_top).ne
    rw [spikeSlabPosterior_apply, ENNReal.inv_mul_cancel hpos htop]

/-- Measurability of `y ↦ spikeSlabPosterior q σ X y A` for any measurable set `A`. -/
theorem measurable_spikeSlabPosterior_apply (q : ι → ℝ) (σ : ℝ) (X : Matrix κ ι ℝ)
    {A : Set (ι → ℝ)} (hA : MeasurableSet A) :
    Measurable (fun y : κ → ℝ ↦ spikeSlabPosterior q σ X y A) := by
  have huniv : Measurable (fun y : κ → ℝ ↦
      ((spikeSlabPrior q).withDensity (gaussianLinRegUnnormLik σ X y)) Set.univ) := by
    simp_rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact (measurable_uncurry_gaussianLinRegUnnormLik σ X).lintegral_prod_right'
  have hset : Measurable (fun y : κ → ℝ ↦
      ((spikeSlabPrior q).withDensity (gaussianLinRegUnnormLik σ X y)) A) := by
    have hind : Measurable (fun p : (κ → ℝ) × (ι → ℝ) ↦
        A.indicator (gaussianLinRegUnnormLik σ X p.1) p.2) := by
      have hset' : MeasurableSet {p : (κ → ℝ) × (ι → ℝ) | p.2 ∈ A} := hA.preimage measurable_snd
      refine Measurable.ite hset'
        (measurable_uncurry_gaussianLinRegUnnormLik σ X) measurable_const
    have hlin : Measurable (fun y : κ → ℝ ↦
        ∫⁻ θ : ι → ℝ, A.indicator (gaussianLinRegUnnormLik σ X y) θ ∂spikeSlabPrior q) :=
      hind.lintegral_prod_right'
    simpa only [withDensity_apply _ hA, ← lintegral_indicator hA] using hlin
  simp_rw [spikeSlabPosterior_apply]
  exact huniv.inv.mul hset

section BayesDisintegration

variable [DecidableEq κ]

private lemma inv_smul_one_eq {σ : ℝ} (hσ : 0 < σ) :
    (σ ^ 2 • (1 : Matrix κ κ ℝ))⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix κ κ ℝ) := by
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hσ2, one_smul]

private lemma gaussian_noise_withDensity {σ : ℝ} (hσ : 0 < σ) :
    let R : Matrix κ κ ℝ := σ ^ 2 • (1 : Matrix κ κ ℝ)
    let c : ℝ := (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * R.det ^ (-(1 : ℝ) / 2)
    0 < c ∧ multivariateGaussian (0 : EuclideanSpace ℝ κ) R =
      volume.withDensity (fun w : EuclideanSpace ℝ κ ↦
        ENNReal.ofReal c * ENNReal.ofReal
          (Real.exp (-(1 / (2 * σ ^ 2)) * ∑ r : κ, (w.ofLp r) ^ 2))) := by
  intro R c
  have hR : R.PosDef := Matrix.PosDef.one.smul (sq_pos_of_pos hσ)
  have hdet : 0 < R.det := hR.det_pos
  have hc : 0 < c := by dsimp only [c]; positivity
  refine ⟨hc, ?_⟩
  rw [multivariateGaussian_eq_withDensity hR 0]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [multivariateGaussianPDF_def]
  dsimp only
  rw [multivariateGaussianPDFReal_def]
  dsimp only
  have hquad : -⟪w - 0, R⁻¹.toEuclideanLin (w - 0)⟫ / 2 =
      -(1 / (2 * σ ^ 2)) * ∑ r : κ, (w.ofLp r) ^ 2 := by
    rw [sub_zero, show R⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix κ κ ℝ) from inv_smul_one_eq hσ,
      map_smul, LinearMap.smul_apply]
    have h1 : (1 : Matrix κ κ ℝ).toEuclideanLin w = w := by
      ext r; simp
    rw [h1, inner_smul_right, real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
    ring
  rw [hquad, ← ENNReal.ofReal_mul hc.le]

/-- **Exact Bayesian disintegration (`ℝ≥0∞` form)**: under the generative spike-and-slab linear
regression model `θ* ~ spikeSlabPrior q`, `ξ ~ N(0, σ² I)` independent, `y = X *ᵥ θ* + ξ`,
the joint event `{θ* ∈ A, y ∈ B}` equals `∫⁻ y in B, spikeSlabPosterior q σ X y A ∂P_y`. -/
theorem spikeSlabPosterior_lintegral_isBayesPosterior
    {q : ι → ℝ} (hq : ∀ i, q i ∈ Set.Icc 0 1) {σ : ℝ} (hσ : 0 < σ)
    (X : Matrix κ ι ℝ) {A : Set (ι → ℝ)} (hA : MeasurableSet A)
    {B : Set (κ → ℝ)} (hB : MeasurableSet B) :
    ((spikeSlabPrior q).prod
        (multivariateGaussian (0 : EuclideanSpace ℝ κ) (σ ^ 2 • (1 : Matrix κ κ ℝ))))
        {p | p.1 ∈ A ∧ (X *ᵥ p.1 + p.2.ofLp) ∈ B} =
      ∫⁻ y in B, spikeSlabPosterior q σ X y A
        ∂(((spikeSlabPrior q).prod
          (multivariateGaussian (0 : EuclideanSpace ℝ κ) (σ ^ 2 • (1 : Matrix κ κ ℝ)))).map
            (fun p ↦ X *ᵥ p.1 + p.2.ofLp)) := by
  let π₀ : Measure (ι → ℝ) := spikeSlabPrior q
  let R : Matrix κ κ ℝ := σ ^ 2 • (1 : Matrix κ κ ℝ)
  let ν : Measure (EuclideanSpace ℝ κ) := multivariateGaussian 0 R
  let c : ℝ := (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * R.det ^ (-(1 : ℝ) / 2)
  let obs : (ι → ℝ) × EuclideanSpace ℝ κ → (κ → ℝ) := fun p ↦ X *ᵥ p.1 + p.2.ofLp
  let Z : (κ → ℝ) → ℝ≥0∞ := fun y ↦ (π₀.withDensity (gaussianLinRegUnnormLik σ X y)) Set.univ
  have hobs : Measurable obs := by
    refine measurable_pi_iff.mpr fun r ↦ ?_
    refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).add
      (((PiLp.continuous_apply 2 (fun _ : κ ↦ ℝ) r).measurable).comp measurable_snd)
    exact measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)
  have h_wd := gaussian_noise_withDensity (κ := κ) hσ
  have hc_pos : 0 < c := h_wd.1
  have hν_wd : ν = volume.withDensity (fun w : EuclideanSpace ℝ κ ↦
      ENNReal.ofReal c * ENNReal.ofReal
        (Real.exp (-(1 / (2 * σ ^ 2)) * ∑ r : κ, (w.ofLp r) ^ 2))) := h_wd.2
  have : IsProbabilityMeasure π₀ := isProbabilityMeasure_spikeSlabPrior hq
  have hslice (θ : ι → ℝ) {S : Set (κ → ℝ)} (hS : MeasurableSet S) :
      ν {w : EuclideanSpace ℝ κ | (X *ᵥ θ + w.ofLp) ∈ S} =
        ∫⁻ y in S, ENNReal.ofReal c * gaussianLinRegUnnormLik σ X y θ
          ∂(volume : Measure (κ → ℝ)) := by
    let T : Set (EuclideanSpace ℝ κ) := {w | (X *ᵥ θ + w.ofLp) ∈ S}
    have hT_meas : MeasurableSet T := by
      refine hS.preimage (measurable_pi_iff.mpr fun r ↦ ?_)
      exact measurable_const.add ((PiLp.continuous_apply 2 (fun _ : κ ↦ ℝ) r).measurable)
    rw [hν_wd, withDensity_apply _ hT_meas, ← lintegral_indicator hT_meas]
    let g : EuclideanSpace ℝ κ → ℝ≥0∞ := ({z : EuclideanSpace ℝ κ | z.ofLp ∈ S}).indicator
      (fun z ↦ ENNReal.ofReal c * gaussianLinRegUnnormLik σ X z.ofLp θ)
    have hshift := lintegral_add_left_eq_self (μ := (volume : Measure (EuclideanSpace ℝ κ)))
      g (WithLp.toLp 2 (X *ᵥ θ))
    have heq_fn : (fun w : EuclideanSpace ℝ κ ↦ g (WithLp.toLp 2 (X *ᵥ θ) + w)) =
        T.indicator (fun w ↦ ENNReal.ofReal c * ENNReal.ofReal
          (Real.exp (-(1 / (2 * σ ^ 2)) * ∑ r : κ, (w.ofLp r) ^ 2))) := by
      funext w
      have hsum : (WithLp.toLp 2 (X *ᵥ θ) + w).ofLp = X *ᵥ θ + w.ofLp := rfl
      by_cases hw : w ∈ T
      · have hz : WithLp.toLp 2 (X *ᵥ θ) + w ∈ {z : EuclideanSpace ℝ κ | z.ofLp ∈ S} := by
          simpa [T, hsum] using hw
        simp only [g, Set.indicator_of_mem hz, Set.indicator_of_mem hw, hsum,
          gaussianLinRegUnnormLik_apply, Pi.add_apply, add_sub_cancel_left]
      · have hz : WithLp.toLp 2 (X *ᵥ θ) + w ∉ {z : EuclideanSpace ℝ κ | z.ofLp ∈ S} := by
          simpa [T, hsum] using hw
        simp only [g, Set.indicator_of_notMem hz, Set.indicator_of_notMem hw]
    rw [← heq_fn, hshift]
    have hvol : (volume : Measure (EuclideanSpace ℝ κ)) =
        (volume : Measure (κ → ℝ)).map (WithLp.toLp 2) :=
      (PiLp.volume_preserving_toLp κ).map_eq.symm
    have hS_euclid : MeasurableSet {z : EuclideanSpace ℝ κ | z.ofLp ∈ S} :=
      hS.preimage (by fun_prop)
    have hg_meas : Measurable g :=
      (measurable_const.mul ((measurable_uncurry_gaussianLinRegUnnormLik σ X).comp
        ((PiLp.continuous_ofLp 2 (fun _ : κ ↦ ℝ)).measurable.prodMk measurable_const))).indicator
        hS_euclid
    rw [hvol, lintegral_map hg_meas (by fun_prop), ← lintegral_indicator hS]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ S <;> simp [g, hy]
  have hjoint_eval {U : Set (ι → ℝ)} (hU : MeasurableSet U) {S : Set (κ → ℝ)}
      (hS : MeasurableSet S) :
      (π₀.prod ν) {p | p.1 ∈ U ∧ obs p ∈ S} =
        ∫⁻ y in S, ENNReal.ofReal c *
          (∫⁻ θ in U, gaussianLinRegUnnormLik σ X y θ ∂π₀) ∂(volume : Measure (κ → ℝ)) := by
    have hset : MeasurableSet {p : (ι → ℝ) × EuclideanSpace ℝ κ | p.1 ∈ U ∧ obs p ∈ S} :=
      (hU.preimage measurable_fst).inter (hS.preimage hobs)
    rw [Measure.prod_apply hset]
    have hfib : (fun θ : ι → ℝ ↦ ν (Prod.mk θ ⁻¹' {p | p.1 ∈ U ∧ obs p ∈ S})) =
        U.indicator (fun θ ↦ ∫⁻ y in S, ENNReal.ofReal c * gaussianLinRegUnnormLik σ X y θ
          ∂(volume : Measure (κ → ℝ))) := by
      funext θ
      by_cases hθ : θ ∈ U
      · simp only [Set.indicator_of_mem hθ]
        rw [show Prod.mk θ ⁻¹' {p | p.1 ∈ U ∧ obs p ∈ S} =
          {w : EuclideanSpace ℝ κ | (X *ᵥ θ + w.ofLp) ∈ S} by ext w; simp [obs, hθ], hslice θ hS]
      · simp only [Set.indicator_of_notMem hθ]
        rw [show Prod.mk θ ⁻¹' {p | p.1 ∈ U ∧ obs p ∈ S} = ∅ by ext w; simp [hθ], measure_empty]
    rw [hfib, lintegral_indicator hU]
    have hswap := lintegral_lintegral_swap (μ := π₀.restrict U)
      (ν := (volume : Measure (κ → ℝ)).restrict S)
      (f := fun θ y ↦ ENNReal.ofReal c * gaussianLinRegUnnormLik σ X y θ)
      ((measurable_const.mul ((measurable_uncurry_gaussianLinRegUnnormLik σ X).comp
        (measurable_snd.prodMk measurable_fst))).aemeasurable)
    rw [hswap]
    refine lintegral_congr fun y ↦ ?_
    rw [lintegral_const_mul _ (measurable_gaussianLinRegUnnormLik σ X y)]
  have hZ_meas : Measurable (fun y : κ → ℝ ↦ ENNReal.ofReal c * Z y) := by
    refine measurable_const.mul ?_
    simp_rw [Z, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact (measurable_uncurry_gaussianLinRegUnnormLik σ X).lintegral_prod_right'
  have hPy : (π₀.prod ν).map obs =
      (volume : Measure (κ → ℝ)).withDensity (fun y ↦ ENNReal.ofReal c * Z y) := by
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.map_apply hobs hS, show obs ⁻¹' S =
      {p : (ι → ℝ) × EuclideanSpace ℝ κ | p.1 ∈ Set.univ ∧ obs p ∈ S} by ext p; simp,
      hjoint_eval MeasurableSet.univ hS, withDensity_apply _ hS]
    refine setLIntegral_congr_fun hS fun y _ ↦ ?_
    dsimp only [Z]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  rw [hjoint_eval hA hB, hPy]
  have hpost_meas : Measurable (fun y : κ → ℝ ↦ spikeSlabPosterior q σ X y A) :=
    measurable_spikeSlabPosterior_apply q σ X hA
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hZ_meas hpost_meas hB]
  refine setLIntegral_congr_fun hB fun y _ ↦ ?_
  have hZ_pos : Z y ≠ 0 := (unnorm_spikeSlabPosterior_univ_pos hq σ X y).ne'
  have hZ_top : Z y ≠ ⊤ :=
    (lt_of_le_of_lt (unnorm_spikeSlabPosterior_univ_le_one hq σ X y) ENNReal.one_lt_top).ne
  dsimp only [Pi.mul_apply]
  rw [spikeSlabPosterior_apply, withDensity_apply _ hA]
  change ENNReal.ofReal c * ∫⁻ θ in A, gaussianLinRegUnnormLik σ X y θ ∂π₀ =
    (ENNReal.ofReal c * Z y) * ((Z y)⁻¹ * ∫⁻ θ in A, gaussianLinRegUnnormLik σ X y θ ∂π₀)
  symm
  rw [mul_assoc, ← mul_assoc (Z y) (Z y)⁻¹, ENNReal.mul_inv_cancel hZ_pos hZ_top, one_mul]

/-- **Exact Bayesian disintegration (`ℝ`-valued `Measure.real` form)**: under the generative
spike-and-slab linear regression model `θ* ~ spikeSlabPrior q`, `ξ ~ N(0, σ² I)` independent,
`y = X *ᵥ θ* + ξ`, for all measurable `A` and `B`, `P_joint.real {p | p.1 ∈ A ∧ obs p ∈ B}`
equals `∫ y in B, (spikeSlabPosterior q σ X y).real A ∂P_y` with `obs p = X *ᵥ p.1 + p.2.ofLp`. -/
theorem spikeSlabPosterior_isBayesPosterior
    {q : ι → ℝ} (hq : ∀ i, q i ∈ Set.Icc 0 1) {σ : ℝ} (hσ : 0 < σ)
    (X : Matrix κ ι ℝ) {A : Set (ι → ℝ)} (hA : MeasurableSet A)
    {B : Set (κ → ℝ)} (hB : MeasurableSet B) :
    ((spikeSlabPrior q).prod
        (multivariateGaussian (0 : EuclideanSpace ℝ κ) (σ ^ 2 • (1 : Matrix κ κ ℝ)))).real
        {p | p.1 ∈ A ∧ (X *ᵥ p.1 + p.2.ofLp) ∈ B} =
      ∫ y in B, (spikeSlabPosterior q σ X y).real A
        ∂(((spikeSlabPrior q).prod
          (multivariateGaussian (0 : EuclideanSpace ℝ κ) (σ ^ 2 • (1 : Matrix κ κ ℝ)))).map
            (fun p ↦ X *ᵥ p.1 + p.2.ofLp)) := by
  let P_joint : Measure ((ι → ℝ) × EuclideanSpace ℝ κ) :=
    (spikeSlabPrior q).prod
      (multivariateGaussian (0 : EuclideanSpace ℝ κ) (σ ^ 2 • (1 : Matrix κ κ ℝ)))
  let obs : (ι → ℝ) × EuclideanSpace ℝ κ → (κ → ℝ) := fun p ↦ X *ᵥ p.1 + p.2.ofLp
  let P_y : Measure (κ → ℝ) := P_joint.map obs
  have : IsProbabilityMeasure (spikeSlabPrior q) := isProbabilityMeasure_spikeSlabPrior hq
  have : IsProbabilityMeasure P_joint := inferInstance
  have hobs : Measurable obs := by
    refine measurable_pi_iff.mpr fun r ↦ ?_
    refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).add
      (((PiLp.continuous_apply 2 (fun _ : κ ↦ ℝ) r).measurable).comp measurable_snd)
    exact measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)
  have : IsProbabilityMeasure P_y :=
    (Measure.isProbabilityMeasure_map_iff hobs.aemeasurable).mpr inferInstance
  have hlin := spikeSlabPosterior_lintegral_isBayesPosterior hq hσ X hA hB
  have hlhs_top : P_joint {p | p.1 ∈ A ∧ (X *ᵥ p.1 + p.2.ofLp) ∈ B} ≠ ⊤ := measure_ne_top _ _
  have hrhs_eq :
      ENNReal.ofReal (∫ y in B, (spikeSlabPosterior q σ X y).real A ∂P_y) =
        ∫⁻ y in B, spikeSlabPosterior q σ X y A ∂P_y := by
    have hint : IntegrableOn (fun y ↦ (spikeSlabPosterior q σ X y).real A) B P_y := by
      refine Integrable.integrableOn ?_
      refine (integrable_const (1 : ℝ)).mono'
        ((measurable_spikeSlabPosterior_apply q σ X hA).ennreal_toReal.aestronglyMeasurable) ?_
      filter_upwards with y
      have : IsProbabilityMeasure (spikeSlabPosterior q σ X y) :=
        isProbabilityMeasure_spikeSlabPosterior hq σ X y
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    have h_eq : ∫⁻ y in B, spikeSlabPosterior q σ X y A ∂P_y =
        ∫⁻ y in B, ENNReal.ofReal ((spikeSlabPosterior q σ X y).real A) ∂P_y := by
      refine setLIntegral_congr_fun hB fun y _ ↦ ?_
      have : IsProbabilityMeasure (spikeSlabPosterior q σ X y) :=
        isProbabilityMeasure_spikeSlabPosterior hq σ X y
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [h_eq, ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)]
  have heq : ENNReal.ofReal (P_joint.real {p | p.1 ∈ A ∧ (X *ᵥ p.1 + p.2.ofLp) ∈ B}) =
      ENNReal.ofReal (∫ y in B, (spikeSlabPosterior q σ X y).real A ∂P_y) := by
    rw [Measure.real, ENNReal.ofReal_toReal hlhs_top, hlin, hrhs_eq]
  have hrhs_nn : 0 ≤ ∫ y in B, (spikeSlabPosterior q σ X y).real A ∂P_y :=
    setIntegral_nonneg hB fun _ _ ↦ measureReal_nonneg
  exact (ENNReal.ofReal_eq_ofReal_iff measureReal_nonneg hrhs_nn).mp heq

end BayesDisintegration

end LikelihoodAndPosterior

/-! ### 3. Closed-Form Support Posterior and Conditional Gaussian Mixture -/

section ClosedFormPosterior

section SubmatrixPrecisionAndInfo

variable {ι κ : Type*} [Fintype κ]

/-- Active-support precision submatrix
`A_S = (σ ^ 2)⁻¹ • (Xᵀ * X)_{S, S} + 1 : Matrix S S ℝ`. -/
def sasPostPrecisionSub [DecidableEq ι] (σ : ℝ) (X : Matrix κ ι ℝ) (S : Finset ι) :
    Matrix S S ℝ :=
  (σ ^ 2)⁻¹ • ((Xᵀ * X).submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1)) + 1

/-- Definitional unfolding of `ProbabilityTheory.sasPostPrecisionSub`. -/
theorem sasPostPrecisionSub_def [DecidableEq ι] (σ : ℝ) (X : Matrix κ ι ℝ) (S : Finset ι) :
    sasPostPrecisionSub σ X S =
      (σ ^ 2)⁻¹ • ((Xᵀ * X).submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1)) + 1 := by rfl

/-- Entrywise evaluation of `ProbabilityTheory.sasPostPrecisionSub`. -/
@[simp]
theorem sasPostPrecisionSub_apply [DecidableEq ι] (σ : ℝ) (X : Matrix κ ι ℝ) (S : Finset ι)
    (i j : S) :
    sasPostPrecisionSub σ X S i j =
      ((σ ^ 2)⁻¹ • ((Xᵀ * X).submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1)) + 1) i j := by rfl

private def activeDesign (X : Matrix κ ι ℝ) (S : Finset ι) : Matrix κ S ℝ :=
  X.submatrix id (fun j : S ↦ j.1)

private lemma transpose_activeDesign_mul_activeDesign (X : Matrix κ ι ℝ) (S : Finset ι) :
    (activeDesign X S)ᵀ * activeDesign X S =
      (Xᵀ * X).submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1) := by
  ext i j
  simp [activeDesign, Matrix.mul_apply]

/-- `sasPostPrecisionSub σ X S` is always positive definite (for every `σ : ℝ`, in particular
`σ ≠ 0`). -/
theorem posDef_sasPostPrecisionSub [DecidableEq ι] (σ : ℝ) (X : Matrix κ ι ℝ) (S : Finset ι) :
    (sasPostPrecisionSub σ X S).PosDef := by
  rw [sasPostPrecisionSub_def, ← transpose_activeDesign_mul_activeDesign]
  have hgram : ((activeDesign X S)ᵀ * activeDesign X S).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  exact (Matrix.PosDef.one).posSemidef_add (hgram.smul (by positivity))

/-- Determinant lower bound `1 ≤ (sasPostPrecisionSub σ X S).det`. -/
theorem one_le_det_sasPostPrecisionSub [DecidableEq ι] (σ : ℝ) (X : Matrix κ ι ℝ)
    (S : Finset ι) : 1 ≤ (sasPostPrecisionSub σ X S).det := by
  rw [sasPostPrecisionSub_def, ← transpose_activeDesign_mul_activeDesign, add_comm]
  have hgram : ((activeDesign X S)ᵀ * activeDesign X S).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  exact (hgram.smul (by positivity)).one_le_det_one_add

/-- Active-support information vector `b_S = fun i : S ↦ (σ ^ 2)⁻¹ * (Xᵀ *ᵥ y) i.1`. -/
def sasPostInfoSub (σ : ℝ) (X : Matrix κ ι ℝ) (y : κ → ℝ) (S : Finset ι) : S → ℝ :=
  fun i ↦ (σ ^ 2)⁻¹ * (Xᵀ *ᵥ y) i.1

/-- Definitional unfolding of `ProbabilityTheory.sasPostInfoSub`. -/
theorem sasPostInfoSub_def (σ : ℝ) (X : Matrix κ ι ℝ) (y : κ → ℝ) (S : Finset ι) :
    sasPostInfoSub σ X y S = fun i ↦ (σ ^ 2)⁻¹ * (Xᵀ *ᵥ y) i.1 := by rfl

/-- Coordinatewise evaluation of `ProbabilityTheory.sasPostInfoSub`. -/
@[simp]
theorem sasPostInfoSub_apply (σ : ℝ) (X : Matrix κ ι ℝ) (y : κ → ℝ) (S : Finset ι) (i : S) :
    sasPostInfoSub σ X y S i = (σ ^ 2)⁻¹ * (Xᵀ *ᵥ y) i.1 := by rfl

/-- Isotropic Woodbury inverse identity on the active support `S`: when `σ ≠ 0`,
`(X_S * X_Sᵀ + σ ^ 2 • 1)⁻¹ = (σ ^ 2)⁻¹ • 1 - (σ ^ 4)⁻¹ • (X_S * A_S⁻¹ * X_Sᵀ)`. -/
theorem woodbury_submatrix_isotropic_inv [DecidableEq ι] [DecidableEq κ] {σ : ℝ} (hσ : σ ≠ 0)
    (X : Matrix κ ι ℝ) (S : Finset ι) :
    let X_S : Matrix κ S ℝ := X.submatrix id (fun j : S ↦ j.1)
    (X_S * X_Sᵀ + σ ^ 2 • (1 : Matrix κ κ ℝ))⁻¹ =
      (σ ^ 2)⁻¹ • (1 : Matrix κ κ ℝ) -
        (σ ^ 4)⁻¹ • (X_S * (sasPostPrecisionSub σ X S)⁻¹ * X_Sᵀ) := by
  intro X_S
  have hA : (sasPostPrecisionSub σ X S).PosDef := posDef_sasPostPrecisionSub σ X S
  have hAinv : sasPostPrecisionSub σ X S * (sasPostPrecisionSub σ X S)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hA.isUnit)
  have hgram : X_Sᵀ * X_S = (Xᵀ * X).submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1) :=
    transpose_activeDesign_mul_activeDesign X S
  have hAeq : (σ ^ 2)⁻¹ • (X_Sᵀ * X_S) + 1 = sasPostPrecisionSub σ X S := by
    rw [hgram, sasPostPrecisionSub_def]
  refine Matrix.inv_eq_right_inv ?_
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hA_smul : σ ^ 2 • sasPostPrecisionSub σ X S = X_Sᵀ * X_S + σ ^ 2 • (1 : Matrix S S ℝ) := by
    rw [← hAeq, smul_add, smul_smul, mul_inv_cancel₀ hσ2, one_smul]
  have hprod : (X_S * X_Sᵀ + σ ^ 2 • (1 : Matrix κ κ ℝ)) *
      (X_S * (sasPostPrecisionSub σ X S)⁻¹ * X_Sᵀ) = σ ^ 2 • (X_S * X_Sᵀ) := by
    calc
      (X_S * X_Sᵀ + σ ^ 2 • (1 : Matrix κ κ ℝ)) * (X_S * (sasPostPrecisionSub σ X S)⁻¹ * X_Sᵀ)
        = (X_S * (X_Sᵀ * X_S + σ ^ 2 • (1 : Matrix S S ℝ))) *
            ((sasPostPrecisionSub σ X S)⁻¹ * X_Sᵀ) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = (X_S * (σ ^ 2 • sasPostPrecisionSub σ X S)) *
            ((sasPostPrecisionSub σ X S)⁻¹ * X_Sᵀ) := by rw [← hA_smul]
      _ = σ ^ 2 • (X_S * (sasPostPrecisionSub σ X S * (sasPostPrecisionSub σ X S)⁻¹) * X_Sᵀ) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = σ ^ 2 • (X_S * X_Sᵀ) := by rw [hAinv, Matrix.mul_one]
  have h1 : (X_S * X_Sᵀ + σ ^ 2 • (1 : Matrix κ κ ℝ)) * ((σ ^ 2)⁻¹ • (1 : Matrix κ κ ℝ)) =
      (σ ^ 2)⁻¹ • (X_S * X_Sᵀ) + (σ ^ 2 * (σ ^ 2)⁻¹) • (1 : Matrix κ κ ℝ) := by
    rw [Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul,
      smul_smul]
  have h2 : (X_S * X_Sᵀ + σ ^ 2 • (1 : Matrix κ κ ℝ)) *
      ((σ ^ 4)⁻¹ • (X_S * (sasPostPrecisionSub σ X S)⁻¹ * X_Sᵀ)) =
      (σ ^ 4)⁻¹ • (σ ^ 2 • (X_S * X_Sᵀ)) := by
    rw [Matrix.mul_smul, hprod]
  calc
    (X_S * X_Sᵀ + σ ^ 2 • (1 : Matrix κ κ ℝ)) *
        ((σ ^ 2)⁻¹ • (1 : Matrix κ κ ℝ) -
          (σ ^ 4)⁻¹ • (X_S * (sasPostPrecisionSub σ X S)⁻¹ * X_Sᵀ))
      = (σ ^ 2)⁻¹ • (X_S * X_Sᵀ) + (σ ^ 2 * (σ ^ 2)⁻¹) • (1 : Matrix κ κ ℝ) -
          (σ ^ 4)⁻¹ • (σ ^ 2 • (X_S * X_Sᵀ)) := by rw [Matrix.mul_sub, h1, h2]
    _ = 1 := by
          have hc : (σ ^ 4)⁻¹ * σ ^ 2 = (σ ^ 2)⁻¹ := by field_simp [hσ]
          rw [smul_smul, hc, mul_inv_cancel₀ hσ2, one_smul, add_sub_cancel_left]

end SubmatrixPrecisionAndInfo

section SupportWeights

variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]

/-- Unnormalized posterior support weight `sasSupportUnnormWeight q σ X y S`. -/
def sasSupportUnnormWeight (q : ι → ℝ) (σ : ℝ) (X : Matrix κ ι ℝ) (y : κ → ℝ)
    (S : Finset ι) : ℝ :=
  (∏ i ∈ S, q i / (1 - q i)) *
    Real.exp ((1 / 2 : ℝ) *
      (sasPostInfoSub σ X y S ⬝ᵥ ((sasPostPrecisionSub σ X S)⁻¹ *ᵥ sasPostInfoSub σ X y S))) /
    Real.sqrt (sasPostPrecisionSub σ X S).det

/-- Definitional unfolding of `ProbabilityTheory.sasSupportUnnormWeight`. -/
theorem sasSupportUnnormWeight_def (q : ι → ℝ) (σ : ℝ) (X : Matrix κ ι ℝ) (y : κ → ℝ) :
    sasSupportUnnormWeight q σ X y = fun S ↦
      (∏ i ∈ S, q i / (1 - q i)) *
        Real.exp ((1 / 2 : ℝ) *
          (sasPostInfoSub σ X y S ⬝ᵥ ((sasPostPrecisionSub σ X S)⁻¹ *ᵥ sasPostInfoSub σ X y S))) /
        Real.sqrt (sasPostPrecisionSub σ X S).det := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.sasSupportUnnormWeight`. -/
@[simp]
theorem sasSupportUnnormWeight_apply (q : ι → ℝ) (σ : ℝ) (X : Matrix κ ι ℝ) (y : κ → ℝ)
    (S : Finset ι) :
    sasSupportUnnormWeight q σ X y S =
      (∏ i ∈ S, q i / (1 - q i)) *
        Real.exp ((1 / 2 : ℝ) *
          (sasPostInfoSub σ X y S ⬝ᵥ ((sasPostPrecisionSub σ X S)⁻¹ *ᵥ sasPostInfoSub σ X y S))) /
        Real.sqrt (sasPostPrecisionSub σ X S).det := by rfl

/-- Strict positivity of `sasSupportUnnormWeight q σ X y S` when `∀ i, q i ∈ (0, 1)`. -/
theorem sasSupportUnnormWeight_pos {q : ι → ℝ} (hq : ∀ i, q i ∈ Set.Ioo 0 1)
    (σ : ℝ) (X : Matrix κ ι ℝ) (y : κ → ℝ) (S : Finset ι) :
    0 < sasSupportUnnormWeight q σ X y S := by
  rw [sasSupportUnnormWeight_apply]
  have hprod : 0 < ∏ i ∈ S, q i / (1 - q i) :=
    Finset.prod_pos fun i _ ↦ div_pos (hq i).1 (sub_pos.mpr (hq i).2)
  have hdet : 0 < (sasPostPrecisionSub σ X S).det := (posDef_sasPostPrecisionSub σ X S).det_pos
  positivity

end SupportWeights

section SupportWeightsAndMixture

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Normalized posterior probability of support `S : Finset ι`. -/
def sasSupportPosterior (q : ι → ℝ) (σ : ℝ) (X : Matrix κ ι ℝ) (y : κ → ℝ)
    (S : Finset ι) : ℝ :=
  sasSupportUnnormWeight q σ X y S / ∑ T : Finset ι, sasSupportUnnormWeight q σ X y T

/-- Definitional unfolding of `ProbabilityTheory.sasSupportPosterior`. -/
theorem sasSupportPosterior_def (q : ι → ℝ) (σ : ℝ) (X : Matrix κ ι ℝ) (y : κ → ℝ) :
    sasSupportPosterior q σ X y = fun S ↦
      sasSupportUnnormWeight q σ X y S /
        ∑ T : Finset ι, sasSupportUnnormWeight q σ X y T := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.sasSupportPosterior`. -/
@[simp]
theorem sasSupportPosterior_apply (q : ι → ℝ) (σ : ℝ) (X : Matrix κ ι ℝ) (y : κ → ℝ)
    (S : Finset ι) :
    sasSupportPosterior q σ X y S =
      sasSupportUnnormWeight q σ X y S /
        ∑ T : Finset ι, sasSupportUnnormWeight q σ X y T := by rfl

/-- Strict positivity `0 < sasSupportPosterior q σ X y S` when `∀ i, q i ∈ (0, 1)`. -/
theorem sasSupportPosterior_pos {q : ι → ℝ} (hq : ∀ i, q i ∈ Set.Ioo 0 1)
    (σ : ℝ) (X : Matrix κ ι ℝ) (y : κ → ℝ) (S : Finset ι) :
    0 < sasSupportPosterior q σ X y S := by
  rw [sasSupportPosterior_apply]
  refine div_pos (sasSupportUnnormWeight_pos hq σ X y S) ?_
  exact Finset.sum_pos (fun T _ ↦ sasSupportUnnormWeight_pos hq σ X y T) Finset.univ_nonempty

/-- When `ι` is nonempty and `∀ i, q i ∈ (0, 1)`, every support has probability strictly `< 1`. -/
theorem sasSupportPosterior_lt_one [Nonempty ι] {q : ι → ℝ} (hq : ∀ i, q i ∈ Set.Ioo 0 1)
    (σ : ℝ) (X : Matrix κ ι ℝ) (y : κ → ℝ) (S : Finset ι) :
    sasSupportPosterior q σ X y S < 1 := by
  rw [sasSupportPosterior_apply]
  have hden : 0 < ∑ T : Finset ι, sasSupportUnnormWeight q σ X y T :=
    Finset.sum_pos (fun T _ ↦ sasSupportUnnormWeight_pos hq σ X y T) Finset.univ_nonempty
  refine (div_lt_one hden).mpr ?_
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let S' : Finset ι := if i₀ ∈ S then S.erase i₀ else insert i₀ S
  have hne : S' ≠ S := by
    by_cases hi : i₀ ∈ S
    · simp only [S', hi, ↓reduceIte]
      exact fun heq ↦ Finset.notMem_erase i₀ S (by rwa [heq])
    · simp only [S', hi, ↓reduceIte]
      exact fun heq ↦ hi (by rw [← heq]; exact Finset.mem_insert_self i₀ S)
  have hle : sasSupportUnnormWeight q σ X y S + sasSupportUnnormWeight q σ X y S' ≤
      ∑ T : Finset ι, sasSupportUnnormWeight q σ X y T := by
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({S, S'} : Finset _))
      fun T _ _ ↦ (sasSupportUnnormWeight_pos hq σ X y T).le
    simpa [Finset.sum_pair hne.symm] using hsum
  linarith [sasSupportUnnormWeight_pos hq σ X y S']

/-- The posterior support probabilities sum to `1` over all `S : Finset ι`. -/
theorem sum_sasSupportPosterior_eq_one {q : ι → ℝ} (hq : ∀ i, q i ∈ Set.Ioo 0 1)
    (σ : ℝ) (X : Matrix κ ι ℝ) (y : κ → ℝ) :
    ∑ S : Finset ι, sasSupportPosterior q σ X y S = 1 := by
  have hden : ∑ T : Finset ι, sasSupportUnnormWeight q σ X y T ≠ 0 :=
    (Finset.sum_pos (fun T _ ↦ sasSupportUnnormWeight_pos hq σ X y T) Finset.univ_nonempty).ne'
  simp_rw [sasSupportPosterior_apply, ← Finset.sum_div]
  exact div_self hden

private lemma withDensity_finset_sum {α β : Type*} [MeasurableSpace α]
    (T : Finset β) (μ : β → Measure α) (f : α → ℝ≥0∞) :
    (∑ b ∈ T, μ b).withDensity f = ∑ b ∈ T, (μ b).withDensity f := by
  classical
  induction T using Finset.induction with
  | empty => simp [withDensity_zero_left]
  | insert a t ha ih => simp [Finset.sum_insert ha, withDensity_add_measure, ih]

private lemma withDensity_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {g : α → β} (hg : Measurable g) {f : β → ℝ≥0∞} (hf : Measurable f) :
    (μ.map g).withDensity f = (μ.withDensity (f ∘ g)).map g := by
  refine Measure.ext fun s hs ↦ ?_
  rw [withDensity_apply _ hs, Measure.map_apply hg hs, withDensity_apply _ (hg hs),
    ← lintegral_indicator hs, lintegral_map (hf.indicator hs) hg, ← lintegral_indicator (hg hs)]
  refine lintegral_congr fun a ↦ ?_
  by_cases ha : g a ∈ s
  · simp [ha]
  · simp [ha]

private lemma spikeSlabPrior_withDensity_component {σ : ℝ} (hσ : 0 < σ)
    (X : Matrix κ ι ℝ) (y : κ → ℝ) (S : Finset ι) :
    ((multivariateGaussian (0 : EuclideanSpace ℝ S) (1 : Matrix S S ℝ)).map
        (fun u ↦ embedSupport S u.ofLp)).withDensity (gaussianLinRegUnnormLik σ X y) =
      ENNReal.ofReal
          (Real.exp (-2⁻¹ * ((σ ^ 2)⁻¹ * (y ⬝ᵥ y))) *
            Real.exp ((1 / 2 : ℝ) *
              (sasPostInfoSub σ X y S ⬝ᵥ
                ((sasPostPrecisionSub σ X S)⁻¹ *ᵥ sasPostInfoSub σ X y S))) /
            Real.sqrt (sasPostPrecisionSub σ X S).det) •
        ((multivariateGaussian
            (WithLp.toLp 2 ((sasPostPrecisionSub σ X S)⁻¹ *ᵥ sasPostInfoSub σ X y S))
            (sasPostPrecisionSub σ X S)⁻¹).map (fun u ↦ embedSupport S u.ofLp)) := by
  classical
  let g : EuclideanSpace ℝ S → (ι → ℝ) := fun u ↦ embedSupport S u.ofLp
  have hg : Measurable g := (measurable_embedSupport S).comp (by fun_prop)
  have hlik_meas : Measurable (gaussianLinRegUnnormLik σ X y) :=
    measurable_gaussianLinRegUnnormLik σ X y
  rw [withDensity_map_eq _ hg hlik_meas]
  let X_S : Matrix κ S ℝ := activeDesign X S
  let R : Matrix κ κ ℝ := σ ^ 2 • (1 : Matrix κ κ ℝ)
  have hΓ₀ : (1 : Matrix S S ℝ).PosDef := Matrix.PosDef.one
  have hR : R.PosDef := Matrix.PosDef.one.smul (sq_pos_of_pos hσ)
  let y_E : EuclideanSpace ℝ κ := WithLp.toLp 2 y
  have hRinv : R⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix κ κ ℝ) := inv_smul_one_eq hσ
  have hcomp_eq : (gaussianLinRegUnnormLik σ X y ∘ g) = fun u : EuclideanSpace ℝ S ↦
      ENNReal.ofReal (Real.exp (-2⁻¹ * ⟪y_E - X_S.toEuclideanLin u,
        R⁻¹.toEuclideanLin (y_E - X_S.toEuclideanLin u)⟫)) := by
    funext u
    simp only [Function.comp_apply, gaussianLinRegUnnormLik_apply]
    congr 2
    have hmul : ∀ r : κ, (X *ᵥ g u) r = (X_S.toEuclideanLin u).ofLp r := fun r ↦ by
      simp only [g, X_S, activeDesign, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.submatrix_apply, id_eq]
      have hsub : ∑ x : ι, X r x * embedSupport S u.ofLp x =
          ∑ x ∈ S, X r x * embedSupport S u.ofLp x := by
        refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_).symm
        rw [embedSupport_of_notMem S u.ofLp hi, mul_zero]
      rw [hsub, ← Finset.sum_coe_sort S fun x ↦ X r x * embedSupport S u.ofLp x]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [embedSupport_of_mem S u.ofLp i.2]
    have h1 : (1 : Matrix κ κ ℝ).toEuclideanLin (y_E - X_S.toEuclideanLin u) =
        y_E - X_S.toEuclideanLin u := by
      ext r; simp
    rw [hRinv, map_smul, LinearMap.smul_apply, h1, inner_smul_right, real_inner_self_eq_norm_sq,
      EuclideanSpace.real_norm_sq_eq]
    have hsum : ∑ r : κ, ((y_E - X_S.toEuclideanLin u).ofLp r) ^ 2 =
        ∑ r : κ, (y r - (X *ᵥ g u) r) ^ 2 := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [PiLp.sub_apply, hmul r]
    rw [hsum]
    ring
  rw [hcomp_eq, withDensity_multivariateGaussian_bayesLinear_eq_smul (0 : EuclideanSpace ℝ S)
    X_S hΓ₀ hR y_E, Measure.map_smul _ hg.aemeasurable]
  have hcov : bayesLinearPostCov (1 : Matrix S S ℝ) X_S R = (sasPostPrecisionSub σ X S)⁻¹ := by
    rw [bayesLinearPostCov_eq_inv_precision X_S hΓ₀ hR, inv_one, hRinv,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      transpose_activeDesign_mul_activeDesign, sasPostPrecisionSub_def, add_comm]
  have hmean : bayesLinearPostMeanEuclid (0 : EuclideanSpace ℝ S) (1 : Matrix S S ℝ) X_S R y_E =
      WithLp.toLp 2 ((sasPostPrecisionSub σ X S)⁻¹ *ᵥ sasPostInfoSub σ X y S) := by
    have hRinv_mul : R⁻¹.toEuclideanLin y_E = WithLp.toLp 2 ((σ ^ 2)⁻¹ • y) := by
      ext r
      simp [hRinv, y_E]
    have hXT_mul : X_Sᵀ.toEuclideanLin (WithLp.toLp 2 ((σ ^ 2)⁻¹ • y)) =
        WithLp.toLp 2 (sasPostInfoSub σ X y S) := by
      ext i
      simp [Matrix.toLpLin_apply, sasPostInfoSub_apply, X_S, activeDesign,
        Matrix.mulVec, dotProduct]
    rw [bayesLinearPostMeanEuclid_eq_toEuclideanLin_precision _ X_S hΓ₀ hR, hcov,
      map_zero, zero_add, hRinv_mul, hXT_mul]
    ext i
    simp [Matrix.toLpLin_apply]
  have hdet : (((bayesLinearPostCov (1 : Matrix S S ℝ) X_S R).det /
        (1 : Matrix S S ℝ).det) ^ ((1 : ℝ) / 2)) =
      1 / Real.sqrt (sasPostPrecisionSub σ X S).det := by
    have hA : (sasPostPrecisionSub σ X S).PosDef := posDef_sasPostPrecisionSub σ X S
    have hdet_pos : 0 < (sasPostPrecisionSub σ X S).det := hA.det_pos
    rw [hcov, Matrix.det_one, div_one, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      Real.inv_rpow hdet_pos.le, Real.sqrt_eq_rpow, ← one_div]
  have hquad : ⟪y_E - X_S.toEuclideanLin 0,
      (X_S * (1 : Matrix S S ℝ) * X_Sᵀ + R)⁻¹.toEuclideanLin (y_E - X_S.toEuclideanLin 0)⟫ =
      (σ ^ 2)⁻¹ * (y ⬝ᵥ y) -
        sasPostInfoSub σ X y S ⬝ᵥ ((sasPostPrecisionSub σ X S)⁻¹ *ᵥ sasPostInfoSub σ X y S) := by
    rw [map_zero, sub_zero, Matrix.mul_one]
    have hwb : (X_S * X_Sᵀ + R)⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix κ κ ℝ) -
        (σ ^ 4)⁻¹ • (X_S * (sasPostPrecisionSub σ X S)⁻¹ * X_Sᵀ) :=
      woodbury_submatrix_isotropic_inv hσ.ne' X S
    rw [hwb]
    have hsub : (((σ ^ 2)⁻¹ • (1 : Matrix κ κ ℝ) -
        (σ ^ 4)⁻¹ • (X_S * (sasPostPrecisionSub σ X S)⁻¹ * X_Sᵀ)).toEuclideanLin y_E).ofLp =
        (σ ^ 2)⁻¹ • y - (σ ^ 4)⁻¹ • ((X_S * (sasPostPrecisionSub σ X S)⁻¹ * X_Sᵀ) *ᵥ y) := by
      rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [PiLp.inner_apply]
    simp_rw [RCLike.inner_apply, conj_trivial]
    have hdot : ∑ r : κ, (((σ ^ 2)⁻¹ • (1 : Matrix κ κ ℝ) -
        (σ ^ 4)⁻¹ • (X_S * (sasPostPrecisionSub σ X S)⁻¹ * X_Sᵀ)).toEuclideanLin y_E) r *
          y_E r =
        y ⬝ᵥ ((σ ^ 2)⁻¹ • y -
          (σ ^ 4)⁻¹ • ((X_S * (sasPostPrecisionSub σ X S)⁻¹ * X_Sᵀ) *ᵥ y)) := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_comm, congr_fun hsub r]
    rw [hdot, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hxt : X_Sᵀ *ᵥ y = fun i : S ↦ (Xᵀ *ᵥ y) i.1 := by
      ext i; simp [X_S, activeDesign, Matrix.mulVec, dotProduct]
    have hvec : y ᵥ* X_S = X_Sᵀ *ᵥ y := by
      rw [← Matrix.vecMul_transpose X_Sᵀ y, Matrix.transpose_transpose]
    have hquad2 : y ⬝ᵥ ((X_S * (sasPostPrecisionSub σ X S)⁻¹ * X_Sᵀ) *ᵥ y) =
        (X_Sᵀ *ᵥ y) ⬝ᵥ ((sasPostPrecisionSub σ X S)⁻¹ *ᵥ (X_Sᵀ *ᵥ y)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, hvec]
    have hinfo : sasPostInfoSub σ X y S = (σ ^ 2)⁻¹ • (X_Sᵀ *ᵥ y) := by
      ext i; simp [sasPostInfoSub_apply, hxt]
    rw [hquad2, hinfo, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
    have hσ4 : (σ ^ 4)⁻¹ = (σ ^ 2)⁻¹ * (σ ^ 2)⁻¹ := by field_simp [hσ.ne']
    rw [hσ4]
    ring
  rw [hdet, hcov, hmean, hquad]
  congr 2
  rw [show -2⁻¹ * ((σ ^ 2)⁻¹ * (y ⬝ᵥ y) -
        sasPostInfoSub σ X y S ⬝ᵥ ((sasPostPrecisionSub σ X S)⁻¹ *ᵥ sasPostInfoSub σ X y S)) =
      -2⁻¹ * ((σ ^ 2)⁻¹ * (y ⬝ᵥ y)) + (1 / 2 : ℝ) *
        (sasPostInfoSub σ X y S ⬝ᵥ ((sasPostPrecisionSub σ X S)⁻¹ *ᵥ sasPostInfoSub σ X y S))
      by ring, Real.exp_add]
  ring

/-- **Closed-form spike-and-slab posterior mixture**: for `0 < σ` and `∀ i, q i ∈ (0, 1)`,
`spikeSlabPosterior q σ X y` equals the finite mixture over supports `S : Finset ι` of
supported Gaussian posteriors `N(A_S⁻¹ b_S, A_S⁻¹)` weighted by
`sasSupportPosterior q σ X y S`. -/
theorem spikeSlabPosterior_eq_sum_support {q : ι → ℝ} (hq : ∀ i, q i ∈ Set.Ioo 0 1)
    {σ : ℝ} (hσ : 0 < σ) (X : Matrix κ ι ℝ) (y : κ → ℝ) :
    spikeSlabPosterior q σ X y =
      ∑ S : Finset ι, ENNReal.ofReal (sasSupportPosterior q σ X y S) •
        ((multivariateGaussian
            (WithLp.toLp 2 ((sasPostPrecisionSub σ X S)⁻¹ *ᵥ sasPostInfoSub σ X y S))
            (sasPostPrecisionSub σ X S)⁻¹).map (fun u ↦ embedSupport S u.ofLp)) := by
  classical
  have hq_icc : ∀ i, q i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hq i).1.le, (hq i).2.le⟩
  let c_prior : ℝ := ∏ i : ι, (1 - q i)
  let c_lik : ℝ := Real.exp (-2⁻¹ * ((σ ^ 2)⁻¹ * (y ⬝ᵥ y)))
  let C : ℝ := c_prior * c_lik
  have hc_prior : 0 < c_prior := Finset.prod_pos fun i _ ↦ sub_pos.mpr (hq i).2
  have hc_lik : 0 < c_lik := Real.exp_pos _
  have hC : 0 < C := mul_pos hc_prior hc_lik
  have hprior_wt (S : Finset ι) :
      spikeSlabSupportPriorWeight q S = c_prior * ∏ i ∈ S, q i / (1 - q i) := by
    have hsplit : c_prior = (∏ i ∈ S, (1 - q i)) * ∏ i ∈ Sᶜ, (1 - q i) := by
      dsimp only [c_prior]
      rw [← Finset.prod_compl_mul_prod S (fun i ↦ 1 - q i), mul_comm]
    rw [spikeSlabSupportPriorWeight_apply, hsplit]
    have hprod_eq : (∏ i ∈ S, (1 - q i)) * (∏ i ∈ S, q i / (1 - q i)) = ∏ i ∈ S, q i := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi : 1 - q i ≠ 0 := (sub_pos.mpr (hq i).2).ne'
      field_simp [hi]
    calc
      (∏ i ∈ S, q i) * ∏ i ∈ Sᶜ, (1 - q i)
        = ((∏ i ∈ S, (1 - q i)) * ∏ i ∈ S, q i / (1 - q i)) * ∏ i ∈ Sᶜ, (1 - q i) := by
          rw [hprod_eq]
      _ = ((∏ i ∈ S, (1 - q i)) * ∏ i ∈ Sᶜ, (1 - q i)) * ∏ i ∈ S, q i / (1 - q i) := by ring
  let postS (S : Finset ι) : Measure (ι → ℝ) :=
    (multivariateGaussian
      (WithLp.toLp 2 ((sasPostPrecisionSub σ X S)⁻¹ *ᵥ sasPostInfoSub σ X y S))
      (sasPostPrecisionSub σ X S)⁻¹).map (fun u ↦ embedSupport S u.ofLp)
  have hunnorm : (spikeSlabPrior q).withDensity (gaussianLinRegUnnormLik σ X y) =
      ∑ S : Finset ι, ENNReal.ofReal (C * sasSupportUnnormWeight q σ X y S) • postS S := by
    rw [spikeSlabPrior_eq_sum_support hq_icc, withDensity_finset_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [withDensity_smul_measure, spikeSlabPrior_withDensity_component hσ X y S, smul_smul]
    congr 1
    have hwt_nn : 0 ≤ spikeSlabSupportPriorWeight q S :=
      spikeSlabSupportPriorWeight_nonneg hq_icc S
    rw [← ENNReal.ofReal_mul hwt_nn, hprior_wt S]
    congr 1
    dsimp only [C, c_lik]
    rw [sasSupportUnnormWeight_apply]
    ring
  have hpostS_prob (S : Finset ι) : postS S Set.univ = 1 := by
    have hg : Measurable (fun u : EuclideanSpace ℝ S ↦ embedSupport S u.ofLp) :=
      (measurable_embedSupport S).comp (by fun_prop)
    rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have huniv : ((spikeSlabPrior q).withDensity (gaussianLinRegUnnormLik σ X y)) Set.univ =
      ENNReal.ofReal (C * ∑ T : Finset ι, sasSupportUnnormWeight q σ X y T) := by
    rw [hunnorm, measure_finset_sum_apply]
    simp_rw [smul_apply, smul_eq_mul, hpostS_prob, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun S _ ↦
      mul_nonneg hC.le (sasSupportUnnormWeight_pos hq σ X y S).le, Finset.mul_sum]
  have hden_pos : 0 < ∑ T : Finset ι, sasSupportUnnormWeight q σ X y T :=
    Finset.sum_pos (fun T _ ↦ sasSupportUnnormWeight_pos hq σ X y T) Finset.univ_nonempty
  have htot_pos : 0 < C * ∑ T : Finset ι, sasSupportUnnormWeight q σ X y T :=
    mul_pos hC hden_pos
  rw [spikeSlabPosterior_def, huniv, hunnorm]
  refine Measure.ext fun s _ ↦ ?_
  rw [smul_apply, measure_finset_sum_apply, measure_finset_sum_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp only [smul_apply, smul_eq_mul]
  rw [← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_inv_of_pos htot_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr htot_pos.le)]
  congr 1
  rw [sasSupportPosterior_apply]
  field_simp [hC.ne', hden_pos.ne']

omit [DecidableEq ι] in
private lemma measurableSet_supportFilter (S : Finset ι) :
    MeasurableSet {θ : ι → ℝ | Finset.univ.filter (fun i ↦ θ i ≠ 0) = S} := by
  classical
  have heq : {θ : ι → ℝ | Finset.univ.filter (fun i ↦ θ i ≠ 0) = S} =
      (⋂ i ∈ S, {θ : ι → ℝ | θ i ≠ 0}) ∩ (⋂ i ∈ Sᶜ, {θ : ι → ℝ | θ i = 0}) := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_compl,
      Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ ⟨fun i hi ↦ (h i).mpr hi, fun i hi ↦ by_contra fun hne ↦ hi ((h i).mp hne)⟩,
      fun ⟨h1, h2⟩ i ↦ ⟨fun hne ↦ by_contra fun hi ↦ hne (h2 i hi), fun hi ↦ h1 i hi⟩⟩
  rw [heq]
  exact (MeasurableSet.biInter S.countable_toSet fun i _ ↦
    (measurableSet_singleton (0 : ℝ)).compl.preimage (measurable_pi_apply i)).inter
    (MeasurableSet.biInter Sᶜ.countable_toSet fun i _ ↦
      (measurableSet_singleton (0 : ℝ)).preimage (measurable_pi_apply i))

private lemma multivariateGaussian_eval_eq_zero_null {S' : Type*} [Fintype S'] [DecidableEq S']
    (m : EuclideanSpace ℝ S') {M : Matrix S' S' ℝ} (hM : M.PosDef) (j : S') :
    (multivariateGaussian m M) {u : EuclideanSpace ℝ S' | u.ofLp j = 0} = 0 := by
  have hmp := measurePreserving_eval_multivariateGaussian (μ := m) hM.posSemidef (i := j)
  have hdiag : (M j j).toNNReal ≠ 0 := by
    have hpos : 0 < M j j := hM.diag_pos
    exact (Real.toNNReal_pos.mpr hpos).ne'
  have : NullSingletonClass (gaussianReal (m j) (M j j).toNNReal) :=
    nullSingletonClass_gaussianReal hdiag
  have hmeas : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton 0
  have hpre : (fun x : EuclideanSpace ℝ S' ↦ x j) ⁻¹' {0} =
      {u : EuclideanSpace ℝ S' | u.ofLp j = 0} := rfl
  rw [← hpre, hmp.measure_preimage hmeas.nullMeasurableSet, measure_singleton]

private lemma map_embedSupport_multivariateGaussian_support_event (S' S : Finset ι)
    (m : EuclideanSpace ℝ S') {M : Matrix S' S' ℝ} (hM : M.PosDef) :
    ((multivariateGaussian m M).map (fun u ↦ embedSupport S' u.ofLp))
        {θ : ι → ℝ | Finset.univ.filter (fun i ↦ θ i ≠ 0) = S} =
      if S' = S then 1 else 0 := by
  have hg : Measurable (fun u : EuclideanSpace ℝ S' ↦ embedSupport S' u.ofLp) :=
    (measurable_embedSupport S').comp (by fun_prop)
  rw [Measure.map_apply hg (measurableSet_supportFilter S)]
  by_cases hSS : S' = S
  · subst hSS
    simp only [↓reduceIte]
    have hcompl_eq :
        ((fun u : EuclideanSpace ℝ S' ↦ embedSupport S' u.ofLp) ⁻¹'
          {θ : ι → ℝ | Finset.univ.filter (fun i ↦ θ i ≠ 0) = S'})ᶜ =
        ⋃ j : S', {u : EuclideanSpace ℝ S' | u.ofLp j = 0} := by
      ext u
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, Finset.ext_iff,
        Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iUnion, not_forall]
      constructor
      · rintro ⟨i, hi⟩
        have hi' : i ∈ S' := by
          by_contra hi_not
          exact hi (by simp [hi_not])
        refine ⟨⟨i, hi'⟩, ?_⟩
        by_contra hnz
        exact hi (by simp [hi', hnz])
      · rintro ⟨⟨i, hi⟩, hu⟩
        exact ⟨i, by simp [hi, hu]⟩
    have hnull : (multivariateGaussian m M)
        (((fun u : EuclideanSpace ℝ S' ↦ embedSupport S' u.ofLp) ⁻¹'
          {θ : ι → ℝ | Finset.univ.filter (fun i ↦ θ i ≠ 0) = S'})ᶜ) = 0 := by
      rw [hcompl_eq]
      exact measure_iUnion_null fun j ↦ multivariateGaussian_eval_eq_zero_null m hM j
    have hpre_meas : MeasurableSet
        ((fun u : EuclideanSpace ℝ S' ↦ embedSupport S' u.ofLp) ⁻¹'
          {θ : ι → ℝ | Finset.univ.filter (fun i ↦ θ i ≠ 0) = S'}) :=
      (measurableSet_supportFilter S').preimage hg
    exact (prob_compl_eq_zero_iff hpre_meas).mp hnull
  · simp only [hSS, ↓reduceIte]
    have hdiff : (∃ i ∈ S, i ∉ S') ∨ (∃ i ∈ S', i ∉ S) := by
      by_contra h
      push Not at h
      exact hSS (Finset.Subset.antisymm (fun i hi ↦ h.2 i hi) (fun i hi ↦ h.1 i hi))
    rcases hdiff with ⟨i, hiS, hiS'⟩ | ⟨i, hiS', hiS⟩
    · have hempty : (fun u : EuclideanSpace ℝ S' ↦ embedSupport S' u.ofLp) ⁻¹'
          {θ : ι → ℝ | Finset.univ.filter (fun i ↦ θ i ≠ 0) = S} = ∅ := by
        ext u
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        have hnz : embedSupport S' u.ofLp i ≠ 0 := by
          rw [← h] at hiS
          exact (Finset.mem_filter.mp hiS).2
        exact hnz (embedSupport_of_notMem S' u.ofLp hiS')
      rw [hempty, measure_empty]
    · have hsub : (fun u : EuclideanSpace ℝ S' ↦ embedSupport S' u.ofLp) ⁻¹'
          {θ : ι → ℝ | Finset.univ.filter (fun i ↦ θ i ≠ 0) = S} ⊆
          {u : EuclideanSpace ℝ S' | u.ofLp ⟨i, hiS'⟩ = 0} := by
        intro u hu
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hu ⊢
        by_contra hnz
        have hmem : i ∈ Finset.univ.filter (fun j ↦ embedSupport S' u.ofLp j ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rwa [embedSupport_of_mem S' u.ofLp hiS']⟩
        rw [hu] at hmem
        exact hiS hmem
      exact measure_mono_null hsub (multivariateGaussian_eval_eq_zero_null m hM ⟨i, hiS'⟩)

/-- **Closed-form posterior support probabilities**: for `0 < σ` and `∀ i, q i ∈ (0, 1)`, the
posterior probability of support event `{θ | Finset.univ.filter (fun i ↦ θ i ≠ 0) = S}` equals
`sasSupportPosterior q σ X y S`. -/
theorem spikeSlabPosterior_real_support_eq {q : ι → ℝ} (hq : ∀ i, q i ∈ Set.Ioo 0 1)
    {σ : ℝ} (hσ : 0 < σ) (X : Matrix κ ι ℝ) (y : κ → ℝ) (S : Finset ι) :
    (spikeSlabPosterior q σ X y).real {θ : ι → ℝ | Finset.univ.filter (fun i ↦ θ i ≠ 0) = S} =
      sasSupportPosterior q σ X y S := by
  rw [spikeSlabPosterior_eq_sum_support hq hσ X y, Measure.real, measure_finset_sum_apply]
  have hterm (S' : Finset ι) :
      (ENNReal.ofReal (sasSupportPosterior q σ X y S') •
        ((multivariateGaussian
            (WithLp.toLp 2 ((sasPostPrecisionSub σ X S')⁻¹ *ᵥ sasPostInfoSub σ X y S'))
            (sasPostPrecisionSub σ X S')⁻¹).map (fun u ↦ embedSupport S' u.ofLp)))
          {θ : ι → ℝ | Finset.univ.filter (fun i ↦ θ i ≠ 0) = S} =
        if S' = S then ENNReal.ofReal (sasSupportPosterior q σ X y S') else 0 := by
    rw [smul_apply, smul_eq_mul, map_embedSupport_multivariateGaussian_support_event S' S _
      (posDef_sasPostPrecisionSub σ X S').inv]
    split_ifs <;> simp
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ S (fun S' ↦ ENNReal.ofReal (sasSupportPosterior q σ X y S')),
    ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ S) h),
    ENNReal.toReal_ofReal (sasSupportPosterior_pos hq σ X y S).le]

private lemma restrict_spikeSlabPosterior_support_eq {q : ι → ℝ} (hq : ∀ i, q i ∈ Set.Ioo 0 1)
    {σ : ℝ} (hσ : 0 < σ) (X : Matrix κ ι ℝ) (y : κ → ℝ) (S : Finset ι) :
    (spikeSlabPosterior q σ X y).restrict
        {θ : ι → ℝ | Finset.univ.filter (fun i ↦ θ i ≠ 0) = S} =
      ENNReal.ofReal (sasSupportPosterior q σ X y S) •
        ((multivariateGaussian
            (WithLp.toLp 2 ((sasPostPrecisionSub σ X S)⁻¹ *ᵥ sasPostInfoSub σ X y S))
            (sasPostPrecisionSub σ X S)⁻¹).map (fun u ↦ embedSupport S u.ofLp)) := by
  let E_S : Set (ι → ℝ) := {θ | Finset.univ.filter (fun i ↦ θ i ≠ 0) = S}
  let postS (S' : Finset ι) : Measure (ι → ℝ) :=
    (multivariateGaussian
      (WithLp.toLp 2 ((sasPostPrecisionSub σ X S')⁻¹ *ᵥ sasPostInfoSub σ X y S'))
      (sasPostPrecisionSub σ X S')⁻¹).map (fun u ↦ embedSupport S' u.ofLp)
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.restrict_apply hB, spikeSlabPosterior_eq_sum_support hq hσ X y,
    measure_finset_sum_apply]
  have hterm (S' : Finset ι) :
      (ENNReal.ofReal (sasSupportPosterior q σ X y S') • postS S') (B ∩ E_S) =
        if S' = S then ENNReal.ofReal (sasSupportPosterior q σ X y S') * postS S' B else 0 := by
    rw [smul_apply, smul_eq_mul]
    by_cases hSS : S' = S
    · subst hSS
      simp only [↓reduceIte]
      congr 1
      have hg : Measurable (fun u : EuclideanSpace ℝ S' ↦ embedSupport S' u.ofLp) :=
        (measurable_embedSupport S').comp (by fun_prop)
      have : IsProbabilityMeasure (postS S') :=
        (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
      have h1 : postS S' E_S = 1 := by
        simpa [postS, E_S] using map_embedSupport_multivariateGaussian_support_event S' S' _
          (posDef_sasPostPrecisionSub σ X S').inv
      have hcompl : postS S' E_Sᶜ = 0 :=
        (prob_compl_eq_zero_iff (measurableSet_supportFilter S')).mpr h1
      have hB_eq : postS S' B = postS S' (B ∩ E_S) + postS S' (B \ E_S) :=
        (measure_inter_add_sdiff B (measurableSet_supportFilter S')).symm
      have hdiff : postS S' (B \ E_S) = 0 :=
        measure_mono_null (fun _ hx ↦ hx.2) hcompl
      rw [hdiff, add_zero] at hB_eq
      exact hB_eq.symm
    · simp only [hSS, ↓reduceIte]
      have h0 : postS S' E_S = 0 := by
        dsimp only [postS, E_S]
        rw [map_embedSupport_multivariateGaussian_support_event S' S _
          (posDef_sasPostPrecisionSub σ X S').inv]
        simp [hSS]
      have hinter : postS S' (B ∩ E_S) = 0 := measure_mono_null Set.inter_subset_right h0
      rw [hinter, mul_zero]
  change (∑ S', (ENNReal.ofReal (sasSupportPosterior q σ X y S') • postS S') (B ∩ E_S)) =
    ENNReal.ofReal (sasSupportPosterior q σ X y S) * postS S B
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ S
      (fun S' ↦ ENNReal.ofReal (sasSupportPosterior q σ X y S') * postS S' B),
    ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ S) h)]

/-- **Conditional Gaussian posterior given active support**: for `0 < σ` and `∀ i, q i ∈ (0, 1)`,
restricting `spikeSlabPosterior q σ X y` to `{θ | Finset.univ.filter (fun i ↦ θ i ≠ 0) = S}`
and normalizing by `(sasSupportPosterior q σ X y S)⁻¹` yields the pushforward of
`N(A_S⁻¹ b_S, A_S⁻¹)` along `embedSupport S`. -/
theorem spikeSlabPosterior_cond_on_support {q : ι → ℝ} (hq : ∀ i, q i ∈ Set.Ioo 0 1)
    {σ : ℝ} (hσ : 0 < σ) (X : Matrix κ ι ℝ) (y : κ → ℝ) (S : Finset ι) :
    ENNReal.ofReal (sasSupportPosterior q σ X y S)⁻¹ •
        ((spikeSlabPosterior q σ X y).restrict
          {θ : ι → ℝ | Finset.univ.filter (fun i ↦ θ i ≠ 0) = S}) =
      (multivariateGaussian
        (WithLp.toLp 2 ((sasPostPrecisionSub σ X S)⁻¹ *ᵥ sasPostInfoSub σ X y S))
        (sasPostPrecisionSub σ X S)⁻¹).map (fun u ↦ embedSupport S u.ofLp) := by
  have hpos := sasSupportPosterior_pos hq σ X y S
  rw [restrict_spikeSlabPosterior_support_eq hq hσ X y S, smul_smul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne',
    ENNReal.ofReal_one, one_smul]

/-- `ProbabilityTheory.cond` form of `spikeSlabPosterior_cond_on_support`:
`(spikeSlabPosterior q σ X y)[|{θ | Finset.univ.filter (fun i ↦ θ i ≠ 0) = S}]` equals
the pushforward of `N(A_S⁻¹ b_S, A_S⁻¹)` along `embedSupport S`. -/
theorem cond_spikeSlabPosterior_support {q : ι → ℝ} (hq : ∀ i, q i ∈ Set.Ioo 0 1)
    {σ : ℝ} (hσ : 0 < σ) (X : Matrix κ ι ℝ) (y : κ → ℝ) (S : Finset ι) :
    (spikeSlabPosterior q σ X y)[|{θ : ι → ℝ | Finset.univ.filter (fun i ↦ θ i ≠ 0) = S}] =
      (multivariateGaussian
        (WithLp.toLp 2 ((sasPostPrecisionSub σ X S)⁻¹ *ᵥ sasPostInfoSub σ X y S))
        (sasPostPrecisionSub σ X S)⁻¹).map (fun u ↦ embedSupport S u.ofLp) := by
  have hq_icc : ∀ i, q i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hq i).1.le, (hq i).2.le⟩
  have : IsProbabilityMeasure (spikeSlabPosterior q σ X y) :=
    isProbabilityMeasure_spikeSlabPosterior hq_icc σ X y
  have hreal := spikeSlabPosterior_real_support_eq hq hσ X y S
  have hmeas :
      (spikeSlabPosterior q σ X y) {θ : ι → ℝ | Finset.univ.filter (fun i ↦ θ i ≠ 0) = S} =
        ENNReal.ofReal (sasSupportPosterior q σ X y S) := by
    rw [← hreal, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [ProbabilityTheory.cond, hmeas,
    ← ENNReal.ofReal_inv_of_pos (sasSupportPosterior_pos hq σ X y S)]
  exact spikeSlabPosterior_cond_on_support hq hσ X y S

end SupportWeightsAndMixture

end ClosedFormPosterior

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- **Concrete `Fin 1` non-vacuity witness**: for `q ≡ 1 / 2`, `σ = 1`, `X = 1`, and `y = ![1]`,
all standing assumptions hold jointly, `0 < sasSupportPosterior q 1 1 ![1] ∅ < 1`, and
`sasSupportPosterior q 1 1 ![1] {0} + sasSupportPosterior q 1 1 ![1] ∅ = 1`. -/
theorem sasSupportPosterior_finOne_witness :
    let q : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let X : Matrix (Fin 1) (Fin 1) ℝ := 1
    let y : Fin 1 → ℝ := ![1]
    (0 : ℝ) < 1 ∧ (∀ i : Fin 1, q i ∈ Set.Ioo 0 1) ∧
      IsProbabilityMeasure (spikeSlabPosterior q 1 X y) ∧
      0 < sasSupportPosterior q 1 X y ∅ ∧
      sasSupportPosterior q 1 X y ∅ < 1 ∧
      sasSupportPosterior q 1 X y {0} + sasSupportPosterior q 1 X y ∅ = 1 ∧
      sasSupportPosterior q 1 X y ∅ = 1 / (1 + Real.exp (1 / 4 : ℝ) / Real.sqrt 2) := by
  intro q X y
  have hq : ∀ i : Fin 1, q i ∈ Set.Ioo 0 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hq_icc : ∀ i : Fin 1, q i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hq i).1.le, (hq i).2.le⟩
  have hw0 : sasSupportUnnormWeight q 1 X y ∅ = 1 := by
    simp [sasSupportUnnormWeight_apply]
  have hprec1 : sasPostPrecisionSub (1 : ℝ) X {0} = (2 : ℝ) • 1 := by
    ext i j
    have hi : i = ⟨0, Finset.mem_singleton_self 0⟩ := Subsingleton.elim _ _
    have hj : j = ⟨0, Finset.mem_singleton_self 0⟩ := Subsingleton.elim _ _
    subst hi; subst hj
    simp [sasPostPrecisionSub_apply, X]
    norm_num
  have hdet1 : (sasPostPrecisionSub (1 : ℝ) X {0}).det = 2 := by
    rw [hprec1]
    simp [Matrix.det_unique]
  have hinv1 : (sasPostPrecisionSub (1 : ℝ) X {0})⁻¹ = (1 / 2 : ℝ) • 1 := by
    rw [hprec1]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  have hw1 : sasSupportUnnormWeight q 1 X y {0} = Real.exp (1 / 4 : ℝ) / Real.sqrt 2 := by
    rw [sasSupportUnnormWeight_apply, hdet1, hinv1]
    have hprod : ∏ i ∈ ({0} : Finset (Fin 1)), q i / (1 - q i) = 1 := by
      simp [q]; norm_num
    have hinfo1 : sasPostInfoSub (1 : ℝ) X y {0} = fun _ ↦ 1 := by
      ext ⟨i, hi⟩
      have hi0 : i = 0 := Subsingleton.elim _ _
      subst hi0
      simp [sasPostInfoSub_apply, X, y, Matrix.mulVec, dotProduct]
    have hdot : sasPostInfoSub (1 : ℝ) X y {0} ⬝ᵥ
        (((1 / 2 : ℝ) • (1 : Matrix ({0} : Finset (Fin 1)) ({0} : Finset (Fin 1)) ℝ)) *ᵥ
          sasPostInfoSub (1 : ℝ) X y {0}) = 1 / 2 := by
      rw [dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec, hinfo1]
      simp
    rw [hprod, hdot, one_mul]
    norm_num
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  have hsum_unnorm : ∑ T : Finset (Fin 1), sasSupportUnnormWeight q 1 X y T =
      1 + Real.exp (1 / 4 : ℝ) / Real.sqrt 2 := by
    rw [huniv, Finset.sum_pair (by decide), hw0, hw1]
  refine ⟨zero_lt_one, hq, isProbabilityMeasure_spikeSlabPosterior hq_icc 1 X y,
    sasSupportPosterior_pos hq 1 X y ∅, sasSupportPosterior_lt_one hq 1 X y ∅, ?_, ?_⟩
  · have hsum_all := sum_sasSupportPosterior_eq_one hq 1 X y
    rw [huniv, Finset.sum_pair (by decide)] at hsum_all
    linarith
  · rw [sasSupportPosterior_apply, hsum_unnorm, hw0]

/-- **Concrete `Fin 2` non-vacuity witness**: for `q ≡ 1 / 2`, `σ = 1`, coupled upper-triangular
design `X = !![1, 1; 0, 1]`, and `y = ![1, 1]`, the proper active support `{0}` satisfies
`0 < sasSupportPosterior q 1 X y {0} < 1` and matches `(spikeSlabPosterior q 1 X y).real`
on the support event `{θ | Finset.univ.filter (fun i ↦ θ i ≠ 0) = {0}}`. -/
theorem sasSupportPosterior_finTwo_witness :
    let q : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let y : Fin 2 → ℝ := ![1, 1]
    0 < sasSupportPosterior q 1 X y {0} ∧
      sasSupportPosterior q 1 X y {0} < 1 ∧
      (spikeSlabPosterior q 1 X y).real
          {θ : Fin 2 → ℝ | Finset.univ.filter (fun i ↦ θ i ≠ 0) = {0}} =
        sasSupportPosterior q 1 X y {0} := by
  intro q X y
  have hq : ∀ i : Fin 2, q i ∈ Set.Ioo 0 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  exact ⟨sasSupportPosterior_pos hq 1 X y {0}, sasSupportPosterior_lt_one hq 1 X y {0},
    spikeSlabPosterior_real_support_eq hq zero_lt_one X y {0}⟩

end ConcreteWitnesses

end ProbabilityTheory
