module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Analysis.Convex.FiniteMean
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Multivariate

import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import TauCeti.Analysis.Matrix.MinkowskiDeterminant
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.Mixture
import TauCeti.Probability.Moments.SampleMean

/-!
# Conditional Gaussian Mixtures, Conditional Monte Carlo, and Representative Path Uncertainty

This module develops conditional mixture representations of joint laws $(X, Y)$ via Markov kernels,
event-conditioned hidden distributions, unbiased conditional Monte Carlo estimation with
Rao–Blackwell variance reduction and hidden-dimension-free $O(K^{-1})$ mean-square error,
likelihood-weighted representative hidden paths via softmax uncertainty scores, and the
within-event plus between-event covariance uncertainty decomposition.

## Main definitions

- `PaperLib.ProbabilityTheory.conditionalExpectationFunctional`,
  `PaperLib.ProbabilityTheory.conditionalMixtureJointLaw`,
  `PaperLib.ProbabilityTheory.conditionalMixtureMarginal`,
  `PaperLib.ProbabilityTheory.eventCondMarginal`: conditional expectation functional $G(x) =
  \int \varphi(x, y)\,\mathrm{d}\kappa(x)(y)$, joint composition product $\mu_X \otimes_m \kappa$,
  hidden marginal $\kappa \circ_m \mu_X$, and event-conditioned marginal
  $\kappa \circ_m \mu_X[\cdot \mid E]$.
- `PaperLib.ProbabilityTheory.gaussianConditionalKernel`: Gaussian conditional Markov kernel
  $x \mapsto \mathcal{N}(m(x), R(x))$.
- `PaperLib.ProbabilityTheory.conditionalMCEstimator`: conditional Monte Carlo estimator
  averaging the conditional expectation functional across sampled observation paths.
- `PaperLib.ProbabilityTheory.logDetPathScore`,
  `PaperLib.ProbabilityTheory.softmaxUncertaintyWeights`,
  `PaperLib.ProbabilityTheory.representativePath`,
  `PaperLib.ProbabilityTheory.representativePathCov`,
  `PaperLib.ProbabilityTheory.withinEventCov`, `PaperLib.ProbabilityTheory.betweenEventCov`:
  log-determinant path uncertainty scores, softmax weights, likelihood-weighted representative
  paths, and within-event / between-event covariance components.

## Main results

- `PaperLib.ProbabilityTheory.integral_conditionalMixtureJointLaw`,
  `PaperLib.ProbabilityTheory.integral_eventCondMarginal`,
  `PaperLib.ProbabilityTheory.eventCondMarginal_eq_map_snd_cond`: exact Bochner disintegration
  identities for unconditional and event-conditioned mixtures.
- `PaperLib.ProbabilityTheory.integral_id_gaussianConditionalMixture`,
  `PaperLib.ProbabilityTheory.covMatrix_gaussianConditionalMixture`,
  `PaperLib.ProbabilityTheory.integral_id_gaussianEventCondMarginal`,
  `PaperLib.ProbabilityTheory.covMatrix_gaussianEventCondMarginal`: exact first and second moments
  (law of total covariance) for continuous conditional Gaussian mixtures and event-conditioned
  mixtures.
- `PaperLib.ProbabilityTheory.integral_conditionalMCEstimator`,
  `PaperLib.ProbabilityTheory.variance_conditionalExpectationFunctional_add`,
  `PaperLib.ProbabilityTheory.variance_conditionalExpectationFunctional_le`,
  `PaperLib.ProbabilityTheory.variance_conditionalMCEstimator_eq`,
  `PaperLib.ProbabilityTheory.variance_conditionalMCEstimator_le`,
  `PaperLib.ProbabilityTheory.meas_ge_conditionalMCEstimator_le`: unbiasedness, exact
  Rao–Blackwell total variance decomposition, $K^{-1}\mathrm{Var}(G(X))$ MSE identity independent
  of latent space dimension, and Chebyshev concentration.
- `PaperLib.ProbabilityTheory.logDetPathScore_mono`,
  `PaperLib.ProbabilityTheory.softmaxUncertaintyWeights_logDet_eq_peakPDF`,
  `PaperLib.ProbabilityTheory.representativePath_sq_error_eq`,
  `PaperLib.ProbabilityTheory.representativePathCov_eq_covMatrix_mixture`,
  `PaperLib.ProbabilityTheory.posSemidef_betweenEventCov`,
  `PaperLib.ProbabilityTheory.posSemidef_representativePathCov`,
  `PaperLib.ProbabilityTheory.posDef_representativePathCov_of_exists`,
  `PaperLib.ProbabilityTheory.posSemidef_representativePathCov_sub_within`,
  `PaperLib.ProbabilityTheory.trace_representativePathCov`,
  `PaperLib.ProbabilityTheory.klDiv_multivariateGaussian_representativePath_le`: likelihood-weighted
  representative paths, Fréchet mean optimality, total uncertainty decomposition, and Gaussian KL
  moment-projection optimality.

## References

- R. S. Liptser and A. N. Shiryayev, *Statistics of Random Processes II*, Applications of
  Mathematics 6, Springer, New York, 1978, DOI: `10.1007/978-1-4757-4293-0`.
- O. Kallenberg, *Foundations of Modern Probability*, 2nd ed., Springer, New York, 2002,
  DOI: `10.1007/978-1-4757-4015-8`.
- A. Bain and D. Crisan, *Fundamentals of Stochastic Filtering*, Stochastic Modelling and Applied
  Probability 60, Springer, New York, 2008, DOI: `10.1007/978-0-387-76896-0`.
-/

public section

open Convexity InformationTheory MeasureTheory ProbabilityTheory Real
open scoped ENNReal Matrix NNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### 1. Conditional Mixture Disintegration and Event-Conditioned Marginal Laws -/

section ConditionalMixture

variable {α β E : Type*}

/-- Conditional expectation functional $G(x) = \int \varphi(x, y)\,\mathrm{d}K(x)(y)$ obtained by
analytically integrating out the hidden variable under the conditional measure `K x`. -/
noncomputable def conditionalExpectationFunctional [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : α → β → E) (K : α → Measure β) (x : α) : E :=
  ∫ y, φ x y ∂(K x)

/-- Definitional unfolding of `conditionalExpectationFunctional`. -/
lemma conditionalExpectationFunctional_def [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : α → β → E) (K : α → Measure β) (x : α) :
    conditionalExpectationFunctional φ K x = ∫ y, φ x y ∂(K x) := by rfl

section MeasurableMixture

variable [MeasurableSpace α] [MeasurableSpace β]

/-- Joint law of `(X, Y)` induced by an observation-path law `μX` and a conditional Markov kernel
`κ : Kernel α β`, defined as the composition product `μX ⊗ₘ κ`. -/
noncomputable def conditionalMixtureJointLaw (μX : Measure α) (κ : Kernel α β) :
    Measure (α × β) :=
  μX ⊗ₘ κ

/-- Definitional unfolding of `conditionalMixtureJointLaw`. -/
lemma conditionalMixtureJointLaw_def (μX : Measure α) (κ : Kernel α β) :
    conditionalMixtureJointLaw μX κ = μX ⊗ₘ κ := by rfl

instance isProbabilityMeasure_conditionalMixtureJointLaw (μX : Measure α)
    [IsProbabilityMeasure μX] (κ : Kernel α β) [IsMarkovKernel κ] :
    IsProbabilityMeasure (conditionalMixtureJointLaw μX κ) := by
  rw [conditionalMixtureJointLaw_def]
  infer_instance

/-- Unconditional hidden-state marginal `κ ∘ₘ μX` induced by mixing `κ x` against `μX`. -/
noncomputable def conditionalMixtureMarginal (μX : Measure α) (κ : Kernel α β) : Measure β :=
  κ ∘ₘ μX

/-- Definitional unfolding of `conditionalMixtureMarginal`. -/
lemma conditionalMixtureMarginal_def (μX : Measure α) (κ : Kernel α β) :
    conditionalMixtureMarginal μX κ = κ ∘ₘ μX := by rfl

instance isProbabilityMeasure_conditionalMixtureMarginal (μX : Measure α)
    [IsProbabilityMeasure μX] (κ : Kernel α β) [IsMarkovKernel κ] :
    IsProbabilityMeasure (conditionalMixtureMarginal μX κ) := by
  rw [conditionalMixtureMarginal_def]
  infer_instance

/-- Event-conditioned hidden-state marginal `κ ∘ₘ μX[|E]`, obtained by conditioning the
observation-path law `μX` on an event `E : Set α`. -/
noncomputable def eventCondMarginal (μX : Measure α) (κ : Kernel α β) (E : Set α) : Measure β :=
  κ ∘ₘ (μX[|E])

/-- Definitional unfolding of `eventCondMarginal`. -/
lemma eventCondMarginal_def (μX : Measure α) (κ : Kernel α β) (E : Set α) :
    eventCondMarginal μX κ E = κ ∘ₘ (μX[|E]) := by rfl

/-- Exact equality between the second marginal of the joint law conditioned on `E ×ˢ univ` and
`eventCondMarginal μX κ E` whenever `E` is measurable. -/
theorem eventCondMarginal_eq_map_snd_cond (μX : Measure α) [IsProbabilityMeasure μX]
    (κ : Kernel α β) [IsMarkovKernel κ] {E : Set α} (hEm : MeasurableSet E) :
    ((conditionalMixtureJointLaw μX κ)[|(E ×ˢ Set.univ)]).map Prod.snd =
      eventCondMarginal μX κ E := by
  have hcomp_univ : conditionalMixtureJointLaw μX κ (E ×ˢ Set.univ) = μX E := by
    rw [conditionalMixtureJointLaw_def, Measure.compProd_apply (hEm.prod MeasurableSet.univ)]
    have hpt : (fun a : α ↦ κ a (Prod.mk a ⁻¹' (E ×ˢ Set.univ))) = E.indicator (fun _ ↦ 1) := by
      ext a
      by_cases ha : a ∈ E
      · simp [ha, measure_univ]
      · simp [ha]
    rw [hpt, lintegral_indicator hEm, setLIntegral_one]
  ext s hs
  rw [Measure.map_apply measurable_snd hs, eventCondMarginal_def, Measure.bind_apply hs
    κ.aemeasurable, cond_apply (hEm.prod MeasurableSet.univ), hcomp_univ, ProbabilityTheory.cond,
    lintegral_smul_measure, conditionalMixtureJointLaw_def,
    Measure.compProd_apply ((hEm.prod MeasurableSet.univ).inter (measurable_snd hs)),
    ← lintegral_indicator hEm]
  congr 1
  refine lintegral_congr fun a ↦ ?_
  by_cases ha : a ∈ E
  · have hpre : Prod.mk a ⁻¹' (E ×ˢ Set.univ ∩ Prod.snd ⁻¹' s) = s := by ext b; simp [ha]
    simp [ha, hpre]
  · have hpre : Prod.mk a ⁻¹' (E ×ˢ Set.univ ∩ Prod.snd ⁻¹' s) = ∅ := by ext b; simp [ha]
    simp [ha, hpre]

/-- Disintegration of Bochner expectations under `conditionalMixtureJointLaw` via
`conditionalExpectationFunctional`. -/
theorem integral_conditionalMixtureJointLaw {μX : Measure α} [SFinite μX]
    {κ : Kernel α β} [IsSFiniteKernel κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : α → β → E} (hφ : Integrable (Function.uncurry φ) (conditionalMixtureJointLaw μX κ)) :
    ∫ z, φ z.1 z.2 ∂(conditionalMixtureJointLaw μX κ) =
      ∫ x, conditionalExpectationFunctional φ κ x ∂μX := by
  change ∫ z, Function.uncurry φ z ∂(μX ⊗ₘ κ) =
    ∫ x, conditionalExpectationFunctional φ κ x ∂μX
  exact Measure.integral_compProd hφ

/-- Disintegration of expectations of hidden-state observables under
`conditionalMixtureMarginal`. -/
theorem integral_conditionalMixtureMarginal {μX : Measure α} {κ : Kernel α β}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ψ : β → E}
    (hψ : Integrable ψ (conditionalMixtureMarginal μX κ)) :
    ∫ y, ψ y ∂(conditionalMixtureMarginal μX κ) =
      ∫ x, (∫ y, ψ y ∂κ x) ∂μX :=
  Measure.integral_bind κ.aemeasurable hψ

/-- Disintegration of event-conditioned expectations under `eventCondMarginal`. -/
theorem integral_eventCondMarginal (μX : Measure α) (κ : Kernel α β) (E_set : Set α)
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ψ : β → E}
    (hψ : Integrable ψ (eventCondMarginal μX κ E_set)) :
    ∫ y, ψ y ∂(eventCondMarginal μX κ E_set) =
      (μX.real E_set)⁻¹ • ∫ x in E_set, (∫ y, ψ y ∂κ x) ∂μX := by
  have hbind : ∫ y, ψ y ∂(eventCondMarginal μX κ E_set) =
      ∫ x, (∫ y, ψ y ∂κ x) ∂(μX[|E_set]) :=
    Measure.integral_bind κ.aemeasurable hψ
  rw [hbind, ProbabilityTheory.cond, integral_smul_measure]
  simp [Measure.real, ENNReal.toReal_inv]

/-- Total covariance identity for real observables under a conditional mixture marginal. -/
theorem covariance_conditionalMixtureMarginal (μX : Measure α) [IsProbabilityMeasure μX]
    (κ : Kernel α β) [IsMarkovKernel κ] {f g : β → ℝ}
    (hf : MemLp f 2 (conditionalMixtureMarginal μX κ))
    (hg : MemLp g 2 (conditionalMixtureMarginal μX κ)) :
    cov[f, g; conditionalMixtureMarginal μX κ] =
      (∫ x, cov[f, g; κ x] ∂μX) +
        cov[fun x ↦ ∫ y, f y ∂κ x, fun x ↦ ∫ y, g y ∂κ x; μX] :=
  TauCeti.Probability.covariance_bind κ.measurable (.of_forall fun _ ↦ inferInstance) hf hg

end MeasurableMixture

end ConditionalMixture

section GaussianConditionalKernel

variable {α ιY : Type*} [MeasurableSpace α] [Fintype ιY] [DecidableEq ιY]

/-- Markov kernel `x ↦ multivariateGaussian (m x) (R x)` on `EuclideanSpace ℝ ιY` associated to
measurable conditional mean and covariance maps `m` and `R`. -/
noncomputable def gaussianConditionalKernel (m : α → EuclideanSpace ℝ ιY)
    (R : α → Matrix ιY ιY ℝ) (hm : Measurable m) (hR : Measurable R) :
    Kernel α (EuclideanSpace ℝ ιY) where
  toFun x := multivariateGaussian (m x) (R x)
  measurable' := measurable_multivariateGaussian.comp (hm.prodMk hR)

@[simp, grind =] lemma gaussianConditionalKernel_apply (m : α → EuclideanSpace ℝ ιY)
    (R : α → Matrix ιY ιY ℝ) (hm : Measurable m) (hR : Measurable R) (x : α) :
    gaussianConditionalKernel m R hm hR x = multivariateGaussian (m x) (R x) := by rfl

instance isMarkovKernel_gaussianConditionalKernel (m : α → EuclideanSpace ℝ ιY)
    (R : α → Matrix ιY ιY ℝ) (hm : Measurable m) (hR : Measurable R) :
    IsMarkovKernel (gaussianConditionalKernel m R hm hR) where
  isProbabilityMeasure x := by
    rw [gaussianConditionalKernel_apply]
    infer_instance

private lemma integrable_cond_of_integrable {μ : Measure α}
    {E_set : Set α} (hE : μ E_set ≠ 0) {F : Type*} [NormedAddCommGroup F]
    {f : α → F} (hf : Integrable f μ) : Integrable f (μ[|E_set]) := by
  rw [ProbabilityTheory.cond]
  have hinv : (μ E_set)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hE
  exact hf.restrict.smul_measure hinv

/-- Square-integrability of `id` under `gaussianConditionalKernel m R ∘ₘ μX` whenever `m` and
the trace of `R` are square-integrable / integrable under `μX`. -/
theorem memLp_id_gaussianConditionalMixture {μX : Measure α}
    {m : α → EuclideanSpace ℝ ιY} {R : α → Matrix ιY ιY ℝ}
    (hm : Measurable m) (hR : Measurable R)
    (hR_psd : ∀ᵐ x ∂μX, (R x).PosSemidef)
    (hm_memLp : MemLp m 2 μX)
    (hR_int : Integrable (fun x ↦ (R x).trace) μX) :
    MemLp id 2 (conditionalMixtureMarginal μX (gaussianConditionalKernel m R hm hR)) := by
  let κ := gaussianConditionalKernel m R hm hR
  change MemLp id 2 (μX.bind κ)
  rw [Measure.memLp_two_bind_iff κ.measurable aestronglyMeasurable_id]
  refine ⟨.of_forall fun x ↦ by
      simp only [κ, gaussianConditionalKernel_apply]; exact IsGaussian.memLp_two_id, ?_⟩
  have hnorm_sq : (fun x ↦ ∫ y : EuclideanSpace ℝ ιY, ‖y‖ ^ 2 ∂κ x) =ᵐ[μX]
      fun x ↦ ‖m x‖ ^ 2 + (R x).trace := by
    filter_upwards [hR_psd] with x hx
    have hdec := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
      (multivariateGaussian (m x) (R x)) IsGaussian.memLp_two_id 0
    simp only [sub_zero, integral_id_multivariateGaussian,
      TauCeti.Probability.covMatrix_multivariateGaussian (m x) hx] at hdec
    simpa only [κ, gaussianConditionalKernel_apply] using hdec
  refine ((memLp_two_iff_integrable_sq_norm hm_memLp.aestronglyMeasurable).mp
    hm_memLp |>.add hR_int).congr hnorm_sq.symm

/-- Mean of a continuous conditional Gaussian mixture:
$\mathbb{E}[Y] = \int m(x)\,\mathrm{d}\mu_X(x)$. -/
theorem integral_id_gaussianConditionalMixture {μX : Measure α} [IsProbabilityMeasure μX]
    {m : α → EuclideanSpace ℝ ιY} {R : α → Matrix ιY ιY ℝ}
    (hm : Measurable m) (hR : Measurable R)
    (hR_psd : ∀ᵐ x ∂μX, (R x).PosSemidef)
    (hm_memLp : MemLp m 2 μX)
    (hR_int : Integrable (fun x ↦ (R x).trace) μX) :
    ∫ y, y ∂(conditionalMixtureMarginal μX (gaussianConditionalKernel m R hm hR)) =
      ∫ x, m x ∂μX := by
  have hmem := memLp_id_gaussianConditionalMixture hm hR hR_psd hm_memLp hR_int
  change ∫ y, id y ∂(conditionalMixtureMarginal μX (gaussianConditionalKernel m R hm hR)) =
    ∫ x, m x ∂μX
  rw [integral_conditionalMixtureMarginal (hmem.integrable one_le_two)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [integral_id_multivariateGaussian]

/-- **Law of total covariance for continuous conditional Gaussian mixtures**:
$$\mathrm{Cov}(Y) = \int R(x)\,\mathrm{d}\mu_X(x) + \mathrm{Cov}_{\mu_X}(m).$$ -/
theorem covMatrix_gaussianConditionalMixture {μX : Measure α} [IsProbabilityMeasure μX]
    {m : α → EuclideanSpace ℝ ιY} {R : α → Matrix ιY ιY ℝ}
    (hm : Measurable m) (hR : Measurable R)
    (hR_psd : ∀ᵐ x ∂μX, (R x).PosSemidef)
    (hm_memLp : MemLp m 2 μX)
    (hR_int : Integrable (fun x ↦ (R x).trace) μX) (i j : ιY) :
    TauCeti.covMatrix (conditionalMixtureMarginal μX (gaussianConditionalKernel m R hm hR)) i j =
      (∫ x, R x i j ∂μX) + cov[fun x ↦ m x i, fun x ↦ m x j; μX] := by
  let κ := gaussianConditionalKernel m R hm hR
  have hmem := memLp_id_gaussianConditionalMixture hm hR hR_psd hm_memLp hR_int
  have hcoord (k : ιY) : MemLp (fun y : EuclideanSpace ℝ ιY ↦ y k) 2
      (conditionalMixtureMarginal μX κ) := by
    simpa only [id_eq] using hmem.eval_piLp k
  rw [TauCeti.covMatrix_apply, covariance_conditionalMixtureMarginal μX κ (hcoord i) (hcoord j)]
  have hcov_ae : (fun x ↦ cov[fun y ↦ y i, fun y ↦ y j; κ x]) =ᵐ[μX] fun x ↦ R x i j := by
    filter_upwards [hR_psd] with x hx
    simpa only [κ, gaussianConditionalKernel_apply] using
      covariance_eval_multivariateGaussian (μ := m x) hx i j
  have hmean_eq (k : ιY) : (fun x ↦ ∫ y : EuclideanSpace ℝ ιY, y k ∂κ x) = fun x ↦ m x k := by
    ext x
    simpa only [κ, gaussianConditionalKernel_apply] using
      TauCeti.Probability.integral_eval_multivariateGaussian (m x) (R x) k
  rw [integral_congr_ae hcov_ae, hmean_eq i, hmean_eq j]

/-- Event-conditioned mean of a conditional Gaussian mixture given `E : Set α`. -/
theorem integral_id_gaussianEventCondMarginal {μX : Measure α} [IsProbabilityMeasure μX]
    {m : α → EuclideanSpace ℝ ιY} {R : α → Matrix ιY ιY ℝ}
    (hm : Measurable m) (hR : Measurable R) {E : Set α}
    (hE : μX E ≠ 0) (hR_psd : ∀ᵐ x ∂μX, (R x).PosSemidef)
    (hm_memLp : MemLp m 2 μX) (hR_int : Integrable (fun x ↦ (R x).trace) μX) :
    ∫ y, y ∂(eventCondMarginal μX (gaussianConditionalKernel m R hm hR) E) =
      ∫ x, m x ∂(μX[|E]) := by
  have : IsProbabilityMeasure (μX[|E]) := cond_isProbabilityMeasure hE
  have hac : μX[|E] ≪ μX := cond_absolutelyContinuous
  have hm_cond : MemLp m 2 (μX[|E]) := by
    rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
    exact integrable_cond_of_integrable hE
      ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm_memLp)
  have hR_cond : Integrable (fun x ↦ (R x).trace) (μX[|E]) :=
    integrable_cond_of_integrable hE hR_int
  simpa only [eventCondMarginal_def, ← conditionalMixtureMarginal_def] using
    integral_id_gaussianConditionalMixture (μX := μX[|E]) hm hR (hac.ae_le hR_psd) hm_cond
      hR_cond

/-- **Law of total covariance for event-conditioned conditional Gaussian mixtures**:
$$\mathrm{Cov}(Y \mid X \in E) = \mathbb{E}[R(X) \mid X \in E] + \mathrm{Cov}(m(X) \mid X \in E).$$
-/
theorem covMatrix_gaussianEventCondMarginal {μX : Measure α} [IsProbabilityMeasure μX]
    {m : α → EuclideanSpace ℝ ιY} {R : α → Matrix ιY ιY ℝ}
    (hm : Measurable m) (hR : Measurable R) {E : Set α}
    (hE : μX E ≠ 0) (hR_psd : ∀ᵐ x ∂μX, (R x).PosSemidef)
    (hm_memLp : MemLp m 2 μX) (hR_int : Integrable (fun x ↦ (R x).trace) μX) (i j : ιY) :
    TauCeti.covMatrix (eventCondMarginal μX (gaussianConditionalKernel m R hm hR) E) i j =
      (∫ x, R x i j ∂(μX[|E])) + cov[fun x ↦ m x i, fun x ↦ m x j; μX[|E]] := by
  have : IsProbabilityMeasure (μX[|E]) := cond_isProbabilityMeasure hE
  have hac : μX[|E] ≪ μX := cond_absolutelyContinuous
  have hm_cond : MemLp m 2 (μX[|E]) := by
    rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
    exact integrable_cond_of_integrable hE
      ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm_memLp)
  have hR_cond : Integrable (fun x ↦ (R x).trace) (μX[|E]) :=
    integrable_cond_of_integrable hE hR_int
  simpa only [eventCondMarginal_def, ← conditionalMixtureMarginal_def] using
    covMatrix_gaussianConditionalMixture (μX := μX[|E]) hm hR (hac.ae_le hR_psd) hm_cond hR_cond
      i j

end GaussianConditionalKernel

/-! ### 2. Conditional Monte Carlo Accuracy and Rao–Blackwell Variance Reduction -/

section ConditionalMonteCarlo

variable {α β Ω ι E : Type*}

/-- Conditional Monte Carlo estimator $\widehat{I}_K = |\iota|^{-1} \sum_{k \in \iota} G(X^{(k)})$
averaging the conditional expectation functional $G(x) = \int \varphi(x, y)\,\mathrm{d}K(x)(y)$
across sampled observation paths $(X^{(k)})_{k \in \iota}$. -/
noncomputable def conditionalMCEstimator [MeasurableSpace β] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : α → β → E) (K : α → Measure β) (X : ι → Ω → α) (ω : Ω) : E :=
  TauCeti.finiteMean ℝ fun k ↦ conditionalExpectationFunctional φ K (X k ω)

/-- Definitional unfolding of `conditionalMCEstimator`. -/
lemma conditionalMCEstimator_def [MeasurableSpace β] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : α → β → E) (K : α → Measure β) (X : ι → Ω → α) (ω : Ω) :
    conditionalMCEstimator φ K X ω =
      TauCeti.finiteMean ℝ fun k ↦ conditionalExpectationFunctional φ K (X k ω) := by rfl

section MeasurableMonteCarlo

variable [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Ω]

private lemma measurable_map_prodMk_kernel (κ : Kernel α β) [IsSFiniteKernel κ] :
    Measurable (fun x : α ↦ (κ x).map (Prod.mk x)) := by
  refine Measure.measurable_of_measurable_coe _ fun t ht ↦ ?_
  have hpre : (fun a ↦ (κ a).map (Prod.mk a) t) = fun a ↦ κ a (Prod.mk a ⁻¹' t) := by
    ext a
    exact Measure.map_apply measurable_prodMk_left ht
  rw [hpre]
  exact κ.measurable_kernel_prodMk_left ht

private lemma compProd_eq_bind_map_prodMk (μX : Measure α) [SFinite μX]
    (κ : Kernel α β) [IsSFiniteKernel κ] :
    μX ⊗ₘ κ = μX.bind (fun x ↦ (κ x).map (Prod.mk x)) := by
  ext s hs
  rw [Measure.compProd_apply hs,
    Measure.bind_apply hs (measurable_map_prodMk_kernel κ).aemeasurable]
  refine lintegral_congr fun a ↦ ?_
  rw [Measure.map_apply measurable_prodMk_left hs]

/-- Unbiasedness of `conditionalMCEstimator`: whenever each sample path `X k` has law `μX` and
the integrand is integrable under `μX ⊗ₘ κ`, the expectation of `conditionalMCEstimator` equals
the full joint expectation $\mathbb{E}_{\mu_X \otimes_m \kappa}[\varphi(X, Y)]$. -/
theorem integral_conditionalMCEstimator [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μX : Measure α} [SFinite μX] {κ : Kernel α β} [IsSFiniteKernel κ]
    {P : Measure Ω} {φ : α → β → E} {X : ι → Ω → α}
    (hX : ∀ k, HasLaw (X k) μX P)
    (hφ : Integrable (Function.uncurry φ) (conditionalMixtureJointLaw μX κ)) :
    ∫ ω, conditionalMCEstimator φ κ X ω ∂P =
      ∫ z, φ z.1 z.2 ∂(conditionalMixtureJointLaw μX κ) := by
  have hG_int : Integrable (conditionalExpectationFunctional φ κ) μX :=
    hφ.integral_compProd
  have hGk_int (k : ι) :
      Integrable (fun ω ↦ conditionalExpectationFunctional φ κ (X k ω)) P :=
    (hX k).integrable_fun_comp hG_int
  have hmean : TauCeti.finiteMean ℝ (fun k ↦ ∫ ω, conditionalExpectationFunctional φ κ (X k ω) ∂P) =
      ∫ ω, TauCeti.finiteMean ℝ (fun k ↦ conditionalExpectationFunctional φ κ (X k ω)) ∂P := by
    simp only [TauCeti.finiteMean_eq_inv_smul_sum, integral_smul]
    congr 1
    exact (integral_finsetSum _ fun k _ ↦ hGk_int k).symm
  have hterm (k : ι) : ∫ ω, conditionalExpectationFunctional φ κ (X k ω) ∂P =
      ∫ z, φ z.1 z.2 ∂(conditionalMixtureJointLaw μX κ) := by
    have hcomp := (hX k).integral_comp hG_int.aestronglyMeasurable
    simpa only [Function.comp_def, integral_conditionalMixtureJointLaw hφ] using hcomp
  rw [show (fun ω ↦ conditionalMCEstimator φ κ X ω) =
      fun ω ↦ TauCeti.finiteMean ℝ (fun k ↦ conditionalExpectationFunctional φ κ (X k ω)) from rfl,
    ← hmean]
  simp_rw [hterm]
  simp only [TauCeti.finiteMean_eq_inv_smul_sum, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]

private lemma memLp_conditionalExpectationFunctional
    {μX : Measure α} [IsProbabilityMeasure μX] {κ : Kernel α β} [IsMarkovKernel κ]
    {φ : α → β → ℝ} (hφ : MemLp (Function.uncurry φ) 2 (conditionalMixtureJointLaw μX κ)) :
    MemLp (conditionalExpectationFunctional φ κ) 2 μX := by
  let K : α → Measure (α × β) := fun x ↦ (κ x).map (Prod.mk x)
  have hK : Measurable K := measurable_map_prodMk_kernel κ
  have hprob : ∀ᵐ x ∂μX, IsProbabilityMeasure (K x) :=
    .of_forall fun _ ↦
      (Measure.isProbabilityMeasure_map_iff measurable_prodMk_left.aemeasurable).mpr inferInstance
  have hbind : μX.bind K = conditionalMixtureJointLaw μX κ :=
    (compProd_eq_bind_map_prodMk μX κ).symm
  have hX : MemLp (Function.uncurry φ) 2 (μX.bind K) := hbind ▸ hφ
  have hmem := TauCeti.Probability.memLp_integral_bind hK hprob hX
  have hslice := (Measure.memLp_two_bind_iff hK hX.aestronglyMeasurable).mp hX |>.1
  have heq : (fun x ↦ ∫ z, Function.uncurry φ z ∂K x) =ᵐ[μX]
      conditionalExpectationFunctional φ κ := by
    filter_upwards [hslice] with x hx
    rw [integral_map measurable_prodMk_left.aemeasurable hx.aestronglyMeasurable]
    rfl
  exact hmem.ae_eq heq

/-- **Exact Law of Total Variance (Rao–Blackwell decomposition)** for `conditionalMixtureJointLaw`:
$$\mathrm{Var}_{\mu_X \otimes_m \kappa}(\varphi) =
  \int \mathrm{Var}_{\kappa(x)}(\varphi(x, \cdot))\,\mathrm{d}\mu_X(x) +
  \mathrm{Var}_{\mu_X}\bigl(G(X)\bigr).$$ -/
theorem variance_conditionalExpectationFunctional_add
    {μX : Measure α} [IsProbabilityMeasure μX] {κ : Kernel α β} [IsMarkovKernel κ]
    {φ : α → β → ℝ} (hφ : MemLp (Function.uncurry φ) 2 (conditionalMixtureJointLaw μX κ)) :
    Var[fun z : α × β ↦ φ z.1 z.2; conditionalMixtureJointLaw μX κ] =
      (∫ x, Var[fun y ↦ φ x y; κ x] ∂μX) +
        Var[conditionalExpectationFunctional φ κ; μX] := by
  let K : α → Measure (α × β) := fun x ↦ (κ x).map (Prod.mk x)
  have hK : Measurable K := measurable_map_prodMk_kernel κ
  have hprob : ∀ᵐ x ∂μX, IsProbabilityMeasure (K x) :=
    .of_forall fun _ ↦
      (Measure.isProbabilityMeasure_map_iff measurable_prodMk_left.aemeasurable).mpr inferInstance
  have hbind : μX.bind K = conditionalMixtureJointLaw μX κ :=
    (compProd_eq_bind_map_prodMk μX κ).symm
  have hX : MemLp (Function.uncurry φ) 2 (μX.bind K) := hbind ▸ hφ
  have hvar := TauCeti.Probability.variance_bind hK hprob hX
  have hslice := (Measure.memLp_two_bind_iff hK hX.aestronglyMeasurable).mp hX |>.1
  have hvar_ae : (fun x ↦ Var[Function.uncurry φ; K x]) =ᵐ[μX]
      fun x ↦ Var[fun y ↦ φ x y; κ x] := by
    filter_upwards [hslice] with x hx
    rw [variance_map hx.aestronglyMeasurable.aemeasurable measurable_prodMk_left.aemeasurable]
    rfl
  have hmean_ae : (fun x ↦ ∫ z, Function.uncurry φ z ∂K x) =ᵐ[μX]
      conditionalExpectationFunctional φ κ := by
    filter_upwards [hslice] with x hx
    rw [integral_map measurable_prodMk_left.aemeasurable hx.aestronglyMeasurable]
    rfl
  rw [hbind] at hvar
  rw [show (fun z : α × β ↦ φ z.1 z.2) = Function.uncurry φ from rfl, hvar,
    integral_congr_ae hvar_ae, variance_congr hmean_ae]

/-- **Rao–Blackwell variance reduction**: conditioning analytically on the observed trajectory
strictly or weakly reduces variance,
$\mathrm{Var}_{\mu_X}(G(X)) \le \mathrm{Var}_{\mu_X \otimes_m \kappa}(\varphi)$. -/
theorem variance_conditionalExpectationFunctional_le
    {μX : Measure α} [IsProbabilityMeasure μX] {κ : Kernel α β} [IsMarkovKernel κ]
    {φ : α → β → ℝ} (hφ : MemLp (Function.uncurry φ) 2 (conditionalMixtureJointLaw μX κ)) :
    Var[conditionalExpectationFunctional φ κ; μX] ≤
      Var[fun z : α × β ↦ φ z.1 z.2; conditionalMixtureJointLaw μX κ] := by
  rw [variance_conditionalExpectationFunctional_add hφ]
  exact le_add_of_nonneg_left (integral_nonneg fun x ↦ variance_nonneg _ _)

private lemma memLp_finset_sum_fun {γ δ : Type*} [MeasurableSpace γ] {μ : Measure γ}
    (s : Finset δ) {f : δ → γ → ℝ} (hf : ∀ d ∈ s, MemLp (f d) 2 μ) :
    MemLp (fun x ↦ ∑ d ∈ s, f d x) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun d hd ↦ hf d (Finset.mem_insert_of_mem hd))

/-- **Exact conditional Monte Carlo variance identity (hidden-dimension independence)**:
for pairwise independent observation samples $(X^{(k)})_{k \in \iota}$ with law $\mu_X$,
$$\mathrm{Var}_P(\widehat{I}_K) = \frac{1}{K}\,\mathrm{Var}_{\mu_X}(G(X))
  \le \frac{1}{K}\,\mathrm{Var}_{\mu_X \otimes_m \kappa}(\varphi).$$ -/
theorem variance_conditionalMCEstimator_eq [Fintype ι] [Nonempty ι]
    {μX : Measure α} [IsProbabilityMeasure μX] {κ : Kernel α β} [IsMarkovKernel κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : α → β → ℝ} {X : ι → Ω → α}
    (hX : ∀ k, HasLaw (X k) μX P) (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j)
    (hφ : MemLp (Function.uncurry φ) 2 (conditionalMixtureJointLaw μX κ)) :
    Var[conditionalMCEstimator φ κ X; P] =
      (Fintype.card ι : ℝ)⁻¹ * Var[conditionalExpectationFunctional φ κ; μX] ∧
      Var[conditionalMCEstimator φ κ X; P] ≤
        (Fintype.card ι : ℝ)⁻¹ *
          Var[fun z : α × β ↦ φ z.1 z.2; conditionalMixtureJointLaw μX κ] := by
  have hG_memLp : MemLp (conditionalExpectationFunctional φ κ) 2 μX :=
    memLp_conditionalExpectationFunctional hφ
  let Z : ι → Ω → ℝ := fun k ω ↦ conditionalExpectationFunctional φ κ (X k ω)
  let c : ℝ := ∫ x, conditionalExpectationFunctional φ κ x ∂μX
  have hZ_memLp (k : ι) : MemLp (Z k) 2 P := (hX k).memLp_fun_comp hG_memLp
  have hZ_mean (k : ι) : P[Z k] = c := by
    simpa only [Z, Function.comp_def] using (hX k).integral_comp hG_memLp.aestronglyMeasurable
  have hG_aemeas : AEMeasurable (conditionalExpectationFunctional φ κ) μX :=
    hG_memLp.aestronglyMeasurable.aemeasurable
  have hZ_indep : Pairwise fun i j ↦ Z i ⟂ᵢ[P] Z j := fun i j hij ↦
    (hindep hij).comp₀ (hX i).aemeasurable (hX j).aemeasurable
      (φ := conditionalExpectationFunctional φ κ) (ψ := conditionalExpectationFunctional φ κ)
      (by rw [(hX i).map_eq]; exact hG_aemeas)
      (by rw [(hX j).map_eq]; exact hG_aemeas)
  have hmean_est : P[conditionalMCEstimator φ κ X] = c := by
    rw [integral_conditionalMCEstimator hX (hφ.integrable one_le_two),
      integral_conditionalMixtureJointLaw (hφ.integrable one_le_two)]
  have hEst_memLp : MemLp (conditionalMCEstimator φ κ X) 2 P := by
    change MemLp (fun ω ↦ TauCeti.finiteMean ℝ fun k ↦ Z k ω) 2 P
    simp_rw [TauCeti.finiteMean_eq_inv_smul_sum]
    exact (memLp_finset_sum_fun Finset.univ fun k _ ↦ hZ_memLp k).const_smul
      (Fintype.card ι : ℝ)⁻¹
  have hvar_est : Var[conditionalMCEstimator φ κ X; P] =
      ∫ ω, (conditionalMCEstimator φ κ X ω - c) ^ 2 ∂P := by
    rw [← hmean_est, variance_eq_integral hEst_memLp.aestronglyMeasurable.aemeasurable]
  have hsq_term (k : ι) :
      ∫ ω, (Z k ω - c) ^ 2 ∂P = Var[conditionalExpectationFunctional φ κ; μX] := by
    have hcomp := (hX k).integral_comp
      (f := fun x ↦ (conditionalExpectationFunctional φ κ x - c) ^ 2)
      ((hG_memLp.aestronglyMeasurable.sub aestronglyMeasurable_const).pow 2)
    simpa only [Z, Function.comp_def,
      variance_eq_integral hG_memLp.aestronglyMeasurable.aemeasurable] using hcomp
  have hMSE := TauCeti.integral_finiteMean_sub_sq hZ_memLp hZ_mean hZ_indep
  simp_rw [hsq_term, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hMSE
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hVar_eq : Var[conditionalMCEstimator φ κ X; P] =
      (Fintype.card ι : ℝ)⁻¹ * Var[conditionalExpectationFunctional φ κ; μX] := by
    rw [hvar_est, show (fun ω ↦ (conditionalMCEstimator φ κ X ω - c) ^ 2) =
      fun ω ↦ ((TauCeti.finiteMean ℝ fun k ↦ Z k ω) - c) ^ 2 from rfl, hMSE]
    field_simp
  refine ⟨hVar_eq, hVar_eq ▸ mul_le_mul_of_nonneg_left
    (variance_conditionalExpectationFunctional_le hφ) (inv_nonneg.mpr hcard_pos.le)⟩

/-- **Conditional Monte Carlo variance upper bound**:
for pairwise independent observation samples $(X^{(k)})_{k \in \iota}$ with law $\mu_X$,
$$\mathrm{Var}_P(\widehat{I}_K)
  \le \frac{1}{K}\,\mathrm{Var}_{\mu_X \otimes_m \kappa}(\varphi).$$ -/
theorem variance_conditionalMCEstimator_le [Fintype ι] [Nonempty ι]
    {μX : Measure α} [IsProbabilityMeasure μX] {κ : Kernel α β} [IsMarkovKernel κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : α → β → ℝ} {X : ι → Ω → α}
    (hX : ∀ k, HasLaw (X k) μX P) (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j)
    (hφ : MemLp (Function.uncurry φ) 2 (conditionalMixtureJointLaw μX κ)) :
    Var[conditionalMCEstimator φ κ X; P] ≤
      (Fintype.card ι : ℝ)⁻¹ *
        Var[fun z : α × β ↦ φ z.1 z.2; conditionalMixtureJointLaw μX κ] :=
  (variance_conditionalMCEstimator_eq hX hindep hφ).2

/-- Chebyshev tail bound for `conditionalMCEstimator`:
$$P\bigl(|\widehat{I}_K - \mathbb{E}[\varphi]| \ge \varepsilon\bigr)
  \le \frac{\mathrm{Var}_{\mu_X}(G(X))}{K\,\varepsilon^2}.$$ -/
theorem meas_ge_conditionalMCEstimator_le [Fintype ι] [Nonempty ι]
    {μX : Measure α} [IsProbabilityMeasure μX] {κ : Kernel α β} [IsMarkovKernel κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : α → β → ℝ} {X : ι → Ω → α}
    (hX : ∀ k, HasLaw (X k) μX P) (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j)
    (hφ : MemLp (Function.uncurry φ) 2 (conditionalMixtureJointLaw μX κ))
    {ε : ℝ} (hε : 0 < ε) :
    P {ω | ε ≤ |conditionalMCEstimator φ κ X ω -
        ∫ z, φ z.1 z.2 ∂(conditionalMixtureJointLaw μX κ)|} ≤
      ENNReal.ofReal
        ((Fintype.card ι : ℝ)⁻¹ * Var[conditionalExpectationFunctional φ κ; μX] / ε ^ 2) := by
  have hG_memLp : MemLp (conditionalExpectationFunctional φ κ) 2 μX :=
    memLp_conditionalExpectationFunctional hφ
  let c : ℝ := ∫ z, φ z.1 z.2 ∂(conditionalMixtureJointLaw μX κ)
  have hEst_memLp : MemLp (conditionalMCEstimator φ κ X) 2 P := by
    change MemLp (fun ω ↦ TauCeti.finiteMean ℝ fun k ↦
      conditionalExpectationFunctional φ κ (X k ω)) 2 P
    simp_rw [TauCeti.finiteMean_eq_inv_smul_sum]
    exact (memLp_finset_sum_fun Finset.univ fun k _ ↦ (hX k).memLp_fun_comp hG_memLp).const_smul
      (Fintype.card ι : ℝ)⁻¹
  have hmean_est : P[conditionalMCEstimator φ κ X] = c :=
    integral_conditionalMCEstimator hX (hφ.integrable one_le_two)
  have hdiff_int : Integrable (fun ω ↦ ‖conditionalMCEstimator φ κ X ω - c‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm
      (hEst_memLp.sub (memLp_const c)).aestronglyMeasurable).mp (hEst_memLp.sub (memLp_const c))
  have hCheb := TauCeti.meas_ge_le_integral_norm_sq_div_sq hdiff_int hε
  have hvar_eq : ∫ ω, ‖conditionalMCEstimator φ κ X ω - c‖ ^ 2 ∂P =
      Var[conditionalMCEstimator φ κ X; P] := by
    simp_rw [Real.norm_eq_abs, sq_abs]
    rw [← hmean_est, variance_eq_integral hEst_memLp.aestronglyMeasurable.aemeasurable]
  rw [hvar_eq, (variance_conditionalMCEstimator_eq hX hindep hφ).1] at hCheb
  simpa only [Real.norm_eq_abs, c] using hCheb

end MeasurableMonteCarlo

end ConditionalMonteCarlo

/-! ### 3. Likelihood-Weighted Representative Paths and Uncertainty Decomposition -/

section RepresentativePaths

variable {κ ι : Type*}

/-- Log-determinant path uncertainty score $J(S) = \frac{1}{2}\log\det S$. -/
noncomputable def logDetPathScore [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) : ℝ :=
  2⁻¹ * Real.log S.det

/-- Definitional unfolding of `logDetPathScore`. -/
lemma logDetPathScore_def [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) :
    logDetPathScore S = 2⁻¹ * Real.log S.det := by rfl

/-- Loewner monotonicity of `logDetPathScore`: if $S_1 \succ 0$ and $S_2 - S_1
\succeq 0$, then $J(S_1) \le J(S_2)$. -/
theorem logDetPathScore_mono [Fintype ι] [DecidableEq ι] {S₁ S₂ : Matrix ι ι ℝ}
    (h₁ : S₁.PosDef) (h₁₂ : (S₂ - S₁).PosSemidef) :
    logDetPathScore S₁ ≤ logDetPathScore S₂ := by
  by_cases hne : IsEmpty ι
  · simp [logDetPathScore_def, Matrix.det_isEmpty]
  · have : Nonempty ι := not_isEmpty_iff.mp hne
    have hM := Matrix.PosSemidef.det_rpow_add_det_rpow_le h₁.posSemidef h₁₂
    have hadd : S₁ + (S₂ - S₁) = S₂ := add_sub_cancel _ _
    rw [hadd] at hM
    have hdet_rpow : S₁.det ^ (Fintype.card ι : ℝ)⁻¹ ≤ S₂.det ^ (Fintype.card ι : ℝ)⁻¹ :=
      le_trans (le_add_of_nonneg_right (Real.rpow_nonneg h₁₂.det_nonneg _)) hM
    have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hdet₂ : (S₁ + (S₂ - S₁)).PosDef := h₁.add_posSemidef h₁₂
    rw [hadd] at hdet₂
    have hdet_le : S₁.det ≤ S₂.det := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg h₁.det_pos.le _) hdet_rpow hcard.le
      rwa [← Real.rpow_mul h₁.det_pos.le, ← Real.rpow_mul hdet₂.det_pos.le,
        inv_mul_cancel₀ hcard.ne', Real.rpow_one, Real.rpow_one] at hpow
    rw [logDetPathScore_def, logDetPathScore_def]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log h₁.det_pos hdet_le) (by norm_num)

private lemma sum_exp_neg_pos [Fintype κ] [Nonempty κ] (J : κ → ℝ) :
    0 < ∑ j : κ, Real.exp (-J j) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Softmax likelihood weights $w_k = \frac{\exp(-J_k)}{\sum_j \exp(-J_j)}$ packaged as a
`Convexity.StdSimplex ℝ≥0 κ`. -/
noncomputable def softmaxUncertaintyWeights [Fintype κ] [Nonempty κ] (J : κ → ℝ) :
    StdSimplex ℝ≥0 κ where
  weights := Finsupp.onFinset Finset.univ
    (fun k ↦ Real.toNNReal (Real.exp (-J k) / ∑ j : κ, Real.exp (-J j)))
    (fun _ _ ↦ Finset.mem_univ _)
  nonneg _ := NNReal.coe_nonneg _
  total := by
    have hden : ∑ j : κ, Real.exp (-J j) ≠ 0 := (sum_exp_neg_pos J).ne'
    apply NNReal.coe_injective
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), NNReal.coe_sum]
    simp_rw [Finsupp.onFinset_apply, Real.coe_toNNReal _
      (div_nonneg (Real.exp_pos _).le (sum_exp_neg_pos J).le)]
    rw [← Finset.sum_div, div_self hden, NNReal.coe_one]

/-- Coordinate value of `softmaxUncertaintyWeights J`. -/
@[simp, grind =] lemma softmaxUncertaintyWeights_apply [Fintype κ] [Nonempty κ] (J : κ → ℝ)
    (k : κ) :
    ((softmaxUncertaintyWeights J).weights k : ℝ) =
      Real.exp (-J k) / ∑ j : κ, Real.exp (-J j) := by
  simp [softmaxUncertaintyWeights, div_nonneg (Real.exp_pos _).le (sum_exp_neg_pos J).le]

/-- Every coordinate of `softmaxUncertaintyWeights J` is strictly positive. -/
theorem softmaxUncertaintyWeights_pos [Fintype κ] [Nonempty κ] (J : κ → ℝ) (k : κ) :
    0 < (softmaxUncertaintyWeights J).weights k := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_zero, softmaxUncertaintyWeights_apply]
  exact div_pos (Real.exp_pos _) (sum_exp_neg_pos J)

/-- Shift invariance of `softmaxUncertaintyWeights` under constant offsets $J_k \mapsto J_k + c$. -/
theorem softmaxUncertaintyWeights_shift [Fintype κ] [Nonempty κ] (J : κ → ℝ) (c : ℝ) :
    softmaxUncertaintyWeights (fun k ↦ J k + c) = softmaxUncertaintyWeights J := by
  ext k
  change ((softmaxUncertaintyWeights (fun k ↦ J k + c)).weights k : ℝ) =
    ((softmaxUncertaintyWeights J).weights k : ℝ)
  simp only [softmaxUncertaintyWeights_apply, neg_add, Real.exp_add, ← Finset.sum_mul]
  rw [mul_div_mul_right _ _ (Real.exp_pos (-c)).ne']

/-- Strict antitonicity of `softmaxUncertaintyWeights`: smaller uncertainty score yields strictly
larger weight. -/
theorem softmaxUncertaintyWeights_lt_iff [Fintype κ] [Nonempty κ] (J : κ → ℝ) (k₁ k₂ : κ) :
    (softmaxUncertaintyWeights J).weights k₂ < (softmaxUncertaintyWeights J).weights k₁ ↔
      J k₁ < J k₂ := by
  rw [← NNReal.coe_lt_coe, softmaxUncertaintyWeights_apply, softmaxUncertaintyWeights_apply,
    div_lt_div_iff_of_pos_right (sum_exp_neg_pos J), Real.exp_lt_exp]
  exact neg_lt_neg_iff

/-- Exact identification of `softmaxUncertaintyWeights` for `logDetPathScore (S k)` with the
normalized peak multivariate Gaussian densities $p_k(\hat Y_k) / \sum_j p_j(\hat Y_j)$. -/
theorem softmaxUncertaintyWeights_logDet_eq_peakPDF [Fintype κ] [Nonempty κ]
    [Fintype ι] [DecidableEq ι] (m : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ}
    (hS : ∀ k, (S k).PosDef) (k : κ) :
    ((softmaxUncertaintyWeights (fun j ↦ logDetPathScore (S j))).weights k : ℝ) =
      TauCeti.Probability.multivariateGaussianPDFReal (m k) (S k) (m k) /
        ∑ j : κ, TauCeti.Probability.multivariateGaussianPDFReal (m j) (S j) (m j) := by
  have hpdf (j : κ) :
      TauCeti.Probability.multivariateGaussianPDFReal (m j) (S j) (m j) =
        (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-logDetPathScore (S j)) := by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    simp only [sub_self, map_zero, inner_zero_right, neg_zero, zero_div, Real.exp_zero, mul_one,
      logDetPathScore_def, Real.rpow_def_of_pos (hS j).det_pos]
    congr 2
    ring
  have hpi : (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) ≠ 0 := by positivity
  simp_rw [hpdf, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ hpi, softmaxUncertaintyWeights_apply]

/-- Likelihood-weighted representative hidden path $\bar{Y} = \sum_{k \in \kappa} w_k \hat{Y}_k$. -/
noncomputable def representativePath [Fintype κ] (w : StdSimplex ℝ≥0 κ)
    (Yhat : κ → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ∑ k : κ, (w.weights k : ℝ) • Yhat k

/-- Definitional unfolding of `representativePath`. -/
lemma representativePath_def [Fintype κ] (w : StdSimplex ℝ≥0 κ) (Yhat : κ → EuclideanSpace ℝ ι) :
    representativePath w Yhat = ∑ k : κ, (w.weights k : ℝ) • Yhat k := by rfl

/-- Unique Fréchet-mean optimality of `representativePath`: for every $y \in \mathbb{R}^\iota$,
$$\sum_{k \in \kappa} w_k \|y - \hat{Y}_k\|^2 =
  \sum_{k \in \kappa} w_k \|\bar{Y} - \hat{Y}_k\|^2 + \|y - \bar{Y}\|^2.$$ -/
theorem representativePath_sq_error_eq [Fintype κ] [Fintype ι] (w : StdSimplex ℝ≥0 κ)
    (Yhat : κ → EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ ι) :
    ∑ k : κ, (w.weights k : ℝ) * ‖y - Yhat k‖ ^ 2 =
      (∑ k : κ, (w.weights k : ℝ) * ‖representativePath w Yhat - Yhat k‖ ^ 2) +
        ‖y - representativePath w Yhat‖ ^ 2 := by
  let Ybar := representativePath w Yhat
  have hw : ∑ k : κ, (w.weights k : ℝ) = 1 := by exact_mod_cast w.total_of_fintype
  have hpt (k : κ) : ‖y - Yhat k‖ ^ 2 =
      ‖Ybar - Yhat k‖ ^ 2 + 2 * ⟪y - Ybar, Ybar - Yhat k⟫ + ‖y - Ybar‖ ^ 2 := by
    have hsum := norm_add_sq_real (y - Ybar) (Ybar - Yhat k)
    rw [sub_add_sub_cancel] at hsum
    linarith
  have hcross : ∑ k : κ, (w.weights k : ℝ) * (2 * ⟪y - Ybar, Ybar - Yhat k⟫) = 0 := by
    have hsum_vec : ∑ k : κ, (w.weights k : ℝ) • (Ybar - Yhat k) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul,
        ← representativePath_def]
      exact sub_self _
    have hlin : ∑ k : κ, (w.weights k : ℝ) * (2 * ⟪y - Ybar, Ybar - Yhat k⟫) =
        2 * ⟪y - Ybar, ∑ k : κ, (w.weights k : ℝ) • (Ybar - Yhat k)⟫ := by
      rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_smul_right]
      ring
    rw [hlin, hsum_vec, inner_zero_right, mul_zero]
  simp_rw [hpt, mul_add, Finset.sum_add_distrib, hcross, add_zero, ← Finset.sum_mul, hw, one_mul]
  rfl

/-- Total uncertainty covariance matrix around `representativePath`:
$$\bar{S} = \sum_{k \in \kappa} w_k \bigl(S_k + (\hat{Y}_k - \bar{Y})(\hat{Y}_k -
\bar{Y})^\top\bigr).$$ -/
noncomputable def representativePathCov [Fintype κ] (w : StdSimplex ℝ≥0 κ)
    (Yhat : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ∑ k : κ, (w.weights k : ℝ) •
    (S k + Matrix.vecMulVec (Yhat k - representativePath w Yhat)
      (Yhat k - representativePath w Yhat))

/-- Definitional unfolding of `representativePathCov`. -/
lemma representativePathCov_def [Fintype κ] (w : StdSimplex ℝ≥0 κ)
    (Yhat : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) :
    representativePathCov w Yhat S =
      ∑ k : κ, (w.weights k : ℝ) •
        (S k + Matrix.vecMulVec (Yhat k - representativePath w Yhat)
          (Yhat k - representativePath w Yhat)) := by rfl

/-- Exact identification of `representativePathCov` with the covariance matrix of the weighted
multivariate Gaussian mixture $\sum_k w_k\,\mathcal{N}(\hat{Y}_k, S_k)$. -/
theorem representativePathCov_eq_covMatrix_mixture [Fintype κ] [Fintype ι] [DecidableEq ι]
    (w : StdSimplex ℝ≥0 κ) (Yhat : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ}
    (hS : ∀ k, 0 < w.weights k → (S k).PosSemidef) :
    representativePathCov w Yhat S =
      TauCeti.covMatrix (TauCeti.Probability.multivariateGaussianMixtureMeasure w Yhat S) := by
  rw [TauCeti.Probability.covMatrix_multivariateGaussianMixtureMeasure hS,
    representativePathCov_def, representativePath_def]

/-- Within-event average covariance matrix $\sum_k w_k S_k$. -/
noncomputable def withinEventCov [Fintype κ] (w : StdSimplex ℝ≥0 κ)
    (S : κ → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ∑ k : κ, (w.weights k : ℝ) • S k

/-- Definitional unfolding of `withinEventCov`. -/
lemma withinEventCov_def [Fintype κ] (w : StdSimplex ℝ≥0 κ) (S : κ → Matrix ι ι ℝ) :
    withinEventCov w S = ∑ k : κ, (w.weights k : ℝ) • S k := by rfl

/-- Between-event dispersion covariance matrix $\sum_k w_k (\hat{Y}_k - \bar{Y})(\hat{Y}_k -
\bar{Y})^\top$. -/
noncomputable def betweenEventCov [Fintype κ] (w : StdSimplex ℝ≥0 κ)
    (Yhat : κ → EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  ∑ k : κ, (w.weights k : ℝ) •
    Matrix.vecMulVec (Yhat k - representativePath w Yhat) (Yhat k - representativePath w Yhat)

/-- Definitional unfolding of `betweenEventCov`. -/
lemma betweenEventCov_def [Fintype κ] (w : StdSimplex ℝ≥0 κ) (Yhat : κ → EuclideanSpace ℝ ι) :
    betweenEventCov w Yhat =
      ∑ k : κ, (w.weights k : ℝ) •
        Matrix.vecMulVec (Yhat k - representativePath w Yhat)
          (Yhat k - representativePath w Yhat) := by rfl

/-- Decomposition of `representativePathCov` into within-event and between-event components. -/
theorem representativePathCov_eq_add [Fintype κ] (w : StdSimplex ℝ≥0 κ)
    (Yhat : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) :
    representativePathCov w Yhat S = withinEventCov w S + betweenEventCov w Yhat := by
  simp only [representativePathCov_def, withinEventCov, betweenEventCov, smul_add,
    Finset.sum_add_distrib]

private lemma posSemidef_vecMulVec_self [Finite ι] (v : ι → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  have := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    simp [Matrix.vecMulVec_apply, mul_comm]
  · have hquad : star x ⬝ᵥ (Matrix.vecMulVec v v) *ᵥ x = (x ⬝ᵥ v) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, star_trivial, sq,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hquad]
    exact sq_nonneg _

/-- Positive semidefiniteness of `betweenEventCov`. -/
theorem posSemidef_betweenEventCov [Fintype κ] [Finite ι]
    (w : StdSimplex ℝ≥0 κ) (Yhat : κ → EuclideanSpace ℝ ι) :
    (betweenEventCov w Yhat).PosSemidef := by
  have := Fintype.ofFinite ι
  rw [betweenEventCov]
  exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb ↦ ha.add hb)
    Matrix.PosSemidef.zero fun k _ ↦ (posSemidef_vecMulVec_self _).smul (NNReal.coe_nonneg _)

/-- Loewner dominance $\sum_k w_k S_k \preceq \bar{S}$ of `representativePathCov` over
`withinEventCov`. -/
theorem posSemidef_representativePathCov_sub_within [Fintype κ] [Finite ι]
    (w : StdSimplex ℝ≥0 κ) (Yhat : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) :
    (representativePathCov w Yhat S - withinEventCov w S).PosSemidef := by
  rw [representativePathCov_eq_add, add_sub_cancel_left]
  exact posSemidef_betweenEventCov w Yhat

/-- Positive semidefiniteness of `representativePathCov` whenever every positive-weight component
covariance is positive semidefinite. -/
theorem posSemidef_representativePathCov [Fintype κ] [Finite ι] (w : StdSimplex ℝ≥0 κ)
    (Yhat : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ}
    (hS : ∀ k, 0 < w.weights k → (S k).PosSemidef) :
    (representativePathCov w Yhat S).PosSemidef := by
  have := Fintype.ofFinite ι
  rw [representativePathCov_eq_add]
  have hw_psd : (withinEventCov w S).PosSemidef := by
    refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb ↦ ha.add hb)
      Matrix.PosSemidef.zero fun k _ ↦ ?_
    by_cases hk : w.weights k = 0
    · simp [hk, Matrix.PosSemidef.zero]
    · exact (hS k (pos_iff_ne_zero.mpr hk)).smul (NNReal.coe_nonneg _)
  exact hw_psd.add (posSemidef_betweenEventCov w Yhat)

/-- Strict positive definiteness of `representativePathCov` whenever all positive-weight
covariances are positive semidefinite and at least one positive-weight covariance is positive
definite. -/
theorem posDef_representativePathCov_of_exists [Fintype κ] [Finite ι] (w : StdSimplex ℝ≥0 κ)
    (Yhat : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ}
    (hS : ∀ k, 0 < w.weights k → (S k).PosSemidef)
    (hpos : ∃ k, 0 < w.weights k ∧ (S k).PosDef) :
    (representativePathCov w Yhat S).PosDef := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨k₀, hwk₀, hSk₀⟩ := hpos
  have hwithin : (withinEventCov w S).PosDef := by
    let rest : Matrix ι ι ℝ := ∑ k ∈ Finset.univ.erase k₀, (w.weights k : ℝ) • S k
    have hrest_psd : rest.PosSemidef := by
      refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb ↦ ha.add hb)
        Matrix.PosSemidef.zero fun k _ ↦ ?_
      by_cases hk : w.weights k = 0
      · simp [hk, Matrix.PosSemidef.zero]
      · exact (hS k (pos_iff_ne_zero.mpr hk)).smul (NNReal.coe_nonneg _)
    have hsplit : withinEventCov w S = (w.weights k₀ : ℝ) • S k₀ + rest :=
      (Finset.add_sum_erase Finset.univ (fun k ↦ (w.weights k : ℝ) • S k)
        (Finset.mem_univ k₀)).symm
    rw [hsplit]
    exact (hSk₀.smul (NNReal.coe_pos.mpr hwk₀)).add_posSemidef hrest_psd
  rw [representativePathCov_eq_add]
  exact hwithin.add_posSemidef (posSemidef_betweenEventCov w Yhat)

/-- Trace decomposition of `representativePathCov`:
$$\mathrm{tr}(\bar{S}) = \sum_{k \in \kappa} w_k\,\mathrm{tr}(S_k) +
  \sum_{k \in \kappa} w_k\,\|\hat{Y}_k - \bar{Y}\|^2.$$ -/
theorem trace_representativePathCov [Fintype κ] [Fintype ι] (w : StdSimplex ℝ≥0 κ)
    (Yhat : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) :
    (representativePathCov w Yhat S).trace =
      (∑ k : κ, (w.weights k : ℝ) * (S k).trace) +
        ∑ k : κ, (w.weights k : ℝ) * ‖Yhat k - representativePath w Yhat‖ ^ 2 := by
  simp only [representativePathCov_def, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_add, mul_add, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply,
    EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, ← sq]

/-- Exact characterization of vanishing between-event uncertainty:
`representativePathCov w Yhat S = withinEventCov w S` if and only if all positive-weight paths
coincide with `representativePath w Yhat`. -/
theorem representativePathCov_eq_within_iff [Fintype κ] [Finite ι] (w : StdSimplex ℝ≥0 κ)
    (Yhat : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) :
    representativePathCov w Yhat S = withinEventCov w S ↔
      ∀ k, 0 < w.weights k → Yhat k = representativePath w Yhat := by
  have := Fintype.ofFinite ι
  have htr : (betweenEventCov w Yhat).trace =
      ∑ k : κ, (w.weights k : ℝ) * ‖Yhat k - representativePath w Yhat‖ ^ 2 := by
    have := trace_representativePathCov w Yhat S
    rw [representativePathCov_eq_add, Matrix.trace_add] at this
    have htr_w : (withinEventCov w S).trace = ∑ k : κ, (w.weights k : ℝ) * (S k).trace := by
      simp [withinEventCov, Matrix.trace_sum, Matrix.trace_smul]
    linarith
  constructor
  · intro heq k hwk
    have hb0 : betweenEventCov w Yhat = 0 := by
      simpa only [representativePathCov_eq_add, add_eq_left] using heq
    have hsum0 : ∑ j : κ, (w.weights j : ℝ) * ‖Yhat j - representativePath w Yhat‖ ^ 2 = 0 := by
      rw [← htr, hb0, Matrix.trace_zero]
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
      mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _))).mp hsum0 k (Finset.mem_univ k)
    rcases mul_eq_zero.mp hterm0 with h0 | hnorm
    · exact absurd h0 (NNReal.coe_pos.mpr hwk).ne'
    · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
  · intro hconst
    rw [representativePathCov_eq_add]
    have hb0 : betweenEventCov w Yhat = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : w.weights k = 0
      · simp [hk]
      · simp [hconst k (pos_iff_ne_zero.mpr hk)]
    rw [hb0, add_zero]

/-- **Gaussian KL moment-projection optimality for the representative mixture**:
$\mathcal{N}(\bar{Y}, \bar{S})$ minimizes $D_{\mathrm{KL}}(p_{\mathrm{mix}} \,\Vert\,
\mathcal{N}(m_0, S_0))$ among all nondegenerate Gaussian approximations to the representative
mixture $p_{\mathrm{mix}} = \sum_k w_k \mathcal{N}(\hat{Y}_k, S_k)$. -/
theorem klDiv_multivariateGaussian_representativePath_le [Fintype κ] [Fintype ι] [DecidableEq ι]
    (w : StdSimplex ℝ≥0 κ) (Yhat : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ}
    (hS : ∀ k, 0 < w.weights k → (S k).PosSemidef)
    (hpos : ∃ k, 0 < w.weights k ∧ (S k).PosDef)
    (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    klDiv (TauCeti.Probability.multivariateGaussianMixtureMeasure w Yhat S)
        (multivariateGaussian (representativePath w Yhat) (representativePathCov w Yhat S)) ≤
      klDiv (TauCeti.Probability.multivariateGaussianMixtureMeasure w Yhat S)
        (multivariateGaussian m₀ S₀) := by
  rw [InformationTheory.klDiv_eq_klDiv_multivariateGaussian_add
    (TauCeti.Probability.memLp_id_multivariateGaussianMixtureMeasure w Yhat S
      ENNReal.ofNat_ne_top)
    (posDef_representativePathCov_of_exists w Yhat hS hpos)
    (by rw [TauCeti.Probability.integral_id_multivariateGaussianMixtureMeasure])
    (representativePathCov_eq_covMatrix_mixture w Yhat hS).symm m₀ hS₀]
  exact le_self_add

end RepresentativePaths

/-! ### 4. Concrete Nontrivial Witness -/

section ConcreteWitness

private def witnessMixtureCov₀ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun _ ↦ (1 : ℝ)

private def witnessMixtureCov₁ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1

private lemma posDef_witnessMixtureCov₁ : witnessMixtureCov₁.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [witnessMixtureCov₁], fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h
    exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  have hquad : star x ⬝ᵥ witnessMixtureCov₁ *ᵥ x = x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two, witnessMixtureCov₁,
      Matrix.of_apply, Fin.isValue]
    norm_num; ring
  rw [hquad]
  rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
  · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1)]

/-- Concrete nontrivial 2D witness verifying:
1. Strict Rao–Blackwell conditional Monte Carlo variance reduction (`Var(G(X)) < Var(φ(X, Y))`)
   on the product of two standard Gaussians with coupled test function `φ(x, y) = x + y`;
2. Strict between-event dispersion (`betweenEventCov w Yhat ≠ 0`, `withinEventCov w S < S̄`) and
   strictly unequal softmax log-det weights (`w₁ < w₀`) for two 2D paths with unequal
   non-diagonal covariances. -/
private theorem exists_cgnsMixture_witness_fin_two :
    (∃ (μX : Measure ℝ) (κ : Kernel ℝ ℝ) (φ : ℝ → ℝ → ℝ),
      IsProbabilityMeasure μX ∧ IsMarkovKernel κ ∧
      MemLp (Function.uncurry φ) 2 (conditionalMixtureJointLaw μX κ) ∧
      Var[conditionalExpectationFunctional φ κ; μX] <
        Var[fun z : ℝ × ℝ ↦ φ z.1 z.2; conditionalMixtureJointLaw μX κ]) ∧
    (∃ (Yhat : Fin 2 → EuclideanSpace ℝ (Fin 2)) (S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ k, (S k).PosDef) ∧
      let w := softmaxUncertaintyWeights (fun k ↦ logDetPathScore (S k))
      w.weights 1 < w.weights 0 ∧
      (representativePathCov w Yhat S).PosDef ∧
      (representativePathCov w Yhat S - withinEventCov w S).PosSemidef ∧
      representativePathCov w Yhat S ≠ withinEventCov w S ∧
      0 < (representativePathCov w Yhat S - withinEventCov w S).trace) := by
  refine ⟨?_, ?_⟩
  · let μX : Measure ℝ := gaussianReal 0 1
    let κ : Kernel ℝ ℝ := Kernel.const ℝ (gaussianReal 0 1)
    let φ : ℝ → ℝ → ℝ := fun x y ↦ x + y
    have hprod : conditionalMixtureJointLaw μX κ = μX.prod (gaussianReal 0 1) := by
      simp [conditionalMixtureJointLaw_def, κ, Measure.compProd_const]
    have hmem_fst : MemLp (fun z : ℝ × ℝ ↦ z.1) 2 (μX.prod (gaussianReal 0 1)) :=
      (IsGaussian.memLp_two_id (μ := μX)).comp_measurePreserving
        (MeasureTheory.measurePreserving_fst (μ := μX) (ν := gaussianReal 0 1))
    have hmem_snd : MemLp (fun z : ℝ × ℝ ↦ z.2) 2 (μX.prod (gaussianReal 0 1)) :=
      (IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).comp_measurePreserving
        (MeasureTheory.measurePreserving_snd (μ := μX) (ν := gaussianReal 0 1))
    have hφ_mem : MemLp (Function.uncurry φ) 2 (conditionalMixtureJointLaw μX κ) := by
      rw [hprod]
      exact hmem_fst.add hmem_snd
    have hvar_slice : ∀ x : ℝ, Var[fun y ↦ φ x y; κ x] = 1 := fun x ↦ by
      simp only [κ, Kernel.const_apply, φ]
      rw [show (fun y : ℝ ↦ x + y) = fun y ↦ id y + x from funext fun y ↦ add_comm x y,
        variance_add_const measurable_id.aestronglyMeasurable, variance_id_gaussianReal]
      norm_num
    have hadd := variance_conditionalExpectationFunctional_add hφ_mem
    simp_rw [hvar_slice] at hadd
    rw [integral_const, probReal_univ, one_smul] at hadd
    exact ⟨μX, κ, φ, inferInstance, inferInstance, hφ_mem, by linarith⟩
  · let Yhat : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![2, 0]]
    let S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![witnessMixtureCov₀, witnessMixtureCov₁]
    have hS_pd : ∀ k, (S k).PosDef := fun k ↦ by
      fin_cases k
      · simp only [S, witnessMixtureCov₀, Matrix.diagonal_one]
        exact Matrix.PosDef.one
      · exact posDef_witnessMixtureCov₁
    have hdet0 : (S 0).det = 1 := by
      simp [S, witnessMixtureCov₀]
    have hdet1 : (S 1).det = 3 := by
      simp [S, witnessMixtureCov₁, Matrix.det_fin_two]
      norm_num
    have hJ : logDetPathScore (S 0) < logDetPathScore (S 1) := by
      rw [logDetPathScore_def, logDetPathScore_def, hdet0, hdet1, Real.log_one]
      have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
      linarith
    let w := softmaxUncertaintyWeights (fun k ↦ logDetPathScore (S k))
    have hwlt : w.weights 1 < w.weights 0 :=
      (softmaxUncertaintyWeights_lt_iff (fun k ↦ logDetPathScore (S k)) 0 1).mpr hJ
    have hneq : representativePathCov w Yhat S ≠ withinEventCov w S := by
      intro heq
      have hconst := (representativePathCov_eq_within_iff w Yhat S).mp heq
      have h0 := hconst 0 (softmaxUncertaintyWeights_pos _ 0)
      have h1 := hconst 1 (softmaxUncertaintyWeights_pos _ 1)
      have h01 : Yhat 0 = Yhat 1 := h0.trans h1.symm
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h01
      simp [Yhat] at hcoord
    have hsub_psd := posSemidef_representativePathCov_sub_within w Yhat S
    have htr_pos : 0 < (representativePathCov w Yhat S - withinEventCov w S).trace := by
      refine lt_of_le_of_ne hsub_psd.trace_nonneg fun h0 ↦ hneq ?_
      exact sub_eq_zero.mp (hsub_psd.trace_eq_zero_iff.mp h0.symm)
    exact ⟨Yhat, S, hS_pd, hwlt, posDef_representativePathCov_of_exists w Yhat
      (fun k _ ↦ (hS_pd k).posSemidef) ⟨0, softmaxUncertaintyWeights_pos _ 0, hS_pd 0⟩,
      hsub_psd, hneq, htr_pos⟩

end ConcreteWitness

end PaperLib.ProbabilityTheory
