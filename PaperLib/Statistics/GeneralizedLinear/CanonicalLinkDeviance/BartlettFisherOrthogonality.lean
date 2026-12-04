module

public import PaperLib.Statistics.ExponentialFamily.Basic
public import PaperLib.Statistics.GeneralizedLinear.CanonicalLinkDeviance.BregmanDevianceCoercivity
public import Mathlib.Probability.Independence.Integrable

import Mathlib.Probability.Independence.Integration

/-!
# Bartlett Identities, Fisher Scoring, and Deviance Residual Orthogonality

This module develops exponential-family and canonical-link GLM Bartlett identities, Fisher
scoring equivalence, and noncentral deviance residual orthogonality under standard Lean axioms.

1. **Bartlett Identities and Fisher Scoring Equivalence**: proves the first and second Bartlett
   identities on exponential families and GLM moment models (`HasGLMMoments`), identifies score
   covariance with scaled Fisher information and the negative scaled log-likelihood Hessian,
   bridges Bernoulli and Poisson exponential families to logistic and Poisson GLMs, proves the
   Gaussian product-measure moment model, and packages Newton--Raphson and IRLS equivalence.
2. **Noncentral Projection Orthogonality of Deviance Residuals**: defines `signedDevianceResidual`,
   proves working-residual $W$-orthogonality, noncentral deviance and Legendre--Bregman
   Pythagorean decompositions, nested submodel analysis of deviance, Bregman I-projection onto
   closed convex subsets, and Gaussian OLS specialization.

## Main definitions

* `PaperLib.Statistics.GeneralizedLinear.expFamilyScore`: the exponential-family score vector
  $S_\eta(x)_j = T(x)_j - \mathbb{E}_{\mathbb{P}_\eta}[T(X)_j]$.
* `PaperLib.Statistics.GeneralizedLinear.HasGLMMoments`: second-order moment-model predicate for
  canonical-link generalized linear models.
* `PaperLib.Statistics.GeneralizedLinear.bernoulliExpCarrier`,
  `PaperLib.Statistics.GeneralizedLinear.bernoulliExpStat`: canonical Bernoulli exponential family
  on `Bool` with counting base measure.
* `PaperLib.Statistics.GeneralizedLinear.poissonExpCarrier`,
  `PaperLib.Statistics.GeneralizedLinear.poissonExpStat`: canonical Poisson exponential family on
  `ℕ` with counting base measure.
* `PaperLib.Statistics.GeneralizedLinear.signedDevianceResidual`: signed deviance residual
  $r_D(y; \tilde{\theta}, \eta) = \mathrm{sgn}(y - \mu(\eta))\sqrt{d(y; \tilde{\theta}, \eta)}$.

## Main results

* `PaperLib.Statistics.GeneralizedLinear.expFamily_bartlett_first`,
  `PaperLib.Statistics.GeneralizedLinear.expFamily_bartlett_second`,
  `PaperLib.Statistics.GeneralizedLinear.posDef_expFamilyCovMatrix_matrix`,
  `PaperLib.Statistics.GeneralizedLinear.hasFDerivAt_log_expFamilyPDFReal`: exponential-family
  Bartlett identities, positive definiteness under minimality, and log-density score derivative.
* `PaperLib.Statistics.GeneralizedLinear.glm_bartlett_first`,
  `PaperLib.Statistics.GeneralizedLinear.glm_bartlett_second`,
  `PaperLib.Statistics.GeneralizedLinear.hasFDerivAt_neg_score_eq_scaledFisherInfo`,
  `PaperLib.Statistics.GeneralizedLinear.glmScore_fisherInformation_bartlett`: GLM Bartlett
  identities, observed-equals-expected Fisher information, Newton/IRLS equivalence, and
  Gaussian, Bernoulli, and Poisson realizations.
* `PaperLib.Statistics.GeneralizedLinear.workingResidual_orthogonal_at_mle`,
  `PaperLib.Statistics.GeneralizedLinear.glmDeviance_pythagorean`,
  `PaperLib.Statistics.GeneralizedLinear.legendreBregman_pythagorean`,
  `PaperLib.Statistics.GeneralizedLinear.glmDeviance_analysisOfDeviance_nested`: working-residual
  orthogonality, noncentral deviance and Legendre--Bregman Pythagorean identities, and nested
  submodel analysis of deviance.
* `PaperLib.Statistics.GeneralizedLinear.bregman_projection_inequality_convex`,
  `PaperLib.Statistics.GeneralizedLinear.exists_unique_bregman_projection_convex`: Bregman
  I-projection inequality, existence, and uniqueness on closed convex parameter subsets.
* `PaperLib.Statistics.GeneralizedLinear.gaussianGLM_ols_pythagoras`: Gaussian ordinary least
  squares Pythagorean theorem.

## References

* P. McCullagh and J. A. Nelder, *Generalized Linear Models*, 2nd ed., Monographs on Statistics and
  Applied Probability 37, Chapman & Hall, London, 1989.
* M. S. Bartlett, *Approximate confidence intervals. II. More than one unknown parameter*,
  Biometrika 40 (1953), no. 3/4, 306--317.
* O. E. Barndorff-Nielsen, *Information and Exponential Families in Statistical Theory*,
  Wiley Series in Probability and Mathematical Statistics, John Wiley & Sons, Chichester, 1978.
* S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, Cambridge,
  2004, ISBN 978-0-521-83378-3.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling 99, Springer Nature Switzerland, 2021, ISBN 978-3-030-61871-1,
  doi:10.1007/978-3-030-61871-1.

## Tags

Bartlett identity, Fisher scoring, generalized linear model, exponential family, deviance residual,
Bregman projection, Pythagorean theorem
-/

public section

noncomputable section

open Matrix MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace PaperLib.Statistics.GeneralizedLinear

/-! ### Bartlett identities, exponential-family bridge, and Fisher scoring -/

section BartlettIdentities

/-- The exponential-family score vector $S_\eta(x)_j = T(x)_j - \mathbb{E}_\eta[T(X)_j]$. -/
def expFamilyScore {𝒳 : Type*} [MeasurableSpace 𝒳] {q : ℕ} (μ : Measure 𝒳) (a : 𝒳 → ℝ)
    (T : 𝒳 → Fin q → ℝ) (η : Fin q → ℝ) (x : 𝒳) (j : Fin q) : ℝ :=
  T x j - ProbabilityTheory.expFamilyMeanParam μ a T η j

/-- Coordinatewise evaluation of `expFamilyScore`. -/
@[grind =]
theorem expFamilyScore_apply {𝒳 : Type*} [MeasurableSpace 𝒳] {q : ℕ} (μ : Measure 𝒳)
    (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ) (η : Fin q → ℝ) (x : 𝒳) (j : Fin q) :
    expFamilyScore μ a T η x j = T x j - ProbabilityTheory.expFamilyMeanParam μ a T η j := by
  rfl

/-- Measurability of `expFamilyScore` when `T` is measurable. -/
@[fun_prop]
theorem measurable_expFamilyScore {𝒳 : Type*} [MeasurableSpace 𝒳] {q : ℕ} (μ : Measure 𝒳)
    (a : 𝒳 → ℝ) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) (η : Fin q → ℝ) (j : Fin q) :
    Measurable (fun x ↦ expFamilyScore μ a T η x j) :=
  ((measurable_pi_apply j).comp hT).sub measurable_const

/-- Integrability of `expFamilyScore` under `expFamilyMeasure μ a T η`. -/
theorem integrable_expFamilyScore {𝒳 : Type*} [MeasurableSpace 𝒳] {q : ℕ}
    {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x)
    {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω)
    (hΩ_sub : Ω ⊆ ProbabilityTheory.naturalParamDomain μ a T) {η : Fin q → ℝ} (hη : η ∈ Ω)
    (j : Fin q) :
    Integrable (fun x ↦ expFamilyScore μ a T η x j)
      (ProbabilityTheory.expFamilyMeasure μ a T η) := by
  have hprob := ProbabilityTheory.isProbabilityMeasure_expFamilyMeasure ha_nn (hΩ_sub hη)
  exact (ProbabilityTheory.integrable_coord_expFamilyMeasure ha_meas ha_nn hT hΩ hΩ_sub hη j).sub
    (integrable_const _)

/-- First Bartlett identity for canonical exponential families:
$\mathbb{E}_\eta[S_\eta(X)_j] = 0$. -/
theorem expFamily_bartlett_first {𝒳 : Type*} [MeasurableSpace 𝒳] {q : ℕ}
    {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x)
    {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω)
    (hΩ_sub : Ω ⊆ ProbabilityTheory.naturalParamDomain μ a T) {η : Fin q → ℝ} (hη : η ∈ Ω)
    (j : Fin q) :
    ∫ x, expFamilyScore μ a T η x j ∂ProbabilityTheory.expFamilyMeasure μ a T η = 0 := by
  have hprob := ProbabilityTheory.isProbabilityMeasure_expFamilyMeasure ha_nn (hΩ_sub hη)
  have hi := ProbabilityTheory.integrable_coord_expFamilyMeasure ha_meas ha_nn hT hΩ hΩ_sub hη j
  simp only [expFamilyScore_apply]
  rw [integral_sub hi (integrable_const _), integral_const]
  simp [ProbabilityTheory.expFamilyMeanParam_apply]

/-- Second Bartlett identity for canonical exponential families: score covariance equals
`expFamilyCovMatrix` and equals the Hessian of `ProbabilityTheory.logPartition`. -/
theorem expFamily_bartlett_second {𝒳 : Type*} [MeasurableSpace 𝒳] {q : ℕ}
    {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x)
    {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω)
    (hΩ_sub : Ω ⊆ ProbabilityTheory.naturalParamDomain μ a T) {η : Fin q → ℝ} (hη : η ∈ Ω)
    (i j : Fin q) :
    (∫ x, expFamilyScore μ a T η x i * expFamilyScore μ a T η x j
        ∂ProbabilityTheory.expFamilyMeasure μ a T η =
      ProbabilityTheory.expFamilyCovMatrix μ a T η i j) ∧
    HasDerivAt (fun t : ℝ ↦
        fderiv ℝ (ProbabilityTheory.logPartition μ a T) (Function.update η i t) (Pi.single j 1))
      (ProbabilityTheory.expFamilyCovMatrix μ a T η i j) (η i) := by
  refine ⟨rfl, ?_⟩
  have hev : ∀ᶠ t in 𝓝 (η i),
      fderiv ℝ (ProbabilityTheory.logPartition μ a T) (Function.update η i t) (Pi.single j 1) =
        ProbabilityTheory.expFamilyMeanParam μ a T (Function.update η i t) j := by
    have hcont : Continuous (fun t : ℝ ↦ Function.update η i t) :=
      continuous_pi fun k ↦ by
        by_cases hk : k = i
        · simp only [Function.update_apply, hk, ite_true]
          exact continuous_id
        · simp only [Function.update_apply, hk, ite_false]
          exact continuous_const
    have hmem : ∀ᶠ t in 𝓝 (η i), Function.update η i t ∈ Ω :=
      hcont.continuousAt.preimage_mem_nhds
        (by simpa only [Function.update_eq_self] using hΩ.mem_nhds hη)
    filter_upwards [hmem] with t ht
    rw [(ProbabilityTheory.hasFDerivAt_logPartition ha_meas ha_nn hT hΩ hΩ_sub ht).fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
      (fun hm ↦ absurd (Finset.mem_univ j) hm)]
    simp
  exact (ProbabilityTheory.partialDeriv_expFamilyMeanParam_eq_cov
    ha_meas ha_nn hT hΩ hΩ_sub hη i j).congr_of_eventuallyEq hev

/-- Positive definiteness of the exponential-family covariance matrix under minimality. -/
theorem posDef_expFamilyCovMatrix_matrix {𝒳 : Type*} [MeasurableSpace 𝒳] {q : ℕ}
    {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x)
    {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω)
    (hΩ_sub : Ω ⊆ ProbabilityTheory.naturalParamDomain μ a T)
    (hmin : ProbabilityTheory.IsMinimalExpFamily μ a T Ω) {η : Fin q → ℝ} (hη : η ∈ Ω) :
    (Matrix.of (ProbabilityTheory.expFamilyCovMatrix μ a T η)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
      exact ProbabilityTheory.expFamilyCovMatrix_comm μ a T η j i,
    fun v hv ↦ by simpa only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum,
      star_trivial, mul_assoc] using
      ProbabilityTheory.posDef_expFamilyCovMatrix_of_minimal ha_meas ha_nn hT hΩ hΩ_sub hmin hη hv⟩

/-- Fréchet derivative of $\eta \mapsto \log p_\eta(x)$ equals the score functional when
$a(x) > 0$. -/
theorem hasFDerivAt_log_expFamilyPDFReal {𝒳 : Type*} [MeasurableSpace 𝒳] {q : ℕ}
    {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x)
    {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω)
    (hΩ_sub : Ω ⊆ ProbabilityTheory.naturalParamDomain μ a T) {η : Fin q → ℝ} (hη : η ∈ Ω)
    {x : 𝒳} (hax : 0 < a x) :
    HasFDerivAt (fun η' ↦ Real.log (ProbabilityTheory.expFamilyPDFReal μ a T η' x))
      (∑ j : Fin q, expFamilyScore μ a T η x j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) j) η := by
  have heq : (fun η' ↦ Real.log (ProbabilityTheory.expFamilyPDFReal μ a T η' x)) =
      fun η' ↦ Real.log (a x) + (∑ j : Fin q, η' j * T x j) -
        ProbabilityTheory.logPartition μ a T η' := funext fun η' ↦ by
    rw [ProbabilityTheory.expFamilyPDFReal_apply, Real.log_mul hax.ne' (Real.exp_pos _).ne',
      Real.log_exp]
    ring
  rw [heq]
  have hlin : HasFDerivAt (fun η' : Fin q → ℝ ↦ Real.log (a x) + ∑ j : Fin q, η' j * T x j)
      (∑ j : Fin q, T x j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) j) η := by
    rw [show (fun η' : Fin q → ℝ ↦ Real.log (a x) + ∑ j : Fin q, η' j * T x j) =
        fun η' ↦ Real.log (a x) + (∑ j : Fin q, T x j •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) j) η' from
      funext fun η' ↦ by simp [mul_comm]]
    exact (ContinuousLinearMap.hasFDerivAt _).const_add (Real.log (a x))
  refine (hlin.sub (ProbabilityTheory.hasFDerivAt_logPartition ha_meas ha_nn hT hΩ hΩ_sub hη))
    |>.congr_fderiv ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ext v; simp [expFamilyScore_apply, sub_mul]

/-- Moment-model conditions for a canonical GLM at $\beta$: square-integrable observations $Y_i$
with $\mathbb{E}[Y_i] = \mu((X\beta)_i)$ and $\mathrm{Cov}(Y_i, Y_j) =
  \delta_{ij}\varphi V((X\beta)_i)$. -/
def HasGLMMoments {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    (P : Measure Ω) (m : CanonicalGLM) (X : Matrix ι κ ℝ) (Y : ι → Ω → ℝ) (β : κ → ℝ) :
    Prop :=
  IsProbabilityMeasure P ∧ (∀ i : ι, Integrable (Y i) P) ∧
    (∀ i j : ι, Integrable (fun ω ↦ Y i ω * Y j ω) P) ∧
    (∀ i : ι, ∫ ω, Y i ω ∂P = m.meanFn ((X *ᵥ β) i)) ∧
    (∀ i j : ι,
      ∫ ω, (Y i ω - ∫ ω', Y i ω' ∂P) * (Y j ω - ∫ ω', Y j ω' ∂P) ∂P =
        @ite ℝ (i = j) (Classical.propDecidable (i = j))
          (m.dispersion * m.varFn ((X *ᵥ β) i)) 0)

/-- Equivalence characterization for `HasGLMMoments`. -/
theorem hasGLMMoments_iff {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    (P : Measure Ω) (m : CanonicalGLM) (X : Matrix ι κ ℝ) (Y : ι → Ω → ℝ) (β : κ → ℝ) :
    HasGLMMoments P m X Y β ↔
      IsProbabilityMeasure P ∧ (∀ i : ι, Integrable (Y i) P) ∧
      (∀ i j : ι, Integrable (fun ω ↦ Y i ω * Y j ω) P) ∧
      (∀ i : ι, ∫ ω, Y i ω ∂P = m.meanFn ((X *ᵥ β) i)) ∧
      (∀ i j : ι,
        ∫ ω, (Y i ω - ∫ ω', Y i ω' ∂P) * (Y j ω - ∫ ω', Y j ω' ∂P) ∂P =
          @ite ℝ (i = j) (Classical.propDecidable (i = j))
            (m.dispersion * m.varFn ((X *ᵥ β) i)) 0) :=
  Iff.rfl

/-- Extracting `IsProbabilityMeasure` from `HasGLMMoments`. -/
theorem HasGLMMoments.isProbability {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} {m : CanonicalGLM} {X : Matrix ι κ ℝ} {Y : ι → Ω → ℝ} {β : κ → ℝ}
    (h : HasGLMMoments P m X Y β) : IsProbabilityMeasure P :=
  h.1

/-- Extracting observation integrability from `HasGLMMoments`. -/
theorem HasGLMMoments.integrable_obs {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} {m : CanonicalGLM} {X : Matrix ι κ ℝ} {Y : ι → Ω → ℝ} {β : κ → ℝ}
    (h : HasGLMMoments P m X Y β) (i : ι) : Integrable (Y i) P :=
  h.2.1 i

/-- Extracting pairwise product integrability from `HasGLMMoments`. -/
theorem HasGLMMoments.integrable_prod {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} {m : CanonicalGLM} {X : Matrix ι κ ℝ} {Y : ι → Ω → ℝ} {β : κ → ℝ}
    (h : HasGLMMoments P m X Y β) (i j : ι) : Integrable (fun ω ↦ Y i ω * Y j ω) P :=
  h.2.2.1 i j

/-- Extracting coordinate mean identity from `HasGLMMoments`. -/
theorem HasGLMMoments.mean_eq {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} {m : CanonicalGLM} {X : Matrix ι κ ℝ} {Y : ι → Ω → ℝ} {β : κ → ℝ}
    (h : HasGLMMoments P m X Y β) (i : ι) : ∫ ω, Y i ω ∂P = m.meanFn ((X *ᵥ β) i) :=
  h.2.2.2.1 i

/-- Extracting coordinate covariance identity from `HasGLMMoments`. -/
theorem HasGLMMoments.cov_eq {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} {m : CanonicalGLM} {X : Matrix ι κ ℝ} {Y : ι → Ω → ℝ} {β : κ → ℝ}
    (h : HasGLMMoments P m X Y β) (i j : ι) :
    ∫ ω, (Y i ω - ∫ ω', Y i ω' ∂P) * (Y j ω - ∫ ω', Y j ω' ∂P) ∂P =
      @ite ℝ (i = j) (Classical.propDecidable (i = j))
        (m.dispersion * m.varFn ((X *ᵥ β) i)) 0 :=
  h.2.2.2.2 i j

/-- Extracting coordinate variance identity from `HasGLMMoments`. -/
theorem HasGLMMoments.cov_eq_self {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} {m : CanonicalGLM} {X : Matrix ι κ ℝ} {Y : ι → Ω → ℝ} {β : κ → ℝ}
    (h : HasGLMMoments P m X Y β) (i : ι) :
    ∫ ω, (Y i ω - ∫ ω', Y i ω' ∂P) ^ 2 ∂P = m.dispersion * m.varFn ((X *ᵥ β) i) := by
  simpa only [sq, ite_true] using h.cov_eq i i

/-- Extracting off-diagonal zero covariance from `HasGLMMoments`. -/
theorem HasGLMMoments.cov_eq_of_ne {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} {m : CanonicalGLM} {X : Matrix ι κ ℝ} {Y : ι → Ω → ℝ} {β : κ → ℝ}
    (h : HasGLMMoments P m X Y β) {i j : ι} (hij : i ≠ j) :
    ∫ ω, (Y i ω - ∫ ω', Y i ω' ∂P) * (Y j ω - ∫ ω', Y j ω' ∂P) ∂P = 0 := by
  simpa only [hij, ite_false] using h.cov_eq i j

/-- Constructing `HasGLMMoments` from independent square-integrable coordinate observations. -/
theorem HasGLMMoments.of_iIndepFun {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P] (m : CanonicalGLM) (X : Matrix ι κ ℝ)
    {Y : ι → Ω → ℝ} (β : κ → ℝ) (hindep : ProbabilityTheory.iIndepFun Y P)
    (hL2 : ∀ i : ι, MemLp (Y i) 2 P)
    (hmean : ∀ i : ι, ∫ ω, Y i ω ∂P = m.meanFn ((X *ᵥ β) i))
    (hvar : ∀ i : ι, ∫ ω, (Y i ω - ∫ ω', Y i ω' ∂P) ^ 2 ∂P =
      m.dispersion * m.varFn ((X *ᵥ β) i)) :
    HasGLMMoments P m X Y β := by
  classical
  refine ⟨‹IsProbabilityMeasure P›, fun i ↦ (hL2 i).integrable one_le_two,
    fun i j ↦ (hL2 i).integrable_mul (hL2 j), hmean, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, ← sq]
    exact hvar i
  · simp only [hij, ite_false]
    set μi := ∫ ω', Y i ω' ∂P
    set μj := ∫ ω', Y j ω' ∂P
    have hm : ∀ c : ℝ, Measurable (fun x : ℝ ↦ x - c) := fun c ↦ measurable_id.sub_const c
    have hsub_ind := (hindep.indepFun hij).comp (hm μi) (hm μj)
    have hi := ((hL2 i).integrable one_le_two).aestronglyMeasurable.sub
      (aestronglyMeasurable_const (b := μi))
    have hj := ((hL2 j).integrable one_le_two).aestronglyMeasurable.sub
      (aestronglyMeasurable_const (b := μj))
    have hprod_rw : (fun ω : Ω ↦ (Y i ω - μi) * (Y j ω - μj)) =
        ((fun x : ℝ ↦ x - μi) ∘ Y i) * ((fun x : ℝ ↦ x - μj) ∘ Y j) := rfl
    rw [hprod_rw, hsub_ind.integral_mul_eq_mul_integral hi hj]
    dsimp only [Function.comp_apply]
    rw [integral_sub ((hL2 i).integrable one_le_two) (integrable_const _), integral_const]
    simp [μi]

/-- First Bartlett identity for canonical GLMs: $\mathbb{E}[U(\beta)] = 0$. -/
theorem glm_bartlett_first {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {P : Measure Ω} {m : CanonicalGLM} {X : Matrix ι κ ℝ} {Y : ι → Ω → ℝ} {β : κ → ℝ}
    (hmod : HasGLMMoments P m X Y β) (k : κ) :
    Integrable (fun ω ↦ m.score X (fun i ↦ Y i ω) β k) P ∧
      ∫ ω, m.score X (fun i ↦ Y i ω) β k ∂P = 0 := by
  have hprob := hmod.isProbability
  have hscore_eq : ∀ ω : Ω, m.score X (fun i ↦ Y i ω) β k =
      m.dispersion⁻¹ * ∑ i : ι, X i k * (Y i ω - m.meanFn ((X *ᵥ β) i)) := fun ω ↦ by
    simp [CanonicalGLM.score_def, Matrix.mulVec, dotProduct]
  simp_rw [hscore_eq]
  have hint_i : ∀ i : ι, Integrable (fun ω ↦ X i k * (Y i ω - m.meanFn ((X *ᵥ β) i))) P :=
    fun i ↦ ((hmod.integrable_obs i).sub (integrable_const _)).const_mul _
  refine ⟨(integrable_finsetSum Finset.univ fun i _ ↦ hint_i i).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  have hzero : ∀ i : ι, ∫ ω, X i k * (Y i ω - m.meanFn ((X *ᵥ β) i)) ∂P = 0 := fun i ↦ by
    rw [integral_const_mul, integral_sub (hmod.integrable_obs i) (integrable_const _),
      integral_const, hmod.mean_eq i]
    simp
  simp [hzero]

/-- Second Bartlett identity for canonical GLMs:
$\mathrm{Cov}(U(\beta)) = \varphi^{-1} X^{\top} W X$. -/
theorem glm_bartlett_second {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [Fintype κ] {P : Measure Ω} {m : CanonicalGLM} {X : Matrix ι κ ℝ} {Y : ι → Ω → ℝ}
    {β : κ → ℝ} (hmod : HasGLMMoments P m X Y β) (k ℓ : κ) :
    ∫ ω, m.score X (fun i ↦ Y i ω) β k * m.score X (fun i ↦ Y i ω) β ℓ ∂P =
      m.scaledFisherInfo X β k ℓ := by
  have hprob := hmod.isProbability
  -- Step 1: Center each coordinate of the score vector using `hmod.mean_eq`.
  have hscore_eq : ∀ (r : κ) (ω : Ω), m.score X (fun i ↦ Y i ω) β r =
      m.dispersion⁻¹ * ∑ i : ι, X i r * (Y i ω - ∫ ω', Y i ω' ∂P) := fun r ω ↦ by
    rw [CanonicalGLM.score_def, Pi.smul_apply, smul_eq_mul]
    congr 1
    change ∑ i : ι, Xᵀ r i * (Y i ω - m.meanVec (X *ᵥ β) i) = _
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_apply, CanonicalGLM.meanVec_apply, hmod.mean_eq i]
  have hprod_int : ∀ i j : ι, Integrable (fun ω ↦ (X i k * (Y i ω - ∫ ω', Y i ω' ∂P)) *
      (X j ℓ * (Y j ω - ∫ ω', Y j ω' ∂P))) P := fun i j ↦ by
    set μi := ∫ ω', Y i ω' ∂P
    set μj := ∫ ω', Y j ω' ∂P
    rw [show (fun ω ↦ (X i k * (Y i ω - μi)) * (X j ℓ * (Y j ω - μj))) =
        fun ω ↦ (X i k * X j ℓ) * (Y i ω * Y j ω - μi * Y j ω - μj * Y i ω + μi * μj) from
      funext fun _ ↦ by ring]
    exact ((((hmod.integrable_prod i j).sub ((hmod.integrable_obs j).const_mul _)).sub
      ((hmod.integrable_obs i).const_mul _)).add (integrable_const _)).const_mul _
  -- Step 2: Expand the product integral into pairwise covariances and collapse diagonal terms.
  have hprod_eq : ∀ ω : Ω,
      m.score X (fun i ↦ Y i ω) β k * m.score X (fun i ↦ Y i ω) β ℓ =
        (m.dispersion⁻¹) ^ 2 * ∑ i : ι, ∑ j : ι,
          (X i k * (Y i ω - ∫ ω', Y i ω' ∂P)) * (X j ℓ * (Y j ω - ∫ ω', Y j ω' ∂P)) :=
    fun ω ↦ by rw [hscore_eq k ω, hscore_eq ℓ ω, mul_mul_mul_comm, ← sq, Fintype.sum_mul_sum]
  simp_rw [hprod_eq]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hprod_int i j]
  have hsum_inner : ∀ i : ι,
      (∫ ω, ∑ j : ι, (X i k * (Y i ω - ∫ ω', Y i ω' ∂P)) *
        (X j ℓ * (Y j ω - ∫ ω', Y j ω' ∂P)) ∂P) =
      ∑ j : ι, ∫ ω, (X i k * (Y i ω - ∫ ω', Y i ω' ∂P)) *
        (X j ℓ * (Y j ω - ∫ ω', Y j ω' ∂P)) ∂P :=
    fun i ↦ integral_finsetSum Finset.univ fun j _ ↦ hprod_int i j
  simp_rw [hsum_inner]
  have hsum_eq : ∑ i : ι, ∑ j : ι, ∫ ω,
        (X i k * (Y i ω - ∫ ω', Y i ω' ∂P)) * (X j ℓ * (Y j ω - ∫ ω', Y j ω' ∂P)) ∂P =
      ∑ i : ι, X i k * X i ℓ * (m.dispersion * m.varFn ((X *ᵥ β) i)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hre : ∀ j : ι,
          (∫ ω, (X i k * (Y i ω - ∫ ω', Y i ω' ∂P)) *
            (X j ℓ * (Y j ω - ∫ ω', Y j ω' ∂P)) ∂P) =
          if i = j then (X i k * X j ℓ) * (m.dispersion * m.varFn ((X *ᵥ β) i)) else 0 :=
        fun j ↦ by
          rw [show (fun ω ↦ (X i k * (Y i ω - ∫ ω', Y i ω' ∂P)) *
                (X j ℓ * (Y j ω - ∫ ω', Y j ω' ∂P))) =
              fun ω ↦ (X i k * X j ℓ) *
                ((Y i ω - ∫ ω', Y i ω' ∂P) * (Y j ω - ∫ ω', Y j ω' ∂P)) from
            funext fun _ ↦ by ring]
          rw [integral_const_mul, hmod.cov_eq i j]
          by_cases hij : i = j <;> simp [hij]
      simp_rw [hre]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
        (fun hm ↦ absurd (Finset.mem_univ i) hm)]
      simp [mul_assoc]
  -- Step 3: Match the diagonal sum against `m.scaledFisherInfo X β k ℓ`.
  rw [hsum_eq, CanonicalGLM.scaledFisherInfo_def, CanonicalGLM.fisherInfo_def,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
    CanonicalGLM.varVec_apply, mul_ite, mul_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i
    (fun j _ hji ↦ by
      by_cases hij : j = i
      · exact absurd hij hji
      · simp [hij])
    (fun hm ↦ absurd (Finset.mem_univ i) hm)]
  simp only [inv_pow, ↓reduceIte]
  have hd := m.dispersion_ne_zero
  calc (m.dispersion ^ 2)⁻¹ * (X i k * X i ℓ * (m.dispersion * m.varFn ((X *ᵥ β) i)))
      = (m.dispersion⁻¹ * (m.dispersion⁻¹ * m.dispersion)) *
          (X i k * m.varFn ((X *ᵥ β) i) * X i ℓ) := by rw [sq, mul_inv]; ring
    _ = m.dispersion⁻¹ * (X i k * m.varFn ((X *ᵥ β) i) * X i ℓ) := by
          rw [inv_mul_cancel₀ hd, mul_one]

/-- Observed information equals expected Fisher information: derivative of `-m.score X y` equals
`m.scaledFisherInfo X β`, independently of `y`. -/
theorem hasFDerivAt_neg_score_eq_scaledFisherInfo {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    HasFDerivAt (fun w : κ → ℝ ↦ -(m.score X y w))
      (Matrix.toLin' (m.scaledFisherInfo X β)).toContinuousLinearMap β := by
  have hfn : (fun w : κ → ℝ ↦ -(m.score X y w)) =
      fun w ↦ m.dispersion⁻¹ • m.negLogLikGrad X y w :=
    funext fun w ↦ by rw [CanonicalGLM.score_eq_neg_scaled_negLogLikGrad, neg_neg]
  rw [hfn]
  refine ((hasFDerivAt_negLogLikGrad m X y β).const_smul m.dispersion⁻¹).congr_fderiv ?_
  ext h k
  simp [CanonicalGLM.scaledFisherInfo_def, Matrix.toLin'_apply]

/-- Derivative of `m.score X y` equals the negative scaled Fisher information operator. -/
theorem hasFDerivAt_score_eq_neg_scaledFisherInfo {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    HasFDerivAt (m.score X y)
      (-(Matrix.toLin' (m.scaledFisherInfo X β)).toContinuousLinearMap) β := by
  have hfn : m.score X y = fun w ↦ -(-(m.score X y w)) := funext fun w ↦ (neg_neg _).symm
  rw [hfn]
  exact (hasFDerivAt_neg_score_eq_scaledFisherInfo m X y β).neg

/-! ### Concrete exponential-family and GLM Bartlett realizations -/

private lemma expFamily1D_mean_cov_of_logPartition {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x)
    {T : 𝒳 → Fin 1 → ℝ} (hT : Measurable T) (m : CanonicalGLM)
    (hdom : ProbabilityTheory.naturalParamDomain μ a T = Set.univ)
    (hlog : ∀ η : Fin 1 → ℝ, ProbabilityTheory.logPartition μ a T η = m.logPartition (η 0))
    (η : Fin 1 → ℝ) :
    ProbabilityTheory.expFamilyMeanParam μ a T η 0 = m.meanFn (η 0) ∧
      ProbabilityTheory.expFamilyCovMatrix μ a T η 0 0 = m.varFn (η 0) := by
  have hmean : ∀ η' : Fin 1 → ℝ,
      ProbabilityTheory.expFamilyMeanParam μ a T η' 0 = m.meanFn (η' 0) := fun η' ↦ by
    have h1 := ProbabilityTheory.partialDeriv_logPartition_eq_meanParam ha_meas ha_nn hT
      isOpen_univ (by rw [hdom]) (Set.mem_univ η') 0
    have heq : (fun t : ℝ ↦ ProbabilityTheory.logPartition μ a T (Function.update η' 0 t)) =
        m.logPartition := funext fun t ↦ by rw [hlog, Function.update_self]
    rw [heq] at h1
    exact h1.unique (hasDerivAt_logPartition m (η' 0))
  refine ⟨hmean η, ?_⟩
  have h2 := ProbabilityTheory.partialDeriv_expFamilyMeanParam_eq_cov ha_meas ha_nn hT
    isOpen_univ (by rw [hdom]) (Set.mem_univ η) 0 0
  have heq2 : (fun t : ℝ ↦ ProbabilityTheory.expFamilyMeanParam μ a T
      (Function.update η 0 t) 0) = m.meanFn := funext fun t ↦ by rw [hmean, Function.update_self]
  rw [heq2] at h2
  exact h2.unique (hasDerivAt_meanFn m (η 0))

private lemma expFamilyMeasure_count_singleton_ne_zero {𝒳 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] {a : 𝒳 → ℝ} {T : 𝒳 → Fin 1 → ℝ} {η : Fin 1 → ℝ} {x : 𝒳}
    (hax : 0 < a x) :
    ProbabilityTheory.expFamilyMeasure Measure.count a T η {x} ≠ 0 := by
  rw [ProbabilityTheory.expFamilyMeasure_def, withDensity_apply _ (measurableSet_singleton x),
    ← lintegral_indicator (measurableSet_singleton x), lintegral_count,
    tsum_eq_single x (fun y hy ↦ by simp [hy])]
  simp only [Set.indicator_of_mem (Set.mem_singleton x), ne_eq, ENNReal.ofReal_eq_zero, not_le]
  rw [ProbabilityTheory.expFamilyPDFReal_apply]
  exact mul_pos hax (Real.exp_pos _)

/-- Carrier function $a(b) = 1$ on `Bool` for the Bernoulli exponential family. -/
def bernoulliExpCarrier (_ : Bool) : ℝ := 1

/-- Evaluation of `bernoulliExpCarrier`. -/
@[grind =]
theorem bernoulliExpCarrier_apply (b : Bool) : bernoulliExpCarrier b = 1 := by rfl

/-- Positivity of `bernoulliExpCarrier`. -/
theorem bernoulliExpCarrier_pos (b : Bool) : 0 < bernoulliExpCarrier b := by
  rw [bernoulliExpCarrier_apply]
  exact zero_lt_one

/-- Nonnegativity of `bernoulliExpCarrier`. -/
theorem bernoulliExpCarrier_nonneg (b : Bool) : 0 ≤ bernoulliExpCarrier b :=
  (bernoulliExpCarrier_pos b).le

/-- Sufficient statistic $T(b) = \mathbf{1}_{b = \mathrm{true}}$ for the Bernoulli family. -/
def bernoulliExpStat (b : Bool) (_ : Fin 1) : ℝ := if b then 1 else 0

/-- Evaluation of `bernoulliExpStat`. -/
@[grind =]
theorem bernoulliExpStat_apply (b : Bool) (j : Fin 1) :
    bernoulliExpStat b j = if b then 1 else 0 := by rfl

/-- The natural parameter domain of the Bernoulli exponential family is `Set.univ`. -/
theorem naturalParamDomain_bernoulliExp :
    ProbabilityTheory.naturalParamDomain Measure.count bernoulliExpCarrier bernoulliExpStat =
      Set.univ := by
  ext η
  simp only [ProbabilityTheory.mem_naturalParamDomain_iff, Set.mem_univ, iff_true]
  refine ⟨Integrable.of_finite, ?_⟩
  rw [ProbabilityTheory.partitionFn_apply, integral_count, Fintype.sum_bool]
  simp only [ProbabilityTheory.expFamilyIntegrand_apply, bernoulliExpCarrier_apply,
    bernoulliExpStat_apply, Fin.sum_univ_one, Fin.isValue, Bool.false_eq_true, ↓reduceIte,
    mul_zero, Real.exp_zero, mul_one, one_mul]
  positivity

/-- Log-partition equality connecting the Bernoulli exponential family to `logisticCanonicalGLM`. -/
theorem logPartition_bernoulliExp (η : Fin 1 → ℝ) :
    ProbabilityTheory.logPartition Measure.count bernoulliExpCarrier bernoulliExpStat η =
      logisticCanonicalGLM.logPartition (η 0) := by
  rw [ProbabilityTheory.logPartition_apply, ProbabilityTheory.partitionFn_apply,
    integral_count, Fintype.sum_bool]
  simp [ProbabilityTheory.expFamilyIntegrand_apply, bernoulliExpCarrier_apply,
    bernoulliExpStat_apply, add_comm]

/-- Mean parameter equality for the Bernoulli exponential family. -/
theorem expFamilyMeanParam_bernoulliExp (η : Fin 1 → ℝ) (j : Fin 1) :
    ProbabilityTheory.expFamilyMeanParam Measure.count bernoulliExpCarrier bernoulliExpStat η j =
      logisticCanonicalGLM.meanFn (η 0) := by
  rw [Fin.eq_zero j]
  exact (expFamily1D_mean_cov_of_logPartition (measurable_of_finite _) bernoulliExpCarrier_nonneg
    (measurable_of_finite _) logisticCanonicalGLM naturalParamDomain_bernoulliExp
    logPartition_bernoulliExp η).1

/-- Covariance matrix equality for the Bernoulli exponential family. -/
theorem expFamilyCovMatrix_bernoulliExp (η : Fin 1 → ℝ) (i j : Fin 1) :
    ProbabilityTheory.expFamilyCovMatrix Measure.count bernoulliExpCarrier bernoulliExpStat η i j =
      logisticCanonicalGLM.varFn (η 0) := by
  rw [Fin.eq_zero i, Fin.eq_zero j]
  exact (expFamily1D_mean_cov_of_logPartition (measurable_of_finite _) bernoulliExpCarrier_nonneg
    (measurable_of_finite _) logisticCanonicalGLM naturalParamDomain_bernoulliExp
    logPartition_bernoulliExp η).2

/-- Minimality of the Bernoulli exponential family on `Set.univ`. -/
theorem isMinimalExpFamily_bernoulliExp :
    ProbabilityTheory.IsMinimalExpFamily Measure.count bernoulliExpCarrier bernoulliExpStat
      Set.univ := by
  intro η _ y ⟨c, hc⟩
  rw [ae_iff_of_countable] at hc
  have h0 := hc false (expFamilyMeasure_count_singleton_ne_zero (bernoulliExpCarrier_pos false))
  have h1 := hc true (expFamilyMeasure_count_singleton_ne_zero (bernoulliExpCarrier_pos true))
  simp only [Fin.sum_univ_one, Fin.isValue, bernoulliExpStat_apply, Bool.false_eq_true, ↓reduceIte,
    mul_zero, mul_one] at h0 h1
  ext j
  rw [Fin.eq_zero j, Pi.zero_apply]
  linarith

/-- Carrier function $a(n) = (n!)^{-1}$ on `ℕ` for the Poisson exponential family. -/
def poissonExpCarrier (n : ℕ) : ℝ := (n.factorial : ℝ)⁻¹

/-- Evaluation of `poissonExpCarrier`. -/
@[grind =]
theorem poissonExpCarrier_apply (n : ℕ) : poissonExpCarrier n = (n.factorial : ℝ)⁻¹ := by rfl

/-- Positivity of `poissonExpCarrier`. -/
theorem poissonExpCarrier_pos (n : ℕ) : 0 < poissonExpCarrier n := by
  rw [poissonExpCarrier_apply]
  positivity

/-- Nonnegativity of `poissonExpCarrier`. -/
theorem poissonExpCarrier_nonneg (n : ℕ) : 0 ≤ poissonExpCarrier n :=
  (poissonExpCarrier_pos n).le

/-- Sufficient statistic $T(n) = n$ for the Poisson exponential family. -/
def poissonExpStat (n : ℕ) (_ : Fin 1) : ℝ := (n : ℝ)

/-- Evaluation of `poissonExpStat`. -/
@[grind =]
theorem poissonExpStat_apply (n : ℕ) (j : Fin 1) : poissonExpStat n j = (n : ℝ) := by rfl

private lemma poissonExpIntegrand_eq (η : Fin 1 → ℝ) (n : ℕ) :
    ProbabilityTheory.expFamilyIntegrand poissonExpCarrier poissonExpStat η n =
      (Real.exp (η 0)) ^ n / (n.factorial : ℝ) := by
  rw [ProbabilityTheory.expFamilyIntegrand_apply, poissonExpCarrier_apply]
  simp_rw [poissonExpStat_apply]
  rw [Fin.sum_univ_one, mul_comm (η 0) (n : ℝ), Real.exp_nat_mul, div_eq_mul_inv, mul_comm]

private lemma partitionFn_poissonExp_eq (η : Fin 1 → ℝ) :
    Integrable (ProbabilityTheory.expFamilyIntegrand poissonExpCarrier poissonExpStat η)
        Measure.count ∧
      ProbabilityTheory.partitionFn Measure.count poissonExpCarrier poissonExpStat η =
        Real.exp (Real.exp (η 0)) := by
  have hs : Summable
      (fun n : ℕ ↦ ProbabilityTheory.expFamilyIntegrand poissonExpCarrier poissonExpStat η n) := by
    simp_rw [poissonExpIntegrand_eq]
    exact Real.summable_pow_div_factorial (Real.exp (η 0))
  have hint : Integrable
      (ProbabilityTheory.expFamilyIntegrand poissonExpCarrier poissonExpStat η) Measure.count :=
    integrable_count_iff.mpr (hs.congr fun n ↦
      (Real.norm_of_nonneg (ProbabilityTheory.expFamilyIntegrand_nonneg
        (poissonExpCarrier_nonneg n))).symm)
  refine ⟨hint, ?_⟩
  rw [ProbabilityTheory.partitionFn_apply, integral_countable hint]
  have hterm : ∀ n : ℕ, (Measure.count.real {n}) •
      ProbabilityTheory.expFamilyIntegrand poissonExpCarrier poissonExpStat η n =
      (Real.exp (η 0)) ^ n / (n.factorial : ℝ) := fun n ↦ by
    simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
      poissonExpIntegrand_eq]
  simp_rw [hterm, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- The natural parameter domain of the Poisson exponential family is `Set.univ`. -/
theorem naturalParamDomain_poissonExp :
    ProbabilityTheory.naturalParamDomain Measure.count poissonExpCarrier poissonExpStat =
      Set.univ := by
  ext η
  simp only [ProbabilityTheory.mem_naturalParamDomain_iff, Set.mem_univ, iff_true]
  obtain ⟨hint, hZ⟩ := partitionFn_poissonExp_eq η
  exact ⟨hint, hZ.symm ▸ Real.exp_pos _⟩

/-- Log-partition equality connecting the Poisson exponential family to `poissonCanonicalGLM`. -/
theorem logPartition_poissonExp (η : Fin 1 → ℝ) :
    ProbabilityTheory.logPartition Measure.count poissonExpCarrier poissonExpStat η =
      poissonCanonicalGLM.logPartition (η 0) := by
  rw [ProbabilityTheory.logPartition_apply, (partitionFn_poissonExp_eq η).2, Real.log_exp,
    poissonCanonicalGLM_logPartition]

/-- Mean parameter equality for the Poisson exponential family. -/
theorem expFamilyMeanParam_poissonExp (η : Fin 1 → ℝ) (j : Fin 1) :
    ProbabilityTheory.expFamilyMeanParam Measure.count poissonExpCarrier poissonExpStat η j =
      poissonCanonicalGLM.meanFn (η 0) := by
  rw [Fin.eq_zero j]
  exact (expFamily1D_mean_cov_of_logPartition (measurable_of_countable _)
    poissonExpCarrier_nonneg (measurable_of_countable _)
    poissonCanonicalGLM naturalParamDomain_poissonExp logPartition_poissonExp η).1

/-- Covariance matrix equality for the Poisson exponential family. -/
theorem expFamilyCovMatrix_poissonExp (η : Fin 1 → ℝ) (i j : Fin 1) :
    ProbabilityTheory.expFamilyCovMatrix Measure.count poissonExpCarrier poissonExpStat η i j =
      poissonCanonicalGLM.varFn (η 0) := by
  rw [Fin.eq_zero i, Fin.eq_zero j]
  exact (expFamily1D_mean_cov_of_logPartition (measurable_of_countable _)
    poissonExpCarrier_nonneg (measurable_of_countable _)
    poissonCanonicalGLM naturalParamDomain_poissonExp logPartition_poissonExp η).2

/-- Minimality of the Poisson exponential family on `Set.univ`. -/
theorem isMinimalExpFamily_poissonExp :
    ProbabilityTheory.IsMinimalExpFamily Measure.count poissonExpCarrier poissonExpStat
      Set.univ := by
  intro η _ y ⟨c, hc⟩
  rw [ae_iff_of_countable] at hc
  have h0 := hc 0 (expFamilyMeasure_count_singleton_ne_zero (poissonExpCarrier_pos 0))
  have h1 := hc 1 (expFamilyMeasure_count_singleton_ne_zero (poissonExpCarrier_pos 1))
  simp only [Fin.sum_univ_one, Fin.isValue, poissonExpStat_apply, Nat.cast_zero, mul_zero,
    Nat.cast_one, mul_one] at h0 h1
  ext j
  rw [Fin.eq_zero j, Pi.zero_apply]
  linarith

/-- Product of independent univariate Gaussian measures with mean $(X\beta)_i$ and unit variance
satisfies `HasGLMMoments` for `gaussianCanonicalGLM`. -/
theorem hasGLMMoments_gaussian {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (β : κ → ℝ) :
    HasGLMMoments
      (Measure.pi fun i : ι ↦ ProbabilityTheory.gaussianReal ((X *ᵥ β) i)
        ⟨gaussianCanonicalGLM.dispersion, gaussianCanonicalGLM.dispersion_pos.le⟩)
      gaussianCanonicalGLM X (fun i ω ↦ ω i) β := by
  set φ : ℝ≥0 := ⟨gaussianCanonicalGLM.dispersion, gaussianCanonicalGLM.dispersion_pos.le⟩
  set ν : ι → Measure ℝ := fun i ↦ ProbabilityTheory.gaussianReal ((X *ᵥ β) i) φ
  have hindep : ProbabilityTheory.iIndepFun (fun (i : ι) (ω : ι → ℝ) ↦ ω i) (Measure.pi ν) :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ x ↦ x) fun _ ↦ measurable_id.aemeasurable
  have hmean : ∀ i : ι, ∫ ω, ω i ∂Measure.pi ν = gaussianCanonicalGLM.meanFn ((X *ᵥ β) i) :=
    fun i ↦ by
      have hcomp : ∫ ω, ω i ∂Measure.pi ν = ∫ x, x ∂ν i := by
        have h := (integral_map (μ := Measure.pi ν) (measurable_pi_apply i).aemeasurable
          measurable_id.aestronglyMeasurable).symm
        rwa [(measurePreserving_eval ν i).map_eq] at h
      rw [hcomp, ProbabilityTheory.integral_id_gaussianReal, gaussianCanonicalGLM_meanFn]
  refine HasGLMMoments.of_iIndepFun gaussianCanonicalGLM X β hindep
    (fun i ↦ (ProbabilityTheory.memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval ν i)) hmean fun i ↦ ?_
  rw [hmean i, gaussianCanonicalGLM_meanFn]
  have hsm : StronglyMeasurable (fun x : ℝ ↦ (x - (X *ᵥ β) i) ^ 2) :=
    ((continuous_id.sub continuous_const).pow 2).stronglyMeasurable
  have hcomp : ∫ ω, (ω i - (X *ᵥ β) i) ^ 2 ∂Measure.pi ν =
      ∫ x, (x - (X *ᵥ β) i) ^ 2 ∂ν i := by
    have h := (integral_map (μ := Measure.pi ν) (measurable_pi_apply i).aemeasurable
      hsm.aestronglyMeasurable).symm
    rwa [(measurePreserving_eval ν i).map_eq] at h
  rw [hcomp]
  have hv := ProbabilityTheory.variance_fun_id_gaussianReal (μ := (X *ᵥ β) i) (v := φ)
  rw [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable,
    ProbabilityTheory.integral_id_gaussianReal] at hv
  rw [gaussianCanonicalGLM_varFn, mul_one, hv]
  rfl

/-- Headline Bartlett identities and Fisher scoring theorem packaging exponential-family and GLM
Bartlett identities, observed = expected Fisher information, Newton--Raphson / IRLS equivalence,
and Gaussian, Bernoulli, and Poisson realizations. -/
theorem glmScore_fisherInformation_bartlett.{u, v, w} :
    (∀ {𝒳 : Type u} [MeasurableSpace 𝒳] {q : ℕ} {μ : Measure 𝒳} {a : 𝒳 → ℝ},
      Measurable a → (∀ x, 0 ≤ a x) → ∀ {T : 𝒳 → Fin q → ℝ}, Measurable T →
      ∀ {Ω : Set (Fin q → ℝ)}, IsOpen Ω →
      Ω ⊆ ProbabilityTheory.naturalParamDomain μ a T →
      ∀ {η : Fin q → ℝ}, η ∈ Ω → ∀ i j : Fin q,
      ∫ x, expFamilyScore μ a T η x j ∂ProbabilityTheory.expFamilyMeasure μ a T η = 0 ∧
      ∫ x, expFamilyScore μ a T η x i * expFamilyScore μ a T η x j
          ∂ProbabilityTheory.expFamilyMeasure μ a T η =
        ProbabilityTheory.expFamilyCovMatrix μ a T η i j ∧
      HasDerivAt (fun t : ℝ ↦
          fderiv ℝ (ProbabilityTheory.logPartition μ a T) (Function.update η i t) (Pi.single j 1))
        (ProbabilityTheory.expFamilyCovMatrix μ a T η i j) (η i)) ∧
    (∀ {Ω : Type u} {ι : Type v} {κ : Type w} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
      [Fintype κ] [DecidableEq κ] {P : Measure Ω} {m : CanonicalGLM} {X : Matrix ι κ ℝ}
      {Y : ι → Ω → ℝ} {β : κ → ℝ}, HasGLMMoments P m X Y β →
      (∀ k : κ, ∫ ω, m.score X (fun i ↦ Y i ω) β k ∂P = 0) ∧
      (∀ k ℓ : κ, ∫ ω, m.score X (fun i ↦ Y i ω) β k * m.score X (fun i ↦ Y i ω) β ℓ ∂P =
        m.scaledFisherInfo X β k ℓ) ∧
      (∀ y : ι → ℝ, HasFDerivAt (fun w : κ → ℝ ↦ -(m.score X y w))
        (Matrix.toLin' (m.scaledFisherInfo X β)).toContinuousLinearMap β)) ∧
    (∀ {ι : Type v} {κ : Type w} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ),
      (∀ i : ι, m.varFn ((X *ᵥ β) i) ≠ 0) → (m.fisherInfo X β).PosDef →
      m.irlsStep X y β = m.newtonStep X y β ∧
      m.newtonStep X y β = β + (m.scaledFisherInfo X β)⁻¹ *ᵥ m.score X y β ∧
      IsMinOn (m.wlsObjective X y β) Set.univ (m.irlsStep X y β) ∧
      (m.irlsStep X y β = β ↔ IsMinOn (m.negLogLik X y) Set.univ β)) ∧
    (∀ {ι : Type v} {κ : Type w} [Fintype ι] [Fintype κ] (X : Matrix ι κ ℝ) (β : κ → ℝ),
      HasGLMMoments
        (Measure.pi fun i : ι ↦ ProbabilityTheory.gaussianReal ((X *ᵥ β) i)
          ⟨gaussianCanonicalGLM.dispersion, gaussianCanonicalGLM.dispersion_pos.le⟩)
        gaussianCanonicalGLM X (fun i ω ↦ ω i) β) ∧
    (∀ η : Fin 1 → ℝ,
      ProbabilityTheory.expFamilyMeanParam Measure.count bernoulliExpCarrier bernoulliExpStat η 0 =
        logisticCanonicalGLM.meanFn (η 0) ∧
      ProbabilityTheory.expFamilyCovMatrix Measure.count bernoulliExpCarrier bernoulliExpStat
          η 0 0 = logisticCanonicalGLM.varFn (η 0) ∧
      ProbabilityTheory.expFamilyMeanParam Measure.count poissonExpCarrier poissonExpStat η 0 =
        poissonCanonicalGLM.meanFn (η 0) ∧
      ProbabilityTheory.expFamilyCovMatrix Measure.count poissonExpCarrier poissonExpStat η 0 0 =
        poissonCanonicalGLM.varFn (η 0)) := by
  have h1 : ∀ {𝒳 : Type u} [MeasurableSpace 𝒳] {q : ℕ} {μ : Measure 𝒳} {a : 𝒳 → ℝ},
      Measurable a → (∀ x, 0 ≤ a x) → ∀ {T : 𝒳 → Fin q → ℝ}, Measurable T →
      ∀ {Ω : Set (Fin q → ℝ)}, IsOpen Ω →
      Ω ⊆ ProbabilityTheory.naturalParamDomain μ a T →
      ∀ {η : Fin q → ℝ}, η ∈ Ω → ∀ i j : Fin q,
      ∫ x, expFamilyScore μ a T η x j ∂ProbabilityTheory.expFamilyMeasure μ a T η = 0 ∧
      ∫ x, expFamilyScore μ a T η x i * expFamilyScore μ a T η x j
          ∂ProbabilityTheory.expFamilyMeasure μ a T η =
        ProbabilityTheory.expFamilyCovMatrix μ a T η i j ∧
      HasDerivAt (fun t : ℝ ↦
          fderiv ℝ (ProbabilityTheory.logPartition μ a T) (Function.update η i t) (Pi.single j 1))
        (ProbabilityTheory.expFamilyCovMatrix μ a T η i j) (η i) :=
    fun {𝒳} _ {q} {μ} {a} ha_meas ha_nn {T} hT {Ω} hΩ hΩ_sub {η} hη i j ↦
      ⟨expFamily_bartlett_first ha_meas ha_nn hT hΩ hΩ_sub hη j,
        expFamily_bartlett_second ha_meas ha_nn hT hΩ hΩ_sub hη i j⟩
  refine ⟨h1,
    fun hmod ↦ ⟨fun k ↦ (glm_bartlett_first hmod k).2, fun k ℓ ↦ glm_bartlett_second hmod k ℓ,
      fun y ↦ hasFDerivAt_neg_score_eq_scaledFisherInfo _ _ y _⟩,
    fun m X y β hvar hpd ↦ ?_, fun X β ↦ hasGLMMoments_gaussian X β, fun η ↦
      ⟨expFamilyMeanParam_bernoulliExp η 0, expFamilyCovMatrix_bernoulliExp η 0 0,
        expFamilyMeanParam_poissonExp η 0, expFamilyCovMatrix_poissonExp η 0 0⟩⟩
  have hdet := isUnit_det_fisherInfo_of_posDef m X β hpd
  obtain ⟨hirls, hwls, _⟩ := irlsStep_eq_newton_weightedLeastSquares m X y β hvar hpd
  exact ⟨hirls, newtonStep_eq_scaled m X y β hdet, hwls,
    (irlsStep_eq_self_iff_normalEq m X y β hvar hpd).trans
      (isMinOn_negLogLik_iff_normalEq m X y β).symm⟩

end BartlettIdentities

/-! ### Noncentral projection orthogonality of deviance residuals -/

section DevianceOrthogonality

/-- Signed deviance residual
$r_D(y; \tilde{\theta}, \eta) = \mathrm{sgn}(y - \mu(\eta))\sqrt{d}$. -/
def signedDevianceResidual (m : CanonicalGLM) (y θTilde η : ℝ) : ℝ :=
  (if m.meanFn η ≤ y then (1 : ℝ) else -1) * Real.sqrt (m.unitDeviance y θTilde η)

/-- Evaluation of `signedDevianceResidual`. -/
@[grind =]
theorem signedDevianceResidual_apply (m : CanonicalGLM) (y θTilde η : ℝ) :
    signedDevianceResidual m y θTilde η =
      (if m.meanFn η ≤ y then (1 : ℝ) else -1) * Real.sqrt (m.unitDeviance y θTilde η) := by
  rfl

/-- The signed deviance residual vanishes at the saturated parameter $\eta = \tilde{\theta}$. -/
@[simp]
theorem signedDevianceResidual_self (m : CanonicalGLM) (y η : ℝ) :
    signedDevianceResidual m y η η = 0 := by
  rw [signedDevianceResidual_apply, CanonicalGLM.unitDeviance_self, Real.sqrt_zero, mul_zero]

/-- Absolute value of `signedDevianceResidual` equals $\sqrt{d(y; \tilde{\theta}, \eta)}$. -/
theorem abs_signedDevianceResidual (m : CanonicalGLM) (y θTilde η : ℝ) :
    |signedDevianceResidual m y θTilde η| = Real.sqrt (m.unitDeviance y θTilde η) := by
  rw [signedDevianceResidual_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsgn : |(if m.meanFn η ≤ y then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
  rw [hsgn, one_mul]

/-- Nonnegativity of `signedDevianceResidual` when $\mu(\eta) \le y$. -/
theorem signedDevianceResidual_nonneg_of_le (m : CanonicalGLM) {y θTilde η : ℝ}
    (h : m.meanFn η ≤ y) :
    0 ≤ signedDevianceResidual m y θTilde η := by
  rw [signedDevianceResidual_apply]
  simp only [h, ↓reduceIte, one_mul]
  exact Real.sqrt_nonneg _

/-- Nonpositivity of `signedDevianceResidual` when $y < \mu(\eta)$. -/
theorem signedDevianceResidual_nonpos_of_gt (m : CanonicalGLM) {y θTilde η : ℝ}
    (h : y < m.meanFn η) :
    signedDevianceResidual m y θTilde η ≤ 0 := by
  rw [signedDevianceResidual_apply]
  simp only [not_le_of_gt h, ↓reduceIte, neg_one_mul, neg_nonpos]
  exact Real.sqrt_nonneg _

/-- Squaring `signedDevianceResidual` recovers the unit deviance whenever
$\mu(\tilde{\theta}) = y$. -/
theorem signedDevianceResidual_sq_eq (m : CanonicalGLM) {y θTilde : ℝ}
    (hθ : m.meanFn θTilde = y) (η : ℝ) :
    signedDevianceResidual m y θTilde η ^ 2 = m.unitDeviance y θTilde η := by
  rw [signedDevianceResidual_apply, mul_pow]
  have hsgn : (if m.meanFn η ≤ y then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
  rw [hsgn, one_mul, Real.sq_sqrt (unitDeviance_nonneg m hθ η)]

/-- The sum of squared signed deviance residuals equals `m.glmDeviance X y θTilde β`. -/
theorem signedDevianceResidual_sq_sum_eq_glmDeviance {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y θTilde : ι → ℝ)
    (hθ : ∀ i : ι, m.meanFn (θTilde i) = y i) (β : κ → ℝ) :
    ∑ i : ι, signedDevianceResidual m (y i) (θTilde i) ((X *ᵥ β) i) ^ 2 =
      m.glmDeviance X y θTilde β := by
  rw [CanonicalGLM.glmDeviance_def]
  exact Finset.sum_congr rfl fun i _ ↦ signedDevianceResidual_sq_eq m (hθ i) ((X *ᵥ β) i)

/-- Specialization of `signedDevianceResidual` to the Gaussian GLM: $r_D(y; y, \eta) = y - \eta$. -/
theorem signedDevianceResidual_gaussian (y η : ℝ) :
    signedDevianceResidual gaussianCanonicalGLM y y η = y - η := by
  rw [signedDevianceResidual_apply, gaussianCanonicalGLM_meanFn, gaussianCanonicalGLM_unitDeviance]
  split_ifs with h
  · rw [one_mul, Real.sqrt_sq (sub_nonneg.mpr h)]
  · push Not at h
    rw [show (y - η) ^ 2 = (η - y) ^ 2 by ring, Real.sqrt_sq (sub_nonneg.mpr h.le)]
    ring

/-- Working-residual $W$-orthogonality at the MLE:
$X^{\top} W(\hat{\beta}) (z(\hat{\beta}) - X\hat{\beta}) = 0$. -/
theorem workingResidual_orthogonal_at_mle {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y : ι → ℝ) (βHat : κ → ℝ)
    (hmle : IsMinOn (m.negLogLik X y) Set.univ βHat)
    (hvar : ∀ i : ι, m.varFn ((X *ᵥ βHat) i) ≠ 0) :
    Xᵀ *ᵥ (m.workingWeight X βHat *ᵥ (m.workingResponse X y βHat - X *ᵥ βHat)) = 0 ∧
      ∀ v : κ → ℝ,
        (m.workingWeight X βHat *ᵥ (m.workingResponse X y βHat - X *ᵥ βHat)) ⬝ᵥ (X *ᵥ v) = 0 := by
  have hwz : m.workingWeight X βHat *ᵥ (m.workingResponse X y βHat - X *ᵥ βHat) =
      y - m.meanVec (X *ᵥ βHat) := by
    rw [Matrix.mulVec_sub, workingWeight_mulVec_workingResponse m X y βHat hvar]
    ext i
    simp
  have hnorm := (isMinOn_negLogLik_iff_normalEq m X y βHat).mp hmle
  have horth : Xᵀ *ᵥ (m.workingWeight X βHat *ᵥ (m.workingResponse X y βHat - X *ᵥ βHat)) = 0 := by
    rw [hwz, Matrix.mulVec_sub, hnorm, sub_self]
  refine ⟨horth, fun v ↦ ?_⟩
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, horth, zero_dotProduct]

private lemma dotProduct_residual_mulVec_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y : ι → ℝ) (βHat d : κ → ℝ)
    (hβHat : Xᵀ *ᵥ m.meanVec (X *ᵥ βHat) = Xᵀ *ᵥ y) :
    (y - m.meanVec (X *ᵥ βHat)) ⬝ᵥ (X *ᵥ d) = 0 := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_sub, hβHat, sub_self,
    zero_dotProduct]

/-- Noncentral deviance Pythagorean orthogonality at any normal-equation solution $\hat{\beta}$. -/
theorem glmDeviance_pythagorean {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y θTilde : ι → ℝ) (βHat β : κ → ℝ)
    (hβHat : Xᵀ *ᵥ m.meanVec (X *ᵥ βHat) = Xᵀ *ᵥ y) :
    m.glmDeviance X y θTilde β =
      m.glmDeviance X y θTilde βHat +
        m.glmDeviance X (m.meanVec (X *ᵥ βHat)) (X *ᵥ βHat) β := by
  have horth := dotProduct_residual_mulVec_eq_zero m X y βHat (βHat - β) hβHat
  rw [CanonicalGLM.glmDeviance_def, CanonicalGLM.glmDeviance_def, CanonicalGLM.glmDeviance_def,
    ← Finset.sum_add_distrib]
  have hdiff : ∑ i : ι, m.unitDeviance (y i) (θTilde i) ((X *ᵥ β) i) =
      ∑ i : ι, (m.unitDeviance (y i) (θTilde i) ((X *ᵥ βHat) i) +
        m.unitDeviance (m.meanVec (X *ᵥ βHat) i) ((X *ᵥ βHat) i) ((X *ᵥ β) i)) +
      2 * ((y - m.meanVec (X *ᵥ βHat)) ⬝ᵥ (X *ᵥ (βHat - β))) := by
    rw [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hXd : (X *ᵥ βHat) i - (X *ᵥ β) i = (X *ᵥ (βHat - β)) i := by simp [Matrix.mulVec_sub]
    simp only [CanonicalGLM.unitDeviance_def, CanonicalGLM.meanVec_apply, Pi.sub_apply] at hXd ⊢
    rw [← hXd]
    ring
  rw [hdiff, horth, mul_zero, add_zero]

/-- Noncentral Legendre--Bregman Pythagorean identity at any normal-equation solution
$\hat{\beta}$. -/
theorem legendreBregman_pythagorean {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y : ι → ℝ) (βHat β : κ → ℝ)
    (hβHat : Xᵀ *ᵥ m.meanVec (X *ᵥ βHat) = Xᵀ *ᵥ y) :
    ∑ i : ι, legendreBregmanDiv m (y i) (m.meanFn ((X *ᵥ β) i)) ((X *ᵥ β) i) =
      ∑ i : ι, legendreBregmanDiv m (y i) (m.meanFn ((X *ᵥ βHat) i)) ((X *ᵥ βHat) i) +
        ∑ i : ι, legendreBregmanDiv m (m.meanFn ((X *ᵥ βHat) i))
          (m.meanFn ((X *ᵥ β) i)) ((X *ᵥ β) i) := by
  have horth := dotProduct_residual_mulVec_eq_zero m X y βHat (βHat - β) hβHat
  rw [← Finset.sum_add_distrib]
  have hdiff :
      ∑ i : ι, legendreBregmanDiv m (y i) (m.meanFn ((X *ᵥ β) i)) ((X *ᵥ β) i) =
        ∑ i : ι, (legendreBregmanDiv m (y i) (m.meanFn ((X *ᵥ βHat) i)) ((X *ᵥ βHat) i) +
          legendreBregmanDiv m (m.meanFn ((X *ᵥ βHat) i)) (m.meanFn ((X *ᵥ β) i))
            ((X *ᵥ β) i)) +
        (y - m.meanVec (X *ᵥ βHat)) ⬝ᵥ (X *ᵥ (βHat - β)) := by
    rw [dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hXd : (X *ᵥ βHat) i - (X *ᵥ β) i = (X *ᵥ (βHat - β)) i := by simp [Matrix.mulVec_sub]
    simp only [legendreBregmanDiv_def, CanonicalGLM.meanVec_apply, Pi.sub_apply] at hXd ⊢
    rw [← hXd]
    ring
  rw [hdiff, horth, add_zero]

/-- Nested submodel analysis-of-deviance decomposition for $X_0 = X A$, with strict monotonicity
when $V > 0$ and the linear predictors differ. -/
theorem glmDeviance_analysisOfDeviance_nested {ι κ κ₀ : Type*} [Fintype ι] [Fintype κ]
    [Fintype κ₀] (m : CanonicalGLM) (X : Matrix ι κ ℝ) (A : Matrix κ κ₀ ℝ)
    (y θTilde : ι → ℝ) (βHat : κ → ℝ) (βHat₀ : κ₀ → ℝ)
    (hβHat : Xᵀ *ᵥ m.meanVec (X *ᵥ βHat) = Xᵀ *ᵥ y)
    (hβHat₀ : (X * A)ᵀ *ᵥ m.meanVec ((X * A) *ᵥ βHat₀) = (X * A)ᵀ *ᵥ y) :
    m.scaledGlmDeviance X y θTilde (A *ᵥ βHat₀) =
      m.scaledGlmDeviance X y θTilde βHat +
        m.scaledGlmDeviance X (m.meanVec (X *ᵥ βHat)) (X *ᵥ βHat) (A *ᵥ βHat₀) ∧
      ((∀ η : ℝ, 0 < m.varFn η) → X *ᵥ βHat ≠ (X * A) *ᵥ βHat₀ →
        m.glmDeviance X y θTilde βHat < m.glmDeviance X y θTilde (A *ᵥ βHat₀)) := by
  obtain ⟨hpyth, _⟩ := glmDeviance_pythagorean_nested m X A y θTilde βHat βHat₀ hβHat hβHat₀
  refine ⟨by simp only [CanonicalGLM.scaledGlmDeviance_def, hpyth, mul_add], fun hvar hne ↦ ?_⟩
  have hdiff : ∃ i₀ : ι, (X *ᵥ βHat) i₀ ≠ (X *ᵥ (A *ᵥ βHat₀)) i₀ := by
    by_contra h
    push Not at h
    exact hne (funext fun i ↦ by simpa [Matrix.mulVec_mulVec] using h i)
  obtain ⟨i₀, hi₀⟩ := hdiff
  have hsum_pos : 0 < m.glmDeviance X (m.meanVec (X *ᵥ βHat)) (X *ᵥ βHat) (A *ᵥ βHat₀) := by
    rw [glmDeviance_eq_two_bregmanSum m X (m.meanVec (X *ᵥ βHat)) (X *ᵥ βHat) (fun _ ↦ rfl)
      (A *ᵥ βHat₀)]
    exact mul_pos (by norm_num) (Finset.sum_pos' (fun i _ ↦ bregmanDiv_nonneg m _ _)
      ⟨i₀, Finset.mem_univ i₀, bregmanDiv_pos_of_ne m hvar hi₀.symm⟩)
  linarith

/-- Bregman I-projection inequality over any convex subset $C \subseteq \mathbb{R}^\kappa$. -/
theorem bregman_projection_inequality_convex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y θTilde : ι → ℝ)
    (hθ : ∀ i : ι, m.meanFn (θTilde i) = y i) (C : Set (κ → ℝ)) (hC : Convex ℝ C)
    {βHat : κ → ℝ} (hβHat_mem : βHat ∈ C) (hmin : IsMinOn (m.negLogLik X y) C βHat)
    {β : κ → ℝ} (hβ_mem : β ∈ C) :
    m.glmDeviance X y θTilde βHat +
        m.glmDeviance X (m.meanVec (X *ᵥ βHat)) (X *ᵥ βHat) β ≤
      m.glmDeviance X y θTilde β := by
  -- Step 1: Derive the variational inequality `0 ≤ ∇ℓ(βHat) ⬝ᵥ (β - βHat)` on `C`.
  have hvi : 0 ≤ m.negLogLikGrad X y βHat ⬝ᵥ (β - βHat) := by
    let φ : ℝ → ℝ := fun t ↦ m.negLogLik X y (βHat + t • (β - βHat))
    have hline : HasDerivAt (fun t : ℝ ↦ βHat + t • (β - βHat)) (β - βHat) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (β - βHat)).const_add βHat
    have hfd := (hasFDerivAt_negLogLik m X y (βHat + (0 : ℝ) • (β - βHat))).comp_hasDerivAt 0 hline
    rw [zero_smul, add_zero] at hfd
    have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, βHat + t • (β - βHat) ∈ C := fun t ht ↦ by
      rw [show βHat + t • (β - βHat) = (1 - t) • βHat + t • β by
        ext k
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring]
      exact hC hβHat_mem hβ_mem (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have htend : Tendsto (fun t : ℝ ↦ (φ t - φ 0) / t) (𝓝[>] 0)
        (𝓝 (m.negLogLikGrad X y βHat ⬝ᵥ (β - βHat))) := by
      simpa [φ, smul_eq_mul, div_eq_inv_mul, zero_smul, add_zero] using hfd.tendsto_slope_zero_right
    have h0 : φ 0 = m.negLogLik X y βHat := by simp [φ]
    exact ge_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsGT (zero_lt_one' ℝ))
      fun t ht ↦ div_nonneg (sub_nonneg.mpr (h0 ▸ hmin (hmem t (Set.Ioo_subset_Icc_self ht))))
        ht.1.le)
  -- Step 2: Combine the variational inequality with the summed three-point identity.
  rw [glmDeviance_eq_two_bregmanSum m X y θTilde hθ βHat,
    glmDeviance_eq_two_bregmanSum m X (m.meanVec (X *ᵥ βHat)) (X *ᵥ βHat) (fun _ ↦ rfl) β,
    glmDeviance_eq_two_bregmanSum m X y θTilde hθ β]
  have h3 := Finset.sum_congr rfl fun i (_ : i ∈ (Finset.univ : Finset ι)) ↦
    bregmanDiv_three_point m ((X *ᵥ β) i) ((X *ᵥ βHat) i) (θTilde i)
  have hcross : ∑ i : ι, (m.meanFn ((X *ᵥ βHat) i) - m.meanFn (θTilde i)) *
      ((X *ᵥ β) i - (X *ᵥ βHat) i) = m.negLogLikGrad X y βHat ⬝ᵥ (β - βHat) := by
    have heq : ∑ i : ι, (m.meanFn ((X *ᵥ βHat) i) - m.meanFn (θTilde i)) *
        ((X *ᵥ β) i - (X *ᵥ βHat) i) = (m.meanVec (X *ᵥ βHat) - y) ⬝ᵥ (X *ᵥ (β - βHat)) := by
      simp only [dotProduct, Pi.sub_apply, CanonicalGLM.meanVec_apply, Matrix.mulVec_sub]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hθ i]
    rw [heq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, CanonicalGLM.negLogLikGrad_def]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcross] at h3
  linarith

/-- Existence and uniqueness of the Bregman I-projection onto any nonempty closed convex parameter
subset $C \subseteq \mathbb{R}^\kappa$. -/
theorem exists_unique_bregman_projection_convex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y θTilde : ι → ℝ)
    (hvar : ∀ η : ℝ, 0 < m.varFn η) (hX : Function.Injective X.mulVec)
    (hInt : ∃ θ₀ : ι → ℝ, Xᵀ *ᵥ m.meanVec θ₀ = Xᵀ *ᵥ y)
    (hθ : ∀ i : ι, m.meanFn (θTilde i) = y i)
    (C : Set (κ → ℝ)) (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C) :
    ∃! βHat : κ → ℝ, βHat ∈ C ∧ IsMinOn (m.glmDeviance X y θTilde) C βHat := by
  -- Step 1: Restrict `C` to a compact ball using linear coercivity of `m.negLogLik`.
  obtain ⟨c, hc, K, hcoer⟩ := canonicalGLM_negLogLik_coercive m X y hvar hX hInt
  obtain ⟨β₀, hβ₀⟩ := hne
  let C' : Set (EuclideanSpace ℝ κ) := WithLp.ofLp ⁻¹' C
  set R : ℝ := max 0 ((m.negLogLik X y β₀ + K + 1) / c)
  have hK_cpt : IsCompact (C' ∩ Metric.closedBall (0 : EuclideanSpace ℝ κ) R) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ κ) R).inter_left
      (hclosed.preimage (PiLp.continuous_ofLp 2 (fun _ : κ ↦ ℝ)))
  have hβ₀_ball : WithLp.toLp 2 β₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ κ) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    rw [not_le] at hlt
    have hmul : m.negLogLik X y β₀ + K + 1 < c * ‖WithLp.toLp 2 β₀‖ :=
      (div_lt_iff₀' hc).mp (lt_of_le_of_lt (le_max_right 0 _) hlt)
    linarith [hcoer β₀]
  -- Step 2: Obtain a minimizer of `m.negLogLik` on `C` and transfer to `m.glmDeviance`.
  obtain ⟨βHatE, hβHatE_mem, hβHatE_min⟩ := hK_cpt.exists_isMinOn
    ⟨WithLp.toLp 2 β₀, hβ₀, hβ₀_ball⟩ (continuous_negLogLik_euclidean m X y).continuousOn
  have hnll_min : IsMinOn (m.negLogLik X y) C βHatE.ofLp := fun β hβ ↦ by
    by_cases hmem : WithLp.toLp 2 β ∈ Metric.closedBall (0 : EuclideanSpace ℝ κ) R
    · exact hβHatE_min ⟨hβ, hmem⟩
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hmem
      have hle0 : m.negLogLik X y βHatE.ofLp ≤ m.negLogLik X y β₀ :=
        hβHatE_min ⟨hβ₀, hβ₀_ball⟩
      have hmul :
          m.negLogLik X y β₀ + K + 1 < c * ‖(WithLp.toLp 2 β : EuclideanSpace ℝ κ)‖ :=
        (div_lt_iff₀' hc).mp (lt_of_le_of_lt (le_max_right 0 _) hmem)
      have hcβ : c * ‖(WithLp.toLp 2 β : EuclideanSpace ℝ κ)‖ - K ≤ m.negLogLik X y β :=
        hcoer β
      exact hle0.trans (le_trans (by linarith) hcβ)
  have hdev_eq : ∀ β : κ → ℝ, m.glmDeviance X y θTilde β =
      2 * (m.negLogLik X y β - m.negLogLik X y 0) + m.glmDeviance X y θTilde 0 := fun β ↦ by
    rw [CanonicalGLM.glmDeviance_def, CanonicalGLM.glmDeviance_def, CanonicalGLM.negLogLik_def,
      CanonicalGLM.negLogLik_def]
    simp only [CanonicalGLM.unitDeviance_def, Matrix.mulVec_zero, Pi.zero_apply]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hdev_min : IsMinOn (m.glmDeviance X y θTilde) C βHatE.ofLp := fun β hβ ↦ by
    change m.glmDeviance X y θTilde βHatE.ofLp ≤ m.glmDeviance X y θTilde β
    have hle : m.negLogLik X y βHatE.ofLp ≤ m.negLogLik X y β := hnll_min hβ
    rw [hdev_eq βHatE.ofLp, hdev_eq β]
    linarith
  -- Step 3: Deduce uniqueness from `bregman_projection_inequality_convex` and `hX`.
  refine ⟨βHatE.ofLp, ⟨hβHatE_mem.1, hdev_min⟩, fun β' ⟨hβ'_mem, hβ'_min⟩ ↦ ?_⟩
  have hpyth1 := bregman_projection_inequality_convex m X y θTilde hθ C hconv hβHatE_mem.1
    hnll_min hβ'_mem
  have heq : m.glmDeviance X y θTilde βHatE.ofLp = m.glmDeviance X y θTilde β' :=
    le_antisymm (hdev_min hβ'_mem) (hβ'_min hβHatE_mem.1)
  have hdev0 : m.glmDeviance X (m.meanVec (X *ᵥ βHatE.ofLp)) (X *ᵥ βHatE.ofLp) β' = 0 :=
    le_antisymm (by linarith) (glmDeviance_nonneg m X _ _ (fun _ ↦ rfl) β')
  rw [glmDeviance_eq_two_bregmanSum m X (m.meanVec (X *ᵥ βHatE.ofLp)) (X *ᵥ βHatE.ofLp)
    (fun _ ↦ rfl) β'] at hdev0
  have hsum0 : ∑ i : ι, m.bregmanDiv ((X *ᵥ β') i) ((X *ᵥ βHatE.ofLp) i) = 0 := by linarith
  exact hX (funext fun i ↦ (bregmanDiv_eq_zero_iff m hvar _ _).mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      bregmanDiv_nonneg m ((X *ᵥ β') i) ((X *ᵥ βHatE.ofLp) i)).mp hsum0 i (Finset.mem_univ i)))

/-- Gaussian OLS Euclidean Pythagoras specialization. -/
theorem gaussianGLM_ols_pythagoras {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (βHat β : κ → ℝ)
    (hβHat : Xᵀ *ᵥ (X *ᵥ βHat) = Xᵀ *ᵥ y) :
    ∑ i : ι, (y i - (X *ᵥ β) i) ^ 2 =
      ∑ i : ι, (y i - (X *ᵥ βHat) i) ^ 2 +
        ∑ i : ι, ((X *ᵥ βHat) i - (X *ᵥ β) i) ^ 2 ∧
      (y - X *ᵥ βHat) ⬝ᵥ (X *ᵥ (βHat - β)) = 0 := by
  have hmean : ∀ v : κ → ℝ, gaussianCanonicalGLM.meanVec (X *ᵥ v) = X *ᵥ v :=
    fun v ↦ funext fun _ ↦ by simp
  have hpyth := glmDeviance_pythagorean gaussianCanonicalGLM X y y βHat β (by rwa [hmean])
  rw [gaussianCanonicalGLM_glmDeviance, gaussianCanonicalGLM_glmDeviance, hmean,
    gaussianCanonicalGLM_glmDeviance] at hpyth
  refine ⟨hpyth, ?_⟩
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_sub, hβHat, sub_self,
    zero_dotProduct]

-- Concrete sanity and non-vacuity checks across Gaussian, Bernoulli-logistic, and Poisson GLMs.
example (β : Fin 2 → ℝ) :
    let XGauss : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![1, 1]]
    let yGauss : Fin 2 → ℝ := ![1, 3]
    let βGauss : Fin 2 → ℝ := ![1, 2]
    let XLog : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![-1, -1]]
    let yBound : Fin 3 → ℝ := ![1, 1, 1]
    let yInt : Fin 3 → ℝ := fun _ ↦ 3 / 4
    let θInt : Fin 3 → ℝ := fun _ ↦ Real.log 3
    let XPoiss : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![1, 1]]
    let yPoiss : Fin 2 → ℝ := ![1, 3]
    let βPoiss : Fin 2 → ℝ := ![0, Real.log 3]
    (∑ i : Fin 2, signedDevianceResidual gaussianCanonicalGLM (yGauss i)
        (yGauss i) ((XGauss *ᵥ β) i) ^ 2 =
      ∑ i : Fin 2, (yGauss i - (XGauss *ᵥ βGauss) i) ^ 2 +
        ∑ i : Fin 2, ((XGauss *ᵥ βGauss) i - (XGauss *ᵥ β) i) ^ 2) ∧
    (∑ i : Fin 3, legendreBregmanDiv logisticCanonicalGLM (yBound i)
        (logisticCanonicalGLM.meanFn ((XLog *ᵥ β) i)) ((XLog *ᵥ β) i) =
      ∑ i : Fin 3, legendreBregmanDiv logisticCanonicalGLM (yBound i)
        (logisticCanonicalGLM.meanFn ((XLog *ᵥ 0) i)) ((XLog *ᵥ 0) i) +
      ∑ i : Fin 3, legendreBregmanDiv logisticCanonicalGLM
        (logisticCanonicalGLM.meanFn ((XLog *ᵥ 0) i))
        (logisticCanonicalGLM.meanFn ((XLog *ᵥ β) i)) ((XLog *ᵥ β) i)) ∧
    (IsMinOn (logisticCanonicalGLM.negLogLik XLog yBound) Set.univ 0 ∧
      ∑ i : Fin 3, legendreBregmanDiv logisticCanonicalGLM (yBound i)
          (logisticCanonicalGLM.meanFn ((XLog *ᵥ β) i)) ((XLog *ᵥ β) i) =
        ∑ i : Fin 3, legendreBregmanDiv logisticCanonicalGLM (yBound i)
            (logisticCanonicalGLM.meanFn ((XLog *ᵥ 0) i)) ((XLog *ᵥ 0) i) +
          ∑ i : Fin 3, legendreBregmanDiv logisticCanonicalGLM
            (logisticCanonicalGLM.meanFn ((XLog *ᵥ 0) i))
            (logisticCanonicalGLM.meanFn ((XLog *ᵥ β) i)) ((XLog *ᵥ β) i) ∧
      ∑ i : Fin 3, legendreBregmanDiv logisticCanonicalGLM (yBound i)
          (logisticCanonicalGLM.meanFn ((XLog *ᵥ 0) i)) ((XLog *ᵥ 0) i) = 3 * Real.log 2) ∧
    ((∀ i : Fin 3, logisticCanonicalGLM.meanFn (θInt i) = yInt i) ∧
      IsMinOn (logisticCanonicalGLM.negLogLik XLog yInt) Set.univ 0 ∧
      (∀ i : Fin 3, yInt i - logisticCanonicalGLM.meanFn ((XLog *ᵥ 0) i) = 1 / 4) ∧
      0 < logisticCanonicalGLM.glmDeviance XLog yInt θInt 0 ∧
      logisticCanonicalGLM.glmDeviance XLog yInt θInt β =
        logisticCanonicalGLM.glmDeviance XLog yInt θInt 0 +
          logisticCanonicalGLM.glmDeviance XLog
            (logisticCanonicalGLM.meanVec (XLog *ᵥ 0)) (XLog *ᵥ 0) β ∧
      ∑ i : Fin 3, signedDevianceResidual logisticCanonicalGLM (yInt i) (θInt i)
          ((XLog *ᵥ β) i) ^ 2 =
        logisticCanonicalGLM.glmDeviance XLog yInt θInt β) ∧
    (poissonCanonicalGLM.glmDeviance XPoiss yPoiss (fun i ↦ Real.log (yPoiss i)) β =
      poissonCanonicalGLM.glmDeviance XPoiss yPoiss (fun i ↦ Real.log (yPoiss i)) βPoiss +
      poissonCanonicalGLM.glmDeviance XPoiss
        (poissonCanonicalGLM.meanVec (XPoiss *ᵥ βPoiss)) (XPoiss *ᵥ βPoiss) β) := by
  intro XGauss yGauss βGauss XLog yBound yInt θInt XPoiss yPoiss βPoiss
  have hgauss_norm : XGaussᵀ *ᵥ (XGauss *ᵥ βGauss) = XGaussᵀ *ᵥ yGauss := by
    ext k
    fin_cases k <;>
      norm_num [XGauss, yGauss, βGauss, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hgauss_sq :
      ∑ i : Fin 2, signedDevianceResidual gaussianCanonicalGLM (yGauss i)
          (yGauss i) ((XGauss *ᵥ β) i) ^ 2 =
        ∑ i : Fin 2, (yGauss i - (XGauss *ᵥ β) i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [signedDevianceResidual_gaussian]
  have h0_half : logisticCanonicalGLM.meanFn 0 = 1 / 2 := by
    simp only [logisticCanonicalGLM_meanFn, Real.exp_zero]
    norm_num
  have hconj_half : cumulantLegendreReal logisticCanonicalGLM (1 / 2) = -Real.log 2 := by
    rw [cumulantLegendreReal_eq_of_meanFn_eq logisticCanonicalGLM h0_half,
      logisticCanonicalGLM_logPartition, Real.exp_zero]
    norm_num
  have hXLog_const : ∀ c : ℝ, XLogᵀ *ᵥ (fun _ : Fin 3 ↦ c) = 0 := fun c ↦ by
    ext k
    fin_cases k <;>
      simp [XLog, Matrix.mulVec, dotProduct, Matrix.transpose, Fin.sum_univ_three]
  have hXLog_mean0 : XLogᵀ *ᵥ logisticCanonicalGLM.meanVec (XLog *ᵥ 0) = 0 := by
    have hmv : logisticCanonicalGLM.meanVec (XLog *ᵥ 0) = fun _ : Fin 3 ↦ 1 / 2 :=
      funext fun _ ↦ by
        rw [CanonicalGLM.meanVec_apply, Matrix.mulVec_zero, Pi.zero_apply, h0_half]
    rw [hmv, hXLog_const]
  have hyBound_eq : yBound = fun _ : Fin 3 ↦ 1 := funext fun i ↦ by fin_cases i <;> rfl
  have hXLog_bdry_norm : XLogᵀ *ᵥ logisticCanonicalGLM.meanVec (XLog *ᵥ 0) = XLogᵀ *ᵥ yBound := by
    rw [hXLog_mean0, hyBound_eq, hXLog_const]
  have hXLog_bdry_min : IsMinOn (logisticCanonicalGLM.negLogLik XLog yBound) Set.univ 0 :=
    (isMinOn_negLogLik_iff_normalEq logisticCanonicalGLM XLog yBound 0).mpr hXLog_bdry_norm
  have hXLog_bdry_val :
      ∑ i : Fin 3, legendreBregmanDiv logisticCanonicalGLM (yBound i)
          (logisticCanonicalGLM.meanFn ((XLog *ᵥ 0) i)) ((XLog *ᵥ 0) i) = 3 * Real.log 2 := by
    have hterm : ∀ i : Fin 3,
        legendreBregmanDiv logisticCanonicalGLM (yBound i)
          (logisticCanonicalGLM.meanFn ((XLog *ᵥ 0) i)) ((XLog *ᵥ 0) i) = Real.log 2 := fun i ↦ by
      rw [Matrix.mulVec_zero, Pi.zero_apply, hyBound_eq, h0_half, legendreBregmanDiv_def,
        cumulantLegendreReal_logistic_one, hconj_half]
      ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hXLog_int_mean : ∀ i : Fin 3, logisticCanonicalGLM.meanFn (θInt i) = yInt i := fun _ ↦ by
    dsimp [θInt, yInt]
    rw [logisticCanonicalGLM_meanFn, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    norm_num
  have hXLog_int_norm : XLogᵀ *ᵥ logisticCanonicalGLM.meanVec (XLog *ᵥ 0) = XLogᵀ *ᵥ yInt := by
    rw [hXLog_mean0]
    exact (hXLog_const (3 / 4)).symm
  have hXLog_int_min : IsMinOn (logisticCanonicalGLM.negLogLik XLog yInt) Set.univ 0 :=
    (isMinOn_negLogLik_iff_normalEq logisticCanonicalGLM XLog yInt 0).mpr hXLog_int_norm
  have hXLog_int_res : ∀ i : Fin 3,
      yInt i - logisticCanonicalGLM.meanFn ((XLog *ᵥ 0) i) = 1 / 4 := fun _ ↦ by
    rw [Matrix.mulVec_zero, Pi.zero_apply, h0_half]
    dsimp [yInt]
    norm_num
  have hXLog_int_dev_pos : 0 < logisticCanonicalGLM.glmDeviance XLog yInt θInt 0 := by
    rw [glmDeviance_eq_two_bregmanSum logisticCanonicalGLM XLog yInt θInt hXLog_int_mean 0]
    have hne : (0 : ℝ) ≠ Real.log 3 := ne_of_lt (Real.log_pos (by norm_num))
    have hb : 0 < logisticCanonicalGLM.bregmanDiv ((XLog *ᵥ 0) 0) (θInt 0) := by
      rw [Matrix.mulVec_zero, Pi.zero_apply]
      exact bregmanDiv_pos_of_ne logisticCanonicalGLM logisticCanonicalGLM_varFn_pos hne
    exact mul_pos (by norm_num) (Finset.sum_pos' (fun i _ ↦ bregmanDiv_nonneg _ _ _)
      ⟨0, Finset.mem_univ 0, hb⟩)
  have hpoiss_norm :
      XPoissᵀ *ᵥ poissonCanonicalGLM.meanVec (XPoiss *ᵥ βPoiss) = XPoissᵀ *ᵥ yPoiss := by
    ext k
    fin_cases k <;>
      simp [XPoiss, yPoiss, βPoiss, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  refine ⟨?_,
    legendreBregman_pythagorean logisticCanonicalGLM XLog yBound 0 β hXLog_bdry_norm,
    ⟨hXLog_bdry_min,
      legendreBregman_pythagorean logisticCanonicalGLM XLog yBound 0 β hXLog_bdry_norm,
      hXLog_bdry_val⟩,
    ⟨hXLog_int_mean, hXLog_int_min, hXLog_int_res, hXLog_int_dev_pos,
      glmDeviance_pythagorean logisticCanonicalGLM XLog yInt θInt 0 β hXLog_int_norm,
      signedDevianceResidual_sq_sum_eq_glmDeviance logisticCanonicalGLM XLog yInt θInt
        hXLog_int_mean β⟩,
    glmDeviance_pythagorean poissonCanonicalGLM XPoiss yPoiss
      (fun i ↦ Real.log (yPoiss i)) βPoiss β hpoiss_norm⟩
  rw [hgauss_sq]
  exact (gaussianGLM_ols_pythagoras XGauss yGauss βGauss β hgauss_norm).1

end DevianceOrthogonality

end PaperLib.Statistics.GeneralizedLinear

end
