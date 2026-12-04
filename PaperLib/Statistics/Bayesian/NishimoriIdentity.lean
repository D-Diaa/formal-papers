module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Count

/-!
# Bayes-Optimal Posteriors, Disintegration, and the Nishimori Identity

Measure-theoretic foundations for Bayes-optimal posterior distributions on general measurable
spaces, disintegration of the joint law into the marginal observation law and posterior measures,
the general $n$-replica, 1-replica, and 2-replica Nishimori identities, and Hilbert-space minimum
mean-square error (MMSE) identities for posterior expectations, illustrated by a concrete binary
symmetric channel witness.

## Main declarations

* `ProbabilityTheory.bayesPartitionFun`, `ProbabilityTheory.bayesMarginal`,
  `ProbabilityTheory.bayesJoint`, `ProbabilityTheory.bayesPosteriorMeasure`,
  `ProbabilityTheory.bayesExpect`: partition function (evidence), marginal observation measure,
  joint parameter-observation measure, normalized posterior measure, and posterior expectation.
* `ProbabilityTheory.measurable_bayesPartitionFun`,
  `ProbabilityTheory.lintegral_bayesPartitionFun`,
  `ProbabilityTheory.isProbabilityMeasure_bayesMarginal`,
  `ProbabilityTheory.isProbabilityMeasure_bayesJoint`,
  `ProbabilityTheory.bayesPartitionFun_ae_ne_zero_and_ne_top`,
  `ProbabilityTheory.isFiniteMeasure_bayesPosteriorMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_bayesPosteriorMeasure`,
  `ProbabilityTheory.measurePreserving_snd_bayesJoint`.
* `ProbabilityTheory.lintegral_bayesJoint_eq_bayesMarginal_posterior`,
  `ProbabilityTheory.integral_bayesJoint_eq_bayesMarginal_posterior`,
  `ProbabilityTheory.ae_integrable_bayesPosteriorMeasure`,
  `ProbabilityTheory.integrable_bayesExpect`: Bayes disintegration and posterior integrability.
* `ProbabilityTheory.nishimori_lintegral`, `ProbabilityTheory.nishimori_multi`,
  `ProbabilityTheory.nishimori_single`, `ProbabilityTheory.nishimori_pair`: multi-replica,
  single-replica, and two-replica Nishimori identities.
* `ProbabilityTheory.nishimori_inner_mean_eq_norm_sq_mean`,
  `ProbabilityTheory.nishimori_norm_sq_sub_eq_two_mul_mmse`,
  `ProbabilityTheory.nishimori_inner_sub_eq_neg_mmse`: Hilbert-space orthogonality and MMSE
  identities.
* `ProbabilityTheory.bscPrior`, `ProbabilityTheory.bscLikelihood`,
  `ProbabilityTheory.isProbabilityMeasure_bsc_joint`,
  `ProbabilityTheory.isProbabilityMeasure_bsc_marginal`,
  `ProbabilityTheory.isProbabilityMeasure_bsc_posterior`,
  `ProbabilityTheory.bsc_nishimori_single_witness`,
  `ProbabilityTheory.bsc_nishimori_mmse_witness`: explicit binary symmetric channel witness with
  crossover probability $1/4$.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

universe u v

/-! ### Core Bayesian Definitions -/

section PointwiseDefinitions

variable {Θ : Type u} {Y : Type v} [MeasurableSpace Θ]

/-- The Bayesian partition function (marginal likelihood or evidence)
$Z(y) = \int_{\Theta} L(\theta, y)\,\mathrm{d}P_0(\theta)$. -/
noncomputable def bayesPartitionFun (P₀ : Measure Θ) (L : Θ → Y → ℝ≥0∞) (y : Y) : ℝ≥0∞ :=
  ∫⁻ θ, L θ y ∂P₀

/-- Unfolding equation for `ProbabilityTheory.bayesPartitionFun`. -/
theorem bayesPartitionFun_def (P₀ : Measure Θ) (L : Θ → Y → ℝ≥0∞) :
    bayesPartitionFun P₀ L = fun y ↦ ∫⁻ θ, L θ y ∂P₀ := by rfl

@[simp]
theorem bayesPartitionFun_apply (P₀ : Measure Θ) (L : Θ → Y → ℝ≥0∞) (y : Y) :
    bayesPartitionFun P₀ L y = ∫⁻ θ, L θ y ∂P₀ := by rfl

/-- The normalized Bayesian posterior measure
$P(\cdot \mid y) = Z(y)^{-1} L(\cdot, y)\,\mathrm{d}P_0$ given an observation $y$. -/
noncomputable def bayesPosteriorMeasure (P₀ : Measure Θ) (L : Θ → Y → ℝ≥0∞) (y : Y) :
    Measure Θ :=
  (bayesPartitionFun P₀ L y)⁻¹ • P₀.withDensity (fun θ ↦ L θ y)

/-- Unfolding equation for `ProbabilityTheory.bayesPosteriorMeasure`. -/
theorem bayesPosteriorMeasure_def (P₀ : Measure Θ) (L : Θ → Y → ℝ≥0∞) :
    bayesPosteriorMeasure P₀ L =
      fun y ↦ (bayesPartitionFun P₀ L y)⁻¹ • P₀.withDensity (fun θ ↦ L θ y) := by rfl

@[simp]
theorem bayesPosteriorMeasure_apply (P₀ : Measure Θ) (L : Θ → Y → ℝ≥0∞) (y : Y) :
    bayesPosteriorMeasure P₀ L y =
      (bayesPartitionFun P₀ L y)⁻¹ • P₀.withDensity (fun θ ↦ L θ y) := by rfl

/-- The posterior Bochner expectation $\mathbb{E}[g(\theta) \mid Y = y]$ under
`bayesPosteriorMeasure P₀ L y`. -/
noncomputable def bayesExpect (P₀ : Measure Θ) (L : Θ → Y → ℝ≥0∞) (y : Y)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Θ → E) : E :=
  ∫ θ, g θ ∂bayesPosteriorMeasure P₀ L y

/-- Unfolding equation for `ProbabilityTheory.bayesExpect`. -/
theorem bayesExpect_def (P₀ : Measure Θ) (L : Θ → Y → ℝ≥0∞) (y : Y)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (bayesExpect P₀ L y : (Θ → E) → E) =
      fun g ↦ ∫ θ, g θ ∂bayesPosteriorMeasure P₀ L y := by rfl

@[simp]
theorem bayesExpect_apply (P₀ : Measure Θ) (L : Θ → Y → ℝ≥0∞) (y : Y)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Θ → E) :
    bayesExpect P₀ L y g = ∫ θ, g θ ∂bayesPosteriorMeasure P₀ L y := by rfl

end PointwiseDefinitions

section MeasureDefinitions

variable {Θ : Type u} {Y : Type v} [MeasurableSpace Θ] [MeasurableSpace Y]

/-- The marginal observation measure $\mathrm{d}P_Y(y) = Z(y)\,\mathrm{d}\nu(y)$ obtained as the
density of the partition function with respect to the reference measure $\nu$. -/
noncomputable def bayesMarginal (P₀ : Measure Θ) (ν : Measure Y) (L : Θ → Y → ℝ≥0∞) :
    Measure Y :=
  ν.withDensity (bayesPartitionFun P₀ L)

/-- Unfolding equation for `ProbabilityTheory.bayesMarginal`. -/
theorem bayesMarginal_def (P₀ : Measure Θ) (ν : Measure Y) (L : Θ → Y → ℝ≥0∞) :
    bayesMarginal P₀ ν L = ν.withDensity (bayesPartitionFun P₀ L) := by rfl

@[simp]
theorem bayesMarginal_apply (P₀ : Measure Θ) (ν : Measure Y) (L : Θ → Y → ℝ≥0∞)
    {s : Set Y} (hs : MeasurableSet s) :
    bayesMarginal P₀ ν L s = ∫⁻ y in s, bayesPartitionFun P₀ L y ∂ν := by
  rw [bayesMarginal_def, withDensity_apply _ hs]

/-- The joint parameter-observation measure
$\mathrm{d}P_{\Theta, Y}(\theta, y) = L(\theta, y)\,\mathrm{d}(P_0 \otimes \nu)(\theta, y)$. -/
noncomputable def bayesJoint (P₀ : Measure Θ) (ν : Measure Y) (L : Θ → Y → ℝ≥0∞) :
    Measure (Θ × Y) :=
  (P₀.prod ν).withDensity (fun p ↦ L p.1 p.2)

/-- Unfolding equation for `ProbabilityTheory.bayesJoint`. -/
theorem bayesJoint_def (P₀ : Measure Θ) (ν : Measure Y) (L : Θ → Y → ℝ≥0∞) :
    bayesJoint P₀ ν L = (P₀.prod ν).withDensity (fun p ↦ L p.1 p.2) := by rfl

@[simp]
theorem bayesJoint_apply (P₀ : Measure Θ) (ν : Measure Y) (L : Θ → Y → ℝ≥0∞)
    {s : Set (Θ × Y)} (hs : MeasurableSet s) :
    bayesJoint P₀ ν L s = ∫⁻ p in s, L p.1 p.2 ∂(P₀.prod ν) := by
  rw [bayesJoint_def, withDensity_apply _ hs]

end MeasureDefinitions

/-! ### Measure-Theoretic Foundations and Disintegration -/

section PointwiseFoundations

variable {Θ : Type u} {Y : Type v} [MeasurableSpace Θ]
variable {P₀ : Measure Θ} {L : Θ → Y → ℝ≥0∞}

/-- For any observation $y$ whose partition function is nonzero and finite, the posterior
measure `bayesPosteriorMeasure P₀ L y` is a probability measure. -/
theorem isProbabilityMeasure_bayesPosteriorMeasure {y : Y}
    (h0 : bayesPartitionFun P₀ L y ≠ 0) (htop : bayesPartitionFun P₀ L y ≠ ⊤) :
    IsProbabilityMeasure (bayesPosteriorMeasure P₀ L y) := by
  refine ⟨?_⟩
  rw [bayesPosteriorMeasure_apply, smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact ENNReal.inv_mul_cancel h0 htop

/-- For every observation $y$, `bayesPosteriorMeasure P₀ L y` has total mass at most $1$ and is
therefore a finite measure. -/
theorem isFiniteMeasure_bayesPosteriorMeasure (P₀ : Measure Θ) (L : Θ → Y → ℝ≥0∞) (y : Y) :
    IsFiniteMeasure (bayesPosteriorMeasure P₀ L y) := by
  refine ⟨?_⟩
  rw [bayesPosteriorMeasure_apply, smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  change (bayesPartitionFun P₀ L y)⁻¹ * bayesPartitionFun P₀ L y < ⊤
  by_cases h0 : bayesPartitionFun P₀ L y = 0
  · rw [h0]; simp
  · by_cases htop : bayesPartitionFun P₀ L y = ⊤
    · rw [htop]; simp
    · rw [ENNReal.inv_mul_cancel h0 htop]
      exact ENNReal.one_lt_top

private lemma lintegral_bayesPosteriorMeasure_eq {y : Y}
    (hLy : Measurable (fun θ ↦ L θ y)) {g : Θ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ θ, g θ ∂bayesPosteriorMeasure P₀ L y =
      (bayesPartitionFun P₀ L y)⁻¹ * ∫⁻ θ, L θ y * g θ ∂P₀ := by
  rw [bayesPosteriorMeasure_apply, lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul P₀ hLy hg]
  rfl

end PointwiseFoundations

section Foundations

variable {Θ : Type u} {Y : Type v} [MeasurableSpace Θ] [MeasurableSpace Y]
variable {P₀ : Measure Θ} {ν : Measure Y} {L : Θ → Y → ℝ≥0∞}

/-- The partition function $y \mapsto \int L(\theta, y)\,\mathrm{d}P_0(\theta)$ is measurable
whenever the likelihood density is jointly measurable and $P_0$ is $s$-finite. -/
theorem measurable_bayesPartitionFun [SFinite P₀] (hL : Measurable (Function.uncurry L)) :
    Measurable (bayesPartitionFun P₀ L) :=
  hL.lintegral_prod_left'

/-- The partition function integrates to $1$ with respect to the reference measure $\nu$ whenever
$P_0$ is a probability measure and $L(\theta, \cdot)$ is a $\nu$-probability density for
$P_0$-almost every $\theta$. -/
theorem lintegral_bayesPartitionFun [IsProbabilityMeasure P₀] [SFinite ν]
    (hL : Measurable (Function.uncurry L)) (hL_norm : ∀ᵐ θ ∂P₀, ∫⁻ y, L θ y ∂ν = 1) :
    ∫⁻ y, bayesPartitionFun P₀ L y ∂ν = 1 := by
  calc
    ∫⁻ y, bayesPartitionFun P₀ L y ∂ν
        = ∫⁻ y, ∫⁻ θ, L θ y ∂P₀ ∂ν := by simp only [bayesPartitionFun_apply]
    _ = ∫⁻ θ, ∫⁻ y, L θ y ∂ν ∂P₀ := (lintegral_lintegral_swap hL.aemeasurable).symm
    _ = ∫⁻ _θ, (1 : ℝ≥0∞) ∂P₀ := lintegral_congr_ae hL_norm
    _ = 1 := by simp

/-- The marginal observation measure `bayesMarginal P₀ ν L` is a probability measure. -/
theorem isProbabilityMeasure_bayesMarginal [IsProbabilityMeasure P₀] [SFinite ν]
    (hL : Measurable (Function.uncurry L)) (hL_norm : ∀ᵐ θ ∂P₀, ∫⁻ y, L θ y ∂ν = 1) :
    IsProbabilityMeasure (bayesMarginal P₀ ν L) := by
  refine ⟨?_⟩
  rw [bayesMarginal_apply _ _ _ MeasurableSet.univ, setLIntegral_univ]
  exact lintegral_bayesPartitionFun hL hL_norm

/-- The joint parameter-observation measure `bayesJoint P₀ ν L` is a probability measure. -/
theorem isProbabilityMeasure_bayesJoint [IsProbabilityMeasure P₀] [SFinite ν]
    (hL : Measurable (Function.uncurry L)) (hL_norm : ∀ᵐ θ ∂P₀, ∫⁻ y, L θ y ∂ν = 1) :
    IsProbabilityMeasure (bayesJoint P₀ ν L) := by
  refine ⟨?_⟩
  have hL' : Measurable (fun p : Θ × Y ↦ L p.1 p.2) := hL
  rw [bayesJoint_apply _ _ _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_prod _ hL'.aemeasurable]
  calc
    ∫⁻ θ, ∫⁻ y, L θ y ∂ν ∂P₀ = ∫⁻ _θ, (1 : ℝ≥0∞) ∂P₀ := lintegral_congr_ae hL_norm
    _ = 1 := by simp

private lemma bayesPartitionFun_ae_lt_top_nu [IsProbabilityMeasure P₀] [SFinite ν]
    (hL : Measurable (Function.uncurry L)) (hL_norm : ∀ᵐ θ ∂P₀, ∫⁻ y, L θ y ∂ν = 1) :
    ∀ᵐ y ∂ν, bayesPartitionFun P₀ L y < ⊤ := by
  refine ae_lt_top (measurable_bayesPartitionFun hL) ?_
  rw [lintegral_bayesPartitionFun hL hL_norm]
  exact ENNReal.one_ne_top

/-- Under the marginal observation measure `bayesMarginal P₀ ν L`, the partition function is
almost surely nonzero and finite. -/
theorem bayesPartitionFun_ae_ne_zero_and_ne_top [IsProbabilityMeasure P₀] [SFinite ν]
    (hL : Measurable (Function.uncurry L)) (hL_norm : ∀ᵐ θ ∂P₀, ∫⁻ y, L θ y ∂ν = 1) :
    ∀ᵐ y ∂bayesMarginal P₀ ν L,
      bayesPartitionFun P₀ L y ≠ 0 ∧ bayesPartitionFun P₀ L y ≠ ⊤ := by
  have h_lt_top_nu := bayesPartitionFun_ae_lt_top_nu hL hL_norm
  have h_ac : bayesMarginal P₀ ν L ≪ ν := withDensity_absolutelyContinuous ν _
  have h_lt_top_marg : ∀ᵐ y ∂bayesMarginal P₀ ν L, bayesPartitionFun P₀ L y < ⊤ :=
    h_ac.ae_le h_lt_top_nu
  have h_ne_top : ∀ᵐ y ∂bayesMarginal P₀ ν L, bayesPartitionFun P₀ L y ≠ ⊤ :=
    h_lt_top_marg.mono fun _ hy ↦ hy.ne
  have h_ne_zero : ∀ᵐ y ∂bayesMarginal P₀ ν L, bayesPartitionFun P₀ L y ≠ 0 := by
    rw [ae_iff]
    have hs : MeasurableSet {y : Y | ¬bayesPartitionFun P₀ L y ≠ 0} := by
      have hpre := (measurable_bayesPartitionFun (P₀ := P₀) hL)
        (measurableSet_singleton (0 : ℝ≥0∞))
      simpa only [Set.preimage_singleton, not_not] using hpre
    rw [bayesMarginal_apply _ _ _ hs]
    refine setLIntegral_eq_zero hs ?_
    intro y hy
    simpa only [Pi.zero_apply, Set.mem_ofPred_eq, not_not] using hy
  exact h_ne_zero.and h_ne_top

/-- Projection onto the second coordinate pushes the joint measure `bayesJoint P₀ ν L` forward
to the marginal observation measure `bayesMarginal P₀ ν L`. -/
theorem measurePreserving_snd_bayesJoint [SFinite P₀] [SFinite ν]
    (hL : Measurable (Function.uncurry L)) :
    MeasurePreserving Prod.snd (bayesJoint P₀ ν L) (bayesMarginal P₀ ν L) := by
  refine ⟨measurable_snd, ?_⟩
  ext s hs
  have hL' : Measurable (fun p : Θ × Y ↦ L p.1 p.2) := hL
  rw [Measure.map_apply measurable_snd hs, bayesMarginal_apply _ _ _ hs,
    bayesJoint_apply _ _ _ (measurable_snd hs)]
  have hpre : Prod.snd ⁻¹' s = (Set.univ : Set Θ) ×ˢ s := by
    ext ⟨θ, y⟩
    simp
  rw [hpre, setLIntegral_prod_symm _ hL'.aemeasurable.restrict]
  simp only [Measure.restrict_univ, bayesPartitionFun_apply]

/-- Disintegration (Bayes' rule) for `ℝ≥0∞`-valued measurable functions: integrating with respect
to the joint measure equals iterating the posterior integral under the marginal law. -/
theorem lintegral_bayesJoint_eq_bayesMarginal_posterior [IsProbabilityMeasure P₀] [SFinite ν]
    (hL : Measurable (Function.uncurry L)) (hL_norm : ∀ᵐ θ ∂P₀, ∫⁻ y, L θ y ∂ν = 1)
    {f : Θ → Y → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ p, f p.1 p.2 ∂bayesJoint P₀ ν L =
      ∫⁻ y, (∫⁻ θ, f θ y ∂bayesPosteriorMeasure P₀ L y) ∂bayesMarginal P₀ ν L := by
  have hL' : Measurable (fun p : Θ × Y ↦ L p.1 p.2) := hL
  have hf' : Measurable (fun p : Θ × Y ↦ f p.1 p.2) := hf
  have hZ_meas : Measurable (bayesPartitionFun P₀ L) := measurable_bayesPartitionFun hL
  have hZ_lt : ∀ᵐ y ∂ν, bayesPartitionFun P₀ L y < ⊤ :=
    bayesPartitionFun_ae_lt_top_nu hL hL_norm
  have hLf : Measurable (fun p : Θ × Y ↦ L p.1 p.2 * f p.1 p.2) := hL'.mul hf'
  rw [bayesJoint_def, lintegral_withDensity_eq_lintegral_mul (P₀.prod ν) hL' hf']
  simp only [Pi.mul_apply]
  rw [lintegral_prod_symm _ hLf.aemeasurable, bayesMarginal_def,
    lintegral_withDensity_eq_lintegral_mul_non_measurable ν hZ_meas hZ_lt]
  refine lintegral_congr_ae (hZ_lt.mono fun y hy ↦ ?_)
  have hLy : Measurable (fun θ ↦ L θ y) := hL.comp (measurable_id.prodMk measurable_const)
  have hfy : Measurable (fun θ ↦ f θ y) := hf.comp (measurable_id.prodMk measurable_const)
  simp only [Pi.mul_apply, lintegral_bayesPosteriorMeasure_eq hLy hfy]
  by_cases h0 : bayesPartitionFun P₀ L y = 0
  · rw [h0, zero_mul]
    have hL0 : ∀ᵐ θ ∂P₀, L θ y = 0 := (lintegral_eq_zero_iff hLy).mp h0
    have hmul0 : (fun θ ↦ L θ y * f θ y) =ᵐ[P₀] fun _ ↦ 0 :=
      hL0.mono fun θ hθ ↦ by simp [hθ]
    rw [lintegral_congr_ae hmul0, lintegral_zero]
  · rw [← mul_assoc, ENNReal.mul_inv_cancel h0 hy.ne, one_mul]

private lemma ae_lt_top_likelihood_prod [IsProbabilityMeasure P₀] [SFinite ν]
    (hL : Measurable (Function.uncurry L)) (hL_norm : ∀ᵐ θ ∂P₀, ∫⁻ y, L θ y ∂ν = 1) :
    ∀ᵐ p ∂(P₀.prod ν), L p.1 p.2 < ⊤ := by
  have hL' : Measurable (fun p : Θ × Y ↦ L p.1 p.2) := hL
  refine ae_lt_top hL' ?_
  rw [lintegral_prod _ hL'.aemeasurable]
  have h1 : ∫⁻ θ, ∫⁻ y, L θ y ∂ν ∂P₀ = 1 := by
    calc
      ∫⁻ θ, ∫⁻ y, L θ y ∂ν ∂P₀ = ∫⁻ _θ, (1 : ℝ≥0∞) ∂P₀ := lintegral_congr_ae hL_norm
      _ = 1 := by simp
  rw [h1]
  exact ENNReal.one_ne_top

private lemma integral_bayesJoint_congr_nu [IsProbabilityMeasure P₀] [SFinite ν]
    (hL : Measurable (Function.uncurry L)) (hL_norm : ∀ᵐ θ ∂P₀, ∫⁻ y, L θ y ∂ν = 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Θ → Y → E) :
    ∀ᵐ y ∂ν,
      (bayesPartitionFun P₀ L y).toReal • (∫ θ, f θ y ∂bayesPosteriorMeasure P₀ L y) =
        ∫ θ, (L θ y).toReal • f θ y ∂P₀ := by
  refine (bayesPartitionFun_ae_lt_top_nu hL hL_norm).mono fun y hy ↦ ?_
  have hLy : Measurable (fun θ ↦ L θ y) := hL.comp (measurable_id.prodMk measurable_const)
  have hLy_lt : ∀ᵐ θ ∂P₀, L θ y < ⊤ := ae_lt_top hLy hy.ne
  rw [bayesPosteriorMeasure_apply, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hLy hLy_lt, smul_smul]
  by_cases h0 : bayesPartitionFun P₀ L y = 0
  · rw [h0, ENNReal.toReal_zero, zero_mul, zero_smul]
    have hL0 : ∀ᵐ θ ∂P₀, L θ y = 0 := (lintegral_eq_zero_iff hLy).mp h0
    symm
    refine integral_eq_zero_of_ae (hL0.mono fun θ hθ ↦ ?_)
    simp [hθ]
  · rw [← ENNReal.toReal_mul, ENNReal.mul_inv_cancel h0 hy.ne, ENNReal.toReal_one, one_smul]

/-- Disintegration (Bayes' rule) for Bochner-integrable functions taking values in a real normed
vector space: the joint expectation equals the marginal expectation of the posterior expectation. -/
theorem integral_bayesJoint_eq_bayesMarginal_posterior [IsProbabilityMeasure P₀] [SFinite ν]
    (hL : Measurable (Function.uncurry L)) (hL_norm : ∀ᵐ θ ∂P₀, ∫⁻ y, L θ y ∂ν = 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Θ → Y → E} (hf : Integrable (fun p : Θ × Y ↦ f p.1 p.2) (bayesJoint P₀ ν L)) :
    ∫ p, f p.1 p.2 ∂bayesJoint P₀ ν L =
      ∫ y, (∫ θ, f θ y ∂bayesPosteriorMeasure P₀ L y) ∂bayesMarginal P₀ ν L := by
  have hL' : Measurable (fun p : Θ × Y ↦ L p.1 p.2) := hL
  have hL_lt := ae_lt_top_likelihood_prod hL hL_norm
  have hZ_meas : Measurable (bayesPartitionFun P₀ L) := measurable_bayesPartitionFun hL
  have hZ_lt := bayesPartitionFun_ae_lt_top_nu hL hL_norm
  have hf_prod : Integrable (fun p : Θ × Y ↦ (L p.1 p.2).toReal • f p.1 p.2) (P₀.prod ν) :=
    (integrable_withDensity_iff_integrable_smul' hL' hL_lt).mp hf
  rw [bayesJoint_def, integral_withDensity_eq_integral_toReal_smul hL' hL_lt,
    integral_prod_symm _ hf_prod, bayesMarginal_def,
    integral_withDensity_eq_integral_toReal_smul hZ_meas hZ_lt]
  exact integral_congr_ae ((integral_bayesJoint_congr_nu hL hL_norm f).mono fun _ h ↦ h.symm)

/-- If `(θ, y) ↦ f θ y` is integrable under the joint law, then `θ ↦ f θ y` is integrable under
the posterior measure for `bayesMarginal`-almost every `y`. -/
theorem ae_integrable_bayesPosteriorMeasure [IsProbabilityMeasure P₀] [SFinite ν]
    (hL : Measurable (Function.uncurry L)) (hL_norm : ∀ᵐ θ ∂P₀, ∫⁻ y, L θ y ∂ν = 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Θ → Y → E} (hf : Integrable (fun p : Θ × Y ↦ f p.1 p.2) (bayesJoint P₀ ν L)) :
    ∀ᵐ y ∂bayesMarginal P₀ ν L, Integrable (fun θ ↦ f θ y) (bayesPosteriorMeasure P₀ L y) := by
  have hL' : Measurable (fun p : Θ × Y ↦ L p.1 p.2) := hL
  have hL_lt := ae_lt_top_likelihood_prod hL hL_norm
  have hZ_lt := bayesPartitionFun_ae_lt_top_nu hL hL_norm
  have hf_prod : Integrable (fun p : Θ × Y ↦ (L p.1 p.2).toReal • f p.1 p.2) (P₀.prod ν) :=
    (integrable_withDensity_iff_integrable_smul' hL' hL_lt).mp hf
  have hf_ae_nu : ∀ᵐ y ∂ν, Integrable (fun θ ↦ (L θ y).toReal • f θ y) P₀ :=
    hf_prod.prod_left_ae
  have h_ac : bayesMarginal P₀ ν L ≪ ν := withDensity_absolutelyContinuous ν _
  have h_marg1 : ∀ᵐ y ∂bayesMarginal P₀ ν L,
      Integrable (fun θ ↦ (L θ y).toReal • f θ y) P₀ ∧ bayesPartitionFun P₀ L y < ⊤ :=
    h_ac.ae_le (hf_ae_nu.and hZ_lt)
  have h_comb := h_marg1.and (bayesPartitionFun_ae_ne_zero_and_ne_top hL hL_norm)
  refine h_comb.mono fun y hy ↦ ?_
  rcases hy with ⟨⟨hint, hlt⟩, ⟨h0, _⟩⟩
  have hLy : Measurable (fun θ ↦ L θ y) := hL.comp (measurable_id.prodMk measurable_const)
  have hLy_lt : ∀ᵐ θ ∂P₀, L θ y < ⊤ := ae_lt_top hLy hlt.ne
  have hint_wd : Integrable (fun θ ↦ f θ y) (P₀.withDensity (fun θ ↦ L θ y)) :=
    (integrable_withDensity_iff_integrable_smul' hLy hLy_lt).mpr hint
  rw [bayesPosteriorMeasure_apply]
  exact hint_wd.smul_measure (ENNReal.inv_ne_top.mpr h0)

/-- If `(θ, y) ↦ f θ y` is integrable under the joint law, then the posterior expectation
`y ↦ bayesExpect P₀ L y (fun θ ↦ f θ y)` is integrable under the marginal observation law. -/
theorem integrable_bayesExpect [IsProbabilityMeasure P₀] [SFinite ν]
    (hL : Measurable (Function.uncurry L)) (hL_norm : ∀ᵐ θ ∂P₀, ∫⁻ y, L θ y ∂ν = 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Θ → Y → E} (hf : Integrable (fun p : Θ × Y ↦ f p.1 p.2) (bayesJoint P₀ ν L)) :
    Integrable (fun y ↦ bayesExpect P₀ L y (fun θ ↦ f θ y)) (bayesMarginal P₀ ν L) := by
  have hL' : Measurable (fun p : Θ × Y ↦ L p.1 p.2) := hL
  have hL_lt := ae_lt_top_likelihood_prod hL hL_norm
  have hZ_meas : Measurable (bayesPartitionFun P₀ L) := measurable_bayesPartitionFun hL
  have hZ_lt := bayesPartitionFun_ae_lt_top_nu hL hL_norm
  have hf_prod : Integrable (fun p : Θ × Y ↦ (L p.1 p.2).toReal • f p.1 p.2) (P₀.prod ν) :=
    (integrable_withDensity_iff_integrable_smul' hL' hL_lt).mp hf
  have hint_nu : Integrable (fun y ↦ ∫ θ, (L θ y).toReal • f θ y ∂P₀) ν :=
    hf_prod.integral_prod_right
  rw [bayesMarginal_def, integrable_withDensity_iff_integrable_smul' hZ_meas hZ_lt]
  exact hint_nu.congr ((integral_bayesJoint_congr_nu hL hL_norm f).mono fun _ h ↦ h.symm)

private lemma integrable_snd_bayesJoint [SFinite P₀] [SFinite ν]
    (hL : Measurable (Function.uncurry L))
    {E : Type*} [NormedAddCommGroup E]
    {g : Y → E} (hg : Integrable g (bayesMarginal P₀ ν L)) :
    Integrable (fun p : Θ × Y ↦ g p.2) (bayesJoint P₀ ν L) := by
  have hmp := measurePreserving_snd_bayesJoint (P₀ := P₀) (ν := ν) hL
  exact (memLp_one_iff_integrable.mp
    ((memLp_one_iff_integrable.mpr hg).comp_measurePreserving hmp))

private lemma integral_snd_bayesJoint [SFinite P₀] [SFinite ν]
    (hL : Measurable (Function.uncurry L))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Y → E} (hg : AEStronglyMeasurable g (bayesMarginal P₀ ν L)) :
    ∫ p, g p.2 ∂bayesJoint P₀ ν L = ∫ y, g y ∂bayesMarginal P₀ ν L := by
  have hmp := measurePreserving_snd_bayesJoint (P₀ := P₀) (ν := ν) hL
  rw [← hmp.map_eq, integral_map measurable_snd.aemeasurable (by rwa [hmp.map_eq])]

end Foundations

/-! ### General Multi-Replica, Single-Replica, and Two-Replica Nishimori Identities -/

section NishimoriGeneral

variable {Θ : Type u} {Y : Type v} [MeasurableSpace Θ] [MeasurableSpace Y]
variable {P₀ : Measure Θ} {ν : Measure Y} {L : Θ → Y → ℝ≥0∞}

private lemma measurable_lintegral_bayesPosteriorMeasure [SFinite P₀]
    (hL : Measurable (Function.uncurry L))
    {α : Type*} [MeasurableSpace α] {g : α → Y → Θ → ℝ≥0∞}
    (hg : Measurable (fun x : (α × Y) × Θ ↦ g x.1.1 x.1.2 x.2)) :
    Measurable (fun p : α × Y ↦
      ∫⁻ θ', g p.1 p.2 θ' ∂bayesPosteriorMeasure P₀ L p.2) := by
  have h_eq :
      (fun p : α × Y ↦ ∫⁻ θ', g p.1 p.2 θ' ∂bayesPosteriorMeasure P₀ L p.2) =
      fun p : α × Y ↦ (bayesPartitionFun P₀ L p.2)⁻¹ * ∫⁻ θ', L θ' p.2 * g p.1 p.2 θ' ∂P₀ := by
    ext ⟨a, y⟩
    have hLy : Measurable (fun θ' ↦ L θ' y) := hL.comp (measurable_id.prodMk measurable_const)
    have hgy : Measurable (fun θ' ↦ g a y θ') :=
      hg.comp ((measurable_const (a := (a, y))).prodMk measurable_id)
    exact lintegral_bayesPosteriorMeasure_eq hLy hgy
  rw [h_eq]
  have hZ_inv : Measurable (fun p : α × Y ↦ (bayesPartitionFun P₀ L p.2)⁻¹) :=
    ((measurable_bayesPartitionFun (P₀ := P₀) hL).comp measurable_snd).inv
  have hprod_in : Measurable (fun q : Θ × (α × Y) ↦ L q.1 q.2.2 * g q.2.1 q.2.2 q.1) :=
    (hL.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).mul
      (hg.comp (measurable_snd.prodMk measurable_fst))
  exact hZ_inv.mul hprod_in.lintegral_prod_left'

private lemma measurable_lintegral_pi_bayesPosteriorMeasure [SFinite P₀]
    (hL : Measurable (Function.uncurry L)) :
    ∀ {n : ℕ} {α : Type u} [MeasurableSpace α] {g : α → Y → (Fin n → Θ) → ℝ≥0∞},
      Measurable (fun x : (α × Y) × (Fin n → Θ) ↦ g x.1.1 x.1.2 x.2) →
      Measurable (fun p : α × Y ↦
        ∫⁻ θs, g p.1 p.2 θs ∂Measure.pi (fun _ : Fin n ↦ bayesPosteriorMeasure P₀ L p.2))
  | 0, α, _, g, hg => by
      have h_eq :
          (fun p : α × Y ↦
            ∫⁻ θs, g p.1 p.2 θs ∂Measure.pi (fun _ : Fin 0 ↦ bayesPosteriorMeasure P₀ L p.2)) =
          fun p : α × Y ↦ g p.1 p.2 Fin.elim0 := by
        ext p
        have : IsFiniteMeasure (bayesPosteriorMeasure P₀ L p.2) :=
          isFiniteMeasure_bayesPosteriorMeasure P₀ L p.2
        have h_pi : Measure.pi (fun _ : Fin 0 ↦ bayesPosteriorMeasure P₀ L p.2) =
            Measure.dirac Fin.elim0 := by
          ext s hs
          by_cases hmem : Fin.elim0 ∈ s
          · have hs_univ : s = Set.univ := Set.eq_univ_of_forall fun f ↦ by
              rwa [Subsingleton.elim f Fin.elim0]
            rw [hs_univ, Measure.pi_univ, Measure.dirac_apply' _ MeasurableSet.univ,
              Set.indicator_of_mem (Set.mem_univ _)]
            simp
          · have hs_empty : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun f hf ↦
              hmem (by rwa [Subsingleton.elim Fin.elim0 f])
            simp [hs_empty]
        have hg_p : Measurable (fun θs : Fin 0 → Θ ↦ g p.1 p.2 θs) :=
          hg.comp ((measurable_const (a := p)).prodMk measurable_id)
        rw [h_pi, lintegral_dirac' _ hg_p]
      rw [h_eq]
      exact hg.comp (measurable_id.prodMk measurable_const)
  | n + 1, α, _, g, hg => by
      let e : Θ × (Fin n → Θ) ≃ᵐ (Fin (n + 1) → Θ) :=
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Θ) 0).symm
      let g' : (α × Θ) → Y → (Fin n → Θ) → ℝ≥0∞ :=
        fun a y θs ↦ g a.1 y (e (a.2, θs))
      have hg' : Measurable (fun x : ((α × Θ) × Y) × (Fin n → Θ) ↦ g' x.1.1 x.1.2 x.2) := by
        have hmap : Measurable (fun x : ((α × Θ) × Y) × (Fin n → Θ) ↦
            ((x.1.1.1, x.1.2), e (x.1.1.2, x.2))) :=
          ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
            (measurable_snd.comp measurable_fst)).prodMk
            (e.measurable.comp ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
              measurable_snd))
        exact hg.comp hmap
      have h_ih : Measurable (fun p : (α × Θ) × Y ↦
          ∫⁻ θs, g' p.1 p.2 θs ∂Measure.pi (fun _ : Fin n ↦ bayesPosteriorMeasure P₀ L p.2)) :=
        measurable_lintegral_pi_bayesPosteriorMeasure hL hg'
      have h_eq :
          (fun p : α × Y ↦
            ∫⁻ θs, g p.1 p.2 θs
              ∂Measure.pi (fun _ : Fin (n + 1) ↦ bayesPosteriorMeasure P₀ L p.2)) =
          fun p : α × Y ↦
            (bayesPartitionFun P₀ L p.2)⁻¹ *
              ∫⁻ θ', L θ' p.2 *
                (∫⁻ θs, g p.1 p.2 (e (θ', θs))
                  ∂Measure.pi (fun _ : Fin n ↦ bayesPosteriorMeasure P₀ L p.2)) ∂P₀ := by
        ext ⟨a, y⟩
        have : IsFiniteMeasure (bayesPosteriorMeasure P₀ L y) :=
          isFiniteMeasure_bayesPosteriorMeasure P₀ L y
        have hmp := (measurePreserving_piFinSuccAbove
          (fun _ : Fin (n + 1) ↦ bayesPosteriorMeasure P₀ L y) 0).symm
        have hinner_meas : Measurable (fun θ' : Θ ↦
            ∫⁻ θs, g a y (e (θ', θs))
              ∂Measure.pi (fun _ : Fin n ↦ bayesPosteriorMeasure P₀ L y)) :=
          h_ih.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
        have hLy : Measurable (fun θ' ↦ L θ' y) :=
          hL.comp (measurable_id.prodMk measurable_const)
        have hg_ay : Measurable (fun θs : Fin (n + 1) → Θ ↦ g a y θs) :=
          hg.comp ((measurable_const (a := (a, y))).prodMk measurable_id)
        rw [← hmp.lintegral_comp hg_ay]
        have hprod_meas : Measurable (fun q : Θ × (Fin n → Θ) ↦ g a y (e q)) :=
          hg_ay.comp e.measurable
        have h_pi_eq :
            ∫⁻ q, g a y (e q)
              ∂((bayesPosteriorMeasure P₀ L y).prod
                (Measure.pi (fun _ : Fin n ↦ bayesPosteriorMeasure P₀ L y))) =
            ∫⁻ θ', (∫⁻ θs, g a y (e (θ', θs))
              ∂Measure.pi (fun _ : Fin n ↦ bayesPosteriorMeasure P₀ L y))
              ∂bayesPosteriorMeasure P₀ L y :=
          lintegral_prod _ hprod_meas.aemeasurable
        rw [h_pi_eq, lintegral_bayesPosteriorMeasure_eq hLy hinner_meas]
      rw [h_eq]
      have hZ_inv : Measurable (fun p : α × Y ↦ (bayesPartitionFun P₀ L p.2)⁻¹) :=
        ((measurable_bayesPartitionFun (P₀ := P₀) hL).comp measurable_snd).inv
      have hprod_in : Measurable (fun q : Θ × (α × Y) ↦
          L q.1 q.2.2 *
            ∫⁻ θs, g q.2.1 q.2.2 (e (q.1, θs))
              ∂Measure.pi (fun _ : Fin n ↦ bayesPosteriorMeasure P₀ L q.2.2)) := by
        have h1 : Measurable (fun q : Θ × (α × Y) ↦ L q.1 q.2.2) :=
          hL.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
        have h2 : Measurable (fun q : Θ × (α × Y) ↦
            ∫⁻ θs, g' (q.2.1, q.1) q.2.2 θs
              ∂Measure.pi (fun _ : Fin n ↦ bayesPosteriorMeasure P₀ L q.2.2)) :=
          h_ih.comp (((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk
            (measurable_snd.comp measurable_snd))
        exact h1.mul h2
      exact hZ_inv.mul hprod_in.lintegral_prod_left'

/-- General $n$-replica Nishimori identity for `ℝ≥0∞`-valued measurable functions: replacing the
planted parameter $\theta$ drawn jointly with $Y$ by an additional independent posterior sample
$\theta_1 \sim P(\cdot \mid Y)$ preserves the expectation. -/
theorem nishimori_lintegral [IsProbabilityMeasure P₀] [SFinite ν]
    (hL : Measurable (Function.uncurry L)) (hL_norm : ∀ᵐ θ ∂P₀, ∫⁻ y, L θ y ∂ν = 1)
    {n : ℕ} {f : Y → Θ → (Fin n → Θ) → ℝ≥0∞}
    (hf : Measurable (fun x : (Θ × Y) × (Fin n → Θ) ↦ f x.1.2 x.1.1 x.2)) :
    ∫⁻ p, (∫⁻ θs, f p.2 p.1 θs
        ∂Measure.pi (fun _ : Fin n ↦ bayesPosteriorMeasure P₀ L p.2)) ∂bayesJoint P₀ ν L =
      ∫⁻ y, (∫⁻ θ₁, ∫⁻ θs, f y θ₁ θs
        ∂Measure.pi (fun _ : Fin n ↦ bayesPosteriorMeasure P₀ L y)
        ∂bayesPosteriorMeasure P₀ L y) ∂bayesMarginal P₀ ν L := by
  let F : Θ → Y → ℝ≥0∞ :=
    fun θ y ↦ ∫⁻ θs, f y θ θs ∂Measure.pi (fun _ : Fin n ↦ bayesPosteriorMeasure P₀ L y)
  have hF : Measurable (Function.uncurry F) :=
    measurable_lintegral_pi_bayesPosteriorMeasure hL
      (g := fun θ y θs ↦ f y θ θs) hf
  exact lintegral_bayesJoint_eq_bayesMarginal_posterior hL hL_norm hF

/-- General $n$-replica Nishimori identity for real-valued measurable observables with finite
joint-replica $L^1$ norm. -/
theorem nishimori_multi [IsProbabilityMeasure P₀] [SFinite ν]
    (hL : Measurable (Function.uncurry L)) (hL_norm : ∀ᵐ θ ∂P₀, ∫⁻ y, L θ y ∂ν = 1)
    {n : ℕ} {f : Y → Θ → (Fin n → Θ) → ℝ}
    (hf : Measurable (fun x : (Θ × Y) × (Fin n → Θ) ↦ f x.1.2 x.1.1 x.2))
    (hint : ∫⁻ p, (∫⁻ θs, ‖f p.2 p.1 θs‖ₑ
        ∂Measure.pi (fun _ : Fin n ↦ bayesPosteriorMeasure P₀ L p.2))
        ∂bayesJoint P₀ ν L < ⊤) :
    ∫ p, (∫ θs, f p.2 p.1 θs
        ∂Measure.pi (fun _ : Fin n ↦ bayesPosteriorMeasure P₀ L p.2)) ∂bayesJoint P₀ ν L =
      ∫ y, (∫ θ₁, ∫ θs, f y θ₁ θs
        ∂Measure.pi (fun _ : Fin n ↦ bayesPosteriorMeasure P₀ L y)
        ∂bayesPosteriorMeasure P₀ L y) ∂bayesMarginal P₀ ν L := by
  have hnorm_meas : Measurable (fun p : Θ × Y ↦
      ∫⁻ θs, ‖f p.2 p.1 θs‖ₑ ∂Measure.pi (fun _ : Fin n ↦ bayesPosteriorMeasure P₀ L p.2)) :=
    measurable_lintegral_pi_bayesPosteriorMeasure hL
      (g := fun θ y θs ↦ ‖f y θ θs‖ₑ) hf.eNorm
  have hpos_meas : Measurable (fun p : Θ × Y ↦
      (∫⁻ θs, ENNReal.ofReal (f p.2 p.1 θs)
        ∂Measure.pi (fun _ : Fin n ↦ bayesPosteriorMeasure P₀ L p.2)).toReal) :=
    (measurable_lintegral_pi_bayesPosteriorMeasure hL
      (g := fun θ y θs ↦ ENNReal.ofReal (f y θ θs))
      (ENNReal.measurable_ofReal.comp hf)).ennreal_toReal
  have hneg_meas : Measurable (fun p : Θ × Y ↦
      (∫⁻ θs, ENNReal.ofReal (-f p.2 p.1 θs)
        ∂Measure.pi (fun _ : Fin n ↦ bayesPosteriorMeasure P₀ L p.2)).toReal) :=
    (measurable_lintegral_pi_bayesPosteriorMeasure hL
      (g := fun θ y θs ↦ ENNReal.ofReal (-f y θ θs))
      (ENNReal.measurable_ofReal.comp hf.neg)).ennreal_toReal
  have h_ae_lt : ∀ᵐ p ∂bayesJoint P₀ ν L,
      ∫⁻ θs, ‖f p.2 p.1 θs‖ₑ ∂Measure.pi (fun _ : Fin n ↦ bayesPosteriorMeasure P₀ L p.2) < ⊤ :=
    ae_lt_top hnorm_meas hint.ne
  have h_ae_eq : (fun p : Θ × Y ↦
      ∫ θs, f p.2 p.1 θs ∂Measure.pi (fun _ : Fin n ↦ bayesPosteriorMeasure P₀ L p.2))
      =ᵐ[bayesJoint P₀ ν L]
      fun p : Θ × Y ↦
        (∫⁻ θs, ENNReal.ofReal (f p.2 p.1 θs)
          ∂Measure.pi (fun _ : Fin n ↦ bayesPosteriorMeasure P₀ L p.2)).toReal -
        (∫⁻ θs, ENNReal.ofReal (-f p.2 p.1 θs)
          ∂Measure.pi (fun _ : Fin n ↦ bayesPosteriorMeasure P₀ L p.2)).toReal := by
    refine h_ae_lt.mono fun p hp ↦ ?_
    have hfp_meas : Measurable (fun θs ↦ f p.2 p.1 θs) :=
      hf.comp (measurable_const.prodMk measurable_id)
    have hfp_int : Integrable (fun θs ↦ f p.2 p.1 θs)
        (Measure.pi (fun _ : Fin n ↦ bayesPosteriorMeasure P₀ L p.2)) :=
      ⟨hfp_meas.aestronglyMeasurable, hp⟩
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hfp_int
  let F : Θ → Y → ℝ :=
    fun θ y ↦ ∫ θs, f y θ θs ∂Measure.pi (fun _ : Fin n ↦ bayesPosteriorMeasure P₀ L y)
  have hF_int : Integrable (fun p : Θ × Y ↦ F p.1 p.2) (bayesJoint P₀ ν L) := by
    refine ⟨(hpos_meas.sub hneg_meas).aestronglyMeasurable.congr h_ae_eq.symm, ?_⟩
    have h_le : ∀ p : Θ × Y,
        ‖F p.1 p.2‖ₑ ≤
        ∫⁻ θs, ‖f p.2 p.1 θs‖ₑ
          ∂Measure.pi (fun _ : Fin n ↦ bayesPosteriorMeasure P₀ L p.2) :=
      fun p ↦ eNorm_integral_le_lintegral_eNorm _
    exact (lintegral_mono h_le).trans_lt hint
  exact integral_bayesJoint_eq_bayesMarginal_posterior hL hL_norm (f := F) hF_int

/-- Single-replica Nishimori identity (law of total expectation): the joint expectation of
$g(Y, \theta)$ equals the marginal expectation of its posterior mean
$\mathbb{E}[g(Y, \theta) \mid Y]$. -/
theorem nishimori_single [IsProbabilityMeasure P₀] [SFinite ν]
    (hL : Measurable (Function.uncurry L)) (hL_norm : ∀ᵐ θ ∂P₀, ∫⁻ y, L θ y ∂ν = 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Y → Θ → E} (hg : Integrable (fun p : Θ × Y ↦ g p.2 p.1) (bayesJoint P₀ ν L)) :
    ∫ p, g p.2 p.1 ∂bayesJoint P₀ ν L =
      ∫ y, bayesExpect P₀ L y (g y) ∂bayesMarginal P₀ ν L := by
  simpa only [bayesExpect_apply] using
    integral_bayesJoint_eq_bayesMarginal_posterior hL hL_norm (f := fun θ y ↦ g y θ) hg

/-- Two-replica Nishimori identity: the joint expectation of a function of the planted signal
$\theta$ and one independent posterior sample $\theta' \sim P(\cdot \mid Y)$ equals the
expectation over two independent posterior samples
$(\theta, \theta') \sim P(\cdot \mid Y)^{\otimes 2}$. -/
theorem nishimori_pair [IsProbabilityMeasure P₀] [SFinite ν]
    (hL : Measurable (Function.uncurry L)) (hL_norm : ∀ᵐ θ ∂P₀, ∫⁻ y, L θ y ∂ν = 1)
    {f : Y → Θ → Θ → ℝ}
    (hf : Measurable (fun x : (Θ × Y) × Θ ↦ f x.1.2 x.1.1 x.2))
    (hint : ∫⁻ p, (∫⁻ θ', ‖f p.2 p.1 θ'‖ₑ ∂bayesPosteriorMeasure P₀ L p.2)
        ∂bayesJoint P₀ ν L < ⊤) :
    ∫ p, (∫ θ', f p.2 p.1 θ' ∂bayesPosteriorMeasure P₀ L p.2) ∂bayesJoint P₀ ν L =
      ∫ y, (∫ θ, ∫ θ', f y θ θ' ∂bayesPosteriorMeasure P₀ L y
        ∂bayesPosteriorMeasure P₀ L y) ∂bayesMarginal P₀ ν L := by
  have hnorm_meas : Measurable (fun p : Θ × Y ↦
      ∫⁻ θ', ‖f p.2 p.1 θ'‖ₑ ∂bayesPosteriorMeasure P₀ L p.2) :=
    measurable_lintegral_bayesPosteriorMeasure hL
      (g := fun θ y θ' ↦ ‖f y θ θ'‖ₑ) hf.eNorm
  have hpos_meas : Measurable (fun p : Θ × Y ↦
      (∫⁻ θ', ENNReal.ofReal (f p.2 p.1 θ') ∂bayesPosteriorMeasure P₀ L p.2).toReal) :=
    (measurable_lintegral_bayesPosteriorMeasure hL
      (g := fun θ y θ' ↦ ENNReal.ofReal (f y θ θ'))
      (ENNReal.measurable_ofReal.comp hf)).ennreal_toReal
  have hneg_meas : Measurable (fun p : Θ × Y ↦
      (∫⁻ θ', ENNReal.ofReal (-f p.2 p.1 θ') ∂bayesPosteriorMeasure P₀ L p.2).toReal) :=
    (measurable_lintegral_bayesPosteriorMeasure hL
      (g := fun θ y θ' ↦ ENNReal.ofReal (-f y θ θ'))
      (ENNReal.measurable_ofReal.comp hf.neg)).ennreal_toReal
  have h_ae_lt : ∀ᵐ p ∂bayesJoint P₀ ν L,
      ∫⁻ θ', ‖f p.2 p.1 θ'‖ₑ ∂bayesPosteriorMeasure P₀ L p.2 < ⊤ :=
    ae_lt_top hnorm_meas hint.ne
  have h_ae_eq : (fun p : Θ × Y ↦ ∫ θ', f p.2 p.1 θ' ∂bayesPosteriorMeasure P₀ L p.2)
      =ᵐ[bayesJoint P₀ ν L]
      fun p : Θ × Y ↦
        (∫⁻ θ', ENNReal.ofReal (f p.2 p.1 θ') ∂bayesPosteriorMeasure P₀ L p.2).toReal -
        (∫⁻ θ', ENNReal.ofReal (-f p.2 p.1 θ') ∂bayesPosteriorMeasure P₀ L p.2).toReal := by
    refine h_ae_lt.mono fun p hp ↦ ?_
    have hfp_meas : Measurable (fun θ' ↦ f p.2 p.1 θ') :=
      hf.comp (measurable_const.prodMk measurable_id)
    have hfp_int : Integrable (fun θ' ↦ f p.2 p.1 θ') (bayesPosteriorMeasure P₀ L p.2) :=
      ⟨hfp_meas.aestronglyMeasurable, hp⟩
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hfp_int
  let F : Θ → Y → ℝ := fun θ y ↦ ∫ θ', f y θ θ' ∂bayesPosteriorMeasure P₀ L y
  have hF_int : Integrable (fun p : Θ × Y ↦ F p.1 p.2) (bayesJoint P₀ ν L) := by
    refine ⟨(hpos_meas.sub hneg_meas).aestronglyMeasurable.congr h_ae_eq.symm, ?_⟩
    have h_le : ∀ p : Θ × Y,
        ‖F p.1 p.2‖ₑ ≤ ∫⁻ θ', ‖f p.2 p.1 θ'‖ₑ ∂bayesPosteriorMeasure P₀ L p.2 :=
      fun p ↦ eNorm_integral_le_lintegral_eNorm _
    exact (lintegral_mono h_le).trans_lt hint
  exact integral_bayesJoint_eq_bayesMarginal_posterior hL hL_norm (f := F) hF_int

end NishimoriGeneral

/-! ### Hilbert-Space Orthogonality and MMSE Nishimori Identities -/

section NishimoriHilbert

variable {Θ : Type u} {Y : Type v} [MeasurableSpace Θ] [MeasurableSpace Y]
variable {P₀ : Measure Θ} {ν : Measure Y} {L : Θ → Y → ℝ≥0∞}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma integral_inner_const_right {μ : Measure Θ} {g : Θ → E} (hg : Integrable g μ)
    (a : E) :
    ∫ θ, @inner ℝ E _ (g θ) a ∂μ = @inner ℝ E _ (∫ θ, g θ ∂μ) a := by
  have h := (innerSL ℝ a).integral_comp_comm hg
  simpa only [innerSL_apply_apply, real_inner_comm] using h

private lemma integral_inner_const_left {μ : Measure Θ} {g : Θ → E} (hg : Integrable g μ)
    (a : E) :
    ∫ θ, @inner ℝ E _ a (g θ) ∂μ = @inner ℝ E _ a (∫ θ, g θ ∂μ) := by
  simpa only [innerSL_apply_apply] using (innerSL ℝ a).integral_comp_comm hg

private lemma integral_norm_sub_sq_eq {μ : Measure Θ} [IsProbabilityMeasure μ]
    {g : Θ → E} (hg1 : Integrable g μ) (hg2 : Integrable (fun θ ↦ ‖g θ‖ ^ 2) μ) (a : E) :
    ∫ θ, ‖g θ - a‖ ^ 2 ∂μ =
      (∫ θ, ‖g θ‖ ^ 2 ∂μ) - 2 * @inner ℝ E _ (∫ θ, g θ ∂μ) a + ‖a‖ ^ 2 := by
  have h_in : Integrable (fun θ ↦ @inner ℝ E _ (g θ) a) μ := by
    simpa only [innerSL_apply_apply, real_inner_comm] using (innerSL ℝ a).integrable_comp hg1
  have h_sub : Integrable (fun θ ↦ ‖g θ‖ ^ 2 - 2 * @inner ℝ E _ (g θ) a) μ :=
    hg2.sub (h_in.const_mul 2)
  have h_eq : (fun θ ↦ ‖g θ - a‖ ^ 2) =
      fun θ ↦ (‖g θ‖ ^ 2 - 2 * @inner ℝ E _ (g θ) a) + ‖a‖ ^ 2 := by
    ext θ
    rw [norm_sub_sq_real]
  rw [h_eq, integral_add h_sub (integrable_const _),
    integral_sub hg2 (h_in.const_mul 2), integral_const_mul,
    integral_inner_const_right hg1 a, integral_const]
  simp

private lemma norm_sq_integral_le_integral_norm_sq {μ : Measure Θ} [IsProbabilityMeasure μ]
    {g : Θ → E} (hg1 : Integrable g μ) (hg2 : Integrable (fun θ ↦ ‖g θ‖ ^ 2) μ) :
    ‖∫ θ, g θ ∂μ‖ ^ 2 ≤ ∫ θ, ‖g θ‖ ^ 2 ∂μ := by
  have h0 : 0 ≤ ∫ θ, ‖g θ - ∫ θ', g θ' ∂μ‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [integral_norm_sub_sq_eq hg1 hg2 (∫ θ', g θ' ∂μ), real_inner_self_eq_norm_sq] at h0
  linarith

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma integrable_of_integrable_norm_sq_bayesJoint [IsProbabilityMeasure P₀] [SFinite ν]
    (hL : Measurable (Function.uncurry L)) (hL_norm : ∀ᵐ θ ∂P₀, ∫⁻ y, L θ y ∂ν = 1)
    {v : Y → Θ → E} (hv : StronglyMeasurable (fun p : Θ × Y ↦ v p.2 p.1))
    (hv2 : Integrable (fun p : Θ × Y ↦ ‖v p.2 p.1‖ ^ 2) (bayesJoint P₀ ν L)) :
    Integrable (fun p : Θ × Y ↦ v p.2 p.1) (bayesJoint P₀ ν L) := by
  have : IsProbabilityMeasure (bayesJoint P₀ ν L) := isProbabilityMeasure_bayesJoint hL hL_norm
  exact ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mpr hv2).integrable one_le_two

private lemma integrable_norm_sq_bayesExpect [IsProbabilityMeasure P₀] [SFinite ν]
    (hL : Measurable (Function.uncurry L)) (hL_norm : ∀ᵐ θ ∂P₀, ∫⁻ y, L θ y ∂ν = 1)
    {v : Y → Θ → E} (hv : StronglyMeasurable (fun p : Θ × Y ↦ v p.2 p.1))
    (hv2 : Integrable (fun p : Θ × Y ↦ ‖v p.2 p.1‖ ^ 2) (bayesJoint P₀ ν L)) :
    Integrable (fun y ↦ ‖bayesExpect P₀ L y (v y)‖ ^ 2) (bayesMarginal P₀ ν L) := by
  have hv1 := integrable_of_integrable_norm_sq_bayesJoint hL hL_norm hv hv2
  have hm_int : Integrable (fun y ↦ bayesExpect P₀ L y (v y)) (bayesMarginal P₀ ν L) :=
    integrable_bayesExpect hL hL_norm (f := fun θ y ↦ v y θ) hv1
  have h2_int : Integrable (fun y ↦ bayesExpect P₀ L y (fun θ ↦ ‖v y θ‖ ^ 2))
      (bayesMarginal P₀ ν L) :=
    integrable_bayesExpect hL hL_norm (f := fun θ y ↦ ‖v y θ‖ ^ 2) hv2
  have h_ae1 := ae_integrable_bayesPosteriorMeasure hL hL_norm (f := fun θ y ↦ v y θ) hv1
  have h_ae2 := ae_integrable_bayesPosteriorMeasure hL hL_norm (f := fun θ y ↦ ‖v y θ‖ ^ 2) hv2
  have h_aeZ := bayesPartitionFun_ae_ne_zero_and_ne_top hL hL_norm
  refine h2_int.mono' (hm_int.aestronglyMeasurable.norm.pow 2) ?_
  refine (h_ae1.and (h_ae2.and h_aeZ)).mono fun y ⟨h1, h2, h0, htop⟩ ↦ ?_
  have : IsProbabilityMeasure (bayesPosteriorMeasure P₀ L y) :=
    isProbabilityMeasure_bayesPosteriorMeasure h0 htop
  rw [Real.norm_of_nonneg (sq_nonneg _), bayesExpect_apply, bayesExpect_apply]
  exact norm_sq_integral_le_integral_norm_sq h1 h2

private lemma integrable_inner_bayesExpect_joint [IsProbabilityMeasure P₀] [SFinite ν]
    (hL : Measurable (Function.uncurry L)) (hL_norm : ∀ᵐ θ ∂P₀, ∫⁻ y, L θ y ∂ν = 1)
    {v : Y → Θ → E} (hv : StronglyMeasurable (fun p : Θ × Y ↦ v p.2 p.1))
    (hv2 : Integrable (fun p : Θ × Y ↦ ‖v p.2 p.1‖ ^ 2) (bayesJoint P₀ ν L)) :
    Integrable (fun p : Θ × Y ↦ @inner ℝ E _ (v p.2 p.1) (bayesExpect P₀ L p.2 (v p.2)))
      (bayesJoint P₀ ν L) := by
  have hv1 := integrable_of_integrable_norm_sq_bayesJoint hL hL_norm hv hv2
  have hmp : MeasurePreserving Prod.snd (bayesJoint P₀ ν L) (bayesMarginal P₀ ν L) :=
    measurePreserving_snd_bayesJoint hL
  have hm_int : Integrable (fun y ↦ bayesExpect P₀ L y (v y)) (bayesMarginal P₀ ν L) :=
    integrable_bayesExpect hL hL_norm (f := fun θ y ↦ v y θ) hv1
  have hm_aestr : AEStronglyMeasurable (fun p : Θ × Y ↦ bayesExpect P₀ L p.2 (v p.2))
      (bayesJoint P₀ ν L) :=
    hm_int.aestronglyMeasurable.comp_measurePreserving hmp
  have hm2_joint : Integrable (fun p : Θ × Y ↦ ‖bayesExpect P₀ L p.2 (v p.2)‖ ^ 2)
      (bayesJoint P₀ ν L) :=
    integrable_snd_bayesJoint hL (integrable_norm_sq_bayesExpect hL hL_norm hv hv2)
  have h_dom : Integrable
      (fun p : Θ × Y ↦ ‖v p.2 p.1‖ ^ 2 + ‖bayesExpect P₀ L p.2 (v p.2)‖ ^ 2)
      (bayesJoint P₀ ν L) := hv2.add hm2_joint
  have h_in_aestr : AEStronglyMeasurable
      (fun p : Θ × Y ↦ @inner ℝ E _ (v p.2 p.1) (bayesExpect P₀ L p.2 (v p.2)))
      (bayesJoint P₀ ν L) :=
    continuous_inner.comp_aestronglyMeasurable (hv.aestronglyMeasurable.prodMk hm_aestr)
  refine h_dom.mono' h_in_aestr (Filter.Eventually.of_forall fun p ↦ ?_)
  have hcs : ‖@inner ℝ E _ (v p.2 p.1) (bayesExpect P₀ L p.2 (v p.2))‖ ≤
      ‖v p.2 p.1‖ * ‖bayesExpect P₀ L p.2 (v p.2)‖ := abs_real_inner_le_norm _ _
  have ham : ‖v p.2 p.1‖ * ‖bayesExpect P₀ L p.2 (v p.2)‖ ≤
      ‖v p.2 p.1‖ ^ 2 + ‖bayesExpect P₀ L p.2 (v p.2)‖ ^ 2 := by
    nlinarith [sq_nonneg (‖v p.2 p.1‖ - ‖bayesExpect P₀ L p.2 (v p.2)‖),
      norm_nonneg (v p.2 p.1), norm_nonneg (bayesExpect P₀ L p.2 (v p.2))]
  exact hcs.trans ham

/-- Orthogonality / Nishimori inner-product identity: the joint expected inner product of
$v(Y, \theta)$ with its posterior mean $\hat{v}(Y) = \mathbb{E}[v(Y, \theta) \mid Y]$ equals the
marginal expected squared norm of $\hat{v}(Y)$. -/
theorem nishimori_inner_mean_eq_norm_sq_mean [IsProbabilityMeasure P₀] [SFinite ν]
    (hL : Measurable (Function.uncurry L)) (hL_norm : ∀ᵐ θ ∂P₀, ∫⁻ y, L θ y ∂ν = 1)
    {v : Y → Θ → E} (hv : StronglyMeasurable (fun p : Θ × Y ↦ v p.2 p.1))
    (hv2 : Integrable (fun p : Θ × Y ↦ ‖v p.2 p.1‖ ^ 2) (bayesJoint P₀ ν L)) :
    ∫ p, @inner ℝ E _ (v p.2 p.1) (bayesExpect P₀ L p.2 (v p.2)) ∂bayesJoint P₀ ν L =
      ∫ y, ‖bayesExpect P₀ L y (v y)‖ ^ 2 ∂bayesMarginal P₀ ν L := by
  have hv1 := integrable_of_integrable_norm_sq_bayesJoint hL hL_norm hv hv2
  have hint := integrable_inner_bayesExpect_joint hL hL_norm hv hv2
  rw [integral_bayesJoint_eq_bayesMarginal_posterior hL hL_norm
    (f := fun θ y ↦ @inner ℝ E _ (v y θ) (bayesExpect P₀ L y (v y))) hint]
  refine integral_congr_ae
    ((ae_integrable_bayesPosteriorMeasure hL hL_norm (f := fun θ y ↦ v y θ) hv1).mono fun y hy ↦ ?_)
  dsimp only
  rw [integral_inner_const_right hy, ← bayesExpect_apply, real_inner_self_eq_norm_sq]

private lemma mmse_eq_sub_norm_sq_mean [IsProbabilityMeasure P₀] [SFinite ν]
    (hL : Measurable (Function.uncurry L)) (hL_norm : ∀ᵐ θ ∂P₀, ∫⁻ y, L θ y ∂ν = 1)
    {v : Y → Θ → E} (hv : StronglyMeasurable (fun p : Θ × Y ↦ v p.2 p.1))
    (hv2 : Integrable (fun p : Θ × Y ↦ ‖v p.2 p.1‖ ^ 2) (bayesJoint P₀ ν L)) :
    ∫ p, ‖v p.2 p.1 - bayesExpect P₀ L p.2 (v p.2)‖ ^ 2 ∂bayesJoint P₀ ν L =
      (∫ p, ‖v p.2 p.1‖ ^ 2 ∂bayesJoint P₀ ν L) -
        ∫ y, ‖bayesExpect P₀ L y (v y)‖ ^ 2 ∂bayesMarginal P₀ ν L := by
  have hm2_marg := integrable_norm_sq_bayesExpect hL hL_norm hv hv2
  have hm2_joint := integrable_snd_bayesJoint hL hm2_marg
  have h_in_joint := integrable_inner_bayesExpect_joint hL hL_norm hv hv2
  have h_sub : Integrable
      (fun p : Θ × Y ↦
        ‖v p.2 p.1‖ ^ 2 - 2 * @inner ℝ E _ (v p.2 p.1) (bayesExpect P₀ L p.2 (v p.2)))
      (bayesJoint P₀ ν L) := hv2.sub (h_in_joint.const_mul 2)
  have h_eq : (fun p : Θ × Y ↦ ‖v p.2 p.1 - bayesExpect P₀ L p.2 (v p.2)‖ ^ 2) =
      fun p : Θ × Y ↦ (‖v p.2 p.1‖ ^ 2 -
        2 * @inner ℝ E _ (v p.2 p.1) (bayesExpect P₀ L p.2 (v p.2))) +
        ‖bayesExpect P₀ L p.2 (v p.2)‖ ^ 2 := by
    ext p
    rw [norm_sub_sq_real]
  rw [h_eq, integral_add h_sub hm2_joint,
    integral_sub hv2 (h_in_joint.const_mul 2), integral_const_mul,
    nishimori_inner_mean_eq_norm_sq_mean hL hL_norm hv hv2,
    integral_snd_bayesJoint hL hm2_marg.aestronglyMeasurable]
  ring

/-- Squared-distance Nishimori identity: the expected squared distance between $v(Y, \theta)$ and
an independent posterior replica $v(Y, \theta')$ equals twice the Bayes minimum mean-square error
(MMSE). -/
theorem nishimori_norm_sq_sub_eq_two_mul_mmse [IsProbabilityMeasure P₀] [SFinite ν]
    (hL : Measurable (Function.uncurry L)) (hL_norm : ∀ᵐ θ ∂P₀, ∫⁻ y, L θ y ∂ν = 1)
    {v : Y → Θ → E} (hv : StronglyMeasurable (fun p : Θ × Y ↦ v p.2 p.1))
    (hv2 : Integrable (fun p : Θ × Y ↦ ‖v p.2 p.1‖ ^ 2) (bayesJoint P₀ ν L)) :
    ∫ p, (∫ θ, ‖v p.2 p.1 - v p.2 θ‖ ^ 2 ∂bayesPosteriorMeasure P₀ L p.2)
        ∂bayesJoint P₀ ν L =
      2 * ∫ p, ‖v p.2 p.1 - bayesExpect P₀ L p.2 (v p.2)‖ ^ 2 ∂bayesJoint P₀ ν L := by
  have hv1 := integrable_of_integrable_norm_sq_bayesJoint hL hL_norm hv hv2
  have hmp : MeasurePreserving Prod.snd (bayesJoint P₀ ν L) (bayesMarginal P₀ ν L) :=
    measurePreserving_snd_bayesJoint hL
  have h_ae_marg := (ae_integrable_bayesPosteriorMeasure hL hL_norm (f := fun θ y ↦ v y θ) hv1).and
    ((ae_integrable_bayesPosteriorMeasure hL hL_norm (f := fun θ y ↦ ‖v y θ‖ ^ 2) hv2).and
      (bayesPartitionFun_ae_ne_zero_and_ne_top hL hL_norm))
  have h_ae_joint := hmp.quasiMeasurePreserving.ae h_ae_marg
  have h_inner_ae :
      (fun p : Θ × Y ↦ ∫ θ, ‖v p.2 p.1 - v p.2 θ‖ ^ 2 ∂bayesPosteriorMeasure P₀ L p.2)
      =ᵐ[bayesJoint P₀ ν L]
      fun p : Θ × Y ↦
        (‖v p.2 p.1‖ ^ 2 - 2 * @inner ℝ E _ (v p.2 p.1) (bayesExpect P₀ L p.2 (v p.2))) +
          bayesExpect P₀ L p.2 (fun θ ↦ ‖v p.2 θ‖ ^ 2) := by
    refine h_ae_joint.mono fun p ⟨h1, h2, h0, htop⟩ ↦ ?_
    have : IsProbabilityMeasure (bayesPosteriorMeasure P₀ L p.2) :=
      isProbabilityMeasure_bayesPosteriorMeasure h0 htop
    have h_sym : ∀ θ, ‖v p.2 p.1 - v p.2 θ‖ ^ 2 = ‖v p.2 θ - v p.2 p.1‖ ^ 2 :=
      fun θ ↦ by rw [norm_sub_rev]
    simp only [h_sym]
    rw [integral_norm_sub_sq_eq h1 h2 (v p.2 p.1), real_inner_comm]
    simp only [bayesExpect_apply]
    ring
  have h_in_joint := integrable_inner_bayesExpect_joint hL hL_norm hv hv2
  have h_sub : Integrable
      (fun p : Θ × Y ↦
        ‖v p.2 p.1‖ ^ 2 - 2 * @inner ℝ E _ (v p.2 p.1) (bayesExpect P₀ L p.2 (v p.2)))
      (bayesJoint P₀ ν L) := hv2.sub (h_in_joint.const_mul 2)
  have h2_marg : Integrable (fun y ↦ bayesExpect P₀ L y (fun θ ↦ ‖v y θ‖ ^ 2))
      (bayesMarginal P₀ ν L) :=
    integrable_bayesExpect hL hL_norm (f := fun θ y ↦ ‖v y θ‖ ^ 2) hv2
  have h2_joint := integrable_snd_bayesJoint hL h2_marg
  rw [integral_congr_ae h_inner_ae, integral_add h_sub h2_joint,
    integral_sub hv2 (h_in_joint.const_mul 2), integral_const_mul,
    nishimori_inner_mean_eq_norm_sq_mean hL hL_norm hv hv2,
    integral_snd_bayesJoint hL h2_marg.aestronglyMeasurable,
    ← nishimori_single hL hL_norm (g := fun y θ ↦ ‖v y θ‖ ^ 2) hv2,
    mmse_eq_sub_norm_sq_mean hL hL_norm hv hv2]
  ring

/-- Inner-product difference Nishimori identity: the expected inner product
$\langle v(Y, \theta) - v(Y, \theta'),\, v(Y, \theta') \rangle$ between the planted observable and
an independent posterior sample equals the negative MMSE. -/
theorem nishimori_inner_sub_eq_neg_mmse [IsProbabilityMeasure P₀] [SFinite ν]
    (hL : Measurable (Function.uncurry L)) (hL_norm : ∀ᵐ θ ∂P₀, ∫⁻ y, L θ y ∂ν = 1)
    {v : Y → Θ → E} (hv : StronglyMeasurable (fun p : Θ × Y ↦ v p.2 p.1))
    (hv2 : Integrable (fun p : Θ × Y ↦ ‖v p.2 p.1‖ ^ 2) (bayesJoint P₀ ν L)) :
    ∫ p, (∫ θ, @inner ℝ E _ (v p.2 p.1 - v p.2 θ) (v p.2 θ)
        ∂bayesPosteriorMeasure P₀ L p.2) ∂bayesJoint P₀ ν L =
      -(∫ p, ‖v p.2 p.1 - bayesExpect P₀ L p.2 (v p.2)‖ ^ 2 ∂bayesJoint P₀ ν L) := by
  have hv1 := integrable_of_integrable_norm_sq_bayesJoint hL hL_norm hv hv2
  have hmp : MeasurePreserving Prod.snd (bayesJoint P₀ ν L) (bayesMarginal P₀ ν L) :=
    measurePreserving_snd_bayesJoint hL
  have h_ae_marg :=
    (ae_integrable_bayesPosteriorMeasure hL hL_norm (f := fun θ y ↦ v y θ) hv1).and
      (ae_integrable_bayesPosteriorMeasure hL hL_norm (f := fun θ y ↦ ‖v y θ‖ ^ 2) hv2)
  have h_ae_joint := hmp.quasiMeasurePreserving.ae h_ae_marg
  have h_inner_ae :
      (fun p : Θ × Y ↦
        ∫ θ, @inner ℝ E _ (v p.2 p.1 - v p.2 θ) (v p.2 θ) ∂bayesPosteriorMeasure P₀ L p.2)
      =ᵐ[bayesJoint P₀ ν L]
      fun p : Θ × Y ↦
        @inner ℝ E _ (v p.2 p.1) (bayesExpect P₀ L p.2 (v p.2)) -
          bayesExpect P₀ L p.2 (fun θ ↦ ‖v p.2 θ‖ ^ 2) := by
    refine h_ae_joint.mono fun p ⟨h1, h2⟩ ↦ ?_
    have h_split : (fun θ ↦ @inner ℝ E _ (v p.2 p.1 - v p.2 θ) (v p.2 θ)) =
        fun θ ↦ @inner ℝ E _ (v p.2 p.1) (v p.2 θ) - ‖v p.2 θ‖ ^ 2 := by
      ext θ
      rw [inner_sub_left, real_inner_self_eq_norm_sq]
    have h_in1 : Integrable (fun θ ↦ @inner ℝ E _ (v p.2 p.1) (v p.2 θ))
        (bayesPosteriorMeasure P₀ L p.2) := by
      simpa only [innerSL_apply_apply] using (innerSL ℝ (v p.2 p.1)).integrable_comp h1
    dsimp only
    rw [h_split, integral_sub h_in1 h2, integral_inner_const_left h1]
    simp only [bayesExpect_apply]
  have h_in_joint := integrable_inner_bayesExpect_joint hL hL_norm hv hv2
  have h2_marg : Integrable (fun y ↦ bayesExpect P₀ L y (fun θ ↦ ‖v y θ‖ ^ 2))
      (bayesMarginal P₀ ν L) :=
    integrable_bayesExpect hL hL_norm (f := fun θ y ↦ ‖v y θ‖ ^ 2) hv2
  have h2_joint := integrable_snd_bayesJoint hL h2_marg
  rw [integral_congr_ae h_inner_ae, integral_sub h_in_joint h2_joint,
    nishimori_inner_mean_eq_norm_sq_mean hL hL_norm hv hv2,
    integral_snd_bayesJoint hL h2_marg.aestronglyMeasurable,
    ← nishimori_single hL hL_norm (g := fun y θ ↦ ‖v y θ‖ ^ 2) hv2,
    mmse_eq_sub_norm_sq_mean hL hL_norm hv hv2]
  ring

end NishimoriHilbert

/-! ### Non-Vacuous Witness: Binary Symmetric Channel -/

section BinarySymmetricChannelWitness

/-- Uniform prior probability measure on `Bool`. -/
noncomputable def bscPrior : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.count

/-- Unfolding equation for `ProbabilityTheory.bscPrior`. -/
theorem bscPrior_def : bscPrior = (1 / 2 : ℝ≥0∞) • Measure.count := by rfl

@[simp]
theorem bscPrior_apply (s : Set Bool) :
    bscPrior s = ((1 / 2 : ℝ≥0∞) • Measure.count) s := by rfl

/-- Likelihood density of a binary symmetric channel with crossover probability $1/4$
with respect to counting measure on `Bool`. -/
noncomputable def bscLikelihood (θ y : Bool) : ℝ≥0∞ :=
  if θ = y then (3 / 4 : ℝ≥0∞) else (1 / 4 : ℝ≥0∞)

/-- Unfolding equation for `ProbabilityTheory.bscLikelihood`. -/
theorem bscLikelihood_def :
    bscLikelihood = fun θ y : Bool ↦ if θ = y then (3 / 4 : ℝ≥0∞) else (1 / 4 : ℝ≥0∞) := by rfl

@[simp]
theorem bscLikelihood_apply (θ y : Bool) :
    bscLikelihood θ y = if θ = y then (3 / 4 : ℝ≥0∞) else (1 / 4 : ℝ≥0∞) := by rfl

private lemma isProbabilityMeasure_bscPrior : IsProbabilityMeasure bscPrior := by
  refine ⟨?_⟩
  rw [bscPrior_def, smul_apply, smul_eq_mul, Measure.count_univ]
  have hcard : (ENat.card Bool : ℝ≥0∞) = 2 := by
    simp [ENat.card_eq_coe_fintype_card]
  rw [hcard, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]

private lemma three_quarters_add_quarter_ennreal :
    (3 / 4 : ℝ≥0∞) + 4⁻¹ = 1 := by
  rw [show (4 : ℝ≥0∞)⁻¹ = 1 / 4 by rw [one_div], ← ENNReal.add_div]
  norm_num
  exact ENNReal.div_self (by norm_num) (by norm_num)

private lemma bscLikelihood_norm (θ : Bool) :
    ∫⁻ y, bscLikelihood θ y ∂Measure.count = 1 := by
  rw [lintegral_count]
  cases θ <;> simp [bscLikelihood_apply, add_comm, three_quarters_add_quarter_ennreal]

private lemma bsc_partitionFun_eq (y : Bool) :
    bayesPartitionFun bscPrior bscLikelihood y = 1 / 2 := by
  rw [bayesPartitionFun_apply, bscPrior_def, lintegral_smul_measure, smul_eq_mul, lintegral_count]
  cases y <;> simp [bscLikelihood_apply, add_comm, three_quarters_add_quarter_ennreal]

/-- The binary symmetric channel joint law is a probability measure. -/
theorem isProbabilityMeasure_bsc_joint :
    IsProbabilityMeasure (bayesJoint bscPrior Measure.count bscLikelihood) := by
  have := isProbabilityMeasure_bscPrior
  exact isProbabilityMeasure_bayesJoint (measurable_of_countable _)
    (Filter.Eventually.of_forall bscLikelihood_norm)

/-- The binary symmetric channel marginal observation law is a probability measure. -/
theorem isProbabilityMeasure_bsc_marginal :
    IsProbabilityMeasure (bayesMarginal bscPrior Measure.count bscLikelihood) := by
  have := isProbabilityMeasure_bscPrior
  exact isProbabilityMeasure_bayesMarginal (measurable_of_countable _)
    (Filter.Eventually.of_forall bscLikelihood_norm)

/-- For every binary observation $y \in \mathrm{Bool}$, the binary symmetric channel posterior is a
probability measure. -/
theorem isProbabilityMeasure_bsc_posterior (y : Bool) :
    IsProbabilityMeasure (bayesPosteriorMeasure bscPrior bscLikelihood y) := by
  refine isProbabilityMeasure_bayesPosteriorMeasure ?_ ?_
  · rw [bsc_partitionFun_eq]
    norm_num
  · rw [bsc_partitionFun_eq]
    exact ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)

private lemma bsc_posterior_integral (y : Bool) (g : Bool → ℝ) :
    ∫ θ, g θ ∂bayesPosteriorMeasure bscPrior bscLikelihood y =
      (3 / 4 : ℝ) * g y + (1 / 4 : ℝ) * g (!y) := by
  have hlt : ∀ᵐ θ ∂bscPrior, bscLikelihood θ y < ⊤ :=
    Filter.Eventually.of_forall fun θ ↦ by
      cases θ <;> cases y <;>
        simp only [bscLikelihood_apply, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true] <;>
        exact ENNReal.div_lt_top (by norm_num) (by norm_num)
  rw [bayesPosteriorMeasure_apply, bsc_partitionFun_eq, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul (measurable_of_countable _) hlt,
    bscPrior_def, integral_smul_measure, smul_smul]
  have h_inv : ((1 / 2 : ℝ≥0∞)⁻¹).toReal * ((1 / 2 : ℝ≥0∞)).toReal = 1 := by
    rw [← ENNReal.toReal_mul,
      ENNReal.inv_mul_cancel (by norm_num) (ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)),
      ENNReal.toReal_one]
  rw [h_inv, one_smul, integral_fintype Integrable.of_finite]
  cases y <;>
    (rw [Fintype.sum_bool]
     simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one,
       smul_eq_mul, bscLikelihood_apply, Bool.not_true, Bool.not_false, ↓reduceIte,
       Bool.true_eq_false, Bool.false_eq_true, ENNReal.toReal_div, ENNReal.toReal_ofNat]
     ring)

private lemma bsc_marginal_integral (h : Bool → ℝ) :
    ∫ y, h y ∂bayesMarginal bscPrior Measure.count bscLikelihood =
      (1 / 2 : ℝ) * h true + (1 / 2 : ℝ) * h false := by
  have hlt : ∀ᵐ y ∂Measure.count, bayesPartitionFun bscPrior bscLikelihood y < ⊤ :=
    Filter.Eventually.of_forall fun y ↦ by
      rw [bsc_partitionFun_eq]
      exact ENNReal.div_lt_top ENNReal.one_ne_top (by norm_num)
  rw [bayesMarginal_def,
    integral_withDensity_eq_integral_toReal_smul (measurable_of_countable _) hlt,
    integral_fintype Integrable.of_finite]
  simp_rw [bsc_partitionFun_eq]
  simp

/-- Explicit non-vacuous verification of `nishimori_single` on the binary symmetric channel with
crossover probability $1/4$ for the non-constant agreement indicator $\mathbf{1}_{\theta = y}$,
where both sides equal $3/4$. -/
theorem bsc_nishimori_single_witness :
    let g : Bool → Bool → ℝ := fun y θ ↦ if θ = y then 1 else 0
    (∫ p, g p.2 p.1 ∂bayesJoint bscPrior Measure.count bscLikelihood =
      ∫ y, bayesExpect bscPrior bscLikelihood y (g y)
        ∂bayesMarginal bscPrior Measure.count bscLikelihood) ∧
    (∫ p, g p.2 p.1 ∂bayesJoint bscPrior Measure.count bscLikelihood = 3 / 4) := by
  have := isProbabilityMeasure_bscPrior
  have := isProbabilityMeasure_bsc_joint
  intro g
  have hnish := nishimori_single (P₀ := bscPrior) (ν := Measure.count) (L := bscLikelihood)
    (measurable_of_countable _) (Filter.Eventually.of_forall bscLikelihood_norm)
    (g := g) Integrable.of_finite
  refine ⟨hnish, ?_⟩
  rw [hnish, bsc_marginal_integral]
  simp only [bayesExpect_apply, bsc_posterior_integral, g]
  norm_num

/-- Explicit non-vacuous verification of `nishimori_norm_sq_sub_eq_two_mul_mmse` on the binary
symmetric channel with crossover probability $1/4$ for the non-constant spin observable
$v(\theta) = \pm 1$, where the expected replica squared distance is $3/2$ and the Bayes MMSE is
$3/4$. -/
theorem bsc_nishimori_mmse_witness :
    let v : Bool → Bool → ℝ := fun _ θ ↦ if θ then 1 else -1
    (∫ p, (∫ θ, ‖v p.2 p.1 - v p.2 θ‖ ^ 2 ∂bayesPosteriorMeasure bscPrior bscLikelihood p.2)
        ∂bayesJoint bscPrior Measure.count bscLikelihood =
      2 * ∫ p, ‖v p.2 p.1 - bayesExpect bscPrior bscLikelihood p.2 (v p.2)‖ ^ 2
        ∂bayesJoint bscPrior Measure.count bscLikelihood) ∧
    (∫ p, ‖v p.2 p.1 - bayesExpect bscPrior bscLikelihood p.2 (v p.2)‖ ^ 2
      ∂bayesJoint bscPrior Measure.count bscLikelihood = 3 / 4) := by
  have := isProbabilityMeasure_bscPrior
  have := isProbabilityMeasure_bsc_joint
  intro v
  have hv_sm : StronglyMeasurable (fun p : Bool × Bool ↦ v p.2 p.1) :=
    (measurable_of_countable _).stronglyMeasurable
  have hnish := nishimori_norm_sq_sub_eq_two_mul_mmse
    (P₀ := bscPrior) (ν := Measure.count) (L := bscLikelihood)
    (measurable_of_countable _) (Filter.Eventually.of_forall bscLikelihood_norm)
    hv_sm Integrable.of_finite
  refine ⟨hnish, ?_⟩
  rw [integral_bayesJoint_eq_bayesMarginal_posterior (measurable_of_countable _)
    (Filter.Eventually.of_forall bscLikelihood_norm)
    (f := fun θ y ↦ ‖v y θ - bayesExpect bscPrior bscLikelihood y (v y)‖ ^ 2)
    Integrable.of_finite, bsc_marginal_integral]
  simp only [bayesExpect_apply, bsc_posterior_integral, v]
  norm_num

end BinarySymmetricChannelWitness

end ProbabilityTheory
