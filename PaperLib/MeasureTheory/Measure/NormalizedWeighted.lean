module

public import PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Normalized Weighted Measures and Coercive Weighted Gibbs Measures

This module develops three related constructions in measure theory:

1. **Normalized weighted restricted measures** (`MeasureTheory.normalizedWeightedMeasure`): given a
   reference measure $\mu$, a subset $S \subseteq X$, and a real weight $w : X \to \mathbb{R}$, we
   normalize the density measure $(\mu \llcorner S) \cdot w_+$ by its total mass. We establish
   measurable-set evaluation, probability-measure criteria, invariance under positive rescaling of
   either the measure or the weight (in particular identifying normalized weighted Euclidean
   Hausdorff measures with normalized weighted Hausdorff measures), almost-everywhere support on
   $S$, Bochner expectation formulas, and finite $p$-moments for all $p \in [0, \infty]$ whenever
   $S$ is bounded.
2. **Weighted Gibbs probability measures** (`MeasureTheory.weightedGibbsMeasure`): extending
   `MeasureTheory.gibbsMeasure`, we tilt the density measure $\nu \cdot \psi_+$ by the Boltzmann
   factor $\exp(-U / \varepsilon)$, establishing its reduction to the unweighted Gibbs measure for
   $\psi \equiv 1$, probability-measure criteria, partition-function evaluation, and Bochner
   expectation identities.
3. **Coercive stretched-exponential integrability and finite moments** on finite-dimensional real
   normed spaces: using radial disintegration of additive Haar measure, we prove integrability of
   $\|x\|^\beta \exp(-c \|x\|^\alpha)$ for $\beta \ge 0$, $\alpha > 0$, $c > 0$, deduce
   integrability of polynomial-weighted Gibbs densities under super-exponential coercivity of $U$
   against the growth of $\psi$, and conclude `TauCeti.HasFiniteMoment p` for every $p < \infty$.

All results in this module are proved under standard Lean axioms.

## Main declarations

- `MeasureTheory.normalizedWeightedMeasure`, `MeasureTheory.normalizedWeightedMeasure_def`,
  `MeasureTheory.normalizedWeightedMeasure_eq_inv_lintegral_smul`,
  `MeasureTheory.normalizedWeightedMeasure_apply`: normalized weighted restricted measure and its
  evaluation on measurable sets.
- `MeasureTheory.isProbabilityMeasure_normalizedWeightedMeasure`,
  `MeasureTheory.isProbabilityMeasure_normalizedWeightedMeasure_of_integrableOn`: probability
  measure criteria in extended-real and Bochner-integrable form.
- `MeasureTheory.normalizedWeightedMeasure_smul_measure`,
  `MeasureTheory.normalizedWeightedMeasure_smul_weight`,
  `MeasureTheory.normalizedWeightedMeasure_euclideanHausdorff_eq_hausdorff`: rescaling invariance
  and equality of normalized weighted Euclidean and standard Hausdorff measures.
- `MeasureTheory.normalizedWeightedMeasure_ae_mem`,
  `MeasureTheory.integral_normalizedWeightedMeasure`,
  `MeasureTheory.integral_normalizedWeightedMeasure_real`,
  `MeasureTheory.hasFiniteMoment_normalizedWeightedMeasure_of_isBounded`: support, Bochner
  expectation, and bounded-support finite moments.
- `MeasureTheory.weightedGibbsMeasure`, `MeasureTheory.weightedGibbsMeasure_def`,
  `MeasureTheory.weightedGibbsMeasure_one`,
  `MeasureTheory.gibbsPartition_withDensity_ofReal`,
  `MeasureTheory.isProbabilityMeasure_weightedGibbsMeasure`,
  `MeasureTheory.integral_weightedGibbsMeasure_vector`,
  `MeasureTheory.integral_weightedGibbsMeasure`: weighted Gibbs measure API.
- `MeasureTheory.integrable_norm_rpow_mul_exp_neg_norm_rpow`,
  `MeasureTheory.integrable_exp_neg_norm_rpow`,
  `MeasureTheory.integrable_norm_rpow_mul_exp_neg_div_of_coercive`,
  `MeasureTheory.integrable_mul_exp_neg_div_of_coercive`,
  `MeasureTheory.hasFiniteMoment_weightedGibbsMeasure_of_coercive`: stretched-exponential
  integrability and coercive finite-moment theorems.

## Source correspondence

- Section (`\label{normw:sec:normalized}`):
  `MeasureTheory.normalizedWeightedMeasure`, `MeasureTheory.normalizedWeightedMeasure_def`,
  `MeasureTheory.normalizedWeightedMeasure_eq_inv_lintegral_smul`,
  `MeasureTheory.normalizedWeightedMeasure_apply`,
  `MeasureTheory.isProbabilityMeasure_normalizedWeightedMeasure`,
  `MeasureTheory.isProbabilityMeasure_normalizedWeightedMeasure_of_integrableOn`,
  `MeasureTheory.normalizedWeightedMeasure_smul_measure`,
  `MeasureTheory.normalizedWeightedMeasure_smul_weight`,
  `MeasureTheory.normalizedWeightedMeasure_euclideanHausdorff_eq_hausdorff`,
  `MeasureTheory.normalizedWeightedMeasure_ae_mem`,
  `MeasureTheory.integral_normalizedWeightedMeasure`,
  `MeasureTheory.integral_normalizedWeightedMeasure_real`,
  `MeasureTheory.hasFiniteMoment_normalizedWeightedMeasure_of_isBounded`.
- Section (`\label{normw:sec:weighted_gibbs}`):
  `MeasureTheory.weightedGibbsMeasure`, `MeasureTheory.weightedGibbsMeasure_def`,
  `MeasureTheory.weightedGibbsMeasure_one`,
  `MeasureTheory.gibbsPartition_withDensity_ofReal`,
  `MeasureTheory.isProbabilityMeasure_weightedGibbsMeasure`,
  `MeasureTheory.integral_weightedGibbsMeasure_vector`,
  `MeasureTheory.integral_weightedGibbsMeasure`.
- Section (`\label{normw:sec:coercive}`):
  `MeasureTheory.integrable_norm_rpow_mul_exp_neg_norm_rpow`,
  `MeasureTheory.integrable_exp_neg_norm_rpow`,
  `MeasureTheory.integrable_norm_rpow_mul_exp_neg_div_of_coercive`,
  `MeasureTheory.integrable_mul_exp_neg_div_of_coercive`,
  `MeasureTheory.hasFiniteMoment_weightedGibbsMeasure_of_coercive`.
- Section (`\label{normw:sec:examples}`):
  `MeasureTheory.isProbabilityMeasure_normalizedWeightedMeasure_Icc_unit`,
  `MeasureTheory.hasFiniteMoment_normalizedWeightedMeasure_Icc_unit`,
  `MeasureTheory.integral_id_normalizedWeightedMeasure_Icc_unit`,
  `MeasureTheory.isProbabilityMeasure_weightedGibbsMeasure_gaussian`,
  `MeasureTheory.hasFiniteMoment_weightedGibbsMeasure_gaussian`.
-/

public section

noncomputable section

open scoped ENNReal NNReal MeasureTheory

namespace MeasureTheory

/-! ### Normalized weighted restricted measures -/

section NormalizedWeighted

variable {X : Type*} [MeasurableSpace X]

/-- Given a reference measure `μ`, a subset `S ⊆ X`, and a real weight `w : X → ℝ`, the normalized
weighted restricted measure scales `(μ.restrict S).withDensity (fun x ↦ ENNReal.ofReal (w x))` by
the inverse of its total mass. -/
def normalizedWeightedMeasure (μ : Measure X) (S : Set X) (w : X → ℝ) : Measure X :=
  let m := (μ.restrict S).withDensity (fun x ↦ ENNReal.ofReal (w x))
  (m Set.univ)⁻¹ • m

/-- Definitional unfolding of `MeasureTheory.normalizedWeightedMeasure`. -/
theorem normalizedWeightedMeasure_def (μ : Measure X) (S : Set X) (w : X → ℝ) :
    normalizedWeightedMeasure μ S w =
      let m := (μ.restrict S).withDensity (fun x ↦ ENNReal.ofReal (w x))
      (m Set.univ)⁻¹ • m := by
  rfl

/-- Explicit expression for `MeasureTheory.normalizedWeightedMeasure` with the normalizing mass
written as a set lower Lebesgue integral. -/
theorem normalizedWeightedMeasure_eq_inv_lintegral_smul (μ : Measure X) (S : Set X) (w : X → ℝ) :
    normalizedWeightedMeasure μ S w =
      (∫⁻ x in S, ENNReal.ofReal (w x) ∂μ)⁻¹ •
        (μ.restrict S).withDensity (fun x ↦ ENNReal.ofReal (w x)) := by
  rw [normalizedWeightedMeasure_def]
  dsimp only
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

/-- Evaluation of `MeasureTheory.normalizedWeightedMeasure` on a measurable set. -/
@[simp]
theorem normalizedWeightedMeasure_apply (μ : Measure X) (S : Set X) (w : X → ℝ) {A : Set X}
    (hA : MeasurableSet A) :
    normalizedWeightedMeasure μ S w A =
      (∫⁻ x in S ∩ A, ENNReal.ofReal (w x) ∂μ) / (∫⁻ x in S, ENNReal.ofReal (w x) ∂μ) := by
  rw [normalizedWeightedMeasure_eq_inv_lintegral_smul, smul_apply, smul_eq_mul,
    withDensity_apply _ hA, Measure.restrict_restrict hA, Set.inter_comm A S,
    ENNReal.div_eq_inv_mul]

/-- The normalized weighted restricted measure is a probability measure whenever the total weight
`∫⁻ x in S, ENNReal.ofReal (w x) ∂μ` is nonzero and finite. -/
theorem isProbabilityMeasure_normalizedWeightedMeasure {μ : Measure X} {S : Set X} {w : X → ℝ}
    (h0 : ∫⁻ x in S, ENNReal.ofReal (w x) ∂μ ≠ 0)
    (htop : ∫⁻ x in S, ENNReal.ofReal (w x) ∂μ ≠ ⊤) :
    IsProbabilityMeasure (normalizedWeightedMeasure μ S w) := by
  refine ⟨?_⟩
  rw [normalizedWeightedMeasure_apply _ _ _ MeasurableSet.univ, Set.inter_univ,
    ENNReal.div_self h0 htop]

/-- Bochner-integrable criterion for `MeasureTheory.normalizedWeightedMeasure` to be a probability
measure. -/
theorem isProbabilityMeasure_normalizedWeightedMeasure_of_integrableOn {μ : Measure X} {S : Set X}
    {w : X → ℝ} (hw : IntegrableOn w S μ) (hw_nn : ∀ᵐ x ∂μ.restrict S, 0 ≤ w x)
    (hw_pos : 0 < ∫ x in S, w x ∂μ) :
    IsProbabilityMeasure (normalizedWeightedMeasure μ S w) := by
  have heq : ∫⁻ x in S, ENNReal.ofReal (w x) ∂μ = ENNReal.ofReal (∫ x in S, w x ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hw hw_nn).symm
  refine isProbabilityMeasure_normalizedWeightedMeasure ?_ ?_
  · rw [heq]
    exact (ENNReal.ofReal_pos.mpr hw_pos).ne'
  · rw [heq]
    exact ENNReal.ofReal_ne_top

/-- Invariance of `MeasureTheory.normalizedWeightedMeasure` under rescaling the reference measure
by a nonzero finite constant. -/
theorem normalizedWeightedMeasure_smul_measure (μ : Measure X) (S : Set X) (w : X → ℝ)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) :
    normalizedWeightedMeasure (c • μ) S w = normalizedWeightedMeasure μ S w := by
  ext A hA
  rw [normalizedWeightedMeasure_apply _ _ _ hA, normalizedWeightedMeasure_apply _ _ _ hA,
    Measure.restrict_smul, Measure.restrict_smul, lintegral_smul_measure, lintegral_smul_measure,
    smul_eq_mul, smul_eq_mul, ENNReal.mul_div_mul_left _ _ hc0 hctop]

/-- Invariance of `MeasureTheory.normalizedWeightedMeasure` under scaling the weight by a strictly
positive real constant. -/
theorem normalizedWeightedMeasure_smul_weight (μ : Measure X) (S : Set X) (w : X → ℝ) {c : ℝ}
    (hc : 0 < c) :
    normalizedWeightedMeasure μ S (fun x ↦ c * w x) = normalizedWeightedMeasure μ S w := by
  ext A hA
  rw [normalizedWeightedMeasure_apply _ _ _ hA, normalizedWeightedMeasure_apply _ _ _ hA]
  have hmul : ∀ x, ENNReal.ofReal (c * w x) = ENNReal.ofReal c * ENNReal.ofReal (w x) :=
    fun x ↦ ENNReal.ofReal_mul hc.le
  simp_rw [hmul, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top

/-- On any extended metric space with its Borel $\sigma$-algebra, normalized weighted Euclidean
Hausdorff measure coincides with normalized weighted standard Hausdorff measure. -/
theorem normalizedWeightedMeasure_euclideanHausdorff_eq_hausdorff {Y : Type*} [EMetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (k : ℕ) (S : Set Y) (w : Y → ℝ) :
    normalizedWeightedMeasure (μHE[k] : Measure Y) S w =
      normalizedWeightedMeasure (μH[k] : Measure Y) S w := by
  rw [Measure.euclideanHausdorffMeasure_def, ENNReal.smul_def]
  exact normalizedWeightedMeasure_smul_measure (μH[k] : Measure Y) S w
    (ENNReal.coe_ne_zero.mpr (Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero k))
    ENNReal.coe_ne_top

/-- Almost every point with respect to `MeasureTheory.normalizedWeightedMeasure μ S w` belongs to
the measurable set `S`. -/
theorem normalizedWeightedMeasure_ae_mem (μ : Measure X) {S : Set X} (hS : MeasurableSet S)
    (w : X → ℝ) :
    ∀ᵐ x ∂normalizedWeightedMeasure μ S w, x ∈ S := by
  rw [ae_iff]
  change normalizedWeightedMeasure μ S w Sᶜ = 0
  rw [normalizedWeightedMeasure_apply _ _ _ hS.compl, Set.inter_compl_self, Measure.restrict_empty,
    lintegral_zero_measure, ENNReal.zero_div]

/-- Bochner expectation formula for `MeasureTheory.normalizedWeightedMeasure`. -/
theorem integral_normalizedWeightedMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure X} {S : Set X} {w : X → ℝ} (hw : IntegrableOn w S μ)
    (hw_nn : ∀ᵐ x ∂μ.restrict S, 0 ≤ w x) (hw_pos : 0 < ∫ x in S, w x ∂μ) (φ : X → F) :
    ∫ x, φ x ∂normalizedWeightedMeasure μ S w =
      (∫ x in S, w x ∂μ)⁻¹ • ∫ x in S, w x • φ x ∂μ := by
  have hmass : ∫⁻ x in S, ENNReal.ofReal (w x) ∂μ = ENNReal.ofReal (∫ x in S, w x ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hw hw_nn).symm
  have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (w x)) (μ.restrict S) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hw.aestronglyMeasurable.aemeasurable
  have hlt : ∀ᵐ x ∂μ.restrict S, ENNReal.ofReal (w x) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [normalizedWeightedMeasure_eq_inv_lintegral_smul, integral_smul_measure, hmass,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hw_pos.le,
    integral_withDensity_eq_integral_toReal_smul₀ hmeas hlt]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hw_nn] with x hx
  rw [ENNReal.toReal_ofReal hx]

/-- Scalar expectation formula for `MeasureTheory.normalizedWeightedMeasure`. -/
theorem integral_normalizedWeightedMeasure_real {μ : Measure X} {S : Set X} {w : X → ℝ}
    (hw : IntegrableOn w S μ) (hw_nn : ∀ᵐ x ∂μ.restrict S, 0 ≤ w x)
    (hw_pos : 0 < ∫ x in S, w x ∂μ) (φ : X → ℝ) :
    ∫ x, φ x ∂normalizedWeightedMeasure μ S w =
      (∫ x in S, φ x * w x ∂μ) / (∫ x in S, w x ∂μ) := by
  rw [integral_normalizedWeightedMeasure hw hw_nn hw_pos φ, smul_eq_mul, div_eq_inv_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]

/-- Any normalized weighted probability measure supported on a bounded measurable set has finite
`p`-moment for every `p : ℝ≥0∞` (including `p = ∞`). -/
theorem hasFiniteMoment_normalizedWeightedMeasure_of_isBounded {Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y] {μ : Measure Y} {S : Set Y} {w : Y → ℝ}
    (hprob : IsProbabilityMeasure (normalizedWeightedMeasure μ S w)) (hS : MeasurableSet S)
    (hSb : Bornology.IsBounded S) (p : ℝ≥0∞) :
    TauCeti.HasFiniteMoment p (normalizedWeightedMeasure μ S w) := by
  have := hprob
  obtain ⟨x₀⟩ := ‹Nonempty Y›
  obtain ⟨R, hSR⟩ := hSb.subset_closedBall x₀
  rw [TauCeti.hasFiniteMoment_def]
  refine ⟨x₀, ?_⟩
  have hmeas : AEStronglyMeasurable (fun y : Y ↦ edist x₀ y) (normalizedWeightedMeasure μ S w) :=
    (continuous_edist.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable
  refine (memLp_const_eNorm (μ := normalizedWeightedMeasure μ S w) (p := p)
    (c := ENNReal.ofReal R) ENNReal.ofReal_ne_top).of_le_eNorm hmeas ?_
  filter_upwards [normalizedWeightedMeasure_ae_mem μ hS w] with y hy
  have hdist : dist y x₀ ≤ R := Metric.mem_closedBall.mp (hSR hy)
  rw [eNorm_eq_self, edist_comm, edist_dist]
  exact ENNReal.ofReal_le_ofReal hdist

end NormalizedWeighted

/-! ### Weighted Gibbs measures -/

section WeightedGibbs

variable {X : Type*} [MeasurableSpace X]

/-- The weighted Gibbs measure with reference measure `ν`, weight `ψ : X → ℝ`, temperature
parameter `ε : ℝ`, and potential `U : X → ℝ`, defined by exponentially tilting the density measure
`ν.withDensity (fun x ↦ ENNReal.ofReal (ψ x))` at inverse temperature `ε⁻¹`. -/
def weightedGibbsMeasure (ν : Measure X) (ψ : X → ℝ) (ε : ℝ) (U : X → ℝ) : Measure X :=
  gibbsMeasure (ν.withDensity (fun x ↦ ENNReal.ofReal (ψ x))) ε⁻¹ U

/-- Definitional unfolding of `MeasureTheory.weightedGibbsMeasure`. -/
theorem weightedGibbsMeasure_def (ν : Measure X) (ψ : X → ℝ) (ε : ℝ) (U : X → ℝ) :
    weightedGibbsMeasure ν ψ ε U =
      gibbsMeasure (ν.withDensity (fun x ↦ ENNReal.ofReal (ψ x))) ε⁻¹ U := by
  rfl

/-- For unit weight `ψ ≡ 1`, `MeasureTheory.weightedGibbsMeasure` reduces to
`MeasureTheory.gibbsMeasure`. -/
@[simp]
theorem weightedGibbsMeasure_one (ν : Measure X) (ε : ℝ) (U : X → ℝ) :
    weightedGibbsMeasure ν (fun _ ↦ 1) ε U = gibbsMeasure ν ε⁻¹ U := by
  simp [weightedGibbsMeasure_def]

/-- Partition function of the weighted density measure `ν.withDensity (ENNReal.ofReal ∘ ψ)`. -/
theorem gibbsPartition_withDensity_ofReal {ν : Measure X} {ψ U : X → ℝ} {ε : ℝ}
    (hψ_meas : AEMeasurable ψ ν) (hψ_nn : ∀ᵐ x ∂ν, 0 ≤ ψ x) :
    gibbsPartition (ν.withDensity (fun x ↦ ENNReal.ofReal (ψ x))) ε⁻¹ U =
      ∫ x, ψ x * Real.exp (-(U x / ε)) ∂ν := by
  have hf_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (ψ x)) ν :=
    ENNReal.measurable_ofReal.comp_aemeasurable hψ_meas
  have hf_lt : ∀ᵐ x ∂ν, ENNReal.ofReal (ψ x) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [gibbsPartition_def, integral_withDensity_eq_integral_toReal_smul₀ hf_meas hf_lt]
  refine integral_congr_ae ?_
  filter_upwards [hψ_nn] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul, div_eq_inv_mul]

private theorem neZero_withDensity_ofReal_of_pos_integral {ν : Measure X} {ψ U : X → ℝ} {ε : ℝ}
    (hψ_meas : AEMeasurable ψ ν) (hψ_nn : ∀ᵐ x ∂ν, 0 ≤ ψ x)
    (hpos : 0 < ∫ x, ψ x * Real.exp (-(U x / ε)) ∂ν) :
    NeZero (ν.withDensity (fun x ↦ ENNReal.ofReal (ψ x))) := by
  refine ⟨fun hzero ↦ ?_⟩
  have hlint : ∫⁻ x, ENNReal.ofReal (ψ x) ∂ν = 0 := by
    have h1 := congrArg (fun m : Measure X ↦ m Set.univ) hzero
    simpa [withDensity_apply _ MeasurableSet.univ] using h1
  have hofReal0 : (fun x ↦ ENNReal.ofReal (ψ x)) =ᵐ[ν] 0 :=
    (lintegral_eq_zero_iff' (ENNReal.measurable_ofReal.comp_aemeasurable hψ_meas)).mp hlint
  have hint0 : ∫ x, ψ x * Real.exp (-(U x / ε)) ∂ν = 0 := by
    have hzero_ae : (fun x ↦ ψ x * Real.exp (-(U x / ε))) =ᵐ[ν] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hofReal0, hψ_nn] with x hx hnn
      have hψ0 : ψ x = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp hx) hnn
      simp [hψ0]
    rw [integral_congr_ae hzero_ae, integral_zero]
  exact hpos.ne' hint0

private theorem integrable_exp_withDensity_ofReal {ν : Measure X} {ψ U : X → ℝ} {ε : ℝ}
    (hψ_meas : AEMeasurable ψ ν) (hU_meas : AEMeasurable U ν) (hψ_nn : ∀ᵐ x ∂ν, 0 ≤ ψ x)
    (hint : Integrable (fun x ↦ ψ x * Real.exp (-(U x / ε))) ν) :
    Integrable (fun x ↦ Real.exp (-(ε⁻¹ * U x)))
      (ν.withDensity (fun x ↦ ENNReal.ofReal (ψ x))) := by
  have hf_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (ψ x)) ν :=
    ENNReal.measurable_ofReal.comp_aemeasurable hψ_meas
  have hf_lt : ∀ᵐ x ∂ν, ENNReal.ofReal (ψ x) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hU_aesm : AEStronglyMeasurable (fun x ↦ Real.exp (-(ε⁻¹ * U x)))
      (ν.withDensity (fun x ↦ ENNReal.ofReal (ψ x))) := by
    have h1 : AEMeasurable (fun x ↦ Real.exp (-(ε⁻¹ * U x))) ν :=
      (Real.measurable_exp.comp ((measurable_const.mul measurable_id).neg)).comp_aemeasurable
        hU_meas
    exact (h1.mono_ac (withDensity_absolutelyContinuous ν _)).aestronglyMeasurable
  rw [integrable_withDensity_iff_integrable_smul₀' hf_meas hf_lt]
  refine hint.congr ?_
  filter_upwards [hψ_nn] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul, div_eq_inv_mul]

/-- The weighted Gibbs measure is a probability measure whenever the weighted Boltzmann density is
integrable with strictly positive integral and nonnegative weight. -/
theorem isProbabilityMeasure_weightedGibbsMeasure {ν : Measure X} {ψ U : X → ℝ}
    {ε : ℝ} (hint : Integrable (fun x ↦ ψ x * Real.exp (-(U x / ε))) ν)
    (hψ_nn : ∀ᵐ x ∂ν, 0 ≤ ψ x) (hpos : 0 < ∫ x, ψ x * Real.exp (-(U x / ε)) ∂ν)
    (hψ_meas : AEMeasurable ψ ν) (hU_meas : AEMeasurable U ν) :
    IsProbabilityMeasure (weightedGibbsMeasure ν ψ ε U) := by
  rw [weightedGibbsMeasure_def]
  have : NeZero (ν.withDensity (fun x ↦ ENNReal.ofReal (ψ x))) :=
    neZero_withDensity_ofReal_of_pos_integral hψ_meas hψ_nn hpos
  exact isProbabilityMeasure_gibbsMeasure
    (integrable_exp_withDensity_ofReal hψ_meas hU_meas hψ_nn hint)

/-- Bochner expectation formula for `MeasureTheory.weightedGibbsMeasure`. -/
theorem integral_weightedGibbsMeasure_vector {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ν : Measure X} {ψ U : X → ℝ} {ε : ℝ} (hψ_meas : AEMeasurable ψ ν)
    (hψ_nn : ∀ᵐ x ∂ν, 0 ≤ ψ x) (φ : X → F) :
    ∫ x, φ x ∂weightedGibbsMeasure ν ψ ε U =
      (∫ x, ψ x * Real.exp (-(U x / ε)) ∂ν)⁻¹ •
        ∫ x, (ψ x * Real.exp (-(U x / ε))) • φ x ∂ν := by
  have hf_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (ψ x)) ν :=
    ENNReal.measurable_ofReal.comp_aemeasurable hψ_meas
  have hf_lt : ∀ᵐ x ∂ν, ENNReal.ofReal (ψ x) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [weightedGibbsMeasure_def, integral_gibbsMeasure,
    gibbsPartition_withDensity_ofReal hψ_meas hψ_nn,
    integral_withDensity_eq_integral_toReal_smul₀ hf_meas hf_lt, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [hψ_nn] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
  congr 1
  ring

/-- Scalar expectation formula for `MeasureTheory.weightedGibbsMeasure`. -/
theorem integral_weightedGibbsMeasure {ν : Measure X} {ψ U : X → ℝ} {ε : ℝ}
    (hψ_meas : AEMeasurable ψ ν) (hψ_nn : ∀ᵐ x ∂ν, 0 ≤ ψ x) (φ : X → ℝ) :
    ∫ x, φ x ∂weightedGibbsMeasure ν ψ ε U =
      (∫ x, ψ x * Real.exp (-(U x / ε)) ∂ν)⁻¹ *
        ∫ x, φ x * ψ x * Real.exp (-(U x / ε)) ∂ν := by
  rw [integral_weightedGibbsMeasure_vector hψ_meas hψ_nn φ, smul_eq_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul]
  ring

end WeightedGibbs

/-! ### Coercive stretched-exponential integrability and finite moments -/

section CoerciveIntegrability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- On a finite-dimensional real normed space with an additive Haar measure, the radial
stretched-exponential weight `‖x‖ ^ β * exp (-(c * ‖x‖ ^ α))` is integrable whenever `0 ≤ β`,
`0 < α`, and `0 < c`. -/
theorem integrable_norm_rpow_mul_exp_neg_norm_rpow {β α c : ℝ} (hβ : 0 ≤ β) (hα : 0 < α)
    (hc : 0 < c) :
    Integrable (fun x : E ↦ ‖x‖ ^ β * Real.exp (-(c * ‖x‖ ^ α))) μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : CompactSpace E := Finite.compactSpace
    refine (integrable_const ((0 : ℝ) ^ β * Real.exp (-(c * (0 : ℝ) ^ α)))).congr ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    dsimp only
    rw [Subsingleton.elim x 0, norm_zero]
  · refine (integrable_fun_norm_addHaar μ
      (f := fun t : ℝ ↦ t ^ β * Real.exp (-(c * t ^ α)))).mpr ?_
    have hs : -1 < ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + β := by
      have h1 : (0 : ℝ) ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hbase := integrableOn_rpow_mul_exp_neg_mul_rpow hs hα hc
    refine hbase.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    dsimp only
    rw [smul_eq_mul, ← mul_assoc, ← Real.rpow_natCast t (Module.finrank ℝ E - 1),
      ← Real.rpow_add ht0, neg_mul]

/-- On a finite-dimensional real normed space with an additive Haar measure, the stretched
exponential `exp (-(c * ‖x‖ ^ α))` is integrable whenever `0 < α` and `0 < c`. -/
theorem integrable_exp_neg_norm_rpow {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    Integrable (fun x : E ↦ Real.exp (-(c * ‖x‖ ^ α))) μ := by
  simpa only [Real.rpow_zero, one_mul] using
    integrable_norm_rpow_mul_exp_neg_norm_rpow (E := E) (μ := μ) le_rfl hα hc

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem abs_mul_exp_neg_div_le_of_coercive {U ψ : E → ℝ} {m α R A c ε M : ℝ}
    (hα : 0 < α) (hcoer : ∀ x, R ≤ ‖x‖ → m * ‖x‖ ^ α ≤ U x)
    (hψ_bound : ∀ x, |ψ x| ≤ A * Real.exp (c * ‖x‖ ^ α)) (hε : 0 < ε)
    (hlow : ∀ x, ‖x‖ ≤ R → -M ≤ U x) (hA : 0 ≤ A) (hc_nn : 0 ≤ c) (hδ : 0 < m / ε - c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : E,
      |ψ x * Real.exp (-(U x / ε))| ≤ K * Real.exp (-((m / ε - c) * ‖x‖ ^ α)) := by
  set δ := m / ε - c
  set K := max A (A * Real.exp (c * R ^ α + M / ε + δ * R ^ α))
  refine ⟨K, le_trans hA (le_max_left _ _), fun x ↦ ?_⟩
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  by_cases hx : R ≤ ‖x‖
  · have hU : m * ‖x‖ ^ α ≤ U x := hcoer x hx
    have hdiv : m / ε * ‖x‖ ^ α ≤ U x / ε := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hU hε.le
    calc |ψ x| * Real.exp (-(U x / ε))
        ≤ A * Real.exp (c * ‖x‖ ^ α) * Real.exp (-(m / ε * ‖x‖ ^ α)) := by
          gcongr
          exact hψ_bound x
      _ = A * Real.exp (-(δ * ‖x‖ ^ α)) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          dsimp only [δ]
          ring
      _ ≤ K * Real.exp (-(δ * ‖x‖ ^ α)) := by
          gcongr
          exact le_max_left _ _
  · have hxR : ‖x‖ ≤ R := le_of_not_ge hx
    have hU : -M ≤ U x := hlow x hxR
    have hdiv : -(U x / ε) ≤ M / ε := by
      have : -M / ε ≤ U x / ε := div_le_div_of_nonneg_right hU hε.le
      linarith [neg_div ε M]
    have hrpow : ‖x‖ ^ α ≤ R ^ α := Real.rpow_le_rpow (norm_nonneg x) hxR hα.le
    calc |ψ x| * Real.exp (-(U x / ε))
        ≤ A * Real.exp (c * ‖x‖ ^ α) * Real.exp (M / ε) := by
          gcongr
          exact hψ_bound x
      _ ≤ A * Real.exp (c * R ^ α) * Real.exp (M / ε) := by
          gcongr
      _ ≤ A * Real.exp (c * R ^ α + M / ε + δ * R ^ α) * Real.exp (-(δ * ‖x‖ ^ α)) := by
          rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hA
      _ ≤ K * Real.exp (-(δ * ‖x‖ ^ α)) := by
          gcongr
          exact le_max_right _ _

/-- Under stretched-exponential coercivity of `U` dominating the exponential growth of `ψ`, every
polynomial-weighted Gibbs density `‖x‖ ^ β * (ψ x * exp (-(U x / ε)))` (`β ≥ 0`) is integrable with
respect to any additive Haar measure on a finite-dimensional real normed space. -/
theorem integrable_norm_rpow_mul_exp_neg_div_of_coercive {U ψ : E → ℝ}
    (hU_meas : AEStronglyMeasurable U μ) (hψ_meas : AEStronglyMeasurable ψ μ)
    {m α R A c ε β : ℝ} (hα : 0 < α) (hcoer : ∀ x, R ≤ ‖x‖ → m * ‖x‖ ^ α ≤ U x)
    (hA : 0 ≤ A) (hc_nn : 0 ≤ c) (hψ_bound : ∀ x, |ψ x| ≤ A * Real.exp (c * ‖x‖ ^ α))
    (hε : 0 < ε) (hcm : c < m / ε) (hlow : ∃ M, ∀ x, ‖x‖ ≤ R → -M ≤ U x) (hβ : 0 ≤ β) :
    Integrable (fun x : E ↦ ‖x‖ ^ β * (ψ x * Real.exp (-(U x / ε)))) μ := by
  obtain ⟨M, hM⟩ := hlow
  have hδ : 0 < m / ε - c := sub_pos.mpr hcm
  obtain ⟨K, _, hK⟩ :=
    abs_mul_exp_neg_div_le_of_coercive hα hcoer hψ_bound hε hM hA hc_nn hδ
  have hdom : Integrable (fun x : E ↦ K * (‖x‖ ^ β * Real.exp (-((m / ε - c) * ‖x‖ ^ α)))) μ :=
    (integrable_norm_rpow_mul_exp_neg_norm_rpow (E := E) (μ := μ) hβ hα hδ).const_mul K
  have haesm : AEStronglyMeasurable (fun x : E ↦ ‖x‖ ^ β * (ψ x * Real.exp (-(U x / ε)))) μ := by
    have hnorm : AEStronglyMeasurable (fun x : E ↦ ‖x‖ ^ β) μ :=
      (continuous_norm.measurable.pow_const β).aestronglyMeasurable
    have hexp : AEStronglyMeasurable (fun x : E ↦ Real.exp (-(U x / ε))) μ :=
      (Real.continuous_exp.comp (continuous_id.div_const ε).neg).comp_aestronglyMeasurable hU_meas
    exact hnorm.mul (hψ_meas.mul hexp)
  refine hdom.mono' haesm (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) β)]
  calc ‖x‖ ^ β * |ψ x * Real.exp (-(U x / ε))|
      ≤ ‖x‖ ^ β * (K * Real.exp (-((m / ε - c) * ‖x‖ ^ α))) := by
        gcongr
        exact hK x
    _ = K * (‖x‖ ^ β * Real.exp (-((m / ε - c) * ‖x‖ ^ α))) := by ring

/-- Under stretched-exponential coercivity of `U` dominating the exponential growth of `ψ`, the
weighted Gibbs density `ψ x * exp (-(U x / ε))` is integrable with respect to any additive Haar
measure on a finite-dimensional real normed space. -/
theorem integrable_mul_exp_neg_div_of_coercive {U ψ : E → ℝ}
    (hU_meas : AEStronglyMeasurable U μ) (hψ_meas : AEStronglyMeasurable ψ μ)
    {m α R A c ε : ℝ} (hα : 0 < α) (hcoer : ∀ x, R ≤ ‖x‖ → m * ‖x‖ ^ α ≤ U x)
    (hA : 0 ≤ A) (hc_nn : 0 ≤ c) (hψ_bound : ∀ x, |ψ x| ≤ A * Real.exp (c * ‖x‖ ^ α))
    (hε : 0 < ε) (hcm : c < m / ε) (hlow : ∃ M, ∀ x, ‖x‖ ≤ R → -M ≤ U x) :
    Integrable (fun x : E ↦ ψ x * Real.exp (-(U x / ε))) μ := by
  simpa only [Real.rpow_zero, one_mul] using
    integrable_norm_rpow_mul_exp_neg_div_of_coercive hU_meas hψ_meas hα hcoer hA hc_nn
      hψ_bound hε hcm hlow le_rfl

/-- Under stretched-exponential coercivity of `U`, nonnegative weight `ψ`, and positive partition
integral, the weighted Gibbs measure `weightedGibbsMeasure μ ψ ε U` has finite `p`-moment for
every `p < ∞`. -/
theorem hasFiniteMoment_weightedGibbsMeasure_of_coercive {U ψ : E → ℝ}
    (hU_meas : AEStronglyMeasurable U μ) (hψ_meas : AEStronglyMeasurable ψ μ)
    {m α R A c ε : ℝ} (hα : 0 < α) (hcoer : ∀ x, R ≤ ‖x‖ → m * ‖x‖ ^ α ≤ U x)
    (hA : 0 ≤ A) (hc_nn : 0 ≤ c) (hψ_bound : ∀ x, |ψ x| ≤ A * Real.exp (c * ‖x‖ ^ α))
    (hε : 0 < ε) (hcm : c < m / ε) (hlow : ∃ M, ∀ x, ‖x‖ ≤ R → -M ≤ U x)
    (hψ_nn : ∀ᵐ x ∂μ, 0 ≤ ψ x) (hpos : 0 < ∫ x, ψ x * Real.exp (-(U x / ε)) ∂μ)
    {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    TauCeti.HasFiniteMoment p (weightedGibbsMeasure μ ψ ε U) := by
  rw [TauCeti.hasFiniteMoment_def]
  refine ⟨(0 : E), ?_⟩
  have hed_meas : AEStronglyMeasurable (fun y : E ↦ edist (0 : E) y)
      (weightedGibbsMeasure μ ψ ε U) :=
    (continuous_edist.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable
  rw [MemLp]
  by_cases hp0 : p = 0
  · subst hp0
    rw [eLpNorm_exponent_zero hed_meas]
    exact ENNReal.zero_lt_top
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hed_meas]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have hZ_eq :
        gibbsPartition (μ.withDensity (fun x ↦ ENNReal.ofReal (ψ x))) ε⁻¹ U =
          ∫ x, ψ x * Real.exp (-(U x / ε)) ∂μ :=
      gibbsPartition_withDensity_ofReal hψ_meas.aemeasurable hψ_nn
    set Z := ∫ x, ψ x * Real.exp (-(U x / ε)) ∂μ
    have hmom : Integrable (fun x : E ↦ Z⁻¹ * (‖x‖ ^ p.toReal * (ψ x * Real.exp (-(U x / ε)))))
        μ :=
      (integrable_norm_rpow_mul_exp_neg_div_of_coercive hU_meas hψ_meas hα hcoer hA hc_nn
        hψ_bound hε hcm hlow ENNReal.toReal_nonneg).const_mul Z⁻¹
    have hlint_eq :
        ∫⁻ y : E, ‖edist (0 : E) y‖ₑ ^ p.toReal ∂weightedGibbsMeasure μ ψ ε U =
          ∫⁻ y : E, ENNReal.ofReal (Z⁻¹ * (‖y‖ ^ p.toReal * (ψ y * Real.exp (-(U y / ε)))))
            ∂μ := by
      have hψ_em : AEMeasurable (fun y : E ↦ ENNReal.ofReal (ψ y)) μ :=
        ENNReal.measurable_ofReal.comp_aemeasurable hψ_meas.aemeasurable
      have h1 : AEMeasurable (fun y : E ↦ Real.exp (-(ε⁻¹ * U y)) / Z) μ :=
        ((Real.measurable_exp.comp
          ((measurable_const.mul measurable_id).neg)).comp_aemeasurable
          hU_meas.aemeasurable).div_const Z
      have h2 : AEMeasurable (fun y : E ↦ ‖edist (0 : E) y‖ₑ ^ p.toReal) μ := by
        have hm : Measurable (fun y : E ↦ edist (0 : E) y ^ p.toReal) :=
          (continuous_edist.comp (continuous_const.prodMk continuous_id)).measurable.pow_const _
        simpa only [eNorm_eq_self] using hm.aemeasurable
      have h12 : AEMeasurable
          (fun y : E ↦ ENNReal.ofReal (Real.exp (-(ε⁻¹ * U y)) / Z) *
            ‖edist (0 : E) y‖ₑ ^ p.toReal) μ :=
        (ENNReal.measurable_ofReal.comp_aemeasurable h1).mul h2
      rw [weightedGibbsMeasure_def, lintegral_gibbsMeasure, hZ_eq,
        lintegral_withDensity_eq_lintegral_mul₀ hψ_em h12]
      refine lintegral_congr_ae ?_
      filter_upwards [hψ_nn] with y hy
      dsimp only [Pi.mul_apply]
      rw [eNorm_eq_self, edist_zero_left, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg y) ENNReal.toReal_nonneg]
      rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hpos.le),
        ← ENNReal.ofReal_mul hy]
      congr 1
      rw [div_eq_inv_mul, div_eq_inv_mul]
      ring
    rw [hlint_eq]
    have hnn : ∀ᵐ y ∂μ,
        0 ≤ Z⁻¹ * (‖y‖ ^ p.toReal * (ψ y * Real.exp (-(U y / ε)))) := by
      filter_upwards [hψ_nn] with y hy
      positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hmom hnn]
    exact ENNReal.ofReal_ne_top

end CoerciveIntegrability

/-! ### Concrete non-degenerate witnesses -/

section Examples

private theorem integral_Icc_unit_one_add :
    ∫ x in Set.Icc (0 : ℝ) 1, (1 + x) ∂volume = 3 / 2 := by
  have hid : IntervalIntegrable (fun x : ℝ ↦ x) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ x).intervalIntegrable _ _
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_add intervalIntegrable_const hid,
    intervalIntegral.integral_const, integral_id]
  norm_num

private theorem integral_Icc_unit_mul_one_add :
    ∫ x in Set.Icc (0 : ℝ) 1, x * (1 + x) ∂volume = 5 / 6 := by
  have hid : IntervalIntegrable (fun x : ℝ ↦ x) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ x).intervalIntegrable _ _
  have hsq : IntervalIntegrable (fun x : ℝ ↦ x ^ 2) volume 0 1 :=
    (continuous_pow 2).intervalIntegrable _ _
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hfun : (fun x : ℝ ↦ x * (1 + x)) = fun x : ℝ ↦ x + x ^ 2 := by
    funext x
    ring
  rw [hfun, intervalIntegral.integral_add hid hsq, integral_id, integral_pow]
  norm_num

/-- The normalized weighted measure on `[0, 1]` with affine weight `1 + x` is a probability
measure. -/
theorem isProbabilityMeasure_normalizedWeightedMeasure_Icc_unit :
    IsProbabilityMeasure
      (normalizedWeightedMeasure (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) (fun x ↦ 1 + x)) := by
  have hint : IntegrableOn (fun x : ℝ ↦ 1 + x) (Set.Icc (0 : ℝ) 1) volume :=
    (continuous_const.add continuous_id).continuousOn.integrableOn_compact isCompact_Icc
  have hnn : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1), 0 ≤ 1 + x := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun x hx ↦ by linarith [hx.1]
  exact isProbabilityMeasure_normalizedWeightedMeasure_of_integrableOn hint hnn
    (by rw [integral_Icc_unit_one_add]; norm_num)

/-- The normalized weighted measure on `[0, 1]` with weight `1 + x` has finite `p`-moment for every
`p : ℝ≥0∞`. -/
theorem hasFiniteMoment_normalizedWeightedMeasure_Icc_unit (p : ℝ≥0∞) :
    TauCeti.HasFiniteMoment p
      (normalizedWeightedMeasure (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) (fun x ↦ 1 + x)) :=
  hasFiniteMoment_normalizedWeightedMeasure_of_isBounded
    isProbabilityMeasure_normalizedWeightedMeasure_Icc_unit measurableSet_Icc
    (Metric.isBounded_Icc 0 1) p

/-- The expectation of the identity on `[0, 1]` under the weight `1 + x` equals `5 / 9`. -/
theorem integral_id_normalizedWeightedMeasure_Icc_unit :
    ∫ x : ℝ, x ∂normalizedWeightedMeasure volume (Set.Icc (0 : ℝ) 1) (fun x ↦ 1 + x) = 5 / 9 := by
  have hint : IntegrableOn (fun x : ℝ ↦ 1 + x) (Set.Icc (0 : ℝ) 1) volume :=
    (continuous_const.add continuous_id).continuousOn.integrableOn_compact isCompact_Icc
  have hnn : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1), 0 ≤ 1 + x := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun x hx ↦ by linarith [hx.1]
  rw [integral_normalizedWeightedMeasure_real hint hnn
    (by rw [integral_Icc_unit_one_add]; norm_num) (fun x ↦ x),
    integral_Icc_unit_mul_one_add, integral_Icc_unit_one_add]
  norm_num

private theorem gaussian_witness_setup :
    Integrable (fun x : ℝ ↦ Real.exp (x ^ 2 / 4) * Real.exp (-(x ^ 2 / 1))) volume ∧
      0 < ∫ x : ℝ, Real.exp (x ^ 2 / 4) * Real.exp (-(x ^ 2 / 1)) ∂volume := by
  have hU_meas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) volume :=
    (continuous_pow 2).aestronglyMeasurable
  have hψ_meas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (x ^ 2 / 4)) volume :=
    (Real.continuous_exp.comp ((continuous_pow 2).div_const 4)).aestronglyMeasurable
  have hcoer : ∀ x : ℝ, (0 : ℝ) ≤ ‖x‖ → (1 : ℝ) * ‖x‖ ^ (2 : ℝ) ≤ x ^ 2 := fun x _ ↦ by
    rw [one_mul, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hψ_bound : ∀ x : ℝ, |Real.exp (x ^ 2 / 4)| ≤ 1 * Real.exp ((1 / 4 : ℝ) * ‖x‖ ^ (2 : ℝ)) :=
    fun x ↦ by
      rw [abs_of_pos (Real.exp_pos _), one_mul, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      exact le_of_eq (congrArg Real.exp (by ring))
  have hint : Integrable (fun x : ℝ ↦ Real.exp (x ^ 2 / 4) * Real.exp (-(x ^ 2 / 1))) volume :=
    integrable_mul_exp_neg_div_of_coercive hU_meas hψ_meas (m := 1) (α := 2) (R := 0) (A := 1)
      (c := 1 / 4) (ε := 1) (by norm_num) hcoer zero_le_one (by norm_num) hψ_bound
      one_pos (by norm_num) ⟨0, fun x _ ↦ by rw [neg_zero]; positivity⟩
  refine ⟨hint, ?_⟩
  refine integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℝ)) ?_ hint ?_ ?_
  · exact (Real.continuous_exp.comp ((continuous_pow 2).div_const 4)).mul
      (Real.continuous_exp.comp (((continuous_pow 2).div_const 1).neg))
  · intro x
    positivity
  · simp

/-- The one-dimensional Gaussian weighted Gibbs measure with `ψ x = exp (x ^ 2 / 4)`,
`U x = x ^ 2`, and `ε = 1` is a probability measure. -/
theorem isProbabilityMeasure_weightedGibbsMeasure_gaussian :
    IsProbabilityMeasure
      (weightedGibbsMeasure (volume : Measure ℝ) (fun x ↦ Real.exp (x ^ 2 / 4)) 1
        (fun x ↦ x ^ 2)) := by
  obtain ⟨hint, hpos⟩ := gaussian_witness_setup
  exact isProbabilityMeasure_weightedGibbsMeasure hint
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hpos
    (Real.continuous_exp.comp ((continuous_pow 2).div_const 4)).measurable.aemeasurable
    (continuous_pow 2).measurable.aemeasurable

/-- The one-dimensional Gaussian weighted Gibbs measure with `ψ x = exp (x ^ 2 / 4)`,
`U x = x ^ 2`, and `ε = 1` has finite `p`-moment for every `p < ∞`. -/
theorem hasFiniteMoment_weightedGibbsMeasure_gaussian {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    TauCeti.HasFiniteMoment p
      (weightedGibbsMeasure (volume : Measure ℝ) (fun x ↦ Real.exp (x ^ 2 / 4)) 1
        (fun x ↦ x ^ 2)) := by
  obtain ⟨_, hpos⟩ := gaussian_witness_setup
  have hU_meas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) volume :=
    (continuous_pow 2).aestronglyMeasurable
  have hψ_meas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (x ^ 2 / 4)) volume :=
    (Real.continuous_exp.comp ((continuous_pow 2).div_const 4)).aestronglyMeasurable
  have hcoer : ∀ x : ℝ, (0 : ℝ) ≤ ‖x‖ → (1 : ℝ) * ‖x‖ ^ (2 : ℝ) ≤ x ^ 2 := fun x _ ↦ by
    rw [one_mul, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hψ_bound : ∀ x : ℝ, |Real.exp (x ^ 2 / 4)| ≤ 1 * Real.exp ((1 / 4 : ℝ) * ‖x‖ ^ (2 : ℝ)) :=
    fun x ↦ by
      rw [abs_of_pos (Real.exp_pos _), one_mul, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      exact le_of_eq (congrArg Real.exp (by ring))
  exact hasFiniteMoment_weightedGibbsMeasure_of_coercive hU_meas hψ_meas (m := 1) (α := 2)
    (R := 0) (A := 1) (c := 1 / 4) (ε := 1) (by norm_num) hcoer zero_le_one (by norm_num)
    hψ_bound one_pos (by norm_num) ⟨0, fun x _ ↦ by rw [neg_zero]; positivity⟩
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hpos hp

end Examples

end MeasureTheory
