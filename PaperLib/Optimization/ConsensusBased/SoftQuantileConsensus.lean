module

public import PaperLib.Optimization.ConsensusBased.LaplacePrinciple
public import PaperLib.Probability.Quantile.SoftQuantile
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Soft-Quantile Consensus Mappings and Moment Stability

Paper-independent theory of soft-quantile weighted probability measures, Gibbs--Laplace soft
consensus centroids, fourth-moment stability bounds, and empirical ensemble regularity on normed
spaces in the `ConsensusBased` namespace.

## Main declarations

- **Soft-quantile measure and consensus centroid**: `ConsensusBased.softQuantileWeight`,
  `ConsensusBased.softQuantileMeasure`, `ConsensusBased.softConsensusDenom`,
  `ConsensusBased.softConsensusNumer`, `ConsensusBased.softConsensusPoint`, and their `_def`
  unfolding identities and bridges to `Optimization.gibbsPartition` and
  `Optimization.consensusPoint`.
- **Measure properties and moment stability**: `ConsensusBased.softQuantileMeasure_le`,
  `ConsensusBased.isFiniteMeasure_softQuantileMeasure`, `ConsensusBased.softQuantileMeasure_univ`,
  `ConsensusBased.softQuantileMeasure_real_univ`, `ConsensusBased.integral_softQuantileMeasure`,
  `ConsensusBased.norm_softConsensusPoint_pow_four_le_integral`.
- **Deterministic numerator and denominator bounds**: `ConsensusBased.softConsensusDenom_ge`,
  `ConsensusBased.norm_softConsensusNumer_le`,
  `ConsensusBased.norm_softConsensusPoint_le_of_fourthMoment_le`.
- **Empirical ensemble regularity**: `ConsensusBased.softConsensusEmpLipConst`,
  `ConsensusBased.softConsensusEmpLipConst_pos`,
  `ConsensusBased.norm_softConsensusPoint_empirical_sub_le_explicit`,
  `ConsensusBased.norm_softConsensusPoint_empirical_sub_le`,
  `ConsensusBased.norm_softConsensusPoint_empirical_le`.
- **Concrete consensus witnesses**: `ConsensusBased.softConsensusPoint_dirac`,
  `ConsensusBased.softConsensusPoint_two_point_zero`.
-/

public section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace ConsensusBased

/-! ### Soft-Quantile Weighted Measure and Soft Consensus Centroid -/

section Definitions

variable {E : Type*} [MeasurableSpace E]

/-- Soft-quantile weight $\eta_\rho(x) = \psi((q_{\beta,\tau}^L[\rho] - L(x)) / \tau)$. -/
@[expose] noncomputable def softQuantileWeight (ψ : ℝ → ℝ) (β τ : ℝ) (L : E → ℝ)
    (ρ : Measure E) (x : E) : ℝ :=
  ψ ((softQuantile ψ β τ L ρ - L x) / τ)

/-- Definitional unfolding of `ConsensusBased.softQuantileWeight`. -/
theorem softQuantileWeight_def (ψ : ℝ → ℝ) (β τ : ℝ) (L : E → ℝ) (ρ : Measure E) (x : E) :
    softQuantileWeight ψ β τ L ρ x = ψ ((softQuantile ψ β τ L ρ - L x) / τ) := rfl

/-- Soft-quantile weighted measure
$J_{\beta,\tau}^L[\rho](\mathrm{d}x) = \eta_\rho(x)\,\rho(\mathrm{d}x)$. -/
@[expose] noncomputable def softQuantileMeasure (ψ : ℝ → ℝ) (β τ : ℝ) (L : E → ℝ)
    (ρ : Measure E) : Measure E :=
  ρ.withDensity fun x ↦ ENNReal.ofReal (softQuantileWeight ψ β τ L ρ x)

/-- Definitional unfolding of `ConsensusBased.softQuantileMeasure`. -/
theorem softQuantileMeasure_def (ψ : ℝ → ℝ) (β τ : ℝ) (L : E → ℝ) (ρ : Measure E) :
    softQuantileMeasure ψ β τ L ρ =
      ρ.withDensity fun x ↦ ENNReal.ofReal (softQuantileWeight ψ β τ L ρ x) := rfl

/-- Soft-quantile measure vanishes on the zero measure. -/
@[simp]
theorem softQuantileMeasure_zero (ψ : ℝ → ℝ) (β τ : ℝ) (L : E → ℝ) :
    softQuantileMeasure ψ β τ L (0 : Measure E) = 0 := by
  rw [softQuantileMeasure_def, MeasureTheory.withDensity_zero_left]

/-- Gibbs normalizing denominator
$B(\rho) = \int_E e^{-\alpha G(x)} J_{\beta,\tau}^L[\rho](\mathrm{d}x)$. -/
@[expose] noncomputable def softConsensusDenom (ψ : ℝ → ℝ) (α β τ : ℝ) (L G : E → ℝ)
    (ρ : Measure E) : ℝ :=
  ∫ x, Real.exp (-α * G x) ∂(softQuantileMeasure ψ β τ L ρ)

/-- Definitional unfolding of `ConsensusBased.softConsensusDenom`. -/
theorem softConsensusDenom_def (ψ : ℝ → ℝ) (α β τ : ℝ) (L G : E → ℝ) (ρ : Measure E) :
    softConsensusDenom ψ α β τ L G ρ =
      ∫ x, Real.exp (-α * G x) ∂(softQuantileMeasure ψ β τ L ρ) := rfl

/-- Soft-consensus denominator vanishes on the zero measure. -/
@[simp]
theorem softConsensusDenom_zero (ψ : ℝ → ℝ) (α β τ : ℝ) (L G : E → ℝ) :
    softConsensusDenom ψ α β τ L G (0 : Measure E) = 0 := by
  rw [softConsensusDenom_def, softQuantileMeasure_zero, MeasureTheory.integral_zero_measure]

/-- Bridge from `softConsensusDenom` to `Optimization.gibbsPartition`. -/
theorem softConsensusDenom_eq_gibbsPartition (ψ : ℝ → ℝ) (α β τ : ℝ) (L G : E → ℝ)
    (ρ : Measure E) :
    softConsensusDenom ψ α β τ L G ρ =
      Optimization.gibbsPartition (softQuantileMeasure ψ β τ L ρ) Set.univ α G := by
  rw [softConsensusDenom_def, Optimization.gibbsPartition_def, setIntegral_univ]
  rfl

section VectorDefs

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Gibbs weighted numerator
$A(\rho) = \int_E e^{-\alpha G(x)} x\,J_{\beta,\tau}^L[\rho](\mathrm{d}x)$. -/
@[expose] noncomputable def softConsensusNumer (ψ : ℝ → ℝ) (α β τ : ℝ) (L G : E → ℝ)
    (ρ : Measure E) : E :=
  ∫ x, Real.exp (-α * G x) • x ∂(softQuantileMeasure ψ β τ L ρ)

/-- Definitional unfolding of `ConsensusBased.softConsensusNumer`. -/
theorem softConsensusNumer_def (ψ : ℝ → ℝ) (α β τ : ℝ) (L G : E → ℝ) (ρ : Measure E) :
    softConsensusNumer ψ α β τ L G ρ =
      ∫ x, Real.exp (-α * G x) • x ∂(softQuantileMeasure ψ β τ L ρ) := rfl

/-- Soft-quantile consensus centroid $m(\rho) = B(\rho)^{-1} A(\rho)$. -/
@[expose] noncomputable def softConsensusPoint (ψ : ℝ → ℝ) (α β τ : ℝ) (L G : E → ℝ)
    (ρ : Measure E) : E :=
  (softConsensusDenom ψ α β τ L G ρ)⁻¹ • softConsensusNumer ψ α β τ L G ρ

/-- Definitional unfolding of `ConsensusBased.softConsensusPoint`. -/
theorem softConsensusPoint_def (ψ : ℝ → ℝ) (α β τ : ℝ) (L G : E → ℝ) (ρ : Measure E) :
    softConsensusPoint ψ α β τ L G ρ =
      (softConsensusDenom ψ α β τ L G ρ)⁻¹ • softConsensusNumer ψ α β τ L G ρ := rfl

/-- Bridge from `softConsensusPoint` to `Optimization.consensusPoint`. -/
theorem softConsensusPoint_eq_consensusPoint (ψ : ℝ → ℝ) (α β τ : ℝ) (L G : E → ℝ)
    (ρ : Measure E) :
    softConsensusPoint ψ α β τ L G ρ =
      Optimization.consensusPoint (softQuantileMeasure ψ β τ L ρ) Set.univ α G := by
  rw [softConsensusPoint_def, Optimization.consensusPoint_def, softConsensusDenom_eq_gibbsPartition,
    softConsensusNumer_def, setIntegral_univ]
  rfl

/-- Soft-consensus numerator vanishes on the zero measure. -/
@[simp]
theorem softConsensusNumer_zero (ψ : ℝ → ℝ) (α β τ : ℝ) (L G : E → ℝ) :
    softConsensusNumer ψ α β τ L G (0 : Measure E) = 0 := by
  rw [softConsensusNumer_def, softQuantileMeasure_zero, MeasureTheory.integral_zero_measure]

/-- Soft-consensus centroid vanishes on the zero measure. -/
@[simp]
theorem softConsensusPoint_zero (ψ : ℝ → ℝ) (α β τ : ℝ) (L G : E → ℝ) :
    softConsensusPoint ψ α β τ L G (0 : Measure E) = 0 := by
  rw [softConsensusPoint_def, softConsensusNumer_zero, smul_zero]

end VectorDefs

end Definitions

/-! ### Measure Properties and Moment Stability -/

section MeasureProperties

variable {E : Type*} [MeasurableSpace E]

private lemma measurable_softQuantileWeight {ψ : ℝ → ℝ} {L_ψ : ℝ} (hψ : SoftSelector ψ L_ψ)
    (β τ : ℝ) {L : E → ℝ} (hL : Measurable L) (ρ : Measure E) :
    Measurable (softQuantileWeight ψ β τ L ρ) := by
  unfold softQuantileWeight
  exact hψ.continuous.measurable.comp ((measurable_const.sub hL).div_const τ)

private lemma integrable_softQuantileWeight {ψ : ℝ → ℝ} {L_ψ : ℝ} (hψ : SoftSelector ψ L_ψ)
    (β τ : ℝ) {L : E → ℝ} (hL : Measurable L) {ρ : Measure E} [IsFiniteMeasure ρ] :
    Integrable (softQuantileWeight ψ β τ L ρ) ρ := by
  refine (integrable_const (1 : ℝ)).mono
    (measurable_softQuantileWeight hψ β τ hL ρ).aestronglyMeasurable (ae_of_all ρ fun x ↦ ?_)
  rw [softQuantileWeight_def, Real.norm_of_nonneg (hψ.pos _).le, norm_one]
  exact (hψ.lt_one _).le

/-- Pointwise measure dominance $J_{\beta,\tau}^L[\rho] \le \rho$. -/
theorem softQuantileMeasure_le {ψ : ℝ → ℝ} {L_ψ : ℝ} (hψ : SoftSelector ψ L_ψ)
    (β τ : ℝ) (L : E → ℝ) (ρ : Measure E) :
    softQuantileMeasure ψ β τ L ρ ≤ ρ := by
  rw [Measure.le_iff]
  intro s hs
  rw [softQuantileMeasure_def, withDensity_apply _ hs]
  calc
    ∫⁻ x in s, ENNReal.ofReal (softQuantileWeight ψ β τ L ρ x) ∂ρ
        ≤ ∫⁻ _ in s, (1 : ℝ≥0∞) ∂ρ := by
          refine setLIntegral_mono_ae
            (aemeasurable_const : AEMeasurable (fun _ : E ↦ (1 : ℝ≥0∞)) (ρ.restrict s)) ?_
          exact ae_of_all ρ fun x _ ↦ ENNReal.ofReal_le_one.mpr (hψ.lt_one _).le
    _ = ρ s := by simp

/-- Finiteness of the soft-quantile measure whenever `ρ` is finite. -/
theorem isFiniteMeasure_softQuantileMeasure {ψ : ℝ → ℝ} {L_ψ : ℝ} (hψ : SoftSelector ψ L_ψ)
    (β τ : ℝ) (L : E → ℝ) (ρ : Measure E) [IsFiniteMeasure ρ] :
    IsFiniteMeasure (softQuantileMeasure ψ β τ L ρ) :=
  ⟨lt_of_le_of_lt ((softQuantileMeasure_le hψ β τ L ρ) Set.univ) (measure_lt_top ρ Set.univ)⟩

/-- Total mass identity $J_{\beta,\tau}^L[\rho](E) = \beta$ in `ℝ≥0∞`. -/
theorem softQuantileMeasure_univ {ψ : ℝ → ℝ} {L_ψ β τ : ℝ} (hψ : SoftSelector ψ L_ψ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hτ : 0 < τ) {L : E → ℝ} (hL : Measurable L)
    (ρ : Measure E) [IsProbabilityMeasure ρ] :
    softQuantileMeasure ψ β τ L ρ Set.univ = ENNReal.ofReal β := by
  rw [softQuantileMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_softQuantileWeight hψ β τ hL)
    (ae_of_all ρ fun x ↦ (hψ.pos _).le)]
  have hcdf : ∫ x, softQuantileWeight ψ β τ L ρ x ∂ρ = β := by
    simpa only [softQuantileWeight_def, softQuantileCDF_def] using
      softQuantileCDF_softQuantile hψ hβ0 hβ1 hτ hL (ρ := ρ)
  rw [hcdf]

/-- Real-valued total mass identity `(softQuantileMeasure ψ β τ L ρ).real Set.univ = β`. -/
theorem softQuantileMeasure_real_univ {ψ : ℝ → ℝ} {L_ψ β τ : ℝ} (hψ : SoftSelector ψ L_ψ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hτ : 0 < τ) {L : E → ℝ} (hL : Measurable L)
    (ρ : Measure E) [IsProbabilityMeasure ρ] :
    (softQuantileMeasure ψ β τ L ρ).real Set.univ = β := by
  rw [Measure.real_def, softQuantileMeasure_univ hψ hβ0 hβ1 hτ hL, ENNReal.toReal_ofReal hβ0.le]

/-- Change-of-measure formula for Bochner integrals under `softQuantileMeasure`. -/
theorem integral_softQuantileMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : ℝ → ℝ} {L_ψ : ℝ} (hψ : SoftSelector ψ L_ψ) (β τ : ℝ) {L : E → ℝ} (hL : Measurable L)
    (ρ : Measure E) (f : E → F) :
    ∫ x, f x ∂(softQuantileMeasure ψ β τ L ρ) =
      ∫ x, softQuantileWeight ψ β τ L ρ x • f x ∂ρ := by
  rw [softQuantileMeasure_def, integral_withDensity_eq_integral_toReal_smul
    ((measurable_softQuantileWeight hψ β τ hL ρ).ennreal_ofReal)
    (ae_of_all ρ fun x ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all ρ fun x ↦ ?_)
  have hw : 0 ≤ softQuantileWeight ψ β τ L ρ x := by
    rw [softQuantileWeight_def]
    exact (hψ.pos _).le
  dsimp only
  rw [ENNReal.toReal_ofReal hw]

end MeasureProperties

section MomentAndABBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma integrable_exp_neg_mul {ψ : ℝ → ℝ} {L_ψ α : ℝ} (hψ : SoftSelector ψ L_ψ)
    (hα : 0 ≤ α) (β τ : ℝ) {L G : E → ℝ} (hG : Measurable G) {G_min : ℝ}
    (hG_min : ∀ x : E, G_min ≤ G x) {ρ : Measure E} [IsFiniteMeasure ρ] :
    Integrable (fun x : E ↦ Real.exp (-α * G x)) (softQuantileMeasure ψ β τ L ρ) := by
  have : IsFiniteMeasure (softQuantileMeasure ψ β τ L ρ) :=
    isFiniteMeasure_softQuantileMeasure hψ β τ L ρ
  refine (integrable_const (Real.exp (-α * G_min))).mono
    ((measurable_const.mul hG).exp.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (by nlinarith [hG_min x])

omit [NormedSpace ℝ E] in
private lemma integrable_norm_of_integrable_pow_four {μ : Measure E} [IsFiniteMeasure μ]
    (h_id : AEStronglyMeasurable (fun x : E ↦ x) μ)
    (h4 : Integrable (fun x : E ↦ ‖x‖ ^ 4) μ) :
    Integrable (fun x : E ↦ ‖x‖) μ := by
  refine ((h4.add (integrable_const (3 : ℝ))).const_mul (1 / 4 : ℝ)).mono
    h_id.norm (ae_of_all μ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg x)]
  change ‖x‖ ≤ ‖(1 / 4 : ℝ) * (‖x‖ ^ 4 + 3)‖
  rw [Real.norm_of_nonneg (by positivity)]
  have hpoly : 0 ≤ (‖x‖ - 1) ^ 2 * ((‖x‖ + 1) ^ 2 + 2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  linarith

omit [NormedSpace ℝ E] in
private lemma integrable_norm_sq_of_integrable_pow_four {μ : Measure E} [IsFiniteMeasure μ]
    (h_id : AEStronglyMeasurable (fun x : E ↦ x) μ)
    (h4 : Integrable (fun x : E ↦ ‖x‖ ^ 4) μ) :
    Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := by
  refine ((h4.add (integrable_const (1 : ℝ))).const_mul (1 / 2 : ℝ)).mono
    (h_id.norm.pow 2) (ae_of_all μ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change ‖x‖ ^ 2 ≤ ‖(1 / 2 : ℝ) * (‖x‖ ^ 4 + 1)‖
  rw [Real.norm_of_nonneg (by positivity)]
  nlinarith [sq_nonneg (‖x‖ ^ 2 - 1)]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma integral_J_le_integral_rho {ψ : ℝ → ℝ} {L_ψ : ℝ} (hψ : SoftSelector ψ L_ψ)
    (β τ : ℝ) {L : E → ℝ} (hL : Measurable L) {ρ : Measure E} {f : E → ℝ}
    (hf_nn : ∀ x : E, 0 ≤ f x) (hf_int : Integrable f ρ) :
    ∫ x : E, f x ∂(softQuantileMeasure ψ β τ L ρ) ≤ ∫ x : E, f x ∂ρ := by
  rw [integral_softQuantileMeasure hψ β τ hL]
  have hw_meas := measurable_softQuantileWeight hψ β τ hL ρ
  have hint_w : Integrable (fun x : E ↦ softQuantileWeight ψ β τ L ρ x • f x) ρ := by
    refine hf_int.mono ((hw_meas.aestronglyMeasurable).smul hf_int.aestronglyMeasurable)
      (ae_of_all ρ fun x ↦ ?_)
    have hw_nn : 0 ≤ softQuantileWeight ψ β τ L ρ x := by
      rw [softQuantileWeight_def]
      exact (hψ.pos _).le
    rw [smul_eq_mul, norm_mul, Real.norm_of_nonneg hw_nn, Real.norm_of_nonneg (hf_nn x),
      softQuantileWeight_def]
    exact mul_le_of_le_one_left (hf_nn x) (hψ.lt_one _).le
  refine integral_mono hint_w hf_int fun x ↦ ?_
  rw [smul_eq_mul, softQuantileWeight_def]
  exact mul_le_of_le_one_left (hf_nn x) (hψ.lt_one _).le

omit [NormedSpace ℝ E] in
private lemma integral_norm_J_le_holder4 {ψ : ℝ → ℝ} {L_ψ β τ : ℝ} (hψ : SoftSelector ψ L_ψ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hτ : 0 < τ) {L : E → ℝ} (hL : Measurable L)
    {ρ : Measure E} [IsProbabilityMeasure ρ]
    (h_id : AEStronglyMeasurable (fun x : E ↦ x) ρ)
    (hρ4 : Integrable (fun x : E ↦ ‖x‖ ^ 4) ρ) :
    (∫ x : E, ‖x‖ ∂(softQuantileMeasure ψ β τ L ρ)) ^ 4 ≤
      β ^ 3 * ∫ x : E, ‖x‖ ^ 4 ∂ρ := by
  set J := softQuantileMeasure ψ β τ L ρ
  have : IsFiniteMeasure J := isFiniteMeasure_softQuantileMeasure hψ β τ L ρ
  have hJ_le : J ≤ ρ := softQuantileMeasure_le hψ β τ L ρ
  have hJ4 : Integrable (fun x : E ↦ ‖x‖ ^ 4) J := hρ4.mono_measure hJ_le
  have h_idJ : AEStronglyMeasurable (fun x : E ↦ x) J := h_id.mono_measure hJ_le
  have hJ1 : Integrable (fun x : E ↦ ‖x‖) J := integrable_norm_of_integrable_pow_four h_idJ hJ4
  have hI4_J_le_rho : ∫ x : E, ‖x‖ ^ 4 ∂J ≤ ∫ x : E, ‖x‖ ^ 4 ∂ρ :=
    integral_J_le_integral_rho hψ β τ hL (fun x ↦ by positivity) hρ4
  set I4 : ℝ := ∫ x : E, ‖x‖ ^ 4 ∂J
  have hI4_nn : 0 ≤ I4 := integral_nonneg fun x ↦ by positivity
  rcases hI4_nn.eq_or_lt with hI4_zero | hI4_pos
  · have hae : ∀ᵐ x ∂J, ‖x‖ ^ 4 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all J fun x ↦ by positivity) hJ4).mp hI4_zero.symm
    have hae1 : (fun x : E ↦ ‖x‖) =ᵐ[J] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hae] with x hx
      by_contra hne
      have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hne)
      exact (pow_pos hpos 4).ne' hx
    have h1_zero : ∫ x : E, ‖x‖ ∂J = 0 := by simpa using integral_congr_ae hae1
    rw [h1_zero, zero_pow (by norm_num)]
    have _hρ4_nn : 0 ≤ ∫ x : E, ‖x‖ ^ 4 ∂ρ := integral_nonneg fun x ↦ by positivity
    positivity
  · set c : ℝ := Real.sqrt (Real.sqrt (I4 / β))
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos hI4_pos hβ0))
    have hc4 : c ^ 4 = I4 / β := by
      have hc2 : c ^ 2 = Real.sqrt (I4 / β) := Real.sq_sqrt (Real.sqrt_nonneg _)
      calc
        c ^ 4 = (c ^ 2) ^ 2 := by ring
        _ = (Real.sqrt (I4 / β)) ^ 2 := by rw [hc2]
        _ = I4 / β := Real.sq_sqrt (div_pos hI4_pos hβ0).le
    have hpt : ∀ x : E, ‖x‖ ≤ (4 * c ^ 3)⁻¹ * ‖x‖ ^ 4 + (3 / 4 : ℝ) * c := by
      intro x
      set u : ℝ := ‖x‖ / c
      have hpoly : 0 ≤ (u - 1) ^ 2 * ((u + 1) ^ 2 + 2) :=
        mul_nonneg (sq_nonneg _) (by positivity)
      have hu : 4 * u ≤ u ^ 4 + 3 := by linarith
      have hu' : 4 * (‖x‖ / c) ≤ (‖x‖ / c) ^ 4 + 3 := hu
      have hmul : 4 * c ^ 3 * ‖x‖ ≤ ‖x‖ ^ 4 + 3 * c ^ 4 := by
        have hpos4 : 0 < c ^ 4 := pow_pos hc_pos 4
        have h1 : c ^ 4 * (4 * (‖x‖ / c)) ≤ c ^ 4 * ((‖x‖ / c) ^ 4 + 3) :=
          mul_le_mul_of_nonneg_left hu' hpos4.le
        have hl : c ^ 4 * (4 * (‖x‖ / c)) = 4 * c ^ 3 * ‖x‖ := by
          field_simp [hc_pos.ne']
        have hr : c ^ 4 * ((‖x‖ / c) ^ 4 + 3) = ‖x‖ ^ 4 + 3 * c ^ 4 := by
          field_simp [hc_pos.ne']
        linarith
      have hden : 0 < 4 * c ^ 3 := by positivity
      calc
        ‖x‖ = (4 * c ^ 3)⁻¹ * (4 * c ^ 3 * ‖x‖) := by field_simp [hc_pos.ne']
        _ ≤ (4 * c ^ 3)⁻¹ * (‖x‖ ^ 4 + 3 * c ^ 4) :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hden.le)
        _ = (4 * c ^ 3)⁻¹ * ‖x‖ ^ 4 + (3 / 4 : ℝ) * c := by
          field_simp [hc_pos.ne']
    have hint_J : ∫ x : E, ‖x‖ ∂J ≤ c * β := by
      have hrhs_int : Integrable (fun x : E ↦ (4 * c ^ 3)⁻¹ * ‖x‖ ^ 4 + (3 / 4 : ℝ) * c) J :=
        (hJ4.const_mul _).add (integrable_const _)
      have hmono := integral_mono hJ1 hrhs_int hpt
      rw [integral_add (hJ4.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, smul_eq_mul,
        Measure.real_def, softQuantileMeasure_univ hψ hβ0 hβ1 hτ hL,
        ENNReal.toReal_ofReal hβ0.le] at hmono
      have hI4_eq : I4 = β * c ^ 4 := by
        rw [hc4]
        field_simp [hβ0.ne']
      have heq : (4 * c ^ 3)⁻¹ * I4 + β * ((3 / 4 : ℝ) * c) = c * β := by
        rw [hI4_eq]
        field_simp [hc_pos.ne']
        ring
      exact hmono.trans_eq heq
    have hpow4 : (∫ x : E, ‖x‖ ∂J) ^ 4 ≤ (c * β) ^ 4 :=
      pow_le_pow_left₀ (integral_nonneg fun x ↦ norm_nonneg x) hint_J 4
    have hcb : (c * β) ^ 4 = β ^ 3 * I4 := by
      calc
        (c * β) ^ 4 = c ^ 4 * β ^ 4 := by ring
        _ = (I4 / β) * β ^ 4 := by rw [hc4]
        _ = β ^ 3 * I4 := by field_simp [hβ0.ne']
    rw [hcb] at hpow4
    exact hpow4.trans (mul_le_mul_of_nonneg_left hI4_J_le_rho (pow_nonneg hβ0.le 3))

omit [NormedSpace ℝ E] in
private lemma integral_norm_J_le_cs {ψ : ℝ → ℝ} {L_ψ β τ : ℝ} (hψ : SoftSelector ψ L_ψ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hτ : 0 < τ) {L : E → ℝ} (hL : Measurable L)
    {ρ : Measure E} [IsProbabilityMeasure ρ]
    (h_id : AEStronglyMeasurable (fun x : E ↦ x) ρ)
    (hρ4 : Integrable (fun x : E ↦ ‖x‖ ^ 4) ρ) :
    ∫ x : E, ‖x‖ ∂(softQuantileMeasure ψ β τ L ρ) ≤
      Real.sqrt β * Real.sqrt (Real.sqrt (∫ x : E, ‖x‖ ^ 4 ∂ρ)) := by
  set J := softQuantileMeasure ψ β τ L ρ
  have : IsFiniteMeasure J := isFiniteMeasure_softQuantileMeasure hψ β τ L ρ
  have hJ_le : J ≤ ρ := softQuantileMeasure_le hψ β τ L ρ
  have hJ4 : Integrable (fun x : E ↦ ‖x‖ ^ 4) J := hρ4.mono_measure hJ_le
  have h_idJ : AEStronglyMeasurable (fun x : E ↦ x) J := h_id.mono_measure hJ_le
  have hJ1 : Integrable (fun x : E ↦ ‖x‖) J := integrable_norm_of_integrable_pow_four h_idJ hJ4
  have hJ2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) J :=
    integrable_norm_sq_of_integrable_pow_four h_idJ hJ4
  have hρ2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) ρ :=
    integrable_norm_sq_of_integrable_pow_four h_id hρ4
  have hI2_J_le_rho : ∫ x : E, ‖x‖ ^ 2 ∂J ≤ ∫ x : E, ‖x‖ ^ 2 ∂ρ :=
    integral_J_le_integral_rho hψ β τ hL (fun x ↦ by positivity) hρ2
  set I2 : ℝ := ∫ x : E, ‖x‖ ^ 2 ∂J
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun x ↦ by positivity
  have hcs_J : ∫ x : E, ‖x‖ ∂J ≤ Real.sqrt β * Real.sqrt I2 := by
    rcases hI2_nn.eq_or_lt with hI2_zero | hI2_pos
    · have hae : ∀ᵐ x ∂J, ‖x‖ ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all J fun x ↦ by positivity) hJ2).mp hI2_zero.symm
      have hae1 : (fun x : E ↦ ‖x‖) =ᵐ[J] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hae] with x hx
        nlinarith [norm_nonneg x]
      have h1_zero : ∫ x : E, ‖x‖ ∂J = 0 := by simpa using integral_congr_ae hae1
      rw [h1_zero]
      positivity
    · set c : ℝ := Real.sqrt (I2 / β)
      have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hI2_pos hβ0)
      have hc2 : c ^ 2 = I2 / β := Real.sq_sqrt (div_pos hI2_pos hβ0).le
      have hpt : ∀ x : E, ‖x‖ ≤ (2 * c)⁻¹ * ‖x‖ ^ 2 + (1 / 2 : ℝ) * c := by
        intro x
        have hsq : 0 ≤ (‖x‖ / c - 1) ^ 2 := sq_nonneg _
        have hu : 2 * (‖x‖ / c) ≤ (‖x‖ / c) ^ 2 + 1 := by linarith
        have hmul : 2 * c * ‖x‖ ≤ ‖x‖ ^ 2 + c ^ 2 := by
          have hpos2 : 0 < c ^ 2 := sq_pos_of_pos hc_pos
          have h1 : c ^ 2 * (2 * (‖x‖ / c)) ≤ c ^ 2 * ((‖x‖ / c) ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left hu hpos2.le
          have hl : c ^ 2 * (2 * (‖x‖ / c)) = 2 * c * ‖x‖ := by
            field_simp [hc_pos.ne']
          have hr : c ^ 2 * ((‖x‖ / c) ^ 2 + 1) = ‖x‖ ^ 2 + c ^ 2 := by
            field_simp [hc_pos.ne']
          linarith
        calc
          ‖x‖ = (2 * c)⁻¹ * (2 * c * ‖x‖) := by field_simp [hc_pos.ne']
          _ ≤ (2 * c)⁻¹ * (‖x‖ ^ 2 + c ^ 2) :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (by positivity))
          _ = (2 * c)⁻¹ * ‖x‖ ^ 2 + (1 / 2 : ℝ) * c := by
            field_simp [hc_pos.ne']
      have hrhs_int : Integrable (fun x : E ↦ (2 * c)⁻¹ * ‖x‖ ^ 2 + (1 / 2 : ℝ) * c) J :=
        (hJ2.const_mul _).add (integrable_const _)
      have hmono := integral_mono hJ1 hrhs_int hpt
      rw [integral_add (hJ2.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, smul_eq_mul,
        Measure.real_def, softQuantileMeasure_univ hψ hβ0 hβ1 hτ hL,
        ENNReal.toReal_ofReal hβ0.le] at hmono
      have hI2_eq : I2 = β * c ^ 2 := by
        rw [hc2]
        field_simp [hβ0.ne']
      have heq : (2 * c)⁻¹ * I2 + β * ((1 / 2 : ℝ) * c) = Real.sqrt β * Real.sqrt I2 := by
        rw [hI2_eq, ← Real.sqrt_mul hβ0.le]
        have hprod : β * (β * c ^ 2) = (β * c) ^ 2 := by ring
        rw [hprod, Real.sqrt_sq (mul_pos hβ0 hc_pos).le]
        field_simp [hc_pos.ne']
        ring
      exact hmono.trans_eq heq
  set I4_rho : ℝ := ∫ x : E, ‖x‖ ^ 4 ∂ρ
  have hI4_nn : 0 ≤ I4_rho := integral_nonneg fun x ↦ by positivity
  have hcs_rho : ∫ x : E, ‖x‖ ^ 2 ∂ρ ≤ Real.sqrt I4_rho := by
    rcases hI4_nn.eq_or_lt with hI4_zero | hI4_pos
    · have hae : ∀ᵐ x ∂ρ, ‖x‖ ^ 4 = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all ρ fun x ↦ by positivity) hρ4).mp
          hI4_zero.symm
      have hae2 : (fun x : E ↦ ‖x‖ ^ 2) =ᵐ[ρ] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hae] with x hx
        nlinarith [sq_nonneg (‖x‖ ^ 2)]
      have h2_zero : ∫ x : E, ‖x‖ ^ 2 ∂ρ = 0 := by simpa using integral_congr_ae hae2
      rw [h2_zero]
      exact Real.sqrt_nonneg _
    · set d : ℝ := Real.sqrt I4_rho
      have hd_pos : 0 < d := Real.sqrt_pos.mpr hI4_pos
      have hd2 : d ^ 2 = I4_rho := Real.sq_sqrt hI4_nn
      have hpt : ∀ x : E, ‖x‖ ^ 2 ≤ (2 * d)⁻¹ * ‖x‖ ^ 4 + (1 / 2 : ℝ) * d := by
        intro x
        have hsq : 0 ≤ (‖x‖ ^ 2 / d - 1) ^ 2 := sq_nonneg _
        have hu : 2 * (‖x‖ ^ 2 / d) ≤ (‖x‖ ^ 2 / d) ^ 2 + 1 := by linarith
        have hmul : 2 * d * ‖x‖ ^ 2 ≤ ‖x‖ ^ 4 + d ^ 2 := by
          have hpos2 : 0 < d ^ 2 := sq_pos_of_pos hd_pos
          have h1 : d ^ 2 * (2 * (‖x‖ ^ 2 / d)) ≤ d ^ 2 * ((‖x‖ ^ 2 / d) ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left hu hpos2.le
          have hl : d ^ 2 * (2 * (‖x‖ ^ 2 / d)) = 2 * d * ‖x‖ ^ 2 := by
            field_simp [hd_pos.ne']
          have hr : d ^ 2 * ((‖x‖ ^ 2 / d) ^ 2 + 1) = ‖x‖ ^ 4 + d ^ 2 := by
            field_simp [hd_pos.ne']
          linarith
        calc
          ‖x‖ ^ 2 = (2 * d)⁻¹ * (2 * d * ‖x‖ ^ 2) := by field_simp [hd_pos.ne']
          _ ≤ (2 * d)⁻¹ * (‖x‖ ^ 4 + d ^ 2) :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (by positivity))
          _ = (2 * d)⁻¹ * ‖x‖ ^ 4 + (1 / 2 : ℝ) * d := by
            field_simp [hd_pos.ne']
      have hrhs_int : Integrable (fun x : E ↦ (2 * d)⁻¹ * ‖x‖ ^ 4 + (1 / 2 : ℝ) * d) ρ :=
        (hρ4.const_mul _).add (integrable_const _)
      have hmono := integral_mono hρ2 hrhs_int hpt
      rw [integral_add (hρ4.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, smul_eq_mul, Measure.real_def, measure_univ,
        ENNReal.toReal_one, one_mul] at hmono
      have heq : (2 * d)⁻¹ * I4_rho + (1 / 2 : ℝ) * d = d := by
        rw [← hd2]
        field_simp [hd_pos.ne']
        ring
      exact hmono.trans_eq heq
  have hsqrt_I2 : Real.sqrt I2 ≤ Real.sqrt (Real.sqrt I4_rho) :=
    Real.sqrt_le_sqrt (hI2_J_le_rho.trans hcs_rho)
  exact hcs_J.trans (mul_le_mul_of_nonneg_left hsqrt_I2 (Real.sqrt_nonneg β))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Uniform lower bound on the Gibbs denominator: $B(\rho) \ge \beta e^{-\alpha G_{\max}}$. -/
theorem softConsensusDenom_ge {ψ : ℝ → ℝ} {L_ψ α β τ G_min G_max : ℝ}
    (hψ : SoftSelector ψ L_ψ) (hα : 0 ≤ α) (hβ0 : 0 < β) (hβ1 : β < 1) (hτ : 0 < τ)
    {L G : E → ℝ} (hL : Measurable L) (hG : Measurable G)
    (hG_bounds : ∀ x : E, G_min ≤ G x ∧ G x ≤ G_max)
    (ρ : Measure E) [IsProbabilityMeasure ρ] :
    β * Real.exp (-α * G_max) ≤ softConsensusDenom ψ α β τ L G ρ := by
  set J := softQuantileMeasure ψ β τ L ρ
  have : IsFiniteMeasure J := isFiniteMeasure_softQuantileMeasure hψ β τ L ρ
  have hint_exp : Integrable (fun x : E ↦ Real.exp (-α * G x)) J :=
    integrable_exp_neg_mul hψ hα β τ hG (fun x ↦ (hG_bounds x).1)
  have hmono : ∫ _ : E, Real.exp (-α * G_max) ∂J ≤ ∫ x : E, Real.exp (-α * G x) ∂J := by
    refine integral_mono (integrable_const _) hint_exp fun x ↦ ?_
    exact Real.exp_le_exp.mpr (by nlinarith [(hG_bounds x).2])
  rw [integral_const, smul_eq_mul, Measure.real_def,
    softQuantileMeasure_univ hψ hβ0 hβ1 hτ hL, ENNReal.toReal_ofReal hβ0.le] at hmono
  exact hmono.trans_eq (softConsensusDenom_def ψ α β τ L G ρ).symm

/-- Moment-based upper bound on the Gibbs numerator:
$\|A(\rho)\| \le \beta^{1/2} e^{-\alpha G_{\min}} R_4^{1/4}$ whenever
$\int \|x\|^4 d\rho \le R_4$. -/
theorem norm_softConsensusNumer_le [OpensMeasurableSpace E] [SecondCountableTopology E]
    {ψ : ℝ → ℝ} {L_ψ α β τ G_min R_4 : ℝ} (hψ : SoftSelector ψ L_ψ)
    (hα : 0 ≤ α) (hβ0 : 0 < β) (hβ1 : β < 1) (hτ : 0 < τ) {L G : E → ℝ}
    (hL : Measurable L) (hG : Measurable G) (hG_min : ∀ x : E, G_min ≤ G x)
    (hR : 0 ≤ R_4) {ρ : Measure E} [IsProbabilityMeasure ρ]
    (hρ4_int : Integrable (fun x : E ↦ ‖x‖ ^ 4) ρ)
    (hρ4_le : ∫ x : E, ‖x‖ ^ 4 ∂ρ ≤ R_4) :
    ‖softConsensusNumer ψ α β τ L G ρ‖ ≤
      β ^ (1 / 2 : ℝ) * Real.exp (-α * G_min) * R_4 ^ (1 / 4 : ℝ) := by
  set J := softQuantileMeasure ψ β τ L ρ
  have : IsFiniteMeasure J := isFiniteMeasure_softQuantileMeasure hψ β τ L ρ
  have h_id : AEStronglyMeasurable (fun x : E ↦ x) ρ :=
    continuous_id.stronglyMeasurable.aestronglyMeasurable
  have h_idJ : AEStronglyMeasurable (fun x : E ↦ x) J :=
    continuous_id.stronglyMeasurable.aestronglyMeasurable
  have hJ1 : Integrable (fun x : E ↦ ‖x‖) J :=
    integrable_norm_of_integrable_pow_four h_idJ
      (hρ4_int.mono_measure (softQuantileMeasure_le hψ β τ L ρ))
  have hnum_int : Integrable (fun x : E ↦ Real.exp (-α * G x) • x) J := by
    refine (hJ1.const_mul (Real.exp (-α * G_min))).mono
      (((measurable_const.mul hG).exp.aestronglyMeasurable).smul h_idJ)
      (ae_of_all J fun x ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg x))]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hG_min x])) (norm_nonneg x)
  have hnorm_le : ‖softConsensusNumer ψ α β τ L G ρ‖ ≤
      Real.exp (-α * G_min) * ∫ x : E, ‖x‖ ∂J := by
    rw [softConsensusNumer_def]
    calc
      ‖∫ x : E, Real.exp (-α * G x) • x ∂J‖
          ≤ ∫ x : E, ‖Real.exp (-α * G x) • x‖ ∂J := norm_integral_le_integral_norm _
      _ ≤ ∫ x : E, Real.exp (-α * G_min) * ‖x‖ ∂J := by
            refine integral_mono hnum_int.norm (hJ1.const_mul _) fun x ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
            exact mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr (by nlinarith [hG_min x])) (norm_nonneg x)
      _ = Real.exp (-α * G_min) * ∫ x : E, ‖x‖ ∂J := integral_const_mul _ _
  have hcs := integral_norm_J_le_cs hψ hβ0 hβ1 hτ hL h_id hρ4_int
  have hsqrt_le : Real.sqrt (Real.sqrt (∫ x : E, ‖x‖ ^ 4 ∂ρ)) ≤ Real.sqrt (Real.sqrt R_4) :=
    Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hρ4_le)
  have hsqrt_β : Real.sqrt β = β ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow β
  have hsqrt4_R : Real.sqrt (Real.sqrt R_4) = R_4 ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hR]
    norm_num
  calc
    ‖softConsensusNumer ψ α β τ L G ρ‖
        ≤ Real.exp (-α * G_min) * (Real.sqrt β * Real.sqrt (Real.sqrt (∫ x : E, ‖x‖ ^ 4 ∂ρ))) :=
          hnorm_le.trans (mul_le_mul_of_nonneg_left hcs (Real.exp_pos _).le)
    _ ≤ Real.exp (-α * G_min) * (Real.sqrt β * Real.sqrt (Real.sqrt R_4)) := by
          gcongr
    _ = β ^ (1 / 2 : ℝ) * Real.exp (-α * G_min) * R_4 ^ (1 / 4 : ℝ) := by
          rw [hsqrt_β, hsqrt4_R]
          ring

/-- Moment-based upper bound on the soft consensus centroid:
$\|m(\rho)\| \le b_G^{-1} \beta^{1/2} e^{-\alpha G_{\min}} R_4^{1/4}$ where
$b_G = \beta e^{-\alpha G_{\max}}$. -/
theorem norm_softConsensusPoint_le_of_fourthMoment_le [OpensMeasurableSpace E]
    [SecondCountableTopology E] {ψ : ℝ → ℝ} {L_ψ α β τ G_min G_max R_4 : ℝ}
    (hψ : SoftSelector ψ L_ψ) (hα : 0 ≤ α) (hβ0 : 0 < β) (hβ1 : β < 1) (hτ : 0 < τ)
    {L G : E → ℝ} (hL : Measurable L) (hG : Measurable G)
    (hG_bounds : ∀ x : E, G_min ≤ G x ∧ G x ≤ G_max) (hR : 0 ≤ R_4)
    {ρ : Measure E} [IsProbabilityMeasure ρ]
    (hρ4_int : Integrable (fun x : E ↦ ‖x‖ ^ 4) ρ)
    (hρ4_le : ∫ x : E, ‖x‖ ^ 4 ∂ρ ≤ R_4) :
    ‖softConsensusPoint ψ α β τ L G ρ‖ ≤
      (β * Real.exp (-α * G_max))⁻¹ *
        (β ^ (1 / 2 : ℝ) * Real.exp (-α * G_min) * R_4 ^ (1 / 4 : ℝ)) := by
  have hbG_pos : 0 < β * Real.exp (-α * G_max) := mul_pos hβ0 (Real.exp_pos _)
  have hB : β * Real.exp (-α * G_max) ≤ softConsensusDenom ψ α β τ L G ρ :=
    softConsensusDenom_ge hψ hα hβ0 hβ1 hτ hL hG hG_bounds ρ
  have hA := norm_softConsensusNumer_le hψ hα hβ0 hβ1 hτ hL hG (fun x ↦ (hG_bounds x).1)
    hR hρ4_int hρ4_le
  rw [softConsensusPoint_def, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (hbG_pos.trans_le hB)]
  have hinv_le : (softConsensusDenom ψ α β τ L G ρ)⁻¹ ≤ (β * Real.exp (-α * G_max))⁻¹ :=
    inv_anti₀ hbG_pos hB
  exact mul_le_mul hinv_le hA (norm_nonneg _) (inv_nonneg.mpr hbG_pos.le)

/-- **Fourth-moment stability of the soft consensus point**:
$\|m(\rho)\|^4 \le C_m^4 \int_E \|x\|^4\,\rho(\mathrm{d}x)$ where
$C_m = \beta^{-1/4} e^{\alpha(G_{\max} - G_{\min})}$. -/
theorem norm_softConsensusPoint_pow_four_le_integral [OpensMeasurableSpace E]
    [SecondCountableTopology E] {ψ : ℝ → ℝ} {L_ψ α β τ G_min G_max : ℝ}
    (hψ : SoftSelector ψ L_ψ) (hα : 0 ≤ α) (hβ0 : 0 < β) (hβ1 : β < 1) (hτ : 0 < τ)
    {L G : E → ℝ} (hL : Measurable L) (hG : Measurable G)
    (hG_bounds : ∀ x : E, G_min ≤ G x ∧ G x ≤ G_max)
    {ρ : Measure E} [IsProbabilityMeasure ρ]
    (hρ4 : Integrable (fun x : E ↦ ‖x‖ ^ 4) ρ) :
    ‖softConsensusPoint ψ α β τ L G ρ‖ ^ 4 ≤
      (β ^ (-(1 / 4 : ℝ)) * Real.exp (α * (G_max - G_min))) ^ 4 * ∫ x : E, ‖x‖ ^ 4 ∂ρ := by
  set J := softQuantileMeasure ψ β τ L ρ
  have : IsFiniteMeasure J := isFiniteMeasure_softQuantileMeasure hψ β τ L ρ
  have h_id : AEStronglyMeasurable (fun x : E ↦ x) ρ :=
    continuous_id.stronglyMeasurable.aestronglyMeasurable
  have h_idJ : AEStronglyMeasurable (fun x : E ↦ x) J :=
    continuous_id.stronglyMeasurable.aestronglyMeasurable
  have hJ1 : Integrable (fun x : E ↦ ‖x‖) J :=
    integrable_norm_of_integrable_pow_four h_idJ
      (hρ4.mono_measure (softQuantileMeasure_le hψ β τ L ρ))
  have hnum_int : Integrable (fun x : E ↦ Real.exp (-α * G x) • x) J := by
    refine (hJ1.const_mul (Real.exp (-α * G_min))).mono
      (((measurable_const.mul hG).exp.aestronglyMeasurable).smul h_idJ)
      (ae_of_all J fun x ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg x))]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith [(hG_bounds x).1])) (norm_nonneg x)
  have hB : β * Real.exp (-α * G_max) ≤ softConsensusDenom ψ α β τ L G ρ :=
    softConsensusDenom_ge hψ hα hβ0 hβ1 hτ hL hG hG_bounds ρ
  have hbG_pos : 0 < β * Real.exp (-α * G_max) := mul_pos hβ0 (Real.exp_pos _)
  have hA : ‖softConsensusNumer ψ α β τ L G ρ‖ ≤ Real.exp (-α * G_min) * ∫ x : E, ‖x‖ ∂J := by
    rw [softConsensusNumer_def]
    calc
      ‖∫ x : E, Real.exp (-α * G x) • x ∂J‖
          ≤ ∫ x : E, ‖Real.exp (-α * G x) • x‖ ∂J := norm_integral_le_integral_norm _
      _ ≤ ∫ x : E, Real.exp (-α * G_min) * ‖x‖ ∂J := by
            refine integral_mono hnum_int.norm (hJ1.const_mul _) fun x ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
            exact mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr (by nlinarith [(hG_bounds x).1])) (norm_nonneg x)
      _ = Real.exp (-α * G_min) * ∫ x : E, ‖x‖ ∂J := integral_const_mul _ _
  have hm_le : ‖softConsensusPoint ψ α β τ L G ρ‖ ≤
      (β * Real.exp (-α * G_max))⁻¹ * (Real.exp (-α * G_min) * ∫ x : E, ‖x‖ ∂J) := by
    rw [softConsensusPoint_def, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (hbG_pos.trans_le hB)]
    exact mul_le_mul (inv_anti₀ hbG_pos hB) hA (norm_nonneg _) (inv_nonneg.mpr hbG_pos.le)
  have hpow4 : ‖softConsensusPoint ψ α β τ L G ρ‖ ^ 4 ≤
      ((β * Real.exp (-α * G_max))⁻¹ * Real.exp (-α * G_min)) ^ 4 * (∫ x : E, ‖x‖ ∂J) ^ 4 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hm_le 4
    refine h1.trans_eq ?_
    ring
  have hholder := integral_norm_J_le_holder4 hψ hβ0 hβ1 hτ hL h_id hρ4
  have hcoeff_nn : 0 ≤ ((β * Real.exp (-α * G_max))⁻¹ * Real.exp (-α * G_min)) ^ 4 := by positivity
  have h2 := hpow4.trans (mul_le_mul_of_nonneg_left hholder hcoeff_nn)
  have hpow_beta : (β ^ (-(1 / 4 : ℝ))) ^ 4 = β⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ0.le]
    norm_num [Real.rpow_neg_one]
  have hexp_eq : Real.exp (α * (G_max - G_min)) =
      (Real.exp (-α * G_max))⁻¹ * Real.exp (-α * G_min) := by
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  have hcoeff_eq :
      ((β * Real.exp (-α * G_max))⁻¹ * Real.exp (-α * G_min)) ^ 4 * β ^ 3 =
        (β ^ (-(1 / 4 : ℝ)) * Real.exp (α * (G_max - G_min))) ^ 4 := by
    rw [mul_inv, mul_pow, mul_pow, mul_pow, hpow_beta, hexp_eq, mul_pow]
    field_simp [hβ0.ne']
  refine h2.trans_eq ?_
  calc
    ((β * Real.exp (-α * G_max))⁻¹ * Real.exp (-α * G_min)) ^ 4 * (β ^ 3 * ∫ x : E, ‖x‖ ^ 4 ∂ρ)
        = (((β * Real.exp (-α * G_max))⁻¹ * Real.exp (-α * G_min)) ^ 4 * β ^ 3) *
            ∫ x : E, ‖x‖ ^ 4 ∂ρ := by ring
    _ = (β ^ (-(1 / 4 : ℝ)) * Real.exp (α * (G_max - G_min))) ^ 4 * ∫ x : E, ‖x‖ ^ 4 ∂ρ := by
          rw [hcoeff_eq]

end MomentAndABBounds

/-! ### Empirical Ensemble Regularity and Linear Growth -/

section EmpiricalRegularity

/-- Explicit local Lipschitz constant $L_{m,R,N}$ for the empirical soft-quantile consensus point
on the Hilbert-norm ball $\{\mathbf{x} : (\sum_i \|x_i\|^2)^{1/2} \le R\}$. -/
@[expose] noncomputable def softConsensusEmpLipConst (ψ : ℝ → ℝ) (L_ψ α β τ L_min L_max L_L
    G_min G_max L_G R : ℝ) (N : ℕ) : ℝ :=
  let κ : ℝ := softQuantileSlope ψ β τ L_min L_max / τ
  let C_QN : ℝ := L_ψ * L_L / (κ * τ * Real.sqrt N)
  let C_a1 : ℝ := α * Real.exp (-α * G_min) * L_G + Real.exp (-α * G_min) * (L_ψ * L_L / τ)
  let C_a2 : ℝ := Real.exp (-α * G_min) * (L_ψ * C_QN / τ)
  let L_BN : ℝ := C_a1 / Real.sqrt N + C_a2
  let L_ARN : ℝ := Real.exp (-α * G_min) / Real.sqrt N + R * L_BN
  let b_G : ℝ := β * Real.exp (-α * G_max)
  b_G⁻¹ * L_ARN + Real.exp (-α * G_min) * R / Real.sqrt N * b_G⁻¹ ^ 2 * L_BN

/-- Definitional unfolding of `ConsensusBased.softConsensusEmpLipConst`. -/
theorem softConsensusEmpLipConst_def (ψ : ℝ → ℝ) (L_ψ α β τ L_min L_max L_L
    G_min G_max L_G R : ℝ) (N : ℕ) :
    softConsensusEmpLipConst ψ L_ψ α β τ L_min L_max L_L G_min G_max L_G R N =
      let κ : ℝ := softQuantileSlope ψ β τ L_min L_max / τ
      let C_QN : ℝ := L_ψ * L_L / (κ * τ * Real.sqrt N)
      let C_a1 : ℝ := α * Real.exp (-α * G_min) * L_G + Real.exp (-α * G_min) * (L_ψ * L_L / τ)
      let C_a2 : ℝ := Real.exp (-α * G_min) * (L_ψ * C_QN / τ)
      let L_BN : ℝ := C_a1 / Real.sqrt N + C_a2
      let L_ARN : ℝ := Real.exp (-α * G_min) / Real.sqrt N + R * L_BN
      let b_G : ℝ := β * Real.exp (-α * G_max)
      b_G⁻¹ * L_ARN + Real.exp (-α * G_min) * R / Real.sqrt N * b_G⁻¹ ^ 2 * L_BN := rfl

/-- Strict positivity of `softConsensusEmpLipConst` under standard parameter conditions. -/
theorem softConsensusEmpLipConst_pos {ψ : ℝ → ℝ} {L_ψ α β τ L_min L_max L_L G_min G_max L_G R : ℝ}
    (hψ : SoftSelector ψ L_ψ) (hα : 0 ≤ α) (hβ0 : 0 < β) (hτ : 0 < τ)
    (hL_minmax : L_min ≤ L_max) (hL_L : 0 ≤ L_L) (hL_G : 0 ≤ L_G) (hR : 0 ≤ R)
    {N : ℕ} [NeZero N] :
    0 < softConsensusEmpLipConst ψ L_ψ α β τ L_min L_max L_L G_min G_max L_G R N := by
  rw [softConsensusEmpLipConst_def]
  have hκ : 0 < softQuantileSlope ψ β τ L_min L_max / τ :=
    div_pos (softQuantileSlope_pos hψ hτ hL_minmax) hτ
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  have hL_ψ : 0 < L_ψ := hψ.L_pos
  have hbG : 0 < β * Real.exp (-α * G_max) := mul_pos hβ0 (Real.exp_pos _)
  have _hC_QN : 0 ≤ L_ψ * L_L / (softQuantileSlope ψ β τ L_min L_max / τ * τ * Real.sqrt N) :=
    by positivity
  have hL_BN : 0 ≤ (α * Real.exp (-α * G_min) * L_G + Real.exp (-α * G_min) * (L_ψ * L_L / τ)) /
      Real.sqrt N + Real.exp (-α * G_min) *
        (L_ψ * (L_ψ * L_L / (softQuantileSlope ψ β τ L_min L_max / τ * τ * Real.sqrt N)) / τ) := by
    positivity
  have hterm1 : 0 < (β * Real.exp (-α * G_max))⁻¹ *
      (Real.exp (-α * G_min) / Real.sqrt N + R * ((α * Real.exp (-α * G_min) * L_G +
        Real.exp (-α * G_min) * (L_ψ * L_L / τ)) / Real.sqrt N + Real.exp (-α * G_min) *
          (L_ψ * (L_ψ * L_L / (softQuantileSlope ψ β τ L_min L_max / τ * τ * Real.sqrt N)) / τ))) :=
    mul_pos (inv_pos.mpr hbG) (add_pos_of_pos_of_nonneg (div_pos (Real.exp_pos _) hN)
      (mul_nonneg hR hL_BN))
  have hterm2 : 0 ≤ Real.exp (-α * G_min) * R / Real.sqrt N *
      (β * Real.exp (-α * G_max))⁻¹ ^ 2 * ((α * Real.exp (-α * G_min) * L_G +
        Real.exp (-α * G_min) * (L_ψ * L_L / τ)) / Real.sqrt N + Real.exp (-α * G_min) *
          (L_ψ * (L_ψ * L_L / (softQuantileSlope ψ β τ L_min L_max / τ * τ * Real.sqrt N)) / τ)) :=
    mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le hR) hN.le)
      (sq_nonneg _)) hL_BN
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [SecondCountableTopology E]

omit [NormedSpace ℝ E] in
private lemma integrable_pow_four_empiricalMeasureOfFintype {N : ℕ} [NeZero N] (x : Fin N → E) :
    Integrable (fun z : E ↦ ‖z‖ ^ 4)
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) := by
  let μ := (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E)
  let M : ℝ := ∑ i : Fin N, ‖x i‖ ^ 4
  have hae : ∀ᵐ z ∂μ, z ∈ Set.range x := by
    have hzero : μ (Set.range x)ᶜ = 0 := by
      have hmeas : MeasurableSet (Set.range x) := (Set.finite_range x).measurableSet
      rw [show μ = ∑ i : Fin N, (((Fintype.card (Fin N) : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (x i))
          from TauCeti.Probability.empiricalMeasureOfFintype_toMeasure x]
      simp [Measure.dirac_apply' _ hmeas.compl]
    exact ae_iff.mpr hzero
  refine (integrable_const M).mono ((continuous_norm.pow 4).measurable.aestronglyMeasurable) ?_
  filter_upwards [hae] with z hz
  rcases hz with ⟨i, rfl⟩
  rw [Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  exact Finset.single_le_sum (f := fun j ↦ ‖x j‖ ^ 4) (fun j _ ↦ by positivity) (Finset.mem_univ i)

/-- **Explicit local Lipschitz bound** for the empirical soft-quantile consensus centroid when
`y` lies in the `R`-ball:
$\|m(\mu_x^N) - m(\mu_y^N)\| \le L_{m,R,N} (\sum_i \|x_i - y_i\|^2)^{1/2}$. -/
theorem norm_softConsensusPoint_empirical_sub_le_explicit [CompleteSpace E]
    {ψ : ℝ → ℝ} {L_ψ α β τ L_min L_max L_L G_min G_max L_G R : ℝ}
    (hψ : SoftSelector ψ L_ψ) (hα : 0 ≤ α) (hβ0 : 0 < β) (hβ1 : β < 1) (hτ : 0 < τ)
    {L G : E → ℝ} (hL : Measurable L) (hL_bounds : ∀ z : E, L_min ≤ L z ∧ L z ≤ L_max)
    (hL_lip : ∀ z₁ z₂ : E, |L z₁ - L z₂| ≤ L_L * ‖z₁ - z₂‖) (hL_L_nn : 0 ≤ L_L)
    (hG : Measurable G) (hG_bounds : ∀ z : E, G_min ≤ G z ∧ G z ≤ G_max)
    (hG_lip : ∀ z₁ z₂ : E, |G z₁ - G z₂| ≤ L_G * ‖z₁ - z₂‖) (hL_G_nn : 0 ≤ L_G)
    {N : ℕ} [NeZero N] (hR : 0 ≤ R) {x y : Fin N → E}
    (hyR : Real.sqrt (∑ i : Fin N, ‖y i‖ ^ 2) ≤ R) :
    ‖softConsensusPoint ψ α β τ L G
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) -
      softConsensusPoint ψ α β τ L G
        (TauCeti.Probability.empiricalMeasureOfFintype y : Measure E)‖ ≤
      softConsensusEmpLipConst ψ L_ψ α β τ L_min L_max L_L G_min G_max L_G R N *
        Real.sqrt (∑ i : Fin N, ‖x i - y i‖ ^ 2) := by
  have : Nonempty (Fin N) := ⟨⟨0, NeZero.pos N⟩⟩
  set μx := (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E)
  set μy := (TauCeti.Probability.empiricalMeasureOfFintype y : Measure E)
  set qx := softQuantile ψ β τ L μx
  set qy := softQuantile ψ β τ L μy
  set dN : ℝ := Real.sqrt (∑ i : Fin N, ‖x i - y i‖ ^ 2)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hsqN : (N : ℝ) = Real.sqrt N * Real.sqrt N := (Real.mul_self_sqrt hN_pos.le).symm
  set κ : ℝ := softQuantileSlope ψ β τ L_min L_max / τ
  set C_QN : ℝ := L_ψ * L_L / (κ * τ * Real.sqrt N)
  set C_a1 : ℝ := α * Real.exp (-α * G_min) * L_G + Real.exp (-α * G_min) * (L_ψ * L_L / τ)
  set C_a2 : ℝ := Real.exp (-α * G_min) * (L_ψ * C_QN / τ)
  set L_BN : ℝ := C_a1 / Real.sqrt N + C_a2
  set L_ARN : ℝ := Real.exp (-α * G_min) / Real.sqrt N + R * L_BN
  set b_G : ℝ := β * Real.exp (-α * G_max)
  have hq_lip : |qx - qy| ≤ C_QN * dN :=
    abs_softQuantile_empiricalMeasureOfFintype_sub_le hψ hβ0 hβ1 hτ hL hL_bounds hL_lip x y
  let w : (Fin N → E) → E → ℝ := fun p z ↦
    Real.exp (-α * G z) * ψ ((softQuantile ψ β τ L
      (TauCeti.Probability.empiricalMeasureOfFintype p : Measure E) - L z) / τ)
  have _hw_meas : ∀ p : Fin N → E, Measurable (w p) := fun p ↦
    (measurable_const.mul hG).exp.mul
      (hψ.continuous.measurable.comp ((measurable_const.sub hL).div_const τ))
  have hw_sm_real : ∀ p : Fin N → E,
      StronglyMeasurable (fun z : E ↦ softQuantileWeight ψ β τ L
        (TauCeti.Probability.empiricalMeasureOfFintype p : Measure E) z * Real.exp (-α * G z)) :=
    fun p ↦ ((measurable_softQuantileWeight hψ β τ hL _).mul
      (measurable_const.mul hG).exp).stronglyMeasurable
  have hw_sm_vec : ∀ p : Fin N → E,
      StronglyMeasurable (fun z : E ↦ softQuantileWeight ψ β τ L
        (TauCeti.Probability.empiricalMeasureOfFintype p : Measure E) z •
          (Real.exp (-α * G z) • z)) := fun p ↦
    (measurable_softQuantileWeight hψ β τ hL
      (TauCeti.Probability.empiricalMeasureOfFintype p : Measure E)).stronglyMeasurable.smul
        ((Measurable.exp (measurable_const.mul hG) :
          Measurable fun z : E ↦ Real.exp (-α * G z)).stronglyMeasurable.smul
          continuous_id.stronglyMeasurable)
  have hB_eq : ∀ p : Fin N → E,
      softConsensusDenom ψ α β τ L G
          (TauCeti.Probability.empiricalMeasureOfFintype p : Measure E) =
        (N : ℝ)⁻¹ * ∑ i : Fin N, w p (p i) := fun p ↦ by
    rw [softConsensusDenom_def, integral_softQuantileMeasure hψ β τ hL]
    have hsm : StronglyMeasurable (fun z : E ↦ softQuantileWeight ψ β τ L
        (TauCeti.Probability.empiricalMeasureOfFintype p : Measure E) z • Real.exp (-α * G z)) := by
      simpa only [smul_eq_mul] using hw_sm_real p
    rw [TauCeti.Probability.integral_empiricalMeasureOfFintype hsm, Fintype.card_fin, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [w, smul_eq_mul, softQuantileWeight_def, mul_comm]
  have hA_eq : ∀ p : Fin N → E,
      softConsensusNumer ψ α β τ L G
          (TauCeti.Probability.empiricalMeasureOfFintype p : Measure E) =
        (N : ℝ)⁻¹ • ∑ i : Fin N, w p (p i) • p i := fun p ↦ by
    rw [softConsensusNumer_def, integral_softQuantileMeasure hψ β τ hL,
      TauCeti.Probability.integral_empiricalMeasureOfFintype (hw_sm_vec p), Fintype.card_fin]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [w, smul_smul, softQuantileWeight_def, mul_comm]
  have hw_bounds : ∀ (p : Fin N → E) (z : E), 0 ≤ w p z ∧ w p z ≤ Real.exp (-α * G_min) := by
    intro p z
    refine ⟨mul_nonneg (Real.exp_pos _).le (hψ.pos _).le, ?_⟩
    have hexp : Real.exp (-α * G z) ≤ Real.exp (-α * G_min) :=
      Real.exp_le_exp.mpr (by nlinarith [(hG_bounds z).1])
    calc
      Real.exp (-α * G z) * ψ ((softQuantile ψ β τ L
          (TauCeti.Probability.empiricalMeasureOfFintype p : Measure E) - L z) / τ)
          ≤ Real.exp (-α * G z) * 1 :=
            mul_le_mul_of_nonneg_left (hψ.lt_one _).le (Real.exp_pos _).le
      _ ≤ Real.exp (-α * G_min) := by linarith
  have hexp_lip : ∀ z₁ z₂ : E,
      |Real.exp (-α * G z₁) - Real.exp (-α * G z₂)| ≤
        α * Real.exp (-α * G_min) * L_G * ‖z₁ - z₂‖ := by
    intro z₁ z₂
    have hfderiv : ∀ r ∈ Set.Ici G_min, ‖fderiv ℝ (fun t : ℝ ↦ Real.exp (-α * t)) r‖ ≤
        α * Real.exp (-α * G_min) := by
      intro r hr
      have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-α * t)) (-α * Real.exp (-α * r)) r := by
        simpa [mul_comm] using (hasDerivAt_id r |>.const_mul (-α)).exp
      rw [← norm_deriv_eq_norm_fderiv, hd.deriv, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg hα, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Set.mem_Ici.mp hr])) hα
    have hmvt := (convex_Ici G_min).norm_image_sub_le_of_norm_fderiv_le
      (fun t _ ↦ ((differentiableAt_id.const_mul (-α)).exp))
      hfderiv (Set.mem_Ici.mpr (hG_bounds z₂).1) (Set.mem_Ici.mpr (hG_bounds z₁).1)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    calc
      |Real.exp (-α * G z₁) - Real.exp (-α * G z₂)|
          ≤ α * Real.exp (-α * G_min) * |G z₁ - G z₂| := hmvt
      _ ≤ α * Real.exp (-α * G_min) * (L_G * ‖z₁ - z₂‖) :=
            mul_le_mul_of_nonneg_left (hG_lip z₁ z₂) (mul_nonneg hα (Real.exp_pos _).le)
      _ = α * Real.exp (-α * G_min) * L_G * ‖z₁ - z₂‖ := by ring
  have hw_lip : ∀ i : Fin N,
      |w x (x i) - w y (y i)| ≤ C_a1 * ‖x i - y i‖ + C_a2 * dN := by
    intro i
    have hsplit : w x (x i) - w y (y i) =
        (Real.exp (-α * G (x i)) - Real.exp (-α * G (y i))) * ψ ((qx - L (x i)) / τ) +
        Real.exp (-α * G (y i)) * (ψ ((qx - L (x i)) / τ) - ψ ((qy - L (y i)) / τ)) := by
      simp only [w, qx, qy]
      ring
    have ht1 : |(Real.exp (-α * G (x i)) - Real.exp (-α * G (y i))) * ψ ((qx - L (x i)) / τ)| ≤
        α * Real.exp (-α * G_min) * L_G * ‖x i - y i‖ := by
      rw [abs_mul, abs_of_pos (hψ.pos _)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hψ.lt_one _).le).trans (hexp_lip (x i) (y i))
    have hψ_diff : |ψ ((qx - L (x i)) / τ) - ψ ((qy - L (y i)) / τ)| ≤
        (L_ψ / τ) * (|qx - qy| + L_L * ‖x i - y i‖) := by
      have harg : |(qx - L (x i)) / τ - (qy - L (y i)) / τ| ≤
          (|qx - qy| + L_L * ‖x i - y i‖) / τ := by
        have heq : (qx - L (x i)) / τ - (qy - L (y i)) / τ =
            ((qx - qy) + (L (y i) - L (x i))) / τ := by ring
        rw [heq, abs_div, abs_of_pos hτ]
        refine div_le_div_of_nonneg_right ?_ hτ.le
        exact (abs_add_le _ _).trans
          (add_le_add le_rfl (by simpa [abs_sub_comm] using hL_lip (x i) (y i)))
      calc
        |ψ ((qx - L (x i)) / τ) - ψ ((qy - L (y i)) / τ)|
            ≤ L_ψ * |(qx - L (x i)) / τ - (qy - L (y i)) / τ| := hψ.lipschitz _ _
        _ ≤ L_ψ * ((|qx - qy| + L_L * ‖x i - y i‖) / τ) :=
            mul_le_mul_of_nonneg_left harg hψ.L_pos.le
        _ = (L_ψ / τ) * (|qx - qy| + L_L * ‖x i - y i‖) := by ring
    have ht2 : |Real.exp (-α * G (y i)) * (ψ ((qx - L (x i)) / τ) - ψ ((qy - L (y i)) / τ))| ≤
        Real.exp (-α * G_min) * ((L_ψ / τ) * (C_QN * dN + L_L * ‖x i - y i‖)) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-α * G (y i)) ≤ Real.exp (-α * G_min) :=
        Real.exp_le_exp.mpr (by nlinarith [(hG_bounds (y i)).1])
      refine mul_le_mul hexp ?_ (abs_nonneg _) (Real.exp_pos _).le
      exact hψ_diff.trans (mul_le_mul_of_nonneg_left (add_le_add hq_lip le_rfl)
        (div_nonneg hψ.L_pos.le hτ.le))
    calc
      |w x (x i) - w y (y i)|
          ≤ |(Real.exp (-α * G (x i)) - Real.exp (-α * G (y i))) * ψ ((qx - L (x i)) / τ)| +
            |Real.exp (-α * G (y i)) * (ψ ((qx - L (x i)) / τ) - ψ ((qy - L (y i)) / τ))| := by
            rw [hsplit]
            exact abs_add_le _ _
      _ ≤ α * Real.exp (-α * G_min) * L_G * ‖x i - y i‖ +
            Real.exp (-α * G_min) * ((L_ψ / τ) * (C_QN * dN + L_L * ‖x i - y i‖)) :=
            add_le_add ht1 ht2
      _ = C_a1 * ‖x i - y i‖ + C_a2 * dN := by
            simp only [C_a1, C_a2]
            ring
  have hcs_gen : ∀ u : Fin N → ℝ, ∑ i : Fin N, |u i| ≤
      Real.sqrt N * Real.sqrt (∑ i : Fin N, u i ^ 2) := fun u ↦ by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ |u i|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at hsq
    rw [← Real.sqrt_mul hN_pos.le]
    exact Real.le_sqrt_of_sq_le hsq
  have hsum_diff_cs : ∑ i : Fin N, ‖x i - y i‖ ≤ Real.sqrt N * dN := by
    have h := hcs_gen (fun i ↦ ‖x i - y i‖)
    simpa only [abs_norm, dN] using h
  have hsum_y_cs : ∑ i : Fin N, ‖y i‖ ≤ Real.sqrt N * R := by
    have h := hcs_gen (fun i ↦ ‖y i‖)
    simp only [abs_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left hyR hsqrtN_pos.le)
  have hN_inv_sqrt : (N : ℝ)⁻¹ * Real.sqrt N = (Real.sqrt N)⁻¹ := by
    calc
      (N : ℝ)⁻¹ * Real.sqrt N = (Real.sqrt N * Real.sqrt N)⁻¹ * Real.sqrt N := by rw [← hsqN]
      _ = (Real.sqrt N)⁻¹ := by field_simp [hsqrtN_pos.ne']
  have hCa1_nn : 0 ≤ C_a1 :=
    add_nonneg (mul_nonneg (mul_nonneg hα (Real.exp_pos _).le) hL_G_nn)
      (mul_nonneg (Real.exp_pos _).le (div_nonneg (mul_nonneg hψ.L_pos.le hL_L_nn) hτ.le))
  have havg_w : (N : ℝ)⁻¹ * ∑ i : Fin N, |w x (x i) - w y (y i)| ≤ L_BN * dN := by
    have hsum_le : ∑ i : Fin N, |w x (x i) - w y (y i)| ≤
        C_a1 * (Real.sqrt N * dN) + (N : ℝ) * (C_a2 * dN) := by
      calc
        ∑ i : Fin N, |w x (x i) - w y (y i)|
            ≤ ∑ i : Fin N, (C_a1 * ‖x i - y i‖ + C_a2 * dN) :=
              Finset.sum_le_sum fun i _ ↦ hw_lip i
        _ = C_a1 * (∑ i : Fin N, ‖x i - y i‖) + (N : ℝ) * (C_a2 * dN) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ C_a1 * (Real.sqrt N * dN) + (N : ℝ) * (C_a2 * dN) :=
              add_le_add (mul_le_mul_of_nonneg_left hsum_diff_cs hCa1_nn) le_rfl
    refine (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN_pos.le)).trans_eq ?_
    calc
      (N : ℝ)⁻¹ * (C_a1 * (Real.sqrt N * dN) + (N : ℝ) * (C_a2 * dN))
          = C_a1 * ((N : ℝ)⁻¹ * Real.sqrt N) * dN + ((N : ℝ)⁻¹ * (N : ℝ)) * (C_a2 * dN) := by ring
      _ = C_a1 * (Real.sqrt N)⁻¹ * dN + 1 * (C_a2 * dN) := by
            rw [hN_inv_sqrt, inv_mul_cancel₀ hN_pos.ne']
      _ = L_BN * dN := by
            simp only [L_BN, div_eq_mul_inv]
            ring
  have hBx := softConsensusDenom_ge hψ hα hβ0 hβ1 hτ hL hG hG_bounds μx
  have hBy := softConsensusDenom_ge hψ hα hβ0 hβ1 hτ hL hG hG_bounds μy
  have hbG_pos : 0 < b_G := mul_pos hβ0 (Real.exp_pos _)
  have hB_diff : |softConsensusDenom ψ α β τ L G μx - softConsensusDenom ψ α β τ L G μy| ≤
      L_BN * dN := by
    rw [hB_eq x, hB_eq y, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hN_pos),
      ← Finset.sum_sub_distrib]
    exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (inv_nonneg.mpr hN_pos.le)).trans havg_w
  have hA_diff : ‖softConsensusNumer ψ α β τ L G μx - softConsensusNumer ψ α β τ L G μy‖ ≤
      L_ARN * dN := by
    rw [hA_eq x, hA_eq y, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hN_pos), ← Finset.sum_sub_distrib]
    have hsplit : ∑ i : Fin N, (w x (x i) • x i - w y (y i) • y i) =
        ∑ i : Fin N, (w x (x i) • (x i - y i) + (w x (x i) - w y (y i)) • y i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_sub, sub_smul]
      abel
    have hsum_norm : ‖∑ i : Fin N, (w x (x i) • x i - w y (y i) • y i)‖ ≤
        Real.exp (-α * G_min) * (Real.sqrt N * dN) +
          ∑ i : Fin N, |w x (x i) - w y (y i)| * ‖y i‖ := by
      rw [hsplit]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
          ‖w x (x i) • (x i - y i) + (w x (x i) - w y (y i)) • y i‖ ≤
            Real.exp (-α * G_min) * ‖x i - y i‖ + |w x (x i) - w y (y i)| * ‖y i‖ := by
        intro i _
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg (hw_bounds x (x i)).1]
          exact mul_le_mul_of_nonneg_right (hw_bounds x (x i)).2 (norm_nonneg _)
        · rw [norm_smul, Real.norm_eq_abs]
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hsum_diff_cs (Real.exp_pos _).le) le_rfl
    have h_cauchy_wy : ∑ i : Fin N, |w x (x i) - w y (y i)| * ‖y i‖ ≤
        (∑ i : Fin N, |w x (x i) - w y (y i)|) * R := by
      have hmax : ∀ i : Fin N, ‖y i‖ ≤ R := fun i ↦ by
        have hsq_le : ‖y i‖ ^ 2 ≤ ∑ j : Fin N, ‖y j‖ ^ 2 :=
          Finset.single_le_sum (f := fun j ↦ ‖y j‖ ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
        calc
          ‖y i‖ = Real.sqrt (‖y i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (∑ j : Fin N, ‖y j‖ ^ 2) := Real.sqrt_le_sqrt hsq_le
          _ ≤ R := hyR
      calc
        ∑ i : Fin N, |w x (x i) - w y (y i)| * ‖y i‖
            ≤ ∑ i : Fin N, |w x (x i) - w y (y i)| * R :=
              Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_left (hmax i) (abs_nonneg _)
        _ = (∑ i : Fin N, |w x (x i) - w y (y i)|) * R := (Finset.sum_mul _ _ _).symm
    have hmul := mul_le_mul_of_nonneg_left (hsum_norm.trans (add_le_add le_rfl h_cauchy_wy))
      (inv_nonneg.mpr hN_pos.le)
    calc
      (N : ℝ)⁻¹ * ‖∑ i : Fin N, (w x (x i) • x i - w y (y i) • y i)‖
          ≤ (N : ℝ)⁻¹ * (Real.exp (-α * G_min) * (Real.sqrt N * dN) +
              (∑ i : Fin N, |w x (x i) - w y (y i)|) * R) := hmul
      _ = Real.exp (-α * G_min) * ((N : ℝ)⁻¹ * Real.sqrt N) * dN +
            R * ((N : ℝ)⁻¹ * ∑ i : Fin N, |w x (x i) - w y (y i)|) := by ring
      _ ≤ (Real.exp (-α * G_min) / Real.sqrt N) * dN + R * (L_BN * dN) := by
            rw [hN_inv_sqrt, div_eq_mul_inv]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left havg_w hR)
      _ = L_ARN * dN := by
            simp only [L_ARN]
            ring
  have hAy_norm : ‖softConsensusNumer ψ α β τ L G μy‖ ≤
      Real.exp (-α * G_min) * R / Real.sqrt N := by
    rw [hA_eq y, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN_pos)]
    have hsum : ‖∑ i : Fin N, w y (y i) • y i‖ ≤ Real.exp (-α * G_min) * (Real.sqrt N * R) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
          ‖w y (y i) • y i‖ ≤ Real.exp (-α * G_min) * ‖y i‖ := fun i _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hw_bounds y (y i)).1]
        exact mul_le_mul_of_nonneg_right (hw_bounds y (y i)).2 (norm_nonneg _)
      exact (Finset.sum_le_sum hterm).trans
        ((Finset.mul_sum _ _ _).symm.trans_le
          (mul_le_mul_of_nonneg_left hsum_y_cs (Real.exp_pos _).le))
    refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN_pos.le)).trans_eq ?_
    calc
      (N : ℝ)⁻¹ * (Real.exp (-α * G_min) * (Real.sqrt N * R))
          = Real.exp (-α * G_min) * R * ((N : ℝ)⁻¹ * Real.sqrt N) := by ring
      _ = Real.exp (-α * G_min) * R / Real.sqrt N := by
            rw [hN_inv_sqrt, div_eq_mul_inv]
  set Bx := softConsensusDenom ψ α β τ L G μx
  set By := softConsensusDenom ψ α β τ L G μy
  set Ax := softConsensusNumer ψ α β τ L G μx
  set Ay := softConsensusNumer ψ α β τ L G μy
  have hBx_pos : 0 < Bx := hbG_pos.trans_le hBx
  have hBy_pos : 0 < By := hbG_pos.trans_le hBy
  have hdecomp : softConsensusPoint ψ α β τ L G μx - softConsensusPoint ψ α β τ L G μy =
      Bx⁻¹ • (Ax - Ay) + ((By - Bx) / (Bx * By)) • Ay := by
    rw [softConsensusPoint_def, softConsensusPoint_def]
    have hsub_inv : Bx⁻¹ - By⁻¹ = (By - Bx) / (Bx * By) := by
      field_simp [hBx_pos.ne', hBy_pos.ne']
    rw [← hsub_inv, smul_sub, sub_smul]
    abel
  rw [hdecomp]
  have hterm1 : ‖Bx⁻¹ • (Ax - Ay)‖ ≤ b_G⁻¹ * (L_ARN * dN) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hBx_pos)]
    exact mul_le_mul (inv_anti₀ hbG_pos hBx) hA_diff (norm_nonneg _) (inv_nonneg.mpr hbG_pos.le)
  have hL_minmax : L_min ≤ L_max :=
    (hL_bounds (x ⟨0, NeZero.pos N⟩)).1.trans (hL_bounds (x ⟨0, NeZero.pos N⟩)).2
  have hκ_pos : 0 < κ := div_pos (softQuantileSlope_pos hψ hτ hL_minmax) hτ
  have hC_QN_nn : 0 ≤ C_QN := div_nonneg (mul_nonneg hψ.L_pos.le hL_L_nn)
    (mul_nonneg (mul_nonneg hκ_pos.le hτ.le) hsqrtN_pos.le)
  have hL_BN_nn : 0 ≤ L_BN := add_nonneg (div_nonneg hCa1_nn hsqrtN_pos.le)
    (mul_nonneg (Real.exp_pos _).le (div_nonneg (mul_nonneg hψ.L_pos.le hC_QN_nn) hτ.le))
  have hterm2 : ‖((By - Bx) / (Bx * By)) • Ay‖ ≤
      (Real.exp (-α * G_min) * R / Real.sqrt N * b_G⁻¹ ^ 2) * (L_BN * dN) := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hBx_pos hBy_pos),
      abs_sub_comm By Bx]
    have hprod_ge : b_G ^ 2 ≤ Bx * By := by
      rw [sq]
      exact mul_le_mul hBx hBy hbG_pos.le (hbG_pos.le.trans hBx)
    have hinv_prod : (Bx * By)⁻¹ ≤ b_G⁻¹ ^ 2 :=
      (inv_anti₀ (sq_pos_of_pos hbG_pos) hprod_ge).trans_eq (inv_pow b_G 2).symm
    have hfrac : |Bx - By| / (Bx * By) ≤ b_G⁻¹ ^ 2 * (L_BN * dN) := by
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul hinv_prod hB_diff (abs_nonneg _) (sq_nonneg _)
    calc
      |Bx - By| / (Bx * By) * ‖Ay‖
          ≤ (b_G⁻¹ ^ 2 * (L_BN * dN)) * (Real.exp (-α * G_min) * R / Real.sqrt N) :=
            mul_le_mul hfrac hAy_norm (norm_nonneg _)
              (mul_nonneg (sq_nonneg _) (mul_nonneg hL_BN_nn (Real.sqrt_nonneg _)))
      _ = (Real.exp (-α * G_min) * R / Real.sqrt N * b_G⁻¹ ^ 2) * (L_BN * dN) := by ring
  refine (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq ?_)
  rw [softConsensusEmpLipConst_def]
  dsimp only [κ, C_QN, C_a1, C_a2, L_BN, L_ARN, b_G]
  ring

/-- **Empirical local Lipschitz regularity** for the soft consensus point on any normed space
`E`: for every `R ≥ 0` and `N ≥ 1`, there exists `L_m > 0` (independent of `x, y`) such that
$\|m(\mu_x^N) - m(\mu_y^N)\| \le L_m (\sum_i \|x_i - y_i\|^2)^{1/2}$ on the `R`-ball. -/
theorem norm_softConsensusPoint_empirical_sub_le [CompleteSpace E]
    {ψ : ℝ → ℝ} {L_ψ α β τ L_min L_max L_L G_min G_max L_G R : ℝ}
    (hψ : SoftSelector ψ L_ψ) (hα : 0 ≤ α) (hβ0 : 0 < β) (hβ1 : β < 1) (hτ : 0 < τ)
    {L G : E → ℝ} (hL : Measurable L) (hL_bounds : ∀ z : E, L_min ≤ L z ∧ L z ≤ L_max)
    (hL_lip : ∀ z₁ z₂ : E, |L z₁ - L z₂| ≤ L_L * ‖z₁ - z₂‖)
    (hG : Measurable G) (hG_bounds : ∀ z : E, G_min ≤ G z ∧ G z ≤ G_max)
    (hG_lip : ∀ z₁ z₂ : E, |G z₁ - G z₂| ≤ L_G * ‖z₁ - z₂‖)
    {N : ℕ} [NeZero N] (hR : 0 ≤ R) :
    ∃ L_m : ℝ, 0 < L_m ∧
      ∀ x y : Fin N → E,
        Real.sqrt (∑ i : Fin N, ‖x i‖ ^ 2) ≤ R →
        Real.sqrt (∑ i : Fin N, ‖y i‖ ^ 2) ≤ R →
        ‖softConsensusPoint ψ α β τ L G
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) -
          softConsensusPoint ψ α β τ L G
            (TauCeti.Probability.empiricalMeasureOfFintype y : Measure E)‖ ≤
          L_m * Real.sqrt (∑ i : Fin N, ‖x i - y i‖ ^ 2) := by
  by_cases hnt : Nontrivial E
  · obtain ⟨z₁, z₂, hne⟩ := hnt.exists_pair_ne
    have hpos : 0 < ‖z₁ - z₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hL_L_nn : 0 ≤ L_L := by
      have h := hL_lip z₁ z₂
      nlinarith [abs_nonneg (L z₁ - L z₂)]
    have hL_G_nn : 0 ≤ L_G := by
      have h := hG_lip z₁ z₂
      nlinarith [abs_nonneg (G z₁ - G z₂)]
    have hL_minmax : L_min ≤ L_max := (hL_bounds z₁).1.trans (hL_bounds z₁).2
    refine ⟨softConsensusEmpLipConst ψ L_ψ α β τ L_min L_max L_L G_min G_max L_G R N,
      softConsensusEmpLipConst_pos hψ hα hβ0 hτ hL_minmax hL_L_nn hL_G_nn hR,
      fun x y _ hyR ↦ norm_softConsensusPoint_empirical_sub_le_explicit hψ hα hβ0 hβ1 hτ
        hL hL_bounds hL_lip hL_L_nn hG hG_bounds hG_lip hL_G_nn hR hyR⟩
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
    refine ⟨1, one_pos, fun x y _ _ ↦ ?_⟩
    have hxy : x = y := Subsingleton.elim x y
    subst hxy
    simp

/-- **Empirical linear growth** of the soft consensus point:
$\|m(\mu_x^N)\| \le C_m N^{-1/4} (\sum_{i=1}^N \|x_i\|^2)^{1/2}$. -/
theorem norm_softConsensusPoint_empirical_le {ψ : ℝ → ℝ} {L_ψ α β τ G_min G_max : ℝ}
    (hψ : SoftSelector ψ L_ψ) (hα : 0 ≤ α) (hβ0 : 0 < β) (hβ1 : β < 1) (hτ : 0 < τ)
    {L G : E → ℝ} (hL : Measurable L) (hG : Measurable G)
    (hG_bounds : ∀ z : E, G_min ≤ G z ∧ G z ≤ G_max)
    {N : ℕ} [NeZero N] (x : Fin N → E) :
    ‖softConsensusPoint ψ α β τ L G
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E)‖ ≤
      (β ^ (-(1 / 4 : ℝ)) * Real.exp (α * (G_max - G_min))) * (N : ℝ) ^ (-(1 / 4 : ℝ)) *
        Real.sqrt (∑ i : Fin N, ‖x i‖ ^ 2) := by
  have : Nonempty (Fin N) := ⟨⟨0, NeZero.pos N⟩⟩
  let μ : Measure E := (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E)
  set C_m : ℝ := β ^ (-(1 / 4 : ℝ)) * Real.exp (α * (G_max - G_min))
  have hρ4 := integrable_pow_four_empiricalMeasureOfFintype x
  have hpow := norm_softConsensusPoint_pow_four_le_integral hψ hα hβ0 hβ1 hτ hL hG hG_bounds hρ4
  have hint_eq : ∫ z : E, ‖z‖ ^ 4 ∂μ = (N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i‖ ^ 4 := by
    have hf_sm : StronglyMeasurable (fun z : E ↦ ‖z‖ ^ 4) :=
      (continuous_norm.pow 4).stronglyMeasurable
    dsimp only [μ]
    rw [TauCeti.Probability.integral_empiricalMeasureOfFintype hf_sm,
      Fintype.card_fin, smul_eq_mul]
  have hsum4_le : ∑ i : Fin N, ‖x i‖ ^ 4 ≤ (∑ i : Fin N, ‖x i‖ ^ 2) ^ 2 := by
    have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset (Fin N)))
      (f := fun i ↦ ‖x i‖ ^ 2) (fun i _ ↦ sq_nonneg _)
    simpa only [← pow_mul] using h
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_pow : (N : ℝ)⁻¹ = ((N : ℝ) ^ (-(1 / 4 : ℝ))) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
    norm_num [Real.rpow_neg_one]
  have hS_pow : (∑ i : Fin N, ‖x i‖ ^ 2) ^ 2 = (Real.sqrt (∑ i : Fin N, ‖x i‖ ^ 2)) ^ 4 := by
    have hnn : 0 ≤ ∑ i : Fin N, ‖x i‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    calc
      (∑ i : Fin N, ‖x i‖ ^ 2) ^ 2
          = ((Real.sqrt (∑ i : Fin N, ‖x i‖ ^ 2)) ^ 2) ^ 2 := by rw [Real.sq_sqrt hnn]
      _ = (Real.sqrt (∑ i : Fin N, ‖x i‖ ^ 2)) ^ 4 := by ring
  have h4_le : ‖softConsensusPoint ψ α β τ L G μ‖ ^ 4 ≤
      (C_m * (N : ℝ) ^ (-(1 / 4 : ℝ)) * Real.sqrt (∑ i : Fin N, ‖x i‖ ^ 2)) ^ 4 := by
    calc
      ‖softConsensusPoint ψ α β τ L G μ‖ ^ 4
          ≤ C_m ^ 4 * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i‖ ^ 4) := by
            dsimp only [μ] at hint_eq ⊢
            simpa only [hint_eq] using hpow
      _ ≤ C_m ^ 4 * ((N : ℝ)⁻¹ * (∑ i : Fin N, ‖x i‖ ^ 2) ^ 2) := by
            gcongr
      _ = (C_m * (N : ℝ) ^ (-(1 / 4 : ℝ)) * Real.sqrt (∑ i : Fin N, ‖x i‖ ^ 2)) ^ 4 := by
            rw [hN_pow, hS_pow]
            ring
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4_le

end EmpiricalRegularity

/-! ### Concrete Consensus Witnesses -/

section Witnesses

/-- On a Dirac mass `Measure.dirac x₀`, the soft consensus point evaluates to `x₀` for all
`α ∈ ℝ`, `β ∈ (0, 1)`, and `τ > 0`. -/
theorem softConsensusPoint_dirac {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {ψ : ℝ → ℝ} {L_ψ : ℝ} (hψ : SoftSelector ψ L_ψ) (α : ℝ) {β τ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hτ : 0 < τ) {L G : E → ℝ}
    (hL : Measurable L) (hG : Measurable G) (x₀ : E) :
    softConsensusPoint ψ α β τ L G (Measure.dirac x₀) = x₀ := by
  have hB : softConsensusDenom ψ α β τ L G (Measure.dirac x₀) = β * Real.exp (-α * G x₀) := by
    rw [softConsensusDenom_def, integral_softQuantileMeasure hψ β τ hL]
    have hsm : StronglyMeasurable
        (fun x : E ↦ softQuantileWeight ψ β τ L (Measure.dirac x₀) x • Real.exp (-α * G x)) :=
      ((measurable_softQuantileWeight hψ β τ hL _).mul
        (measurable_const.mul hG).exp).stronglyMeasurable
    rw [integral_dirac' _ x₀ hsm, smul_eq_mul, softQuantileWeight_def,
      softQuantile_dirac hψ hβ0 hβ1 hτ hL x₀]
    have heq : (L x₀ + τ * softSelectorInv ψ β - L x₀) / τ = softSelectorInv ψ β := by
      field_simp [hτ.ne']
      ring
    rw [heq, softSelector_softSelectorInv hψ hβ0 hβ1]
  have hA : softConsensusNumer ψ α β τ L G (Measure.dirac x₀) =
      (β * Real.exp (-α * G x₀)) • x₀ := by
    rw [softConsensusNumer_def, integral_softQuantileMeasure hψ β τ hL]
    have hsm : StronglyMeasurable
        (fun x : E ↦ softQuantileWeight ψ β τ L (Measure.dirac x₀) x •
          (Real.exp (-α * G x) • x)) :=
      (measurable_softQuantileWeight hψ β τ hL _).stronglyMeasurable.smul
        ((measurable_const.mul hG).exp.stronglyMeasurable.smul continuous_id.stronglyMeasurable)
    rw [integral_dirac' _ x₀ hsm, softQuantileWeight_def, softQuantile_dirac hψ hβ0 hβ1 hτ hL x₀]
    have heq : (L x₀ + τ * softSelectorInv ψ β - L x₀) / τ = softSelectorInv ψ β := by
      field_simp [hτ.ne']
      ring
    rw [heq, softSelector_softSelectorInv hψ hβ0 hβ1, smul_smul]
  rw [softConsensusPoint_def, hB, hA, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero hβ0.ne' (Real.exp_pos _).ne'), one_smul]

/-- For a symmetric two-point empirical measure on `ℝ` supported at `{-a, a}` with `L (-a) = L a`
and `G (-a) = G a`, the soft consensus point equals `0`. -/
theorem softConsensusPoint_two_point_zero {ψ : ℝ → ℝ} {L_ψ : ℝ} (hψ : SoftSelector ψ L_ψ)
    (α β τ : ℝ) {L G : ℝ → ℝ} (hL : Measurable L) (hG : Measurable G) (a : ℝ)
    (hLa : L (-a) = L a) (hGa : G (-a) = G a) :
    softConsensusPoint ψ α β τ L G
        (TauCeti.Probability.empiricalMeasureOfFintype (![-a, a] : Fin 2 → ℝ) : Measure ℝ) = 0 := by
  rw [softConsensusPoint_def]
  have hA : softConsensusNumer ψ α β τ L G
      (TauCeti.Probability.empiricalMeasureOfFintype (![-a, a] : Fin 2 → ℝ) : Measure ℝ) = 0 := by
    rw [softConsensusNumer_def, integral_softQuantileMeasure hψ β τ hL]
    have hsm : StronglyMeasurable
        (fun x : ℝ ↦ softQuantileWeight ψ β τ L
          (TauCeti.Probability.empiricalMeasureOfFintype (![-a, a] : Fin 2 → ℝ) : Measure ℝ) x •
            (Real.exp (-α * G x) • x)) :=
      (measurable_softQuantileWeight hψ β τ hL _).stronglyMeasurable.smul
        ((measurable_const.mul hG).exp.stronglyMeasurable.smul continuous_id.stronglyMeasurable)
    rw [TauCeti.Probability.integral_empiricalMeasureOfFintype hsm, Fintype.card_fin,
      Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      softQuantileWeight_def, smul_eq_mul, hLa, hGa]
    ring_nf
  rw [hA, smul_zero]

end Witnesses

end ConsensusBased
