module

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.MeasureTheory.OptimalTransport.MomentConvergence

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.FiniteSupport

/-!
# Ball Truncation and Finite Measurable-Partition Quantization Couplings

This module develops two domain-agnostic Wasserstein approximation and coupling constructions built
canonically on `TauCeti.wassersteinEDist`, `TauCeti.graphPlan`, `TauCeti.HasFiniteMoment`,
`MeasureTheory.finiteProbMeasure`, and `MeasureTheory.integrable_dist_rpow_of_hasFiniteMoment`:

1. **Ball-truncation map, measure, and coupling**: on any real normed additive commutative group
   `E`, `MeasureTheory.ballTruncMap` collapses points outside the open ball `Metric.ball 0 R` to
   `0`, `MeasureTheory.ballTruncMeasure` is the resulting truncated measure (identified with the
   pushforward `μ.map (ballTruncMap R)`), and `MeasureTheory.ballTruncCoupling` is its graph
   coupling. We establish probability preservation, bounded support and unconditional finite
   `p`-moments, Bochner integration formulas, sharp `W_p` / `W_2` tail-moment estimates, and tail
   vanishing for finite second-moment measures.
2. **Finite measurable-partition quantization**: on any pseudometric space `X` and finite index
   type `ι`, given measurable pairwise disjoint cells `Q : ι → Set X` covering `μ` almost
   everywhere and representative centers `c : ι → X`, `MeasureTheory.quantizedMeasure` is the
   cell-weighted Dirac mixture (bridged to `MeasureTheory.finiteProbMeasure` via
   `MeasureTheory.quantizedWeights`) and `MeasureTheory.quantizationCoupling` is its transport
   plan. We prove coupling validity, cellwise and uniform `W_p` / `W_2` error bounds, and a
   quantitative quadratic-form perturbation estimate on any real inner product space `E`.
3. **Non-vacuity witnesses on `ℝ`**: active positive witnesses for ball truncation on
   `(1/2) δ₀ + (1/2) δ₂` and partition quantization of the uniform law on `[0, 2)` over `Fin 2`.

## Main declarations

- `MeasureTheory.ballTruncMap`, `MeasureTheory.ballTruncMap_def`,
  `MeasureTheory.ballTruncMap_of_mem`, `MeasureTheory.ballTruncMap_of_notMem`,
  `MeasureTheory.ballTruncMap_zero`, `MeasureTheory.ballTruncMap_mem_ball`,
  `MeasureTheory.norm_ballTruncMap_le`, `MeasureTheory.measurable_ballTruncMap`.
- `MeasureTheory.ballTruncMeasure`, `MeasureTheory.ballTruncMeasure_def`,
  `MeasureTheory.ballTruncMeasure_eq_map_ballTruncMap`,
  `MeasureTheory.isProbabilityMeasure_ballTruncMeasure`,
  `MeasureTheory.ballTruncMeasure_compl_ball_eq_zero`,
  `MeasureTheory.hasFiniteMoment_ballTruncMeasure`,
  `MeasureTheory.integrable_ballTruncMeasure_iff`,
  `MeasureTheory.integral_ballTruncMeasure`, `MeasureTheory.integral_ballTruncMeasure_of_zero`.
- `MeasureTheory.ballTruncCoupling`, `MeasureTheory.ballTruncCoupling_def`,
  `MeasureTheory.ballTruncCoupling_eq_graphPlan`, `MeasureTheory.isCoupling_ballTruncCoupling`,
  `MeasureTheory.lintegral_ballTruncCoupling`, `MeasureTheory.integral_ballTruncCoupling`,
  `MeasureTheory.wassersteinEDist_ballTruncMeasure_rpow_le`,
  `MeasureTheory.wassersteinEDist_two_ballTruncMeasure_toReal_sq_le`,
  `MeasureTheory.exists_setIntegral_compl_ball_norm_sq_lt`,
  `MeasureTheory.exists_ballTruncMeasure_wassersteinEDist_two_sq_lt`.
- `MeasureTheory.quantizedWeights`, `MeasureTheory.quantizedWeights_def`,
  `MeasureTheory.quantizedMeasure`, `MeasureTheory.quantizedMeasure_def`,
  `MeasureTheory.quantizedMeasure_apply`, `MeasureTheory.quantizedMeasure_eq_finiteProbMeasure`,
  `MeasureTheory.isWeightVec_quantizedWeights`,
  `MeasureTheory.isProbabilityMeasure_quantizedMeasure`,
  `MeasureTheory.lintegral_quantizedMeasure`, `MeasureTheory.integrable_quantizedMeasure`,
  `MeasureTheory.integral_quantizedMeasure`, `MeasureTheory.hasFiniteMoment_quantizedMeasure`.
- `MeasureTheory.quantizationCoupling`, `MeasureTheory.quantizationCoupling_def`,
  `MeasureTheory.isCoupling_quantizationCoupling`,
  `MeasureTheory.integrable_dist_sq_map_restrict_of_integrableOn`,
  `MeasureTheory.integral_dist_sq_map_restrict`, `MeasureTheory.integrable_dist_sq_map_restrict`,
  `MeasureTheory.integral_dist_sq_map_restrict_le`,
  `MeasureTheory.wassersteinEDist_quantizedMeasure_rpow_le`,
  `MeasureTheory.wassersteinEDist_quantizedMeasure_le`,
  `MeasureTheory.wassersteinEDist_two_quantizedMeasure_toReal_sq_le_of_integrableOn`,
  `MeasureTheory.wassersteinEDist_two_quantizedMeasure_toReal_sq_le`,
  `MeasureTheory.wassersteinEDist_two_quantizedMeasure_toReal_sq_le_sq`,
  `MeasureTheory.abs_integral_inner_sq_sub_quantizedMeasure_le`.
- `MeasureTheory.halfDiracZeroTwo`, `MeasureTheory.halfDiracZeroTwo_def`,
  `MeasureTheory.exists_ballTruncMeasure_real_witness`,
  `MeasureTheory.uniformIcoTwo`, `MeasureTheory.uniformIcoTwo_def`,
  `MeasureTheory.exists_quantizedMeasure_finTwo_witness`.
-/

@[expose] public section

noncomputable section

open Filter Function Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace MeasureTheory

/-! ### 1. Ball-truncation map, measure, and coupling -/

section BallTruncMap

variable {E : Type*} [NormedAddCommGroup E]

/-- Radial truncation map sending points inside the open ball `Metric.ball 0 R` to themselves and
all points outside `Metric.ball 0 R` to `0`. -/
def ballTruncMap (R : ℝ) (x : E) : E :=
  (Metric.ball (0 : E) R).indicator id x

/-- Definitional equation for `MeasureTheory.ballTruncMap`. -/
theorem ballTruncMap_def (R : ℝ) (x : E) :
    ballTruncMap R x = (Metric.ball (0 : E) R).indicator id x :=
  rfl

@[simp, grind =]
theorem ballTruncMap_of_mem {R : ℝ} {x : E} (hx : x ∈ Metric.ball (0 : E) R) :
    ballTruncMap R x = x :=
  indicator_of_mem hx id

@[simp, grind =]
theorem ballTruncMap_of_notMem {R : ℝ} {x : E} (hx : x ∉ Metric.ball (0 : E) R) :
    ballTruncMap R x = 0 :=
  indicator_of_notMem hx id

@[simp, grind =]
theorem ballTruncMap_zero (R : ℝ) : ballTruncMap R (0 : E) = 0 := by
  by_cases h : (0 : E) ∈ Metric.ball (0 : E) R
  · exact ballTruncMap_of_mem h
  · exact ballTruncMap_of_notMem h

/-- For `0 < R`, `MeasureTheory.ballTruncMap R` takes all values inside `Metric.ball 0 R`. -/
theorem ballTruncMap_mem_ball {R : ℝ} (hR : 0 < R) (x : E) :
    ballTruncMap R x ∈ Metric.ball (0 : E) R := by
  by_cases hx : x ∈ Metric.ball (0 : E) R
  · rwa [ballTruncMap_of_mem hx]
  · rw [ballTruncMap_of_notMem hx]
    exact Metric.mem_ball_self hR

/-- Truncating onto `Metric.ball 0 R` does not increase norms. -/
theorem norm_ballTruncMap_le (R : ℝ) (x : E) : ‖ballTruncMap R x‖ ≤ ‖x‖ := by
  by_cases hx : x ∈ Metric.ball (0 : E) R
  · rw [ballTruncMap_of_mem hx]
  · rw [ballTruncMap_of_notMem hx, norm_zero]
    exact norm_nonneg x

/-- For any real normed group with open sets measurable, `MeasureTheory.ballTruncMap R` is
measurable. -/
@[fun_prop]
theorem measurable_ballTruncMap [MeasurableSpace E] [OpensMeasurableSpace E] (R : ℝ) :
    Measurable (ballTruncMap (E := E) R) :=
  measurable_id.indicator measurableSet_ball

end BallTruncMap

section BallTruncMeasure

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Ball truncation of a measure `μ` onto `Metric.ball 0 R`, restricting `μ` to the open ball
`Metric.ball 0 R` and concentrating the exterior mass `μ (Metric.ball 0 R)ᶜ` at `0`. -/
def ballTruncMeasure (μ : Measure E) (R : ℝ) : Measure E :=
  μ.restrict (Metric.ball (0 : E) R) + μ (Metric.ball (0 : E) R)ᶜ • Measure.dirac 0

/-- Definitional equation for `MeasureTheory.ballTruncMeasure`. -/
theorem ballTruncMeasure_def (μ : Measure E) (R : ℝ) :
    ballTruncMeasure μ R =
      μ.restrict (Metric.ball (0 : E) R) + μ (Metric.ball (0 : E) R)ᶜ • Measure.dirac 0 :=
  rfl

section OpensMeasurable

variable [OpensMeasurableSpace E]

/-- `MeasureTheory.ballTruncMeasure μ R` coincides with the pushforward `μ.map (ballTruncMap R)`. -/
theorem ballTruncMeasure_eq_map_ballTruncMap (μ : Measure E) (R : ℝ) :
    ballTruncMeasure μ R = μ.map (ballTruncMap R) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [ballTruncMeasure_def, Measure.map_apply (measurable_ballTruncMap R) hs,
    add_apply, Measure.restrict_apply hs, smul_apply, smul_eq_mul,
    Measure.dirac_apply' (0 : E) hs]
  by_cases h0 : (0 : E) ∈ s
  · have hpre : ballTruncMap R ⁻¹' s =
        (s ∩ Metric.ball (0 : E) R) ∪ (Metric.ball (0 : E) R)ᶜ := by
      ext x
      simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff]
      by_cases hx : x ∈ Metric.ball (0 : E) R
      · simp [hx]
      · simp [hx, h0]
    have hdisj : Disjoint (s ∩ Metric.ball (0 : E) R) (Metric.ball (0 : E) R)ᶜ :=
      disjoint_compl_right.mono_left inter_subset_right
    rw [hpre, measure_union hdisj measurableSet_ball.compl, indicator_of_mem h0,
      Pi.one_apply, mul_one]
  · have hpre : ballTruncMap R ⁻¹' s = s ∩ Metric.ball (0 : E) R := by
      ext x
      simp only [mem_preimage, mem_inter_iff]
      by_cases hx : x ∈ Metric.ball (0 : E) R
      · simp [hx]
      · simp [hx, h0]
    rw [hpre, indicator_of_notMem h0, mul_zero, add_zero]

/-- Ball truncation preserves finiteness of measures. -/
instance instIsFiniteMeasureBallTruncMeasure (μ : Measure E) [IsFiniteMeasure μ] (R : ℝ) :
    IsFiniteMeasure (ballTruncMeasure μ R) := by
  rw [ballTruncMeasure_eq_map_ballTruncMap]
  infer_instance

/-- Ball truncation of a probability measure is a probability measure. -/
theorem isProbabilityMeasure_ballTruncMeasure (μ : Measure E) [IsProbabilityMeasure μ] (R : ℝ) :
    IsProbabilityMeasure (ballTruncMeasure μ R) := by
  rw [ballTruncMeasure_eq_map_ballTruncMap]
  infer_instance

/-- For `0 < R`, `MeasureTheory.ballTruncMeasure μ R` assigns zero mass to `(Metric.ball 0 R)ᶜ`. -/
theorem ballTruncMeasure_compl_ball_eq_zero (μ : Measure E) {R : ℝ} (hR : 0 < R) :
    ballTruncMeasure μ R (Metric.ball (0 : E) R)ᶜ = 0 := by
  rw [ballTruncMeasure_eq_map_ballTruncMap,
    Measure.map_apply (measurable_ballTruncMap R) measurableSet_ball.compl]
  have hpre : ballTruncMap R ⁻¹' (Metric.ball (0 : E) R)ᶜ = ∅ :=
    eq_empty_of_forall_notMem fun x hx ↦ hx (ballTruncMap_mem_ball hR x)
  rw [hpre, measure_empty]

/-- For every finite measure `μ`, exponent `p : ℝ≥0∞`, and radius `R : ℝ`,
`MeasureTheory.ballTruncMeasure μ R` has finite `p`-moment. -/
theorem hasFiniteMoment_ballTruncMeasure (μ : Measure E) [IsFiniteMeasure μ] (p : ℝ≥0∞)
    (R : ℝ) : TauCeti.HasFiniteMoment p (ballTruncMeasure μ R) := by
  by_cases hR : 0 < R
  · exact TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : E) Metric.isBounded_ball
      (mem_ae_iff.2 (ballTruncMeasure_compl_ball_eq_zero μ hR))
  · have hempty : Metric.ball (0 : E) R = ∅ := Metric.ball_eq_empty.2 (not_lt.1 hR)
    rw [ballTruncMeasure_def, hempty, Measure.restrict_empty, zero_add]
    exact (TauCeti.hasFiniteMoment_dirac p (0 : E)).smul_measure (measure_ne_top μ _)

end OpensMeasurable

section BallIntegral

variable [BorelSpace E]

/-- A function is integrable against `MeasureTheory.ballTruncMeasure μ R` for a finite measure `μ`
if and only if it is integrable on `Metric.ball 0 R` against `μ`. -/
theorem integrable_ballTruncMeasure_iff {F : Type*} [NormedAddCommGroup F] {μ : Measure E}
    [IsFiniteMeasure μ] {R : ℝ} {f : E → F} :
    Integrable f (ballTruncMeasure μ R) ↔ IntegrableOn f (Metric.ball (0 : E) R) μ := by
  rw [ballTruncMeasure_def, integrable_add_measure]
  have hdir : Integrable f (μ (Metric.ball (0 : E) R)ᶜ • Measure.dirac 0) :=
    (integrable_dirac (eNorm_lt_top)).smul_measure (measure_ne_top μ _)
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hdir⟩⟩

/-- Bochner integral against `MeasureTheory.ballTruncMeasure μ R` for any finite measure `μ` and
function `f` integrable on `Metric.ball 0 R` into a real Banach space `F`. -/
theorem integral_ballTruncMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {μ : Measure E} [IsFiniteMeasure μ] {R : ℝ} {f : E → F}
    (hf : IntegrableOn f (Metric.ball (0 : E) R) μ) :
    ∫ y, f y ∂ballTruncMeasure μ R =
      ∫ y in Metric.ball (0 : E) R, f y ∂μ + (μ (Metric.ball (0 : E) R)ᶜ).toReal • f 0 := by
  rw [ballTruncMeasure_def,
    integral_add_measure hf ((integrable_dirac (eNorm_lt_top)).smul_measure (measure_ne_top μ _)),
    integral_smul_measure, integral_dirac]

/-- If `f 0 = 0`, then the Bochner integral of `f` against `MeasureTheory.ballTruncMeasure μ R`
equals the set integral of `f` over `Metric.ball 0 R` against `μ`. -/
theorem integral_ballTruncMeasure_of_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure E} {R : ℝ} {f : E → F} (hf0 : f 0 = 0) :
    ∫ y, f y ∂ballTruncMeasure μ R = ∫ y in Metric.ball (0 : E) R, f y ∂μ := by
  have hae : f =ᵐ[μ (Metric.ball (0 : E) R)ᶜ • Measure.dirac (0 : E)] 0 := by
    refine ae_iff.2 (le_antisymm ?_ zero_le)
    calc
      (μ (Metric.ball (0 : E) R)ᶜ • Measure.dirac (0 : E)) {y | ¬f y = 0}
          ≤ (μ (Metric.ball (0 : E) R)ᶜ • Measure.dirac (0 : E)) {(0 : E)}ᶜ := by
            refine measure_mono fun y hy ↦ ?_
            simp only [mem_ofPred_eq, mem_compl_iff, mem_singleton_iff] at hy ⊢
            rintro rfl
            exact hy hf0
      _ = 0 := by simp [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _).compl]
  have hdir_int : Integrable f (μ (Metric.ball (0 : E) R)ᶜ • Measure.dirac (0 : E)) :=
    (integrable_zero _ _ _).congr hae.symm
  have hdir_val : ∫ y, f y ∂(μ (Metric.ball (0 : E) R)ᶜ • Measure.dirac (0 : E)) = 0 := by
    rw [integral_congr_ae hae]
    exact integral_zero _ _
  by_cases hf : IntegrableOn f (Metric.ball (0 : E) R) μ
  · rw [ballTruncMeasure_def, integral_add_measure hf hdir_int, hdir_val, add_zero]
  · have hnot : ¬ Integrable f (ballTruncMeasure μ R) := by
      rw [ballTruncMeasure_def, integrable_add_measure]
      exact fun h ↦ hf h.1
    rw [integral_undef hnot, integral_undef hf]

end BallIntegral

end BallTruncMeasure

section BallTruncCoupling

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Graph coupling `(id, ballTruncMap R)_# μ` pairing `μ` with `MeasureTheory.ballTruncMeasure μ R`.
-/
def ballTruncCoupling (μ : Measure E) (R : ℝ) : Measure (E × E) :=
  μ.map fun x ↦ (x, ballTruncMap R x)

/-- Definitional equation for `MeasureTheory.ballTruncCoupling`. -/
theorem ballTruncCoupling_def (μ : Measure E) (R : ℝ) :
    ballTruncCoupling μ R = μ.map fun x ↦ (x, ballTruncMap R x) :=
  rfl

/-- Identifies `MeasureTheory.ballTruncCoupling μ R` with `TauCeti.graphPlan (ballTruncMap R) μ`. -/
theorem ballTruncCoupling_eq_graphPlan (μ : Measure E) (R : ℝ) :
    ballTruncCoupling μ R = TauCeti.graphPlan (ballTruncMap R) μ := by
  rw [ballTruncCoupling_def, TauCeti.graphPlan_def]

section OpensMeasurableCoupling

variable [OpensMeasurableSpace E]

/-- `MeasureTheory.ballTruncCoupling μ R` is a `TauCeti.IsCoupling` between `μ` and
`MeasureTheory.ballTruncMeasure μ R`. -/
theorem isCoupling_ballTruncCoupling (μ : Measure E) (R : ℝ) :
    TauCeti.IsCoupling (ballTruncCoupling μ R) μ (ballTruncMeasure μ R) := by
  rw [ballTruncCoupling_eq_graphPlan, ballTruncMeasure_eq_map_ballTruncMap]
  exact TauCeti.isCoupling_graphPlan_map (measurable_ballTruncMap R).aemeasurable

/-- Lebesgue integration against `MeasureTheory.ballTruncCoupling μ R` for measurable functions. -/
theorem lintegral_ballTruncCoupling (μ : Measure E) (R : ℝ) {f : E × E → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ z, f z ∂ballTruncCoupling μ R = ∫⁻ x, f (x, ballTruncMap R x) ∂μ := by
  rw [ballTruncCoupling_eq_graphPlan]
  exact TauCeti.lintegral_graphPlan (measurable_ballTruncMap R).aemeasurable hf.aemeasurable

/-- Bochner integration against `MeasureTheory.ballTruncCoupling μ R`. -/
theorem integral_ballTruncCoupling {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E) (R : ℝ) {f : E × E → F} (hf : AEStronglyMeasurable f (ballTruncCoupling μ R)) :
    ∫ z, f z ∂ballTruncCoupling μ R = ∫ x, f (x, ballTruncMap R x) ∂μ := by
  rw [ballTruncCoupling_eq_graphPlan] at hf ⊢
  exact TauCeti.integral_graphPlan (measurable_ballTruncMap R).aemeasurable hf

section BallWasserstein

variable [SecondCountableTopology E]

/-- Extended `p`-Wasserstein tail bound (`0 < p < ∞`) for ball truncation on any second-countable
real normed group. -/
theorem wassersteinEDist_ballTruncMeasure_rpow_le {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (μ : Measure E) (R : ℝ) :
    TauCeti.wassersteinEDist p μ (ballTruncMeasure μ R) ^ p.toReal ≤
      ∫⁻ x in (Metric.ball (0 : E) R)ᶜ, edist x 0 ^ p.toReal ∂μ := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hdisp_meas : Measurable fun x : E ↦ edist x (ballTruncMap R x) :=
    measurable_id.edist (measurable_ballTruncMap R)
  have hmap := TauCeti.wassersteinEDist_map_le (μ := μ) (measurable_edist (α := E))
    (measurable_ballTruncMap R).aemeasurable p
  rw [← ballTruncMeasure_eq_map_ballTruncMap] at hmap
  calc
    TauCeti.wassersteinEDist p μ (ballTruncMeasure μ R) ^ p.toReal
        ≤ eLpNorm (fun x ↦ edist x (ballTruncMap R x)) p μ ^ p.toReal :=
          ENNReal.rpow_le_rpow hmap hp_pos.le
    _ = ∫⁻ x, edist x (ballTruncMap R x) ^ p.toReal ∂μ :=
          TauCeti.eLpNorm_rpow_eq_lintegral hp0 hp hdisp_meas.aemeasurable
    _ = ∫⁻ x, (Metric.ball (0 : E) R)ᶜ.indicator (fun y ↦ edist y 0 ^ p.toReal) x ∂μ := by
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : x ∈ Metric.ball (0 : E) R
          · simp [hx, ENNReal.zero_rpow_of_pos hp_pos]
          · simp [hx]
    _ = ∫⁻ x in (Metric.ball (0 : E) R)ᶜ, edist x 0 ^ p.toReal ∂μ :=
          lintegral_indicator measurableSet_ball.compl _

/-- Real quadratic (`p = 2`) Wasserstein tail bound for ball truncation of any finite measure with
finite second moment on a second-countable real normed group. -/
theorem wassersteinEDist_two_ballTruncMeasure_toReal_sq_le {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (R : ℝ) :
    (TauCeti.wassersteinEDist 2 μ (ballTruncMeasure μ R)).toReal ^ 2 ≤
      ∫ x in (Metric.ball (0 : E) R)ᶜ, ‖x‖ ^ 2 ∂μ := by
  have hle := wassersteinEDist_ballTruncMeasure_rpow_le two_ne_zero ENNReal.ofNat_ne_top μ R
  simp only [ENNReal.toReal_ofNat] at hle
  have hlt : ∫⁻ x in (Metric.ball (0 : E) R)ᶜ, edist x 0 ^ (2 : ℝ) ∂μ ≠ ∞ := by
    have hlt_all : ∫⁻ x : E, edist x 0 ^ (2 : ℝ) ∂μ ≠ ∞ := by
      have hcomm : ∫⁻ x : E, edist x 0 ^ (2 : ℝ) ∂μ = ∫⁻ x : E, edist (0 : E) x ^ (2 : ℝ) ∂μ :=
        lintegral_congr fun x ↦ by rw [edist_comm]
      rw [hcomm]
      exact (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero
        ENNReal.ofNat_ne_top 0 μ).1 (by simpa only [ENNReal.toReal_ofNat] using hμ)
    exact ne_top_of_le_ne_top hlt_all (setLIntegral_le_lintegral _ _)
  have hreal := ENNReal.toReal_mono hlt hle
  rw [ENNReal.rpow_two, ENNReal.toReal_pow] at hreal
  refine hreal.trans_eq ?_
  have hcomm : ∫⁻ x in (Metric.ball (0 : E) R)ᶜ, edist x 0 ^ (2 : ℝ) ∂μ =
      ∫⁻ x in (Metric.ball (0 : E) R)ᶜ, edist (0 : E) x ^ (2 : ℝ) ∂μ :=
    setLIntegral_congr_fun measurableSet_ball.compl fun x _ ↦ by rw [edist_comm]
  rw [hcomm, ← setIntegral_dist_rpow_eq_toReal_setLIntegral zero_le_two
    (by rwa [← hcomm])]
  refine setIntegral_congr_fun measurableSet_ball.compl fun x _ ↦ ?_
  rw [dist_zero_right, Real.rpow_two]

end BallWasserstein

section TailVanishing

/-- For any finite measure `μ` with finite second moment and any `ε > 0`, there exists `R > 0`
such that the exterior quadratic moment `∫ x in (Metric.ball 0 R)ᶜ, ‖x‖ ^ 2 ∂μ` is strictly less
than `ε`. -/
theorem exists_setIntegral_compl_ball_norm_sq_lt {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, ∫ x in (Metric.ball (0 : E) R)ᶜ, ‖x‖ ^ 2 ∂μ < ε := by
  let s : ℕ → Set E := fun n ↦ (Metric.ball (0 : E) ((n : ℝ) + 1))ᶜ
  have hs_meas : ∀ n, MeasurableSet (s n) := fun _ ↦ measurableSet_ball.compl
  have hs_anti : Antitone s := fun m n hmn ↦
    compl_subset_compl.2 (Metric.ball_subset_ball (by gcongr))
  have hint : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := by
    simpa only [dist_zero_right, Real.rpow_two] using
      integrable_dist_rpow_of_hasFiniteMoment hμ zero_le_two (by simp) (0 : E)
  have hinter : ⋂ n : ℕ, s n = ∅ := by
    refine iInter_eq_empty_iff.2 fun x ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    refine ⟨n, fun hx ↦ hx ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hlim : Tendsto (fun n : ℕ ↦ ∫ x in s n, ‖x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa only [hinter, setIntegral_empty] using
      tendsto_setIntegral_of_antitone hs_meas hs_anti ⟨0, hint.integrableOn⟩
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim).2 ε hε).exists
  exact ⟨(n : ℝ) + 1, by positivity, hn⟩

/-- For any finite measure `μ` with finite second moment on a second-countable real normed group and
any `ε > 0`, there exists `R > 0` such that
`(TauCeti.wassersteinEDist 2 μ (ballTruncMeasure μ R)).toReal ^ 2 < ε`. -/
theorem exists_ballTruncMeasure_wassersteinEDist_two_sq_lt [SecondCountableTopology E]
    {μ : Measure E} [IsFiniteMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ R > 0, (TauCeti.wassersteinEDist 2 μ (ballTruncMeasure μ R)).toReal ^ 2 < ε := by
  obtain ⟨R, hR, hlt⟩ := exists_setIntegral_compl_ball_norm_sq_lt hμ hε
  exact ⟨R, hR, (wassersteinEDist_two_ballTruncMeasure_toReal_sq_le hμ R).trans_lt hlt⟩

end TailVanishing

end OpensMeasurableCoupling

end BallTruncCoupling

/-! ### 2. Finite measurable-partition quantization and coupling -/

section PartitionQuantization

section QuantizedWeights

variable {ι X : Type*} [MeasurableSpace X]

/-- Cell weight vector `(μ (Q i)).toReal` associated with a family of sets `Q : ι → Set X`. -/
def quantizedWeights (μ : Measure X) (Q : ι → Set X) (i : ι) : ℝ :=
  (μ (Q i)).toReal

/-- Definitional equation for `MeasureTheory.quantizedWeights`. -/
theorem quantizedWeights_def (μ : Measure X) (Q : ι → Set X) (i : ι) :
    quantizedWeights μ Q i = (μ (Q i)).toReal :=
  rfl

end QuantizedWeights

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X]

/-- Finite discrete quantization of a measure `μ` with respect to partition cells `Q : ι → Set X`
and representative centers `c : ι → X`, defined by `∑ i, μ (Q i) • Measure.dirac (c i)`. -/
def quantizedMeasure (μ : Measure X) (Q : ι → Set X) (c : ι → X) : Measure X :=
  ∑ i, μ (Q i) • Measure.dirac (c i)

/-- Definitional equation for `MeasureTheory.quantizedMeasure`. -/
theorem quantizedMeasure_def (μ : Measure X) (Q : ι → Set X) (c : ι → X) :
    quantizedMeasure μ Q c = ∑ i, μ (Q i) • Measure.dirac (c i) :=
  rfl

/-- Evaluation of `MeasureTheory.quantizedMeasure` on a measurable set. -/
theorem quantizedMeasure_apply (μ : Measure X) (Q : ι → Set X) (c : ι → X) {s : Set X}
    (hs : MeasurableSet s) :
    quantizedMeasure μ Q c s = ∑ i, μ (Q i) * s.indicator 1 (c i) := by
  rw [quantizedMeasure_def]
  simp only [sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]

/-- For a finite measure `μ`, `MeasureTheory.quantizedMeasure μ Q c` equals
`MeasureTheory.finiteProbMeasure c (quantizedWeights μ Q)`. -/
theorem quantizedMeasure_eq_finiteProbMeasure (μ : Measure X) [IsFiniteMeasure μ]
    (Q : ι → Set X) (c : ι → X) :
    quantizedMeasure μ Q c = finiteProbMeasure c (quantizedWeights μ Q) := by
  rw [quantizedMeasure_def, finiteProbMeasure_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [quantizedWeights_def, ENNReal.ofReal_toReal (measure_ne_top μ (Q i))]

/-- For a finite measure `μ`, `MeasureTheory.quantizedMeasure μ Q c` is a finite measure. -/
instance instIsFiniteMeasureQuantizedMeasure (μ : Measure X) [IsFiniteMeasure μ]
    (Q : ι → Set X) (c : ι → X) : IsFiniteMeasure (quantizedMeasure μ Q c) := by
  rw [quantizedMeasure_eq_finiteProbMeasure]
  infer_instance

/-- If `Q` is a finite measurable pairwise disjoint family covering a probability measure `μ`
almost everywhere, then `MeasureTheory.quantizedWeights μ Q` is a `MeasureTheory.IsWeightVec`. -/
theorem isWeightVec_quantizedWeights {μ : Measure X} [IsProbabilityMeasure μ]
    {Q : ι → Set X} (hQ_meas : ∀ i, MeasurableSet (Q i)) (hQ_disj : Pairwise (Disjoint on Q))
    (hQ_cover : μ (⋃ i, Q i)ᶜ = 0) :
    IsWeightVec (quantizedWeights μ Q) := by
  refine ⟨fun i ↦ ENNReal.toReal_nonneg, ?_⟩
  simp only [quantizedWeights_def]
  have hsum : ∑ i, μ (Q i) = μ (⋃ i, Q i) := by
    rw [← Set.biUnion_univ, ← Finset.coe_univ]
    symm
    simpa only [Finset.mem_coe] using
      measure_biUnion_finset (μ := μ) (s := Finset.univ) (f := Q)
        (fun i _ j _ hij ↦ hQ_disj hij) (fun i _ ↦ hQ_meas i)
  rw [← ENNReal.toReal_sum (fun i _ ↦ measure_ne_top μ (Q i)), hsum]
  have huniv : μ (⋃ i, Q i) = 1 := by
    rw [← measure_univ (μ := μ)]
    exact (prob_compl_eq_zero_iff (MeasurableSet.iUnion hQ_meas)).1 hQ_cover |> fun h ↦ by
      rw [h, measure_univ]
  rw [huniv, ENNReal.toReal_one]

/-- If `Q` is a finite measurable pairwise disjoint family covering a probability measure `μ`
almost everywhere, then `MeasureTheory.quantizedMeasure μ Q c` is a probability measure. -/
theorem isProbabilityMeasure_quantizedMeasure {μ : Measure X} [IsProbabilityMeasure μ]
    {Q : ι → Set X} (hQ_meas : ∀ i, MeasurableSet (Q i)) (hQ_disj : Pairwise (Disjoint on Q))
    (hQ_cover : μ (⋃ i, Q i)ᶜ = 0) (c : ι → X) :
    IsProbabilityMeasure (quantizedMeasure μ Q c) := by
  rw [quantizedMeasure_eq_finiteProbMeasure]
  exact isProbabilityMeasure_finiteProbMeasure c
    (isWeightVec_quantizedWeights hQ_meas hQ_disj hQ_cover)

section QuantizedMeasureIntegrals

variable [MeasurableSingletonClass X]

/-- Lebesgue integration against `MeasureTheory.quantizedMeasure μ Q c` for a finite measure `μ`. -/
@[simp, grind =]
theorem lintegral_quantizedMeasure (μ : Measure X) [IsFiniteMeasure μ] (Q : ι → Set X)
    (c : ι → X) (f : X → ℝ≥0∞) :
    ∫⁻ y, f y ∂quantizedMeasure μ Q c = ∑ i, μ (Q i) * f (c i) := by
  rw [quantizedMeasure_eq_finiteProbMeasure, lintegral_finiteProbMeasure]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [quantizedWeights_def, ENNReal.ofReal_toReal (measure_ne_top μ (Q i))]

/-- Every function into a seminormed additive group is integrable against
`MeasureTheory.quantizedMeasure μ Q c` for a finite measure `μ`. -/
@[simp, fun_prop]
theorem integrable_quantizedMeasure {F : Type*} [SeminormedAddCommGroup F] (μ : Measure X)
    [IsFiniteMeasure μ] (Q : ι → Set X) (c : ι → X) (f : X → F) :
    Integrable f (quantizedMeasure μ Q c) := by
  rw [quantizedMeasure_eq_finiteProbMeasure]
  exact integrable_finiteProbMeasure c (quantizedWeights μ Q) f

/-- Bochner integration against `MeasureTheory.quantizedMeasure μ Q c` for a finite measure `μ`. -/
theorem integral_quantizedMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (μ : Measure X) [IsFiniteMeasure μ] (Q : ι → Set X) (c : ι → X)
    (f : X → F) :
    ∫ y, f y ∂quantizedMeasure μ Q c = ∑ i, (μ (Q i)).toReal • f (c i) := by
  rw [quantizedMeasure_eq_finiteProbMeasure,
    integral_finiteProbMeasure c (w := quantizedWeights μ Q) (fun _ ↦ ENNReal.toReal_nonneg) f]
  rfl

end QuantizedMeasureIntegrals

/-- Every `MeasureTheory.quantizedMeasure μ Q c` of a finite measure `μ` on a nonempty pseudometric
space with open sets measurable has finite `p`-moment for every `p : ℝ≥0∞`. -/
theorem hasFiniteMoment_quantizedMeasure [PseudoMetricSpace X] [OpensMeasurableSpace X]
    [Nonempty X] (μ : Measure X) [IsFiniteMeasure μ] (p : ℝ≥0∞) (Q : ι → Set X) (c : ι → X) :
    TauCeti.HasFiniteMoment p (quantizedMeasure μ Q c) := by
  rw [quantizedMeasure_eq_finiteProbMeasure]
  exact hasFiniteMoment_finiteProbMeasure p c (quantizedWeights μ Q)

/-- Partition-quantization transport coupling `∑ i, (μ.restrict (Q i)).map (fun x ↦ (x, c i))`
moving each cell `Q i` onto its center `c i`. -/
def quantizationCoupling (μ : Measure X) (Q : ι → Set X) (c : ι → X) : Measure (X × X) :=
  ∑ i, (μ.restrict (Q i)).map fun x ↦ (x, c i)

/-- Definitional equation for `MeasureTheory.quantizationCoupling`. -/
theorem quantizationCoupling_def (μ : Measure X) (Q : ι → Set X) (c : ι → X) :
    quantizationCoupling μ Q c = ∑ i, (μ.restrict (Q i)).map fun x ↦ (x, c i) :=
  rfl

/-- For a finite measure `μ`, `MeasureTheory.quantizationCoupling μ Q c` is a finite measure. -/
instance instIsFiniteMeasureQuantizationCoupling (μ : Measure X) [IsFiniteMeasure μ]
    (Q : ι → Set X) (c : ι → X) : IsFiniteMeasure (quantizationCoupling μ Q c) := by
  refine ⟨?_⟩
  rw [quantizationCoupling_def, sum_apply]
  exact ENNReal.sum_lt_top.2 fun i _ ↦ measure_lt_top _ _

private lemma map_finset_sum_measure {α β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (s : Finset α) (μ : α → Measure β) {f : β → γ} (hf : Measurable f)
    (hfin : ∀ i ∈ s, IsFiniteMeasure (μ i)) :
    (∑ i ∈ s, μ i).map f = ∑ i ∈ s, (μ i).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
      have htfin : ∀ j ∈ t, IsFiniteMeasure (μ j) :=
        fun j hj ↦ hfin j (Finset.mem_insert_of_mem hj)
      have : IsFiniteMeasure (∑ j ∈ t, μ j) :=
        ⟨by
          rw [sum_apply]
          exact ENNReal.sum_lt_top.2 fun j hj ↦ (htfin j hj).measure_univ_lt_top⟩
      have : IsFiniteMeasure (μ i) := hfin i (Finset.mem_insert_self i t)
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Measure.map_add _ _ hf, ih htfin]

/-- If `Q` is a finite measurable pairwise disjoint family covering a finite measure `μ` almost
everywhere, then `MeasureTheory.quantizationCoupling μ Q c` is a `TauCeti.IsCoupling` between `μ`
and `MeasureTheory.quantizedMeasure μ Q c`. -/
theorem isCoupling_quantizationCoupling {μ : Measure X} [IsFiniteMeasure μ]
    {Q : ι → Set X} (hQ_meas : ∀ i, MeasurableSet (Q i)) (hQ_disj : Pairwise (Disjoint on Q))
    (hQ_cover : μ (⋃ i, Q i)ᶜ = 0) (c : ι → X) :
    TauCeti.IsCoupling (quantizationCoupling μ Q c) μ (quantizedMeasure μ Q c) := by
  have hfin : ∀ i ∈ (Finset.univ : Finset ι),
      IsFiniteMeasure ((μ.restrict (Q i)).map fun x ↦ (x, c i)) :=
    fun _ _ ↦ inferInstance
  constructor
  · rw [Measure.fst, quantizationCoupling_def,
      map_finset_sum_measure Finset.univ _ measurable_fst hfin]
    have hterm : ∀ i : ι,
        ((μ.restrict (Q i)).map fun x ↦ (x, c i)).map Prod.fst = μ.restrict (Q i) := fun i ↦ by
      have hphi : Measurable fun x : X ↦ (x, c i) := measurable_id.prodMk measurable_const
      rw [Measure.map_map measurable_fst hphi]
      exact Measure.map_id
    have hsum : ∑ i, μ.restrict (Q i) = μ.restrict (⋃ i, Q i) := by
      rw [Measure.restrict_iUnion hQ_disj hQ_meas, Measure.sum_fintype]
    simp_rw [hterm]
    rw [hsum]
    exact Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hQ_cover)
  · rw [Measure.snd, quantizationCoupling_def,
      map_finset_sum_measure Finset.univ _ measurable_snd hfin, quantizedMeasure_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hphi : Measurable fun x : X ↦ (x, c i) := measurable_id.prodMk measurable_const
    rw [Measure.map_map measurable_snd hphi,
      show Prod.snd ∘ (fun x : X ↦ (x, c i)) = fun _ ↦ c i from rfl,
      Measure.map_const, Measure.restrict_apply_univ]

section QuantizationBounds

variable [PseudoMetricSpace X] [OpensMeasurableSpace X] [MeasurableSingletonClass X]

omit [PseudoMetricSpace X] [OpensMeasurableSpace X] in
private theorem ae_snd_eq_map_restrict (μ : Measure X) (S : Set X) (c₀ : X) :
    ∀ᵐ z : X × X ∂((μ.restrict S).map fun x ↦ (x, c₀)), z.2 = c₀ := by
  refine ae_iff.2 ?_
  have hmeas : MeasurableSet (Prod.snd ⁻¹' ({c₀}ᶜ : Set X) : Set (X × X)) :=
    measurable_snd (measurableSet_singleton c₀).compl
  have hphi : Measurable fun x : X ↦ (x, c₀) := measurable_id.prodMk measurable_const
  rw [show {z : X × X | ¬z.2 = c₀} = Prod.snd ⁻¹' ({c₀}ᶜ : Set X) from rfl,
    Measure.map_apply hphi hmeas,
    show (fun x : X ↦ (x, c₀)) ⁻¹' (Prod.snd ⁻¹' ({c₀}ᶜ : Set X)) = ∅ by ext x; simp,
    measure_empty]

omit [PseudoMetricSpace X] [OpensMeasurableSpace X] [MeasurableSingletonClass X] in
private theorem ae_mem_map_restrict {μ : Measure X} {S : Set X} (hS : MeasurableSet S)
    (c₀ : X) :
    ∀ᵐ z : X × X ∂((μ.restrict S).map fun x ↦ (x, c₀)), z.1 ∈ S := by
  refine ae_iff.2 ?_
  have hmeas : MeasurableSet (Prod.fst ⁻¹' Sᶜ : Set (X × X)) := measurable_fst hS.compl
  have hphi : Measurable fun x : X ↦ (x, c₀) := measurable_id.prodMk measurable_const
  rw [show {z : X × X | ¬z.1 ∈ S} = Prod.fst ⁻¹' Sᶜ from rfl,
    Measure.map_apply hphi hmeas,
    show (fun x : X ↦ (x, c₀)) ⁻¹' (Prod.fst ⁻¹' Sᶜ) = Sᶜ from rfl,
    Measure.restrict_apply hS.compl, compl_inter_self, measure_empty]

omit [MeasurableSingletonClass X] in
private theorem integrable_dist_sq_fst (μ : Measure X) {S : Set X} (c₀ : X)
    (hS : IntegrableOn (fun x ↦ dist x c₀ ^ 2) S μ) :
    Integrable (fun z : X × X ↦ dist z.1 c₀ ^ 2) ((μ.restrict S).map fun x ↦ (x, c₀)) := by
  have hg : AEStronglyMeasurable (fun z : X × X ↦ dist z.1 c₀ ^ 2)
      ((μ.restrict S).map fun x ↦ (x, c₀)) :=
    (((continuous_id.dist continuous_const).pow 2).measurable.comp
      measurable_fst).aestronglyMeasurable
  exact (integrable_map_measure hg (measurable_id.prodMk measurable_const).aemeasurable).2 hS

/-- If `x ↦ dist x c₀ ^ 2` is integrable on `S` against `μ`, then `(x, y) ↦ dist x y ^ 2` is
integrable against `(μ.restrict S).map (fun x ↦ (x, c₀))`. -/
theorem integrable_dist_sq_map_restrict_of_integrableOn {μ : Measure X} {S : Set X} {c₀ : X}
    (hS : IntegrableOn (fun x ↦ dist x c₀ ^ 2) S μ) :
    Integrable (fun z : X × X ↦ dist z.1 z.2 ^ 2)
      ((μ.restrict S).map fun x ↦ (x, c₀)) := by
  refine (integrable_dist_sq_fst μ c₀ hS).congr ?_
  filter_upwards [ae_snd_eq_map_restrict μ S c₀] with z hz
  rw [hz]

/-- Cell transport identity equating `∫ z, dist z.1 z.2 ^ 2 ∂((μ.restrict S).map (fun x ↦ (x, c₀)))`
with `∫ x in S, dist x c₀ ^ 2 ∂μ`. -/
theorem integral_dist_sq_map_restrict (μ : Measure X) (S : Set X) (c₀ : X) :
    ∫ z : X × X, dist z.1 z.2 ^ 2 ∂((μ.restrict S).map fun x ↦ (x, c₀)) =
      ∫ x in S, dist x c₀ ^ 2 ∂μ := by
  have hae : (fun z : X × X ↦ dist z.1 z.2 ^ 2) =ᵐ[(μ.restrict S).map fun x ↦ (x, c₀)]
      fun z : X × X ↦ dist z.1 c₀ ^ 2 :=
    (ae_snd_eq_map_restrict μ S c₀).mono fun z hz ↦ by dsimp only; rw [hz]
  have hg : AEStronglyMeasurable (fun z : X × X ↦ dist z.1 c₀ ^ 2)
      ((μ.restrict S).map fun x ↦ (x, c₀)) :=
    (((continuous_id.dist continuous_const).pow 2).measurable.comp
      measurable_fst).aestronglyMeasurable
  have hphi : Measurable fun x : X ↦ (x, c₀) := measurable_id.prodMk measurable_const
  rw [integral_congr_ae hae, integral_map hphi.aemeasurable hg]

/-- If `S` is a measurable set and `dist x c₀ ≤ δ` for all `x ∈ S`, then `(x, y) ↦ dist x y ^ 2`
is integrable against `(μ.restrict S).map (fun x ↦ (x, c₀))` for any finite measure `μ`. -/
theorem integrable_dist_sq_map_restrict {μ : Measure X} [IsFiniteMeasure μ] {S : Set X}
    (hS : MeasurableSet S) {c₀ : X} {δ : ℝ} (hbound : ∀ x ∈ S, dist x c₀ ≤ δ) :
    Integrable (fun z : X × X ↦ dist z.1 z.2 ^ 2)
      ((μ.restrict S).map fun x ↦ (x, c₀)) := by
  refine integrable_dist_sq_map_restrict_of_integrableOn ?_
  refine (integrableOn_const (C := δ ^ 2) (hs := measure_ne_top μ S)).mono'
    ((continuous_id.dist continuous_const).pow 2).measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hS] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ dist_nonneg (hbound x hx) 2

/-- If `S` is a measurable set and `dist x c₀ ≤ δ` for all `x ∈ S`, then for any finite measure
`μ`, `∫ z, dist z.1 z.2 ^ 2 ∂((μ.restrict S).map (fun x ↦ (x, c₀))) ≤ (μ S).toReal * δ ^ 2`. -/
theorem integral_dist_sq_map_restrict_le {μ : Measure X} [IsFiniteMeasure μ] {S : Set X}
    (hS : MeasurableSet S) {c₀ : X} {δ : ℝ} (hbound : ∀ x ∈ S, dist x c₀ ≤ δ) :
    ∫ z : X × X, dist z.1 z.2 ^ 2 ∂((μ.restrict S).map fun x ↦ (x, c₀)) ≤
      (μ S).toReal * δ ^ 2 := by
  rw [integral_dist_sq_map_restrict]
  have hint : IntegrableOn (fun x ↦ dist x c₀ ^ 2) S μ := by
    refine (integrableOn_const (C := δ ^ 2) (hs := measure_ne_top μ S)).mono'
      ((continuous_id.dist continuous_const).pow 2).measurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hS] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ dist_nonneg (hbound x hx) 2
  calc
    ∫ x in S, dist x c₀ ^ 2 ∂μ
        ≤ ∫ _ in S, δ ^ 2 ∂μ :=
          setIntegral_mono_on hint (integrableOn_const (hs := measure_ne_top μ S)) hS
            fun x hx ↦ pow_le_pow_left₀ dist_nonneg (hbound x hx) 2
    _ = (μ S).toReal * δ ^ 2 := by simp [Measure.real_def]

private theorem aemeasurable_edist_quantizationCoupling (μ : Measure X) (Q : ι → Set X)
    (c : ι → X) :
    AEMeasurable (fun z : X × X ↦ edist z.1 z.2) (quantizationCoupling μ Q c) := by
  classical
  rw [quantizationCoupling_def]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [aemeasurable_zero_measure]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, aemeasurable_add_measure_iff]
      refine ⟨?_, ih⟩
      have hae : (fun z : X × X ↦ edist z.1 z.2) =ᵐ[(μ.restrict (Q i)).map fun x ↦ (x, c i)]
          fun z : X × X ↦ edist z.1 (c i) :=
        (ae_snd_eq_map_restrict μ (Q i) (c i)).mono fun z hz ↦ by dsimp only; rw [hz]
      exact ((measurable_edist_left (x := c i)).comp measurable_fst).aemeasurable.congr hae.symm

private theorem lintegral_quantizationCoupling_edist_rpow (μ : Measure X) (Q : ι → Set X)
    (c : ι → X) (q : ℝ) :
    ∫⁻ z : X × X, edist z.1 z.2 ^ q ∂quantizationCoupling μ Q c =
      ∑ i, ∫⁻ x in Q i, edist x (c i) ^ q ∂μ := by
  rw [quantizationCoupling_def, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hae : (fun z : X × X ↦ edist z.1 z.2 ^ q) =ᵐ[(μ.restrict (Q i)).map fun x ↦ (x, c i)]
      fun z : X × X ↦ edist z.1 (c i) ^ q :=
    (ae_snd_eq_map_restrict μ (Q i) (c i)).mono fun z hz ↦ by dsimp only; rw [hz]
  have hm : Measurable fun z : X × X ↦ edist z.1 (c i) ^ q :=
    ((measurable_edist_left (x := c i)).comp measurable_fst).pow_const q
  have hphi : Measurable fun x : X ↦ (x, c i) := measurable_id.prodMk measurable_const
  rw [lintegral_congr_ae hae, lintegral_map hm hphi]

/-- Cellwise `p`-Wasserstein upper bound (`0 < p < ∞`) for finite measurable-partition
quantization of any finite measure `μ`. -/
theorem wassersteinEDist_quantizedMeasure_rpow_le {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {μ : Measure X} [IsFiniteMeasure μ] {Q : ι → Set X} (hQ_meas : ∀ i, MeasurableSet (Q i))
    (hQ_disj : Pairwise (Disjoint on Q)) (hQ_cover : μ (⋃ i, Q i)ᶜ = 0) (c : ι → X) :
    TauCeti.wassersteinEDist p μ (quantizedMeasure μ Q c) ^ p.toReal ≤
      ∑ i, ∫⁻ x in Q i, edist x (c i) ^ p.toReal ∂μ := by
  have hπ := isCoupling_quantizationCoupling hQ_meas hQ_disj hQ_cover c
  calc
    TauCeti.wassersteinEDist p μ (quantizedMeasure μ Q c) ^ p.toReal
        ≤ eLpNorm (fun z : X × X ↦ edist z.1 z.2) p (quantizationCoupling μ Q c) ^ p.toReal :=
          ENNReal.rpow_le_rpow (TauCeti.wassersteinEDist_le hπ p) ENNReal.toReal_nonneg
    _ = ∫⁻ z : X × X, edist z.1 z.2 ^ p.toReal ∂quantizationCoupling μ Q c :=
          TauCeti.eLpNorm_rpow_eq_lintegral hp0 hp (aemeasurable_edist_quantizationCoupling μ Q c)
    _ = ∑ i, ∫⁻ x in Q i, edist x (c i) ^ p.toReal ∂μ :=
          lintegral_quantizationCoupling_edist_rpow μ Q c p.toReal

/-- Uniform `p`-Wasserstein bound (for all `p : ℝ≥0∞`) when each partition cell `Q i` lies within
radius `δ` of its center `c i`. -/
theorem wassersteinEDist_quantizedMeasure_le (p : ℝ≥0∞) {μ : Measure X} [IsProbabilityMeasure μ]
    {Q : ι → Set X} (hQ_meas : ∀ i, MeasurableSet (Q i)) (hQ_disj : Pairwise (Disjoint on Q))
    (hQ_cover : μ (⋃ i, Q i)ᶜ = 0) {c : ι → X} {δ : ℝ}
    (hbound : ∀ i, ∀ x ∈ Q i, dist x (c i) ≤ δ) :
    TauCeti.wassersteinEDist p μ (quantizedMeasure μ Q c) ≤ ENNReal.ofReal δ := by
  have hπ := isCoupling_quantizationCoupling hQ_meas hQ_disj hQ_cover c
  have hprob_π : IsProbabilityMeasure (quantizationCoupling μ Q c) := hπ.isProbabilityMeasure
  have hae : ∀ᵐ z : X × X ∂quantizationCoupling μ Q c, edist z.1 z.2 ≤ ENNReal.ofReal δ := by
    rw [quantizationCoupling_def, ae_finsetSum_measure_iff]
    intro i _
    filter_upwards [ae_mem_map_restrict (μ := μ) (hQ_meas i) (c i),
      ae_snd_eq_map_restrict μ (Q i) (c i)] with z hz1 hz2
    rw [hz2, edist_dist]
    exact ENNReal.ofReal_le_ofReal (hbound i z.1 hz1)
  have hmono : eLpNorm (fun z : X × X ↦ edist z.1 z.2) p (quantizationCoupling μ Q c) ≤
      eLpNorm (fun _ : X × X ↦ ENNReal.ofReal δ) p (quantizationCoupling μ Q c) :=
    eLpNorm_mono_eNorm_ae (aemeasurable_edist_quantizationCoupling μ Q c).aestronglyMeasurable
      (hae.mono fun z hz ↦ by simpa using hz)
  refine (TauCeti.wassersteinEDist_le hπ p).trans (hmono.trans ?_)
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [eLpNorm_exponent_zero aestronglyMeasurable_const]
  · rw [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero _), measure_univ]
    simp

/-- Cellwise quadratic (`p = 2`) Wasserstein bound for partition quantization under cellwise
square-integrability. -/
theorem wassersteinEDist_two_quantizedMeasure_toReal_sq_le_of_integrableOn {μ : Measure X}
    [IsFiniteMeasure μ] {Q : ι → Set X} (hQ_meas : ∀ i, MeasurableSet (Q i))
    (hQ_disj : Pairwise (Disjoint on Q)) (hQ_cover : μ (⋃ i, Q i)ᶜ = 0) {c : ι → X}
    (hQ_int : ∀ i, IntegrableOn (fun x ↦ dist x (c i) ^ 2) (Q i) μ) :
    (TauCeti.wassersteinEDist 2 μ (quantizedMeasure μ Q c)).toReal ^ 2 ≤
      ∑ i, ∫ x in Q i, dist x (c i) ^ 2 ∂μ := by
  have hle := wassersteinEDist_quantizedMeasure_rpow_le two_ne_zero ENNReal.ofNat_ne_top
    hQ_meas hQ_disj hQ_cover c
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hle
  have hcell : ∀ i, ∫⁻ x in Q i, edist x (c i) ^ (2 : ℕ) ∂μ =
      ENNReal.ofReal (∫ x in Q i, dist x (c i) ^ 2 ∂μ) := fun i ↦ by
    rw [ofReal_integral_eq_lintegral_ofReal (hQ_int i) (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine setLIntegral_congr_fun (hQ_meas i) fun x _ ↦ ?_
    rw [edist_dist, ENNReal.ofReal_pow dist_nonneg]
  simp_rw [hcell, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ setIntegral_nonneg (hQ_meas i)
    fun _ _ ↦ sq_nonneg _)] at hle
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦
    setIntegral_nonneg (hQ_meas i) fun _ _ ↦ sq_nonneg _)] at hreal

/-- Cellwise quadratic (`p = 2`) Wasserstein bound for partition quantization of any finite measure
with finite second moment. -/
theorem wassersteinEDist_two_quantizedMeasure_toReal_sq_le {μ : Measure X} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) {Q : ι → Set X} (hQ_meas : ∀ i, MeasurableSet (Q i))
    (hQ_disj : Pairwise (Disjoint on Q)) (hQ_cover : μ (⋃ i, Q i)ᶜ = 0) (c : ι → X) :
    (TauCeti.wassersteinEDist 2 μ (quantizedMeasure μ Q c)).toReal ^ 2 ≤
      ∑ i, ∫ x in Q i, dist x (c i) ^ 2 ∂μ := by
  refine wassersteinEDist_two_quantizedMeasure_toReal_sq_le_of_integrableOn hQ_meas hQ_disj
    hQ_cover fun i ↦ ?_
  have hint : Integrable (fun x ↦ dist x (c i) ^ 2) μ := by
    simpa only [Real.rpow_two] using
      integrable_dist_rpow_of_hasFiniteMoment hμ zero_le_two (by simp) (c i)
  exact hint.integrableOn

/-- Uniform quadratic (`p = 2`) Wasserstein bound
`(W₂(μ, quantizedMeasure μ Q c)).toReal ^ 2 ≤ δ ^ 2` when every partition cell `Q i` lies within
radius `δ` of its center `c i`. -/
theorem wassersteinEDist_two_quantizedMeasure_toReal_sq_le_sq {μ : Measure X}
    [IsProbabilityMeasure μ] {Q : ι → Set X} (hQ_meas : ∀ i, MeasurableSet (Q i))
    (hQ_disj : Pairwise (Disjoint on Q)) (hQ_cover : μ (⋃ i, Q i)ᶜ = 0) {c : ι → X} {δ : ℝ}
    (hbound : ∀ i, ∀ x ∈ Q i, dist x (c i) ≤ δ) :
    (TauCeti.wassersteinEDist 2 μ (quantizedMeasure μ Q c)).toReal ^ 2 ≤ δ ^ 2 := by
  have hne : (⋃ i, Q i).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp [h] at hQ_cover
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 hx₀
  have hδ : 0 ≤ δ := dist_nonneg.trans (hbound i₀ x₀ hi₀)
  have hw := wassersteinEDist_quantizedMeasure_le 2 hQ_meas hQ_disj hQ_cover hbound
  have hreal : (TauCeti.wassersteinEDist 2 μ (quantizedMeasure μ Q c)).toReal ≤ δ :=
    ENNReal.toReal_le_of_le_ofReal hδ hw
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg hreal 2

end QuantizationBounds

section QuadraticFormPerturbation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- Quantitative quadratic-form perturbation bound for partition quantization on any real inner
product space `E`: if every cell `Q i` has radius at most `δ` around `c i` and norm bound `R`,
then `|∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ - ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂quantizedMeasure μ Q c|` is at most
`(2 * R * δ + δ ^ 2) * ‖x‖ ^ 2`. -/
theorem abs_integral_inner_sq_sub_quantizedMeasure_le {μ : Measure E} [IsProbabilityMeasure μ]
    {Q : ι → Set E} (hQ_meas : ∀ i, MeasurableSet (Q i)) (hQ_disj : Pairwise (Disjoint on Q))
    (hQ_cover : μ (⋃ i, Q i)ᶜ = 0) {c : ι → E} {R δ : ℝ}
    (hR : ∀ i, ∀ y ∈ Q i, ‖y‖ ≤ R) (hδ : ∀ i, ∀ y ∈ Q i, ‖y - c i‖ ≤ δ) (x : E) :
    |∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ - ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂quantizedMeasure μ Q c| ≤
      (2 * R * δ + δ ^ 2) * ‖x‖ ^ 2 := by
  have hne : (⋃ i, Q i).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp [h] at hQ_cover
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 hy₀
  have hR0 : 0 ≤ R := (norm_nonneg y₀).trans (hR i₀ y₀ hi₀)
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ i₀ y₀ hi₀)
  have hcell_int : ∀ i, IntegrableOn (fun y : E ↦ ⟪x, y⟫_ℝ ^ 2) (Q i) μ := fun i ↦ by
    refine (integrableOn_const (C := (‖x‖ * R) ^ 2) (hs := measure_ne_top μ (Q i))).mono'
      ((continuous_const.inner continuous_id).pow 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (hQ_meas i)] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hxy : |⟪x, y⟫_ℝ| ≤ ‖x‖ * R :=
      (abs_real_inner_le_norm x y).trans (mul_le_mul_of_nonneg_left (hR i y hy) (norm_nonneg x))
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hxy 2
  have hμ_split : ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ = ∑ i, ∫ y in Q i, ⟪x, y⟫_ℝ ^ 2 ∂μ := by
    have hres : μ.restrict (⋃ i, Q i) = μ :=
      Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hQ_cover)
    calc
      ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ = ∫ y in ⋃ i, Q i, ⟪x, y⟫_ℝ ^ 2 ∂μ := by rw [hres]
      _ = ∑ i, ∫ y in Q i, ⟪x, y⟫_ℝ ^ 2 ∂μ :=
        integral_iUnion_fintype hQ_meas hQ_disj hcell_int
  have hq_split : ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂quantizedMeasure μ Q c =
      ∑ i, ∫ y in Q i, ⟪x, c i⟫_ℝ ^ 2 ∂μ := by
    rw [integral_quantizedMeasure]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Measure.real_def, smul_eq_mul]
  have hcell_bound : ∀ i,
      |∫ y in Q i, ⟪x, y⟫_ℝ ^ 2 ∂μ - ∫ y in Q i, ⟪x, c i⟫_ℝ ^ 2 ∂μ| ≤
        (μ (Q i)).toReal * ((2 * R * δ + δ ^ 2) * ‖x‖ ^ 2) := fun i ↦ by
    have hc_int : IntegrableOn (fun _ : E ↦ ⟪x, c i⟫_ℝ ^ 2) (Q i) μ :=
      integrableOn_const (hs := measure_ne_top μ (Q i))
    rw [← integral_sub (hcell_int i) hc_int, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ y ∈ Q i, ‖⟪x, y⟫_ℝ ^ 2 - ⟪x, c i⟫_ℝ ^ 2‖ ≤ (2 * R * δ + δ ^ 2) * ‖x‖ ^ 2 := by
      intro y hy
      have hci : ‖c i‖ ≤ R + δ := by
        calc
          ‖c i‖ = ‖y - (y - c i)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖y‖ + ‖y - c i‖ := norm_sub_le y (y - c i)
          _ ≤ R + δ := add_le_add (hR i y hy) (hδ i y hy)
      have hdiff_id : ⟪x, y⟫_ℝ ^ 2 - ⟪x, c i⟫_ℝ ^ 2 =
          ⟪x, y - c i⟫_ℝ * (⟪x, y⟫_ℝ + ⟪x, c i⟫_ℝ) := by
        rw [inner_sub_right]
        ring
      have h1 : |⟪x, y - c i⟫_ℝ| ≤ δ * ‖x‖ :=
        (abs_real_inner_le_norm x (y - c i)).trans
          (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hδ i y hy) (norm_nonneg x))
      have h2 : |⟪x, y⟫_ℝ + ⟪x, c i⟫_ℝ| ≤ (2 * R + δ) * ‖x‖ := by
        calc
          |⟪x, y⟫_ℝ + ⟪x, c i⟫_ℝ|
              ≤ |⟪x, y⟫_ℝ| + |⟪x, c i⟫_ℝ| := abs_add_le _ _
          _ ≤ ‖x‖ * ‖y‖ + ‖x‖ * ‖c i‖ :=
                add_le_add (abs_real_inner_le_norm x y) (abs_real_inner_le_norm x (c i))
          _ ≤ ‖x‖ * R + ‖x‖ * (R + δ) := by gcongr; exact hR i y hy
          _ = (2 * R + δ) * ‖x‖ := by ring
      rw [Real.norm_eq_abs, hdiff_id, abs_mul]
      calc
        |⟪x, y - c i⟫_ℝ| * |⟪x, y⟫_ℝ + ⟪x, c i⟫_ℝ|
            ≤ (δ * ‖x‖) * ((2 * R + δ) * ‖x‖) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = (2 * R * δ + δ ^ 2) * ‖x‖ ^ 2 := by ring
    have hdiff_int : IntegrableOn (fun y : E ↦ ‖⟪x, y⟫_ℝ ^ 2 - ⟪x, c i⟫_ℝ ^ 2‖) (Q i) μ :=
      ((hcell_int i).sub hc_int).norm
    calc
      ∫ y in Q i, ‖⟪x, y⟫_ℝ ^ 2 - ⟪x, c i⟫_ℝ ^ 2‖ ∂μ
          ≤ ∫ _ in Q i, (2 * R * δ + δ ^ 2) * ‖x‖ ^ 2 ∂μ :=
            setIntegral_mono_on hdiff_int
              (integrableOn_const (hs := measure_ne_top μ (Q i))) (hQ_meas i) hpt
      _ = (μ (Q i)).toReal * ((2 * R * δ + δ ^ 2) * ‖x‖ ^ 2) := by simp [Measure.real_def]
  have hw := isWeightVec_quantizedWeights hQ_meas hQ_disj hQ_cover
  calc
    |∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ - ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂quantizedMeasure μ Q c|
        = |∑ i, (∫ y in Q i, ⟪x, y⟫_ℝ ^ 2 ∂μ - ∫ y in Q i, ⟪x, c i⟫_ℝ ^ 2 ∂μ)| := by
          rw [hμ_split, hq_split, Finset.sum_sub_distrib]
    _ ≤ ∑ i, |∫ y in Q i, ⟪x, y⟫_ℝ ^ 2 ∂μ - ∫ y in Q i, ⟪x, c i⟫_ℝ ^ 2 ∂μ| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (μ (Q i)).toReal * ((2 * R * δ + δ ^ 2) * ‖x‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hcell_bound i
    _ = (∑ i, quantizedWeights μ Q i) * ((2 * R * δ + δ ^ 2) * ‖x‖ ^ 2) := by
          rw [← Finset.sum_mul]
          rfl
    _ = (2 * R * δ + δ ^ 2) * ‖x‖ ^ 2 := by rw [hw.sum_eq_one, one_mul]

end QuadraticFormPerturbation

end PartitionQuantization

/-! ### 3. Non-vacuity witnesses on $\mathbb{R}$ -/

section Witnesses

/-- Equal-weight two-point probability measure `(1/2) δ₀ + (1/2) δ₂` on `ℝ`. -/
def halfDiracZeroTwo : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 2

/-- Definitional equation for `MeasureTheory.halfDiracZeroTwo`. -/
theorem halfDiracZeroTwo_def :
    halfDiracZeroTwo = (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 2 :=
  rfl

private theorem two_inv_add_two_inv : ((2 : ℝ≥0∞)⁻¹) + ((2 : ℝ≥0∞)⁻¹) = 1 := by
  simpa only [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)

private theorem integral_halfDiracZeroTwo {f : ℝ → ℝ} :
    ∫ x, f x ∂halfDiracZeroTwo = (2 : ℝ)⁻¹ * f 0 + (2 : ℝ)⁻¹ * f 2 := by
  rw [halfDiracZeroTwo_def,
    integral_add_measure ((integrable_dirac (eNorm_lt_top)).smul_measure (by simp))
      ((integrable_dirac (eNorm_lt_top)).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul]
  norm_num

/-- **Active ball-truncation witness on `ℝ`.** For `halfDiracZeroTwo = (1/2) δ₀ + (1/2) δ₂`,
truncation at radius `R = 1` produces `Measure.dirac 0` at `W₂`-distance `√2` with exact tail
energy `2`, while truncation at radius `R = 3` leaves `halfDiracZeroTwo` unchanged with strictly
smaller tail energy `0`. -/
theorem exists_ballTruncMeasure_real_witness :
    IsProbabilityMeasure halfDiracZeroTwo ∧
      TauCeti.HasFiniteMoment 2 halfDiracZeroTwo ∧
      ballTruncMeasure halfDiracZeroTwo 1 = Measure.dirac 0 ∧
      (TauCeti.wassersteinEDist 2 halfDiracZeroTwo (ballTruncMeasure halfDiracZeroTwo 1)).toReal =
        Real.sqrt 2 ∧
      ∫ x in (Metric.ball (0 : ℝ) 1)ᶜ, ‖x‖ ^ 2 ∂halfDiracZeroTwo = 2 ∧
      ballTruncMeasure halfDiracZeroTwo 3 = halfDiracZeroTwo ∧
      ∫ x in (Metric.ball (0 : ℝ) 3)ᶜ, ‖x‖ ^ 2 ∂halfDiracZeroTwo <
        ∫ x in (Metric.ball (0 : ℝ) 1)ᶜ, ‖x‖ ^ 2 ∂halfDiracZeroTwo := by
  classical
  have hprob : IsProbabilityMeasure halfDiracZeroTwo := by
    refine ⟨?_⟩
    simp [halfDiracZeroTwo_def, two_inv_add_two_inv]
  have hmom : TauCeti.HasFiniteMoment 2 halfDiracZeroTwo := by
    have hfin : IsFiniteMeasure ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (2 : ℝ)) :=
      Measure.smul_finite _ (by simp)
    rw [halfDiracZeroTwo_def]
    exact ((TauCeti.hasFiniteMoment_dirac 2 0).smul_measure (by simp)).add_measure
      ((TauCeti.hasFiniteMoment_dirac 2 2).smul_measure (by simp))
  have htrunc1 : ballTruncMeasure halfDiracZeroTwo 1 = Measure.dirac 0 := by
    rw [ballTruncMeasure_def, halfDiracZeroTwo_def]
    have h0_mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) 1 := by simp
    have h2_not : (2 : ℝ) ∉ Metric.ball (0 : ℝ) 1 := by norm_num [Metric.mem_ball]
    have hres : ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℝ) +
          (2 : ℝ≥0∞)⁻¹ • Measure.dirac (2 : ℝ)).restrict (Metric.ball (0 : ℝ) 1) =
        (2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℝ) := by
      rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
        restrict_dirac, restrict_dirac,
        ite_eq_left h0_mem, ite_eq_right h2_not, smul_zero, add_zero]
    have hcompl : ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℝ) +
          (2 : ℝ≥0∞)⁻¹ • Measure.dirac (2 : ℝ)) (Metric.ball (0 : ℝ) 1)ᶜ = (2 : ℝ≥0∞)⁻¹ := by
      simp [add_apply, smul_apply, Measure.dirac_apply' _ measurableSet_ball.compl,
        h0_mem, h2_not]
    rw [hres, hcompl, ← add_smul, two_inv_add_two_inv, one_smul]
  have hdist1 : (TauCeti.wassersteinEDist 2 halfDiracZeroTwo
      (ballTruncMeasure halfDiracZeroTwo 1)).toReal = Real.sqrt 2 := by
    rw [htrunc1, TauCeti.wassersteinEDist_dirac_right measurable_edist]
    have hpow : (eLpNorm (fun x : ℝ ↦ edist x 0) 2 halfDiracZeroTwo) ^ (2 : ℝ) =
        ENNReal.ofReal 2 := by
      have hm : AEMeasurable (fun x : ℝ ↦ edist x (0 : ℝ)) halfDiracZeroTwo :=
        (measurable_id.edist measurable_const).aemeasurable
      have hlp := TauCeti.eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top hm
      simp only [ENNReal.toReal_ofNat] at hlp
      rw [hlp]
      have hsq : ∫ x : ℝ, x ^ 2 ∂halfDiracZeroTwo = 2 := by
        rw [integral_halfDiracZeroTwo]
        norm_num
      have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2) halfDiracZeroTwo := by
        have h := integrable_dist_rpow_of_hasFiniteMoment hmom zero_le_two (by simp) (0 : ℝ)
        simpa only [dist_zero_right, Real.rpow_two, Real.norm_eq_abs, sq_abs] using h
      have hlhs : ∫⁻ x : ℝ, edist x 0 ^ (2 : ℝ) ∂halfDiracZeroTwo =
          ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂halfDiracZeroTwo := by
        refine lintegral_congr fun x ↦ ?_
        rw [edist_dist, Real.dist_eq, sub_zero, ENNReal.rpow_two,
          ← ENNReal.ofReal_pow (abs_nonneg x), sq_abs]
      rw [hlhs, ← ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun _ ↦ sq_nonneg _),
        hsq]
    have hto := congrArg ENNReal.toReal hpow
    rw [ENNReal.rpow_two, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_two] at hto
    rw [← hto, Real.sqrt_sq ENNReal.toReal_nonneg]
  have htail1 : ∫ x in (Metric.ball (0 : ℝ) 1)ᶜ, ‖x‖ ^ 2 ∂halfDiracZeroTwo = 2 := by
    have h0_mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) 1 := by simp
    have h2_not : (2 : ℝ) ∉ Metric.ball (0 : ℝ) 1 := by norm_num [Metric.mem_ball]
    have hres : halfDiracZeroTwo.restrict (Metric.ball (0 : ℝ) 1)ᶜ =
        (2 : ℝ≥0∞)⁻¹ • Measure.dirac (2 : ℝ) := by
      rw [halfDiracZeroTwo_def, Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
        restrict_dirac, restrict_dirac,
        ite_eq_right (notMem_compl_iff.2 h0_mem), ite_eq_left (mem_compl h2_not),
        smul_zero, zero_add]
    rw [hres, integral_smul_measure, integral_dirac, smul_eq_mul]
    norm_num
  have htrunc3 : ballTruncMeasure halfDiracZeroTwo 3 = halfDiracZeroTwo := by
    rw [ballTruncMeasure_def, halfDiracZeroTwo_def]
    have h0_mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) 3 := by norm_num [Metric.mem_ball]
    have h2_mem : (2 : ℝ) ∈ Metric.ball (0 : ℝ) 3 := by norm_num [Metric.mem_ball]
    have hres : ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℝ) +
          (2 : ℝ≥0∞)⁻¹ • Measure.dirac (2 : ℝ)).restrict (Metric.ball (0 : ℝ) 3) =
        (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 2 := by
      rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
        restrict_dirac, restrict_dirac,
        ite_eq_left h0_mem, ite_eq_left h2_mem]
    have hcompl : ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℝ) +
          (2 : ℝ≥0∞)⁻¹ • Measure.dirac (2 : ℝ)) (Metric.ball (0 : ℝ) 3)ᶜ = 0 := by
      simp [add_apply, smul_apply, Measure.dirac_apply' _ measurableSet_ball.compl,
        h0_mem, h2_mem]
    rw [hres, hcompl, zero_smul, add_zero]
  have htail3 : ∫ x in (Metric.ball (0 : ℝ) 3)ᶜ, ‖x‖ ^ 2 ∂halfDiracZeroTwo = 0 := by
    have h0_mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) 3 := by norm_num [Metric.mem_ball]
    have h2_mem : (2 : ℝ) ∈ Metric.ball (0 : ℝ) 3 := by norm_num [Metric.mem_ball]
    have hres : halfDiracZeroTwo.restrict (Metric.ball (0 : ℝ) 3)ᶜ = 0 := by
      rw [halfDiracZeroTwo_def, Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
        restrict_dirac, restrict_dirac,
        ite_eq_right (notMem_compl_iff.2 h0_mem), ite_eq_right (notMem_compl_iff.2 h2_mem),
        smul_zero, add_zero]
    rw [hres, integral_zero_measure]
  refine ⟨hprob, hmom, htrunc1, hdist1, htail1, htrunc3, ?_⟩
  rw [htail1, htail3]
  norm_num

/-- Uniform probability measure on `[0, 2) ⊂ ℝ`. -/
def uniformIcoTwo : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Ico (0 : ℝ) 2)

/-- Definitional equation for `MeasureTheory.uniformIcoTwo`. -/
theorem uniformIcoTwo_def :
    uniformIcoTwo = (2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Ico (0 : ℝ) 2) :=
  rfl

/-- **Active partition-quantization witness on `ℝ`.** Quantizing `uniformIcoTwo` (the uniform law
on `[0, 2)`) over the `Fin 2` partition `[0, 1), [1, 2)` with centers `0, 1` yields the equal
mixture `(1/2) δ₀ + (1/2) δ₁ ≠ uniformIcoTwo` at `W₂`-distance at most `1`. -/
theorem exists_quantizedMeasure_finTwo_witness :
    let Q : Fin 2 → Set ℝ := fun i ↦ if i = 0 then Set.Ico 0 1 else Set.Ico 1 2
    let c : Fin 2 → ℝ := fun i ↦ (i : ℝ)
    IsProbabilityMeasure uniformIcoTwo ∧
      (∀ i, MeasurableSet (Q i)) ∧
      Pairwise (Disjoint on Q) ∧
      uniformIcoTwo (⋃ i, Q i)ᶜ = 0 ∧
      IsProbabilityMeasure (quantizedMeasure uniformIcoTwo Q c) ∧
      TauCeti.IsCoupling (quantizationCoupling uniformIcoTwo Q c)
        uniformIcoTwo (quantizedMeasure uniformIcoTwo Q c) ∧
      quantizedMeasure uniformIcoTwo Q c =
        (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1 ∧
      quantizedMeasure uniformIcoTwo Q c ≠ uniformIcoTwo ∧
      (TauCeti.wassersteinEDist 2 uniformIcoTwo
        (quantizedMeasure uniformIcoTwo Q c)).toReal ≤ 1 := by
  intro Q c
  have hprob : IsProbabilityMeasure uniformIcoTwo := by
    refine ⟨?_⟩
    rw [uniformIcoTwo_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      Real.volume_Ico, sub_zero, ENNReal.ofReal_ofNat, ENNReal.inv_mul_cancel (by simp) (by simp)]
  have hQ_meas : ∀ i, MeasurableSet (Q i) := fun i ↦ by
    fin_cases i <;> exact measurableSet_Ico
  have hQ_disj : Pairwise (Disjoint on Q) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact Set.disjoint_left.2 fun x hx1 hx2 ↦ by
        simp only [Q] at hx1 hx2
        linarith [hx1.2, hx2.1]
    · exact Set.disjoint_left.2 fun x hx1 hx2 ↦ by
        simp only [Q] at hx1 hx2
        linarith [hx1.1, hx2.2]
    · exact (hij rfl).elim
  have hunion : (⋃ i, Q i) = Set.Ico (0 : ℝ) 2 := by
    ext x
    simp only [mem_iUnion, Fin.exists_fin_two, Q, ↓reduceIte, Fin.isValue,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, mem_Ico]
    constructor
    · rintro (⟨h0, h1⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
    · rintro ⟨h0, h2⟩
      by_cases hx : x < 1
      · exact Or.inl ⟨h0, hx⟩
      · exact Or.inr ⟨not_lt.1 hx, h2⟩
  have hQ_cover : uniformIcoTwo (⋃ i, Q i)ᶜ = 0 := by
    rw [hunion, uniformIcoTwo_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Ico.compl, compl_inter_self, measure_empty, mul_zero]
  have hq_eq : quantizedMeasure uniformIcoTwo Q c =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1 := by
    have h0 : uniformIcoTwo (Q 0) = (2 : ℝ≥0∞)⁻¹ := by
      simp [Q, uniformIcoTwo_def, smul_apply, Measure.restrict_apply measurableSet_Ico,
        Set.inter_eq_left.2 (Set.Ico_subset_Ico_right (by norm_num : (1 : ℝ) ≤ 2)),
        Real.volume_Ico]
    have h1 : uniformIcoTwo (Q 1) = (2 : ℝ≥0∞)⁻¹ := by
      simp [Q, uniformIcoTwo_def, smul_apply, Measure.restrict_apply measurableSet_Ico,
        Set.inter_eq_left.2 (Set.Ico_subset_Ico_left (by norm_num : (0 : ℝ) ≤ 1)),
        Real.volume_Ico]
      norm_num
    rw [quantizedMeasure_def, Fin.sum_univ_two, h0, h1]
    simp [c]
  have hne : quantizedMeasure uniformIcoTwo Q c ≠ uniformIcoTwo := by
    intro heq
    have h0 := congrArg (fun ν : Measure ℝ ↦ ν {0}) heq
    rw [hq_eq] at h0
    have hlhs : ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℝ) +
        (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : ℝ)) {0} = (2 : ℝ≥0∞)⁻¹ := by
      simp [add_apply, smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]
    have hrhs : uniformIcoTwo {0} = 0 := by
      rw [uniformIcoTwo_def, smul_apply, smul_eq_mul,
        Measure.restrict_apply (measurableSet_singleton _)]
      have hsub : {(0 : ℝ)} ∩ Set.Ico (0 : ℝ) 2 ⊆ {(0 : ℝ)} := inter_subset_left
      rw [measure_mono_null hsub (Real.volume_singleton), mul_zero]
    rw [hlhs, hrhs] at h0
    simp at h0
  have hbound : ∀ i, ∀ x ∈ Q i, dist x (c i) ≤ 1 := fun i x hx ↦ by
    fin_cases i
    · simp only [Q] at hx
      simp only [c, Nat.cast_zero, Real.dist_eq, sub_zero]
      rw [abs_of_nonneg hx.1]
      exact hx.2.le
    · simp only [Q] at hx
      simp only [c, Nat.cast_one, Real.dist_eq]
      rw [abs_of_nonneg (sub_nonneg.2 hx.1)]
      linarith [hx.2]
  have hw := wassersteinEDist_quantizedMeasure_le 2 hQ_meas hQ_disj hQ_cover hbound
  refine ⟨hprob, hQ_meas, hQ_disj, hQ_cover,
    isProbabilityMeasure_quantizedMeasure hQ_meas hQ_disj hQ_cover c,
    isCoupling_quantizationCoupling hQ_meas hQ_disj hQ_cover c, hq_eq, hne,
    ENNReal.toReal_le_of_le_ofReal zero_le_one hw⟩

end Witnesses

end MeasureTheory
