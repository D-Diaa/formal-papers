module

public import PaperLib.Analysis.Spectral.HausdorffContinuity.Basic
public import PaperLib.Analysis.Spectral.Reflectionless.LastDecay
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-!
# Time-Averaged Return Probabilities, Correlation Dimensions, and Strichartz–Last Bounds

This module formalizes time-averaged quantum return probabilities for Borel measures on `ℝ`,
projection-valued measures, and bounded operators on complex Hilbert spaces, together with
generalized `q`-fractal dimensions, the Strichartz–Last return-probability bounds, and the
Barbaroux–Combes–Montcho–Holschneider correlation-dimension identities.

## Main declarations

- Return probabilities (`PaperLib.MeasureTheory.Measure`, `PaperLib.ProjValMeasure`,
  `PaperLib.ContinuousLinearMap`): `PaperLib.MeasureTheory.Measure.returnProbability`,
  `PaperLib.ProjValMeasure.returnProbability`, `PaperLib.ContinuousLinearMap.returnProbability`,
  and their spectral/continuity bridges `PaperLib.ProjValMeasure.returnProbability_eq_diag`,
  `PaperLib.ContinuousLinearMap.continuous_returnProbability`,
  `PaperLib.ContinuousLinearMap.returnProbability_eq_realSpectralPVM`,
  `PaperLib.ContinuousLinearMap.returnProbability_eq_diag_realSpectralPVM`.
- Generalized `q`-fractal dimensions (`PaperLib.MeasureTheory.Measure`): `generalizedMoment`,
  `lowerGeneralizedDim`, `upperGeneralizedDim`, `lowerGeneralizedDim_le_upperGeneralizedDim`,
  `generalizedMoment_two_eq`, `generalizedMoment_two_mul_nat_le`,
  `lowerGeneralizedDim_two_nonneg`, `upperGeneralizedDim_two_le_one`.
- Strichartz–Last bounds (`PaperLib.MeasureTheory.Measure`, `PaperLib.ProjValMeasure`,
  `PaperLib.ContinuousLinearMap`):
  `PaperLib.MeasureTheory.Measure.IsUniformHolder.exists_returnProbability_lt`,
  `PaperLib.MeasureTheory.Measure.isUniformHolder_half_of_returnProbability_lt`, and
  PVM/operator analogues.
- Correlation-dimension identities and separation witnesses (`PaperLib.MeasureTheory.Measure`,
  `PaperLib.ProjValMeasure`, `PaperLib.ContinuousLinearMap`):
  `liminf_log_returnProbability_div_log`, `limsup_log_returnProbability_div_log`,
  `forall_liminf_rpow_mul_returnProbability_eq_zero_iff`,
  `forall_limsup_rpow_mul_returnProbability_eq_top_iff`, `returnProbability_dirac_zero`,
  `lowerGeneralizedDim_two_dirac_zero`, `isUniformHolder_one_volume_restrict_Icc`,
  `lowerGeneralizedDim_two_volume_restrict_Icc`.
-/

public section

noncomputable section

open MeasureTheory Metric Filter Set Topology
open scoped InnerProductSpace ENNReal NNReal

/-! ### 1. Time-averaged return probability for measures, PVMs, and bounded operators -/

namespace PaperLib.MeasureTheory.Measure

open _root_.MeasureTheory _root_.MeasureTheory.Measure

/-- The time-averaged return probability `W_μ(t) = t⁻¹ ∫_0^t ‖measureFourier μ s‖² ds`. -/
def returnProbability (μ : Measure ℝ) (t : ℝ) : ℝ :=
  t⁻¹ * ∫ s in (0 : ℝ)..t, ‖Reflectionless.measureFourier μ s‖ ^ 2

/-- Definitional formula for `PaperLib.MeasureTheory.Measure.returnProbability`. -/
theorem returnProbability_def (μ : Measure ℝ) (t : ℝ) :
    returnProbability μ t = t⁻¹ * ∫ s in (0 : ℝ)..t, ‖Reflectionless.measureFourier μ s‖ ^ 2 :=
  (rfl)

@[simp, grind =] theorem returnProbability_zero_measure (t : ℝ) :
    returnProbability (0 : Measure ℝ) t = 0 := by
  simp [returnProbability_def, Reflectionless.measureFourier_def]

/-- For `0 ≤ t`, the time-averaged return probability `returnProbability μ t` is nonnegative. -/
theorem returnProbability_nonneg (μ : Measure ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ returnProbability μ t :=
  mul_nonneg (inv_nonneg.2 ht) (intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _)

/-- For finite `μ` and `0 < t`, `returnProbability μ t ≤ (μ Set.univ).toReal ^ 2`. -/
theorem returnProbability_le_sq_univ (μ : Measure ℝ) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t) :
    returnProbability μ t ≤ (μ Set.univ).toReal ^ 2 := by
  have hint : IntervalIntegrable (fun s : ℝ ↦ ‖Reflectionless.measureFourier μ s‖ ^ 2) volume 0 t :=
    ((Reflectionless.continuous_measureFourier μ).norm.pow 2).intervalIntegrable 0 t
  refine (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ht.le hint
    intervalIntegrable_const fun s _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (Reflectionless.norm_measureFourier_le μ s) 2) (inv_nonneg.2 ht.le)).trans_eq ?_
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ ht.ne', one_mul]

/-- For a finite Borel measure `μ` on `ℝ`, `returnProbability μ` is continuous on `(0, ∞)`. -/
theorem continuousOn_returnProbability_Ioi (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ContinuousOn (returnProbability μ) (Ioi 0) :=
  (continuousOn_id.inv₀ fun _ ht ↦ ne_of_gt ht).mul ((intervalIntegral.continuous_primitive
    (fun a b ↦ ((Reflectionless.continuous_measureFourier μ).norm.pow 2).intervalIntegrable a b)
    0).continuousOn)

end PaperLib.MeasureTheory.Measure

namespace PaperLib.ProjValMeasure

open TauCeti TauCeti.ProjValMeasure PaperLib.MeasureTheory.Measure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The time-averaged quantum return probability
`W_ψ^P(t) = t⁻¹ ∫_0^t ‖⟪ψ, pvmUnitaryGroup P (-s) ψ⟫_ℂ‖² ds` of `ψ : H` under `P`. -/
def returnProbability (P : ProjValMeasure ℝ H) (ψ : H) (t : ℝ) : ℝ :=
  t⁻¹ * ∫ s in (0 : ℝ)..t, ‖⟪ψ, pvmUnitaryGroup P (-s) ψ⟫_ℂ‖ ^ 2

/-- Definitional formula for `PaperLib.ProjValMeasure.returnProbability`. -/
theorem returnProbability_def (P : ProjValMeasure ℝ H) (ψ : H) (t : ℝ) :
    returnProbability P ψ t = t⁻¹ * ∫ s in (0 : ℝ)..t, ‖⟪ψ, pvmUnitaryGroup P (-s) ψ⟫_ℂ‖ ^ 2 :=
  (rfl)

/-- `⟪ψ, pvmUnitaryGroup P (-s) ψ⟫_ℂ` equals the Fourier transform of `P.diag ψ` at `s`. -/
theorem inner_pvmUnitaryGroup_neg_eq_measureFourier (P : ProjValMeasure ℝ H) (ψ : H) (s : ℝ) :
    ⟪ψ, pvmUnitaryGroup P (-s) ψ⟫_ℂ = Reflectionless.measureFourier (P.diag ψ) s := by
  rw [pvmUnitaryGroup_apply, ← P.integral_diag_eq_inner_integral, Reflectionless.measureFourier_def]
  exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ by
    rw [expISymbol_apply]; congr 1; push_cast; ring)

@[simp, grind =] theorem returnProbability_eq_diag (P : ProjValMeasure ℝ H) (ψ : H) (t : ℝ) :
    returnProbability P ψ t = PaperLib.MeasureTheory.Measure.returnProbability (P.diag ψ) t := by
  simp_rw [returnProbability_def, PaperLib.MeasureTheory.Measure.returnProbability_def,
    inner_pvmUnitaryGroup_neg_eq_measureFourier P ψ]

end PaperLib.ProjValMeasure

namespace PaperLib.ContinuousLinearMap

open PaperLib.ProjValMeasure PaperLib.MeasureTheory.Measure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The time-averaged quantum return probability
`W_ψ^T(t) = t⁻¹ ∫_0^t ‖⟪ψ, exp ((-i s) • T) ψ⟫_ℂ‖² ds` of `ψ : H` under `T : H →L[ℂ] H`. -/
def returnProbability (T : H →L[ℂ] H) (ψ : H) (t : ℝ) : ℝ :=
  t⁻¹ * ∫ s in (0 : ℝ)..t, ‖⟪ψ, NormedSpace.exp ((-Complex.I * (s : ℂ)) • T) ψ⟫_ℂ‖ ^ 2

/-- Definitional formula for `PaperLib.ContinuousLinearMap.returnProbability`. -/
theorem returnProbability_def (T : H →L[ℂ] H) (ψ : H) (t : ℝ) :
    returnProbability T ψ t =
      t⁻¹ * ∫ s in (0 : ℝ)..t, ‖⟪ψ, NormedSpace.exp ((-Complex.I * (s : ℂ)) • T) ψ⟫_ℂ‖ ^ 2 := (rfl)

/-- Joint continuity of `(T, ψ) ↦ returnProbability T ψ t` on `(H →L[ℂ] H) × H`. -/
theorem continuous_returnProbability (t : ℝ) :
    Continuous fun p : (H →L[ℂ] H) × H ↦ returnProbability p.1 p.2 t := by
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  have hsmul : Continuous fun q : ((H →L[ℂ] H) × H) × ℝ ↦ (-Complex.I * (q.2 : ℂ)) • q.1.1 :=
    (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).smul
      (continuous_fst.comp continuous_fst)
  have happ : Continuous fun q : ((H →L[ℂ] H) × H) × ℝ ↦
      NormedSpace.exp ((-Complex.I * (q.2 : ℂ)) • q.1.1) q.1.2 :=
    isBoundedBilinearMap_apply.continuous.comp
      ((NormedSpace.exp_continuous.comp hsmul).prodMk (continuous_snd.comp continuous_fst))
  have hunc : Continuous (Function.uncurry fun (p : (H →L[ℂ] H) × H) (s : ℝ) ↦
      ‖⟪p.2, NormedSpace.exp ((-Complex.I * (s : ℂ)) • p.1) p.2⟫_ℂ‖ ^ 2) :=
    ((continuous_snd.comp continuous_fst).inner happ).norm.pow 2
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hunc 0 t)

/-- Continuity of `T ↦ returnProbability T ψ t` in the operator `T`. -/
theorem continuous_returnProbability_left (ψ : H) (t : ℝ) :
    Continuous fun T : H →L[ℂ] H ↦ returnProbability T ψ t :=
  (continuous_returnProbability t).comp (continuous_id.prodMk continuous_const)

/-- Continuity of `ψ ↦ returnProbability T ψ t` in the state vector `ψ`. -/
theorem continuous_returnProbability_right (T : H →L[ℂ] H) (t : ℝ) :
    Continuous fun ψ : H ↦ returnProbability T ψ t :=
  (continuous_returnProbability t).comp (continuous_const.prodMk continuous_id)

/-- For self-adjoint `T`, `exp ((-i s) • T)` agrees with `(T.realSpectralPVM hT).integral` of
`expISymbol (-s)`. -/
theorem exp_neg_I_smul_eq_pvmUnitaryGroup (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (s : ℝ) :
    NormedSpace.exp ((-Complex.I * (s : ℂ)) • T) =
      (T.realSpectralPVM hT).integral (TauCeti.ProjValMeasure.expISymbol (-s)) := by
  have := hT.isStarNormal
  have hN : IsStarNormal ((-Complex.I * (s : ℂ)) • T) := inferInstance
  have hcont : ContinuousOn (fun z : ℂ ↦ Complex.exp ((-Complex.I * (s : ℂ)) • z))
      (spectrum ℂ T) :=
    (by fun_prop : Continuous fun z : ℂ ↦ Complex.exp ((-Complex.I * (s : ℂ)) • z)).continuousOn
  rw [T.integral_realSpectralPVM hT, ← CFC.complex_exp_eq_normedSpace_exp hN,
    ← cfc_comp_smul (-Complex.I * (s : ℂ)) Complex.exp T Complex.continuous_exp.continuousOn,
    ← T.borelCalculus_ofContinuousMap_domRestrict
      (fun z : ℂ ↦ Complex.exp ((-Complex.I * (s : ℂ)) • z)) hcont]
  congr 1; ext z
  rw [TauCeti.BoundedBorelFunction.compStarAlgHom'_apply,
    TauCeti.ProjValMeasure.expISymbol_apply, TauCeti.BoundedBorelFunction.ofContinuousMap_apply]
  change Complex.exp ((-Complex.I * (s : ℂ)) • (z : ℂ)) =
    Complex.exp (Complex.I * ((-s : ℝ) : ℂ) * ((z : ℂ).re : ℂ))
  rw [smul_eq_mul, ← hT.mem_spectrum_eq_re z.2]; congr 1; push_cast; ring

/-- For self-adjoint `T`, `returnProbability T ψ t` equals `(T.realSpectralPVM hT)`'s quantum
return probability. -/
theorem returnProbability_eq_realSpectralPVM (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (ψ : H)
    (t : ℝ) :
    returnProbability T ψ t =
      PaperLib.ProjValMeasure.returnProbability (T.realSpectralPVM hT) ψ t := by
  simp_rw [returnProbability_def, PaperLib.ProjValMeasure.returnProbability_def,
    TauCeti.ProjValMeasure.pvmUnitaryGroup_apply, exp_neg_I_smul_eq_pvmUnitaryGroup T hT]

/-- For self-adjoint `T`, `returnProbability T ψ t` equals the diagonal spectral measure return
probability. -/
theorem returnProbability_eq_diag_realSpectralPVM (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (ψ : H)
    (t : ℝ) :
    returnProbability T ψ t =
      PaperLib.MeasureTheory.Measure.returnProbability ((T.realSpectralPVM hT).diag ψ) t := by
  rw [returnProbability_eq_realSpectralPVM T hT, PaperLib.ProjValMeasure.returnProbability_eq_diag]

end PaperLib.ContinuousLinearMap

/-! ### 2. Generalized `q`-fractal dimensions and correlation integral -/

namespace PaperLib.MeasureTheory.Measure

open _root_.MeasureTheory _root_.MeasureTheory.Measure

/-- The generalized `q`-moment `∫⁻ x in μ.support, μ(B(x, ε))^{q - 1} dμ(x)`. -/
def generalizedMoment (μ : Measure ℝ) (q ε : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in μ.support, (μ (Metric.ball x ε)) ^ (q - 1) ∂μ

/-- Definitional formula for `PaperLib.MeasureTheory.Measure.generalizedMoment`. -/
theorem generalizedMoment_def (μ : Measure ℝ) (q ε : ℝ) :
    generalizedMoment μ q ε = ∫⁻ x in μ.support, (μ (Metric.ball x ε)) ^ (q - 1) ∂μ := (rfl)

/-- The lower `q`-generalized fractal dimension `D_μ^-(q)` in `EReal`. -/
def lowerGeneralizedDim (μ : Measure ℝ) (q : ℝ) : EReal :=
  Filter.liminf
    (fun ε : ℝ ↦ (((q - 1) * Real.log ε)⁻¹ : EReal) * ENNReal.log (generalizedMoment μ q ε))
    (𝓝[>] 0)

/-- Definitional formula for `PaperLib.MeasureTheory.Measure.lowerGeneralizedDim`. -/
theorem lowerGeneralizedDim_def (μ : Measure ℝ) (q : ℝ) :
    lowerGeneralizedDim μ q =
      Filter.liminf
        (fun ε : ℝ ↦ (((q - 1) * Real.log ε)⁻¹ : EReal) * ENNReal.log (generalizedMoment μ q ε))
        (𝓝[>] 0) := (rfl)

/-- The upper `q`-generalized fractal dimension `D_μ^+(q)` in `EReal`. -/
def upperGeneralizedDim (μ : Measure ℝ) (q : ℝ) : EReal :=
  Filter.limsup
    (fun ε : ℝ ↦ (((q - 1) * Real.log ε)⁻¹ : EReal) * ENNReal.log (generalizedMoment μ q ε))
    (𝓝[>] 0)

/-- Definitional formula for `PaperLib.MeasureTheory.Measure.upperGeneralizedDim`. -/
theorem upperGeneralizedDim_def (μ : Measure ℝ) (q : ℝ) :
    upperGeneralizedDim μ q =
      Filter.limsup
        (fun ε : ℝ ↦ (((q - 1) * Real.log ε)⁻¹ : EReal) * ENNReal.log (generalizedMoment μ q ε))
        (𝓝[>] 0) := (rfl)

/-- For every Borel measure `μ` on `ℝ` and `q : ℝ`, `D_μ^-(q) ≤ D_μ^+(q)`. -/
theorem lowerGeneralizedDim_le_upperGeneralizedDim (μ : Measure ℝ) (q : ℝ) :
    lowerGeneralizedDim μ q ≤ upperGeneralizedDim μ q := liminf_le_limsup

private lemma measurable_measure_ball (μ : Measure ℝ) [IsFiniteMeasure μ] (ε : ℝ) :
    Measurable fun x : ℝ ↦ μ (Metric.ball x ε) := by
  rcases le_or_gt ε 0 with hε | hε
  · simp [Metric.ball_eq_empty.2 hε]
  · have hdiff (x : ℝ) : Ioo (x - ε) (x + ε) = Iio (x + ε) \ Iic (x - ε) := by
      ext y; simp only [mem_Ioo, Set.mem_sdiff, mem_Iio, mem_Iic, not_le]; exact and_comm
    have hball (x : ℝ) : μ (Metric.ball x ε) =
        ENNReal.ofReal ((μ (Iio (x + ε))).toReal - (μ (Iic (x - ε))).toReal) := by
      rw [Real.ball_eq_Ioo, hdiff x,
        measure_sdiff (Iic_subset_Iio.2 (by linarith)) measurableSet_Iic.nullMeasurableSet
          (measure_ne_top μ _),
        ← ENNReal.toReal_sub_of_le (measure_mono (Iic_subset_Iio.2 (by linarith)))
          (measure_ne_top μ _),
        ENNReal.ofReal_toReal (ENNReal.sub_ne_top (measure_ne_top μ _))]
    have hm1 : Monotone fun x : ℝ ↦ (μ (Iio (x + ε))).toReal := fun _ _ hxy ↦
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Iio_subset_Iio (by linarith)))
    have hm2 : Monotone fun x : ℝ ↦ (μ (Iic (x - ε))).toReal := fun _ _ hxy ↦
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Iic_subset_Iic.2 (by linarith)))
    simp_rw [hball]; exact ENNReal.measurable_ofReal.comp (hm1.measurable.sub hm2.measurable)

private lemma integrable_measure_ball_toReal (μ : Measure ℝ) [IsFiniteMeasure μ] (ε : ℝ) :
    Integrable (fun x : ℝ ↦ (μ (Metric.ball x ε)).toReal) μ :=
  (integrable_const (μ Set.univ).toReal).mono'
    (ENNReal.measurable_toReal.comp (measurable_measure_ball μ ε)).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      change ‖(μ (Metric.ball x ε)).toReal‖ ≤ (μ Set.univ).toReal
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono (measure_ne_top μ Set.univ) (measure_mono (subset_univ _)))

/-- At `q = 2`, `generalizedMoment μ 2 ε = ∫⁻ x, μ (Metric.ball x ε) ∂μ`. -/
theorem generalizedMoment_two_eq (μ : Measure ℝ) (ε : ℝ) :
    generalizedMoment μ 2 ε = ∫⁻ x, μ (Metric.ball x ε) ∂μ := by
  rw [generalizedMoment_def, show (2 : ℝ) - 1 = 1 by norm_num]; simp_rw [ENNReal.rpow_one]
  rw [setLIntegral_congr (ae_eq_univ.2 μ.measure_compl_support), setLIntegral_univ]

/-- For a finite Borel measure `μ` on `ℝ`, `generalizedMoment μ 2 ε ≠ ⊤`. -/
theorem generalizedMoment_two_ne_top (μ : Measure ℝ) [IsFiniteMeasure μ] (ε : ℝ) :
    generalizedMoment μ 2 ε ≠ ⊤ := by
  rw [generalizedMoment_two_eq μ ε]
  refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun _ ↦ measure_mono (subset_univ _)) ?_)
  rw [lintegral_const]; exact ENNReal.mul_lt_top (measure_lt_top μ _) (measure_lt_top μ _)

/-- Bochner-integral bridge for `(generalizedMoment μ 2 ε).toReal`. -/
theorem generalizedMoment_two_toReal_eq_bochner (μ : Measure ℝ) [IsFiniteMeasure μ] (ε : ℝ) :
    (generalizedMoment μ 2 ε).toReal = ∫ x, (μ (Metric.ball x ε)).toReal ∂μ := by
  rw [generalizedMoment_two_eq μ ε,
    integral_toReal (measurable_measure_ball μ ε).aemeasurable
      (Eventually.of_forall fun _ ↦ measure_lt_top μ _)]

/-- Product-measure representation:
`generalizedMoment μ 2 ε = (μ.prod μ) {p | |p.1 - p.2| < ε}`. -/
theorem generalizedMoment_two_eq_prod (μ : Measure ℝ) [IsFiniteMeasure μ] (ε : ℝ) :
    generalizedMoment μ 2 ε = (μ.prod μ) {p : ℝ × ℝ | |p.1 - p.2| < ε} := by
  have hopen : IsOpen {p : ℝ × ℝ | |p.1 - p.2| < ε} :=
    isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_snd)) continuous_const
  rw [generalizedMoment_two_eq μ ε, Measure.prod_apply hopen.measurableSet]
  refine lintegral_congr fun x ↦ congrArg μ ?_
  ext y; simp [Metric.mem_ball, Real.dist_eq, abs_sub_comm]

private def gridCell (r : ℝ) (m : ℤ) : Set ℝ := Ico ((m : ℝ) * r) (((m : ℝ) + 1) * r)

private lemma mem_gridCell_iff {r : ℝ} (hr : 0 < r) {m : ℤ} {x : ℝ} :
    x ∈ gridCell r m ↔ ⌊x / r⌋ = m := by
  rw [gridCell, mem_Ico, ← le_div_iff₀ hr, ← div_lt_iff₀ hr, Int.floor_eq_iff]

private lemma pairwise_disjoint_gridCell {r : ℝ} (hr : 0 < r) :
    Pairwise fun m n : ℤ ↦ Disjoint (gridCell r m) (gridCell r n) := by
  intro m n hmn; rw [Set.disjoint_left]; intro x hxm hxn
  exact hmn (((mem_gridCell_iff hr).1 hxm).symm.trans ((mem_gridCell_iff hr).1 hxn))

private lemma hasSum_measure_gridCell (μ : Measure ℝ) [IsFiniteMeasure μ] {r : ℝ} (hr : 0 < r) :
    HasSum (fun m : ℤ ↦ (μ (gridCell r m)).toReal) (μ Set.univ).toReal := by
  have hunion : (⋃ m : ℤ, gridCell r m) = Set.univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]; exact ⟨⌊x / r⌋, (mem_gridCell_iff hr).2 rfl⟩
  have hmeas : μ Set.univ = ∑' m : ℤ, μ (gridCell r m) :=
    hunion ▸ measure_iUnion (pairwise_disjoint_gridCell hr) fun _ ↦ measurableSet_Ico
  have hsumm : Summable fun m : ℤ ↦ (μ (gridCell r m)).toReal :=
    ENNReal.summable_toReal (hmeas ▸ measure_ne_top μ Set.univ)
  rw [hmeas, ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top μ _]; exact hsumm.hasSum

private lemma summable_sq_gridCell (μ : Measure ℝ) [IsFiniteMeasure μ] {r : ℝ} (hr : 0 < r) :
    Summable fun m : ℤ ↦ (μ (gridCell r m)).toReal ^ 2 :=
  Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun _ ↦ by
      rw [sq]; exact mul_le_mul_of_nonneg_right
        (ENNReal.toReal_mono (measure_ne_top μ Set.univ) (measure_mono (subset_univ _)))
        ENNReal.toReal_nonneg)
    ((hasSum_measure_gridCell μ hr).summable.mul_left (μ Set.univ).toReal)

private lemma tsum_sq_gridCell_le_generalizedMoment (μ : Measure ℝ) [IsFiniteMeasure μ]
    {r : ℝ} (hr : 0 < r) :
    ∑' m : ℤ, (μ (gridCell r m)).toReal ^ 2 ≤ (generalizedMoment μ 2 r).toReal := by
  have hdisj : Pairwise fun m n : ℤ ↦
      Disjoint (gridCell r m ×ˢ gridCell r m) (gridCell r n ×ˢ gridCell r n) := by
    intro m n hmn; rw [Set.disjoint_left]; rintro ⟨_, _⟩ ⟨hxm, _⟩ ⟨hxn, _⟩
    exact Set.disjoint_left.1 (pairwise_disjoint_gridCell hr hmn) hxm hxn
  have hsub : (⋃ m : ℤ, gridCell r m ×ˢ gridCell r m) ⊆ {p : ℝ × ℝ | |p.1 - p.2| < r} := by
    rintro ⟨x, y⟩ hxy; obtain ⟨m, hxm, hym⟩ := mem_iUnion.1 hxy
    have hx1 := hxm.1; have hx2 := hxm.2; have hy1 := hym.1; have hy2 := hym.2
    change |x - y| < r; exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hle_enn : (∑' m : ℤ, (μ (gridCell r m)) ^ 2) ≤ generalizedMoment μ 2 r := by
    simp_rw [sq, ← Measure.prod_prod]
    rw [← measure_iUnion hdisj fun _ ↦ measurableSet_Ico.prod measurableSet_Ico,
      generalizedMoment_two_eq_prod μ r]
    exact measure_mono hsub
  have hle_real := ENNReal.toReal_mono (generalizedMoment_two_ne_top μ r) hle_enn
  rwa [ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.pow_ne_top (measure_ne_top μ _),
    show (fun m : ℤ ↦ ((μ (gridCell r m)) ^ 2).toReal) = fun m : ℤ ↦ (μ (gridCell r m)).toReal ^ 2
      from funext fun m ↦ ENNReal.toReal_pow _ 2] at hle_real

/-- For nonzero finite `μ` and `0 < ε`, `0 < (generalizedMoment μ 2 ε).toReal`. -/
theorem generalizedMoment_two_toReal_pos {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {ε : ℝ} (hε : 0 < ε) : 0 < (generalizedMoment μ 2 ε).toReal := by
  have huniv : 0 < (μ Set.univ).toReal :=
    ENNReal.toReal_pos (mt Measure.measure_univ_eq_zero.1 hμ) (measure_ne_top μ Set.univ)
  have hhas := hasSum_measure_gridCell μ hε
  obtain ⟨m₀, hm₀⟩ : ∃ m : ℤ, 0 < (μ (gridCell ε m)).toReal := by
    by_contra! hle
    have h0 (m : ℤ) : (μ (gridCell ε m)).toReal = 0 := le_antisymm (hle m) ENNReal.toReal_nonneg
    have hz : HasSum (fun m : ℤ ↦ (μ (gridCell ε m)).toReal) 0 := by
      simpa only [h0] using (hasSum_zero : HasSum (fun _ : ℤ ↦ (0 : ℝ)) 0)
    linarith [hhas.unique hz]
  exact lt_of_lt_of_le (lt_of_lt_of_le (sq_pos_of_pos hm₀)
    ((summable_sq_gridCell μ hε).le_tsum m₀ fun _ _ ↦ sq_nonneg _))
    (tsum_sq_gridCell_le_generalizedMoment μ hε)

/-- Grid Cauchy–Schwarz doubling inequality: for `M : ℕ` and `r > 0`,
`(generalizedMoment μ 2 (M * r)).toReal ≤ (2 * M + 1) * (generalizedMoment μ 2 r).toReal`. -/
theorem generalizedMoment_two_mul_nat_le (μ : Measure ℝ) [IsFiniteMeasure μ] (M : ℕ)
    {r : ℝ} (hr : 0 < r) :
    (generalizedMoment μ 2 ((M : ℝ) * r)).toReal ≤
      (2 * (M : ℝ) + 1) * (generalizedMoment μ 2 r).toReal := by
  let a : ℤ → ℝ := fun m ↦ (μ (gridCell r m)).toReal
  have ha_nn (m : ℤ) : 0 ≤ a m := ENNReal.toReal_nonneg
  have ha_sq : Summable fun m : ℤ ↦ a m ^ 2 := summable_sq_gridCell μ hr
  let J : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hcov : {p : ℝ × ℝ | |p.1 - p.2| < (M : ℝ) * r} ⊆
      ⋃ j ∈ J, ⋃ m : ℤ, gridCell r m ×ˢ gridCell r (m + j) := by
    rintro ⟨x, y⟩ hxy; change |x - y| < (M : ℝ) * r at hxy
    let m : ℤ := ⌊x / r⌋; let n : ℤ := ⌊y / r⌋
    have hxm : x ∈ gridCell r m := (mem_gridCell_iff hr).2 rfl
    have hyn : y ∈ gridCell r n := (mem_gridCell_iff hr).2 rfl
    have hx1 := hxm.1; have hx2 := hxm.2; have hy1 := hyn.1; have hy2 := hyn.2
    obtain ⟨hl, hu⟩ := abs_lt.1 hxy
    have h1 : (n - m : ℤ) < (M : ℤ) + 1 := by
      exact_mod_cast (mul_lt_mul_iff_left₀ hr).1
        (show ((n - m : ℤ) : ℝ) * r < ((M : ℤ) + 1 : ℝ) * r by push_cast; linarith)
    have h2 : -(M : ℤ) - 1 < (n - m : ℤ) := by
      exact_mod_cast (mul_lt_mul_iff_left₀ hr).1
        (show ((-(M : ℤ) - 1 : ℝ)) * r < ((n - m : ℤ) : ℝ) * r by push_cast; linarith)
    have hjJ : n - m ∈ J := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    exact mem_biUnion hjJ (mem_iUnion.2 ⟨m, hxm, by simpa [add_sub_cancel] using hyn⟩)
  have hshift_le (j : ℤ) :
      ((μ.prod μ) (⋃ m : ℤ, gridCell r m ×ˢ gridCell r (m + j))).toReal ≤ ∑' m : ℤ, a m ^ 2 := by
    have hsub_enn : (μ.prod μ) (⋃ m : ℤ, gridCell r m ×ˢ gridCell r (m + j)) ≤
        ∑' m : ℤ, (μ (gridCell r m)) * (μ (gridCell r (m + j))) :=
      (measure_iUnion_le _).trans_eq (tsum_congr fun _ ↦ Measure.prod_prod _ _)
    have hterm_le (m : ℤ) : a m * a (m + j) ≤ (1 / 2 : ℝ) * (a m ^ 2 + a (m + j) ^ 2) := by
      nlinarith [sq_nonneg (a m - a (m + j))]
    have ha_shift_sq : Summable fun m : ℤ ↦ a (m + j) ^ 2 := (Equiv.addRight j).summable_iff.2 ha_sq
    have htsum_eq : (∑' m : ℤ, a (m + j) ^ 2) = ∑' m : ℤ, a m ^ 2 :=
      (Equiv.addRight j).tsum_eq fun m ↦ a m ^ 2
    have hprod_sum : Summable fun m : ℤ ↦ a m * a (m + j) :=
      Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (ha_nn m) (ha_nn _)) hterm_le
        ((ha_sq.add ha_shift_sq).mul_left (1 / 2 : ℝ))
    have hprod_le : (∑' m : ℤ, a m * a (m + j)) ≤ ∑' m : ℤ, a m ^ 2 :=
      (hprod_sum.tsum_le_tsum hterm_le ((ha_sq.add ha_shift_sq).mul_left (1 / 2 : ℝ))).trans_eq
        (by rw [tsum_mul_left, ha_sq.tsum_add ha_shift_sq, htsum_eq]; ring)
    have henn_eq : (∑' m : ℤ, (μ (gridCell r m)) * (μ (gridCell r (m + j)))) =
        ENNReal.ofReal (∑' m : ℤ, a m * a (m + j)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (ha_nn m) (ha_nn _)) hprod_sum]
      exact tsum_congr fun m ↦ by
        rw [ENNReal.ofReal_mul (ha_nn m), ENNReal.ofReal_toReal (measure_ne_top μ _),
          ENNReal.ofReal_toReal (measure_ne_top μ _)]
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsub_enn.trans_eq henn_eq)
    rw [ENNReal.toReal_ofReal (tsum_nonneg fun m ↦ mul_nonneg (ha_nn m) (ha_nn _))] at h1
    exact h1.trans hprod_le
  have hmeas_le : generalizedMoment μ 2 ((M : ℝ) * r) ≤
      ∑ j ∈ J, (μ.prod μ) (⋃ m : ℤ, gridCell r m ×ˢ gridCell r (m + j)) := by
    rw [generalizedMoment_two_eq_prod μ ((M : ℝ) * r)]
    exact (measure_mono hcov).trans (measure_biUnion_finset_le J _)
  have hcard : (J.card : ℝ) = 2 * (M : ℝ) + 1 := by
    exact_mod_cast (show J.card = 2 * M + 1 by dsimp only [J]; rw [Int.card_Icc]; omega)
  calc (generalizedMoment μ 2 ((M : ℝ) * r)).toReal
      ≤ (∑ j ∈ J, (μ.prod μ) (⋃ m : ℤ, gridCell r m ×ˢ gridCell r (m + j))).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ ↦ measure_ne_top _ _) hmeas_le
    _ = ∑ j ∈ J, ((μ.prod μ) (⋃ m : ℤ, gridCell r m ×ˢ gridCell r (m + j))).toReal :=
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _
    _ ≤ ∑ _ ∈ J, ∑' m : ℤ, a m ^ 2 := Finset.sum_le_sum fun j _ ↦ hshift_le j
    _ = (2 * (M : ℝ) + 1) * ∑' m : ℤ, a m ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
    _ ≤ (2 * (M : ℝ) + 1) * (generalizedMoment μ 2 r).toReal :=
        mul_le_mul_of_nonneg_left (tsum_sq_gridCell_le_generalizedMoment μ hr)
          (by have : (0 : ℝ) ≤ M := Nat.cast_nonneg M; positivity)

private lemma generalizedDim_two_integrand_eventuallyEq {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) :
    (fun ε : ℝ ↦ (((((2 : ℝ) - 1) * Real.log ε)⁻¹ : EReal) *
      ENNReal.log (generalizedMoment μ 2 ε))) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ ((Real.log (∫ x, (μ (Metric.ball x ε)).toReal ∂μ) / Real.log ε : ℝ) : EReal) := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  have h21 : ((2 : ℝ) : EReal) - 1 = 1 := by norm_cast
  have hinv : (((((2 : ℝ) - 1) * Real.log ε)⁻¹ : EReal)) = (((Real.log ε)⁻¹ : ℝ) : EReal) := by
    rw [h21, one_mul, EReal.coe_inv]
  rw [hinv, ENNReal.log_pos_real' (generalizedMoment_two_toReal_pos hμ hε.1),
    generalizedMoment_two_toReal_eq_bochner μ ε, ← EReal.coe_mul, inv_mul_eq_div]

/-- Bochner-integral representation of `lowerGeneralizedDim μ 2` for nonzero finite `μ`. -/
theorem lowerGeneralizedDim_two_eq_bochner {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    lowerGeneralizedDim μ 2 =
      Filter.liminf
        (fun ε : ℝ ↦ ((Real.log (∫ x, (μ (Metric.ball x ε)).toReal ∂μ) / Real.log ε : ℝ) : EReal))
        (𝓝[>] 0) := liminf_congr (generalizedDim_two_integrand_eventuallyEq hμ)

/-- Bochner-integral representation of `upperGeneralizedDim μ 2` for nonzero finite `μ`. -/
theorem upperGeneralizedDim_two_eq_bochner {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    upperGeneralizedDim μ 2 =
      Filter.limsup
        (fun ε : ℝ ↦ ((Real.log (∫ x, (μ (Metric.ball x ε)).toReal ∂μ) / Real.log ε : ℝ) : EReal))
        (𝓝[>] 0) := limsup_congr (generalizedDim_two_integrand_eventuallyEq hμ)

private lemma tendsto_const_div_log_nhdsGT_zero (c : ℝ) :
    Tendsto (fun ε : ℝ ↦ ((c / Real.log ε : ℝ) : EReal)) (𝓝[>] 0) (𝓝 0) := by
  rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.tendsto_coe]
  simpa [mul_zero, div_eq_mul_inv] using (tendsto_const_nhds (x := c)).mul
    (tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero)

private lemma tendsto_add_log_div_log_nhdsGT_zero (c : ℝ) :
    Tendsto (fun ε : ℝ ↦ (((c + Real.log ε) / Real.log ε : ℝ) : EReal)) (𝓝[>] 0) (𝓝 1) := by
  rw [show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, EReal.tendsto_coe]
  have h0 : Tendsto (fun ε : ℝ ↦ c * (Real.log ε)⁻¹ + 1) (𝓝[>] 0) (𝓝 (c * 0 + 1)) :=
    ((tendsto_const_nhds (x := c)).mul
      (tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero)).add tendsto_const_nhds
  rw [mul_zero, zero_add] at h0
  refine h0.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  have hne : Real.log ε ≠ 0 := (Real.log_neg hε.1 hε.2).ne; field_simp [hne]

/-- For every nonzero finite Borel measure `μ` on `ℝ`, `0 ≤ lowerGeneralizedDim μ 2`. -/
theorem lowerGeneralizedDim_two_nonneg {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    0 ≤ lowerGeneralizedDim μ 2 := by
  rw [lowerGeneralizedDim_two_eq_bochner hμ]
  simp_rw [← generalizedMoment_two_toReal_eq_bochner μ]
  let M : ℝ := (μ Set.univ).toReal ^ 2
  rw [← (tendsto_const_div_log_nhdsGT_zero (Real.log M)).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  rw [EReal.coe_le_coe_iff]
  have hle_M : (generalizedMoment μ 2 ε).toReal ≤ M := by
    rw [generalizedMoment_two_toReal_eq_bochner μ ε]
    exact (integral_mono (integrable_measure_ball_toReal μ ε) (integrable_const _) fun _ ↦
      ENNReal.toReal_mono (measure_ne_top μ Set.univ) (measure_mono (subset_univ _))).trans_eq
      (by simp [M, sq, Measure.real_def])
  exact div_le_div_of_nonpos_of_le (Real.log_neg hε.1 hε.2).le
    (Real.log_le_log (generalizedMoment_two_toReal_pos hμ hε.1) hle_M)

/-- For every nonzero finite Borel measure `μ` on `ℝ`, `upperGeneralizedDim μ 2 ≤ 1`. -/
theorem upperGeneralizedDim_two_le_one {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    upperGeneralizedDim μ 2 ≤ 1 := by
  rw [upperGeneralizedDim_two_eq_bochner hμ]
  simp_rw [← generalizedMoment_two_toReal_eq_bochner μ]
  have hc1 : 0 < (generalizedMoment μ 2 1).toReal :=
    generalizedMoment_two_toReal_pos hμ zero_lt_one
  let K : ℝ := (generalizedMoment μ 2 1).toReal / 6
  have hK : 0 < K := by positivity
  rw [← (tendsto_add_log_div_log_nhdsGT_zero (Real.log K)).limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε ⟨hε_pos, hε_lt⟩
  rw [EReal.coe_le_coe_iff]
  let M : ℕ := ⌈1 / ε⌉₊
  have h1_le_Mε : 1 ≤ (M : ℝ) * ε := (div_le_iff₀ hε_pos).1 (Nat.le_ceil _)
  have hM_lt : (M : ℝ) < 1 / ε + 1 := Nat.ceil_lt_add_one (div_nonneg zero_le_one hε_pos.le)
  have h2M1_le : 2 * (M : ℝ) + 1 ≤ 6 / ε := by
    have : 2 * (1 / ε + 1) + 1 ≤ 6 / ε := by
      rw [le_div_iff₀ hε_pos]
      have h1 : (2 * (1 / ε + 1) + 1) * ε = 2 + 3 * ε := by field_simp [hε_pos.ne']; ring
      linarith
    linarith
  have hc1_le : (generalizedMoment μ 2 1).toReal ≤ (generalizedMoment μ 2 ((M : ℝ) * ε)).toReal :=
    ENNReal.toReal_mono (generalizedMoment_two_ne_top μ _) <| by
      rw [generalizedMoment_two_eq μ 1, generalizedMoment_two_eq μ ((M : ℝ) * ε)]
      exact lintegral_mono fun _ ↦ measure_mono (Metric.ball_subset_ball h1_le_Mε)
  have hlow : K * ε ≤ (generalizedMoment μ 2 ε).toReal := by
    have h6 : (generalizedMoment μ 2 1).toReal ≤ (6 / ε) * (generalizedMoment μ 2 ε).toReal :=
      hc1_le.trans ((generalizedMoment_two_mul_nat_le μ M hε_pos).trans
        (mul_le_mul_of_nonneg_right h2M1_le ENNReal.toReal_nonneg))
    have hmul := mul_le_mul_of_nonneg_left h6 (div_nonneg hε_pos.le (by norm_num : (0 : ℝ) ≤ 6))
    have hsimp : ε / 6 * (6 / ε * (generalizedMoment μ 2 ε).toReal) =
        (generalizedMoment μ 2 ε).toReal := by field_simp [hε_pos.ne']
    dsimp only [K]; linarith
  exact div_le_div_of_nonpos_of_le (Real.log_neg hε_pos (by linarith)).le
    ((Real.log_mul hK.ne' hε_pos.ne') ▸ Real.log_le_log (mul_pos hK hε_pos) hlow)

/-! ### 3. Poisson Fubini / dyadic-shell upper bounds and Strichartz–Last theorem -/

private lemma norm_sq_measureFourier_eq_prod_cos (μ : Measure ℝ) [IsFiniteMeasure μ] (s : ℝ) :
    ‖Reflectionless.measureFourier μ s‖ ^ 2 =
      ∫ p : ℝ × ℝ, Real.cos (s * (p.1 - p.2)) ∂(μ.prod μ) := by
  let φ : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * (s : ℂ) * (x : ℂ))
  have hconj : ((‖Reflectionless.measureFourier μ s‖ ^ 2 : ℝ) : ℂ) =
      (∫ x : ℝ, φ x ∂μ) * ∫ y : ℝ, starRingEnd ℂ (φ y) ∂μ := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', Reflectionless.measureFourier_def, integral_conj]
  have hprod := (integral_prod_mul (μ := μ) (ν := μ) φ (fun y ↦ starRingEnd ℂ (φ y))).symm
  have hker (p : ℝ × ℝ) : φ p.1 * starRingEnd ℂ (φ p.2) =
      Complex.exp ((-(s * (p.1 - p.2)) : ℝ) * Complex.I) := by
    dsimp only [φ]; rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ φ p.1 * starRingEnd ℂ (φ p.2)) (μ.prod μ) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun p ↦ by
      change ‖φ p.1 * starRingEnd ℂ (φ p.2)‖ ≤ 1; rw [hker p, Complex.norm_exp_ofReal_mul_I])
  have hre := congrArg Complex.re (hconj.trans hprod)
  rw [Complex.ofReal_re] at hre
  rw [hre, ← RCLike.re_to_complex, ← integral_re hint_prod]
  exact integral_congr_ae (Eventually.of_forall fun p ↦ by
    change RCLike.re (φ p.1 * starRingEnd ℂ (φ p.2)) = Real.cos (s * (p.1 - p.2))
    rw [RCLike.re_to_complex, hker p, Complex.exp_ofReal_mul_I_re, Real.cos_neg])

private lemma integrable_prod_weight_cos (μ : Measure ℝ) [IsFiniteMeasure μ] {ν : Measure ℝ}
    {w : ℝ → ℝ} (hw_cont : Continuous w) (hw_nn : ∀ s, 0 ≤ w s) (hw_int : Integrable w ν) :
    Integrable (fun q : ℝ × (ℝ × ℝ) ↦ w q.1 * Real.cos (q.1 * (q.2.1 - q.2.2)))
      (ν.prod (μ.prod μ)) := by
  let F : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ w q.1 * Real.cos (q.1 * (q.2.1 - q.2.2))
  have hcont : Continuous F := by fun_prop
  rw [integrable_prod_iff hcont.aestronglyMeasurable]
  have hrow (s : ℝ) : Integrable (fun p : ℝ × ℝ ↦ F (s, p)) (μ.prod μ) :=
    (integrable_const (w s)).mono' (by fun_prop) (Eventually.of_forall fun p ↦ by
      dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn s)]
      exact mul_le_of_le_one_right (hw_nn s) (Real.abs_cos_le_one _))
  refine ⟨Eventually.of_forall hrow, (hw_int.mul_const ((μ.prod μ) Set.univ).toReal).mono'
    hcont.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (Eventually.of_forall fun s ↦ ?_)⟩
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact (integral_mono (hrow s).norm (integrable_const _) fun p ↦ by
    dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn s)]
    exact mul_le_of_le_one_right (hw_nn s) (Real.abs_cos_le_one _)).trans_eq
    (by simp [Measure.real_def, mul_comm])

private lemma returnProbability_le_poisson_double_integral (μ : Measure ℝ) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) :
    returnProbability μ t ≤
      Real.exp 2 * ∫ p : ℝ × ℝ, (2 * t⁻¹ ^ 2) / (4 * t⁻¹ ^ 2 + (p.1 - p.2) ^ 2) ∂(μ.prod μ) := by
  let a : ℝ := 2 * t⁻¹
  have ha : 0 < a := by positivity
  have hexp_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-a * s)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0
  have hg_int : IntegrableOn
      (fun s : ℝ ↦ Real.exp (-a * s) * ‖Reflectionless.measureFourier μ s‖ ^ 2) (Ioi 0) volume := by
    refine (hexp_int.mul_const ((μ Set.univ).toReal ^ 2)).mono'
      (by have hc := Reflectionless.continuous_measureFourier μ; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (Reflectionless.norm_measureFourier_le μ s) 2)
      (Real.exp_pos _).le
  have hstep1 : returnProbability μ t ≤
      Real.exp 2 * t⁻¹ * ∫ s in Ioi (0 : ℝ),
        Real.exp (-a * s) * ‖Reflectionless.measureFourier μ s‖ ^ 2 := by
    rw [returnProbability_def, intervalIntegral.integral_of_le ht.le, mul_comm (Real.exp 2) t⁻¹,
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 ht.le)
    rw [← MeasureTheory.integral_const_mul]
    have hcont_sq := (Reflectionless.continuous_measureFourier μ).norm.pow 2
    refine (setIntegral_mono_on
      (hcont_sq.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
      ((hg_int.mono_set Ioc_subset_Ioi_self).const_mul _) measurableSet_Ioc fun s hs ↦ ?_).trans
      (setIntegral_mono_set (hg_int.const_mul _) (Eventually.of_forall fun _ ↦ by positivity)
        (Eventually.of_forall fun _ hs ↦ hs.1))
    rw [← mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp_iff.2 ?_)
    have hmul : a * s ≤ 2 := (mul_le_mul_of_nonneg_left hs.2 ha.le).trans_eq
      (by dsimp only [a]; field_simp [ht.ne'])
    linarith
  have hfub : ∫ s in Ioi (0 : ℝ), Real.exp (-a * s) * ‖Reflectionless.measureFourier μ s‖ ^ 2 =
      ∫ p : ℝ × ℝ, a / (a ^ 2 + (p.1 - p.2) ^ 2) ∂(μ.prod μ) := by
    let ν := volume.restrict (Ioi (0 : ℝ))
    let F : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ Real.exp (-a * q.1) * Real.cos (q.1 * (q.2.1 - q.2.2))
    have hF_int : Integrable F (ν.prod (μ.prod μ)) :=
      integrable_prod_weight_cos μ (by fun_prop) (fun _ ↦ (Real.exp_pos _).le) hexp_int
    have hLHS : (∫ s in Ioi (0 : ℝ),
        Real.exp (-a * s) * ‖Reflectionless.measureFourier μ s‖ ^ 2) =
        ∫ s, (∫ p : ℝ × ℝ, F (s, p) ∂(μ.prod μ)) ∂ν :=
      integral_congr_ae (Eventually.of_forall fun s ↦ by
        dsimp only [F]
        rw [norm_sq_measureFourier_eq_prod_cos μ s, ← MeasureTheory.integral_const_mul])
    rw [hLHS, integral_integral_swap hF_int]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    have harg : (-(a : ℂ) + ((p.1 - p.2 : ℝ) : ℂ) * Complex.I).re < 0 := by simpa using ha
    have hre_eq : (∫ s, F (s, p) ∂ν) = (∫ s in Ioi (0 : ℝ),
        Complex.exp ((-(a : ℂ) + ((p.1 - p.2 : ℝ) : ℂ) * Complex.I) * s)).re := by
      rw [← RCLike.re_to_complex, ← integral_re (integrableOn_exp_mul_complex_Ioi harg 0)]
      exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
        simp [F, RCLike.re_to_complex, Complex.exp_re, Complex.mul_re, Complex.mul_im, mul_comm]
    change (∫ s, F (s, p) ∂ν) = a / (a ^ 2 + (p.1 - p.2) ^ 2)
    rw [hre_eq, integral_exp_mul_complex_Ioi harg, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, Complex.div_re]
    simp only [Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, mul_one, zero_add,
      neg_zero]
    ring
  rw [hfub] at hstep1; refine hstep1.trans_eq ?_
  rw [mul_assoc, ← MeasureTheory.integral_const_mul]
  exact congrArg (Real.exp 2 * ·) (integral_congr_ae (Eventually.of_forall fun p ↦ by
    dsimp only [a]; field_simp [ht.ne']; ring))

private def shellSet (r : ℝ) : ℕ → Set (ℝ × ℝ)
  | 0 => {p : ℝ × ℝ | |p.1 - p.2| < r}
  | k + 1 => {p : ℝ × ℝ | (2 : ℝ) ^ k * r ≤ |p.1 - p.2| ∧ |p.1 - p.2| < (2 : ℝ) ^ (k + 1) * r}

private lemma measurableSet_shellSet (r : ℝ) (n : ℕ) : MeasurableSet (shellSet r n) := by
  have hd : Measurable fun p : ℝ × ℝ ↦ |p.1 - p.2| :=
    (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable
  cases n with
  | zero => exact measurableSet_lt hd measurable_const
  | succ _ =>
    exact (measurableSet_le measurable_const hd).inter (measurableSet_lt hd measurable_const)

private lemma pairwise_disjoint_shellSet {r : ℝ} (hr : 0 < r) :
    Pairwise fun m n : ℕ ↦ Disjoint (shellSet r m) (shellSet r n) := by
  intro m n hmn
  wlog hlt : m < n generalizing m n
  · exact (this hmn.symm (lt_of_le_of_ne (not_lt.1 hlt) hmn.symm)).symm
  rw [Set.disjoint_left]; intro p hpm hpn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_of_ne_zero (by omega : n ≠ 0)).ne'
  cases m with
  | zero =>
    change |p.1 - p.2| < r at hpm; have h1 : (2 : ℝ) ^ k * r ≤ |p.1 - p.2| := hpn.1
    have hle : r ≤ (2 : ℝ) ^ k * r :=
      le_mul_of_one_le_left hr.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    linarith
  | succ j =>
    have h1 : |p.1 - p.2| < (2 : ℝ) ^ (j + 1) * r := hpm.2
    have h2 : (2 : ℝ) ^ k * r ≤ |p.1 - p.2| := hpn.1
    have hjk : j + 1 ≤ k := by omega
    have hle : (2 : ℝ) ^ (j + 1) * r ≤ (2 : ℝ) ^ k * r :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjk) hr.le
    linarith

private lemma iUnion_shellSet {r : ℝ} (hr : 0 < r) : (⋃ n : ℕ, shellSet r n) = Set.univ := by
  ext p; simp only [mem_iUnion, mem_univ, iff_true]
  by_cases h0 : |p.1 - p.2| < r
  · exact ⟨0, h0⟩
  · push Not at h0
    have hex : ∃ k : ℕ, |p.1 - p.2| < (2 : ℝ) ^ (k + 1) * r := by
      obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (|p.1 - p.2| / r) (by norm_num : (1 : ℝ) < 2)
      exact ⟨N, (div_lt_iff₀ hr).1
        (hN.trans (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self N)))⟩
    classical
    let k₀ := Nat.find hex
    refine ⟨k₀ + 1, ?_, Nat.find_spec hex⟩
    rcases eq_or_ne k₀ 0 with hk0 | hk0
    · simpa [hk0] using h0
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hmin := Nat.find_min hex (hj ▸ Nat.lt_succ_self j)
      push Not at hmin; simpa [hj] using hmin

private lemma poisson_double_integral_le_tsum_generalizedMoment (μ : Measure ℝ) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) :
    ∫ p : ℝ × ℝ, (2 * t⁻¹ ^ 2) / (4 * t⁻¹ ^ 2 + (p.1 - p.2) ^ 2) ∂(μ.prod μ) ≤
      (1 / 2 : ℝ) * (generalizedMoment μ 2 t⁻¹).toReal +
        ∑' k : ℕ, (2 * (4 : ℝ)⁻¹ ^ k) *
          (generalizedMoment μ 2 ((2 : ℝ) ^ (k + 1) * t⁻¹)).toReal := by
  set r : ℝ := t⁻¹
  have hr : 0 < r := inv_pos.2 ht
  let f : ℝ × ℝ → ℝ := fun p ↦ (2 * r ^ 2) / (4 * r ^ 2 + (p.1 - p.2) ^ 2)
  have hf_le (p : ℝ × ℝ) : f p ≤ 1 / 2 := by
    dsimp only [f]; rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (p.1 - p.2)]
  have hf_int : Integrable f (μ.prod μ) :=
    (integrable_const (1 / 2 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (by dsimp only [f]; positivity)]; exact hf_le p)
  have hsum_int :
      HasSum (fun n : ℕ ↦ ∫ p in shellSet r n, f p ∂(μ.prod μ)) (∫ p, f p ∂(μ.prod μ)) := by
    have h := hasSum_integral_iUnion (measurableSet_shellSet r) (pairwise_disjoint_shellSet hr)
      (by rw [iUnion_shellSet hr]; exact hf_int.integrableOn)
    rwa [iUnion_shellSet hr, restrict_univ] at h
  have h0_le : ∫ p in shellSet r 0, f p ∂(μ.prod μ) ≤
      (1 / 2 : ℝ) * (generalizedMoment μ 2 r).toReal := by
    refine (setIntegral_mono_on hf_int.integrableOn (integrableOn_const (measure_ne_top _ _))
      (measurableSet_shellSet r 0) fun p _ ↦ hf_le p).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
    change (1 / 2 : ℝ) * ((μ.prod μ) {p : ℝ × ℝ | |p.1 - p.2| < r}).toReal = _
    rw [← generalizedMoment_two_eq_prod μ r]
  have hsucc_le (k : ℕ) : ∫ p in shellSet r (k + 1), f p ∂(μ.prod μ) ≤
      (2 * (4 : ℝ)⁻¹ ^ k) * (generalizedMoment μ 2 ((2 : ℝ) ^ (k + 1) * r)).toReal := by
    have hk_pt : ∀ p ∈ shellSet r (k + 1), f p ≤ 2 * (4 : ℝ)⁻¹ ^ k := fun p hp ↦ by
      have hsq : ((2 : ℝ) ^ k * r) ^ 2 ≤ (p.1 - p.2) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (by positivity) hp.1 2
      have hden : (4 : ℝ) ^ k * r ^ 2 ≤ 4 * r ^ 2 + (p.1 - p.2) ^ 2 := by
        have : ((2 : ℝ) ^ k * r) ^ 2 = (4 : ℝ) ^ k * r ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
        linarith [sq_nonneg r]
      have hpos_den : 0 < 4 * r ^ 2 + (p.1 - p.2) ^ 2 := by positivity
      have hrhs : 2 * (4 : ℝ)⁻¹ ^ k = 2 / (4 : ℝ) ^ k := by rw [inv_pow, div_eq_mul_inv]
      change (2 * r ^ 2) / (4 * r ^ 2 + (p.1 - p.2) ^ 2) ≤ 2 * (4 : ℝ)⁻¹ ^ k
      rw [hrhs, div_le_div_iff₀ hpos_den (by positivity)]; linarith
    have h1 : ∫ p in shellSet r (k + 1), f p ∂(μ.prod μ) ≤
        (2 * (4 : ℝ)⁻¹ ^ k) * ((μ.prod μ) (shellSet r (k + 1))).toReal := by
      refine (setIntegral_mono_on hf_int.integrableOn (integrableOn_const (measure_ne_top _ _))
        (measurableSet_shellSet r (k + 1)) hk_pt).trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [generalizedMoment_two_eq_prod μ ((2 : ℝ) ^ (k + 1) * r)]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun _ hp ↦ hp.2)
  have hgeom4 := summable_geometric_of_lt_one (by positivity) (by norm_num : (4 : ℝ)⁻¹ < 1)
  have hdom_summ : Summable fun k : ℕ ↦
      (2 * (4 : ℝ)⁻¹ ^ k) * (generalizedMoment μ 2 ((2 : ℝ) ^ (k + 1) * r)).toReal := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((hgeom4.mul_left 2).mul_right (((μ.prod μ) Set.univ).toReal))
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [generalizedMoment_two_eq_prod]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
  have hshift := (hasSum_nat_add_iff' 1).2 hsum_int
  rw [Finset.sum_range_one] at hshift
  linarith [hshift.tsum_eq, hshift.summable.tsum_le_tsum hsucc_le hdom_summ]

/-- **Strichartz–Last return-probability upper bound**: if `α ∈ [0, 1]` and `μ` is a uniformly
`α`-Hölder continuous finite Borel measure on `ℝ`, then `∃ C > 0, ∀ t > 0, W_μ(t) < C t^{-α}`. -/
theorem IsUniformHolder.exists_returnProbability_lt {α : ℝ} (hα : α ∈ Icc 0 1) {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ : IsUniformHolder α μ) :
    ∃ C > 0, ∀ t > 0, returnProbability μ t < C * t ^ (-α) := by
  obtain ⟨K, hK, hIoo⟩ := (isUniformHolder_iff_le_Ioo hα.1).1 hμ
  let C₀ : ℝ := Real.exp 2 * (μ Set.univ).toReal * K * (2 : ℝ) ^ α * 9
  let C : ℝ := max ((μ Set.univ).toReal ^ 2) C₀ + 1
  have hC₀_nonneg : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  refine ⟨C, by positivity, fun t ht ↦ ?_⟩
  have hpos_tα : 0 < t ^ (-α) := Real.rpow_pos_of_pos ht (-α)
  by_cases ht1 : t ≤ 1
  · have h1 : 1 ≤ t ^ (-α) := by
      rw [Real.rpow_neg ht.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos ht α)).2 (Real.rpow_le_one ht.le ht1 hα.1)
    calc returnProbability μ t
        ≤ (μ Set.univ).toReal ^ 2 := returnProbability_le_sq_univ μ ht
      _ ≤ max ((μ Set.univ).toReal ^ 2) C₀ * 1 := by rw [mul_one]; exact le_max_left _ _
      _ < C * 1 := by dsimp only [C]; linarith
      _ ≤ C * t ^ (-α) := mul_le_mul_of_nonneg_left h1 (by positivity)
  · push Not at ht1
    have hgm_bound (R : ℝ) (hR : 0 < R) :
        (generalizedMoment μ 2 R).toReal ≤ (μ Set.univ).toReal * (K * (2 * R) ^ α) := by
      rw [generalizedMoment_two_toReal_eq_bochner μ R]
      have hpt (x : ℝ) : (μ (Metric.ball x R)).toReal ≤ K * (2 * R) ^ α := by
        rw [Real.ball_eq_Ioo]
        exact (hIoo (x - R) (x + R) (by linarith)).trans_eq (by congr 2; ring)
      exact (integral_mono (integrable_measure_ball_toReal μ R) (integrable_const _) hpt).trans_eq
        (by simp [Measure.real_def])
    have ht_inv_pos : 0 < t⁻¹ := inv_pos.2 ht
    let A : ℝ := (μ Set.univ).toReal * K * (2 : ℝ) ^ α * t ^ (-α)
    have h0_bound : (generalizedMoment μ 2 t⁻¹).toReal ≤ A :=
      (hgm_bound t⁻¹ ht_inv_pos).trans_eq <| by
        dsimp only [A]
        rw [Real.mul_rpow (by norm_num) ht_inv_pos.le, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
        ring
    have hk_bound (k : ℕ) :
        (2 * (4 : ℝ)⁻¹ ^ k) * (generalizedMoment μ 2 ((2 : ℝ) ^ (k + 1) * t⁻¹)).toReal ≤
          A * (4 * (2 : ℝ)⁻¹ ^ k) := by
      have hgm_k := hgm_bound ((2 : ℝ) ^ (k + 1) * t⁻¹) (by positivity)
      have hrpow_k : (2 * ((2 : ℝ) ^ (k + 1) * t⁻¹)) ^ α ≤
          (2 : ℝ) ^ α * (2 : ℝ) ^ (k + 1) * t ^ (-α) := by
        rw [show 2 * ((2 : ℝ) ^ (k + 1) * t⁻¹) = 2 * (2 : ℝ) ^ (k + 1) * t⁻¹ by ring,
          Real.mul_rpow (by positivity) ht_inv_pos.le, Real.mul_rpow (by norm_num) (by positivity),
          Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
        gcongr
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1 hα.2
      calc (2 * (4 : ℝ)⁻¹ ^ k) * (generalizedMoment μ 2 ((2 : ℝ) ^ (k + 1) * t⁻¹)).toReal
          ≤ (2 * (4 : ℝ)⁻¹ ^ k) *
              ((μ Set.univ).toReal * (K * (2 * ((2 : ℝ) ^ (k + 1) * t⁻¹)) ^ α)) :=
            mul_le_mul_of_nonneg_left hgm_k (by positivity)
        _ ≤ (2 * (4 : ℝ)⁻¹ ^ k) *
              ((μ Set.univ).toReal * (K * ((2 : ℝ) ^ α * (2 : ℝ) ^ (k + 1) * t ^ (-α)))) := by
            gcongr
        _ = A * (4 * ((4 : ℝ)⁻¹ * 2) ^ k) := by dsimp only [A]; rw [pow_succ, mul_pow]; ring
        _ = A * (4 * (2 : ℝ)⁻¹ ^ k) := by congr 3; norm_num
    have hgeom_sum : HasSum (fun k : ℕ ↦ 4 * (2 : ℝ)⁻¹ ^ k) 8 := by
      simpa [show (4 : ℝ) * (1 - (2 : ℝ)⁻¹)⁻¹ = 8 by norm_num] using
        (hasSum_geometric_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left 4
    have hdom_summ : Summable fun k : ℕ ↦
        (2 * (4 : ℝ)⁻¹ ^ k) * (generalizedMoment μ 2 ((2 : ℝ) ^ (k + 1) * t⁻¹)).toReal :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hk_bound (hgeom_sum.summable.mul_left A)
    have htsum_le : (∑' k : ℕ, (2 * (4 : ℝ)⁻¹ ^ k) *
        (generalizedMoment μ 2 ((2 : ℝ) ^ (k + 1) * t⁻¹)).toReal) ≤ A * 8 :=
      (hdom_summ.tsum_le_tsum hk_bound (hgeom_sum.summable.mul_left A)).trans_eq
        (by rw [tsum_mul_left, hgeom_sum.tsum_eq])
    have hW_le : returnProbability μ t ≤ C₀ * t ^ (-α) := by
      calc returnProbability μ t
          ≤ Real.exp 2 * ∫ p : ℝ × ℝ,
              (2 * t⁻¹ ^ 2) / (4 * t⁻¹ ^ 2 + (p.1 - p.2) ^ 2) ∂(μ.prod μ) :=
            returnProbability_le_poisson_double_integral μ ht
        _ ≤ Real.exp 2 * ((1 / 2 : ℝ) * (generalizedMoment μ 2 t⁻¹).toReal +
              ∑' k : ℕ, (2 * (4 : ℝ)⁻¹ ^ k) *
                (generalizedMoment μ 2 ((2 : ℝ) ^ (k + 1) * t⁻¹)).toReal) :=
            mul_le_mul_of_nonneg_left (poisson_double_integral_le_tsum_generalizedMoment μ ht)
              (Real.exp_pos 2).le
        _ ≤ Real.exp 2 * ((1 / 2 : ℝ) * A + A * 8) := by gcongr
        _ ≤ C₀ * t ^ (-α) := by
            dsimp only [C₀, A]
            have : (0 : ℝ) ≤ Real.exp 2 * (μ Set.univ).toReal * K * (2 : ℝ) ^ α * t ^ (-α) := by
              positivity
            linarith
    exact hW_le.trans_lt (mul_lt_mul_of_pos_right
      ((le_max_right _ _).trans_lt (by dsimp only [C]; linarith)) hpos_tα)

/-- **Strichartz–Last converse Hölder bound**: if `α ∈ [0, 1]` and `W_μ(t) < C t^{-α}` for all
`t > 0`, then `μ` is uniformly `(α / 2)`-Hölder continuous. -/
theorem isUniformHolder_half_of_returnProbability_lt {α : ℝ} (hα : α ∈ Icc 0 1) {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hdecay : ∃ C > 0, ∀ t > 0, returnProbability μ t < C * t ^ (-α)) :
    IsUniformHolder (α / 2) μ := by
  rcases hα.1.eq_or_lt with rfl | hα_pos
  · simpa using isUniformHolder_zero_exp μ
  · obtain ⟨C, hC, hlt⟩ := hdecay
    refine (isUniformHolder_iff_le_Ioo (by positivity)).2 ?_
    exact Reflectionless.holder_of_avg_fourier_decay_half μ hα_pos hC zero_lt_one fun T hT ↦
      (hlt T (zero_lt_one.trans_le hT)).le

end PaperLib.MeasureTheory.Measure

namespace PaperLib.ProjValMeasure

open TauCeti TauCeti.ProjValMeasure PaperLib.MeasureTheory.Measure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Strichartz–Last upper bound for PVMs**: for `α ∈ [0, 1]` and
`ψ ∈ uniformHolderSubspace P α`, `∃ C > 0, ∀ t > 0, returnProbability P ψ t < C * t ^ (-α)`. -/
theorem exists_returnProbability_lt_of_mem_uniformHolderSubspace (P : ProjValMeasure ℝ H)
    {α : ℝ} (hα : α ∈ Icc 0 1) {ψ : H} (hψ : ψ ∈ uniformHolderSubspace P α) :
    ∃ C > 0, ∀ t > 0, returnProbability P ψ t < C * t ^ (-α) := by
  simp_rw [returnProbability_eq_diag P ψ]
  exact ((mem_uniformHolderSubspace_iff P α ψ).1 hψ).exists_returnProbability_lt hα

/-- **Strichartz–Last converse for PVMs**: for `α ∈ [0, 1]`, power-law decay `C * t ^ (-α)` of
`returnProbability P ψ` implies `ψ ∈ uniformHolderSubspace P (α / 2)`. -/
theorem mem_uniformHolderSubspace_half_of_returnProbability_lt (P : ProjValMeasure ℝ H)
    {α : ℝ} (hα : α ∈ Icc 0 1) {ψ : H}
    (hdecay : ∃ C > 0, ∀ t > 0, returnProbability P ψ t < C * t ^ (-α)) :
    ψ ∈ uniformHolderSubspace P (α / 2) := by
  simp_rw [returnProbability_eq_diag P ψ] at hdecay
  exact (mem_uniformHolderSubspace_iff P (α / 2) ψ).2
    (PaperLib.MeasureTheory.Measure.isUniformHolder_half_of_returnProbability_lt hα hdecay)

end PaperLib.ProjValMeasure

namespace PaperLib.ContinuousLinearMap

open PaperLib.ProjValMeasure PaperLib.MeasureTheory.Measure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Strichartz–Last upper bound for bounded self-adjoint operators**. -/
theorem exists_returnProbability_lt_of_mem_uniformHolderSubspace (T : H →L[ℂ] H)
    (hT : IsSelfAdjoint T) {α : ℝ} (hα : α ∈ Icc 0 1) {ψ : H}
    (hψ : ψ ∈ uniformHolderSubspace (T.realSpectralPVM hT) α) :
    ∃ C > 0, ∀ t > 0, returnProbability T ψ t < C * t ^ (-α) := by
  simp_rw [returnProbability_eq_realSpectralPVM T hT ψ]
  exact PaperLib.ProjValMeasure.exists_returnProbability_lt_of_mem_uniformHolderSubspace
    (T.realSpectralPVM hT) hα hψ

/-- **Strichartz–Last converse for bounded self-adjoint operators**. -/
theorem mem_uniformHolderSubspace_half_of_returnProbability_lt (T : H →L[ℂ] H)
    (hT : IsSelfAdjoint T) {α : ℝ} (hα : α ∈ Icc 0 1) {ψ : H}
    (hdecay : ∃ C > 0, ∀ t > 0, returnProbability T ψ t < C * t ^ (-α)) :
    ψ ∈ uniformHolderSubspace (T.realSpectralPVM hT) (α / 2) := by
  simp_rw [returnProbability_eq_realSpectralPVM T hT ψ] at hdecay
  exact PaperLib.ProjValMeasure.mem_uniformHolderSubspace_half_of_returnProbability_lt
    (T.realSpectralPVM hT) hα hdecay

end PaperLib.ContinuousLinearMap

/-! ### 4. Barbaroux–Combes–Montcho–Holschneider correlation-dimension identities -/

namespace PaperLib.MeasureTheory.Measure

open _root_.MeasureTheory _root_.MeasureTheory.Measure

private lemma fejer_cosine_integral_eq_sinc_sq {t : ℝ} (ht : 0 < t) (u : ℝ) :
    t⁻¹ * ∫ s in (0 : ℝ)..t, (1 - s / t) * Real.cos (s * u) =
      (1 / 2 : ℝ) * (Real.sinc (t * u / 2)) ^ 2 := by
  by_cases hu : u = 0
  · subst hu
    have hderiv (s : ℝ) : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / (2 * t)) (1 - s / t) s :=
      ((hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const (2 * t))).congr_deriv
        (by field_simp [ht.ne']; ring)
    have hint : IntervalIntegrable (fun s : ℝ ↦ 1 - s / t) volume 0 t :=
      (by fun_prop : Continuous fun s : ℝ ↦ 1 - s / t).intervalIntegrable 0 t
    simp only [mul_zero, zero_div, Real.cos_zero, mul_one, Real.sinc_zero, one_pow]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s) hint]
    field_simp [ht.ne']; ring
  · have htu : t * u / 2 ≠ 0 := div_ne_zero (mul_ne_zero ht.ne' hu) two_ne_zero
    let F : ℝ → ℝ := fun s ↦ (1 - s / t) * (Real.sin (s * u) / u) - Real.cos (s * u) / (t * u ^ 2)
    have hderiv (s : ℝ) : HasDerivAt F ((1 - s / t) * Real.cos (s * u)) s := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - s / t) (-t⁻¹) s := by
        simpa [one_div] using ((hasDerivAt_id s).div_const t).const_sub 1
      have hd2 : HasDerivAt (fun s : ℝ ↦ Real.sin (s * u) / u) (Real.cos (s * u)) s :=
        (((hasDerivAt_id s).mul_const u).sin.div_const u).congr_deriv
          (by simp only [id_eq, one_mul]; field_simp [hu])
      have hd3 : HasDerivAt (fun s : ℝ ↦ Real.cos (s * u) / (t * u ^ 2))
          (-Real.sin (s * u) / (t * u)) s :=
        (((hasDerivAt_id s).mul_const u).cos.div_const (t * u ^ 2)).congr_deriv
          (by simp only [id_eq, one_mul]; field_simp [ht.ne', hu])
      exact ((hd1.mul hd2).sub hd3).congr_deriv (by field_simp [ht.ne', hu]; ring)
    have hint : IntervalIntegrable (fun s : ℝ ↦ (1 - s / t) * Real.cos (s * u)) volume 0 t :=
      (by fun_prop : Continuous fun s : ℝ ↦ (1 - s / t) * Real.cos (s * u)).intervalIntegrable 0 t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s) hint,
      Real.sinc_of_ne_zero htu]
    dsimp only [F]
    rw [div_self ht.ne', sub_self, zero_mul, zero_sub, zero_div, sub_zero, zero_mul, Real.sin_zero,
      zero_div, mul_zero, zero_sub, Real.cos_zero]
    have htrig : 1 - Real.cos (t * u) = 2 * Real.sin (t * u / 2) ^ 2 := by
      have hss := Real.sin_sq_eq_half_sub (t * u / 2)
      rw [show 2 * (t * u / 2) = t * u by ring] at hss; linarith
    have hval : -(Real.cos (t * u) / (t * u ^ 2)) - -(1 / (t * u ^ 2)) =
        (1 - Real.cos (t * u)) / (t * u ^ 2) := by ring
    rw [hval, htrig]; field_simp [ht.ne', hu]

private lemma two_mul_sin_half_le_sinc_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) :
    2 * Real.sin (1 / 2) ≤ Real.sinc x := by
  have hsin_half_le_half : Real.sin (1 / 2) ≤ 1 / 2 := Real.sin_le (by norm_num)
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [Real.sinc_zero]; linarith
  · have habs_pos : 0 < |x| := abs_pos.2 hx0
    have hsinc_even : Real.sinc x = Real.sin |x| / |x| := by
      rcases lt_or_gt_of_ne hx0 with hneg | hpos
      · have h := Real.sinc_neg x; rw [← abs_of_neg hneg] at h
        rw [← h, Real.sinc_of_ne_zero habs_pos.ne']
      · rw [abs_of_pos hpos, Real.sinc_of_ne_zero hx0]
    rw [hsinc_even]
    obtain ⟨-, hsin_conc⟩ := strictConcaveOn_sin_Icc.concaveOn
    have hconc := @hsin_conc 0 ⟨le_rfl, Real.pi_pos.le⟩ (1 / 2)
      ⟨by norm_num, by linarith [Real.two_le_pi]⟩
      (1 - 2 * |x|) (2 * |x|) (by linarith) (by positivity) (by ring)
    simp only [smul_eq_mul, Real.sin_zero, mul_zero, zero_add] at hconc
    rw [show 2 * |x| * (1 / 2 : ℝ) = |x| by ring] at hconc
    exact (le_div_iff₀ habs_pos).2 (by linarith)

/-- **Universal Fejér lower bound**: for finite `μ` and `t > 0`,
`2 * Real.sin (1 / 2) ^ 2 * (generalizedMoment μ 2 t⁻¹).toReal ≤ returnProbability μ t`. -/
theorem two_mul_sin_half_sq_mul_generalizedMoment_le_returnProbability (μ : Measure ℝ)
    [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t) :
    2 * Real.sin (1 / 2) ^ 2 * (generalizedMoment μ 2 t⁻¹).toReal ≤ returnProbability μ t := by
  have hcont_f : Continuous fun s : ℝ ↦ (1 - s / t) * ‖Reflectionless.measureFourier μ s‖ ^ 2 := by
    have hc := Reflectionless.continuous_measureFourier μ; fun_prop
  have hfejer_le : t⁻¹ * ∫ s in (0 : ℝ)..t,
      (1 - s / t) * ‖Reflectionless.measureFourier μ s‖ ^ 2 ≤ returnProbability μ t := by
    rw [returnProbability_def]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 ht.le)
    refine intervalIntegral.integral_mono_on ht.le (hcont_f.intervalIntegrable 0 t)
      (((Reflectionless.continuous_measureFourier μ).norm.pow 2).intervalIntegrable 0 t)
      fun s hs ↦ mul_le_of_le_one_left (sq_nonneg _) (sub_le_self 1 (div_nonneg hs.1 ht.le))
  have hfub : t⁻¹ * ∫ s in (0 : ℝ)..t, (1 - s / t) * ‖Reflectionless.measureFourier μ s‖ ^ 2 =
      (1 / 2 : ℝ) * ∫ p : ℝ × ℝ, (Real.sinc (t * (p.1 - p.2) / 2)) ^ 2 ∂(μ.prod μ) := by
    let ν := volume.restrict (Ioc (0 : ℝ) t)
    have : IsFiniteMeasure ν :=
      ⟨by rw [restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc]
          exact ENNReal.ofReal_lt_top⟩
    let F : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ (1 - q.1 / t) * Real.cos (q.1 * (q.2.1 - q.2.2))
    have hcol : Integrable (fun s : ℝ ↦ |1 - s / t|) ν :=
      (by fun_prop : Continuous fun s : ℝ ↦ |1 - s / t|).integrableOn_Ioc
    have hF_abs_int := integrable_prod_weight_cos μ (by fun_prop) (fun _ ↦ abs_nonneg _) hcol
    have hF_int : Integrable F (ν.prod (μ.prod μ)) :=
      hF_abs_int.norm.mono' (by fun_prop) (Eventually.of_forall fun q ↦ by
        change ‖F q‖ ≤ ‖|1 - q.1 / t| * Real.cos (q.1 * (q.2.1 - q.2.2))‖
        simp only [F, Real.norm_eq_abs, abs_mul, abs_abs, le_rfl])
    have hLHS : (∫ s in Ioc (0 : ℝ) t, (1 - s / t) * ‖Reflectionless.measureFourier μ s‖ ^ 2) =
        ∫ s, (∫ p : ℝ × ℝ, F (s, p) ∂(μ.prod μ)) ∂ν :=
      integral_congr_ae (Eventually.of_forall fun s ↦ by
        dsimp only [F]
        rw [norm_sq_measureFourier_eq_prod_cos μ s, ← MeasureTheory.integral_const_mul])
    rw [intervalIntegral.integral_of_le ht.le, hLHS, integral_integral_swap hF_int,
      ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    have hfej := fejer_cosine_integral_eq_sinc_sq ht (p.1 - p.2)
    rwa [intervalIntegral.integral_of_le ht.le] at hfej
  have hker_int : Integrable (fun p : ℝ × ℝ ↦ (Real.sinc (t * (p.1 - p.2) / 2)) ^ 2) (μ.prod μ) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun p ↦ by
      change ‖(Real.sinc (t * (p.1 - p.2) / 2)) ^ 2‖ ≤ 1
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _))
  have hsin_pos : 0 < Real.sin (1 / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
  let B : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1 - p.2| < t⁻¹}
  have hBm : MeasurableSet B :=
    (isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_snd))
      continuous_const).measurableSet
  have hlow_B : 4 * Real.sin (1 / 2) ^ 2 * (generalizedMoment μ 2 t⁻¹).toReal ≤
      ∫ p : ℝ × ℝ, (Real.sinc (t * (p.1 - p.2) / 2)) ^ 2 ∂(μ.prod μ) := by
    calc 4 * Real.sin (1 / 2) ^ 2 * (generalizedMoment μ 2 t⁻¹).toReal
        = ∫ _ in B, (2 * Real.sin (1 / 2)) ^ 2 ∂(μ.prod μ) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def,
            ← generalizedMoment_two_eq_prod μ t⁻¹]; ring
      _ ≤ ∫ p in B, (Real.sinc (t * (p.1 - p.2) / 2)) ^ 2 ∂(μ.prod μ) := by
          refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
            hker_int.integrableOn hBm fun p hp ↦ ?_
          have hp_lt : |p.1 - p.2| < t⁻¹ := hp
          have hlt : t * |p.1 - p.2| < 1 := by
            simpa [mul_inv_cancel₀ ht.ne'] using mul_lt_mul_of_pos_left hp_lt ht
          have habs : |t * (p.1 - p.2) / 2| ≤ 1 / 2 := by
            rw [abs_div, abs_mul, abs_of_pos ht, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
          exact pow_le_pow_left₀ (by positivity) (two_mul_sin_half_le_sinc_of_abs_le_half habs) 2
      _ ≤ ∫ p : ℝ × ℝ, (Real.sinc (t * (p.1 - p.2) / 2)) ^ 2 ∂(μ.prod μ) :=
          setIntegral_le_integral hker_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_left hlow_B (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- **Universal Poisson–grid upper bound**: for finite `μ` and `t > 0`,
`returnProbability μ t ≤ (115 / 6) * Real.exp 2 * (generalizedMoment μ 2 t⁻¹).toReal`. -/
theorem returnProbability_le_mul_generalizedMoment (μ : Measure ℝ) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) :
    returnProbability μ t ≤ (115 / 6 : ℝ) * Real.exp 2 * (generalizedMoment μ 2 t⁻¹).toReal := by
  have ht_inv_pos : 0 < t⁻¹ := inv_pos.2 ht
  let C₀ : ℝ := (generalizedMoment μ 2 t⁻¹).toReal
  have hk_le (k : ℕ) :
      (2 * (4 : ℝ)⁻¹ ^ k) * (generalizedMoment μ 2 ((2 : ℝ) ^ (k + 1) * t⁻¹)).toReal ≤
        C₀ * (8 * (2 : ℝ)⁻¹ ^ k + 2 * (4 : ℝ)⁻¹ ^ k) := by
    have hd := generalizedMoment_two_mul_nat_le μ (2 ^ (k + 1)) ht_inv_pos
    rw [Nat.cast_pow, Nat.cast_ofNat] at hd
    calc (2 * (4 : ℝ)⁻¹ ^ k) * (generalizedMoment μ 2 ((2 : ℝ) ^ (k + 1) * t⁻¹)).toReal
        ≤ (2 * (4 : ℝ)⁻¹ ^ k) * ((2 * (2 : ℝ) ^ (k + 1) + 1) * C₀) :=
          mul_le_mul_of_nonneg_left hd (by positivity)
      _ = C₀ * (8 * ((4 : ℝ)⁻¹ * 2) ^ k + 2 * (4 : ℝ)⁻¹ ^ k) := by rw [pow_succ, mul_pow]; ring
      _ = C₀ * (8 * (2 : ℝ)⁻¹ ^ k + 2 * (4 : ℝ)⁻¹ ^ k) := by congr 3; norm_num
  have hsum1 : HasSum (fun k : ℕ ↦ 8 * (2 : ℝ)⁻¹ ^ k) 16 := by
    simpa [show (8 : ℝ) * (1 - (2 : ℝ)⁻¹)⁻¹ = 16 by norm_num] using
      (hasSum_geometric_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left 8
  have hsum2 : HasSum (fun k : ℕ ↦ 2 * (4 : ℝ)⁻¹ ^ k) (8 / 3 : ℝ) := by
    simpa [show (2 : ℝ) * (1 - (4 : ℝ)⁻¹)⁻¹ = 8 / 3 by norm_num] using
      (hasSum_geometric_of_lt_one (by positivity) (by norm_num : (4 : ℝ)⁻¹ < 1)).mul_left 2
  have hsum12 : HasSum (fun k : ℕ ↦ C₀ * (8 * (2 : ℝ)⁻¹ ^ k + 2 * (4 : ℝ)⁻¹ ^ k))
      (C₀ * (56 / 3 : ℝ)) := by
    simpa [show (16 : ℝ) + 8 / 3 = 56 / 3 by norm_num] using (hsum1.add hsum2).mul_left C₀
  have hdom_summ : Summable fun k : ℕ ↦
      (2 * (4 : ℝ)⁻¹ ^ k) * (generalizedMoment μ 2 ((2 : ℝ) ^ (k + 1) * t⁻¹)).toReal :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hk_le hsum12.summable
  have htsum_le : (∑' k : ℕ, (2 * (4 : ℝ)⁻¹ ^ k) *
      (generalizedMoment μ 2 ((2 : ℝ) ^ (k + 1) * t⁻¹)).toReal) ≤ C₀ * (56 / 3 : ℝ) :=
    (hdom_summ.tsum_le_tsum hk_le hsum12.summable).trans_eq hsum12.tsum_eq
  calc returnProbability μ t
      ≤ Real.exp 2 * ∫ p : ℝ × ℝ,
          (2 * t⁻¹ ^ 2) / (4 * t⁻¹ ^ 2 + (p.1 - p.2) ^ 2) ∂(μ.prod μ) :=
        returnProbability_le_poisson_double_integral μ ht
    _ ≤ Real.exp 2 * ((1 / 2 : ℝ) * C₀ + ∑' k : ℕ, (2 * (4 : ℝ)⁻¹ ^ k) *
          (generalizedMoment μ 2 ((2 : ℝ) ^ (k + 1) * t⁻¹)).toReal) :=
        mul_le_mul_of_nonneg_left (poisson_double_integral_le_tsum_generalizedMoment μ ht)
          (Real.exp_pos 2).le
    _ ≤ Real.exp 2 * ((1 / 2 : ℝ) * C₀ + C₀ * (56 / 3 : ℝ)) := by gcongr
    _ = (115 / 6 : ℝ) * Real.exp 2 * C₀ := by ring

/-- For any nonzero finite Borel measure `μ` on `ℝ` and `t > 0`, `0 < returnProbability μ t`. -/
theorem returnProbability_pos {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≠ 0) {t : ℝ}
    (ht : 0 < t) : 0 < returnProbability μ t := by
  have hsin_pos : 0 < Real.sin (1 / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
  exact lt_of_lt_of_le
    (mul_pos (by positivity) (generalizedMoment_two_toReal_pos hμ (inv_pos.2 ht)))
    (two_mul_sin_half_sq_mul_generalizedMoment_le_returnProbability μ ht)

private lemma filter_map_inv_atTop_eq_nhdsGT_zero :
    Filter.map (fun t : ℝ ↦ t⁻¹) atTop = 𝓝[>] (0 : ℝ) := by
  refine le_antisymm tendsto_inv_atTop_nhdsGT_zero fun s hs ↦ ?_
  have hmem := tendsto_inv_nhdsGT_zero hs; rw [mem_map] at hmem
  filter_upwards [hmem] with ε hε; simpa using hε

private lemma tendsto_const_div_log_atTop (K : ℝ) :
    Tendsto (fun t : ℝ ↦ ((Real.log K / Real.log t : ℝ) : EReal)) atTop (𝓝 0) := by
  rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.tendsto_coe]
  simpa [mul_zero, div_eq_mul_inv] using (tendsto_const_nhds (x := Real.log K)).mul
    (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)

private lemma returnProbability_log_sandwich {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    let c₀ : ℝ := 2 * Real.sin (1 / 2) ^ 2
    let C₁ : ℝ := (115 / 6 : ℝ) * Real.exp 2
    let u : ℝ → EReal := fun t ↦
      ((Real.log ((generalizedMoment μ 2 t⁻¹).toReal) / Real.log t : ℝ) : EReal)
    let w : ℝ → EReal := fun t ↦ ((Real.log (returnProbability μ t) / Real.log t : ℝ) : EReal)
    (w ≤ᶠ[atTop] (fun t ↦ ((Real.log C₁ / Real.log t : ℝ) : EReal)) + u) ∧
      ((fun t ↦ ((Real.log c₀ / Real.log t : ℝ) : EReal)) + u ≤ᶠ[atTop] w) := by
  intro c₀ C₁ u w
  have hc₀_pos : 0 < c₀ := by
    have := Real.sin_pos_of_pos_of_lt_pi (x := 1 / 2) (by norm_num) (by linarith [Real.two_le_pi])
    dsimp only [c₀]; positivity
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
  refine ⟨?_, ?_⟩
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hgm_pos := generalizedMoment_two_toReal_pos hμ (inv_pos.2 ht0)
    dsimp only [Pi.add_apply, w, u]; rw [← EReal.coe_add, EReal.coe_le_coe_iff, ← add_div]
    exact div_le_div_of_nonneg_right
      ((Real.log_le_log (returnProbability_pos hμ ht0)
        (returnProbability_le_mul_generalizedMoment μ ht0)).trans_eq
        (Real.log_mul hC₁_pos.ne' hgm_pos.ne')) (Real.log_pos ht).le
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hgm_pos := generalizedMoment_two_toReal_pos hμ (inv_pos.2 ht0)
    dsimp only [Pi.add_apply, w, u]; rw [← EReal.coe_add, EReal.coe_le_coe_iff, ← add_div]
    exact div_le_div_of_nonneg_right
      ((Real.log_mul hc₀_pos.ne' hgm_pos.ne').symm.trans_le
        (Real.log_le_log (mul_pos hc₀_pos hgm_pos)
          (two_mul_sin_half_sq_mul_generalizedMoment_le_returnProbability μ ht0)))
      (Real.log_pos ht).le

/-- **Barbaroux–Combes–Montcho–Holschneider lower return-decay identity**: for nonzero finite `μ`,
`liminf_{t → ∞} (log (returnProbability μ t) / log t) = -upperGeneralizedDim μ 2`. -/
theorem liminf_log_returnProbability_div_log {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    Filter.liminf (fun t : ℝ ↦ ((Real.log (returnProbability μ t) / Real.log t : ℝ) : EReal))
      Filter.atTop = -upperGeneralizedDim μ 2 := by
  let g : ℝ → EReal := fun ε ↦
    ((Real.log ((generalizedMoment μ 2 ε).toReal) / Real.log ε : ℝ) : EReal)
  have hdim : upperGeneralizedDim μ 2 = Filter.limsup g (𝓝[>] 0) :=
    (upperGeneralizedDim_two_eq_bochner hμ).trans <| limsup_congr <| Eventually.of_forall
      fun ε ↦ by dsimp only [g]; rw [← generalizedMoment_two_toReal_eq_bochner μ]
  rw [hdim, ← filter_map_inv_atTop_eq_nhdsGT_zero, ← Filter.limsup_comp, ← EReal.liminf_neg]
  have hinv : Filter.liminf (- (g ∘ fun t : ℝ ↦ t⁻¹)) atTop =
      Filter.liminf (fun t : ℝ ↦ ((Real.log ((generalizedMoment μ 2 t⁻¹).toReal) /
        Real.log t : ℝ) : EReal)) atTop := by
    refine liminf_congr ?_; filter_upwards [eventually_gt_atTop (1 : ℝ)] with t _
    dsimp only [Pi.neg_apply, Function.comp_apply, g]
    rw [← EReal.coe_neg, Real.log_inv, div_neg, neg_neg]
  rw [hinv]
  obtain ⟨hle, hge⟩ := returnProbability_log_sandwich hμ
  have he1 := (tendsto_const_div_log_atTop ((115 / 6 : ℝ) * Real.exp 2)).limsup_eq
  refine le_antisymm
    ((liminf_le_liminf hle).trans ((EReal.liminf_add_le
      (Or.inl (by rw [he1]; exact EReal.zero_ne_bot))
      (Or.inl (by rw [he1]; exact EReal.zero_ne_top))).trans_eq (by rw [he1, zero_add]))) ?_
  have hadd := @EReal.le_liminf_add ℝ atTop
    (fun t ↦ ((Real.log (2 * Real.sin (1 / 2) ^ 2) / Real.log t : ℝ) : EReal))
    (fun t ↦ ((Real.log ((generalizedMoment μ 2 t⁻¹).toReal) / Real.log t : ℝ) : EReal))
  rw [(tendsto_const_div_log_atTop (2 * Real.sin (1 / 2) ^ 2)).liminf_eq, zero_add] at hadd
  exact hadd.trans (liminf_le_liminf hge)

/-- **Barbaroux–Combes–Montcho–Holschneider upper return-decay identity**: for nonzero finite `μ`,
`limsup_{t → ∞} (log (returnProbability μ t) / log t) = -lowerGeneralizedDim μ 2`. -/
theorem limsup_log_returnProbability_div_log {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    Filter.limsup (fun t : ℝ ↦ ((Real.log (returnProbability μ t) / Real.log t : ℝ) : EReal))
      Filter.atTop = -lowerGeneralizedDim μ 2 := by
  let g : ℝ → EReal := fun ε ↦
    ((Real.log ((generalizedMoment μ 2 ε).toReal) / Real.log ε : ℝ) : EReal)
  have hdim : lowerGeneralizedDim μ 2 = Filter.liminf g (𝓝[>] 0) :=
    (lowerGeneralizedDim_two_eq_bochner hμ).trans <| liminf_congr <| Eventually.of_forall
      fun ε ↦ by dsimp only [g]; rw [← generalizedMoment_two_toReal_eq_bochner μ]
  rw [hdim, ← filter_map_inv_atTop_eq_nhdsGT_zero, ← Filter.liminf_comp, ← EReal.limsup_neg]
  have hinv : Filter.limsup (- (g ∘ fun t : ℝ ↦ t⁻¹)) atTop =
      Filter.limsup (fun t : ℝ ↦ ((Real.log ((generalizedMoment μ 2 t⁻¹).toReal) /
        Real.log t : ℝ) : EReal)) atTop := by
    refine limsup_congr ?_; filter_upwards [eventually_gt_atTop (1 : ℝ)] with t _
    dsimp only [Pi.neg_apply, Function.comp_apply, g]
    rw [← EReal.coe_neg, Real.log_inv, div_neg, neg_neg]
  rw [hinv]
  obtain ⟨hle, hge⟩ := returnProbability_log_sandwich hμ
  have he1 := (tendsto_const_div_log_atTop ((115 / 6 : ℝ) * Real.exp 2)).limsup_eq
  refine le_antisymm
    ((limsup_le_limsup hle).trans ((EReal.limsup_add_le
      (Or.inl (by rw [he1]; exact EReal.zero_ne_bot))
      (Or.inl (by rw [he1]; exact EReal.zero_ne_top))).trans_eq (by rw [he1, zero_add]))) ?_
  have hadd := @EReal.le_limsup_add ℝ atTop
    (fun t ↦ ((Real.log ((generalizedMoment μ 2 t⁻¹).toReal) / Real.log t : ℝ) : EReal))
    (fun t ↦ ((Real.log (2 * Real.sin (1 / 2) ^ 2) / Real.log t : ℝ) : EReal))
  rw [(tendsto_const_div_log_atTop (2 * Real.sin (1 / 2) ^ 2)).liminf_eq, add_zero,
    add_comm] at hadd
  exact hadd.trans (limsup_le_limsup hge)

private lemma tendsto_one_div_succ_ereal :
    Tendsto (fun n : ℕ ↦ ((1 / ((n + 1 : ℕ) : ℝ) : ℝ) : EReal)) atTop (𝓝 0) := by
  rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.tendsto_coe]
  have h := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  exact h.congr fun n ↦ by simp [one_div]

/-- **Power-law fast-decay oscillation criterion via `D_μ^+(2)`**: for nonzero finite `μ` and
`α : ℝ`, `∀ k ≥ 1, liminf t^{α - 1/k} W_μ(t) = 0` iff `(α : EReal) ≤ upperGeneralizedDim μ 2`. -/
theorem forall_liminf_rpow_mul_returnProbability_eq_zero_iff {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) (α : ℝ) :
    (∀ k : ℕ, 1 ≤ k →
      Filter.liminf (fun t : ℝ ↦ ((t ^ (α - 1 / (k : ℝ)) * returnProbability μ t : ℝ) : EReal))
        Filter.atTop = 0) ↔
      (α : EReal) ≤ upperGeneralizedDim μ 2 := by
  let w : ℝ → EReal := fun t ↦ ((Real.log (returnProbability μ t) / Real.log t : ℝ) : EReal)
  constructor
  · intro h
    suffices ∀ k : ℕ, 1 ≤ k → ((α - 1 / (k : ℝ) : ℝ) : EReal) ≤ upperGeneralizedDim μ 2 by
      have hlim : Tendsto (fun n : ℕ ↦ ((α - 1 / ((n + 1 : ℕ) : ℝ) : ℝ) : EReal))
          atTop (𝓝 (α : EReal)) := by
        rw [EReal.tendsto_coe]
        have hinv := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        simpa [sub_zero, one_div] using (tendsto_const_nhds (x := α)).sub hinv
      exact le_of_tendsto' hlim fun n ↦ this (n + 1) (Nat.succ_pos n)
    intro k hk
    have hlt1 : Filter.liminf (fun t : ℝ ↦
        ((t ^ (α - 1 / (k : ℝ)) * returnProbability μ t : ℝ) : EReal)) atTop <
        ((1 : ℝ) : EReal) := by rw [h k hk]; exact_mod_cast zero_lt_one
    have hfreq := frequently_lt_of_liminf_lt (by isBoundedDefault) hlt1
    have hfreq_w : ∃ᶠ t : ℝ in atTop, w t ≤ ((-(α - 1 / (k : ℝ)) : ℝ) : EReal) := by
      refine (hfreq.and_eventually (eventually_gt_atTop (1 : ℝ))).mono fun t ⟨hlt, ht1⟩ ↦ ?_
      rw [EReal.coe_lt_coe_iff] at hlt; rw [EReal.coe_le_coe_iff]
      have ht0 : 0 < t := zero_lt_one.trans ht1
      have hW_pos := returnProbability_pos hμ ht0
      have hlog_lt := Real.log_neg (mul_pos (Real.rpow_pos_of_pos ht0 _) hW_pos) hlt
      rw [Real.log_mul (Real.rpow_pos_of_pos ht0 _).ne' hW_pos.ne', Real.log_rpow ht0] at hlog_lt
      exact (div_le_iff₀ (Real.log_pos ht1)).2 (by linarith)
    have hliminf_w := liminf_le_of_frequently_le' hfreq_w
    rw [liminf_log_returnProbability_div_log hμ, EReal.coe_neg] at hliminf_w
    exact EReal.neg_le_neg_iff.1 hliminf_w
  · intro hα k hk
    have hk_pos : 0 < (k : ℝ) := by exact_mod_cast hk
    let β : ℝ := α - 1 / (k : ℝ); let γ : ℝ := α - 1 / (2 * (k : ℝ))
    have hβγ : β < γ := by
      dsimp only [β, γ]
      linarith [one_div_lt_one_div_of_lt hk_pos (by linarith : (k : ℝ) < 2 * (k : ℝ))]
    have hγ_lt : (γ : EReal) < upperGeneralizedDim μ 2 :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.2
        (by dsimp only [γ]; linarith [div_pos zero_lt_one (by positivity : 0 < 2 * (k : ℝ))])) hα
    have hw_lt : Filter.liminf w atTop < ((-γ : ℝ) : EReal) := by
      rw [liminf_log_returnProbability_div_log hμ, EReal.coe_neg]
      exact EReal.neg_lt_neg_iff.2 hγ_lt
    have hfreq_w := frequently_lt_of_liminf_lt (by isBoundedDefault) hw_lt
    have hnonneg : 0 ≤ Filter.liminf
        (fun t : ℝ ↦ ((t ^ β * returnProbability μ t : ℝ) : EReal)) atTop := by
      rw [← liminf_const (f := atTop (α := ℝ)) (0 : EReal)]
      refine liminf_le_liminf ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact EReal.coe_nonneg.2 (mul_nonneg (Real.rpow_nonneg ht.le β)
        (returnProbability_nonneg μ ht.le))
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_) hnonneg
    rcases eq_or_ne y ⊤ with rfl | hy_top
    · exact le_top
    · lift y to ℝ using ⟨hy_top, ((EReal.bot_lt_zero).trans hy).ne'⟩
      have htend0 : Tendsto (fun t : ℝ ↦ t ^ (β - γ)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < -(β - γ))).congr fun _ ↦ by rw [neg_neg]
      have hev_small := htend0.eventually (gt_mem_nhds (EReal.coe_pos.1 hy))
      refine liminf_le_of_frequently_le' <|
        (hfreq_w.and_eventually (hev_small.and (eventually_gt_atTop (1 : ℝ)))).mono
          fun t ⟨hwt, hty, ht1⟩ ↦ ?_
      rw [EReal.coe_lt_coe_iff] at hwt; rw [EReal.coe_le_coe_iff]
      have ht0 : 0 < t := zero_lt_one.trans ht1
      have hlogW := (div_lt_iff₀ (Real.log_pos ht1)).1 hwt
      have hW_lt : returnProbability μ t ≤ t ^ (-γ) := by
        rw [Real.rpow_def_of_pos ht0, mul_comm]
        exact (Real.exp_log (returnProbability_pos hμ ht0)).symm.trans_le
          (Real.exp_le_exp.2 hlogW.le)
      exact (mul_le_mul_of_nonneg_left hW_lt (Real.rpow_nonneg ht0.le β)).trans
        (by rw [← Real.rpow_add ht0, show β + -γ = β - γ by ring]; exact hty.le)

/-- **Power-law slow-decay oscillation criterion via `D_μ^-(2)`**: for nonzero finite `μ`,
`∀ k ≥ 1, limsup_{t → ∞} t^{1/k} W_μ(t) = ⊤` iff `lowerGeneralizedDim μ 2 = 0`. -/
theorem forall_limsup_rpow_mul_returnProbability_eq_top_iff {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) :
    (∀ k : ℕ, 1 ≤ k →
      Filter.limsup (fun t : ℝ ↦ ((t ^ (1 / (k : ℝ)) * returnProbability μ t : ℝ) : EReal))
        Filter.atTop = ⊤) ↔
      lowerGeneralizedDim μ 2 = 0 := by
  let w : ℝ → EReal := fun t ↦ ((Real.log (returnProbability μ t) / Real.log t : ℝ) : EReal)
  constructor
  · intro h
    refine le_antisymm ?_ (lowerGeneralizedDim_two_nonneg hμ)
    suffices ∀ k : ℕ, 1 ≤ k → lowerGeneralizedDim μ 2 ≤ ((1 / (k : ℝ) : ℝ) : EReal) from
      ge_of_tendsto' tendsto_one_div_succ_ereal fun n ↦ this (n + 1) (Nat.succ_pos n)
    intro k hk
    have hgt1 : ((1 : ℝ) : EReal) < Filter.limsup
        (fun t : ℝ ↦ ((t ^ (1 / (k : ℝ)) * returnProbability μ t : ℝ) : EReal)) atTop := by
      rw [h k hk]; exact EReal.coe_lt_top 1
    have hfreq := frequently_lt_of_lt_limsup (by isBoundedDefault) hgt1
    have hfreq_w : ∃ᶠ t : ℝ in atTop, ((- (1 / (k : ℝ)) : ℝ) : EReal) ≤ w t := by
      refine (hfreq.and_eventually (eventually_gt_atTop (1 : ℝ))).mono fun t ⟨hgt, ht1⟩ ↦ ?_
      rw [EReal.coe_lt_coe_iff] at hgt; rw [EReal.coe_le_coe_iff]
      have ht0 : 0 < t := zero_lt_one.trans ht1
      have hW_pos := returnProbability_pos hμ ht0
      have hlog_pos := Real.log_pos hgt
      rw [Real.log_mul (Real.rpow_pos_of_pos ht0 _).ne' hW_pos.ne', Real.log_rpow ht0] at hlog_pos
      exact (le_div_iff₀ (Real.log_pos ht1)).2 (by linarith)
    have hlimsup_w := le_limsup_of_frequently_le hfreq_w
    rw [limsup_log_returnProbability_div_log hμ, EReal.coe_neg] at hlimsup_w
    exact EReal.neg_le_neg_iff.1 hlimsup_w
  · intro h0 k hk
    have hk_pos : 0 < (k : ℝ) := by exact_mod_cast hk
    let δ : ℝ := 1 / (2 * (k : ℝ))
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    have hw_gt : ((-δ : ℝ) : EReal) < Filter.limsup w atTop := by
      rw [limsup_log_returnProbability_div_log hμ, h0, neg_zero]
      exact EReal.coe_neg'.2 (neg_lt_zero.2 hδ_pos)
    have hfreq_w := frequently_lt_of_lt_limsup (by isBoundedDefault) hw_gt
    rw [eq_top_iff]
    refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
    rcases eq_or_ne y ⊥ with rfl | hy_bot
    · exact bot_le
    · lift y to ℝ using ⟨hy.ne_top, hy_bot⟩
      have hev_large := (tendsto_rpow_atTop hδ_pos).eventually_ge_atTop y
      refine le_limsup_of_frequently_le <|
        (hfreq_w.and_eventually (hev_large.and (eventually_gt_atTop (1 : ℝ)))).mono
          fun t ⟨hwt, hty, ht1⟩ ↦ ?_
      rw [EReal.coe_lt_coe_iff] at hwt; rw [EReal.coe_le_coe_iff]
      have ht0 : 0 < t := zero_lt_one.trans ht1
      have hlogW := (lt_div_iff₀ (Real.log_pos ht1)).1 hwt
      have hW_ge : t ^ (-δ) ≤ returnProbability μ t := by
        rw [Real.rpow_def_of_pos ht0, mul_comm]
        exact (Real.exp_le_exp.2 hlogW.le).trans_eq (Real.exp_log (returnProbability_pos hμ ht0))
      have hexp_eq : 1 / (k : ℝ) + -δ = δ := by dsimp only [δ]; field_simp [hk_pos.ne']; ring
      exact hty.trans ((by rw [← Real.rpow_add ht0, hexp_eq] : t ^ δ = _).trans_le
        (mul_le_mul_of_nonneg_left hW_ge (Real.rpow_nonneg ht0.le _)))

end PaperLib.MeasureTheory.Measure

namespace PaperLib.ProjValMeasure

open TauCeti TauCeti.ProjValMeasure PaperLib.MeasureTheory.Measure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma diag_ne_zero_of_ne_zero (P : ProjValMeasure ℝ H) {ψ : H} (hψ : ψ ≠ 0) :
    P.diag ψ ≠ 0 := by
  intro h0
  have huniv : (P.diag ψ).real Set.univ = 0 := by simp [h0]
  rw [P.diag_real_univ ψ, sq_eq_zero_iff, norm_eq_zero] at huniv; exact hψ huniv

/-- **Correlation-dimension lower return-decay identity for PVMs**. -/
theorem liminf_log_returnProbability_div_log (P : ProjValMeasure ℝ H) {ψ : H} (hψ : ψ ≠ 0) :
    Filter.liminf (fun t : ℝ ↦ ((Real.log (returnProbability P ψ t) / Real.log t : ℝ) : EReal))
      Filter.atTop = -upperGeneralizedDim (P.diag ψ) 2 := by
  simp_rw [returnProbability_eq_diag P ψ]
  exact PaperLib.MeasureTheory.Measure.liminf_log_returnProbability_div_log
    (diag_ne_zero_of_ne_zero P hψ)

/-- **Correlation-dimension upper return-decay identity for PVMs**. -/
theorem limsup_log_returnProbability_div_log (P : ProjValMeasure ℝ H) {ψ : H} (hψ : ψ ≠ 0) :
    Filter.limsup (fun t : ℝ ↦ ((Real.log (returnProbability P ψ t) / Real.log t : ℝ) : EReal))
      Filter.atTop = -lowerGeneralizedDim (P.diag ψ) 2 := by
  simp_rw [returnProbability_eq_diag P ψ]
  exact PaperLib.MeasureTheory.Measure.limsup_log_returnProbability_div_log
    (diag_ne_zero_of_ne_zero P hψ)

end PaperLib.ProjValMeasure

namespace PaperLib.ContinuousLinearMap

open PaperLib.ProjValMeasure PaperLib.MeasureTheory.Measure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Correlation-dimension lower return-decay identity for bounded self-adjoint operators**. -/
theorem liminf_log_returnProbability_div_log (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) {ψ : H}
    (hψ : ψ ≠ 0) :
    Filter.liminf (fun t : ℝ ↦ ((Real.log (returnProbability T ψ t) / Real.log t : ℝ) : EReal))
      Filter.atTop = -upperGeneralizedDim ((T.realSpectralPVM hT).diag ψ) 2 := by
  simp_rw [returnProbability_eq_realSpectralPVM T hT ψ]
  exact PaperLib.ProjValMeasure.liminf_log_returnProbability_div_log (T.realSpectralPVM hT) hψ

/-- **Correlation-dimension upper return-decay identity for bounded self-adjoint operators**. -/
theorem limsup_log_returnProbability_div_log (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) {ψ : H}
    (hψ : ψ ≠ 0) :
    Filter.limsup (fun t : ℝ ↦ ((Real.log (returnProbability T ψ t) / Real.log t : ℝ) : EReal))
      Filter.atTop = -lowerGeneralizedDim ((T.realSpectralPVM hT).diag ψ) 2 := by
  simp_rw [returnProbability_eq_realSpectralPVM T hT ψ]
  exact PaperLib.ProjValMeasure.limsup_log_returnProbability_div_log (T.realSpectralPVM hT) hψ

end PaperLib.ContinuousLinearMap

/-! ### 5. Positive and negative separation witnesses -/

namespace PaperLib.MeasureTheory.Measure

open _root_.MeasureTheory _root_.MeasureTheory.Measure

/-- For `t > 0`, the point mass `Measure.dirac 0` has constant return probability `1`. -/
theorem returnProbability_dirac_zero {t : ℝ} (ht : 0 < t) :
    returnProbability (Measure.dirac (0 : ℝ)) t = 1 := by
  have hf (s : ℝ) : Reflectionless.measureFourier (Measure.dirac (0 : ℝ)) s = 1 := by
    rw [Reflectionless.measureFourier_def, integral_dirac]; simp
  rw [returnProbability_def]
  simp_rw [hf, norm_one, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  exact inv_mul_cancel₀ ht.ne'

private lemma generalizedMoment_two_dirac_zero {ε : ℝ} (hε : 0 < ε) :
    generalizedMoment (Measure.dirac (0 : ℝ)) 2 ε = 1 := by
  rw [generalizedMoment_two_eq, lintegral_dirac' _ (measurable_measure_ball _ ε)]
  exact Measure.dirac_apply_of_mem (Metric.mem_ball_self hε)

/-- The point mass `Measure.dirac 0` has lower correlation dimension `0`. -/
theorem lowerGeneralizedDim_two_dirac_zero :
    lowerGeneralizedDim (Measure.dirac (0 : ℝ)) 2 = 0 := by
  rw [lowerGeneralizedDim_def]; refine (liminf_congr ?_).trans (liminf_const 0)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [generalizedMoment_two_dirac_zero hε, ENNReal.log_one, mul_zero]

/-- The point mass `Measure.dirac 0` has upper correlation dimension `0`. -/
theorem upperGeneralizedDim_two_dirac_zero :
    upperGeneralizedDim (Measure.dirac (0 : ℝ)) 2 = 0 := by
  rw [upperGeneralizedDim_def]; refine (limsup_congr ?_).trans (limsup_const 0)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [generalizedMoment_two_dirac_zero hε, ENNReal.log_one, mul_zero]

private instance isFiniteMeasure_volume_restrict_Icc :
    IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
      exact ENNReal.ofReal_lt_top⟩

private lemma volume_restrict_Icc_ne_zero : (volume.restrict (Icc (0 : ℝ) 1)) ≠ 0 := by
  intro h0
  have h1 : (volume.restrict (Icc (0 : ℝ) 1)) (Icc 0 1) = 0 := by simp [h0]
  rw [Measure.restrict_apply measurableSet_Icc, inter_self, Real.volume_Icc] at h1
  norm_num at h1

/-- Lebesgue measure restricted to `[0, 1]` is uniformly `1`-Hölder continuous (`U1H`). -/
theorem isUniformHolder_one_volume_restrict_Icc :
    IsUniformHolder 1 (volume.restrict (Icc (0 : ℝ) 1)) := by
  refine IsUniformHolder.mono_measure Measure.restrict_le_self ?_
  refine isUniformHolder_iff_Ioo.2 ⟨2, by norm_num, fun a b hab _ ↦ ⟨by simp, ?_⟩⟩
  rw [Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.2 hab).le, Real.rpow_one]
  linarith [sub_pos.2 hab]

/-- Lebesgue measure restricted to `[0, 1]` has lower correlation dimension `1`. -/
theorem lowerGeneralizedDim_two_volume_restrict_Icc :
    lowerGeneralizedDim (volume.restrict (Icc (0 : ℝ) 1)) 2 = 1 := by
  set μ := volume.restrict (Icc (0 : ℝ) 1)
  have hμ : μ ≠ 0 := volume_restrict_Icc_ne_zero
  refine le_antisymm
    ((lowerGeneralizedDim_le_upperGeneralizedDim μ 2).trans (upperGeneralizedDim_two_le_one hμ))
    ?_
  rw [lowerGeneralizedDim_two_eq_bochner hμ,
    ← (tendsto_add_log_div_log_nhdsGT_zero (Real.log 2)).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε_pos, hε_lt⟩
  rw [EReal.coe_le_coe_iff]
  have hpos := generalizedMoment_two_toReal_pos hμ hε_pos
  rw [generalizedMoment_two_toReal_eq_bochner μ ε] at hpos
  have hpt (x : ℝ) : (μ (Metric.ball x ε)).toReal ≤ 2 * ε := by
    have hle : μ (Metric.ball x ε) ≤ ENNReal.ofReal (2 * ε) :=
      (Measure.restrict_apply_le _ _).trans_eq <| by
        rw [Real.ball_eq_Ioo, Real.volume_Ioo]; congr 1; ring
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hint_le : ∫ x, (μ (Metric.ball x ε)).toReal ∂μ ≤ 2 * ε := by
    refine (integral_mono (integrable_measure_ball_toReal μ ε) (integrable_const _) hpt).trans_eq ?_
    rw [integral_const, smul_eq_mul, Measure.real_def,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
    norm_num
  exact div_le_div_of_nonpos_of_le (Real.log_neg hε_pos hε_lt).le
    ((Real.log_le_log hpos hint_le).trans_eq (Real.log_mul two_ne_zero hε_pos.ne'))

/-- Lebesgue measure restricted to `[0, 1]` has upper correlation dimension `1`. -/
theorem upperGeneralizedDim_two_volume_restrict_Icc :
    upperGeneralizedDim (volume.restrict (Icc (0 : ℝ) 1)) 2 = 1 :=
  le_antisymm
    (upperGeneralizedDim_two_le_one volume_restrict_Icc_ne_zero)
    (lowerGeneralizedDim_two_volume_restrict_Icc ▸
      lowerGeneralizedDim_le_upperGeneralizedDim (volume.restrict (Icc (0 : ℝ) 1)) 2)

end PaperLib.MeasureTheory.Measure
