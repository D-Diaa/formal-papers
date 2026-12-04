module

public import PaperLib.Probability.Distributions.UniformSphere
public import Mathlib.Probability.Distributions.Beta

import TauCeti.Probability.Distributions.Beta.Quantile
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Power-Law Transformations and Normalized Lower-Level Restrictions

General power-law transformation and conditional lower-level restriction of a real Borel
probability distribution `ρ` (Zabinsky, Bulger, Khompatraporn 2010), built on
`ProbabilityTheory.cdf`, `StieltjesFunction`, `ProbabilityTheory.cond`, `TauCeti.Probability.Cdf`,
`TauCeti.Probability.Quantile`, and `TauCeti.Probability.Distributions.Beta`:

1. **Power-law Stieltjes function and measure**: for a real probability measure `ρ` and shape
   `lam > 0`, `PaperLib.ProbabilityTheory.powerLawStieltjes ρ lam` and
   `PaperLib.ProbabilityTheory.powerLawMeasure ρ lam` construct the Borel probability measure whose
   CDF is
   `y ↦ (cdf ρ y) ^ lam` (totalized to `0` when `lam ≤ 0` or `¬ IsProbabilityMeasure ρ`),
   together with CDF evaluation, continuity, null-singleton inheritance, and `HasContinuousCDF`.
2. **Normalized lower-level restriction**: `PaperLib.ProbabilityTheory.condPowerLawMeasure ρ lam y`
defines
   `(powerLawMeasure ρ lam)[|Set.Iic y]`, proving probability normalization for `0 < lam` and
   `0 < cdf ρ y`, closed-form CDF `(cdf ρ z / cdf ρ y) ^ lam` below `y` and `1` above `y`, CDF
   continuity, and null-singleton inheritance.
3. **Almost-everywhere positivity, Beta pushforwards, and Radon–Nikodym densities**:
   `ae_cdf_pos_powerLawMeasure`, `ae_cdf_pos_condPowerLawMeasure`, `ae_lt_condPowerLawMeasure`,
   the Beta pushforwards `(powerLawMeasure ρ lam).map (cdf ρ) = betaMeasure lam 1` and
   `(condPowerLawMeasure ρ lam y).map (cdf ρ) = (betaMeasure lam 1).map (fun u ↦ cdf ρ y * u)`,
   and the `withDensity` presentations against `ρ` and `ρ.restrict (Set.Iic y)`.
4. **Layer-cake / Tonelli expectation of improvement `y - z`**: integrability and the exact
   identity `∫ z, (y - z) ∂condPowerLawMeasure ρ lam y = (cdf ρ y) ^ (-lam) * ∫ z in Iic y,
   (cdf ρ z) ^ lam`.
5. **Active witnesses and sharpness**: concrete evaluations on `TauCeti.Probability.uniformMeasure
   0 1` and `ProbabilityTheory.expMeasure 1`, together with an atomic `Measure.dirac 0` sharpness
   witness showing that continuity of `cdf ρ` cannot be dropped from `ae_lt_condPowerLawMeasure`.

## Main declarations

* `PaperLib.ProbabilityTheory.powerLawStieltjes`, `PaperLib.ProbabilityTheory.powerLawMeasure`,
  `PaperLib.ProbabilityTheory.powerLawMeasure_def`,
  `PaperLib.ProbabilityTheory.cdf_powerLawMeasure_eq`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_powerLawMeasure`,
  `PaperLib.ProbabilityTheory.continuous_cdf_powerLawMeasure`,
  `PaperLib.ProbabilityTheory.nullSingletonClass_powerLawMeasure`.
* `PaperLib.ProbabilityTheory.condPowerLawMeasure`,
  `PaperLib.ProbabilityTheory.condPowerLawMeasure_def`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_condPowerLawMeasure`,
  `PaperLib.ProbabilityTheory.cdf_condPowerLawMeasure`,
  `PaperLib.ProbabilityTheory.continuous_cdf_condPowerLawMeasure`,
  `PaperLib.ProbabilityTheory.nullSingletonClass_condPowerLawMeasure`.
* `PaperLib.ProbabilityTheory.ae_cdf_pos_powerLawMeasure`,
  `PaperLib.ProbabilityTheory.ae_cdf_pos_condPowerLawMeasure`,
  `PaperLib.ProbabilityTheory.ae_lt_condPowerLawMeasure`,
  `PaperLib.ProbabilityTheory.map_cdf_powerLawMeasure`,
  `PaperLib.ProbabilityTheory.map_cdf_condPowerLawMeasure`,
  `PaperLib.ProbabilityTheory.powerLawMeasure_eq_withDensity`,
  `PaperLib.ProbabilityTheory.condPowerLawMeasure_eq_withDensity`.
* `PaperLib.ProbabilityTheory.integrable_sub_condPowerLawMeasure`,
  `PaperLib.ProbabilityTheory.integral_sub_condPowerLawMeasure`.

## References

* Z. B. Zabinsky, D. W. Bulger, and C. Khompatraporn, *Stopping and restarting strategy for
  stochastic sequential search in global optimization*, Journal of Global Optimization 46 (2010),
  273–286.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Power-law Stieltjes function and measure -/

section PowerLawMeasure

private lemma powerLaw_tendsto_atBot (ρ : Measure ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun y ↦ (cdf ρ y) ^ lam) atBot (𝓝 0) := by
  simpa only [Function.comp_def, Real.zero_rpow hlam.ne'] using
    ((Real.continuous_rpow_const hlam.le).continuousAt.tendsto).comp (tendsto_cdf_atBot ρ)

private lemma powerLaw_tendsto_atTop (ρ : Measure ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun y ↦ (cdf ρ y) ^ lam) atTop (𝓝 1) := by
  simpa only [Function.comp_def, Real.one_rpow] using
    ((Real.continuous_rpow_const hlam.le).continuousAt.tendsto).comp (tendsto_cdf_atTop ρ)

/-- The Stieltjes function `y ↦ (cdf ρ y) ^ lam` when `0 < lam` and `ρ` is a probability measure
on `ℝ`, totalized to the zero Stieltjes function otherwise. -/
def powerLawStieltjes (ρ : Measure ℝ) (lam : ℝ) : StieltjesFunction ℝ := by
  classical
  exact if h : 0 < lam ∧ IsProbabilityMeasure ρ then
    { toFun := fun y ↦ (cdf ρ y) ^ lam
      mono' := fun _ _ hxy ↦
        Real.rpow_le_rpow (cdf_nonneg ρ _) (monotone_cdf ρ hxy) h.1.le
      right_continuous' := fun x ↦
        (Real.continuous_rpow_const h.1.le).continuousAt.comp_continuousWithinAt
          ((cdf ρ).right_continuous x) }
  else 0

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.powerLawStieltjes` when `0 < lam` and `ρ`
is a
probability measure. -/
theorem powerLawStieltjes_def_of_pos (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {lam : ℝ}
    (hlam : 0 < lam) :
    (powerLawStieltjes ρ lam : ℝ → ℝ) = fun y ↦ (cdf ρ y) ^ lam := by
  classical
  ext y
  rw [powerLawStieltjes]
  split_ifs with h
  · rfl
  · exact absurd ⟨hlam, ‹_›⟩ h

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.powerLawStieltjes` when `0 < lam` and `ρ` is
a
probability measure. -/
@[simp, grind =]
theorem powerLawStieltjes_apply (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {lam : ℝ}
    (hlam : 0 < lam) (y : ℝ) :
    powerLawStieltjes ρ lam y = (cdf ρ y) ^ lam :=
  congrFun (powerLawStieltjes_def_of_pos ρ hlam) y

/-- For `lam ≤ 0`, `PaperLib.ProbabilityTheory.powerLawStieltjes` reduces to `0`. -/
@[simp]
theorem powerLawStieltjes_of_nonpos (ρ : Measure ℝ) {lam : ℝ} (hlam : lam ≤ 0) :
    powerLawStieltjes ρ lam = 0 := by
  classical
  rw [powerLawStieltjes]
  split_ifs with h
  · exact absurd h.1 hlam.not_gt
  · rfl

/-- When `ρ` is not a probability measure, `PaperLib.ProbabilityTheory.powerLawStieltjes` reduces to
`0`. -/
theorem powerLawStieltjes_of_not_isProbabilityMeasure (ρ : Measure ℝ)
    (hρ : ¬ IsProbabilityMeasure ρ) (lam : ℝ) :
    powerLawStieltjes ρ lam = 0 := by
  classical
  rw [powerLawStieltjes]
  split_ifs with h
  · exact absurd h.2 hρ
  · rfl

/-- At `lam = 1`, `PaperLib.ProbabilityTheory.powerLawStieltjes ρ 1` coincides with `cdf ρ`. -/
@[simp]
theorem powerLawStieltjes_one (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    powerLawStieltjes ρ 1 = cdf ρ := by
  ext y
  simp

private theorem tendsto_powerLawStieltjes_atBot (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (powerLawStieltjes ρ lam) atBot (𝓝 0) := by
  simpa only [powerLawStieltjes_def_of_pos ρ hlam] using powerLaw_tendsto_atBot ρ hlam

private theorem tendsto_powerLawStieltjes_atTop (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (powerLawStieltjes ρ lam) atTop (𝓝 1) := by
  simpa only [powerLawStieltjes_def_of_pos ρ hlam] using powerLaw_tendsto_atTop ρ hlam

/-- The Borel measure on `ℝ` associated with `PaperLib.ProbabilityTheory.powerLawStieltjes ρ lam`,
having
CDF `y ↦ (cdf ρ y) ^ lam` when `0 < lam` and `IsProbabilityMeasure ρ`, and totalized to `0`
otherwise. -/
def powerLawMeasure (ρ : Measure ℝ) (lam : ℝ) : Measure ℝ :=
  (powerLawStieltjes ρ lam).measure

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.powerLawMeasure`. -/
theorem powerLawMeasure_def (ρ : Measure ℝ) (lam : ℝ) :
    powerLawMeasure ρ lam = (powerLawStieltjes ρ lam).measure := (rfl)

/-- For `lam ≤ 0`, `PaperLib.ProbabilityTheory.powerLawMeasure` vanishes. -/
@[simp]
theorem powerLawMeasure_of_nonpos (ρ : Measure ℝ) {lam : ℝ} (hlam : lam ≤ 0) :
    powerLawMeasure ρ lam = 0 := by
  rw [powerLawMeasure_def, powerLawStieltjes_of_nonpos ρ hlam, StieltjesFunction.measure_zero]

/-- When `ρ` is not a probability measure, `PaperLib.ProbabilityTheory.powerLawMeasure` vanishes. -/
theorem powerLawMeasure_of_not_isProbabilityMeasure (ρ : Measure ℝ)
    (hρ : ¬ IsProbabilityMeasure ρ) (lam : ℝ) :
    powerLawMeasure ρ lam = 0 := by
  rw [powerLawMeasure_def, powerLawStieltjes_of_not_isProbabilityMeasure ρ hρ lam,
    StieltjesFunction.measure_zero]

/-- At `lam = 1`, `PaperLib.ProbabilityTheory.powerLawMeasure ρ 1` recovers `ρ`. -/
@[simp]
theorem powerLawMeasure_one (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    powerLawMeasure ρ 1 = ρ := by
  rw [powerLawMeasure_def, powerLawStieltjes_one, measure_cdf]

/-- When `ρ` is a probability measure and `0 < lam`, `PaperLib.ProbabilityTheory.powerLawMeasure ρ
lam` is a
probability measure. -/
theorem isProbabilityMeasure_powerLawMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {lam : ℝ}
    (hlam : 0 < lam) : IsProbabilityMeasure (powerLawMeasure ρ lam) := by
  rw [powerLawMeasure_def]
  exact (powerLawStieltjes ρ lam).isProbabilityMeasure
    (tendsto_powerLawStieltjes_atBot ρ hlam) (tendsto_powerLawStieltjes_atTop ρ hlam)

/-- Closed-form CDF of `PaperLib.ProbabilityTheory.powerLawMeasure ρ lam` when `IsProbabilityMeasure
ρ` and
`0 < lam`: `cdf (powerLawMeasure ρ lam) y = (cdf ρ y) ^ lam`. -/
@[simp, grind =]
theorem cdf_powerLawMeasure_eq (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {lam : ℝ}
    (hlam : 0 < lam) (y : ℝ) :
    cdf (powerLawMeasure ρ lam) y = (cdf ρ y) ^ lam := by
  rw [powerLawMeasure_def]
  have hcdf := cdf_measure_stieltjesFunction (powerLawStieltjes ρ lam)
    (tendsto_powerLawStieltjes_atBot ρ hlam) (tendsto_powerLawStieltjes_atTop ρ hlam)
  rw [hcdf, powerLawStieltjes_apply ρ hlam]

/-- If `cdf ρ` is continuous and `0 < lam`, then `cdf (powerLawMeasure ρ lam)` is continuous. -/
theorem continuous_cdf_powerLawMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {lam : ℝ}
    (hlam : 0 < lam) (hρ : Continuous (cdf ρ)) :
    Continuous (cdf (powerLawMeasure ρ lam)) := by
  have hfun : (cdf (powerLawMeasure ρ lam) : ℝ → ℝ) = fun y ↦ (cdf ρ y) ^ lam :=
    funext (cdf_powerLawMeasure_eq ρ hlam)
  rw [hfun]
  exact (Real.continuous_rpow_const hlam.le).comp hρ

/-- If `cdf ρ` is continuous, then `PaperLib.ProbabilityTheory.powerLawMeasure ρ lam` vanishes on
all
singletons for every `lam : ℝ`. -/
theorem nullSingletonClass_powerLawMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hρ : Continuous (cdf ρ)) (lam : ℝ) :
    NullSingletonClass (powerLawMeasure ρ lam) := by
  rcases le_or_gt lam 0 with hlam | hlam
  · rw [powerLawMeasure_of_nonpos ρ hlam]
    infer_instance
  · have hprob : IsProbabilityMeasure (powerLawMeasure ρ lam) :=
      isProbabilityMeasure_powerLawMeasure ρ hlam
    have hcont : Continuous (cdf (powerLawMeasure ρ lam)) :=
      continuous_cdf_powerLawMeasure ρ hlam hρ
    exact ⟨fun x ↦ (Measure.continuousAt_cdf_iff _ x).mp hcont.continuousAt⟩

/-- When `ρ` vanishes on singletons, `PaperLib.ProbabilityTheory.powerLawMeasure ρ lam` vanishes on
singletons for every `lam : ℝ`. -/
instance instNullSingletonClassPowerLawMeasure (ρ : Measure ℝ) [NullSingletonClass ρ]
    (lam : ℝ) : NullSingletonClass (powerLawMeasure ρ lam) := by
  by_cases hρ : IsProbabilityMeasure ρ
  · exact nullSingletonClass_powerLawMeasure ρ (Measure.continuous_cdf_of_noAtoms ρ) lam
  · rw [powerLawMeasure_of_not_isProbabilityMeasure ρ hρ lam]
    infer_instance

/-- The identity random variable under `PaperLib.ProbabilityTheory.powerLawMeasure ρ lam` has a
continuous
CDF whenever `cdf ρ` is continuous and `0 < lam`. -/
theorem hasContinuousCDF_id_powerLawMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {lam : ℝ}
    (hlam : 0 < lam) (hρ : Continuous (cdf ρ)) :
    HasContinuousCDF (id : ℝ → ℝ) (powerLawMeasure ρ lam) := by
  refine ⟨measurable_id.aemeasurable, ?_⟩
  simpa only [Measure.map_id] using continuous_cdf_powerLawMeasure ρ hlam hρ

end PowerLawMeasure

/-! ### 2. Normalized lower-level restriction `condPowerLawMeasure` -/

section CondPowerLawMeasure

/-- Normalized restriction of `PaperLib.ProbabilityTheory.powerLawMeasure ρ lam` to the lower
half-line
`Set.Iic y`, defined via `ProbabilityTheory.cond`. -/
def condPowerLawMeasure (ρ : Measure ℝ) (lam y : ℝ) : Measure ℝ :=
  ProbabilityTheory.cond (powerLawMeasure ρ lam) (Set.Iic y)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.condPowerLawMeasure`. -/
theorem condPowerLawMeasure_def (ρ : Measure ℝ) (lam y : ℝ) :
    condPowerLawMeasure ρ lam y = ProbabilityTheory.cond (powerLawMeasure ρ lam) (Set.Iic y) :=
  (rfl)

/-- For `lam ≤ 0`, `PaperLib.ProbabilityTheory.condPowerLawMeasure` vanishes. -/
@[simp]
theorem condPowerLawMeasure_of_nonpos (ρ : Measure ℝ) {lam : ℝ} (hlam : lam ≤ 0) (y : ℝ) :
    condPowerLawMeasure ρ lam y = 0 := by
  rw [condPowerLawMeasure_def, powerLawMeasure_of_nonpos ρ hlam, cond_eq_zero]
  simp

/-- When `ρ` is not a probability measure, `PaperLib.ProbabilityTheory.condPowerLawMeasure`
vanishes. -/
theorem condPowerLawMeasure_of_not_isProbabilityMeasure (ρ : Measure ℝ)
    (hρ : ¬ IsProbabilityMeasure ρ) (lam y : ℝ) :
    condPowerLawMeasure ρ lam y = 0 := by
  rw [condPowerLawMeasure_def, powerLawMeasure_of_not_isProbabilityMeasure ρ hρ lam, cond_eq_zero]
  simp

/-- At any level `y` with `cdf ρ y = 0`, `PaperLib.ProbabilityTheory.condPowerLawMeasure ρ lam y` is
`0`. -/
theorem condPowerLawMeasure_eq_zero_of_cdf_eq_zero (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {lam y : ℝ} (hy : cdf ρ y = 0) :
    condPowerLawMeasure ρ lam y = 0 := by
  rcases le_or_gt lam 0 with hlam | hlam
  · exact condPowerLawMeasure_of_nonpos ρ hlam y
  · have hprob : IsProbabilityMeasure (powerLawMeasure ρ lam) :=
      isProbabilityMeasure_powerLawMeasure ρ hlam
    rw [condPowerLawMeasure_def, cond_eq_zero]
    right
    rw [← ofReal_cdf (powerLawMeasure ρ lam) y, cdf_powerLawMeasure_eq ρ hlam y, hy,
      Real.zero_rpow hlam.ne', ENNReal.ofReal_zero]

/-- When `IsProbabilityMeasure ρ`, `0 < lam`, and `0 < cdf ρ y`,
`PaperLib.ProbabilityTheory.condPowerLawMeasure ρ lam y` is a probability measure. -/
theorem isProbabilityMeasure_condPowerLawMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {lam y : ℝ} (hlam : 0 < lam) (hy : 0 < cdf ρ y) :
    IsProbabilityMeasure (condPowerLawMeasure ρ lam y) := by
  have hprob : IsProbabilityMeasure (powerLawMeasure ρ lam) :=
    isProbabilityMeasure_powerLawMeasure ρ hlam
  rw [condPowerLawMeasure_def]
  refine cond_isProbabilityMeasure ?_
  rw [← ofReal_cdf (powerLawMeasure ρ lam) y, cdf_powerLawMeasure_eq ρ hlam y]
  exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hy lam)).ne'

/-- Closed-form CDF of `PaperLib.ProbabilityTheory.condPowerLawMeasure ρ lam y` when `0 < lam` and
`0 < cdf ρ y`: it equals `(cdf ρ z / cdf ρ y) ^ lam` for `z ≤ y`, and `1` for `y < z`. -/
@[simp, grind =]
theorem cdf_condPowerLawMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {lam y : ℝ}
    (hlam : 0 < lam) (hy : 0 < cdf ρ y) (z : ℝ) :
    cdf (condPowerLawMeasure ρ lam y) z =
      if z ≤ y then (cdf ρ z / cdf ρ y) ^ lam else 1 := by
  have hprob_p : IsProbabilityMeasure (powerLawMeasure ρ lam) :=
    isProbabilityMeasure_powerLawMeasure ρ hlam
  have hprob_c : IsProbabilityMeasure (condPowerLawMeasure ρ lam y) :=
    isProbabilityMeasure_condPowerLawMeasure ρ hlam hy
  have hmass_ne : powerLawMeasure ρ lam (Set.Iic y) ≠ 0 := by
    rw [← ofReal_cdf (powerLawMeasure ρ lam) y, cdf_powerLawMeasure_eq ρ hlam y]
    exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hy lam)).ne'
  rw [cdf_eq_real, condPowerLawMeasure_def, measureReal_def]
  by_cases hzy : z ≤ y
  · rw [ite_eq_left hzy, cond_apply measurableSet_Iic,
      Set.inter_eq_right.mpr (Set.Iic_subset_Iic.mpr hzy),
      ← ofReal_cdf (powerLawMeasure ρ lam) y, ← ofReal_cdf (powerLawMeasure ρ lam) z,
      cdf_powerLawMeasure_eq ρ hlam y, cdf_powerLawMeasure_eq ρ hlam z,
      ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hy.le lam),
      ENNReal.toReal_ofReal (Real.rpow_nonneg (cdf_nonneg ρ z) lam),
      inv_mul_eq_div, ← Real.div_rpow (cdf_nonneg ρ z) hy.le lam]
  · rw [ite_eq_right hzy]
    have hyz : y ≤ z := (not_le.mp hzy).le
    rw [cond_apply measurableSet_Iic, Set.inter_eq_left.mpr (Set.Iic_subset_Iic.mpr hyz),
      ENNReal.inv_mul_cancel hmass_ne (measure_ne_top _ _), ENNReal.toReal_one]

/-- Below or at the threshold `y`, `cdf (condPowerLawMeasure ρ lam y) z = (cdf ρ z / cdf ρ y) ^ lam`
when `0 < lam` and `0 < cdf ρ y`. -/
theorem cdf_condPowerLawMeasure_of_le (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {lam y z : ℝ}
    (hlam : 0 < lam) (hy : 0 < cdf ρ y) (hzy : z ≤ y) :
    cdf (condPowerLawMeasure ρ lam y) z = (cdf ρ z / cdf ρ y) ^ lam := by
  rw [cdf_condPowerLawMeasure ρ hlam hy z, ite_eq_left hzy]

/-- Strictly above the threshold `y`, `cdf (condPowerLawMeasure ρ lam y) z = 1` when `0 < lam` and
`0 < cdf ρ y`. -/
theorem cdf_condPowerLawMeasure_of_gt (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {lam y z : ℝ}
    (hlam : 0 < lam) (hy : 0 < cdf ρ y) (hyz : y < z) :
    cdf (condPowerLawMeasure ρ lam y) z = 1 := by
  rw [cdf_condPowerLawMeasure ρ hlam hy z, ite_eq_right hyz.not_ge]

/-- If `cdf ρ` is continuous, `0 < lam`, and `0 < cdf ρ y`, then `cdf (condPowerLawMeasure ρ lam y)`
is continuous. -/
theorem continuous_cdf_condPowerLawMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {lam y : ℝ}
    (hlam : 0 < lam) (hy : 0 < cdf ρ y) (hρ : Continuous (cdf ρ)) :
    Continuous (cdf (condPowerLawMeasure ρ lam y)) := by
  have hfun : (cdf (condPowerLawMeasure ρ lam y) : ℝ → ℝ) =
      fun z ↦ min ((cdf ρ z / cdf ρ y) ^ lam) 1 := by
    ext z
    rw [cdf_condPowerLawMeasure ρ hlam hy z]
    by_cases hzy : z ≤ y
    · rw [ite_eq_left hzy]
      have hle : (cdf ρ z / cdf ρ y) ^ lam ≤ 1 :=
        Real.rpow_le_one (div_nonneg (cdf_nonneg ρ z) hy.le)
          ((div_le_one hy).mpr (monotone_cdf ρ hzy)) hlam.le
      exact (min_eq_left hle).symm
    · rw [ite_eq_right hzy]
      have hge : 1 ≤ (cdf ρ z / cdf ρ y) ^ lam :=
        Real.one_le_rpow ((one_le_div hy).mpr (monotone_cdf ρ (not_le.mp hzy).le)) hlam.le
      exact (min_eq_right hge).symm
  rw [hfun]
  exact ((Real.continuous_rpow_const hlam.le).comp (hρ.div_const (cdf ρ y))).min continuous_const

/-- If `cdf ρ` is continuous, then `PaperLib.ProbabilityTheory.condPowerLawMeasure ρ lam y` vanishes
on all
singletons for every `lam, y : ℝ`. -/
theorem nullSingletonClass_condPowerLawMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hρ : Continuous (cdf ρ)) (lam y : ℝ) :
    NullSingletonClass (condPowerLawMeasure ρ lam y) := by
  have hns : NullSingletonClass (powerLawMeasure ρ lam) :=
    nullSingletonClass_powerLawMeasure ρ hρ lam
  refine ⟨fun x ↦ ?_⟩
  rw [condPowerLawMeasure_def]
  exact cond_absolutelyContinuous (measure_singleton x)

/-- When `ρ` vanishes on singletons, `PaperLib.ProbabilityTheory.condPowerLawMeasure ρ lam y`
vanishes on
singletons for every `lam, y : ℝ`. -/
instance instNullSingletonClassCondPowerLawMeasure (ρ : Measure ℝ) [NullSingletonClass ρ]
    (lam y : ℝ) : NullSingletonClass (condPowerLawMeasure ρ lam y) := by
  refine ⟨fun x ↦ ?_⟩
  rw [condPowerLawMeasure_def]
  exact cond_absolutelyContinuous (measure_singleton x)

/-- The identity random variable under `PaperLib.ProbabilityTheory.condPowerLawMeasure ρ lam y` has
a
continuous CDF whenever `cdf ρ` is continuous, `0 < lam`, and `0 < cdf ρ y`. -/
theorem hasContinuousCDF_id_condPowerLawMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {lam y : ℝ} (hlam : 0 < lam) (hy : 0 < cdf ρ y) (hρ : Continuous (cdf ρ)) :
    HasContinuousCDF (id : ℝ → ℝ) (condPowerLawMeasure ρ lam y) := by
  refine ⟨measurable_id.aemeasurable, ?_⟩
  simpa only [Measure.map_id] using continuous_cdf_condPowerLawMeasure ρ hlam hy hρ

end CondPowerLawMeasure

/-! ### 3. Positivity, strict improvement, Beta pushforwards, and densities -/

section PositivityBetaDensity

private lemma ae_cdf_pos (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∀ᵐ z ∂ν, 0 < cdf ν z := by
  have hplateau : ∀ᵐ z ∂ν, ∀ q : ℚ, ¬ ((q : ℝ) < z ∧ cdf ν q = cdf ν z) :=
    (eventually_countable_forall (l := ae ν) (ι := ℚ) (α := ℝ)).2 fun q ↦
      Measure.ae_not_of_lt_of_cdf_eq ν q
  filter_upwards [hplateau] with z hz
  refine lt_of_le_of_ne (cdf_nonneg ν z) (Ne.symm fun h0 ↦ ?_)
  obtain ⟨q, _, hqz⟩ := exists_rat_btwn (sub_one_lt z)
  have hq0 : cdf ν q = 0 := le_antisymm ((monotone_cdf ν hqz.le).trans_eq h0) (cdf_nonneg ν _)
  exact hz q ⟨hqz, hq0.trans h0.symm⟩

/-- For any measure `ρ` and exponent `lam`, `0 < cdf ρ z` holds almost everywhere under
`PaperLib.ProbabilityTheory.powerLawMeasure ρ lam` (trivially when `lam ≤ 0` or `¬
IsProbabilityMeasure ρ`,
where the measure vanishes). -/
theorem ae_cdf_pos_powerLawMeasure (ρ : Measure ℝ) (lam : ℝ) :
    ∀ᵐ z ∂powerLawMeasure ρ lam, 0 < cdf ρ z := by
  by_cases hρ : IsProbabilityMeasure ρ
  · rcases le_or_gt lam 0 with hlam | hlam
    · simp [powerLawMeasure_of_nonpos ρ hlam]
    · have hprob : IsProbabilityMeasure (powerLawMeasure ρ lam) :=
        isProbabilityMeasure_powerLawMeasure ρ hlam
      filter_upwards [ae_cdf_pos (powerLawMeasure ρ lam)] with z hz
      rw [cdf_powerLawMeasure_eq ρ hlam z] at hz
      refine lt_of_le_of_ne (cdf_nonneg ρ z) (Ne.symm fun h0 ↦ ?_)
      rw [h0, Real.zero_rpow hlam.ne'] at hz
      exact lt_irrefl 0 hz
  · simp [powerLawMeasure_of_not_isProbabilityMeasure ρ hρ lam]

/-- For any `ρ`, `lam`, and `y`, `0 < cdf ρ z` holds almost everywhere under
`PaperLib.ProbabilityTheory.condPowerLawMeasure ρ lam y`. -/
theorem ae_cdf_pos_condPowerLawMeasure (ρ : Measure ℝ) (lam y : ℝ) :
    ∀ᵐ z ∂condPowerLawMeasure ρ lam y, 0 < cdf ρ z := by
  rw [condPowerLawMeasure_def]
  exact cond_absolutelyContinuous (ae_cdf_pos_powerLawMeasure ρ lam)

/-- Samples from `PaperLib.ProbabilityTheory.condPowerLawMeasure ρ lam y` lie almost surely in
`Set.Iic y`. -/
theorem ae_le_condPowerLawMeasure (ρ : Measure ℝ) (lam y : ℝ) :
    ∀ᵐ z ∂condPowerLawMeasure ρ lam y, z ≤ y := by
  rw [condPowerLawMeasure_def]
  exact ae_cond_mem measurableSet_Iic

/-- When `ρ` is a probability measure with continuous CDF, samples from
`PaperLib.ProbabilityTheory.condPowerLawMeasure ρ lam y` are almost surely strictly below `y`
(holding
trivially when the conditional measure vanishes). -/
theorem ae_lt_condPowerLawMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hρ : Continuous (cdf ρ)) (lam y : ℝ) :
    ∀ᵐ z ∂condPowerLawMeasure ρ lam y, z < y := by
  have hns : NullSingletonClass (condPowerLawMeasure ρ lam y) :=
    nullSingletonClass_condPowerLawMeasure ρ hρ lam y
  filter_upwards [ae_le_condPowerLawMeasure ρ lam y,
    (condPowerLawMeasure ρ lam y).ae_ne y] with z hzy hne
  exact lt_of_le_of_ne hzy hne

private lemma betaMeasure_one_one_eq_volume_Icc :
    betaMeasure 1 1 = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [TauCeti.Probability.betaMeasure_one_one, uniformMeasure_eq_cond_Icc, ProbabilityTheory.cond,
    Real.volume_Icc, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]

/-- **Power-law probability integral transform**: when `ρ` is a probability measure with continuous
CDF and `0 < lam`, pushing `PaperLib.ProbabilityTheory.powerLawMeasure ρ lam` forward along `cdf ρ`
gives
`betaMeasure lam 1`. -/
theorem map_cdf_powerLawMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {lam : ℝ}
    (hlam : 0 < lam) (hρ : Continuous (cdf ρ)) :
    (powerLawMeasure ρ lam).map (cdf ρ) = betaMeasure lam 1 := by
  have hprob : IsProbabilityMeasure (powerLawMeasure ρ lam) :=
    isProbabilityMeasure_powerLawMeasure ρ hlam
  have hns : NullSingletonClass (powerLawMeasure ρ lam) :=
    nullSingletonClass_powerLawMeasure ρ hρ lam
  have hcomp : cdf ρ = (fun u : ℝ ↦ u ^ lam⁻¹) ∘ cdf (powerLawMeasure ρ lam) := by
    ext z
    simp only [Function.comp_apply, cdf_powerLawMeasure_eq ρ hlam z]
    rw [← Real.rpow_mul (cdf_nonneg ρ z), mul_inv_cancel₀ hlam.ne', Real.rpow_one]
  rw [hcomp, ← Measure.map_map (by fun_prop) (monotone_cdf _).measurable,
    Measure.cdf_map_eq_volume_restrict (powerLawMeasure ρ lam),
    ← betaMeasure_one_one_eq_volume_Icc,
    TauCeti.Probability.betaMeasure_map_rpow_one_right zero_lt_one (inv_pos.mpr hlam),
    div_inv_eq_mul, one_mul]

/-- **Conditional power-law probability integral transform**: when `ρ` is a probability measure with
continuous CDF, `0 < lam`, and `0 < cdf ρ y`, pushing
`PaperLib.ProbabilityTheory.condPowerLawMeasure ρ lam y` forward along `cdf ρ` yields the scaled
Beta law
`(betaMeasure lam 1).map (fun u ↦ cdf ρ y * u)`. -/
theorem map_cdf_condPowerLawMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {lam y : ℝ}
    (hlam : 0 < lam) (hy : 0 < cdf ρ y) (hρ : Continuous (cdf ρ)) :
    (condPowerLawMeasure ρ lam y).map (cdf ρ) =
      (betaMeasure lam 1).map (fun u ↦ cdf ρ y * u) := by
  let μ := condPowerLawMeasure ρ lam y
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_condPowerLawMeasure ρ hlam hy
  have hns : NullSingletonClass μ := nullSingletonClass_condPowerLawMeasure ρ hρ lam y
  have hae : cdf ρ =ᵐ[μ] (fun u ↦ cdf ρ y * u) ∘
      ((fun u : ℝ ↦ u ^ lam⁻¹) ∘ cdf μ) := by
    filter_upwards [ae_le_condPowerLawMeasure ρ lam y] with z hzy
    simp only [Function.comp_apply, μ, cdf_condPowerLawMeasure_of_le ρ hlam hy hzy]
    rw [← Real.rpow_mul (div_nonneg (cdf_nonneg ρ z) hy.le), mul_inv_cancel₀ hlam.ne',
      Real.rpow_one, mul_div_cancel₀ _ hy.ne']
  rw [Measure.map_congr hae,
    ← Measure.map_map (by fun_prop) ((by fun_prop : Measurable (fun u : ℝ ↦ u ^ lam⁻¹)).comp
      (monotone_cdf μ).measurable),
    ← Measure.map_map (by fun_prop) (monotone_cdf μ).measurable,
    Measure.cdf_map_eq_volume_restrict μ, ← betaMeasure_one_one_eq_volume_Icc,
    TauCeti.Probability.betaMeasure_map_rpow_one_right zero_lt_one (inv_pos.mpr hlam),
    div_inv_eq_mul, one_mul]

private lemma Iic_ae_eq_preimage_cdf (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (x : ℝ) :
    (Set.Iic x : Set ℝ) =ᵐ[ρ] (cdf ρ) ⁻¹' Set.Iic (cdf ρ x) := by
  have hdiff : ((cdf ρ) ⁻¹' Set.Iic (cdf ρ x)) \ Set.Iic x ⊆
      {z : ℝ | x < z ∧ cdf ρ x = cdf ρ z} := by
    rintro z ⟨hz_cdf, hz_not⟩
    have hxz : x < z := not_le.mp hz_not
    exact ⟨hxz, le_antisymm (monotone_cdf ρ hxz.le) hz_cdf⟩
  have hnull : ρ (((cdf ρ) ⁻¹' Set.Iic (cdf ρ x)) \ Set.Iic x) = 0 :=
    measure_mono_null hdiff (Measure.measure_plateau_eq_zero (ν := ρ) (y := x))
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with z hz
  exact ⟨fun hzx ↦ monotone_cdf ρ hzx, fun hzc ↦ by_contra fun hz_not ↦ hz ⟨hzc, hz_not⟩⟩

/-- **Density representation of `PaperLib.ProbabilityTheory.powerLawMeasure`**: when `ρ` is a
probability
measure with continuous CDF and `0 < lam`, `powerLawMeasure ρ lam` has Radon–Nikodym density
`z ↦ ENNReal.ofReal (lam * (cdf ρ z) ^ (lam - 1))` with respect to `ρ`. -/
theorem powerLawMeasure_eq_withDensity (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {lam : ℝ}
    (hlam : 0 < lam) (hρ : Continuous (cdf ρ)) :
    powerLawMeasure ρ lam =
      ρ.withDensity (fun z ↦ ENNReal.ofReal (lam * (cdf ρ z) ^ (lam - 1))) := by
  have hns_ρ : NullSingletonClass ρ :=
    ⟨fun x ↦ (Measure.continuousAt_cdf_iff ρ x).mp hρ.continuousAt⟩
  have hprob_b : IsProbabilityMeasure (betaMeasure lam 1) :=
    isProbabilityMeasureBeta hlam one_pos
  let g : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (lam * u ^ (lam - 1))
  let w : ℝ → ℝ≥0∞ := g ∘ cdf ρ
  have hg_meas : Measurable g := by fun_prop
  have hw_meas : Measurable w := hg_meas.comp (monotone_cdf ρ).measurable
  have hmap_w : (ρ.withDensity w).map (cdf ρ) = betaMeasure lam 1 := by
    rw [Measure.map_withDensity_comp (monotone_cdf ρ).measurable hg_meas,
      Measure.cdf_map_eq_volume_restrict ρ,
      TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo,
      Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [betaPDF_of_pos_lt_one hu.1 hu.2, beta_one_right hlam, one_div_one_div,
      sub_self, Real.rpow_zero, mul_one]
  have hprob_w : IsProbabilityMeasure (ρ.withDensity w) := by
    refine ⟨?_⟩
    have huniv : (ρ.withDensity w) Set.univ = ((ρ.withDensity w).map (cdf ρ)) Set.univ := by
      rw [Measure.map_apply (monotone_cdf ρ).measurable MeasurableSet.univ, Set.preimage_univ]
    rw [huniv, hmap_w, measure_univ]
  have hprob_p : IsProbabilityMeasure (powerLawMeasure ρ lam) :=
    isProbabilityMeasure_powerLawMeasure ρ hlam
  change powerLawMeasure ρ lam = ρ.withDensity w
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)
  have h_ae : (Set.Iic x : Set ℝ) =ᵐ[ρ.withDensity w] (cdf ρ) ⁻¹' Set.Iic (cdf ρ x) :=
    withDensity_absolutelyContinuous ρ w (Iic_ae_eq_preimage_cdf ρ x)
  rw [cdf_powerLawMeasure_eq ρ hlam x, cdf_eq_real (ρ.withDensity w), Measure.real,
    measure_congr h_ae, ← Measure.map_apply (monotone_cdf ρ).measurable measurableSet_Iic,
    hmap_w, ← Measure.real, ← cdf_eq_real,
    TauCeti.Probability.cdf_betaMeasure_one_right hlam ⟨cdf_nonneg ρ x, cdf_le_one ρ x⟩]

/-- **Density representation of `PaperLib.ProbabilityTheory.condPowerLawMeasure`**: when `ρ` is a
probability
measure with continuous CDF, `0 < lam`, and `0 < cdf ρ y`, `condPowerLawMeasure ρ lam y` has
density `z ↦ ENNReal.ofReal (lam * (cdf ρ y) ^ (-lam) * (cdf ρ z) ^ (lam - 1))` with respect to
`ρ.restrict (Set.Iic y)`. -/
theorem condPowerLawMeasure_eq_withDensity (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {lam y : ℝ}
    (hlam : 0 < lam) (hy : 0 < cdf ρ y) (hρ : Continuous (cdf ρ)) :
    condPowerLawMeasure ρ lam y =
      (ρ.restrict (Set.Iic y)).withDensity
        (fun z ↦ ENNReal.ofReal (lam * (cdf ρ y) ^ (-lam) * (cdf ρ z) ^ (lam - 1))) := by
  have hprob_p : IsProbabilityMeasure (powerLawMeasure ρ lam) :=
    isProbabilityMeasure_powerLawMeasure ρ hlam
  have hmass : powerLawMeasure ρ lam (Set.Iic y) = ENNReal.ofReal ((cdf ρ y) ^ lam) := by
    rw [← ofReal_cdf (powerLawMeasure ρ lam) y, cdf_powerLawMeasure_eq ρ hlam y]
  have hinv : (powerLawMeasure ρ lam (Set.Iic y))⁻¹ = ENNReal.ofReal ((cdf ρ y) ^ (-lam)) := by
    rw [hmass, ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hy lam), Real.rpow_neg hy.le]
  rw [condPowerLawMeasure_def, ProbabilityTheory.cond, hinv,
    powerLawMeasure_eq_withDensity ρ hlam hρ, restrict_withDensity measurableSet_Iic,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine congrArg ((ρ.restrict (Set.Iic y)).withDensity) (funext fun z ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hy.le (-lam)),
    show (cdf ρ y) ^ (-lam) * (lam * (cdf ρ z) ^ (lam - 1)) =
      lam * (cdf ρ y) ^ (-lam) * (cdf ρ z) ^ (lam - 1) by ring]

end PositivityBetaDensity

/-! ### 4. Layer-cake / Tonelli expectation of improvement `y - z` -/

section ImprovementExpectation

/-- Extended layer-cake / Tonelli formula for the improvement `y - z` under
`PaperLib.ProbabilityTheory.condPowerLawMeasure ρ lam y`, requiring only `IsProbabilityMeasure ρ`,
`0 < lam`, and `0 < cdf ρ y`. -/
theorem lintegral_sub_condPowerLawMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {lam y : ℝ}
    (hlam : 0 < lam) (hy : 0 < cdf ρ y) :
    ∫⁻ z, ENNReal.ofReal (y - z) ∂condPowerLawMeasure ρ lam y =
      ∫⁻ z in Set.Iic y, ENNReal.ofReal ((cdf ρ y) ^ (-lam) * (cdf ρ z) ^ lam) := by
  let ν := condPowerLawMeasure ρ lam y
  have hprob : IsProbabilityMeasure ν := isProbabilityMeasure_condPowerLawMeasure ρ hlam hy
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}
  have hS : MeasurableSet S := measurableSet_le measurable_fst measurable_snd
  let k : ℝ → ℝ → ℝ≥0∞ := fun z t ↦ S.indicator 1 (z, t)
  have hk_meas : Measurable (Function.uncurry k) := measurable_one.indicator hS
  have hlhs : ∀ᵐ z ∂ν, ENNReal.ofReal (y - z) = ∫⁻ t in Set.Iic y, k z t := by
    filter_upwards [ae_le_condPowerLawMeasure ρ lam y] with z hzy
    have hpre : (fun t ↦ k z t) = (Set.Ici z).indicator (fun _ ↦ 1) := by
      ext t
      by_cases hzt : z ≤ t
      · simp [k, S, hzt]
      · simp [k, S, hzt]
    rw [hpre, lintegral_indicator measurableSet_Ici, lintegral_one,
      Measure.restrict_apply_univ, Measure.restrict_apply' measurableSet_Iic]
    have hinter : Set.Ici z ∩ Set.Iic y = Set.Icc z y := rfl
    rw [hinter, Real.volume_Icc]
  rw [lintegral_congr_ae hlhs, lintegral_lintegral_swap hk_meas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Iic fun t hty ↦ ?_
  have hpre : (fun z ↦ k z t) = (Set.Iic t).indicator (fun _ ↦ 1) := by
    ext z
    by_cases hzt : z ≤ t
    · simp [k, S, hzt]
    · simp [k, S, hzt]
  rw [hpre, lintegral_indicator measurableSet_Iic, lintegral_one,
    Measure.restrict_apply' measurableSet_Iic, Set.univ_inter,
    ← ofReal_cdf ν t, cdf_condPowerLawMeasure_of_le ρ hlam hy hty,
    Real.div_rpow (cdf_nonneg ρ t) hy.le lam, div_eq_inv_mul, ← Real.rpow_neg hy.le]

/-- Under `IsProbabilityMeasure ρ`, `0 < lam`, and `0 < cdf ρ y`, if `(cdf ρ ·) ^ lam` is
Lebesgue integrable on `Set.Iic y`, then the improvement `z ↦ y - z` is integrable under
`PaperLib.ProbabilityTheory.condPowerLawMeasure ρ lam y`. -/
theorem integrable_sub_condPowerLawMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {lam y : ℝ}
    (hlam : 0 < lam) (hy : 0 < cdf ρ y)
    (hint : IntegrableOn (fun z ↦ (cdf ρ z) ^ lam) (Set.Iic y)) :
    Integrable (fun z ↦ y - z) (condPowerLawMeasure ρ lam y) := by
  let ν := condPowerLawMeasure ρ lam y
  have hfin_int : IntegrableOn (fun z ↦ (cdf ρ y) ^ (-lam) * (cdf ρ z) ^ lam) (Set.Iic y) :=
    hint.const_mul ((cdf ρ y) ^ (-lam))
  have hlt_top :
      ∫⁻ z in Set.Iic y, ENNReal.ofReal ((cdf ρ y) ^ (-lam) * (cdf ρ z) ^ lam) < ⊤ := by
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Iic y)]
        fun z ↦ (cdf ρ y) ^ (-lam) * (cdf ρ z) ^ lam :=
      ae_of_all _ fun z ↦ mul_nonneg (Real.rpow_nonneg hy.le (-lam))
        (Real.rpow_nonneg (cdf_nonneg ρ z) lam)
    rw [← ofReal_integral_eq_lintegral_ofReal hfin_int hnn]
    exact ENNReal.ofReal_lt_top
  refine ⟨(measurable_const.sub measurable_id).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hae : (fun z ↦ (‖y - z‖ₑ : ℝ≥0∞)) =ᵐ[ν] fun z ↦ ENNReal.ofReal (y - z) := by
    filter_upwards [ae_le_condPowerLawMeasure ρ lam y] with z hzy
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sub_nonneg.mpr hzy)]
  rw [lintegral_congr_ae hae, lintegral_sub_condPowerLawMeasure ρ hlam hy]
  exact hlt_top

/-- **Expected improvement formula** (layer-cake / Tonelli identity): when `IsProbabilityMeasure ρ`,
`0 < lam`, `0 < cdf ρ y`, and `IntegrableOn (fun z ↦ (cdf ρ z) ^ lam) (Set.Iic y)`,
`∫ z, (y - z) ∂condPowerLawMeasure ρ lam y = (cdf ρ y) ^ (-lam) * ∫ z in Iic y, (cdf ρ z) ^ lam`.
-/
theorem integral_sub_condPowerLawMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {lam y : ℝ}
    (hlam : 0 < lam) (hy : 0 < cdf ρ y)
    (hint : IntegrableOn (fun z ↦ (cdf ρ z) ^ lam) (Set.Iic y)) :
    ∫ z, (y - z) ∂condPowerLawMeasure ρ lam y =
      (cdf ρ y) ^ (-lam) * ∫ z in Set.Iic y, (cdf ρ z) ^ lam := by
  let ν := condPowerLawMeasure ρ lam y
  have hint_sub : Integrable (fun z ↦ y - z) ν :=
    integrable_sub_condPowerLawMeasure ρ hlam hy hint
  have hnn_sub : 0 ≤ᵐ[ν] fun z ↦ y - z :=
    (ae_le_condPowerLawMeasure ρ lam y).mono fun _ hz ↦ sub_nonneg.mpr hz
  have hfin_int : IntegrableOn (fun z ↦ (cdf ρ y) ^ (-lam) * (cdf ρ z) ^ lam) (Set.Iic y) :=
    hint.const_mul ((cdf ρ y) ^ (-lam))
  have hnn_rhs : 0 ≤ᵐ[volume.restrict (Set.Iic y)]
      fun z ↦ (cdf ρ y) ^ (-lam) * (cdf ρ z) ^ lam :=
    ae_of_all _ fun z ↦ mul_nonneg (Real.rpow_nonneg hy.le (-lam))
      (Real.rpow_nonneg (cdf_nonneg ρ z) lam)
  have hofReal :
      ENNReal.ofReal (∫ z, (y - z) ∂ν) =
        ENNReal.ofReal (∫ z in Set.Iic y, (cdf ρ y) ^ (-lam) * (cdf ρ z) ^ lam) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_sub hnn_sub,
      ofReal_integral_eq_lintegral_ofReal hfin_int hnn_rhs,
      lintegral_sub_condPowerLawMeasure ρ hlam hy]
  rw [ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn_sub)
    (integral_nonneg_of_ae hnn_rhs)] at hofReal
  rw [hofReal, integral_const_mul]

end ImprovementExpectation

/-! ### 5. Active witnesses and sharpness counterexample -/

section Witnesses

/-- For `TauCeti.Probability.uniformMeasure 0 1` and `0 < lam`,
`PaperLib.ProbabilityTheory.powerLawMeasure` equals `betaMeasure lam 1`. -/
theorem powerLawMeasure_uniformMeasure_zero_one {lam : ℝ} (hlam : 0 < lam) :
    powerLawMeasure (TauCeti.Probability.uniformMeasure 0 1) lam = betaMeasure lam 1 := by
  have hprob_p :
      IsProbabilityMeasure (powerLawMeasure (TauCeti.Probability.uniformMeasure 0 1) lam) :=
    isProbabilityMeasure_powerLawMeasure _ hlam
  have hprob_b : IsProbabilityMeasure (betaMeasure lam 1) :=
    isProbabilityMeasureBeta hlam one_pos
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)
  rw [cdf_powerLawMeasure_eq _ hlam x, TauCeti.Probability.cdf_uniformMeasure zero_lt_one,
    TauCeti.Probability.cdf_betaMeasure_eq hlam one_pos]
  by_cases hx0 : x ≤ 0
  · rw [ite_eq_left hx0, Real.zero_rpow hlam.ne',
      TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos hlam.ne' 1 hx0]
  · rw [ite_eq_right hx0]
    by_cases hx1 : 1 ≤ x
    · rw [ite_eq_left hx1, Real.one_rpow,
        TauCeti.regularizedIncompleteBeta_eq_one_of_one_le hlam.le one_pos hx1]
    · rw [ite_eq_right hx1, sub_zero, sub_zero, div_one,
        TauCeti.regularizedIncompleteBeta_one_right hlam (not_le.mp hx0).le (not_le.mp hx1).le]

/-- For `TauCeti.Probability.uniformMeasure 0 1`, `0 < lam`, and `y ∈ Set.Ioc 0 1`,
`PaperLib.ProbabilityTheory.condPowerLawMeasure` is the scaled Beta law `(betaMeasure lam 1).map (y
* ·)`. -/
theorem condPowerLawMeasure_uniformMeasure_zero_one {lam y : ℝ} (hlam : 0 < lam)
    (hy0 : 0 < y) (hy1 : y ≤ 1) :
    condPowerLawMeasure (TauCeti.Probability.uniformMeasure 0 1) lam y =
      (betaMeasure lam 1).map (fun u ↦ y * u) := by
  have hy_cdf : cdf (TauCeti.Probability.uniformMeasure 0 1) y = y := by
    rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one, ite_eq_right hy0.not_ge]
    by_cases h : 1 ≤ y
    · rw [ite_eq_left h]; exact (le_antisymm hy1 h).symm
    · rw [ite_eq_right h]; ring
  have hy_pos : 0 < cdf (TauCeti.Probability.uniformMeasure 0 1) y := by
    rwa [hy_cdf]
  have hprob_c : IsProbabilityMeasure
      (condPowerLawMeasure (TauCeti.Probability.uniformMeasure 0 1) lam y) :=
    isProbabilityMeasure_condPowerLawMeasure _ hlam hy_pos
  have hprob_b : IsProbabilityMeasure (betaMeasure lam 1) :=
    isProbabilityMeasureBeta hlam one_pos
  have hprob_m : IsProbabilityMeasure ((betaMeasure lam 1).map (fun u ↦ y * u)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr hprob_b
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun z ↦ ?_)
  rw [cdf_condPowerLawMeasure _ hlam hy_pos z, hy_cdf,
    Measure.cdf_map _ _ (by fun_prop)]
  have hpre : (fun u : ℝ ↦ y * u) ⁻¹' Set.Iic z = Set.Iic (z / y) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_Iic, mul_comm y u, le_div_iff₀ hy0]
  rw [hpre, ← cdf_eq_real, TauCeti.Probability.cdf_betaMeasure_eq hlam one_pos]
  by_cases hzy : z ≤ y
  · rw [ite_eq_left hzy, TauCeti.Probability.cdf_uniformMeasure zero_lt_one]
    by_cases hz0 : z ≤ 0
    · rw [ite_eq_left hz0, zero_div, Real.zero_rpow hlam.ne',
        TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos hlam.ne' 1
          (div_nonpos_of_nonpos_of_nonneg hz0 hy0.le)]
    · rw [ite_eq_right hz0]
      by_cases hz1 : 1 ≤ z
      · have hz_eq : z = 1 := le_antisymm (hzy.trans hy1) hz1
        have hy_eq : y = 1 := le_antisymm hy1 (hz1.trans hzy)
        rw [ite_eq_left hz1, hz_eq, hy_eq, div_one, Real.one_rpow,
          TauCeti.regularizedIncompleteBeta_eq_one_of_one_le hlam.le one_pos le_rfl]
      · rw [ite_eq_right hz1, sub_zero, sub_zero, div_one,
          TauCeti.regularizedIncompleteBeta_one_right hlam
            (div_nonneg (not_le.mp hz0).le hy0.le) ((div_le_one hy0).mpr hzy)]
  · rw [ite_eq_right hzy,
      TauCeti.regularizedIncompleteBeta_eq_one_of_one_le hlam.le one_pos
        ((one_le_div hy0).mpr (not_le.mp hzy).le)]

/-- Exact expected improvement under `TauCeti.Probability.uniformMeasure 0 1`: for `0 < lam` and
`y ∈ Set.Ioc 0 1`, `∫ z, (y - z) ∂condPowerLawMeasure (uniformMeasure 0 1) lam y = y / (lam + 1)`.
-/
theorem integral_sub_condPowerLawMeasure_uniformMeasure_zero_one {lam y : ℝ} (hlam : 0 < lam)
    (hy0 : 0 < y) (hy1 : y ≤ 1) :
    ∫ z, (y - z) ∂condPowerLawMeasure (TauCeti.Probability.uniformMeasure 0 1) lam y =
      y / (lam + 1) := by
  have hy_cdf : cdf (TauCeti.Probability.uniformMeasure 0 1) y = y := by
    rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one, ite_eq_right hy0.not_ge]
    by_cases h : 1 ≤ y
    · rw [ite_eq_left h]; exact (le_antisymm hy1 h).symm
    · rw [ite_eq_right h]; ring
  have hy_pos : 0 < cdf (TauCeti.Probability.uniformMeasure 0 1) y := by rwa [hy_cdf]
  have hint_rpow : IntervalIntegrable (fun z : ℝ ↦ z ^ lam) volume 0 y :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hcongr_Ioc :
      Set.EqOn (fun z ↦ (cdf (TauCeti.Probability.uniformMeasure 0 1) z) ^ lam)
        (fun z ↦ z ^ lam) (Set.Ioc 0 y) := by
    intro z hz
    dsimp only
    rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one, ite_eq_right hz.1.not_ge]
    by_cases hz1 : 1 ≤ z
    · rw [ite_eq_left hz1]; have : z = 1 := le_antisymm (hz.2.trans hy1) hz1; simp [this]
    · rw [ite_eq_right hz1, sub_zero, sub_zero, div_one]
  have hzero_Iic :
      IntegrableOn (fun z ↦ (cdf (TauCeti.Probability.uniformMeasure 0 1) z) ^ lam)
        (Set.Iic 0) := by
    refine (integrableOn_zero (μ := volume) (s := Set.Iic (0 : ℝ))).congr_fun (fun z hz ↦ ?_)
      measurableSet_Iic
    dsimp only
    rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one, ite_eq_left (Set.mem_Iic.mp hz),
      Real.zero_rpow hlam.ne']
  have hint_Ioc :
      IntegrableOn (fun z ↦ (cdf (TauCeti.Probability.uniformMeasure 0 1) z) ^ lam)
        (Set.Ioc 0 y) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy0.le).mp hint_rpow).congr_fun
      hcongr_Ioc.symm measurableSet_Ioc
  have hint_Iic :
      IntegrableOn (fun z ↦ (cdf (TauCeti.Probability.uniformMeasure 0 1) z) ^ lam)
        (Set.Iic y) := by
    rw [← Set.Iic_union_Ioc_eq_Iic hy0.le]
    exact hzero_Iic.union hint_Ioc
  rw [integral_sub_condPowerLawMeasure _ hlam hy_pos hint_Iic, hy_cdf,
    ← Set.Iic_union_Ioc_eq_Iic hy0.le,
    setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hzero_Iic hint_Ioc]
  have hz_int :
      ∫ z in Set.Iic (0 : ℝ), (cdf (TauCeti.Probability.uniformMeasure 0 1) z) ^ lam = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
    rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one, ite_eq_left (Set.mem_Iic.mp hz),
      Real.zero_rpow hlam.ne']
  rw [hz_int, zero_add, setIntegral_congr_fun measurableSet_Ioc hcongr_Ioc,
    ← intervalIntegral.integral_of_le hy0.le, integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith), sub_zero]
  have hpow : y ^ (-lam) * y ^ (lam + 1) = y := by
    rw [← Real.rpow_add hy0, show -lam + (lam + 1) = 1 by ring, Real.rpow_one]
  calc
    y ^ (-lam) * (y ^ (lam + 1) / (lam + 1)) = (y ^ (-lam) * y ^ (lam + 1)) / (lam + 1) := by ring
    _ = y / (lam + 1) := by rw [hpow]

/-- For `expMeasure 1`, `0 < lam`, and `0 < y`, `PaperLib.ProbabilityTheory.condPowerLawMeasure` is
a
probability measure. -/
theorem isProbabilityMeasure_condPowerLawMeasure_expMeasure_one {lam y : ℝ} (hlam : 0 < lam)
    (hy : 0 < y) :
    IsProbabilityMeasure (condPowerLawMeasure (expMeasure 1) lam y) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hcdf_pos : 0 < cdf (expMeasure 1) y := by
    rw [cdf_expMeasure_eq one_pos, ite_eq_left hy.le, one_mul, sub_pos, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr hy
  exact isProbabilityMeasure_condPowerLawMeasure (expMeasure 1) hlam hcdf_pos

/-- For `expMeasure 1`, samples from `PaperLib.ProbabilityTheory.condPowerLawMeasure (expMeasure 1)
lam y`
lie almost surely strictly below `y`. -/
theorem ae_lt_condPowerLawMeasure_expMeasure_one (lam y : ℝ) :
    ∀ᵐ z ∂condPowerLawMeasure (expMeasure 1) lam y, z < y := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ : NullSingletonClass (expMeasure 1) := TauCeti.Probability.nullSingletonClass_expMeasure 1
  exact ae_lt_condPowerLawMeasure (expMeasure 1) (Measure.continuous_cdf_of_noAtoms _) lam y

/-- Beta pushforward witness for `expMeasure 1`: pushing `powerLawMeasure (expMeasure 1) lam`
forward along `cdf (expMeasure 1)` yields `betaMeasure lam 1`. -/
theorem map_cdf_powerLawMeasure_expMeasure_one {lam : ℝ} (hlam : 0 < lam) :
    (powerLawMeasure (expMeasure 1) lam).map (cdf (expMeasure 1)) = betaMeasure lam 1 := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ : NullSingletonClass (expMeasure 1) := TauCeti.Probability.nullSingletonClass_expMeasure 1
  exact map_cdf_powerLawMeasure (expMeasure 1) hlam (Measure.continuous_cdf_of_noAtoms _)

/-- On any lower half-line `Set.Iic y`, `z ↦ (cdf (expMeasure 1) z) ^ lam` is Lebesgue integrable
for `0 < lam`. -/
theorem integrableOn_cdf_rpow_Iic_expMeasure_one {lam : ℝ} (hlam : 0 < lam) (y : ℝ) :
    IntegrableOn (fun z ↦ (cdf (expMeasure 1) z) ^ lam) (Set.Iic y) := by
  have hzero : IntegrableOn (fun z ↦ (cdf (expMeasure 1) z) ^ lam) (Set.Iic 0) := by
    refine (integrableOn_zero (μ := volume) (s := Set.Iic (0 : ℝ))).congr_fun (fun z hz ↦ ?_)
      measurableSet_Iic
    dsimp only
    rcases lt_or_eq_of_le (Set.mem_Iic.mp hz) with hz0 | rfl
    · rw [cdf_expMeasure_eq one_pos, ite_eq_right hz0.not_ge, Real.zero_rpow hlam.ne']
    · rw [cdf_expMeasure_eq one_pos, ite_eq_left le_rfl, mul_zero, neg_zero, Real.exp_zero,
        sub_self, Real.zero_rpow hlam.ne']
  rcases le_or_gt y 0 with hy | hy
  · exact hzero.mono_set (Set.Iic_subset_Iic.mpr hy)
  · rw [← Set.Iic_union_Ioc_eq_Iic hy.le]
    refine hzero.union ?_
    have hmeas : AEStronglyMeasurable (fun z ↦ (cdf (expMeasure 1) z) ^ lam)
        (volume.restrict (Set.Ioc 0 y)) :=
      ((Real.continuous_rpow_const hlam.le).measurable.comp
        (monotone_cdf (expMeasure 1)).measurable).aestronglyMeasurable
    refine IntegrableOn.of_bound ((by simp : volume (Set.Ioc 0 y) < ⊤)) hmeas 1 ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (cdf_nonneg _ z) lam)]
    exact Real.rpow_le_one (cdf_nonneg _ z) (cdf_le_one _ z) hlam.le

/-- Integrability of improvement `y - z` under `condPowerLawMeasure (expMeasure 1) lam y` for
`0 < lam` and `0 < y`. -/
theorem integrable_sub_condPowerLawMeasure_expMeasure_one {lam y : ℝ} (hlam : 0 < lam)
    (hy : 0 < y) :
    Integrable (fun z ↦ y - z) (condPowerLawMeasure (expMeasure 1) lam y) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hcdf_pos : 0 < cdf (expMeasure 1) y := by
    rw [cdf_expMeasure_eq one_pos, ite_eq_left hy.le, one_mul, sub_pos, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr hy
  exact integrable_sub_condPowerLawMeasure (expMeasure 1) hlam hcdf_pos
    (integrableOn_cdf_rpow_Iic_expMeasure_one hlam y)

/-- Closed-form expected improvement at `lam = 1` for `expMeasure 1` above `y > 0`:
`∫ z, (y - z) ∂condPowerLawMeasure (expMeasure 1) 1 y = y / (1 - Real.exp (-y)) - 1`. -/
theorem integral_sub_condPowerLawMeasure_expMeasure_one_one {y : ℝ} (hy : 0 < y) :
    ∫ z, (y - z) ∂condPowerLawMeasure (expMeasure 1) 1 y = y / (1 - Real.exp (-y)) - 1 := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hcdf : cdf (expMeasure 1) y = 1 - Real.exp (-y) := by
    rw [cdf_expMeasure_eq one_pos, ite_eq_left hy.le, one_mul]
  have hcdf_pos : 0 < cdf (expMeasure 1) y := by
    rw [hcdf, sub_pos, Real.exp_lt_one_iff]; exact neg_lt_zero.mpr hy
  have hint := integrableOn_cdf_rpow_Iic_expMeasure_one one_pos y
  rw [integral_sub_condPowerLawMeasure (expMeasure 1) one_pos hcdf_pos hint, hcdf,
    Real.rpow_neg_one, ← Set.Iic_union_Ioc_eq_Iic hy.le]
  have hzero_Iic : IntegrableOn (fun z ↦ (cdf (expMeasure 1) z) ^ (1 : ℝ)) (Set.Iic 0) :=
    hint.mono_set (Set.Iic_subset_Iic.mpr hy.le)
  have hcongr_Ioc : Set.EqOn (fun z ↦ (cdf (expMeasure 1) z) ^ (1 : ℝ))
      (fun z ↦ 1 - Real.exp (-z)) (Set.Ioc 0 y) := by
    intro z hz
    dsimp only
    rw [Real.rpow_one, cdf_expMeasure_eq one_pos, ite_eq_left hz.1.le, one_mul]
  have hint_Ioc : IntegrableOn (fun z ↦ (cdf (expMeasure 1) z) ^ (1 : ℝ)) (Set.Ioc 0 y) :=
    hint.mono_set (Set.Ioc_subset_Iic_self)
  rw [setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hzero_Iic hint_Ioc]
  have hz_int : ∫ z in Set.Iic (0 : ℝ), (cdf (expMeasure 1) z) ^ (1 : ℝ) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
    rcases lt_or_eq_of_le (Set.mem_Iic.mp hz) with hz0 | rfl
    · rw [Real.rpow_one, cdf_expMeasure_eq one_pos, ite_eq_right hz0.not_ge]
    · rw [Real.rpow_one, cdf_expMeasure_eq one_pos, ite_eq_left le_rfl, mul_zero, neg_zero,
        Real.exp_zero, sub_self]
  have hsub_int : ∫ z in (0 : ℝ)..y, (1 - Real.exp (-z)) = y - (1 - Real.exp (-y)) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((by fun_prop : Continuous (fun z : ℝ ↦ Real.exp (-z))).intervalIntegrable 0 y),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      intervalIntegral.integral_comp_neg (fun x ↦ Real.exp x), neg_zero, integral_exp,
      Real.exp_zero]
  rw [hz_int, zero_add, setIntegral_congr_fun measurableSet_Ioc hcongr_Ioc,
    ← intervalIntegral.integral_of_le hy.le, hsub_int]
  have hne : 1 - Real.exp (-y) ≠ 0 := by
    rw [← hcdf]; exact hcdf_pos.ne'
  field_simp

/-- Atomic `Measure.dirac 0` is invariant under `PaperLib.ProbabilityTheory.powerLawMeasure` for `0
< lam`.
-/
theorem powerLawMeasure_dirac_zero {lam : ℝ} (hlam : 0 < lam) :
    powerLawMeasure (Measure.dirac (0 : ℝ)) lam = Measure.dirac 0 := by
  have hprob_p : IsProbabilityMeasure (powerLawMeasure (Measure.dirac (0 : ℝ)) lam) :=
    isProbabilityMeasure_powerLawMeasure _ hlam
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)
  rw [cdf_powerLawMeasure_eq _ hlam x, cdf_eq_real, measureReal_def,
    Measure.dirac_apply' _ measurableSet_Iic]
  by_cases hx : (0 : ℝ) ∈ Set.Iic x
  · simp [hx, Real.one_rpow]
  · simp [hx, Real.zero_rpow hlam.ne']

/-- Conditional power-law restriction of `Measure.dirac 0` at `y = 0` remains `Measure.dirac 0` for
`0 < lam`. -/
theorem condPowerLawMeasure_dirac_zero {lam : ℝ} (hlam : 0 < lam) :
    condPowerLawMeasure (Measure.dirac (0 : ℝ)) lam 0 = Measure.dirac 0 := by
  rw [condPowerLawMeasure_def, powerLawMeasure_dirac_zero hlam, ProbabilityTheory.cond,
    Measure.restrict_eq_self_of_ae_mem (by simp : ∀ᵐ x ∂Measure.dirac (0 : ℝ), x ∈ Set.Iic 0)]
  simp [Measure.dirac_apply' _ measurableSet_Iic]

/-- Sharpness witness: for `ρ = Measure.dirac 0`, `0 < lam`, and `y = 0`, we have `0 < cdf ρ 0`
yet `¬ (∀ᵐ z ∂condPowerLawMeasure ρ lam 0, z < 0)`, showing that continuity of `cdf ρ` cannot be
omitted from `PaperLib.ProbabilityTheory.ae_lt_condPowerLawMeasure`. -/
theorem not_ae_lt_condPowerLawMeasure_dirac_zero {lam : ℝ} (hlam : 0 < lam) :
    ¬ (∀ᵐ z ∂condPowerLawMeasure (Measure.dirac (0 : ℝ)) lam 0, z < 0) := by
  rw [condPowerLawMeasure_dirac_zero hlam]
  intro h
  have h0 : ((0 : ℝ) < 0) := (ae_dirac_iff (measurableSet_lt measurable_id measurable_const)).mp h
  exact lt_irrefl 0 h0

/-- Existential sharpness witness showing `Continuous (cdf ρ)` cannot be dropped from
`PaperLib.ProbabilityTheory.ae_lt_condPowerLawMeasure` even when `IsProbabilityMeasure ρ`, `0 <
lam`, and
`0 < cdf ρ y`. -/
theorem exists_not_ae_lt_condPowerLawMeasure :
    ∃ (ρ : Measure ℝ) (lam y : ℝ), IsProbabilityMeasure ρ ∧ 0 < lam ∧ 0 < cdf ρ y ∧
      ¬ (∀ᵐ z ∂condPowerLawMeasure ρ lam y, z < y) := by
  refine ⟨Measure.dirac 0, 1, 0, inferInstance, one_pos, ?_,
    not_ae_lt_condPowerLawMeasure_dirac_zero one_pos⟩
  rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
  simp

end Witnesses

end PaperLib.ProbabilityTheory
