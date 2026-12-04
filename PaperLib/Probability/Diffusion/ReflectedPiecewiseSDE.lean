module

public import PaperLib.Probability.Diffusion.TimeChangeIto
public import TauCeti.MeasureTheory.Measure.NNReal

import PaperLib.Analysis.ODE.PiecewiseGluing
import PaperLib.Probability.OptimalStopping.BrownianOptionalSampling
import PaperLib.Probability.StochasticCalculus.ItoFormula.CadlagMeyerIto
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.Probability.Process.StochasticInterval
import TauCeti.Probability.Process.StoppedValue
import TauCeti.Probability.Process.TimeMeasure

/-!
# Reflected Piecewise-Continuous SDEs via Time-Changed Skorokhod Reflection

This module constructs weak reflected diffusions `R_t = Q(Y_{α_t})` solving one-dimensional
upper-barrier reflected SDEs with compactly supported piecewise-continuous drift `μ` and uniformly
elliptic piecewise-continuous volatility `σ` on `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)`,
building on `PaperLib.Probability.Diffusion.TimeChangeIto` and
`PaperLib.Probability.StochasticCalculus.ItoFormula.CadlagMeyerIto`:

1. **Pathwise definitions and adaptedness (`PaperLib.ProbabilityTheory`)**:
   `timeChangedReflectedProcess`, `timeChangedReflectedRegulator`, continuity, monotonicity, upper
   barrier bound `R_t ≤ b`, strong adaptedness to `reflectedSDEFiltration`, and flat-off regulator
   constancy `timeChangedReflectedRegulator_eq_of_lt_Ioo`.
2. **Reflected piecewise SDE realization**:
   `IsCompactPiecewiseSDE.ae_timeChangedReflectedProcess_sde` via
   `itoIntegral_timeChanged_comp_ae_eq`, the `C¹` piecewise-`C²` Meyer–Itô formula, and zero
   occupation time on `Q(Y_u)`.
3. **Lower-barrier hitting time and exponential Lyapunov bound**:
   `IsCompactPiecewiseSDE.isStoppingTime_hitting_timeChangedReflectedProcess` and finite expected
   hitting time `IsCompactPiecewiseSDE.lintegral_hittingTime_timeChangedReflectedProcess_le`.

## Main declarations

* `PaperLib.ProbabilityTheory.timeChangedReflectedProcess`,
  `PaperLib.ProbabilityTheory.timeChangedReflectedRegulator`
* `PaperLib.ProbabilityTheory.IsCompactPiecewiseSDE.timeChangedReflectedRegulator_eq_of_lt_Ioo`
* `PaperLib.ProbabilityTheory.IsCompactPiecewiseSDE.stronglyAdapted_timeChangedReflectedProcess`
* `PaperLib.ProbabilityTheory.IsCompactPiecewiseSDE.stronglyAdapted_timeChangedReflectedRegulator`
* `PaperLib.ProbabilityTheory.IsCompactPiecewiseSDE.ae_timeChangedReflectedProcess_sde`
* `PaperLib.ProbabilityTheory.IsCompactPiecewiseSDE.`
  `isStoppingTime_hitting_timeChangedReflectedProcess`
* `PaperLib.ProbabilityTheory.IsCompactPiecewiseSDE.`
  `lintegral_hittingTime_timeChangedReflectedProcess_le`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal Interval NNReal Topology

namespace PaperLib

namespace ProbabilityTheory

/-! ### Section 1: Reflected Process, Regulator, Continuity, Adaptedness, and Flat-Off Constancy -/

section ReflectedDefinitions

/-- Upper-barrier reflected diffusion `R_t = Q(Y_{α_t})` at barrier `b` from initial
state `x₀`, defined on `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)`. -/
def timeChangedReflectedProcess (μ σ : ℝ → ℝ) (x₀ b : ℝ) (t : ℝ≥0)
    (ω : ℕ → C(unitInterval, ℝ)) : ℝ :=
  compactScaleInv μ σ (skorokhodUpperReflect gluedWienerProcess (compactScaleFunction μ σ b)
    (compactScaleFunction μ σ (min x₀ b)) (timeChangeInv gluedWienerProcess μ σ
      (compactScaleFunction μ σ b) (compactScaleFunction μ σ (min x₀ b)) t ω).untopA ω)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.timeChangedReflectedProcess`. -/
lemma timeChangedReflectedProcess_def (μ σ : ℝ → ℝ) (x₀ b : ℝ) :
    timeChangedReflectedProcess μ σ x₀ b = fun t ω ↦ compactScaleInv μ σ (skorokhodUpperReflect
      gluedWienerProcess (compactScaleFunction μ σ b) (compactScaleFunction μ σ (min x₀ b))
      (timeChangeInv gluedWienerProcess μ σ (compactScaleFunction μ σ b)
        (compactScaleFunction μ σ (min x₀ b)) t ω).untopA ω) := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.timeChangedReflectedProcess`. -/
@[grind =] lemma timeChangedReflectedProcess_apply (μ σ : ℝ → ℝ) (x₀ b : ℝ) (t : ℝ≥0)
    (ω : ℕ → C(unitInterval, ℝ)) : timeChangedReflectedProcess μ σ x₀ b t ω = compactScaleInv μ σ
      (skorokhodUpperReflect gluedWienerProcess (compactScaleFunction μ σ b)
        (compactScaleFunction μ σ (min x₀ b)) (timeChangeInv gluedWienerProcess μ σ
          (compactScaleFunction μ σ b) (compactScaleFunction μ σ (min x₀ b)) t ω).untopA ω) := by
  rfl

/-- Cumulative upper-reflection regulator `D_t = max 0 (x₀ - b) + (s'(b))⁻¹ L_{α_t}` associated
with `timeChangedReflectedProcess`. -/
def timeChangedReflectedRegulator (μ σ : ℝ → ℝ) (x₀ b : ℝ) (t : ℝ≥0)
    (ω : ℕ → C(unitInterval, ℝ)) : ℝ := max 0 (x₀ - b) + (compactScaleDeriv μ σ b)⁻¹ *
  skorokhodUpperRegulator gluedWienerProcess (compactScaleFunction μ σ b)
    (compactScaleFunction μ σ (min x₀ b)) (timeChangeInv gluedWienerProcess μ σ
      (compactScaleFunction μ σ b) (compactScaleFunction μ σ (min x₀ b)) t ω).untopA ω

/-- Definitional expansion of `PaperLib.ProbabilityTheory.timeChangedReflectedRegulator`. -/
lemma timeChangedReflectedRegulator_def (μ σ : ℝ → ℝ) (x₀ b : ℝ) :
    timeChangedReflectedRegulator μ σ x₀ b = fun t ω ↦ max 0 (x₀ - b) +
      (compactScaleDeriv μ σ b)⁻¹ * skorokhodUpperRegulator gluedWienerProcess
        (compactScaleFunction μ σ b) (compactScaleFunction μ σ (min x₀ b)) (timeChangeInv
          gluedWienerProcess μ σ (compactScaleFunction μ σ b)
          (compactScaleFunction μ σ (min x₀ b)) t ω).untopA ω := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.timeChangedReflectedRegulator`. -/
@[grind =] lemma timeChangedReflectedRegulator_apply (μ σ : ℝ → ℝ) (x₀ b : ℝ) (t : ℝ≥0)
    (ω : ℕ → C(unitInterval, ℝ)) : timeChangedReflectedRegulator μ σ x₀ b t ω = max 0 (x₀ - b) +
      (compactScaleDeriv μ σ b)⁻¹ * skorokhodUpperRegulator gluedWienerProcess
        (compactScaleFunction μ σ b) (compactScaleFunction μ σ (min x₀ b)) (timeChangeInv
          gluedWienerProcess μ σ (compactScaleFunction μ σ b)
          (compactScaleFunction μ σ (min x₀ b)) t ω).untopA ω := by rfl

private lemma untopA_coe_nnreal (u : ℝ≥0) : ((u : WithTop ℝ≥0)).untopA = u :=
  le_antisymm ((WithTop.untopA_le_iff WithTop.coe_ne_top).mpr le_rfl)
    ((WithTop.le_untopA_iff WithTop.coe_ne_top).mpr le_rfl)

private lemma untopA_timeChangeInv_mono (μ σ : ℝ → ℝ) {K : Finset ℝ} {l r c_σ C_σ B_μ : ℝ}
    (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (S_b S_0 : ℝ) (ω : ℕ → C(unitInterval, ℝ)) :
    Monotone (fun t ↦ (timeChangeInv gluedWienerProcess μ σ S_b S_0 t ω).untopA) :=
  (h.strictMono_untopA_timeChangeInv S_b S_0 (continuous_gluedWienerProcess ω)).monotone

/-- Initial value `R_0 = min x₀ b = x₀ - max 0 (x₀ - b)`. -/
theorem timeChangedReflectedProcess_zero {μ σ : ℝ → ℝ} {K : Finset ℝ} {l r c_σ C_σ B_μ : ℝ}
    (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (x₀ b : ℝ)
    (ω : ℕ → C(unitInterval, ℝ)) : timeChangedReflectedProcess μ σ x₀ b 0 ω = min x₀ b := by
  rw [timeChangedReflectedProcess_apply, h.timeChangeInv_zero _ _ (continuous_gluedWienerProcess ω),
    show (0 : WithTop ℝ≥0) = ((0 : ℝ≥0) : WithTop ℝ≥0) from rfl, untopA_coe_nnreal,
    skorokhodUpperReflect_zero (h.strictMono_compactScaleFunction.monotone (min_le_right x₀ b))
      (gluedWienerProcess_zero ω), h.compactScaleInv_compactScaleFunction]

/-- Upper barrier constraint `R_t ≤ b` everywhere. -/
theorem timeChangedReflectedProcess_le {μ σ : ℝ → ℝ} {K : Finset ℝ} {l r c_σ C_σ B_μ : ℝ}
    (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (x₀ b : ℝ) (t : ℝ≥0)
    (ω : ℕ → C(unitInterval, ℝ)) : timeChangedReflectedProcess μ σ x₀ b t ω ≤ b := by
  rw [timeChangedReflectedProcess_apply]
  calc compactScaleInv μ σ (skorokhodUpperReflect gluedWienerProcess _ _ _ ω)
      ≤ compactScaleInv μ σ (compactScaleFunction μ σ b) := h.strictMono_compactScaleInv.monotone
          (skorokhodUpperReflect_le _ _ _ (continuous_gluedWienerProcess ω))
    _ = b := h.compactScaleInv_compactScaleFunction b

/-- Initial regulator value `D_0 = max 0 (x₀ - b)`. -/
theorem timeChangedReflectedRegulator_zero {μ σ : ℝ → ℝ} {K : Finset ℝ} {l r c_σ C_σ B_μ : ℝ}
    (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (x₀ b : ℝ) (ω : ℕ → C(unitInterval, ℝ)) :
    timeChangedReflectedRegulator μ σ x₀ b 0 ω = max 0 (x₀ - b) := by
  rw [timeChangedReflectedRegulator_apply,
    h.timeChangeInv_zero _ _ (continuous_gluedWienerProcess ω),
    show (0 : WithTop ℝ≥0) = ((0 : ℝ≥0) : WithTop ℝ≥0) from rfl, untopA_coe_nnreal,
    skorokhodUpperRegulator_zero (h.strictMono_compactScaleFunction.monotone (min_le_right x₀ b))
      (gluedWienerProcess_zero ω), mul_zero, add_zero]

/-- Nonnegativity of `timeChangedReflectedRegulator`. -/
theorem timeChangedReflectedRegulator_nonneg (μ σ : ℝ → ℝ) (x₀ b : ℝ) (t : ℝ≥0)
    (ω : ℕ → C(unitInterval, ℝ)) : 0 ≤ timeChangedReflectedRegulator μ σ x₀ b t ω := by
  rw [timeChangedReflectedRegulator_apply]
  exact add_nonneg (le_max_left _ _) (mul_nonneg (inv_nonneg.mpr (compactScaleDeriv_pos μ σ b).le)
    (skorokhodUpperRegulator_nonneg gluedWienerProcess _ _ _ ω))

/-- Pathwise monotonicity of `timeChangedReflectedRegulator` in `t : ℝ≥0`. -/
theorem monotone_timeChangedReflectedRegulator {μ σ : ℝ → ℝ} {K : Finset ℝ} {l r c_σ C_σ B_μ : ℝ}
    (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (x₀ b : ℝ) (ω : ℕ → C(unitInterval, ℝ)) :
    Monotone (fun t ↦ timeChangedReflectedRegulator μ σ x₀ b t ω) := fun _ _ ht ↦ by
  simp only [timeChangedReflectedRegulator_apply]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (monotone_skorokhodUpperRegulator _ _ (continuous_gluedWienerProcess ω)
      (untopA_timeChangeInv_mono μ σ h _ _ ω ht))
    (inv_nonneg.mpr (compactScaleDeriv_pos μ σ b).le)) _

/-- Pathwise sample-path continuity of `timeChangedReflectedProcess`. -/
theorem continuous_timeChangedReflectedProcess {μ σ : ℝ → ℝ} {K : Finset ℝ} {l r c_σ C_σ B_μ : ℝ}
    (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (x₀ b : ℝ) (ω : ℕ → C(unitInterval, ℝ)) :
    Continuous (fun t ↦ timeChangedReflectedProcess μ σ x₀ b t ω) :=
  h.continuous_compactScaleInv.comp
    ((continuous_skorokhodUpperReflect _ _ (continuous_gluedWienerProcess ω)).comp
      (h.continuous_untopA_timeChangeInv _ _ (continuous_gluedWienerProcess ω)))

/-- Pathwise sample-path continuity of `timeChangedReflectedRegulator`. -/
theorem continuous_timeChangedReflectedRegulator {μ σ : ℝ → ℝ} {K : Finset ℝ} {l r c_σ C_σ B_μ : ℝ}
    (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (x₀ b : ℝ) (ω : ℕ → C(unitInterval, ℝ)) :
    Continuous (fun t ↦ timeChangedReflectedRegulator μ σ x₀ b t ω) :=
  continuous_const.add (continuous_const.mul
    ((continuous_skorokhodUpperRegulator _ _ (continuous_gluedWienerProcess ω)).comp
      (h.continuous_untopA_timeChangeInv _ _ (continuous_gluedWienerProcess ω))))

namespace IsCompactPiecewiseSDE

/-- Flat-off regulator constancy: if `R_s < b` on `(u, v)`, then `D_v = D_u`. -/
theorem timeChangedReflectedRegulator_eq_of_lt_Ioo {μ σ : ℝ → ℝ} {K : Finset ℝ}
    {l r c_σ C_σ B_μ : ℝ} (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (x₀ b : ℝ)
    {u v : ℝ≥0} (huv : u ≤ v) (ω : ℕ → C(unitInterval, ℝ))
    (hlt : ∀ s ∈ Set.Ioo u v, timeChangedReflectedProcess μ σ x₀ b s ω < b) :
    timeChangedReflectedRegulator μ σ x₀ b v ω = timeChangedReflectedRegulator μ σ x₀ b u ω := by
  let S_b := compactScaleFunction μ σ b; let S_0 := compactScaleFunction μ σ (min x₀ b)
  let α := timeChangeInv gluedWienerProcess μ σ S_b S_0
  have hab : (α u ω).untopA ≤ (α v ω).untopA := untopA_timeChangeInv_mono μ σ h S_b S_0 ω huv
  have hL : skorokhodUpperRegulator gluedWienerProcess S_b S_0 (α v ω).untopA ω =
      skorokhodUpperRegulator gluedWienerProcess S_b S_0 (α u ω).untopA ω := by
    refine skorokhodUpperRegulator_eq_of_lt_Ioo hab (continuous_gluedWienerProcess ω) fun r hr ↦ ?_
    let s : ℝ≥0 := timeChangeClock gluedWienerProcess μ σ S_b S_0 r ω
    have hs_mem : s ∈ Set.Ioo u v := by
      have hCu := h.timeChangeClock_untopA_timeChangeInv S_b S_0 u (continuous_gluedWienerProcess ω)
      have hCv := h.timeChangeClock_untopA_timeChangeInv S_b S_0 v (continuous_gluedWienerProcess ω)
      exact ⟨hCu ▸ h.strictMono_timeChangeClock S_b S_0 (continuous_gluedWienerProcess ω) hr.1,
        hCv ▸ h.strictMono_timeChangeClock S_b S_0 (continuous_gluedWienerProcess ω) hr.2⟩
    have hαs : (α s ω).untopA = r :=
      (h.strictMono_timeChangeClock S_b S_0 (continuous_gluedWienerProcess ω)).injective
        (h.timeChangeClock_untopA_timeChangeInv S_b S_0 s (continuous_gluedWienerProcess ω))
    have hlt' := hlt s hs_mem; rw [timeChangedReflectedProcess_apply] at hlt'
    change compactScaleInv μ σ
      (skorokhodUpperReflect gluedWienerProcess S_b S_0 (α s ω).untopA ω) < b at hlt'
    rw [hαs] at hlt'
    calc skorokhodUpperReflect gluedWienerProcess S_b S_0 r ω
        = compactScaleFunction μ σ
            (compactScaleInv μ σ (skorokhodUpperReflect gluedWienerProcess S_b S_0 r ω)) :=
          (h.compactScaleFunction_compactScaleInv _).symm
      _ < S_b := h.strictMono_compactScaleFunction hlt'
  rw [timeChangedReflectedRegulator_apply, timeChangedReflectedRegulator_apply]
  exact congrArg (fun z ↦ max 0 (x₀ - b) + (compactScaleDeriv μ σ b)⁻¹ * z) hL

/-- Strong adaptedness of `timeChangedReflectedProcess` to `reflectedSDEFiltration`. -/
theorem stronglyAdapted_timeChangedReflectedProcess {μ σ : ℝ → ℝ} {K : Finset ℝ}
    {l r c_σ C_σ B_μ : ℝ} (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (x₀ b : ℝ) :
    StronglyAdapted (reflectedSDEFiltration h gluedWienerFiltration
      isFilteredPreBrownianReal_gluedWienerFiltration.adapted continuous_gluedWienerProcess
      (compactScaleFunction μ σ b) (compactScaleFunction μ σ (min x₀ b)))
      (timeChangedReflectedProcess μ σ x₀ b) := fun t ↦ by
  let S_b := compactScaleFunction μ σ b; let S_0 := compactScaleFunction μ σ (min x₀ b)
  let Y := skorokhodUpperReflect gluedWienerProcess S_b S_0
  have hY_prog : IsStronglyProgressive gluedWienerFiltration Y :=
    ((stronglyAdapted_skorokhodUpperReflect
        isFilteredPreBrownianReal_gluedWienerFiltration.adapted continuous_gluedWienerProcess
        S_b S_0).isStronglyPredictable_of_continuous
      (fun ω ↦ continuous_skorokhodUpperReflect S_b S_0
        (continuous_gluedWienerProcess ω))).isStronglyProgressive
  have hstop := _root_.MeasureTheory.measurable_stoppedValue hY_prog
    (h.isStoppingTime_timeChangeInv isFilteredPreBrownianReal_gluedWienerFiltration.adapted
      continuous_gluedWienerProcess S_b S_0 t)
  rw [reflectedSDEFiltration_apply, show timeChangedReflectedProcess μ σ x₀ b t =
      compactScaleInv μ σ ∘ stoppedValue Y (timeChangeInv gluedWienerProcess μ σ S_b S_0 t) from
    funext fun ω ↦ timeChangedReflectedProcess_apply μ σ x₀ b t ω]
  let : MeasurableSpace (ℕ → C(unitInterval, ℝ)) :=
    (h.isStoppingTime_timeChangeInv isFilteredPreBrownianReal_gluedWienerFiltration.adapted
      continuous_gluedWienerProcess S_b S_0 t).measurableSpace
  exact (h.continuous_compactScaleInv.measurable.comp hstop).stronglyMeasurable

/-- Strong adaptedness of `timeChangedReflectedRegulator` to `reflectedSDEFiltration`. -/
theorem stronglyAdapted_timeChangedReflectedRegulator {μ σ : ℝ → ℝ} {K : Finset ℝ}
    {l r c_σ C_σ B_μ : ℝ} (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (x₀ b : ℝ) :
    StronglyAdapted (reflectedSDEFiltration h gluedWienerFiltration
        isFilteredPreBrownianReal_gluedWienerFiltration.adapted continuous_gluedWienerProcess
        (compactScaleFunction μ σ b) (compactScaleFunction μ σ (min x₀ b)))
      (timeChangedReflectedRegulator μ σ x₀ b) := fun t ↦ by
  let S_b := compactScaleFunction μ σ b; let S_0 := compactScaleFunction μ σ (min x₀ b)
  let L := skorokhodUpperRegulator gluedWienerProcess S_b S_0
  have hL_prog : IsStronglyProgressive gluedWienerFiltration L :=
    ((stronglyAdapted_skorokhodUpperRegulator
        isFilteredPreBrownianReal_gluedWienerFiltration.adapted continuous_gluedWienerProcess
        S_b S_0).isStronglyPredictable_of_continuous
      (fun ω ↦ continuous_skorokhodUpperRegulator S_b S_0
        (continuous_gluedWienerProcess ω))).isStronglyProgressive
  have hstop := _root_.MeasureTheory.measurable_stoppedValue hL_prog
    (h.isStoppingTime_timeChangeInv isFilteredPreBrownianReal_gluedWienerFiltration.adapted
      continuous_gluedWienerProcess S_b S_0 t)
  rw [reflectedSDEFiltration_apply, show timeChangedReflectedRegulator μ σ x₀ b t =
      (fun ω ↦ max 0 (x₀ - b) + (compactScaleDeriv μ σ b)⁻¹ *
        stoppedValue L (timeChangeInv gluedWienerProcess μ σ S_b S_0 t) ω) from
    funext fun ω ↦ timeChangedReflectedRegulator_apply μ σ x₀ b t ω]
  let : MeasurableSpace (ℕ → C(unitInterval, ℝ)) :=
    (h.isStoppingTime_timeChangeInv isFilteredPreBrownianReal_gluedWienerFiltration.adapted
      continuous_gluedWienerProcess S_b S_0 t).measurableSpace
  exact (measurable_const.add (measurable_const.mul hstop)).stronglyMeasurable

end IsCompactPiecewiseSDE

end ReflectedDefinitions

/-! ### Section 2: Weak Reflected Piecewise-Continuous SDE Realization -/

section ReflectedSDERealization

private lemma intIicEq {g : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Iic t, g s ∂nnvolume = ∫ s in Set.Ioc 0 t, g s ∂nnvolume := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma nnvIic (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Set.Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma stieltjes_singleton_zero_of_continuous {d : ℝ≥0 → ℝ} (hd_mono : Monotone d)
    (hd_cad : IsCadlag d) (hd_cont : Continuous d) {u : ℝ≥0} (hu0 : 0 < u) :
    (stieltjesOfCadlagMono d hd_mono hd_cad).measure {u} = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
  rw [zero_add]
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp (hd_cont.continuousAt (x := u))
    (ε : ℝ) (NNReal.coe_pos.mpr hε)
  let a : ℝ≥0 := max 0 (u - Real.toNNReal (δ / 2))
  have hau : a < u := max_lt hu0 (tsub_lt_self hu0 (Real.toNNReal_pos.mpr (half_pos hδ0)))
  have hsub : (u : ℝ) - a ≤ δ / 2 := by
    have hsub' : (u : ℝ) - (u - Real.toNNReal (δ / 2) : ℝ≥0) ≤ δ / 2 := by
      by_cases h1 : Real.toNNReal (δ / 2) ≤ u
      · rw [NNReal.coe_sub h1, Real.coe_toNNReal _ (half_pos hδ0).le]; ring_nf; exact le_rfl
      · have h0 : u - Real.toNNReal (δ / 2) = 0 := tsub_eq_zero_of_le (not_le.mp h1).le
        rw [h0, NNReal.coe_zero, sub_zero]
        have hlt := NNReal.coe_lt_coe.mpr (not_le.mp h1)
        rw [Real.coe_toNNReal _ (half_pos hδ0).le] at hlt; linarith
    dsimp only [a]; linarith [NNReal.coe_le_coe.mpr (le_max_right 0 (u - Real.toNNReal (δ / 2)))]
  have hdist : dist a u < δ := by
    rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hau.le)), neg_sub]
    linarith
  have hDa : |d a - d u| < (ε : ℝ) := by simpa only [Real.dist_eq] using hδ hdist
  calc (stieltjesOfCadlagMono d hd_mono hd_cad).measure {u}
      ≤ (stieltjesOfCadlagMono d hd_mono hd_cad).measure (Set.Ioc a u) :=
        measure_mono (Set.singleton_subset_iff.mpr ⟨hau, le_rfl⟩)
    _ = ENNReal.ofReal (d u - d a) := stieltjesOfCadlagMono_measure_Ioc d hd_mono hd_cad a u
    _ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal (by linarith [(abs_lt.mp hDa).1])
    _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal

private lemma stieltjes_measure_lt_eq_zero {d g : ℝ≥0 → ℝ} (hd_mono : Monotone d)
    (hd_cad : IsCadlag d) (hd_cont : Continuous d) (hg_cont : Continuous g) (u : ℝ≥0)
    (hu0 : 0 < u) {C : ℝ}
    (hd_eq : ∀ {v w : ℝ≥0}, v ≤ w → (∀ s ∈ Set.Ioo v w, g s < C) → d w = d v) :
    (stieltjesOfCadlagMono d hd_mono hd_cad).measure {s ∈ Set.Ioc 0 u | g s < C} = 0 := by
  let μD := (stieltjesOfCadlagMono d hd_mono hd_cad).measure
  have hμD_sing : μD {u} = 0 := stieltjes_singleton_zero_of_continuous hd_mono hd_cad hd_cont hu0
  let P_rat := {pq : ℚ × ℚ // (0 : ℝ) ≤ pq.1 ∧ (pq.1 : ℝ) < pq.2 ∧ (pq.2 : ℝ) ≤ u ∧
    ∀ s ∈ Set.Ioo (Real.toNNReal pq.1) (Real.toNNReal pq.2), g s < C}
  have h_sub : {s ∈ Set.Ioc 0 u | g s < C} ⊆
      {u} ∪ ⋃ x : P_rat, Set.Ioo (Real.toNNReal x.1.1) (Real.toNNReal x.1.2) := by
    intro s ⟨⟨hs0, hsu⟩, hsg⟩
    rcases eq_or_lt_of_le hsu with rfl | hsu_lt
    · exact Or.inl rfl
    · right
      obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := s))
        (C - g s) (sub_pos.mpr hsg)
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (max_lt (NNReal.coe_pos.mpr hs0)
        (sub_lt_self (s : ℝ) hδ0))
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right (s : ℝ) hδ0)
        (NNReal.coe_lt_coe.mpr hsu_lt))
      have hp0 : (0 : ℝ) ≤ p := (le_max_left _ _).trans hp1.le
      have hpq : (p : ℝ) < q := hp2.trans hq1
      have hp_nn : Real.toNNReal p < s := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hp0]; exact hp2
      have hq_nn : s < Real.toNNReal q := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (hp0.trans hpq.le)]; exact hq1
      refine Set.mem_iUnion.mpr ⟨⟨(p, q), hp0, hpq, hq2.le.trans (min_le_right _ _),
        fun r hr ↦ ?_⟩, hp_nn, hq_nn⟩
      have hdist : dist r s < δ := by
        rw [NNReal.dist_eq, abs_lt]
        have hr1 : (p : ℝ) < r := by
          simpa only [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hp0] using hr.1
        have hr2 : (r : ℝ) < q := by
          simpa only [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (hp0.trans hpq.le)] using hr.2
        have hsd1 : (s : ℝ) - δ < p := (le_max_right _ _).trans_lt hp1
        have hsd2 : (q : ℝ) < (s : ℝ) + δ := hq2.trans_le (min_le_left _ _)
        constructor <;> linarith
      linarith [(abs_lt.mp (by simpa only [Real.dist_eq] using hδ hdist)).2]
  refine measure_mono_null h_sub (measure_union_null hμD_sing (measure_iUnion_null fun x ↦ ?_))
  refine measure_mono_null Set.Ioo_subset_Ioc_self ?_
  rw [stieltjesOfCadlagMono_measure_Ioc, hd_eq (Real.toNNReal_mono x.2.2.1.le) x.2.2.2.2,
    sub_self, ENNReal.ofReal_zero]

namespace IsCompactPiecewiseSDE

private lemma map_withDensity_timeChangeClock_eq
    {μ σ : ℝ → ℝ} {K : Finset ℝ} {l r c_σ C_σ B_μ : ℝ}
    (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (S_b S_0 : ℝ) (T : ℝ≥0)
    (ω : ℕ → C(unitInterval, ℝ)) :
    ((nnvolume.restrict (Set.Ioc 0
        (timeChangeInv gluedWienerProcess μ σ S_b S_0 T ω).untopA)).withDensity
      (fun v ↦ ENNReal.ofReal (((timeChangedVol μ σ
        (skorokhodUpperReflect gluedWienerProcess S_b S_0 v ω)) ^ 2)⁻¹))).map
        (fun v ↦ timeChangeClock gluedWienerProcess μ σ S_b S_0 v ω) = timeMeasure T := by
  let α := timeChangeInv gluedWienerProcess μ σ S_b S_0
  let C := timeChangeClock gluedWienerProcess μ σ S_b S_0
  let Y := skorokhodUpperReflect gluedWienerProcess S_b S_0; let σt := timeChangedVol μ σ
  let f (v : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal (((σt (Y v ω)) ^ 2)⁻¹)
  let c1 := Real.exp (-((r - l) * (2 * B_μ / c_σ ^ 2))) * c_σ
  have hc1 : 0 < c1 := mul_pos (Real.exp_pos _) h.hc_σ
  have hint (w : ℝ≥0) : Integrable (fun v ↦ ((σt (Y v ω)) ^ 2)⁻¹) (timeMeasure w) :=
    (integrable_const ((c1 ^ 2)⁻¹)).mono' (((h.measurable_timeChangedVol.comp
      (continuous_skorokhodUpperReflect S_b S_0
        (continuous_gluedWienerProcess ω)).measurable).pow_const
        2).inv.aestronglyMeasurable) (.of_forall fun v ↦ by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
      exact inv_anti₀ (sq_pos_of_pos hc1) (pow_le_pow_left₀ hc1.le (h.timeChangedVol_ge _) 2))
  have h_eval (u : ℝ≥0) : ∫⁻ v in Set.Ioc 0 u, f v ∂nnvolume = (C u ω : ℝ≥0∞) := by
    have htm : nnvolume.restrict (Set.Ioc 0 u) = timeMeasure u := by
      rw [timeMeasure_def, nnvolume_def]
    rw [htm, ← ofReal_integral_eq_lintegral_ofReal (hint u)
      (.of_forall fun _ ↦ inv_nonneg.mpr (sq_nonneg _)), ← ENNReal.ofReal_coe_nnreal]
    congr 1
    have him := NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map (μ := timeMeasure u)
      (fun r : ℝ ↦ ((σt (Y r.toNNReal ω)) ^ 2)⁻¹)
    simp only [Real.toNNReal_coe] at him
    rw [← him, map_coe_timeMeasure u, ← intervalIntegral.integral_of_le u.coe_nonneg]
    dsimp only [C, σt, Y]; rw [timeChangeClock_apply]
    exact (Real.coe_toNNReal _ (intervalIntegral.integral_nonneg u.coe_nonneg
      fun _ _ ↦ inv_nonneg.mpr (sq_nonneg _))).symm
  let ν := (nnvolume.restrict (Set.Ioc 0 (α T ω).untopA)).withDensity f
  have hν_univ : ν univ = (T : ℝ≥0∞) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h_eval]; dsimp only [C, α]
    rw [h.timeChangeClock_untopA_timeChangeInv _ _ _ (continuous_gluedWienerProcess ω)]
  have : IsFiniteMeasure ν := ⟨hν_univ ▸ ENNReal.coe_lt_top⟩
  have : IsFiniteMeasure (ν.map fun v ↦ C v ω) := Measure.isFiniteMeasure_map ν _
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  have hpre : (fun v ↦ C v ω) ⁻¹' Iic t = Iic (α t ω).untopA := by
    ext v; rw [Set.mem_preimage, Set.mem_Iic, Set.mem_Iic]
    have heq := h.timeChangeClock_untopA_timeChangeInv S_b S_0 t (continuous_gluedWienerProcess ω)
    exact ⟨fun hv ↦ (h.strictMono_timeChangeClock S_b S_0
        (continuous_gluedWienerProcess ω)).le_iff_le.mp (hv.trans heq.symm.le),
      fun hv ↦ ((h.strictMono_timeChangeClock S_b S_0
        (continuous_gluedWienerProcess ω)).monotone hv).trans_eq heq⟩
  have h_i1 : Set.Iic (α t ω).untopA ∩ Set.Ioc 0 (α T ω).untopA =
      Set.Ioc 0 (min (α t ω).untopA (α T ω).untopA) := by ext; simp [and_left_comm]
  have h_i2 : Set.Iic t ∩ Set.Ioc (0 : ℝ≥0) T = Set.Ioc 0 (min t T) := by ext; simp [and_left_comm]
  rw [Measure.map_apply (h.continuous_timeChangeClock S_b S_0
      (continuous_gluedWienerProcess ω)).measurable measurableSet_Iic, hpre,
    withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, h_i1,
    h_eval, ← Monotone.map_min (h.strictMono_untopA_timeChangeInv S_b S_0
      (continuous_gluedWienerProcess ω)).monotone]
  dsimp only [C, α]
  rw [h.timeChangeClock_untopA_timeChangeInv _ _ _ (continuous_gluedWienerProcess ω),
    timeMeasure_def, Measure.restrict_apply measurableSet_Iic, h_i2, ← nnvolume_def,
    nnvolume_Ioc, min_comm, tsub_zero]

private lemma ae_stieltjes_compactScaleInv_eq
    {μ σ : ℝ → ℝ} {K : Finset ℝ} {l r c_σ C_σ B_μ : ℝ}
    (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (x₀ b : ℝ) (u : ℝ≥0)
    (ω : ℕ → C(unitInterval, ℝ)) : ∫ s in Set.Ioc 0 u, deriv (compactScaleInv μ σ)
        (skorokhodUpperReflect gluedWienerProcess (compactScaleFunction μ σ b)
          (compactScaleFunction μ σ (min x₀ b)) s ω)
        ∂(stieltjesOfCadlagMono
          (fun s ↦ skorokhodUpperRegulator gluedWienerProcess (compactScaleFunction μ σ b)
            (compactScaleFunction μ σ (min x₀ b)) s ω)
          (monotone_skorokhodUpperRegulator _ _ (continuous_gluedWienerProcess ω))
          (continuous_skorokhodUpperRegulator _ _
            (continuous_gluedWienerProcess ω)).isCadlag).measure =
      (compactScaleDeriv μ σ b)⁻¹ *
        skorokhodUpperRegulator gluedWienerProcess (compactScaleFunction μ σ b)
          (compactScaleFunction μ σ (min x₀ b)) u ω := by
  let S_b := compactScaleFunction μ σ b; let S_0 := compactScaleFunction μ σ (min x₀ b)
  let Y := skorokhodUpperReflect gluedWienerProcess S_b S_0
  let L := skorokhodUpperRegulator gluedWienerProcess S_b S_0
  have hL0 : L 0 ω = 0 := skorokhodUpperRegulator_zero
    (h.strictMono_compactScaleFunction.monotone (min_le_right x₀ b)) (gluedWienerProcess_zero ω)
  rcases eq_or_lt_of_le (zero_le : 0 ≤ u) with rfl | hu0
  · rw [Set.Ioc_self, Measure.restrict_empty, integral_zero_measure]
    change 0 = (compactScaleDeriv μ σ b)⁻¹ * L 0 ω; rw [hL0, mul_zero]
  let μL := (stieltjesOfCadlagMono
    (fun s ↦ skorokhodUpperRegulator gluedWienerProcess (compactScaleFunction μ σ b)
      (compactScaleFunction μ σ (min x₀ b)) s ω)
    (monotone_skorokhodUpperRegulator _ _ (continuous_gluedWienerProcess ω))
    (continuous_skorokhodUpperRegulator _ _ (continuous_gluedWienerProcess ω)).isCadlag).measure
  have hμL_null : μL {s ∈ Set.Ioc 0 u | Y s ω < S_b} = 0 := stieltjes_measure_lt_eq_zero
    (monotone_skorokhodUpperRegulator _ _ (continuous_gluedWienerProcess ω))
    (continuous_skorokhodUpperRegulator _ _ (continuous_gluedWienerProcess ω)).isCadlag
    (continuous_skorokhodUpperRegulator _ _ (continuous_gluedWienerProcess ω))
    (continuous_skorokhodUpperReflect _ _ (continuous_gluedWienerProcess ω)) u hu0
    fun hvw hlt ↦ skorokhodUpperRegulator_eq_of_lt_Ioo hvw (continuous_gluedWienerProcess ω) hlt
  have hae : ∀ᵐ s ∂(μL.restrict (Set.Ioc 0 u)),
      deriv (compactScaleInv μ σ) (Y s ω) = (compactScaleDeriv μ σ b)⁻¹ := by
    have hs_ms : MeasurableSet {s ∈ Set.Ioc 0 u | Y s ω < S_b} :=
      measurableSet_Ioc.inter (measurableSet_lt (continuous_skorokhodUpperReflect S_b S_0
        (continuous_gluedWienerProcess ω)).measurable measurable_const)
    have hnot : ∀ᵐ s ∂(μL.restrict (Set.Ioc 0 u)), s ∉ {s ∈ Set.Ioc 0 u | Y s ω < S_b} :=
      ae_iff.mpr (by
        simp only [not_not]
        change (μL.restrict (Set.Ioc 0 u)) {s ∈ Set.Ioc 0 u | Y s ω < S_b} = 0
        rw [Measure.restrict_apply hs_ms]; exact measure_mono_null Set.inter_subset_left hμL_null)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hnot] with s hs hns
    have hY_eq : Y s ω = S_b := le_antisymm
      (skorokhodUpperReflect_le S_b S_0 s (continuous_gluedWienerProcess ω))
      (not_lt.mp fun h ↦ hns ⟨hs, h⟩)
    rw [hY_eq, h.deriv_compactScaleInv, h.compactScaleInv_compactScaleFunction]
  change ∫ s in Set.Ioc 0 u, deriv (compactScaleInv μ σ) (Y s ω) ∂μL =
    (compactScaleDeriv μ σ b)⁻¹ * L u ω
  rw [setIntegral_congr_ae (μ := μL) measurableSet_Ioc
    ((ae_restrict_iff' measurableSet_Ioc).mp hae), setIntegral_const, smul_eq_mul, measureReal_def]
  dsimp only [μL]; rw [stieltjesOfCadlagMono_measure_Ioc]
  change (ENNReal.ofReal (L u ω - L 0 ω)).toReal * (compactScaleDeriv μ σ b)⁻¹ =
    (compactScaleDeriv μ σ b)⁻¹ * L u ω
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr
    (monotone_skorokhodUpperRegulator S_b S_0 (continuous_gluedWienerProcess ω) zero_le))]
  dsimp only [L] at hL0 ⊢; rw [hL0, sub_zero, mul_comm]

/-- **SDE realization of `timeChangedReflectedProcess`**: on `(ℕ → C(unitInterval, ℝ),
stdWienerInfinitePi)`, the process `R_t = timeChangedReflectedProcess μ σ x₀ b t` and regulator
`D_t = timeChangedReflectedRegulator μ σ x₀ b t` solve the upper-barrier reflected piecewise-
continuous SDE `R_t = x₀ + ∫₀^t μ(R_s) ds + ∫₀^t σ(R_s) dW^b_s - D_t` almost surely for all
`t : ℝ≥0`. -/
theorem ae_timeChangedReflectedProcess_sde {μ σ : ℝ → ℝ} {K : Finset ℝ} {l r c_σ C_σ B_μ : ℝ}
    (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (x₀ b : ℝ) :
    ∀ᵐ ω ∂stdWienerInfinitePi, ∀ t : ℝ≥0,
      timeChangedReflectedProcess μ σ x₀ b t ω = x₀ +
        (isFilteredPreBrownianReal_timeChanged_glued h (compactScaleFunction μ σ b)
          (compactScaleFunction μ σ (min x₀ b))).itoIntegral
          (fun s ω' ↦ σ (timeChangedReflectedProcess μ σ x₀ b s ω')) t ω +
        ∫ s in Iic t, μ (timeChangedReflectedProcess μ σ x₀ b s ω) ∂nnvolume -
        timeChangedReflectedRegulator μ σ x₀ b t ω := by
  let S_b := compactScaleFunction μ σ b; let S_0 := compactScaleFunction μ σ (min x₀ b)
  let Q := compactScaleInv μ σ; let S := compactScaleFunction μ σ
  let Y := skorokhodUpperReflect gluedWienerProcess S_b S_0
  let L := skorokhodUpperRegulator gluedWienerProcess S_b S_0
  let C := timeChangeClock gluedWienerProcess μ σ S_b S_0
  let α := timeChangeInv gluedWienerProcess μ σ S_b S_0
  let R := timeChangedReflectedProcess μ σ x₀ b; let D := timeChangedReflectedRegulator μ σ x₀ b
  let ℱ := gluedWienerFiltration; let 𝒢 := reflectedSDEFiltration h gluedWienerFiltration
    isFilteredPreBrownianReal_gluedWienerFiltration.adapted continuous_gluedWienerProcess S_b S_0
  let P := stdWienerInfinitePi; let hB := isFilteredPreBrownianReal_gluedWienerFiltration
  let hWb := isFilteredPreBrownianReal_timeChanged_glued h S_b S_0
  let σt := timeChangedVol μ σ; let c1 := Real.exp (-((r - l) * (2 * B_μ / c_σ ^ 2))) * c_σ
  have hcB : ∀ᵐ ω ∂P, Continuous (fun u ↦ gluedWienerProcess u ω) :=
    .of_forall continuous_gluedWienerProcess
  let K_Q := K.image S
  have hKQ2 : ∀ y ∉ (K_Q : Set ℝ), ContDiffAt ℝ 2 Q y := fun y hy ↦
    h.contDiffAt_two_compactScaleInv fun hQyK ↦ hy (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨Q y, hQyK, h.compactScaleFunction_compactScaleInv y⟩))
  have hKQ2_bdd : ∀ M : ℝ, ∃ B : ℝ, ∀ y ∈ Icc (-M) M, y ∉ (K_Q : Set ℝ) →
      |deriv (deriv Q) y| ≤ B := fun _ ↦ ⟨2 * B_μ / c1 ^ 2, fun y _ hy ↦ by
    have hc1 : 0 < c1 := mul_pos (Real.exp_pos _) h.hc_σ
    have hQy : Q y ∉ (K : Set ℝ) := fun hQyK ↦ hy (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨Q y, hQyK, h.compactScaleFunction_compactScaleInv y⟩))
    rw [h.deriv_deriv_compactScaleInv hQy, abs_div, abs_mul, abs_of_pos two_pos,
      abs_of_pos (sq_pos_of_pos (mul_pos (compactScaleDeriv_pos μ σ _) (h.σ_pos _))),
      ← timeChangedVol_apply]
    exact div_le_div₀ (mul_nonneg zero_le_two h.B_μ_nonneg)
      (mul_le_mul_of_nonneg_left (h.hμ_bdd _) zero_le_two) (sq_pos_of_pos hc1)
      (pow_le_pow_left₀ hc1.le (h.timeChangedVol_ge y) 2)⟩
  let X_Y u ω := S_0 + gluedWienerProcess u ω
  have hXY_cont (ω : ℕ → C(unitInterval, ℝ)) : Continuous (fun u ↦ X_Y u ω) :=
    continuous_const.add (continuous_gluedWienerProcess ω)
  have hY_sa : StronglyAdapted ℱ Y := stronglyAdapted_skorokhodUpperReflect
    isFilteredPreBrownianReal_gluedWienerFiltration.adapted continuous_gluedWienerProcess S_b S_0
  have hY_cad (ω : ℕ → C(unitInterval, ℝ)) : IsCadlag (fun u ↦ Y u ω) :=
    (continuous_skorokhodUpperReflect S_b S_0 (continuous_gluedWienerProcess ω)).isCadlag
  have hL_mono (ω : ℕ → C(unitInterval, ℝ)) : Monotone (fun u ↦ L u ω) :=
    monotone_skorokhodUpperRegulator S_b S_0 (continuous_gluedWienerProcess ω)
  have hL_cad (ω : ℕ → C(unitInterval, ℝ)) : IsCadlag (fun u ↦ L u ω) :=
    (continuous_skorokhodUpperRegulator S_b S_0 (continuous_gluedWienerProcess ω)).isCadlag
  have h1_bi : BrownianIntegrable ℱ P 1 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have hXY_eq : ∀ᵐ ω ∂P, ∀ u : ℝ≥0,
      X_Y u ω = X_Y 0 ω + hB.localItoIntegral 1 u ω + ∫ s in Iic u, (0 : ℝ) ∂nnvolume := by
    filter_upwards [hB.localItoIntegral_one_indist hcB] with ω h1 u
    simp only [X_Y, gluedWienerProcess_zero, add_zero, h1 u, integral_zero, add_zero]
  have h_ito : ∀ᵐ ω ∂P, ∀ N : ℕ, ∀ u ≤ (N : ℝ≥0),
      disc (fun _ _ ↦ (0 : ℝ)) u ω * Q (Y u ω) - Q (Y 0 ω) =
        hB.localItoIntegral (fun s ω' ↦ disc (fun _ _ ↦ (0 : ℝ)) s ω' *
          deriv Q (leftLimProcess Y s ω') * 1) u ω +
        ∫ s in Iic u, disc (fun _ _ ↦ (0 : ℝ)) s ω * (deriv Q (Y s ω) * (0 : ℝ) +
          (1 / 2) * deriv (deriv Q) (Y s ω) * (1 : ℝ) ^ 2 - (0 : ℝ) * Q (Y s ω)) ∂nnvolume -
        ∫ s in {s ∈ Set.Ioc 0 u | L s ω = Function.leftLim (fun v ↦ L v ω) s},
          disc (fun _ _ ↦ (0 : ℝ)) s ω * deriv Q (Y s ω)
            ∂(stieltjesOfCadlagMono _ (hL_mono ω) (hL_cad ω)).measure +
        ∑' s : Set.Ioc (0 : ℝ≥0) u, disc (fun _ _ ↦ (0 : ℝ)) s.1 ω *
          (Q (Y s.1 ω) - Q (leftLimProcess Y s.1 ω)) :=
    ae_all_iff.mpr fun N ↦ hB.discounted_ito_formula_piecewise_contDiff_sub_monotoneCadlag hcB
      h.contDiff_compactScaleInv K_Q hKQ2 hKQ2_bdd (r := fun _ _ ↦ (0 : ℝ))
      (b := fun _ _ ↦ (0 : ℝ)) (T := (N : ℝ≥0)) (.of_forall hXY_cont) hL_mono hL_cad hY_sa hY_cad
      (fun _ ↦ stronglyMeasurable_const)
      (.of_forall fun _ _ ↦ by simp only [IntegrableOn, nnvIic]; exact integrableOn_zero)
      h1_bi.locallyBrownianIntegrable
      (.of_forall fun _ ↦ by simp only [IntegrableOn, nnvIic]; exact integrableOn_zero)
      (.of_forall fun ω u _ ↦ skorokhodUpperReflect_eq_add_sub gluedWienerProcess S_b S_0 u ω)
      (hXY_eq.mono fun ω h u _ ↦ h u)
  have h_occ : ∀ᵐ ω ∂P, ∀ N : ℕ,
      ∫ s in Iic (N : ℝ≥0), (if Y s ω ∈ (K_Q : Set ℝ) then (1 : ℝ) ^ 2 else 0) ∂nnvolume = 0 :=
    ae_all_iff.mpr fun N ↦ hB.ae_integral_mem_finset_mul_sq_eq_zero_of_sub_monotoneCadlag hcB
      K_Q (T := N) (.of_forall hXY_cont) hL_mono hL_cad hY_sa hY_cad h1_bi.locallyBrownianIntegrable
      (.of_forall fun _ ↦ by simp only [IntegrableOn, nnvIic]; exact integrableOn_zero)
      (.of_forall fun ω u _ ↦ skorokhodUpperReflect_eq_add_sub gluedWienerProcess S_b S_0 u ω)
      (hXY_eq.mono fun ω h u _ ↦ h u)
  let H_σ (s : ℝ≥0) ω : ℝ := σ (R s ω)
  have hH_σ_bi : BrownianIntegrable 𝒢 P H_σ := by
    have hp : IsStronglyPredictable 𝒢 H_σ := by
      let : MeasurableSpace (ℝ≥0 × (ℕ → C(unitInterval, ℝ))) := 𝒢.predictable
      exact (h.measurable_σ.comp ((h.stronglyAdapted_timeChangedReflectedProcess x₀ b
        ).isStronglyPredictable_of_continuous
        (continuous_timeChangedReflectedProcess h x₀ b)).measurable).stronglyMeasurable
    exact ⟨hp, fun _ ↦ (memLp_const C_σ).mono (hp.mono 𝒢.predictable_le_prod).aestronglyMeasurable
      (.of_forall fun p ↦ by
        rw [Function.uncurry_apply_pair, Real.norm_of_nonneg (h.σ_pos _).le,
          Real.norm_of_nonneg h.C_σ_pos.le]
        exact (h.hσ_bdd _).2)⟩
  have h_tc_ito := h.itoIntegral_timeChanged_comp_ae_eq hB continuous_gluedWienerProcess S_b S_0
    hH_σ_bi
  let G_σ (v : ℝ≥0) ω := (compactScaleDeriv μ σ (Q (Y v ω)))⁻¹
  have hG_σ_bi : BrownianIntegrable ℱ P G_σ := by
    have hp : IsStronglyPredictable ℱ G_σ := by
      let : MeasurableSpace (ℝ≥0 × (ℕ → C(unitInterval, ℝ))) := ℱ.predictable
      exact (((h.continuous_compactScaleDeriv.comp h.continuous_compactScaleInv).inv₀
        (fun _ ↦ compactScaleDeriv_ne_zero μ σ _)).measurable.comp
        (hY_sa.isStronglyPredictable_of_continuous
          (fun ω ↦ continuous_skorokhodUpperReflect S_b S_0
            (continuous_gluedWienerProcess ω))).measurable).stronglyMeasurable
    exact ⟨hp, fun _ ↦ (memLp_const (Real.exp ((r - l) * (2 * B_μ / c_σ ^ 2)))).mono
      (hp.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ by
        rw [Function.uncurry_apply_pair, Real.norm_of_nonneg
          (inv_nonneg.mpr (compactScaleDeriv_pos μ σ _).le),
          Real.norm_of_nonneg (Real.exp_pos _).le]
        simpa [Real.exp_neg] using inv_anti₀ (Real.exp_pos _) (h.compactScaleDeriv_ge _))⟩
  have h_tc_congr : hB.itoIntegral (fun v ω' ↦ H_σ (C v ω') ω' * (σt (Y v ω'))⁻¹) ≡ᵐ[P]
      hB.itoIntegral G_σ := by
    refine hB.itoIntegral_congr_indist hcB
      (h.brownianIntegrable_timeChanged_comp hB continuous_gluedWienerProcess S_b S_0 hH_σ_bi)
      hG_σ_bi.isStronglyPredictable fun T ↦ .of_forall fun ⟨v, ω⟩ ↦ ?_
    change σ (Q (Y (α (C v ω) ω).untopA ω)) * (σt (Y v ω))⁻¹ = G_σ v ω
    have hαC : (α (C v ω) ω).untopA = v :=
      (h.strictMono_timeChangeClock S_b S_0 (continuous_gluedWienerProcess ω)).injective
        (h.timeChangeClock_untopA_timeChangeInv S_b S_0 (C v ω) (continuous_gluedWienerProcess ω))
    rw [hαC]; dsimp only [σt, G_σ, Q]; rw [timeChangedVol_apply]
    have hσne := h.σ_ne_zero (compactScaleInv μ σ (Y v ω))
    have hsne := compactScaleDeriv_ne_zero μ σ (compactScaleInv μ σ (Y v ω))
    field_simp [hσne, hsne]
  have h_loc_eq : hB.localItoIntegral
      (fun s ω' ↦ disc (fun _ _ ↦ (0 : ℝ)) s ω' * deriv Q (leftLimProcess Y s ω') * 1) ≡ᵐ[P]
      hB.itoIntegral G_σ := by
    have h_lbi := locallyBrownianIntegrable_disc_mul_leftLim_comp h.contDiff_compactScaleInv
      (fun _ ↦ stronglyMeasurable_const)
      (.of_forall fun _ _ ↦ by simp only [IntegrableOn, nnvIic]; exact integrableOn_zero)
      hY_sa hY_cad h1_bi.locallyBrownianIntegrable
    refine (hB.localItoIntegral_congr_indist hcB h_lbi hG_σ_bi.isStronglyPredictable
      fun T ↦ .of_forall fun ω ↦ (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_).trans
      (hB.localItoIntegral_eq_itoIntegral_indist hcB hG_σ_bi)
    have hll : leftLimProcess Y s ω = Y s ω := by
      have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs.1⟩; rw [leftLimProcess_apply]
      exact leftLim_eq_of_tendsto ((continuous_skorokhodUpperReflect S_b S_0
        (continuous_gluedWienerProcess ω)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have h_d0 : disc (fun _ _ ↦ (0 : ℝ)) s ω = 1 := by simp [disc_apply]
    simp only [h_d0, one_mul, Pi.one_apply, mul_one, hll, h.deriv_compactScaleInv]; rfl
  filter_upwards [h_ito, h_occ, h_tc_ito, h_tc_congr, h_loc_eq] with
    ω hitoω hoccω htcω hconω hlocω t
  let u : ℝ≥0 := (α t ω).untopA; obtain ⟨Nu, hNu⟩ := exists_nat_ge u
  have h_raw := hitoω Nu u hNu
  have h_disc (s : ℝ≥0) : disc (fun _ _ ↦ (0 : ℝ)) s ω = 1 := by simp [disc_apply]
  have h_jump : ∑' s : Set.Ioc (0 : ℝ≥0) u, disc (fun _ _ ↦ (0 : ℝ)) s.1 ω *
      (Q (Y s.1 ω) - Q (leftLimProcess Y s.1 ω)) = 0 := by
    rw [show (fun s : Set.Ioc (0 : ℝ≥0) u ↦ disc (fun _ _ ↦ (0 : ℝ)) s.1 ω *
        (Q (Y s.1 ω) - Q (leftLimProcess Y s.1 ω))) = fun _ ↦ 0 from funext fun s ↦ by
      have : (𝓝[<] s.1).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, s.2.1⟩
      have hll : leftLimProcess Y s.1 ω = Y s.1 ω := by
        rw [leftLimProcess_apply]
        exact leftLim_eq_of_tendsto ((continuous_skorokhodUpperReflect S_b S_0
          (continuous_gluedWienerProcess ω)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      rw [hll, sub_self, mul_zero], tsum_zero]
  have h_st_set : {s ∈ Set.Ioc 0 u | L s ω = Function.leftLim (fun v ↦ L v ω) s} = Set.Ioc 0 u := by
    ext s; refine ⟨And.left, fun hs ↦ ⟨hs, ?_⟩⟩
    have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs.1⟩
    exact (leftLim_eq_of_tendsto ((continuous_skorokhodUpperRegulator S_b S_0
      (continuous_gluedWienerProcess ω)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).symm
  have h_st : ∫ s in {s ∈ Set.Ioc 0 u | L s ω = Function.leftLim (fun v ↦ L v ω) s},
      disc (fun _ _ ↦ (0 : ℝ)) s ω * deriv Q (Y s ω)
        ∂(stieltjesOfCadlagMono _ (hL_mono ω) (hL_cad ω)).measure =
      (compactScaleDeriv μ σ b)⁻¹ * L u ω := by
    rw [h_st_set]
    refine (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_).trans
      (ae_stieltjes_compactScaleInv_eq h x₀ b u ω); rw [h_disc s, one_mul]
  have h_leb_ae : ∀ᵐ v ∂(nnvolume.restrict (Iic u)), Y v ω ∉ (K_Q : Set ℝ) := by
    obtain ⟨N, hN⟩ := exists_nat_ge u
    have hm : Measurable (fun v ↦ Y v ω) :=
      (continuous_skorokhodUpperReflect S_b S_0 (continuous_gluedWienerProcess ω)).measurable
    let ind : ℝ≥0 → ℝ := fun v ↦ if Y v ω ∈ (K_Q : Set ℝ) then 1 else 0
    have hint (w : ℝ≥0) : IntegrableOn ind (Iic w) nnvolume := by
      rw [IntegrableOn, nnvIic]
      exact (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top :
        nnvolume (Set.Ioc 0 w) ≠ ⊤) (C := 1)).mono' (Measurable.ite (hm K_Q.measurableSet)
        measurable_const measurable_const).aestronglyMeasurable (.of_forall fun v ↦ by
          dsimp [ind]; split_ifs <;> norm_num)
    have hind_nn : ∀ v, 0 ≤ ind v := fun v ↦ by dsimp [ind]; split_ifs <;> positivity
    have hle : ∫ v in Iic u, ind v ∂nnvolume ≤ 0 := (setIntegral_mono_set (hint N)
      (.of_forall hind_nn) (Set.Iic_subset_Iic.mpr hN).eventuallySubset).trans_eq
      (by simpa [ind] using hoccω N)
    have h0' := le_antisymm hle (setIntegral_nonneg measurableSet_Iic fun v _ ↦ hind_nn v)
    exact ((integral_eq_zero_iff_of_nonneg hind_nn (hint u)).mp h0').mono fun v hv hmem ↦
      absurd hmem (by simpa [ind] using hv)
  have h_leb : ∫ v in Iic u, disc (fun _ _ ↦ (0 : ℝ)) v ω * (deriv Q (Y v ω) * (0 : ℝ) +
      (1 / 2) * deriv (deriv Q) (Y v ω) * (1 : ℝ) ^ 2 - (0 : ℝ) * Q (Y v ω)) ∂nnvolume =
      ∫ s in Iic t, μ (R s ω) ∂nnvolume := by
    have h1 : ∫ v in Iic u, disc (fun _ _ ↦ (0 : ℝ)) v ω * (deriv Q (Y v ω) * (0 : ℝ) +
        (1 / 2) * deriv (deriv Q) (Y v ω) * (1 : ℝ) ^ 2 - (0 : ℝ) * Q (Y v ω)) ∂nnvolume =
        ∫ v in Iic u, μ (Q (Y v ω)) * ((σt (Y v ω)) ^ 2)⁻¹ ∂nnvolume := by
      refine setIntegral_congr_ae measurableSet_Iic
        (((ae_restrict_iff' measurableSet_Iic).mp h_leb_ae).mono fun v hv hmem ↦ ?_)
      have hQv : Q (Y v ω) ∉ (K : Set ℝ) := fun hmemK ↦ hv hmem (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨Q (Y v ω), hmemK, h.compactScaleFunction_compactScaleInv _⟩))
      rw [h_disc v, one_mul, mul_zero, zero_add, zero_mul, sub_zero, one_pow, mul_one,
        h.deriv_deriv_compactScaleInv hQv]
      dsimp only [σt, Q]; rw [timeChangedVol_apply]; ring
    rw [h1, intIicEq u, intIicEq t]
    let fd (v : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal (((σt (Y v ω)) ^ 2)⁻¹)
    let ν := (nnvolume.restrict (Set.Ioc 0 u)).withDensity fd
    have hμ_meas : Measurable (fun s ↦ μ (R s ω)) :=
      h.measurable_μ.comp (continuous_timeChangedReflectedProcess h x₀ b ω).measurable
    have h_map : ∫ s, μ (R s ω) ∂(timeMeasure t) = ∫ v, μ (Q (Y v ω)) ∂ν := by
      rw [← map_withDensity_timeChangeClock_eq h S_b S_0 t ω,
        integral_map (h.continuous_timeChangeClock S_b S_0
          (continuous_gluedWienerProcess ω)).measurable.aemeasurable (by
          rw [map_withDensity_timeChangeClock_eq h S_b S_0 t ω]
          exact hμ_meas.aestronglyMeasurable)]
      refine integral_congr_ae (.of_forall fun v ↦ ?_)
      change μ (Q (Y (α (C v ω) ω).untopA ω)) = μ (Q (Y v ω))
      rw [(h.strictMono_timeChangeClock S_b S_0 (continuous_gluedWienerProcess ω)).injective
        (h.timeChangeClock_untopA_timeChangeInv S_b S_0 (C v ω) (continuous_gluedWienerProcess ω))]
    have h_wd : ∫ v, μ (Q (Y v ω)) ∂ν =
        ∫ v in Set.Ioc 0 u, μ (Q (Y v ω)) * ((σt (Y v ω)) ^ 2)⁻¹ ∂nnvolume := by
      have hfd_m : Measurable fd := ENNReal.measurable_ofReal.comp
        (((h.measurable_timeChangedVol.comp (continuous_skorokhodUpperReflect S_b S_0
          (continuous_gluedWienerProcess ω)).measurable).pow_const 2).inv)
      dsimp only [ν]; rw [integral_withDensity_eq_integral_toReal_smul hfd_m
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (.of_forall fun v ↦ ?_)
      dsimp only [fd]
      rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg _)), smul_eq_mul, mul_comm]
    rw [← h_wd, ← h_map, timeMeasure_def, ← nnvolume_def]
  have hR_0 : Q (Y 0 ω) = min x₀ b := by
    dsimp only [Q, Y, S_b, S_0]
    rw [skorokhodUpperReflect_zero (h.strictMono_compactScaleFunction.monotone (min_le_right x₀ b))
      (gluedWienerProcess_zero ω), h.compactScaleInv_compactScaleFunction]
  change disc (fun _ _ ↦ (0 : ℝ)) u ω * R t ω - Q (Y 0 ω) =
    hB.localItoIntegral (fun s ω' ↦ disc (fun _ _ ↦ (0 : ℝ)) s ω' *
      deriv Q (leftLimProcess Y s ω') * 1) u ω +
    ∫ s in Iic u, disc (fun _ _ ↦ (0 : ℝ)) s ω * (deriv Q (Y s ω) * (0 : ℝ) +
      (1 / 2) * deriv (deriv Q) (Y s ω) * (1 : ℝ) ^ 2 - (0 : ℝ) * Q (Y s ω)) ∂nnvolume -
    ∫ s in {s ∈ Set.Ioc 0 u | L s ω = Function.leftLim (fun v ↦ L v ω) s},
      disc (fun _ _ ↦ (0 : ℝ)) s ω * deriv Q (Y s ω)
        ∂(stieltjesOfCadlagMono (fun u_1 ↦ L u_1 ω) (hL_mono ω) (hL_cad ω)).measure +
    ∑' s : Set.Ioc (0 : ℝ≥0) u, disc (fun _ _ ↦ (0 : ℝ)) s.1 ω *
      (Q (Y s.1 ω) - Q (leftLimProcess Y s.1 ω)) at h_raw
  rw [h_disc u, one_mul, hlocω u, h_leb, h_st, h_jump, add_zero, hR_0, ← hconω u, ← htcω t]
    at h_raw
  have hmin : min x₀ b = x₀ - max 0 (x₀ - b) := by
    simp only [min_def, max_def]; split_ifs <;> linarith
  have hD_sub : D t ω = max 0 (x₀ - b) + (compactScaleDeriv μ σ b)⁻¹ * L u ω := rfl
  change R t ω = x₀ + hWb.itoIntegral H_σ t ω + ∫ s in Iic t, μ (R s ω) ∂nnvolume - D t ω
  rw [hD_sub]; linarith

end IsCompactPiecewiseSDE

end ReflectedSDERealization

/-! ### Section 3: Lower-Barrier Stopping Time and Finite Expected Hitting Time -/

section ReflectedHittingTime

namespace IsCompactPiecewiseSDE

/-- Lower-barrier hitting time `τ_a = inf {t ≥ 0 : R_t ≤ a}` is an `ℱ^b`-stopping time relative
to `reflectedSDEFiltration`. -/
theorem isStoppingTime_hitting_timeChangedReflectedProcess
    {μ σ : ℝ → ℝ} {K : Finset ℝ} {l r c_σ C_σ B_μ : ℝ}
    (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (x₀ b a : ℝ) : IsStoppingTime
      (reflectedSDEFiltration h gluedWienerFiltration
        isFilteredPreBrownianReal_gluedWienerFiltration.adapted continuous_gluedWienerProcess
        (compactScaleFunction μ σ b) (compactScaleFunction μ σ (min x₀ b)))
      (fun ω ↦ sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) ''
        {t : ℝ≥0 | timeChangedReflectedProcess μ σ x₀ b t ω ≤ a})) := by
  let R := timeChangedReflectedProcess μ σ x₀ b
  let 𝒢 := reflectedSDEFiltration h gluedWienerFiltration
    isFilteredPreBrownianReal_gluedWienerFiltration.adapted continuous_gluedWienerProcess
    (compactScaleFunction μ σ b) (compactScaleFunction μ σ (min x₀ b))
  intro t; let Q_t := {q : ℚ // (q : ℝ) ∈ Set.Icc 0 (t : ℝ)}
  have h_eq : {ω | sInf ((fun s : ℝ≥0 ↦ (s : WithTop ℝ≥0)) '' {s : ℝ≥0 | R s ω ≤ a}) ≤
        (t : WithTop ℝ≥0)} =
      {ω | R t ω ≤ a} ∪ ⋂ n : ℕ, ⋃ q : Q_t, {ω | R ⟨q.1, q.2.1⟩ ω < a + 1 / ((n : ℝ) + 1)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iInter, Set.mem_iUnion]; constructor
    · intro hle
      have h_exists : ∃ s ≤ t, R s ω ≤ a := by
        have h_seq (n : ℕ) : ∃ s : ℝ≥0, s < t + 1 / ((n : ℝ≥0) + 1) ∧ R s ω ≤ a := by
          have hlt : sInf ((fun s : ℝ≥0 ↦ (s : WithTop ℝ≥0)) '' {s : ℝ≥0 | R s ω ≤ a}) <
              ((t + 1 / ((n : ℝ≥0) + 1) : ℝ≥0) : WithTop ℝ≥0) :=
            hle.trans_lt (WithTop.coe_lt_coe.mpr (lt_add_of_pos_right t (by positivity)))
          obtain ⟨_, ⟨s, hs, rfl⟩, hst⟩ := sInf_lt_iff.mp hlt
          exact ⟨s, WithTop.coe_lt_coe.mp hst, hs⟩
        choose s hs_lt hsR using h_seq
        have hs_mem (n : ℕ) : (s n : ℝ) ∈ Set.Icc 0 ((t : ℝ) + 1) :=
          ⟨(s n).coe_nonneg, (NNReal.coe_lt_coe.mpr (hs_lt n)).le.trans (by
            have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
              div_le_self zero_le_one (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
            push_cast; linarith)⟩
        obtain ⟨x, hx, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hs_mem
        have hx_le : x ≤ (t : ℝ) := le_of_tendsto_of_tendsto' hlim (by
            simpa using (tendsto_const_nhds (x := (t : ℝ))).add
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.comp hφ.tendsto_atTop))
          fun n ↦ (NNReal.coe_lt_coe.mpr (hs_lt (φ n))).le.trans_eq (by push_cast; ring)
        let s₀ : ℝ≥0 := ⟨x, hx.1⟩
        refine ⟨s₀, NNReal.coe_le_coe.mp hx_le, ?_⟩
        have h_lim_nn : Tendsto (fun n ↦ s (φ n)) atTop (𝓝 s₀) := NNReal.tendsto_coe.mp hlim
        exact isClosed_Iic.mem_of_tendsto
          ((continuous_timeChangedReflectedProcess h x₀ b ω).continuousAt.tendsto.comp h_lim_nn)
          (.of_forall fun n ↦ hsR (φ n))
      obtain ⟨s, hst, hsR⟩ := h_exists
      rcases eq_or_lt_of_le hst with rfl | hslt
      · exact Or.inl hsR
      · right; intro n
        have hcont := (continuous_timeChangedReflectedProcess h x₀ b ω).continuousAt (x := s)
        obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp hcont (1 / ((n : ℝ) + 1)) (by positivity)
        obtain ⟨q', hq'1, hq'2⟩ := exists_rat_btwn (lt_min (NNReal.coe_lt_coe.mpr hslt)
          (lt_add_of_pos_right (s : ℝ) hδ0))
        have hq'0 : (0 : ℝ) ≤ q' := s.coe_nonneg.trans hq'1.le
        have hq't : (q' : ℝ) ≤ t := hq'2.le.trans (min_le_left _ _)
        let qnn : ℝ≥0 := ⟨(q' : ℝ), hq'0⟩; refine ⟨⟨q', hq'0, hq't⟩, ?_⟩
        have hdist : dist qnn s < δ := by
          rw [NNReal.dist_eq]; change |(q' : ℝ) - s| < δ
          rw [abs_of_nonneg (sub_nonneg.mpr hq'1.le)]; linarith [hq'2.trans_le (min_le_right _ _)]
        linarith [(abs_lt.mp (by simpa only [Real.dist_eq] using hδ hdist)).2]
    · rintro (htR | hrat)
      · exact csInf_le (OrderBot.bddBelow _) ⟨t, htR, rfl⟩
      · have h_seq (n : ℕ) : ∃ q : Q_t, R ⟨q.1, q.2.1⟩ ω < a + 1 / ((n : ℝ) + 1) := hrat n
        choose q hq using h_seq
        have hq_mem (n : ℕ) : ((q n).1 : ℝ) ∈ Set.Icc 0 (t : ℝ) := (q n).2
        obtain ⟨x, hx, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hq_mem
        let s : ℝ≥0 := ⟨x, hx.1⟩; have hs_le : s ≤ t := NNReal.coe_le_coe.mp hx.2
        have h_lim_nn : Tendsto (fun n ↦ (⟨(q (φ n)).1, (q (φ n)).2.1⟩ : ℝ≥0)) atTop (𝓝 s) :=
          NNReal.tendsto_coe.mp hlim
        have hR_lim : Tendsto (fun n ↦ R ⟨(q (φ n)).1, (q (φ n)).2.1⟩ ω) atTop (𝓝 (R s ω)) :=
          (continuous_timeChangedReflectedProcess h x₀ b ω).continuousAt.tendsto.comp h_lim_nn
        have hsR : R s ω ≤ a := le_of_tendsto_of_tendsto' hR_lim (by
          simpa using (tendsto_const_nhds (x := a)).add
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.comp hφ.tendsto_atTop))
          fun n ↦ (hq (φ n)).le
        have hcs : sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t : ℝ≥0 | R t ω ≤ a}) ≤
            (s : WithTop ℝ≥0) := csInf_le (OrderBot.bddBelow _) ⟨s, hsR, rfl⟩
        exact hcs.trans (WithTop.coe_le_coe.mpr hs_le)
  rw [h_eq]
  have hRt_m : Measurable[𝒢 t] (fun ω ↦ R t ω) :=
    (h.stronglyAdapted_timeChangedReflectedProcess x₀ b t).measurable
  refine (hRt_m measurableSet_Iic).union (MeasurableSet.iInter fun n ↦
    MeasurableSet.iUnion fun q ↦ ?_)
  have hRq_m : Measurable[𝒢 t] (fun ω ↦ R ⟨q.1, q.2.1⟩ ω) :=
    ((h.stronglyAdapted_timeChangedReflectedProcess x₀ b ⟨q.1, q.2.1⟩).mono
      (𝒢.mono (NNReal.coe_le_coe.mp q.2.2))).measurable
  exact hRq_m measurableSet_Iio

private lemma continuous_integral_Iic_mu
    {μ : ℝ → ℝ} (hμ_m : Measurable μ) {B_μ : ℝ} (hμ_bd : ∀ x, |μ x| ≤ B_μ) (hB0 : 0 ≤ B_μ)
    {r : ℝ≥0 → ℝ} (hr_c : Continuous r) :
    Continuous (fun t : ℝ≥0 ↦ ∫ s in Iic t, μ (r s) ∂nnvolume) := by
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  rw [Metric.continuousAt_iff]; intro ε hε; let M : ℝ := B_μ + 1; have hM : 0 < M := by linarith
  refine ⟨ε / M, div_pos hε hM, fun {t} ht ↦ ?_⟩
  have hm : Measurable (fun s ↦ μ (r s)) := hμ_m.comp hr_c.measurable
  have hint (w : ℝ≥0) : IntegrableOn (fun s ↦ μ (r s)) (Set.Ioc 0 w) nnvolume :=
    (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top :
      nnvolume (Set.Ioc 0 w) ≠ ⊤) (C := B_μ)).mono' hm.aestronglyMeasurable
      (.of_forall fun _ ↦ hμ_bd _)
  have hdiff (u v : ℝ≥0) (huv : u ≤ v) :
      |∫ s in Iic v, μ (r s) ∂nnvolume - ∫ s in Iic u, μ (r s) ∂nnvolume| ≤
        B_μ * ((v : ℝ) - u) := by
    rw [intIicEq, intIicEq, ← Set.Ioc_union_Ioc_eq_Ioc zero_le huv,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        ((hint v).mono_set (Set.Ioc_subset_Ioc_right huv))
        ((hint v).mono_set (Set.Ioc_subset_Ioc_left zero_le)), add_sub_cancel_left]
    calc |∫ s in Set.Ioc u v, μ (r s) ∂nnvolume|
        ≤ ∫ s in Set.Ioc u v, |μ (r s)| ∂nnvolume := abs_integral_le_integral_abs
      _ ≤ ∫ _ in Set.Ioc u v, B_μ ∂nnvolume := setIntegral_mono_on
          ((hint v).mono_set (Set.Ioc_subset_Ioc_left zero_le)).abs
          (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
          measurableSet_Ioc fun _ _ ↦ hμ_bd _
      _ = B_μ * ((v : ℝ) - u) := by rw [setIntegral_const, smul_eq_mul, measureReal_def,
          nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub huv, mul_comm]
  have hle_dist : |∫ s in Iic t, μ (r s) ∂nnvolume - ∫ s in Iic t₀, μ (r s) ∂nnvolume| ≤
      B_μ * dist t t₀ := by
    rcases le_total t₀ t with hle | hle
    · rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))]
      exact hdiff t₀ t hle
    · rw [abs_sub_comm, dist_comm, NNReal.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))]
      exact hdiff t t₀ hle
  rw [Real.dist_eq]
  calc |∫ s in Iic t, μ (r s) ∂nnvolume - ∫ s in Iic t₀, μ (r s) ∂nnvolume|
      ≤ B_μ * dist t t₀ := hle_dist
    _ ≤ M * dist t t₀ := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ < M * (ε / M) := mul_lt_mul_of_pos_left ht hM
    _ = ε := mul_div_cancel₀ _ hM.ne'

private lemma ae_stieltjes_eq_zero_of_flat_of_b
    {μ σ : ℝ → ℝ} {K : Finset ℝ} {l r c_σ C_σ B_μ : ℝ}
    (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (x₀ b : ℝ) (u : ℝ≥0)
    (ω : ℕ → C(unitInterval, ℝ)) {d : ℝ≥0 → ℝ} (hd_mono : Monotone d) (hd_cad : IsCadlag d)
    (hd_cont : Continuous d) (hd_eq : ∀ {v w : ℝ≥0}, v ≤ w →
      (∀ s ∈ Set.Ioo v w, timeChangedReflectedProcess μ σ x₀ b s ω < b) → d w = d v)
    {hfn : ℝ → ℝ} (hfn_b : hfn b = 0) :
    ∫ s in Set.Ioc 0 u, hfn (timeChangedReflectedProcess μ σ x₀ b s ω)
        ∂(stieltjesOfCadlagMono d hd_mono hd_cad).measure = 0 := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ u) with rfl | hu0
  · rw [Set.Ioc_self, Measure.restrict_empty, integral_zero_measure]
  let R := timeChangedReflectedProcess μ σ x₀ b
  let μD := (stieltjesOfCadlagMono d hd_mono hd_cad).measure
  have hμD_null : μD {s ∈ Set.Ioc 0 u | R s ω < b} = 0 := stieltjes_measure_lt_eq_zero hd_mono
    hd_cad hd_cont (continuous_timeChangedReflectedProcess h x₀ b ω) u hu0 hd_eq
  have hae : ∀ᵐ s ∂(μD.restrict (Set.Ioc 0 u)), hfn (R s ω) = 0 := by
    have hs_ms : MeasurableSet {s ∈ Set.Ioc 0 u | R s ω < b} :=
      measurableSet_Ioc.inter (measurableSet_lt
        (continuous_timeChangedReflectedProcess h x₀ b ω).measurable measurable_const)
    have hnot : ∀ᵐ s ∂(μD.restrict (Set.Ioc 0 u)), s ∉ {s ∈ Set.Ioc 0 u | R s ω < b} :=
      ae_iff.mpr (by
        simp only [not_not]
        change (μD.restrict (Set.Ioc 0 u)) {s ∈ Set.Ioc 0 u | R s ω < b} = 0
        rw [Measure.restrict_apply hs_ms]; exact measure_mono_null Set.inter_subset_left hμD_null)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hnot] with s hs hns
    dsimp only [R]; rw [le_antisymm (timeChangedReflectedProcess_le h x₀ b s ω)
      (not_lt.mp fun hlt ↦ hns ⟨hs, hlt⟩), hfn_b]
  change ∫ s in Set.Ioc 0 u, hfn (R s ω) ∂μD = 0
  rw [setIntegral_congr_ae (μ := μD) measurableSet_Ioc
    ((ae_restrict_iff' measurableSet_Ioc).mp hae), integral_zero _ _]

private lemma measurable_withTop_toReal :
    Measurable (WithTop.recTopCoe (0 : ℝ) (fun t : ℝ≥0 ↦ (t : ℝ))) :=
  measurable_of_Iic fun (r : ℝ) ↦ by
    by_cases hr : 0 ≤ r
    · convert (measurableSet_singleton (⊤ : WithTop ℝ≥0)).union
        (measurableSet_Iic (a := (r.toNNReal : WithTop ℝ≥0)))
      ext z; cases z with
      | top => simp [WithTop.recTopCoe_top, hr]
      | coe t =>
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff,
          WithTop.coe_ne_top, false_or, WithTop.coe_le_coe]
        change WithTop.recTopCoe (0 : ℝ) (fun t : ℝ≥0 ↦ (t : ℝ)) (t : WithTop ℝ≥0) ≤ r ↔
          t ≤ r.toNNReal
        rw [WithTop.recTopCoe_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal r hr]
    · convert MeasurableSet.empty
      ext z; cases z with
      | top => simp [WithTop.recTopCoe_top, hr]
      | coe t =>
        change (t : ℝ) ≤ r ↔ False
        exact iff_of_false (not_le_of_gt (lt_of_lt_of_le (not_le.mp hr) (NNReal.coe_nonneg t))) id

private lemma measurable_withTop_toENNReal :
    Measurable (WithTop.recTopCoe (⊤ : ℝ≥0∞) (fun u : ℝ≥0 ↦ (u : ℝ≥0∞))) :=
  measurable_of_Iic fun a ↦ by
    cases a with
    | top => simp
    | coe u =>
      convert measurableSet_Iic (a := (u : WithTop ℝ≥0)); ext z
      cases z with
      | top =>
        change (⊤ : ℝ≥0∞) ≤ (u : ℝ≥0∞) ↔ (⊤ : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0)
        exact iff_of_false (not_le_of_gt ENNReal.coe_lt_top) (not_le_of_gt (WithTop.coe_lt_top u))
      | coe _ =>
        change (_ : ℝ≥0∞) ≤ _ ↔ (_ : WithTop ℝ≥0) ≤ _
        exact ENNReal.coe_le_coe.trans WithTop.coe_le_coe.symm

/-- **Finite expected lower-barrier hitting time**: for any `a < b`, the reflected piecewise-
continuous diffusion `timeChangedReflectedProcess μ σ x₀ b` reaches `(-∞, a]` in finite expected
time bounded explicitly by `(c_σ² / (2 (B_μ + 1))) * exp ((2 (B_μ + 1) / c_σ²) * (b - a))`. -/
theorem lintegral_hittingTime_timeChangedReflectedProcess_le
    {μ σ : ℝ → ℝ} {K : Finset ℝ} {l r c_σ C_σ B_μ : ℝ}
    (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (x₀ b a : ℝ) (hab : a < b) :
    ∫⁻ ω, sInf ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) ''
        {t : ℝ≥0 | timeChangedReflectedProcess μ σ x₀ b t ω ≤ a}) ∂stdWienerInfinitePi ≤
      ENNReal.ofReal ((c_σ ^ 2 / (2 * (B_μ + 1))) *
        Real.exp ((2 * (B_μ + 1) / c_σ ^ 2) * (b - a))) := by
  let R := timeChangedReflectedProcess μ σ x₀ b; let D := timeChangedReflectedRegulator μ σ x₀ b
  let S_b := compactScaleFunction μ σ b; let S_0 := compactScaleFunction μ σ (min x₀ b)
  let L := skorokhodUpperRegulator gluedWienerProcess S_b S_0
  let α := timeChangeInv gluedWienerProcess μ σ S_b S_0
  let 𝒢 := reflectedSDEFiltration h gluedWienerFiltration
    isFilteredPreBrownianReal_gluedWienerFiltration.adapted continuous_gluedWienerProcess S_b S_0
  let Wb := timeChangedBrownian isFilteredPreBrownianReal_gluedWienerFiltration μ σ S_b S_0
  let hWb := isFilteredPreBrownianReal_timeChanged_glued h S_b S_0; let P := stdWienerInfinitePi
  let τ_enn (ω : ℕ → C(unitInterval, ℝ)) : ℝ≥0∞ :=
    sInf ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) '' {t : ℝ≥0 | R t ω ≤ a})
  by_cases hx0 : min x₀ b ≤ a
  · have h0 (ω : ℕ → C(unitInterval, ℝ)) : τ_enn ω = 0 := le_antisymm (csInf_le
      (OrderBot.bddBelow _) ⟨0, (timeChangedReflectedProcess_zero h x₀ b ω).le.trans hx0, rfl⟩)
      bot_le
    change ∫⁻ ω, τ_enn ω ∂P ≤ _; simp only [h0, lintegral_zero]; exact zero_le
  push Not at hx0
  let τ (ω : ℕ → C(unitInterval, ℝ)) : WithTop ℝ≥0 :=
    sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t : ℝ≥0 | R t ω ≤ a})
  have hτ_st : IsStoppingTime 𝒢 τ := h.isStoppingTime_hitting_timeChangedReflectedProcess x₀ b a
  have hm_τ (n : ℕ) : Measurable (fun ω ↦ min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)) :=
    (hτ_st.measurable_iSup.mono (iSup_le fun t ↦ 𝒢.le t) le_rfl).min measurable_const
  have h_iff (ω : ℕ → C(unitInterval, ℝ)) (t : ℝ≥0) :
      τ ω ≤ (t : WithTop ℝ≥0) ↔ τ_enn ω ≤ (t : ℝ≥0∞) := by
    constructor
    · intro hle; refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      obtain ⟨_, ⟨s, hs, rfl⟩, hst⟩ := sInf_lt_iff.mp (hle.trans_lt
        (WithTop.coe_lt_coe.mpr (lt_add_of_pos_right t hε)))
      have hcs : sInf ((fun u : ℝ≥0 ↦ (u : ℝ≥0∞)) '' {u : ℝ≥0 | R u ω ≤ a}) ≤ (s : ℝ≥0∞) :=
        csInf_le (OrderBot.bddBelow _) ⟨s, hs, rfl⟩
      exact hcs.trans (ENNReal.coe_le_coe.mpr (WithTop.coe_lt_coe.mp hst).le)
    · intro hle; refine le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_; cases z with
      | top => exact le_top
      | coe u =>
        obtain ⟨_, ⟨s, hs, rfl⟩, hsu⟩ := sInf_lt_iff.mp (hle.trans_lt
          (ENNReal.coe_lt_coe.mpr (WithTop.coe_lt_coe.mp hz)))
        have hcs : sInf ((fun v : ℝ≥0 ↦ (v : WithTop ℝ≥0)) '' {v : ℝ≥0 | R v ω ≤ a}) ≤
            (s : WithTop ℝ≥0) := csInf_le (OrderBot.bddBelow _) ⟨s, hs, rfl⟩
        exact hcs.trans (WithTop.coe_le_coe.mpr (ENNReal.coe_lt_coe.mp hsu).le)
  have h_min_eq (n : ℕ) (ω : ℕ → C(unitInterval, ℝ)) :
      ((min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA : ℝ≥0∞) = min (τ_enn ω) (n : ℝ≥0∞) := by
    let toENN : WithTop ℝ≥0 → ℝ≥0∞ := WithTop.recTopCoe ⊤ (fun u : ℝ≥0 ↦ (u : ℝ≥0∞))
    have hto : toENN (τ ω) = τ_enn ω := by
      cases hτw : τ ω with
      | top =>
        change (⊤ : ℝ≥0∞) = τ_enn ω; symm; rw [eq_top_iff]; refine le_of_not_gt fun hlt ↦ ?_
        obtain ⟨n0, hn0⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
        exact not_le_of_gt (WithTop.coe_lt_top n0) (hτw ▸ (h_iff ω n0).mpr hn0.1.le)
      | coe u =>
        change (u : ℝ≥0∞) = τ_enn ω; refine le_antisymm ?_ ((h_iff ω u).mp hτw.le)
        refine le_of_not_gt fun hlt ↦ ?_
        obtain ⟨v, hv1, hv2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
        exact not_le_of_gt (WithTop.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hv2))
          (hτw ▸ (h_iff ω v).mpr hv1.le)
    have hmono : Monotone toENN := fun z₁ z₂ hz ↦ by
      cases z₁ with
      | top => rw [top_le_iff.mp hz]
      | coe u₁ =>
        cases z₂ with
        | top => exact le_top
        | coe u₂ => exact ENNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp hz)
    have h_coe : toENN (min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)) =
        ((min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA : ℝ≥0∞) := by
      have hne : min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0) ≠ ⊤ :=
        (lt_of_le_of_lt (min_le_right _ _) (WithTop.coe_lt_top _)).ne
      generalize min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0) = z at hne ⊢
      cases z with
      | top => exact (hne rfl).elim
      | coe u => change (u : ℝ≥0∞) = ((u : WithTop ℝ≥0).untopA : ℝ≥0∞); rw [untopA_coe_nnreal]
    have h_n_eq : toENN ((n : ℝ≥0) : WithTop ℝ≥0) = (n : ℝ≥0∞) := ENNReal.coe_natCast n
    rw [← h_coe, hmono.map_min, hto, h_n_eq]
  let β := B_μ + 1; let α_lyap := 2 * β / c_σ ^ 2
  let bound : ℝ := (c_σ ^ 2 / (2 * (B_μ + 1))) * Real.exp ((2 * (B_μ + 1) / c_σ ^ 2) * (b - a))
  have hβ : 0 < β := by dsimp [β]; linarith [h.B_μ_nonneg]
  have hα_pos : 0 < α_lyap := div_pos (mul_pos two_pos hβ) (sq_pos_of_pos h.hc_σ)
  let g (x : ℝ) : ℝ :=
    (Real.exp (α_lyap * (b - a)) - Real.exp (α_lyap * (b - x))) / α_lyap - (x - a)
  have hg_c2 : ContDiff ℝ 2 g := ((contDiff_const.sub (Real.contDiff_exp.comp
    (contDiff_const.mul (contDiff_const.sub contDiff_id)))).div_const _).sub
    (contDiff_id.sub contDiff_const)
  have hg_d1 (x : ℝ) : HasDerivAt g (Real.exp (α_lyap * (b - x)) - 1) x := by
    have h1 : HasDerivAt (fun y ↦ Real.exp (α_lyap * (b - y)))
        (Real.exp (α_lyap * (b - x)) * (-α_lyap)) x :=
      ((hasDerivAt_id' x).const_sub b |>.const_mul α_lyap |>.exp).congr_deriv (by ring)
    exact ((((hasDerivAt_const x _).sub h1).div_const _).sub
      ((hasDerivAt_id' x).sub_const a)).congr_deriv (by field_simp [hα_pos.ne']; ring)
  have hg_deriv : deriv g = fun x ↦ Real.exp (α_lyap * (b - x)) - 1 :=
    funext fun x ↦ (hg_d1 x).deriv
  have hg_d2 (x : ℝ) : HasDerivAt (deriv g) (-α_lyap * Real.exp (α_lyap * (b - x))) x := by
    rw [hg_deriv]
    exact (((hasDerivAt_id' x).const_sub b |>.const_mul α_lyap |>.exp).sub_const 1).congr_deriv
      (by ring)
  have hg_mono : MonotoneOn g (Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    hg_c2.continuous.continuousOn (fun z _ ↦ (hg_d1 z).differentiableAt.differentiableWithinAt)
    fun z hz ↦ by
      rw [(hg_d1 z).deriv, sub_nonneg, Real.one_le_exp_iff]
      exact mul_nonneg hα_pos.le (sub_nonneg.mpr (interior_subset hz).2)
  have hg_ge0 {x : ℝ} (hax : a ≤ x) (hxb : x ≤ b) : 0 ≤ g x := by
    have hga : g a = 0 := by simp [g]
    rw [← hga]; exact hg_mono ⟨le_rfl, hab.le⟩ ⟨hax, hxb⟩ hax
  have hg_le_bd {x : ℝ} (hax : a ≤ x) (hxb : x ≤ b) : g x ≤ bound :=
    (hg_mono ⟨hax, hxb⟩ ⟨hab.le, le_rfl⟩ hxb).trans <| by
      calc g b = Real.exp (α_lyap * (b - a)) / α_lyap - (1 / α_lyap + (b - a)) := by
            dsimp [g]; rw [sub_self, mul_zero, Real.exp_zero]; ring
        _ ≤ Real.exp (α_lyap * (b - a)) / α_lyap := sub_le_self _ (by positivity)
        _ = bound := by dsimp [bound, α_lyap, β]; field_simp [h.hc_σ.ne', hβ.ne']
  let f : ℝ → ℝ := affineExtendLeft g a
  have hf1 : ContDiff ℝ 1 f := contDiff_one_affineExtendLeft (hg_c2.of_le one_le_two).contDiffOn
  have hf2 : ∀ x ∉ (({a} : Finset ℝ) : Set ℝ), ContDiffAt ℝ 2 f x := fun x hx ↦ by
    rcases lt_or_gt_of_ne (Finset.notMem_singleton.mp (by simpa using hx)) with hlt | hgt
    · exact contDiffAt_two_affineExtendLeft_of_lt hlt
    · exact contDiffAt_two_affineExtendLeft_of_gt hgt hg_c2.contDiffAt
  have hf2_bdd : ∀ M : ℝ, ∃ B : ℝ, ∀ x ∈ Icc (-M) M, x ∉ (({a} : Finset ℝ) : Set ℝ) →
      |deriv (deriv f) x| ≤ B := fun M ↦ ⟨α_lyap * Real.exp (α_lyap * (|b| + max M 0)),
    fun x hxM hxK ↦ by
      rcases lt_or_gt_of_ne (Finset.notMem_singleton.mp (by simpa using hxK)) with hlt | hgt
      · rw [deriv_deriv_affineExtendLeft_of_lt g hlt, abs_zero]; positivity
      · rw [deriv_deriv_affineExtendLeft_of_gt g hgt, (hg_d2 x).deriv, abs_mul, abs_neg,
          abs_of_pos hα_pos, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_
          hα_pos.le)) hα_pos.le
        have hx_abs : |x| ≤ max M 0 := le_trans (abs_le.mpr ⟨by linarith [hxM.1],
          by linarith [hxM.2]⟩) (le_max_left _ _)
        linarith [le_abs_self b, neg_le_abs x]⟩
  have hdf_le {x : ℝ} (hx : x ≤ b) : 0 ≤ deriv f x ∧ deriv f x ≤ Real.exp (α_lyap * (b - a)) := by
    have hda : derivWithin g (Ici a) a = Real.exp (α_lyap * (b - a)) - 1 := by
      rw [(hg_d1 a).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici a a le_rfl)]
    have h_bd_a : 0 ≤ Real.exp (α_lyap * (b - a)) - 1 ∧
        Real.exp (α_lyap * (b - a)) - 1 ≤ Real.exp (α_lyap * (b - a)) :=
      ⟨sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hα_pos.le (sub_nonneg.mpr hab.le))),
        sub_le_self _ zero_le_one⟩
    rcases lt_trichotomy x a with hlt | rfl | hgt
    · rwa [deriv_affineExtendLeft_of_lt g hlt, hda]
    · rwa [deriv_affineExtendLeft_of_ge (hg_c2.of_le one_le_two).contDiffOn le_rfl, hda]
    · rw [deriv_affineExtendLeft_of_gt g hgt, (hg_d1 x).deriv]
      exact ⟨sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hα_pos.le (sub_nonneg.mpr hx))),
        (sub_le_self _ zero_le_one).trans (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (sub_le_sub_left hgt.le b) hα_pos.le))⟩
  have hdf_b : deriv f b = 0 := by
    rw [deriv_affineExtendLeft_of_gt g hab, (hg_d1 b).deriv, sub_self, mul_zero,
      Real.exp_zero, sub_self]
  let H_σ (s : ℝ≥0) ω : ℝ := σ (R s ω)
  have hH_σ_bi : BrownianIntegrable 𝒢 P H_σ := by
    have hp : IsStronglyPredictable 𝒢 H_σ := by
      let : MeasurableSpace (ℝ≥0 × (ℕ → C(unitInterval, ℝ))) := 𝒢.predictable
      exact (h.measurable_σ.comp ((h.stronglyAdapted_timeChangedReflectedProcess x₀ b
        ).isStronglyPredictable_of_continuous
        (continuous_timeChangedReflectedProcess h x₀ b)).measurable).stronglyMeasurable
    exact ⟨hp, fun _ ↦ (memLp_const C_σ).mono (hp.mono 𝒢.predictable_le_prod).aestronglyMeasurable
      (.of_forall fun p ↦ by
        rw [Function.uncurry_apply_pair, Real.norm_of_nonneg (h.σ_pos _).le,
          Real.norm_of_nonneg h.C_σ_pos.le]
        exact (h.hσ_bdd _).2)⟩
  let H_M (s : ℝ≥0) ω : ℝ := disc (fun _ _ ↦ (0 : ℝ)) s ω * deriv f (R s ω) * H_σ s ω
  have hRf_pred : IsStronglyPredictable 𝒢 (fun s ω ↦ deriv f (R s ω)) := by
    let : MeasurableSpace (ℝ≥0 × (ℕ → C(unitInterval, ℝ))) := 𝒢.predictable
    exact ((hf1.continuous_deriv le_rfl).measurable.comp
      ((h.stronglyAdapted_timeChangedReflectedProcess x₀ b).isStronglyPredictable_of_continuous
        (continuous_timeChangedReflectedProcess h x₀ b)).measurable).stronglyMeasurable
  have hHM_pred : IsStronglyPredictable 𝒢 H_M :=
    ((isStronglyPredictable_disc (fun _ ↦ stronglyMeasurable_const)).mul hRf_pred).mul
      hH_σ_bi.isStronglyPredictable
  have hHM_bi : BrownianIntegrable 𝒢 P H_M := by
    refine ⟨hHM_pred, fun _ ↦ ?_⟩
    refine (memLp_const (Real.exp (α_lyap * (b - a)) * C_σ)).mono
      (hHM_pred.mono 𝒢.predictable_le_prod).aestronglyMeasurable (.of_forall fun ⟨s, ω⟩ ↦ ?_)
    have hdf_s := hdf_le (timeChangedReflectedProcess_le h x₀ b s ω)
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs,
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le h.C_σ_pos.le)]
    dsimp only [H_M, H_σ]
    have h_disc0 : disc (fun _ _ ↦ (0 : ℝ)) s ω = 1 := by simp [disc_apply]
    rw [h_disc0, one_mul, abs_mul, abs_of_nonneg hdf_s.1, abs_of_nonneg (h.σ_pos _).le]
    exact mul_le_mul hdf_s.2 (h.hσ_bdd _).2 (h.σ_pos _).le (Real.exp_pos _).le
  let M_proc := hWb.itoIntegral H_M
  have hcWb := ae_continuous_timeChangedBrownian h isFilteredPreBrownianReal_gluedWienerFiltration
    continuous_gluedWienerProcess S_b S_0
  have hM_mart : Martingale M_proc 𝒢 P := hWb.martingale_itoIntegral hcWb hHM_bi
  have hM_cont := hWb.ae_continuous_itoIntegral hcWb hHM_bi
  have hM_0 := hWb.itoIntegral_zero_ae_eq hcWb hHM_bi
  have hM_loc := hWb.localItoIntegral_eq_itoIntegral_indist hcWb hHM_bi
  have hR_cad (ω : ℕ → C(unitInterval, ℝ)) : IsCadlag (fun t ↦ R t ω) :=
    (continuous_timeChangedReflectedProcess h x₀ b ω).isCadlag
  have hM_loc_ll : hWb.localItoIntegral
      (fun s ω' ↦ disc (fun _ _ ↦ (0 : ℝ)) s ω' * deriv f (leftLimProcess R s ω') * H_σ s ω') ≡ᵐ[P]
      M_proc := by
    have h_lbi := locallyBrownianIntegrable_disc_mul_leftLim_comp hf1
      (fun _ ↦ stronglyMeasurable_const)
      (.of_forall fun _ _ ↦ by simp only [IntegrableOn, nnvIic]; exact integrableOn_zero)
      (h.stronglyAdapted_timeChangedReflectedProcess x₀ b) hR_cad hH_σ_bi.locallyBrownianIntegrable
    refine (hWb.localItoIntegral_congr_indist hcWb h_lbi hHM_bi.isStronglyPredictable
      fun T ↦ .of_forall fun ω ↦ (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_).trans
      hM_loc
    have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs.1⟩
    rw [leftLimProcess_apply, leftLim_eq_of_tendsto
      ((continuous_timeChangedReflectedProcess h x₀ b ω).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)]
  let D' (t : ℝ≥0) ω : ℝ := (compactScaleDeriv μ σ b)⁻¹ * L (α t ω).untopA ω
  let X (t : ℝ≥0) ω : ℝ :=
    min x₀ b + hWb.itoIntegral H_σ t ω + ∫ s in Iic t, μ (R s ω) ∂nnvolume
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := by
    filter_upwards [hWb.ae_continuous_itoIntegral hcWb hH_σ_bi] with ω hito
    exact (continuous_const.add hito).add (continuous_integral_Iic_mu h.measurable_μ h.hμ_bdd
      h.B_μ_nonneg (continuous_timeChangedReflectedProcess h x₀ b ω))
  have hD'_mono (ω : ℕ → C(unitInterval, ℝ)) : Monotone (fun t ↦ D' t ω) := fun _ _ hst ↦
    mul_le_mul_of_nonneg_left
      (monotone_skorokhodUpperRegulator _ _ (continuous_gluedWienerProcess ω)
        (untopA_timeChangeInv_mono μ σ h _ _ ω hst))
      (inv_nonneg.mpr (compactScaleDeriv_pos μ σ b).le)
  have hD'_cont (ω : ℕ → C(unitInterval, ℝ)) : Continuous (fun t ↦ D' t ω) :=
    continuous_const.mul ((continuous_skorokhodUpperRegulator _ _
        (continuous_gluedWienerProcess ω)).comp
      (h.continuous_untopA_timeChangeInv _ _ (continuous_gluedWienerProcess ω)))
  have hD'_cad (ω : ℕ → C(unitInterval, ℝ)) : IsCadlag (fun t ↦ D' t ω) := (hD'_cont ω).isCadlag
  have hmin : min x₀ b = x₀ - max 0 (x₀ - b) := by
    simp only [min_def, max_def]; split_ifs <;> linarith
  have hb_int (n : ℕ) (ω : ℕ → C(unitInterval, ℝ)) :
      IntegrableOn (fun s ↦ μ (R s ω)) (Iic (n : ℝ≥0)) nnvolume := by
    rw [IntegrableOn, nnvIic]
    exact (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top :
      nnvolume (Set.Ioc 0 (n : ℝ≥0)) ≠ ⊤) (C := B_μ)).mono'
      (h.measurable_μ.comp (continuous_timeChangedReflectedProcess h x₀ b ω).measurable
        ).aestronglyMeasurable (.of_forall fun _ ↦ h.hμ_bdd _)
  have h_n (n : ℕ) : ∫⁻ ω, min (τ_enn ω) (n : ℝ≥0∞) ∂P ≤ ENNReal.ofReal bound := by
    let Z ω := sSup ((fun t ↦ |M_proc t ω|) '' Set.Icc 0 (n : ℝ≥0))
    have hZ_int : Integrable Z P :=
      (hWb.memLp_sSup_abs_itoIntegral hcWb hHM_bi n).integrable one_le_two
    have hZ_dom : ∀ᵐ ω ∂P, ∀ t ≤ (n : ℝ≥0), |M_proc t ω| ≤ Z ω :=
      hM_cont.mono fun ω hcω t ht ↦ le_csSup (isCompact_Icc.image hcω.abs).bddAbove
        ⟨t, ⟨zero_le, ht⟩, rfl⟩
    have hopt := MeasureTheory.Martingale.setIntegral_stoppedValue_min_eq_of_le_continuous_ae
      hM_mart hM_cont (isStoppingTime_const 𝒢 (0 : ℝ≥0)) hτ_st (fun _ ↦ bot_le) n hZ_int hZ_dom
      MeasurableSet.univ
    rw [Measure.restrict_univ] at hopt
    have hM0_int : ∫ ω, stoppedValue M_proc (fun _ ↦ min ((0 : ℝ≥0) : WithTop ℝ≥0)
        ((n : ℝ≥0) : WithTop ℝ≥0)) ω ∂P = 0 :=
      (integral_congr_ae (hM_0.mono fun ω h0 ↦ by simpa [stoppedValue, M_proc] using h0)).trans
        (integral_zero _ _)
    rw [hM0_int] at hopt
    have h_ito := hWb.discounted_ito_formula_piecewise_contDiff_sub_monotoneCadlag hcWb hf1
      {a} hf2 hf2_bdd (r := fun _ _ ↦ (0 : ℝ)) (b := fun s ω ↦ μ (R s ω)) (T := (n : ℝ≥0))
      hX_cont hD'_mono hD'_cad (h.stronglyAdapted_timeChangedReflectedProcess x₀ b) hR_cad
      (fun _ ↦ stronglyMeasurable_const)
      (.of_forall fun _ _ ↦ by
        simp only [IntegrableOn, nnvIic]; exact integrableOn_zero)
      hH_σ_bi.locallyBrownianIntegrable (.of_forall fun ω ↦ hb_int n ω)
      (by
        filter_upwards [h.ae_timeChangedReflectedProcess_sde x₀ b] with ω hsde t _
        have h1 := hsde t; change R t ω = x₀ + hWb.itoIntegral H_σ t ω +
          ∫ s in Iic t, μ (R s ω) ∂nnvolume - D t ω at h1
        have hD_eq : D t ω = max 0 (x₀ - b) + D' t ω := rfl; dsimp only [X]; linarith)
      (by
        filter_upwards [hWb.itoIntegral_zero_ae_eq hcWb hH_σ_bi,
          hWb.localItoIntegral_eq_itoIntegral_indist hcWb hH_σ_bi] with ω h0 hloc t _
        have h0' : hWb.itoIntegral H_σ 0 ω = 0 := h0
        have hint0 : ∫ s in Iic (0 : ℝ≥0), μ (R s ω) ∂nnvolume = 0 := by
          rw [intIicEq, Set.Ioc_self, Measure.restrict_empty, integral_zero_measure]
        dsimp only [X]; rw [h0', add_zero, hint0, add_zero, hloc t])
    have h_ae_ineq : ∀ᵐ ω ∂P, ((min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA : ℝ) ≤
        stoppedValue M_proc (fun ω' ↦ min (τ ω') ((n : ℝ≥0) : WithTop ℝ≥0)) ω + bound := by
      filter_upwards [h_ito, hM_loc_ll] with ω hitoω hlocω
      let t_ω : ℝ≥0 := (min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA
      have ht_coe : (t_ω : WithTop ℝ≥0) = min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0) := by
        have hne : min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0) ≠ ⊤ :=
          (lt_of_le_of_lt (min_le_right _ _) (WithTop.coe_lt_top _)).ne
        dsimp only [t_ω]; generalize min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0) = z at hne ⊢
        cases z with | top => exact (hne rfl).elim | coe u => rw [untopA_coe_nnreal]
      have ht_le_n : t_ω ≤ (n : ℝ≥0) := (WithTop.untopA_le_iff
        (lt_of_le_of_lt (min_le_right _ _) (WithTop.coe_lt_top _)).ne).mpr (min_le_right _ _)
      have ht_le_τ : (t_ω : WithTop ℝ≥0) ≤ τ ω := ht_coe ▸ min_le_left _ _
      have hraw := hitoω t_ω ht_le_n
      have h_disc (s : ℝ≥0) : disc (fun _ _ ↦ (0 : ℝ)) s ω = 1 := by simp [disc_apply]
      have h_jump : ∑' s : Set.Ioc (0 : ℝ≥0) t_ω, disc (fun _ _ ↦ (0 : ℝ)) s.1 ω *
          (f (R s.1 ω) - f (leftLimProcess R s.1 ω)) = 0 := by
        rw [show (fun s : Set.Ioc (0 : ℝ≥0) t_ω ↦ disc (fun _ _ ↦ (0 : ℝ)) s.1 ω *
            (f (R s.1 ω) - f (leftLimProcess R s.1 ω))) = fun _ ↦ 0 from funext fun s ↦ by
          have : (𝓝[<] s.1).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, s.2.1⟩
          have hll : leftLimProcess R s.1 ω = R s.1 ω := by
            rw [leftLimProcess_apply]
            exact leftLim_eq_of_tendsto ((continuous_timeChangedReflectedProcess h x₀ b ω
              ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          rw [hll, sub_self, mul_zero], tsum_zero]
      have h_st_set : {s ∈ Set.Ioc 0 t_ω | D' s ω = Function.leftLim (fun u ↦ D' u ω) s} =
          Set.Ioc 0 t_ω := by
        ext s; refine ⟨And.left, fun hs ↦ ⟨hs, ?_⟩⟩
        have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs.1⟩
        exact (leftLim_eq_of_tendsto ((hD'_cont ω).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds)).symm
      have h_st : ∫ s in {s ∈ Set.Ioc 0 t_ω | D' s ω = Function.leftLim (fun u ↦ D' u ω) s},
          disc (fun _ _ ↦ (0 : ℝ)) s ω * deriv f (R s ω)
            ∂(stieltjesOfCadlagMono _ (hD'_mono ω) (hD'_cad ω)).measure = 0 := by
        rw [h_st_set]
        have h_st' := ae_stieltjes_eq_zero_of_flat_of_b h x₀ b t_ω ω (hD'_mono ω) (hD'_cad ω)
          (hD'_cont ω) (fun {v w} hvw hlt ↦ by
            have hD := h.timeChangedReflectedRegulator_eq_of_lt_Ioo x₀ b hvw ω hlt
            change max 0 (x₀ - b) + D' w ω = max 0 (x₀ - b) + D' v ω at hD; linarith) hdf_b
        refine (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_).trans h_st'
        rw [h_disc s, one_mul]
      have h_ge_a (s : ℝ≥0) (hs : (s : WithTop ℝ≥0) ≤ τ ω) : a ≤ R s ω := by
        by_contra! hlt
        have h0_gt : a < R 0 ω := by dsimp only [R]; rwa [timeChangedReflectedProcess_zero h]
        have hs0 : 0 < s := pos_iff_ne_zero.mpr fun h0 ↦ (h0 ▸ hlt).not_ge h0_gt.le
        have h_ivt := intermediate_value_Ioo' (a := (0 : ℝ≥0)) (b := s) hs0.le
          (continuous_timeChangedReflectedProcess h x₀ b ω).continuousOn
        obtain ⟨u, hu, hua⟩ := h_ivt ⟨hlt, h0_gt⟩
        have hcs : sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t : ℝ≥0 | R t ω ≤ a}) ≤
            (u : WithTop ℝ≥0) := csInf_le (OrderBot.bddBelow _) ⟨u, hua.le, rfl⟩
        exact (WithTop.coe_lt_coe.mpr hu.2).not_ge (hs.trans hcs)
      have h_gen {s : ℝ≥0} (hs : s < t_ω) :
          deriv f (R s ω) * μ (R s ω) + (1 / 2) * deriv (deriv f) (R s ω) * (σ (R s ω)) ^ 2 ≤
            -1 := by
        have hsa : a < R s ω := not_le.mp fun hle ↦
          (WithTop.coe_lt_coe.mpr hs).trans_le ht_le_τ |>.not_ge
            (csInf_le (OrderBot.bddBelow _) ⟨s, hle, rfl⟩)
        have hsb : R s ω ≤ b := timeChangedReflectedProcess_le h x₀ b s ω
        rw [deriv_affineExtendLeft_of_gt g hsa, deriv_deriv_affineExtendLeft_of_gt g hsa,
          (hg_d1 _).deriv, (hg_d2 _).deriv]
        have hexp1 : 1 ≤ Real.exp (α_lyap * (b - R s ω)) :=
          Real.one_le_exp (mul_nonneg hα_pos.le (sub_nonneg.mpr hsb))
        have h1 : (Real.exp (α_lyap * (b - R s ω)) - 1) * μ (R s ω) ≤
            B_μ * (Real.exp (α_lyap * (b - R s ω)) - 1) := by
          rw [mul_comm B_μ]
          exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (h.hμ_bdd _))
            (sub_nonneg.mpr hexp1)
        have h2 : (1 / 2 : ℝ) * (-α_lyap * Real.exp (α_lyap * (b - R s ω))) * (σ (R s ω)) ^ 2 ≤
            -β * Real.exp (α_lyap * (b - R s ω)) := by
          have hσ2 : c_σ ^ 2 ≤ (σ (R s ω)) ^ 2 := pow_le_pow_left₀ h.hc_σ.le (h.hσ_bdd _).1 2
          have hmul := mul_le_mul_of_nonneg_left hσ2 (by positivity :
            0 ≤ (1 / 2 : ℝ) * α_lyap * Real.exp (α_lyap * (b - R s ω)))
          have heq1 : (1 / 2 : ℝ) * α_lyap * Real.exp (α_lyap * (b - R s ω)) * c_σ ^ 2 =
              β * Real.exp (α_lyap * (b - R s ω)) := by dsimp [α_lyap]; field_simp [h.hc_σ.ne']
          linarith
        dsimp [β] at h2; linarith [h.B_μ_nonneg]
      have h_ae_lt : ∀ᵐ s ∂(nnvolume.restrict (Iic t_ω)), s < t_ω := by
        have h0 : nnvolume.restrict (Iic t_ω) {t_ω} = 0 := by
          rw [Measure.restrict_apply (measurableSet_singleton _)]
          refine measure_mono_null Set.inter_subset_left ?_
          rw [nnvolume_def, NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply,
            Set.image_singleton, Real.volume_singleton]
        filter_upwards [ae_restrict_mem measurableSet_Iic, compl_mem_ae_iff.mpr h0] with s hs hne
        exact lt_of_le_of_ne hs (by simpa using hne)
      let g_bd (s : ℝ≥0) : ℝ :=
        deriv g (R s ω) * μ (R s ω) + (1 / 2) * deriv (deriv g) (R s ω) * (σ (R s ω)) ^ 2
      have hdg2_cont : Continuous (deriv (deriv g)) := by
        rw [show deriv (deriv g) = fun x ↦ -α_lyap * Real.exp (α_lyap * (b - x)) from
          funext fun x ↦ (hg_d2 x).deriv]
        fun_prop
      have hg_bd_int : IntegrableOn g_bd (Iic t_ω) nnvolume := by
        rw [IntegrableOn, nnvIic]
        have hR_m : Measurable (fun s ↦ R s ω) :=
          (continuous_timeChangedReflectedProcess h x₀ b ω).measurable
        have hg_m : Measurable g_bd := ((hg_c2.continuous_deriv one_le_two).measurable.comp hR_m
          |>.mul (h.measurable_μ.comp hR_m)).add ((measurable_const.mul
          (hdg2_cont.measurable.comp hR_m)).mul ((h.measurable_σ.comp hR_m).pow_const 2))
        obtain ⟨MR, hMR⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ≥0) t_ω)
          (continuous_timeChangedReflectedProcess h x₀ b ω).continuousOn
        let B1 := (Real.exp (α_lyap * (|b| + MR)) + 1) * B_μ +
          (1 / 2) * α_lyap * Real.exp (α_lyap * (|b| + MR)) * C_σ ^ 2
        refine (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top :
          nnvolume (Set.Ioc 0 t_ω) ≠ ⊤) (C := B1)).mono' hg_m.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hRs : |R s ω| ≤ MR := by simpa [Real.norm_eq_abs] using hMR s ⟨hs.1.le, hs.2⟩
        have hexp_le : Real.exp (α_lyap * (b - R s ω)) ≤ Real.exp (α_lyap * (|b| + MR)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by
            linarith [le_abs_self b, (abs_le.mp hRs).1]) hα_pos.le)
        have hdg1 : |deriv g (R s ω)| ≤ Real.exp (α_lyap * (|b| + MR)) + 1 := by
          rw [(hg_d1 _).deriv]
          exact (abs_sub _ _).trans (add_le_add (by rw [abs_of_pos (Real.exp_pos _)]; exact hexp_le)
            (by norm_num))
        have hdg2 : |deriv (deriv g) (R s ω)| ≤ α_lyap * Real.exp (α_lyap * (|b| + MR)) := by
          rw [(hg_d2 _).deriv, abs_mul, abs_neg, abs_of_pos hα_pos, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left hexp_le hα_pos.le
        have hσ2 : (σ (R s ω)) ^ 2 ≤ C_σ ^ 2 := pow_le_pow_left₀ (h.σ_pos _).le (h.hσ_bdd _).2 2
        rw [Real.norm_eq_abs]; dsimp only [g_bd, B1]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_mul hdg1 (h.hμ_bdd _) (abs_nonneg _) (by positivity)
        · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
            abs_of_nonneg (sq_nonneg (σ (R s ω)))]
          exact mul_le_mul ((mul_le_mul_of_nonneg_left hdg2
            (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by ring)) hσ2 (sq_nonneg _)
            (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hα_pos.le) (Real.exp_pos _).le)
      have h_eq_g : ∫ s in Iic t_ω, disc (fun _ _ ↦ (0 : ℝ)) s ω *
            (deriv f (timeChangedReflectedProcess μ σ x₀ b s ω) * μ (R s ω) +
              (1 / 2) * deriv (deriv f) (timeChangedReflectedProcess μ σ x₀ b s ω) *
                (H_σ s ω) ^ 2 - (0 : ℝ) * f (timeChangedReflectedProcess μ σ x₀ b s ω)) ∂nnvolume =
          ∫ s in Iic t_ω, g_bd s ∂nnvolume := by
        refine setIntegral_congr_ae measurableSet_Iic
          (((ae_restrict_iff' measurableSet_Iic).mp h_ae_lt).mono fun s hs hmem ↦ ?_)
        have hsa : a < R s ω := not_le.mp fun hle ↦
          (WithTop.coe_lt_coe.mpr (hs hmem)).trans_le ht_le_τ |>.not_ge
            (csInf_le (OrderBot.bddBelow _) ⟨s, hle, rfl⟩)
        change disc (fun _ _ ↦ (0 : ℝ)) s ω * (deriv f (R s ω) * μ (R s ω) +
          (1 / 2) * deriv (deriv f) (R s ω) * (σ (R s ω)) ^ 2 - 0 * f (R s ω)) = g_bd s
        rw [h_disc s, one_mul, zero_mul, sub_zero, deriv_affineExtendLeft_of_gt g hsa,
          deriv_deriv_affineExtendLeft_of_gt g hsa]
      have h_neg1_int : IntegrableOn (fun _ : ℝ≥0 ↦ (-1 : ℝ)) (Iic t_ω) nnvolume := by
        rw [IntegrableOn, nnvIic]
        exact integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
      have h_leb_le : ∫ s in Iic t_ω, g_bd s ∂nnvolume ≤ -(t_ω : ℝ) := by
        calc ∫ s in Iic t_ω, g_bd s ∂nnvolume
            ≤ ∫ _ in Iic t_ω, (-1 : ℝ) ∂nnvolume := setIntegral_mono_ae_restrict hg_bd_int
              h_neg1_int (h_ae_lt.mono fun s hs ↦ by
                have hsa : a < R s ω := not_le.mp fun hle ↦
                  (WithTop.coe_lt_coe.mpr hs).trans_le ht_le_τ |>.not_ge
                    (csInf_le (OrderBot.bddBelow _) ⟨s, hle, rfl⟩)
                have hgen := h_gen hs
                rwa [deriv_affineExtendLeft_of_gt g hsa,
                  deriv_deriv_affineExtendLeft_of_gt g hsa] at hgen)
          _ = -(t_ω : ℝ) := by rw [intIicEq, setIntegral_const, smul_eq_mul, measureReal_def,
              nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal]; ring
      have hf_t : 0 ≤ f (R t_ω ω) := by
        dsimp only [f]; rw [affineExtendLeft_of_ge (h_ge_a t_ω ht_le_τ)]
        exact hg_ge0 (h_ge_a t_ω ht_le_τ) (timeChangedReflectedProcess_le h x₀ b t_ω ω)
      have hf_0 : f (R 0 ω) ≤ bound := by
        have ha0 : a ≤ R 0 ω := by
          dsimp only [R]; rw [timeChangedReflectedProcess_zero h]; exact hx0.le
        dsimp only [f]; rw [affineExtendLeft_of_ge ha0]
        exact hg_le_bd ha0 (timeChangedReflectedProcess_le h x₀ b 0 ω)
      change disc (fun _ _ ↦ (0 : ℝ)) t_ω ω * f (R t_ω ω) - f (R 0 ω) =
        hWb.localItoIntegral (fun s ω' ↦ disc (fun _ _ ↦ (0 : ℝ)) s ω' *
          deriv f (leftLimProcess R s ω') * H_σ s ω') t_ω ω +
          ∫ s in Iic t_ω, (disc (fun _ _ ↦ (0 : ℝ)) s ω * (deriv f (R s ω) * μ (R s ω) +
            (1 / 2) * deriv (deriv f) (R s ω) * (H_σ s ω) ^ 2 - (0 : ℝ) * f (R s ω))) ∂nnvolume -
        ∫ s in {s ∈ Set.Ioc 0 t_ω | D' s ω = Function.leftLim (fun u ↦ D' u ω) s},
          disc (fun _ _ ↦ (0 : ℝ)) s ω * deriv f (R s ω)
            ∂(stieltjesOfCadlagMono (fun t ↦ D' t ω) (hD'_mono ω) (hD'_cad ω)).measure +
        ∑' s : Set.Ioc (0 : ℝ≥0) t_ω, disc (fun _ _ ↦ (0 : ℝ)) s.1 ω *
          (f (R s.1 ω) - f (leftLimProcess R s.1 ω)) at hraw
      rw [h_disc t_ω, one_mul, h_eq_g, h_st, h_jump, add_zero, sub_zero, hlocω t_ω] at hraw
      have hstop_eq : M_proc t_ω ω =
          stoppedValue M_proc (fun ω' ↦ min (τ ω') ((n : ℝ≥0) : WithTop ℝ≥0)) ω := rfl
      rw [hstop_eq] at hraw; linarith
    have hm_un : Measurable (fun ω ↦ ((min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA : ℝ)) := by
      have heq : (fun ω ↦ ((min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA : ℝ)) =
          (WithTop.recTopCoe (0 : ℝ) (fun t : ℝ≥0 ↦ (t : ℝ))) ∘
            fun ω ↦ min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0) := funext fun ω ↦ by
        dsimp only [Function.comp_apply]
        have hne : min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0) ≠ ⊤ :=
          (lt_of_le_of_lt (min_le_right _ _) (WithTop.coe_lt_top _)).ne
        generalize min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0) = z at hne ⊢
        cases z with | top => exact (hne rfl).elim | coe u => rw [untopA_coe_nnreal]; rfl
      exact heq ▸ measurable_withTop_toReal.comp (hm_τ n)
    have h_t_int : Integrable (fun ω ↦ ((min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA : ℝ)) P :=
      (integrable_const (n : ℝ)).mono' hm_un.aestronglyMeasurable (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (NNReal.coe_nonneg _), ← NNReal.coe_natCast n, NNReal.coe_le_coe]
        exact (WithTop.untopA_le_iff (lt_of_le_of_lt (min_le_right _ _)
          (WithTop.coe_lt_top _)).ne).mpr (min_le_right _ _))
    have hint_le : ∫ ω, ((min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA : ℝ) ∂P ≤ bound := by
      have h_int_rhs : ∫ ω, (stoppedValue M_proc
          (fun ω' ↦ min (τ ω') ((n : ℝ≥0) : WithTop ℝ≥0)) ω + bound) ∂P = bound := by
        rw [integral_add hopt.1 (integrable_const bound), hopt.2.2, zero_add,
          integral_const, probReal_univ, one_smul]
      exact (integral_mono_ae h_t_int (hopt.1.add (integrable_const bound)) h_ae_ineq).trans_eq
        h_int_rhs
    calc ∫⁻ ω, min (τ_enn ω) (n : ℝ≥0∞) ∂P
        = ∫⁻ ω, ENNReal.ofReal ((min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA : ℝ) ∂P :=
          lintegral_congr fun ω ↦ by rw [← h_min_eq n ω, ENNReal.ofReal_coe_nnreal]
      _ = ENNReal.ofReal (∫ ω, ((min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA : ℝ) ∂P) := by
          rw [ofReal_integral_eq_lintegral_ofReal h_t_int (.of_forall fun _ ↦ NNReal.coe_nonneg _)]
      _ ≤ ENNReal.ofReal bound := ENNReal.ofReal_le_ofReal hint_le
  have h_sup : (fun ω ↦ τ_enn ω) = fun ω ↦ ⨆ n : ℕ, min (τ_enn ω) (n : ℝ≥0∞) := funext fun ω ↦ by
    refine le_antisymm ?_ (iSup_le fun _ ↦ min_le_left _ _)
    cases hτe : τ_enn ω with
    | top =>
      refine le_of_not_gt fun hlt ↦ ?_
      obtain ⟨r, hr1, _⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
      obtain ⟨N, hN⟩ := exists_nat_ge r
      exact not_lt_of_ge (le_iSup_of_le N (le_min le_top le_rfl))
        (lt_of_lt_of_le hr1 (by exact_mod_cast hN))
    | coe r =>
      obtain ⟨N, hN⟩ := exists_nat_ge r
      exact le_iSup_of_le N (le_min le_rfl (by exact_mod_cast hN))
  have hm_enn (n : ℕ) : Measurable (fun ω ↦ min (τ_enn ω) (n : ℝ≥0∞)) := by
    have heq : (fun ω ↦ min (τ_enn ω) (n : ℝ≥0∞)) =
        (WithTop.recTopCoe (⊤ : ℝ≥0∞) (fun u : ℝ≥0 ↦ (u : ℝ≥0∞))) ∘
          fun ω ↦ min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0) := funext fun ω ↦ by
      dsimp only [Function.comp_apply]; rw [← h_min_eq n ω]
      have hne : min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0) ≠ ⊤ :=
        (lt_of_le_of_lt (min_le_right _ _) (WithTop.coe_lt_top _)).ne
      generalize min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0) = z at hne ⊢
      cases z with | top => exact (hne rfl).elim | coe u => rw [untopA_coe_nnreal]; rfl
    exact heq ▸ measurable_withTop_toENNReal.comp (hm_τ n)
  rw [show (fun ω ↦ sInf ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) '' {t : ℝ≥0 | R t ω ≤ a})) =
      fun ω ↦ ⨆ n : ℕ, min (τ_enn ω) (n : ℝ≥0∞) from h_sup,
    lintegral_iSup hm_enn (fun _ _ hmn ω ↦ min_le_min_left _ (Nat.cast_le.mpr hmn))]
  exact iSup_le h_n

end IsCompactPiecewiseSDE

example :
    ∃ (μ σ : ℝ → ℝ) (K : Finset ℝ) (h : IsCompactPiecewiseSDE μ σ K (-1) 1 1 2 1),
      let R := timeChangedReflectedProcess μ σ 2 1; let D := timeChangedReflectedRegulator μ σ 2 1
      (∀ ω, R 0 ω = 1 ∧ D 0 ω = 1 ∧ ∀ t, R t ω ≤ 1) ∧
      (∀ᵐ ω ∂stdWienerInfinitePi, ∀ t : ℝ≥0,
        R t ω = 2 + (isFilteredPreBrownianReal_timeChanged_glued h (compactScaleFunction μ σ 1)
          (compactScaleFunction μ σ 1)).itoIntegral (fun s ω' ↦ σ (R s ω')) t ω +
          ∫ s in Iic t, μ (R s ω) ∂nnvolume - D t ω) ∧
      ∫⁻ ω, sInf ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) '' {t : ℝ≥0 | R t ω ≤ 0}) ∂stdWienerInfinitePi ≤
        ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp 4) := by
  let μ (x : ℝ) : ℝ := if x ∈ Set.Icc (-1 : ℝ) 0 then 1 else if x ∈ Set.Ioc 0 1 then -1 else 0
  let σ (x : ℝ) : ℝ := if x < 0 then 1 else 2
  have hc {s : Set ℝ} (hs : IsOpen s) {x : ℝ} (c : ℝ) (hx : x ∈ s) {f : ℝ → ℝ}
      (hf : ∀ y ∈ s, f y = c) : ContinuousAt f x := (continuousAt_const (y := c)).congr
    (eventually_of_mem (hs.mem_nhds hx) fun y hy ↦ (hf y hy).symm)
  have h : IsCompactPiecewiseSDE μ σ {-1, 0, 1} (-1) 1 1 2 1 :=
    ⟨by norm_num, zero_lt_one, fun x hx ↦ by
      dsimp [μ]; split_ifs with h1 h2
      · exact absurd ⟨h1.1, h1.2.trans zero_le_one⟩ hx
      · exact absurd ⟨by linarith [h2.1], h2.2⟩ hx
      · rfl, fun x ↦ by dsimp [μ]; split_ifs <;> norm_num,
    fun x ↦ by dsimp [σ]; split_ifs <;> norm_num, fun x hx ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at hx
      refine ⟨?_, ?_⟩
      · rcases lt_or_gt_of_ne hx.1 with h1 | h1
        · exact hc isOpen_Iio 0 h1 fun y (hy : y < -1) ↦ by
            dsimp [μ]; simp [show ¬(-1 : ℝ) ≤ y by linarith, show ¬(0 : ℝ) < y by linarith]
        · rcases lt_or_gt_of_ne hx.2.1 with h0 | h0
          · exact hc isOpen_Ioo 1 ⟨h1, h0⟩ fun y hy ↦ by dsimp [μ]; simp [hy.1.le, hy.2.le]
          · rcases lt_or_gt_of_ne hx.2.2 with h2 | h2
            · exact hc isOpen_Ioo (-1) ⟨h0, h2⟩ fun y hy ↦ by
                dsimp [μ]; simp [hy.1, hy.2.le, not_le.mpr hy.1]
            · exact hc isOpen_Ioi 0 h2 fun y (hy : 1 < y) ↦ by
                dsimp [μ]; simp [show ¬y ≤ 0 by linarith, show ¬y ≤ 1 by linarith]
      · rcases lt_or_gt_of_ne hx.2.1 with h0 | h0
        · exact hc isOpen_Iio 1 h0 fun y (hy : y < 0) ↦ by dsimp [σ]; simp [hy]
        · exact hc isOpen_Ioi 2 h0 fun y (hy : 0 < y) ↦ by dsimp [σ]; simp [hy.not_gt]⟩
  refine ⟨μ, σ, {-1, 0, 1}, h, fun ω ↦ ⟨(timeChangedReflectedProcess_zero h 2 1 ω).trans
    (by norm_num), (timeChangedReflectedRegulator_zero h 2 1 ω).trans (by norm_num),
    fun t ↦ timeChangedReflectedProcess_le h 2 1 t ω⟩, ?_, ?_⟩
  · simpa [min_eq_right (by norm_num : (1 : ℝ) ≤ 2)] using h.ae_timeChangedReflectedProcess_sde 2 1
  · have hb := h.lintegral_hittingTime_timeChangedReflectedProcess_le 2 1 0 zero_lt_one
    convert hb using 2; norm_num

end ReflectedHittingTime
end ProbabilityTheory
end PaperLib
end
