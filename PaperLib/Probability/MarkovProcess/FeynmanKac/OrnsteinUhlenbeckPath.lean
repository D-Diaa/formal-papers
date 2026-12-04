module

public import PaperLib.Dynamics.Birkhoff.FlowErgodic.Basic
public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeck
public import PaperLib.Probability.MarkovProcess.PathLawFamily

import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Gaussian.Support

/-!
# Doob Ornstein–Uhlenbeck Continuous-Path Law, Strong Feller Property, and Shift Ergodicity

This module constructs Doob's pathwise realization of the one-dimensional Ornstein–Uhlenbeck
process on `C(ℝ≥0, ℝ)` from `ProbabilityTheory.canonicalWienerMeasure`, and establishes its
marginal Ornstein–Uhlenbeck transition law, stationary Gaussian invariance, deterministic-time
Markov and strong Feller path properties, strong mixing, shift semiflow ergodicity, and sample-path
non-constancy:

1. **Doob Ornstein–Uhlenbeck continuous-path map and path law family**
   (`PaperLib.ProbabilityTheory.ouWienerTime`, `PaperLib.ProbabilityTheory.doobOUPath`,
   `PaperLib.ProbabilityTheory.doobOUPathLaw`,
   `PaperLib.ProbabilityTheory.hasLaw_eval_doobOUPathLaw`,
   `PaperLib.ProbabilityTheory.map_eval_doobOUPathLaw`,
   `PaperLib.ProbabilityTheory.stationaryDoobOUPathLaw`,
   `PaperLib.ProbabilityTheory.map_eval_stationaryDoobOUPathLaw`): exponential Wiener time-change
   `t ↦ exp (2 * t) - 1`, continuous path map
   `t ↦ exp (-t) * x + exp (-t) * (w (ouWienerTime t) - w 0)`, path law pushforward of
   `canonicalWienerMeasure`, one-dimensional Gaussian marginal `ornsteinUhlenbeckKernel 1 0 √2 t x`,
   and stationary `gaussianReal 0 1` invariance.
2. **Markov path law family and strong Feller continuity**
   (`PaperLib.ProbabilityTheory.isMarkovPathLawFamily_doobOUPathLaw`,
   `PaperLib.ProbabilityTheory.isStrongFellerPathFamily_doobOUPathLaw`): disintegration of
   `canonicalWienerMeasure` at `ouWienerTime s` together with Brownian scaling invariance yields
   `IsMarkovPathLawFamily doobOUPathLaw`, while positive-variance Gaussian density domination yields
   `IsStrongFellerPathFamily doobOUPathLaw`.
3. **Strong mixing, shift ergodicity, and sample-path non-constancy**
   (`PaperLib.ProbabilityTheory.tendsto_integral_pathStop_mul_pathShift_stationaryDoobOUPathLaw`,
   `PaperLib.ProbabilityTheory.measurePreserving_pathShift_stationaryDoobOUPathLaw`,
   `PaperLib.ProbabilityTheory.isErgodicSemiflow_doobOUPathLaw`,
   `PaperLib.ProbabilityTheory.not_ae_sin_eval_one_eq_eval_zero_doobOUPathLaw`): asymptotic
   decorrelation of bounded measurable stopped and shifted path functionals under
   `stationaryDoobOUPathLaw`, deduction of `MeasureTheory.IsErgodicSemiflow` for
   `(t, ω) ↦ pathShift t.toNNReal ω`, and positive-measure open-cylinder refutation of almost-sure
   constancy of `2 + sin (ω t)`.

## Main declarations

* `PaperLib.ProbabilityTheory.ouWienerTime`, `PaperLib.ProbabilityTheory.doobOUPath`,
  `PaperLib.ProbabilityTheory.doobOUPathLaw`,
  `PaperLib.ProbabilityTheory.hasLaw_eval_doobOUPathLaw`,
  `PaperLib.ProbabilityTheory.map_eval_doobOUPathLaw`.
* `PaperLib.ProbabilityTheory.ornsteinUhlenbeckStationaryMeasure_std`,
  `PaperLib.ProbabilityTheory.invariant_ornsteinUhlenbeckKernel_std`,
  `PaperLib.ProbabilityTheory.stationaryDoobOUPathLaw`,
  `PaperLib.ProbabilityTheory.map_eval_bind_doobOUPathLaw`,
  `PaperLib.ProbabilityTheory.map_eval_stationaryDoobOUPathLaw`.
* `PaperLib.ProbabilityTheory.isMarkovPathLawFamily_doobOUPathLaw`,
  `PaperLib.ProbabilityTheory.isStrongFellerPathFamily_doobOUPathLaw`.
* `PaperLib.ProbabilityTheory.tendsto_integral_pathStop_mul_pathShift_stationaryDoobOUPathLaw`,
  `PaperLib.ProbabilityTheory.measurePreserving_pathShift_stationaryDoobOUPathLaw`,
  `PaperLib.ProbabilityTheory.isErgodicSemiflow_doobOUPathLaw`,
  `PaperLib.ProbabilityTheory.not_ae_sin_eval_one_eq_eval_zero_doobOUPathLaw`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Doob Ornstein–Uhlenbeck continuous-path map and path law family -/

section DoobOUPathLaw

/-- Exponential Wiener time-change `t ↦ exp (2 * t) - 1` on `ℝ≥0` used in Doob's pathwise
Ornstein–Uhlenbeck representation. -/
noncomputable def ouWienerTime (t : ℝ≥0) : ℝ≥0 :=
  ⟨Real.exp (2 * (t : ℝ)) - 1, sub_nonneg.mpr (Real.one_le_exp (by positivity))⟩

/-- Definitional equality for `PaperLib.ProbabilityTheory.ouWienerTime`. -/
theorem ouWienerTime_def (t : ℝ≥0) :
    ouWienerTime t =
      ⟨Real.exp (2 * (t : ℝ)) - 1, sub_nonneg.mpr (Real.one_le_exp (by positivity))⟩ := by rfl

/-- Real coercion of `PaperLib.ProbabilityTheory.ouWienerTime`. -/
@[simp, grind =]
theorem coe_ouWienerTime (t : ℝ≥0) : (ouWienerTime t : ℝ) = Real.exp (2 * (t : ℝ)) - 1 := by rfl

/-- At `t = 0`, `PaperLib.ProbabilityTheory.ouWienerTime` vanishes. -/
@[simp, grind =]
theorem ouWienerTime_zero : ouWienerTime 0 = 0 := by ext; simp

/-- `PaperLib.ProbabilityTheory.ouWienerTime` is continuous on `ℝ≥0`. -/
@[fun_prop]
theorem continuous_ouWienerTime : Continuous ouWienerTime := by
  rw [funext ouWienerTime_def]; exact Continuous.subtype_mk (by fun_prop) _

/-- `PaperLib.ProbabilityTheory.ouWienerTime` is monotone on `ℝ≥0`. -/
theorem monotone_ouWienerTime : Monotone ouWienerTime := fun r s hrs ↦ by
  rw [← NNReal.coe_le_coe, coe_ouWienerTime, coe_ouWienerTime]
  have hr : (r : ℝ) ≤ (s : ℝ) := hrs
  linarith [Real.exp_le_exp.mpr (show 2 * (r : ℝ) ≤ 2 * (s : ℝ) by linarith)]

/-- Additive increment identity for `PaperLib.ProbabilityTheory.ouWienerTime`:
`(ouWienerTime (t + s) : ℝ) - (ouWienerTime s : ℝ) = exp (2 * s) * (ouWienerTime t : ℝ)`. -/
theorem ouWienerTime_add (t s : ℝ≥0) :
    (ouWienerTime (t + s) : ℝ) - (ouWienerTime s : ℝ) =
      Real.exp (2 * (s : ℝ)) * (ouWienerTime t : ℝ) := by
  rw [coe_ouWienerTime, coe_ouWienerTime, coe_ouWienerTime, NNReal.coe_add]
  have hexp : Real.exp (2 * ((t : ℝ) + (s : ℝ))) =
      Real.exp (2 * (s : ℝ)) * Real.exp (2 * (t : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

/-- Doob's deterministic continuous-path Ornstein–Uhlenbeck map, sending an initial state `x : ℝ`
and driving trajectory `w : C(ℝ≥0, ℝ)` to
`t ↦ exp (-t) * x + exp (-t) * (w (ouWienerTime t) - w 0)`. -/
noncomputable def doobOUPath (x : ℝ) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun t ↦ Real.exp (-(t : ℝ)) * x + Real.exp (-(t : ℝ)) * (w (ouWienerTime t) - w 0),
    by fun_prop⟩

/-- Definitional equality for `PaperLib.ProbabilityTheory.doobOUPath`. -/
theorem doobOUPath_def (x : ℝ) (w : C(ℝ≥0, ℝ)) :
    doobOUPath x w =
      ⟨fun t ↦ Real.exp (-(t : ℝ)) * x + Real.exp (-(t : ℝ)) * (w (ouWienerTime t) - w 0),
        by fun_prop⟩ := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.doobOUPath`. -/
@[simp, grind =]
theorem doobOUPath_apply (x : ℝ) (w : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    doobOUPath x w t =
      Real.exp (-(t : ℝ)) * x + Real.exp (-(t : ℝ)) * (w (ouWienerTime t) - w 0) := by rfl

/-- Every sample output of `PaperLib.ProbabilityTheory.doobOUPath x w` starts deterministically at
`x` at time `0`, regardless of `w 0`. -/
@[grind =]
theorem doobOUPath_zero (x : ℝ) (w : C(ℝ≥0, ℝ)) : doobOUPath x w 0 = x := by simp

/-- Uncurried `PaperLib.ProbabilityTheory.doobOUPath` is jointly continuous on
`ℝ × C(ℝ≥0, ℝ)`. -/
@[fun_prop]
theorem continuous_uncurry_doobOUPath :
    Continuous (fun p : ℝ × C(ℝ≥0, ℝ) ↦ doobOUPath p.1 p.2) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (by
    have h₁ : Continuous (fun q : (ℝ × C(ℝ≥0, ℝ)) × ℝ≥0 ↦ Real.exp (-(q.2 : ℝ)) * q.1.1) := by
      fun_prop
    have h₂ : Continuous (fun q : (ℝ × C(ℝ≥0, ℝ)) × ℝ≥0 ↦ q.1.2 (ouWienerTime q.2)) :=
      continuous_eval.comp (continuous_fst.snd.prodMk (continuous_ouWienerTime.comp continuous_snd))
    have h₃ : Continuous (fun q : (ℝ × C(ℝ≥0, ℝ)) × ℝ≥0 ↦ q.1.2 0) :=
      continuous_eval.comp (continuous_fst.snd.prodMk continuous_const)
    have h₄ : Continuous (fun q : (ℝ × C(ℝ≥0, ℝ)) × ℝ≥0 ↦ Real.exp (-(q.2 : ℝ))) := by fun_prop
    exact h₁.add (h₄.mul (h₂.sub h₃)))

/-- For every initial state `x : ℝ`, `doobOUPath x` is continuous on `C(ℝ≥0, ℝ)`. -/
@[fun_prop]
theorem continuous_doobOUPath (x : ℝ) : Continuous (doobOUPath x) :=
  continuous_uncurry_doobOUPath.comp (.prodMk_right x)

/-- Uncurried `PaperLib.ProbabilityTheory.doobOUPath` is Borel measurable on
`ℝ × C(ℝ≥0, ℝ)`. -/
@[fun_prop]
theorem measurable_uncurry_doobOUPath :
    Measurable (fun p : ℝ × C(ℝ≥0, ℝ) ↦ doobOUPath p.1 p.2) :=
  continuous_uncurry_doobOUPath.measurable

/-- For every initial state `x : ℝ`, `doobOUPath x` is Borel measurable on `C(ℝ≥0, ℝ)`. -/
@[fun_prop]
theorem measurable_doobOUPath (x : ℝ) : Measurable (doobOUPath x) :=
  (continuous_doobOUPath x).measurable

/-- Doob Ornstein–Uhlenbeck continuous-path law starting at `x : ℝ`, defined as the pushforward of
`ProbabilityTheory.canonicalWienerMeasure` along `doobOUPath x`. -/
noncomputable def doobOUPathLaw (x : ℝ) : Measure C(ℝ≥0, ℝ) :=
  canonicalWienerMeasure.map (doobOUPath x)

/-- Definitional equality for `PaperLib.ProbabilityTheory.doobOUPathLaw`. -/
theorem doobOUPathLaw_def (x : ℝ) :
    doobOUPathLaw x = canonicalWienerMeasure.map (doobOUPath x) := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.doobOUPathLaw` on a measurable set of continuous
paths. -/
@[simp, grind =]
theorem doobOUPathLaw_apply (x : ℝ) {s : Set C(ℝ≥0, ℝ)} (hs : MeasurableSet s) :
    doobOUPathLaw x s = canonicalWienerMeasure (doobOUPath x ⁻¹' s) :=
  Measure.map_apply (measurable_doobOUPath x) hs

/-- For every initial state `x : ℝ`, `doobOUPathLaw x` is a probability measure on `C(ℝ≥0, ℝ)`. -/
instance instIsProbabilityMeasureDoobOUPathLaw (x : ℝ) :
    IsProbabilityMeasure (doobOUPathLaw x) := by
  rw [doobOUPathLaw_def]
  exact ⟨by rw [Measure.map_apply (measurable_doobOUPath x) .univ, preimage_univ, measure_univ]⟩

/-- The state-to-law map `doobOUPathLaw : ℝ → Measure C(ℝ≥0, ℝ)` is Borel measurable. -/
@[fun_prop]
theorem measurable_doobOUPathLaw : Measurable doobOUPathLaw := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  let E : Set (ℝ × C(ℝ≥0, ℝ)) := (fun p : ℝ × C(ℝ≥0, ℝ) ↦ doobOUPath p.1 p.2) ⁻¹' s
  have hE : MeasurableSet E := measurable_uncurry_doobOUPath hs
  have heq : (fun x : ℝ ↦ doobOUPathLaw x s) =
      fun x ↦ ∫⁻ ω, E.indicator 1 (x, ω) ∂canonicalWienerMeasure := by
    ext x; rw [doobOUPathLaw_apply x hs]
    have hpre : doobOUPath x ⁻¹' s = Prod.mk x ⁻¹' E := rfl
    have hind : (fun ω ↦ E.indicator (1 : ℝ × C(ℝ≥0, ℝ) → ℝ≥0∞) (x, ω)) =
        (Prod.mk x ⁻¹' E).indicator 1 := by
      ext ω; by_cases h : (x, ω) ∈ E <;> simp [h]
    rw [hpre, hind, lintegral_indicator_one (hE.preimage measurable_prodMk_left)]
  rw [heq]
  exact (measurable_const.indicator hE).lintegral_prod_right'

private lemma ornsteinUhlenbeckVar_std_eq (t : ℝ) (ht : 0 ≤ t) :
    ornsteinUhlenbeckVar 1 (Real.sqrt 2) t =
      NNReal.mk (1 - Real.exp (-2 * t))
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) := by
  apply NNReal.coe_injective
  rw [coe_ornsteinUhlenbeckVar one_pos ht (Real.sqrt 2), NNReal.coe_mk, Real.sq_sqrt zero_le_two]
  norm_num

private lemma ornsteinUhlenbeckVar_std_pos {t : ℝ} (ht : 0 < t) :
    0 < ornsteinUhlenbeckVar 1 (Real.sqrt 2) t := by
  rw [← NNReal.coe_pos, ornsteinUhlenbeckVar_std_eq t ht.le, NNReal.coe_mk]
  linarith [Real.exp_lt_one_iff.mpr (show -2 * t < 0 by linarith)]

/-- Under `doobOUPathLaw x`, coordinate evaluation `ω ↦ ω t` at time `t : ℝ≥0` has law
`ornsteinUhlenbeckKernel 1 0 (Real.sqrt 2) (t : ℝ) x`. -/
theorem hasLaw_eval_doobOUPathLaw (x : ℝ) (t : ℝ≥0) :
    HasLaw (fun ω : C(ℝ≥0, ℝ) ↦ ω t)
      (ornsteinUhlenbeckKernel 1 0 (Real.sqrt 2) (t : ℝ) x) (doobOUPathLaw x) := by
  have hW := isPreBrownianReal_eval_canonicalWienerMeasure
  have hlaw_aff : HasLaw
      (fun w : C(ℝ≥0, ℝ) ↦ Real.exp (-(t : ℝ)) * x + Real.exp (-(t : ℝ)) * w (ouWienerTime t))
      (gaussianReal (Real.exp (-(t : ℝ)) * x)
        (NNReal.mk (Real.exp (-(t : ℝ)) ^ 2) (sq_nonneg _) * ouWienerTime t))
      canonicalWienerMeasure := by
    simpa only [mul_zero, zero_add] using
      gaussianReal_const_add
        (gaussianReal_const_mul (hW.hasLaw_eval (ouWienerTime t)) (Real.exp (-(t : ℝ))))
        (Real.exp (-(t : ℝ)) * x)
  have hae : (fun w : C(ℝ≥0, ℝ) ↦ doobOUPath x w t) =ᵐ[canonicalWienerMeasure]
      fun w ↦ Real.exp (-(t : ℝ)) * x + Real.exp (-(t : ℝ)) * w (ouWienerTime t) := by
    filter_upwards [hW.eval_zero_ae_eq_zero] with w hw0; simp [hw0]
  have hker : gaussianReal (Real.exp (-(t : ℝ)) * x)
        (NNReal.mk (Real.exp (-(t : ℝ)) ^ 2) (sq_nonneg _) * ouWienerTime t) =
      ornsteinUhlenbeckKernel 1 0 (Real.sqrt 2) (t : ℝ) x := by
    rw [ornsteinUhlenbeckKernel_apply]
    congr 1
    · simp [ornsteinUhlenbeckMean_apply]
    · apply NNReal.coe_injective
      rw [NNReal.coe_mul, NNReal.coe_mk, coe_ouWienerTime,
        ornsteinUhlenbeckVar_std_eq (t : ℝ) t.coe_nonneg, NNReal.coe_mk]
      have hexp1 : Real.exp (-(t : ℝ)) ^ 2 = Real.exp (-2 * (t : ℝ)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hexp2 : Real.exp (-2 * (t : ℝ)) * Real.exp (2 * (t : ℝ)) = 1 := by
        rw [← Real.exp_add, show -2 * (t : ℝ) + 2 * (t : ℝ) = 0 by ring, Real.exp_zero]
      calc Real.exp (-(t : ℝ)) ^ 2 * (Real.exp (2 * (t : ℝ)) - 1)
          = Real.exp (-2 * (t : ℝ)) * Real.exp (2 * (t : ℝ)) -
              Real.exp (-2 * (t : ℝ)) := by rw [hexp1]; ring
        _ = 1 - Real.exp (-2 * (t : ℝ)) := by rw [hexp2]
  refine ⟨(ContinuousMap.measurable_eval t).aemeasurable, ?_⟩
  rw [doobOUPathLaw_def,
    Measure.map_map (ContinuousMap.measurable_eval t) (measurable_doobOUPath x)]
  exact (hker ▸ hlaw_aff.congr hae).map_eq

/-- Pushing `doobOUPathLaw x` forward by coordinate evaluation at time `t : ℝ≥0` yields the
Ornstein–Uhlenbeck transition law `ornsteinUhlenbeckKernel 1 0 (Real.sqrt 2) (t : ℝ) x`. -/
@[simp]
theorem map_eval_doobOUPathLaw (x : ℝ) (t : ℝ≥0) :
    (doobOUPathLaw x).map (fun ω ↦ ω t) =
      ornsteinUhlenbeckKernel 1 0 (Real.sqrt 2) (t : ℝ) x :=
  (hasLaw_eval_doobOUPathLaw x t).map_eq

/-- At the canonical parameters `(1, 0, √2)`, `ornsteinUhlenbeckStationaryMeasure` coincides with
the standard Gaussian law `gaussianReal 0 1`. -/
@[simp, grind =]
theorem ornsteinUhlenbeckStationaryMeasure_std :
    ornsteinUhlenbeckStationaryMeasure 1 0 (Real.sqrt 2) = gaussianReal 0 1 := by
  rw [ornsteinUhlenbeckStationaryMeasure_def]; congr 1; apply NNReal.coe_injective
  rw [Real.sq_sqrt zero_le_two]; norm_num

/-- Standard Gaussian `gaussianReal 0 1` is invariant under
`ornsteinUhlenbeckKernel 1 0 (Real.sqrt 2) (t : ℝ)` for every `t : ℝ≥0`. -/
theorem invariant_ornsteinUhlenbeckKernel_std (t : ℝ≥0) :
    (ornsteinUhlenbeckKernel 1 0 (Real.sqrt 2) (t : ℝ)).Invariant (gaussianReal 0 1) := by
  rw [← ornsteinUhlenbeckStationaryMeasure_std]
  exact invariant_ornsteinUhlenbeckKernel one_pos t.coe_nonneg 0 (Real.sqrt 2)

/-- Stationary Doob Ornstein–Uhlenbeck continuous-path measure on `C(ℝ≥0, ℝ)`, obtained by mixing
`doobOUPathLaw` against the stationary initial law `gaussianReal 0 1`. -/
noncomputable def stationaryDoobOUPathLaw : Measure C(ℝ≥0, ℝ) :=
  (gaussianReal 0 1).bind doobOUPathLaw

/-- Definitional equality for `PaperLib.ProbabilityTheory.stationaryDoobOUPathLaw`. -/
theorem stationaryDoobOUPathLaw_def :
    stationaryDoobOUPathLaw = (gaussianReal 0 1).bind doobOUPathLaw := by rfl

/-- `PaperLib.ProbabilityTheory.stationaryDoobOUPathLaw` is a probability measure on
`C(ℝ≥0, ℝ)`. -/
instance instIsProbabilityMeasureStationaryDoobOUPathLaw :
    IsProbabilityMeasure stationaryDoobOUPathLaw := by
  rw [stationaryDoobOUPathLaw_def]
  exact ⟨by rw [Measure.bind_apply .univ measurable_doobOUPathLaw.aemeasurable]; simp⟩

/-- Every single-time marginal `ω ↦ ω t` of `(gaussianReal 0 1).bind doobOUPathLaw` equals
`gaussianReal 0 1`. -/
@[simp]
theorem map_eval_bind_doobOUPathLaw (t : ℝ≥0) :
    ((gaussianReal 0 1).bind doobOUPathLaw).map (fun ω ↦ ω t) = gaussianReal 0 1 := by
  rw [Measure.map_bind measurable_doobOUPathLaw.aemeasurable
    (ContinuousMap.measurable_eval t).aemeasurable]
  simp_rw [map_eval_doobOUPathLaw]
  exact (invariant_ornsteinUhlenbeckKernel_std t).def

/-- Every single-time marginal `ω ↦ ω t` of `stationaryDoobOUPathLaw` equals `gaussianReal 0 1`. -/
@[simp]
theorem map_eval_stationaryDoobOUPathLaw (t : ℝ≥0) :
    stationaryDoobOUPathLaw.map (fun ω ↦ ω t) = gaussianReal 0 1 :=
  map_eval_bind_doobOUPathLaw t

end DoobOUPathLaw

/-! ### Markov path law family and strong Feller continuity -/

section MarkovAndStrongFeller

private noncomputable def scaledWiener (s : ℝ≥0) (ω : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun τ ↦ Real.exp (-(s : ℝ)) * ω (NNReal.mk (Real.exp (2 * (s : ℝ))) (by positivity) * τ),
    by fun_prop⟩

@[simp]
private lemma scaledWiener_apply (s : ℝ≥0) (ω : C(ℝ≥0, ℝ)) (τ : ℝ≥0) :
    scaledWiener s ω τ =
      Real.exp (-(s : ℝ)) * ω (NNReal.mk (Real.exp (2 * (s : ℝ))) (by positivity) * τ) := rfl

private lemma measurable_scaledWiener (s : ℝ≥0) : Measurable (scaledWiener s) :=
  (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun τ _ ↦
    measurable_const.mul
      (ContinuousMap.measurable_eval (NNReal.mk (Real.exp (2 * (s : ℝ))) (by positivity) * τ))

private lemma map_scaledWiener_canonicalWienerMeasure (s : ℝ≥0) :
    canonicalWienerMeasure.map (scaledWiener s) = canonicalWienerMeasure := by
  let c : ℝ≥0 := NNReal.mk (Real.exp (2 * (s : ℝ))) (by positivity)
  have hc : c ≠ 0 := fun hc0 ↦ (Real.exp_pos (2 * (s : ℝ))).ne' (congrArg NNReal.toReal hc0)
  have hsqrt : (Real.sqrt (c : ℝ))⁻¹ = Real.exp (-(s : ℝ)) := by
    have hsq : (c : ℝ) = Real.exp (s : ℝ) ^ 2 := by
      dsimp [c]; rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hsq, Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_neg]
  have hPB : IsPreBrownianReal (fun τ (ω : C(ℝ≥0, ℝ)) ↦ scaledWiener s ω τ)
      canonicalWienerMeasure :=
    (isPreBrownianReal_eval_canonicalWienerMeasure.smul hc).congr fun _ ↦
      .of_forall fun _ ↦ by dsimp only [scaledWiener_apply]; rw [hsqrt]
  have : IsProbabilityMeasure (canonicalWienerMeasure.map (scaledWiener s)) :=
    ⟨by rw [Measure.map_apply (measurable_scaledWiener s) .univ, preimage_univ, measure_univ]⟩
  refine Measure.eq_iff_forall_finset_map_evalFinset_eq.mpr fun I ↦ ?_
  have heval : ContinuousMap.evalFinset I = fun ω : C(ℝ≥0, ℝ) ↦ I.restrict (ω ·) :=
    funext (ContinuousMap.evalFinset_def I)
  rw [Measure.map_map (ContinuousMap.measurable_evalFinset I) (measurable_scaledWiener s), heval]
  exact (hPB.hasLaw I).map_eq.trans
    (isPreBrownianReal_eval_canonicalWienerMeasure.hasLaw I).map_eq.symm

private lemma ouWienerTime_tsub (t s : ℝ≥0) :
    ouWienerTime (t + s) - ouWienerTime s =
      NNReal.mk (Real.exp (2 * (s : ℝ))) (by positivity) * ouWienerTime t := by
  apply NNReal.coe_injective
  rw [NNReal.coe_sub (monotone_ouWienerTime le_add_self), NNReal.coe_mul, NNReal.coe_mk,
    ouWienerTime_add]

private lemma pathStop_doobOUPath_gluePath (s : ℝ≥0) (x : ℝ) (ω₁ ω₂ : C(ℝ≥0, ℝ)) :
    pathStop s (doobOUPath x (gluePath (ouWienerTime s) ω₁ ω₂)) =
      pathStop s (doobOUPath x ω₁) := by
  ext r
  rw [pathStop_apply, pathStop_apply, doobOUPath_apply, doobOUPath_apply,
    gluePath_apply_of_le (monotone_ouWienerTime (min_le_right r s)),
    gluePath_apply_of_le zero_le]

private lemma pathShift_doobOUPath_gluePath (s : ℝ≥0) (x : ℝ) {ω₁ ω₂ : C(ℝ≥0, ℝ)}
    (hω₁ : ω₁ 0 = 0) (hω₂ : ω₂ 0 = 0) :
    pathShift s (doobOUPath x (gluePath (ouWienerTime s) ω₁ ω₂)) =
      doobOUPath (doobOUPath x ω₁ s) (scaledWiener s ω₂) := by
  ext t
  rw [pathShift_apply, doobOUPath_apply, gluePath_apply_of_ge (monotone_ouWienerTime le_add_self),
    gluePath_apply_of_le zero_le, ouWienerTime_tsub,
    doobOUPath_apply, doobOUPath_apply, scaledWiener_apply, scaledWiener_apply]
  simp only [hω₁, hω₂, sub_zero, mul_zero]
  have hexp : Real.exp (-((t + s : ℝ≥0) : ℝ)) = Real.exp (-(t : ℝ)) * Real.exp (-(s : ℝ)) := by
    push_cast; rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

/-- Doob's Ornstein–Uhlenbeck continuous-path law family `doobOUPathLaw` is a Markov path law
family on `ℝ`. -/
theorem isMarkovPathLawFamily_doobOUPathLaw : IsMarkovPathLawFamily doobOUPathLaw := by
  have hW := isPreBrownianReal_eval_canonicalWienerMeasure
  refine ⟨fun _ ↦ inferInstance, fun x ↦ ?_, measurable_doobOUPathLaw,
    fun s x G H M₁ M₂ hG hH hG_bdd hH_bdd ↦ ?_⟩
  · have hmeas : MeasurableSet {ω : C(ℝ≥0, ℝ) | ω 0 = x} :=
      measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const
    rw [doobOUPathLaw_def, ae_map_iff (measurable_doobOUPath x).aemeasurable hmeas]
    exact .of_forall (doobOUPath_zero x)
  let κ : Kernel ℝ C(ℝ≥0, ℝ) := ⟨doobOUPathLaw, measurable_doobOUPathLaw⟩
  have : IsMarkovKernel κ := ⟨fun y ↦ by dsimp [κ]; infer_instance⟩
  have hL_meas : Measurable (fun ω : C(ℝ≥0, ℝ) ↦ G (pathStop s ω) * H (pathShift s ω)) :=
    (hG.comp (measurable_pathStop s)).mul (hH.comp (measurable_pathShift s))
  have hF_meas : Measurable (fun ω : C(ℝ≥0, ℝ) ↦
      G (pathStop s (doobOUPath x ω)) * H (pathShift s (doobOUPath x ω))) :=
    hL_meas.comp (measurable_doobOUPath x)
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans (hG_bdd 0)
  have hF_int : Integrable (fun ω : C(ℝ≥0, ℝ) ↦
      G (pathStop s (doobOUPath x ω)) * H (pathShift s (doobOUPath x ω))) canonicalWienerMeasure :=
    Integrable.mono' (integrable_const (M₁ * M₂)) hF_meas.aestronglyMeasurable
      (.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hG_bdd _) (hH_bdd _) (abs_nonneg _) hM₁)
  have hR_meas : Measurable (fun ω : C(ℝ≥0, ℝ) ↦
      G (pathStop s ω) * ∫ ω', H ω' ∂doobOUPathLaw (ω s)) :=
    (hG.comp (measurable_pathStop s)).mul
      ((hH.stronglyMeasurable.integral_kernel (κ := κ)).measurable.comp
        (ContinuousMap.measurable_eval s))
  rw [doobOUPathLaw_def, integral_map (measurable_doobOUPath x).aemeasurable
      hL_meas.aestronglyMeasurable,
    integral_map (measurable_doobOUPath x).aemeasurable hR_meas.aestronglyMeasurable,
    integral_canonicalWienerMeasure_gluePath (ouWienerTime s) hF_meas hF_int]
  refine integral_congr_ae ?_
  filter_upwards [hW.eval_zero_ae_eq_zero] with ω₁ hω₁0
  have hae_shift : (fun ω₂ ↦ G (pathStop s (doobOUPath x (gluePath (ouWienerTime s) ω₁ ω₂))) *
        H (pathShift s (doobOUPath x (gluePath (ouWienerTime s) ω₁ ω₂)))) =ᵐ[canonicalWienerMeasure]
      fun ω₂ ↦ G (pathStop s (doobOUPath x ω₁)) *
        H (doobOUPath (doobOUPath x ω₁ s) (scaledWiener s ω₂)) := by
    filter_upwards [hW.eval_zero_ae_eq_zero] with ω₂ hω₂0
    rw [pathStop_doobOUPath_gluePath, pathShift_doobOUPath_gluePath s x hω₁0 hω₂0]
  rw [integral_congr_ae hae_shift, integral_const_mul, doobOUPathLaw_def]
  congr 1
  calc ∫ ω₂, H (doobOUPath (doobOUPath x ω₁ s) (scaledWiener s ω₂)) ∂canonicalWienerMeasure
      = ∫ w, H (doobOUPath (doobOUPath x ω₁ s) w)
          ∂(canonicalWienerMeasure.map (scaledWiener s)) :=
        (integral_map (measurable_scaledWiener s).aemeasurable
          (hH.comp (measurable_doobOUPath _)).aestronglyMeasurable).symm
    _ = ∫ w, H (doobOUPath (doobOUPath x ω₁ s) w) ∂canonicalWienerMeasure := by
        rw [map_scaledWiener_canonicalWienerMeasure]
    _ = ∫ ω', H ω' ∂(canonicalWienerMeasure.map (doobOUPath (doobOUPath x ω₁ s))) :=
        (integral_map (measurable_doobOUPath _).aemeasurable hH.aestronglyMeasurable).symm

private lemma gaussianPDFReal_le_of_sq_sub_le {v : ℝ≥0} (hv : 0 < v) (m₀ : ℝ)
    {m : ℝ} (hm : (m - m₀) ^ 2 ≤ 1) (y : ℝ) :
    gaussianPDFReal m v y ≤
      Real.sqrt 2 * Real.exp (1 / (2 * (v : ℝ))) * gaussianPDFReal m₀ (2 * v) y := by
  have hvR : (0 : ℝ) < (v : ℝ) := hv
  have h4v : (0 : ℝ) < 4 * (v : ℝ) := by positivity
  have hdiv : -(y - m) ^ 2 * 2 ≤ 2 - (y - m₀) ^ 2 := by nlinarith [sq_nonneg (y - 2 * m + m₀)]
  have hexp : -(y - m) ^ 2 / (2 * (v : ℝ)) ≤
      1 / (2 * (v : ℝ)) + -(y - m₀) ^ 2 / (2 * ((2 * v : ℝ≥0) : ℝ)) := by
    calc -(y - m) ^ 2 / (2 * (v : ℝ)) = (-(y - m) ^ 2 * 2) / (4 * (v : ℝ)) := by field_simp; ring
      _ ≤ (2 - (y - m₀) ^ 2) / (4 * (v : ℝ)) := div_le_div_of_nonneg_right hdiv h4v.le
      _ = 1 / (2 * (v : ℝ)) + -(y - m₀) ^ 2 / (2 * ((2 * v : ℝ≥0) : ℝ)) := by
          push_cast; field_simp; ring
  have hmul_pi : 2 * Real.pi * (2 * (v : ℝ)) = 2 * (2 * Real.pi * (v : ℝ)) := by ring
  have hsqrt : (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ =
      Real.sqrt 2 * (Real.sqrt (2 * Real.pi * ((2 * v : ℝ≥0) : ℝ)))⁻¹ := by
    push_cast
    rw [hmul_pi, Real.sqrt_mul zero_le_two, mul_inv,
      mul_inv_cancel_left₀ (Real.sqrt_ne_zero'.mpr zero_lt_two)]
  rw [gaussianPDFReal_def, gaussianPDFReal_def]; dsimp only; rw [hsqrt]
  calc Real.sqrt 2 * (Real.sqrt (2 * Real.pi * ↑(2 * v)))⁻¹ * Real.exp (-(y - m) ^ 2 / (2 * ↑v))
        ≤ Real.sqrt 2 * (Real.sqrt (2 * Real.pi * ↑(2 * v)))⁻¹ *
            Real.exp (1 / (2 * ↑v) + -(y - m₀) ^ 2 / (2 * ↑(2 * v))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
    _ = Real.sqrt 2 * Real.exp (1 / (2 * ↑v)) *
          ((Real.sqrt (2 * Real.pi * ↑(2 * v)))⁻¹ *
            Real.exp (-(y - m₀) ^ 2 / (2 * ↑(2 * v)))) := by rw [Real.exp_add]; ring

/-- Doob's Ornstein–Uhlenbeck continuous-path law family `doobOUPathLaw` is a strong Feller path
family on `ℝ`. -/
theorem isStrongFellerPathFamily_doobOUPathLaw : IsStrongFellerPathFamily doobOUPathLaw := by
  intro t ht f M hf hf_bdd
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf_bdd 0)
  let v : ℝ≥0 := ornsteinUhlenbeckVar 1 (Real.sqrt 2) (t : ℝ)
  have hv_pos : 0 < v := ornsteinUhlenbeckVar_std_pos ht
  have heq : (fun x : ℝ ↦ ∫ ω, f (ω t) ∂doobOUPathLaw x) =
      fun x ↦ ∫ y, gaussianPDFReal (Real.exp (-(t : ℝ)) * x) v y * f y := by
    ext x
    rw [← integral_map (ContinuousMap.measurable_eval t).aemeasurable hf.aestronglyMeasurable,
      map_eval_doobOUPathLaw, ornsteinUhlenbeckKernel_apply]
    have hm : ornsteinUhlenbeckMean 1 0 (t : ℝ) x = Real.exp (-(t : ℝ)) * x := by
      simp [ornsteinUhlenbeckMean_apply]
    rw [hm, integral_gaussianReal_eq_integral_smul hv_pos.ne']; simp [v, smul_eq_mul]
  rw [heq, continuous_iff_continuousAt]
  intro x₀
  let m₀ : ℝ := Real.exp (-(t : ℝ)) * x₀
  let C : ℝ := M * (Real.sqrt 2 * Real.exp (1 / (2 * (v : ℝ))))
  refine continuousAt_of_dominated
    (bound := fun y ↦ C * gaussianPDFReal m₀ (2 * v) y) ?_ ?_
    ((integrable_gaussianPDFReal m₀ (2 * v)).const_mul C) ?_
  · exact .of_forall fun x ↦
      ((measurable_gaussianPDFReal (Real.exp (-(t : ℝ)) * x) v).mul hf).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
    refine .of_forall fun y ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have hexp_le : Real.exp (-(t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [t.coe_nonneg])
    have hdiff : (Real.exp (-(t : ℝ)) * x - m₀) ^ 2 ≤ 1 := by
      have hsub : |Real.exp (-(t : ℝ)) * x - m₀| < 1 := by
        dsimp [m₀]; rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-(t : ℝ)) * |x - x₀|
            ≤ 1 * |x - x₀| := mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
          _ < 1 := by linarith
      nlinarith [(abs_lt.mp hsub).1, (abs_lt.mp hsub).2]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ v y)]
    calc gaussianPDFReal (Real.exp (-(t : ℝ)) * x) v y * |f y|
        ≤ (Real.sqrt 2 * Real.exp (1 / (2 * (v : ℝ))) * gaussianPDFReal m₀ (2 * v) y) * M :=
          mul_le_mul (gaussianPDFReal_le_of_sq_sub_le hv_pos m₀ hdiff y) (hf_bdd y)
            (abs_nonneg _) (mul_nonneg (by positivity) (gaussianPDFReal_nonneg m₀ (2 * v) y))
      _ = C * gaussianPDFReal m₀ (2 * v) y := by dsimp only [C]; ring
  · refine .of_forall fun y ↦ ?_
    have hc : Continuous (fun x : ℝ ↦ gaussianPDFReal (Real.exp (-(t : ℝ)) * x) v y * f y) := by
      simp only [gaussianPDFReal_def]; fun_prop
    exact hc.continuousAt

end MarkovAndStrongFeller

/-! ### Strong mixing, shift ergodicity, and sample-path non-constancy -/

section MixingAndErgodicity

private lemma integrable_of_abs_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {F : α → ℝ} {M : ℝ} (hF : Measurable F) (hM : ∀ a, |F a| ≤ M) :
    Integrable F μ :=
  Integrable.mono' (integrable_const M) hF.aestronglyMeasurable
    (.of_forall fun a ↦ by rw [Real.norm_eq_abs]; exact hM a)

private lemma integral_stationaryDoobOUPathLaw {F : C(ℝ≥0, ℝ) → ℝ} {M : ℝ}
    (hF : Measurable F) (hM : ∀ ω, |F ω| ≤ M) :
    ∫ ω, F ω ∂stationaryDoobOUPathLaw =
      ∫ x, (∫ ω, F ω ∂doobOUPathLaw x) ∂gaussianReal 0 1 := by
  have hF_int : Integrable F stationaryDoobOUPathLaw := integrable_of_abs_le _ hF hM
  rw [stationaryDoobOUPathLaw_def] at hF_int ⊢
  exact Measure.integral_bind measurable_doobOUPathLaw.aemeasurable hF_int

private lemma abs_integral_doobOUPathLaw_le {H : C(ℝ≥0, ℝ) → ℝ} {M : ℝ}
    (hH_bdd : ∀ ω, |H ω| ≤ M) (y : ℝ) :
    |∫ ω', H ω' ∂doobOUPathLaw y| ≤ M := by
  have h := norm_integral_le_of_norm_le_const (μ := doobOUPathLaw y) (f := H) (C := M)
    (.of_forall fun ω' ↦ by rw [Real.norm_eq_abs]; exact hH_bdd ω')
  simpa [Real.norm_eq_abs] using h

private lemma measurable_integral_doobOUPathLaw {H : C(ℝ≥0, ℝ) → ℝ} (hH : Measurable H) :
    Measurable (fun y : ℝ ↦ ∫ ω', H ω' ∂doobOUPathLaw y) := by
  let κ : Kernel ℝ C(ℝ≥0, ℝ) := ⟨doobOUPathLaw, measurable_doobOUPathLaw⟩
  have : IsMarkovKernel κ := ⟨fun y ↦ by dsimp [κ]; infer_instance⟩
  exact (hH.stronglyMeasurable.integral_kernel (κ := κ)).measurable

private lemma markov_integral_stationaryDoobOUPathLaw (s : ℝ≥0) {G H : C(ℝ≥0, ℝ) → ℝ} {M₁ M₂ : ℝ}
    (hG : Measurable G) (hH : Measurable H)
    (hG_bdd : ∀ ω, |G ω| ≤ M₁) (hH_bdd : ∀ ω, |H ω| ≤ M₂) :
    ∫ ω, G (pathStop s ω) * H (pathShift s ω) ∂stationaryDoobOUPathLaw =
      ∫ ω, G (pathStop s ω) * (∫ ω', H ω' ∂doobOUPathLaw (ω s)) ∂stationaryDoobOUPathLaw := by
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans (hG_bdd 0)
  have hL_meas : Measurable (fun ω : C(ℝ≥0, ℝ) ↦ G (pathStop s ω) * H (pathShift s ω)) :=
    (hG.comp (measurable_pathStop s)).mul (hH.comp (measurable_pathShift s))
  have hR_meas : Measurable (fun ω : C(ℝ≥0, ℝ) ↦
      G (pathStop s ω) * ∫ ω', H ω' ∂doobOUPathLaw (ω s)) :=
    (hG.comp (measurable_pathStop s)).mul
      ((measurable_integral_doobOUPathLaw hH).comp (ContinuousMap.measurable_eval s))
  have hL_bdd : ∀ ω, |G (pathStop s ω) * H (pathShift s ω)| ≤ M₁ * M₂ := fun _ ↦ by
    rw [abs_mul]; exact mul_le_mul (hG_bdd _) (hH_bdd _) (abs_nonneg _) hM₁
  have hR_bdd : ∀ ω, |G (pathStop s ω) * ∫ ω', H ω' ∂doobOUPathLaw (ω s)| ≤ M₁ * M₂ := fun ω ↦ by
    rw [abs_mul]
    exact mul_le_mul (hG_bdd _) (abs_integral_doobOUPathLaw_le hH_bdd (ω s)) (abs_nonneg _) hM₁
  rw [integral_stationaryDoobOUPathLaw hL_meas hL_bdd,
    integral_stationaryDoobOUPathLaw hR_meas hR_bdd]
  exact integral_congr_ae (.of_forall fun x ↦
    isMarkovPathLawFamily_doobOUPathLaw.markov_integral s x hG hH hG_bdd hH_bdd)

private lemma gaussianPDFReal_ou_le_envelope {h : ℝ} (hh : 1 ≤ h) (x y : ℝ) :
    let v : ℝ≥0 := ornsteinUhlenbeckVar 1 (Real.sqrt 2) h
    gaussianPDFReal (Real.exp (-h) * x) v y ≤
      2 * Real.exp (x ^ 2 / 2) * gaussianPDFReal 0 2 y := by
  intro v
  have hh0 : 0 ≤ h := zero_le_one.trans hh
  have hv_coe : (v : ℝ) = 1 - Real.exp (-2 * h) := by
    dsimp [v]; rw [ornsteinUhlenbeckVar_std_eq h hh0, NNReal.coe_mk]
  have hexp_le_half : Real.exp (-2 * h) ≤ 1 / 2 := by
    have h1 : Real.exp (-2 * h) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    have h2 : (2 : ℝ) < Real.exp 2 := by
      linarith [Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)]
    have h4 : (Real.exp 2)⁻¹ ≤ 1 / 2 := one_div (2 : ℝ) ▸ inv_anti₀ zero_lt_two h2.le
    linarith [Real.exp_neg 2]
  have hv_half : (1 / 2 : ℝ) ≤ (v : ℝ) := by linarith
  have hv_le_one : (v : ℝ) ≤ 1 := by rw [hv_coe]; linarith [Real.exp_pos (-2 * h)]
  have hv_pos : (0 : ℝ) < (v : ℝ) := by linarith
  let m : ℝ := Real.exp (-h) * x
  have hm_sq : m ^ 2 ≤ x ^ 2 := by
    dsimp [m]; rw [mul_pow]
    have hexp_le1 : Real.exp (-h) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp_sq : Real.exp (-h) ^ 2 ≤ 1 := by nlinarith [Real.exp_pos (-h)]
    nlinarith [sq_nonneg x]
  have hexp_bound : -(y - m) ^ 2 / (2 * (v : ℝ)) ≤
      x ^ 2 / 2 + -(y - 0) ^ 2 / (2 * ((2 : ℝ≥0) : ℝ)) := by
    have hnum : -2 * (y - m) ^ 2 ≤ 2 * (v : ℝ) * m ^ 2 - (v : ℝ) * y ^ 2 := by
      nlinarith [sq_nonneg (y - 2 * m), mul_nonneg (show 0 ≤ 1 - (v : ℝ) by linarith)
        (sq_nonneg (y - m))]
    have hstep1 : -(y - m) ^ 2 / (2 * (v : ℝ)) ≤ m ^ 2 / 2 - y ^ 2 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      calc -(y - m) ^ 2 = (-2 * (y - m) ^ 2) / 2 := by ring
        _ ≤ (2 * (v : ℝ) * m ^ 2 - (v : ℝ) * y ^ 2) / 2 := by linarith
        _ = (m ^ 2 / 2 - y ^ 2 / 4) * (2 * (v : ℝ)) := by ring
    exact hstep1.trans (by push_cast; linarith)
  have hpref : (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ ≤
      2 * (Real.sqrt (2 * Real.pi * ((2 : ℝ≥0) : ℝ)))⁻¹ := by
    push_cast
    have hsq_le : Real.sqrt (2 * Real.pi * 2) ≤ 2 * Real.sqrt (2 * Real.pi * (v : ℝ)) := by
      calc Real.sqrt (2 * Real.pi * 2)
          ≤ Real.sqrt (4 * (2 * Real.pi * (v : ℝ))) :=
            Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
        _ = Real.sqrt (4 : ℝ) * Real.sqrt (2 * Real.pi * (v : ℝ)) :=
            Real.sqrt_mul (by norm_num) _
        _ = 2 * Real.sqrt (2 * Real.pi * (v : ℝ)) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hs1 : 0 < Real.sqrt (2 * Real.pi * (v : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hs2 : 0 < Real.sqrt (2 * Real.pi * 2) := Real.sqrt_pos.mpr (by positivity)
    calc (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
        = 2 * (2 * Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by field_simp
      _ ≤ 2 * (Real.sqrt (2 * Real.pi * 2))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hs2 hsq_le) zero_le_two
  rw [gaussianPDFReal_def, gaussianPDFReal_def]; dsimp only
  calc (Real.sqrt (2 * Real.pi * ↑v))⁻¹ * Real.exp (-(y - m) ^ 2 / (2 * ↑v))
      ≤ (2 * (Real.sqrt (2 * Real.pi * ↑(2 : ℝ≥0)))⁻¹) *
          Real.exp (x ^ 2 / 2 + -(y - 0) ^ 2 / (2 * ↑(2 : ℝ≥0))) :=
        mul_le_mul hpref (Real.exp_le_exp.mpr hexp_bound) (by positivity) (by positivity)
    _ = 2 * Real.exp (x ^ 2 / 2) *
          ((Real.sqrt (2 * Real.pi * ↑(2 : ℝ≥0)))⁻¹ *
            Real.exp (-(y - 0) ^ 2 / (2 * ↑(2 : ℝ≥0)))) := by rw [Real.exp_add]; ring

private lemma tendsto_ornsteinUhlenbeckSemigroup_std_atTop {ψ : ℝ → ℝ} {M : ℝ}
    (hψ : Measurable ψ) (hψ_bdd : ∀ y, |ψ y| ≤ M) (x : ℝ) :
    Tendsto (fun h : ℝ ↦ ornsteinUhlenbeckSemigroup 1 0 (Real.sqrt 2) h.toNNReal ψ x)
      atTop (𝓝 (∫ y, ψ y ∂gaussianReal 0 1)) := by
  let F : ℝ → ℝ → ℝ := fun h y ↦
    gaussianPDFReal (Real.exp (-h) * x) (ornsteinUhlenbeckVar 1 (Real.sqrt 2) h) y * ψ y
  have heq_ev : (fun h : ℝ ↦ ornsteinUhlenbeckSemigroup 1 0 (Real.sqrt 2) h.toNNReal ψ x) =ᶠ[atTop]
      fun h : ℝ ↦ ∫ y, F h y := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with h hh
    have hh0 : 0 ≤ h := zero_le_one.trans hh
    have hv_ne : ornsteinUhlenbeckVar 1 (Real.sqrt 2) h ≠ 0 :=
      (ornsteinUhlenbeckVar_std_pos (zero_lt_one.trans_le hh)).ne'
    rw [ornsteinUhlenbeckSemigroup_apply, Real.coe_toNNReal h hh0, ornsteinUhlenbeckKernel_apply]
    have hm : ornsteinUhlenbeckMean 1 0 h x = Real.exp (-h) * x := by
      simp [ornsteinUhlenbeckMean_apply]
    rw [hm, integral_gaussianReal_eq_integral_smul hv_ne]; simp [F, smul_eq_mul]
  have hlim_eq : ∫ y, ψ y ∂gaussianReal 0 1 = ∫ y, gaussianPDFReal 0 1 y * ψ y := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]; simp [smul_eq_mul]
  rw [tendsto_congr' heq_ev, hlim_eq]
  let C : ℝ := M * (2 * Real.exp (x ^ 2 / 2))
  refine tendsto_integral_filter_of_dominated_convergence
    (bound := fun y ↦ C * gaussianPDFReal 0 2 y) ?_ ?_
    ((integrable_gaussianPDFReal 0 2).const_mul C) ?_
  · exact .of_forall fun _ ↦ ((measurable_gaussianPDFReal _ _).mul hψ).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with h hh
    refine .of_forall fun y ↦ ?_
    dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ y)]
    calc gaussianPDFReal (Real.exp (-h) * x) (ornsteinUhlenbeckVar 1 (Real.sqrt 2) h) y * |ψ y|
        ≤ (2 * Real.exp (x ^ 2 / 2) * gaussianPDFReal 0 2 y) * M :=
          mul_le_mul (gaussianPDFReal_ou_le_envelope hh x y) (hψ_bdd y) (abs_nonneg _)
            (mul_nonneg (by positivity) (gaussianPDFReal_nonneg 0 2 y))
      _ = C * gaussianPDFReal 0 2 y := by dsimp only [C]; ring
  · refine .of_forall fun y ↦ ?_
    have hm_lim : Tendsto (fun h : ℝ ↦ Real.exp (-h) * x) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using
        (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const x
    have hv_lim : Tendsto (fun h : ℝ ↦ (ornsteinUhlenbeckVar 1 (Real.sqrt 2) h : ℝ))
        atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
      have hev : (fun h : ℝ ↦ (ornsteinUhlenbeckVar 1 (Real.sqrt 2) h : ℝ)) =ᶠ[atTop]
          fun h : ℝ ↦ 1 - Real.exp (-2 * h) := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with h hh0
        rw [ornsteinUhlenbeckVar_std_eq h hh0, NNReal.coe_mk]
      rw [tendsto_congr' hev, NNReal.coe_one]
      simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id))
    have hpdf_lim : Tendsto
        (fun h : ℝ ↦ gaussianPDFReal (Real.exp (-h) * x) (ornsteinUhlenbeckVar 1 (Real.sqrt 2) h) y)
        atTop (𝓝 (gaussianPDFReal 0 1 y)) := by
      simp only [gaussianPDFReal_def]
      have h1 := ((tendsto_const_nhds.mul hv_lim).sqrt).inv₀
        (Real.sqrt_ne_zero'.mpr (show 0 < 2 * Real.pi * ((1 : ℝ≥0) : ℝ) by positivity))
      have h2 : Tendsto
          (fun h : ℝ ↦ Real.exp (-(y - Real.exp (-h) * x) ^ 2 /
            (2 * (ornsteinUhlenbeckVar 1 (Real.sqrt 2) h : ℝ))))
          atTop (𝓝 (Real.exp (-(y - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))))) :=
        Real.continuous_exp.continuousAt.tendsto.comp
          ((((tendsto_const_nhds.sub hm_lim).pow 2).neg).div
            (tendsto_const_nhds.mul hv_lim) (show (2 : ℝ) * ((1 : ℝ≥0) : ℝ) ≠ 0 by positivity))
      exact h1.mul h2
    exact hpdf_lim.mul_const (ψ y)

/-- **Strong mixing of stopped and shifted path functionals under `stationaryDoobOUPathLaw`**: for
bounded measurable `G H : C(ℝ≥0, ℝ) → ℝ` (`|G| ≤ M₁`, `|H| ≤ M₂`) and any stopping horizon
`s : ℝ≥0`, `∫ ω, G (pathStop s ω) * H (pathShift (s + h.toNNReal) ω) ∂stationaryDoobOUPathLaw`
converges as `h → ∞` to
`(∫ ω, G (pathStop s ω) ∂stationaryDoobOUPathLaw) * (∫ ω, H ω ∂stationaryDoobOUPathLaw)`. -/
theorem tendsto_integral_pathStop_mul_pathShift_stationaryDoobOUPathLaw (s : ℝ≥0)
    {G H : C(ℝ≥0, ℝ) → ℝ} {M₁ M₂ : ℝ} (hG : Measurable G) (hH : Measurable H)
    (hG_bdd : ∀ ω, |G ω| ≤ M₁) (hH_bdd : ∀ ω, |H ω| ≤ M₂) :
    Tendsto (fun h : ℝ ↦
        ∫ ω, G (pathStop s ω) * H (pathShift (s + h.toNNReal) ω) ∂stationaryDoobOUPathLaw)
      atTop
      (𝓝 ((∫ ω, G (pathStop s ω) ∂stationaryDoobOUPathLaw) *
        (∫ ω, H ω ∂stationaryDoobOUPathLaw))) := by
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans (hG_bdd 0)
  let ψ : ℝ → ℝ := fun y ↦ ∫ ω', H ω' ∂doobOUPathLaw y
  have hψ_meas : Measurable ψ := measurable_integral_doobOUPathLaw hH
  have hψ_bdd : ∀ y, |ψ y| ≤ M₂ := abs_integral_doobOUPathLaw_le hH_bdd
  have hψ_int_eq : ∫ y, ψ y ∂gaussianReal 0 1 = ∫ ω, H ω ∂stationaryDoobOUPathLaw :=
    (integral_stationaryDoobOUPathLaw hH hH_bdd).symm
  have hstep (h : ℝ) :
      ∫ ω, G (pathStop s ω) * H (pathShift (s + h.toNNReal) ω) ∂stationaryDoobOUPathLaw =
        ∫ ω, G (pathStop s ω) *
          ornsteinUhlenbeckSemigroup 1 0 (Real.sqrt 2) h.toNNReal ψ (ω s)
          ∂stationaryDoobOUPathLaw := by
    let G' : C(ℝ≥0, ℝ) → ℝ := fun ω ↦ G (pathStop s ω)
    have hstop_le (ω : C(ℝ≥0, ℝ)) : G' (pathStop (s + h.toNNReal) ω) = G (pathStop s ω) := by
      dsimp only [G']; rw [pathStop_pathStop, min_eq_left le_self_add]
    calc ∫ ω, G (pathStop s ω) * H (pathShift (s + h.toNNReal) ω) ∂stationaryDoobOUPathLaw
        = ∫ ω, G' (pathStop (s + h.toNNReal) ω) * H (pathShift (s + h.toNNReal) ω)
            ∂stationaryDoobOUPathLaw :=
          integral_congr_ae (.of_forall fun _ ↦ by dsimp only; rw [hstop_le])
      _ = ∫ ω, G (pathStop s ω) * ψ (ω (s + h.toNNReal)) ∂stationaryDoobOUPathLaw := by
          rw [markov_integral_stationaryDoobOUPathLaw (G := G') (s + h.toNNReal)
            (hG.comp (measurable_pathStop s)) hH (fun _ ↦ hG_bdd _) hH_bdd]
          exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only [ψ]; rw [hstop_le])
      _ = ∫ ω, G (pathStop s ω) * ψ (pathShift s ω h.toNNReal) ∂stationaryDoobOUPathLaw :=
          integral_congr_ae (.of_forall fun _ ↦ by dsimp only; rw [pathShift_apply, add_comm])
      _ = ∫ ω, G (pathStop s ω) * (∫ ω', ψ (ω' h.toNNReal) ∂doobOUPathLaw (ω s))
            ∂stationaryDoobOUPathLaw :=
          markov_integral_stationaryDoobOUPathLaw s hG
            (hψ_meas.comp (ContinuousMap.measurable_eval h.toNNReal)) hG_bdd (fun _ ↦ hψ_bdd _)
      _ = ∫ ω, G (pathStop s ω) *
            ornsteinUhlenbeckSemigroup 1 0 (Real.sqrt 2) h.toNNReal ψ (ω s)
            ∂stationaryDoobOUPathLaw := by
          refine integral_congr_ae (.of_forall fun ω ↦ ?_)
          dsimp only; congr 1
          rw [← integral_map (ContinuousMap.measurable_eval h.toNNReal).aemeasurable
              hψ_meas.aestronglyMeasurable,
            map_eval_doobOUPathLaw, ornsteinUhlenbeckSemigroup_apply]
  simp_rw [hstep, ← integral_mul_const]
  refine tendsto_integral_filter_of_norm_le_const ?_ ⟨M₁ * M₂, ?_⟩ ?_
  · refine .of_forall fun h ↦ ?_
    have hsemi_meas := (isBoundedMeasurable_ornsteinUhlenbeckSemigroup 1 0 (Real.sqrt 2)
      h.toNNReal ⟨hψ_meas, M₂, hψ_bdd⟩).measurable
    exact ((hG.comp (measurable_pathStop s)).mul
      (hsemi_meas.comp (ContinuousMap.measurable_eval s))).aestronglyMeasurable
  · refine .of_forall fun h ↦ .of_forall fun ω ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hG_bdd _)
      (abs_ornsteinUhlenbeckSemigroup_le 1 0 (Real.sqrt 2) h.toNNReal hψ_bdd (ω s))
      (abs_nonneg _) hM₁
  · refine .of_forall fun ω ↦ ?_
    rw [← hψ_int_eq]
    exact (tendsto_ornsteinUhlenbeckSemigroup_std_atTop hψ_meas hψ_bdd (ω s)).const_mul _

/-- For every `s : ℝ≥0`, `pathShift s` preserves `stationaryDoobOUPathLaw`. -/
theorem measurePreserving_pathShift_stationaryDoobOUPathLaw (s : ℝ≥0) :
    MeasurePreserving (pathShift s) stationaryDoobOUPathLaw stationaryDoobOUPathLaw := by
  refine ⟨measurable_pathShift s, ?_⟩
  have : IsProbabilityMeasure (stationaryDoobOUPathLaw.map (pathShift s)) :=
    ⟨by rw [Measure.map_apply (measurable_pathShift s) .univ, preimage_univ, measure_univ]⟩
  refine Measure.eq_iff_forall_finset_map_evalFinset_eq.mpr fun I ↦ ?_
  ext E hE
  have hpre_meas : MeasurableSet (ContinuousMap.evalFinset I ⁻¹' E) :=
    hE.preimage (ContinuousMap.measurable_evalFinset I)
  let H : C(ℝ≥0, ℝ) → ℝ := (ContinuousMap.evalFinset I ⁻¹' E).indicator 1
  have hH_meas : Measurable H := measurable_const.indicator hpre_meas
  have hH_bdd : ∀ ω, |H ω| ≤ 1 := fun ω ↦ by
    by_cases hω : ω ∈ ContinuousMap.evalFinset I ⁻¹' E <;> simp [H, hω]
  have hid := markov_integral_stationaryDoobOUPathLaw (G := fun _ ↦ (1 : ℝ)) (M₁ := 1) s
    measurable_const hH_meas (fun _ ↦ by norm_num) hH_bdd
  simp only [one_mul] at hid
  let ψ : ℝ → ℝ := fun y ↦ ∫ ω', H ω' ∂doobOUPathLaw y
  have hψ_meas : Measurable ψ := measurable_integral_doobOUPathLaw hH_meas
  have hmean : ∫ ω, ψ (ω s) ∂stationaryDoobOUPathLaw = ∫ ω, H ω ∂stationaryDoobOUPathLaw := by
    calc ∫ ω, ψ (ω s) ∂stationaryDoobOUPathLaw
        = ∫ y, ψ y ∂(stationaryDoobOUPathLaw.map (fun ω ↦ ω s)) :=
          (integral_map (ContinuousMap.measurable_eval s).aemeasurable
            hψ_meas.aestronglyMeasurable).symm
      _ = ∫ y, ψ y ∂gaussianReal 0 1 := by rw [map_eval_stationaryDoobOUPathLaw]
      _ = ∫ ω, H ω ∂stationaryDoobOUPathLaw :=
          (integral_stationaryDoobOUPathLaw hH_meas hH_bdd).symm
  have heq_real : (stationaryDoobOUPathLaw.map (pathShift s)).real
        (ContinuousMap.evalFinset I ⁻¹' E) =
      stationaryDoobOUPathLaw.real (ContinuousMap.evalFinset I ⁻¹' E) := by
    have hL : ∫ ω, H (pathShift s ω) ∂stationaryDoobOUPathLaw =
        (stationaryDoobOUPathLaw.map (pathShift s)).real (ContinuousMap.evalFinset I ⁻¹' E) := by
      rw [← integral_map (measurable_pathShift s).aemeasurable hH_meas.aestronglyMeasurable,
        integral_indicator_one hpre_meas]
    linarith [hid.trans hmean, integral_indicator_one (μ := stationaryDoobOUPathLaw) hpre_meas]
  rw [Measure.map_apply (ContinuousMap.measurable_evalFinset I) hE,
    Measure.map_apply (ContinuousMap.measurable_evalFinset I) hE]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp heq_real

/-- **Shift ergodicity of `stationaryDoobOUPathLaw`**: the continuous-time path-shift semiflow
`(t, ω) ↦ pathShift t.toNNReal ω` is ergodic with respect to `stationaryDoobOUPathLaw`. -/
theorem isErgodicSemiflow_doobOUPathLaw :
    MeasureTheory.IsErgodicSemiflow (fun (t : ℝ) (ω : C(ℝ≥0, ℝ)) ↦ pathShift t.toNNReal ω)
      stationaryDoobOUPathLaw := by
  rw [MeasureTheory.isErgodicSemiflow_iff]
  intro A hA hA_inv
  let H : C(ℝ≥0, ℝ) → ℝ := A.indicator 1
  have hH_meas : Measurable H := measurable_const.indicator hA
  have hH_bdd : ∀ ω, |H ω| ≤ 1 := fun ω ↦ by by_cases hω : ω ∈ A <;> simp [H, hω]
  have hH_shift (r : ℝ≥0) (ω : C(ℝ≥0, ℝ)) : H (pathShift r ω) = H ω := by
    have hr := hA_inv (r : ℝ) r.coe_nonneg
    simp only [Real.toNNReal_coe] at hr
    have hiff : pathShift r ω ∈ A ↔ ω ∈ A := by change ω ∈ pathShift r ⁻¹' A ↔ ω ∈ A; rw [hr]
    by_cases hω : ω ∈ A
    · simp [H, hω, hiff.mpr hω]
    · simp [H, hω, mt hiff.mp hω]
  have hrest_eq : stationaryDoobOUPathLaw.restrict A =
      (stationaryDoobOUPathLaw A) • stationaryDoobOUPathLaw := by
    refine Measure.eq_iff_forall_finset_map_evalFinset_eq.mpr fun I ↦ ?_
    ext E hE
    let s : ℝ≥0 := I.sup id
    let B : Set C(ℝ≥0, ℝ) := ContinuousMap.evalFinset I ⁻¹' E
    have hB_meas : MeasurableSet B := hE.preimage (ContinuousMap.measurable_evalFinset I)
    let G : C(ℝ≥0, ℝ) → ℝ := B.indicator 1
    have hG_meas : Measurable G := measurable_const.indicator hB_meas
    have hG_bdd : ∀ ω, |G ω| ≤ 1 := fun ω ↦ by by_cases hω : ω ∈ B <;> simp [G, hω]
    have hG_stop (ω : C(ℝ≥0, ℝ)) : G (pathStop s ω) = G ω := by
      have heval_eq : ContinuousMap.evalFinset I (pathStop s ω) = ContinuousMap.evalFinset I ω := by
        ext i; simp only [ContinuousMap.evalFinset_apply, pathStop_apply]
        exact congrArg ω (min_eq_left (Finset.le_sup (f := id) i.2))
      have hiff : pathStop s ω ∈ B ↔ ω ∈ B := by simp [B, heval_eq]
      by_cases hω : ω ∈ B
      · simp [G, hω, hiff.mpr hω]
      · simp [G, hω, mt hiff.mp hω]
    have hmix := tendsto_integral_pathStop_mul_pathShift_stationaryDoobOUPathLaw s
      hG_meas hH_meas hG_bdd hH_bdd
    have hconst : (fun h : ℝ ↦
          ∫ ω, G (pathStop s ω) * H (pathShift (s + h.toNNReal) ω) ∂stationaryDoobOUPathLaw) =
        fun _ : ℝ ↦ ∫ ω, G ω * H ω ∂stationaryDoobOUPathLaw := by
      ext h; exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; rw [hG_stop, hH_shift])
    rw [hconst] at hmix
    have hprod_eq := tendsto_nhds_unique tendsto_const_nhds hmix
    have hLHS : ∫ ω, G ω * H ω ∂stationaryDoobOUPathLaw =
        (stationaryDoobOUPathLaw.restrict A).real B := by
      have hGH : (fun ω ↦ G ω * H ω) = (B ∩ A).indicator 1 := by
        ext ω; by_cases hB : ω ∈ B <;> by_cases hA' : ω ∈ A <;> simp [G, H, hB, hA']
      rw [hGH, integral_indicator_one (hB_meas.inter hA), measureReal_def, measureReal_def,
        Measure.restrict_apply hB_meas]
    have hRHS_G : ∫ ω, G (pathStop s ω) ∂stationaryDoobOUPathLaw =
        stationaryDoobOUPathLaw.real B := by
      simp_rw [hG_stop]; exact integral_indicator_one hB_meas
    rw [hLHS, hRHS_G, integral_indicator_one hA] at hprod_eq
    rw [Measure.map_apply (ContinuousMap.measurable_evalFinset I) hE,
      Measure.map_apply (ContinuousMap.measurable_evalFinset I) hE, smul_apply, smul_eq_mul]
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul]
    change (stationaryDoobOUPathLaw.restrict A).real B =
      stationaryDoobOUPathLaw.real A * stationaryDoobOUPathLaw.real B
    linarith [hprod_eq]
  have heval_A : (stationaryDoobOUPathLaw.restrict A).real A =
      ((stationaryDoobOUPathLaw A) • stationaryDoobOUPathLaw).real A :=
    congrArg (fun μ : Measure C(ℝ≥0, ℝ) ↦ μ.real A) hrest_eq
  rw [measureReal_def, Measure.restrict_apply hA, inter_self, measureReal_def, smul_apply,
    smul_eq_mul, ENNReal.toReal_mul] at heval_A
  set p : ℝ := (stationaryDoobOUPathLaw A).toReal
  rcases mul_eq_zero.mp (show p * (p - 1) = 0 by linarith [heval_A]) with hp0 | hp1
  · exact Or.inl ((ENNReal.toReal_eq_zero_iff _).mp hp0 |>.resolve_right (measure_ne_top _ _))
  · right
    have hA1 : stationaryDoobOUPathLaw A = 1 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top stationaryDoobOUPathLaw A)]
      change ENNReal.ofReal p = 1
      rw [show p = 1 by linarith, ENNReal.ofReal_one]
    rw [prob_compl_eq_one_sub hA, hA1, tsub_self]

private lemma gaussianReal_Ioo_pos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a < b) :
    0 < gaussianReal m v (Ioo a b) := by
  have hsupp : (gaussianReal m v).support = univ := by
    rw [TauCeti.Probability.support_gaussianReal, ite_eq_right hv]
  let c : ℝ := (a + b) / 2
  have hc_mem : c ∈ (gaussianReal m v).support := by rw [hsupp]; trivial
  have hc_Ioo : c ∈ Ioo a b := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  exact (Measure.mem_support_iff_forall c).mp hc_mem (Ioo a b) (isOpen_Ioo.mem_nhds hc_Ioo)

/-- **Concrete sample-path non-constancy witness**: under `stationaryDoobOUPathLaw`, it is not true
that `2 + sin (ω 1) = 2 + sin (ω 0)` almost everywhere. -/
theorem not_ae_sin_eval_one_eq_eval_zero_doobOUPathLaw :
    ¬ (∀ᵐ ω ∂stationaryDoobOUPathLaw, 2 + Real.sin (ω 1) = 2 + Real.sin (ω 0)) := by
  intro hae
  let U : Set C(ℝ≥0, ℝ) :=
    {ω : C(ℝ≥0, ℝ) | |ω 0| < Real.pi / 6 ∧ Real.pi / 4 < ω 1 ∧ ω 1 < 3 * Real.pi / 4}
  have hU_meas : MeasurableSet U :=
    (measurableSet_lt (continuous_abs.measurable.comp (ContinuousMap.measurable_eval 0))
      measurable_const).inter
      ((measurableSet_lt measurable_const (ContinuousMap.measurable_eval 1)).inter
        (measurableSet_lt (ContinuousMap.measurable_eval 1) measurable_const))
  have hU_disj : U ⊆ {ω : C(ℝ≥0, ℝ) | 2 + Real.sin (ω 1) = 2 + Real.sin (ω 0)}ᶜ := by
    intro ω ⟨h0, h1_lo, h1_hi⟩ heq
    have heq' : 2 + Real.sin (ω 1) = 2 + Real.sin (ω 0) := heq
    have hpi : 0 < Real.pi := Real.pi_pos
    have h0_lt : Real.sin (ω 0) < 1 / 2 := by
      calc Real.sin (ω 0)
          < Real.sin (Real.pi / 6) := Real.sin_lt_sin_of_lt_of_le_pi_div_two
            (by linarith [(abs_lt.mp h0).1]) (by linarith) (abs_lt.mp h0).2
        _ = 1 / 2 := Real.sin_pi_div_six
    have hsqrt2_gt : (1 / 2 : ℝ) < Real.sqrt 2 / 2 := by
      linarith [Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one one_lt_two]
    have h1_gt : Real.sqrt 2 / 2 < Real.sin (ω 1) := by
      rcases le_or_gt (ω 1) (Real.pi / 2) with hle | hgt
      · exact Real.sin_pi_div_four ▸
          Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hle h1_lo
      · rw [← Real.sin_pi_sub (ω 1)]
        exact Real.sin_pi_div_four ▸
          Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    linarith
  have hU_zero : stationaryDoobOUPathLaw U = 0 := measure_mono_null hU_disj (ae_iff.mp hae)
  have hU_pos : 0 < stationaryDoobOUPathLaw U := by
    rw [stationaryDoobOUPathLaw_def,
      Measure.bind_apply hU_meas measurable_doobOUPathLaw.aemeasurable]
    let I₀ : Set ℝ := Ioo (-(Real.pi / 6)) (Real.pi / 6)
    let I₁ : Set ℝ := Ioo (Real.pi / 4) (3 * Real.pi / 4)
    have hslice (x : ℝ) (hx : x ∈ I₀) :
        doobOUPathLaw x U = ornsteinUhlenbeckKernel 1 0 (Real.sqrt 2) 1 x I₁ := by
      have hx_abs : |x| < Real.pi / 6 := abs_lt.mpr hx
      have hpre : doobOUPath x ⁻¹' U =
          doobOUPath x ⁻¹' ((fun ω : C(ℝ≥0, ℝ) ↦ ω 1) ⁻¹' I₁) := by ext w; simp [U, I₁, hx_abs]
      rw [doobOUPathLaw_apply x hU_meas, hpre,
        ← doobOUPathLaw_apply x (measurableSet_Ioo.preimage (ContinuousMap.measurable_eval 1)),
        ← Measure.map_apply (ContinuousMap.measurable_eval 1) measurableSet_Ioo,
        map_eval_doobOUPathLaw x 1, NNReal.coe_one]
    have hv1_ne : ornsteinUhlenbeckVar 1 (Real.sqrt 2) 1 ≠ 0 :=
      (ornsteinUhlenbeckVar_std_pos one_pos).ne'
    have hpos_x (x : ℝ) (hx : x ∈ I₀) : 0 < doobOUPathLaw x U := by
      rw [hslice x hx, ornsteinUhlenbeckKernel_apply]
      exact gaussianReal_Ioo_pos _ hv1_ne (by linarith [Real.pi_pos])
    have hI₀_pos : 0 < gaussianReal 0 1 I₀ :=
      gaussianReal_Ioo_pos 0 one_ne_zero (by linarith [Real.pi_pos])
    have hrestrict_pos : 0 < ∫⁻ x in I₀, doobOUPathLaw x U ∂gaussianReal 0 1 := by
      have hm_eval : Measurable (fun x : ℝ ↦ doobOUPathLaw x U) :=
        (Measure.measurable_coe hU_meas).comp measurable_doobOUPathLaw
      rw [lintegral_pos_iff_support hm_eval, Measure.restrict_apply' measurableSet_Ioo]
      exact hI₀_pos.trans_le
        (measure_mono (subset_inter (fun x hx ↦ (hpos_x x hx).ne') Subset.rfl))
    exact hrestrict_pos.trans_le (setLIntegral_le_lintegral I₀ _)
  exact hU_pos.ne' hU_zero

end MixingAndErgodicity

end PaperLib.ProbabilityTheory
