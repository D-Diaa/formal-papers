module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.Compactness.Compact
public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.Poincare.Potential
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Weighted Gagliardo--Nirenberg--Sobolev Inequality via Uncentered Measure Maximal Functions

This module develops the Pérez--Rela weighted Gagliardo--Nirenberg--Sobolev inequality for
compactly supported `C¹` functions on finite-dimensional real inner product spaces `E` of
dimension `n = Module.finrank ℝ E ≥ 2` under standard Lean axioms:

1. **Uncentered measure maximal function (`MeasureTheory.uncenteredMeasureMaximalFunction`)**:
   Defines `M_ν μ(x) = ⨆ (c : X) (r : ℝ) (_ : x ∈ Metric.ball c r), μ (ball c r) / ν (ball c r)`,
   establishes its defining upper/lower bounds, lower semicontinuity, Borel measurability,
   identification with `TauCeti.uncenteredMaximalFunction` when `μ = ν.withDensity w`, and
   vanishing of `μ {x}` when `M_ν μ(x) < ∞` and `ν (Metric.ball x r) → 0` as `r → 0⁺`.
2. **Hedberg Riesz-kernel bound for general measures**:
   Defines `MeasureTheory.oneStar n = n / (n - 1)` and `MeasureTheory.hedbergRieszKernelConst E`,
   and proves that for every measure `μ`, set `A : Set E`, and `y : E`,
   `∫⁻ x in A, ‖x - y‖ₑ ^ (1 - n) ∂μ ≤ C_H * μ A ^ (1 / n) * (M_vol μ y) ^ (1 / oneStar n)`.
3. **Pérez--Rela weighted Gagliardo--Nirenberg--Sobolev inequality**:
   Defines `MeasureTheory.weightedGagliardoNirenbergConst E` and proves for every locally finite
   measure `μ` and compactly supported `C¹` function `u : E → ℝ`,
   `(∫⁻ x, ‖u x‖ₑ ^ oneStar n ∂μ) ^ (1 / oneStar n) ≤`
   `C₁ * ∫⁻ y, ‖fderiv ℝ u y‖ₑ * (M_vol μ y) ^ (1 / oneStar n) ∂volume`,
   together with the finite Bochner `.toReal` version, the unweighted Lebesgue corollary,
   non-vacuous smooth bump witnesses for `volume` and `Measure.dirac 0`, and scaling sharpness.

## Main declarations

* `MeasureTheory.uncenteredMeasureMaximalFunction`,
  `MeasureTheory.setLAverage_measure_le_uncenteredMeasureMaximalFunction`,
  `MeasureTheory.lowerSemicontinuous_uncenteredMeasureMaximalFunction`,
  `MeasureTheory.measurable_uncenteredMeasureMaximalFunction`,
  `MeasureTheory.uncenteredMeasureMaximalFunction_withDensity`,
  `MeasureTheory.measure_singleton_eq_zero_of_uncenteredMeasureMaximalFunction_lt_top`.
* `MeasureTheory.oneStar`, `MeasureTheory.hedbergRieszKernelConst`,
  `MeasureTheory.setLIntegral_enorm_sub_rpow_le_hedberg`.
* `MeasureTheory.weightedGagliardoNirenbergConst`,
  `MeasureTheory.lintegral_rpow_oneStar_le_weightedGagliardoNirenbergConst`,
  `MeasureTheory.eLpNorm_oneStar_le_weightedGagliardoNirenbergConst`,
  `MeasureTheory.exists_gagliardoNirenberg_measureMaximalFunction_const`,
  `MeasureTheory.rpow_integral_abs_rpow_oneStar_le_weightedGagliardoNirenbergConst`,
  `MeasureTheory.lintegral_rpow_oneStar_volume_le`,
  `MeasureTheory.exists_gagliardoNirenberg_positive_witness`,
  `MeasureTheory.exists_dirac_gagliardoNirenberg_witness`,
  `MeasureTheory.not_gagliardoNirenberg_of_exponent_ne_oneStar`.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Uncentered Measure Maximal Function -/

section UncenteredMeasureMaximalFunction

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The **uncentered measure maximal function** of `μ` relative to `ν`:
the supremum of `μ (ball c r) / ν (ball c r)` over all open balls containing `x`. -/
def uncenteredMeasureMaximalFunction (ν μ : Measure X) (x : X) : ℝ≥0∞ :=
  ⨆ (c : X) (r : ℝ) (_ : x ∈ Metric.ball c r), μ (Metric.ball c r) / ν (Metric.ball c r)

/-- Definitional equality for `MeasureTheory.uncenteredMeasureMaximalFunction`. -/
theorem uncenteredMeasureMaximalFunction_def (ν μ : Measure X) (x : X) :
    uncenteredMeasureMaximalFunction ν μ x =
      ⨆ (c : X) (r : ℝ) (_ : x ∈ Metric.ball c r),
        μ (Metric.ball c r) / ν (Metric.ball c r) := by
  rfl

/-- Every ball ratio `μ (ball c r) / ν (ball c r)` on a ball containing `x` is bounded above by
`uncenteredMeasureMaximalFunction ν μ x`. -/
theorem setLAverage_measure_le_uncenteredMeasureMaximalFunction (ν μ : Measure X) {c x : X}
    {r : ℝ} (hx : x ∈ Metric.ball c r) :
    μ (Metric.ball c r) / ν (Metric.ball c r) ≤ uncenteredMeasureMaximalFunction ν μ x := by
  rw [uncenteredMeasureMaximalFunction_def]
  exact le_iSup₂_of_le c r
    (le_iSup (fun _ : x ∈ Metric.ball c r ↦ μ (Metric.ball c r) / ν (Metric.ball c r)) hx)

/-- Characterization of upper bounds for `uncenteredMeasureMaximalFunction`. -/
theorem uncenteredMeasureMaximalFunction_le_iff {ν μ : Measure X} {x : X} {a : ℝ≥0∞} :
    uncenteredMeasureMaximalFunction ν μ x ≤ a ↔
      ∀ c r, x ∈ Metric.ball c r → μ (Metric.ball c r) / ν (Metric.ball c r) ≤ a := by
  simp only [uncenteredMeasureMaximalFunction_def, iSup_le_iff]

/-- Introduction rule for upper bounds on `uncenteredMeasureMaximalFunction`. -/
theorem uncenteredMeasureMaximalFunction_le {ν μ : Measure X} {x : X} {a : ℝ≥0∞}
    (h : ∀ c r, x ∈ Metric.ball c r → μ (Metric.ball c r) / ν (Metric.ball c r) ≤ a) :
    uncenteredMeasureMaximalFunction ν μ x ≤ a :=
  uncenteredMeasureMaximalFunction_le_iff.2 h

/-- `t < uncenteredMeasureMaximalFunction ν μ x` holds if and only if the ratio exceeds `t` on
some open ball containing `x`. -/
theorem lt_uncenteredMeasureMaximalFunction_iff {ν μ : Measure X} {x : X} {t : ℝ≥0∞} :
    t < uncenteredMeasureMaximalFunction ν μ x ↔
      ∃ c r, x ∈ Metric.ball c r ∧ t < μ (Metric.ball c r) / ν (Metric.ball c r) := by
  simp only [uncenteredMeasureMaximalFunction_def, lt_iSup_iff, exists_prop]

/-- The uncentered measure maximal function of the zero measure is zero. -/
@[simp]
theorem uncenteredMeasureMaximalFunction_zero (ν : Measure X) (x : X) :
    uncenteredMeasureMaximalFunction ν (0 : Measure X) x = 0 := by
  simp [uncenteredMeasureMaximalFunction_def]

/-- Monotonicity of `uncenteredMeasureMaximalFunction` in the target measure `μ`. -/
theorem uncenteredMeasureMaximalFunction_mono (ν : Measure X) {μ₁ μ₂ : Measure X}
    (hμ : μ₁ ≤ μ₂) (x : X) :
    uncenteredMeasureMaximalFunction ν μ₁ x ≤ uncenteredMeasureMaximalFunction ν μ₂ x :=
  uncenteredMeasureMaximalFunction_le fun _ _ hx ↦
    (ENNReal.div_le_div_right (hμ _) _).trans
      (setLAverage_measure_le_uncenteredMeasureMaximalFunction ν μ₂ hx)

/-- The uncentered measure maximal function is lower semicontinuous. -/
theorem lowerSemicontinuous_uncenteredMeasureMaximalFunction (ν μ : Measure X) :
    LowerSemicontinuous (uncenteredMeasureMaximalFunction ν μ) := by
  intro x t ht
  obtain ⟨c, r, hx, hlt⟩ := lt_uncenteredMeasureMaximalFunction_iff.1 ht
  filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
  exact hlt.trans_le (setLAverage_measure_le_uncenteredMeasureMaximalFunction ν μ hz)

/-- The uncentered measure maximal function is Borel measurable when open sets are measurable. -/
@[fun_prop]
theorem measurable_uncenteredMeasureMaximalFunction [OpensMeasurableSpace X]
    (ν μ : Measure X) : Measurable (uncenteredMeasureMaximalFunction ν μ) :=
  (lowerSemicontinuous_uncenteredMeasureMaximalFunction ν μ).measurable

/-- When `μ = ν.withDensity w` under `[OpensMeasurableSpace X]`,
`uncenteredMeasureMaximalFunction ν (ν.withDensity w)` equals
`TauCeti.uncenteredMaximalFunction ν w`. -/
theorem uncenteredMeasureMaximalFunction_withDensity [OpensMeasurableSpace X]
    (ν : Measure X) (w : X → ℝ≥0∞) (x : X) :
    uncenteredMeasureMaximalFunction ν (ν.withDensity w) x =
      TauCeti.uncenteredMaximalFunction ν w x := by
  simp only [uncenteredMeasureMaximalFunction_def, TauCeti.uncenteredMaximalFunction_def,
    setLAverage_eq, eNorm_eq_self, withDensity_apply w measurableSet_ball]

/-- The self maximal function `uncenteredMeasureMaximalFunction ν ν x` is at most `1`. -/
theorem uncenteredMeasureMaximalFunction_self_le_one (ν : Measure X) (x : X) :
    uncenteredMeasureMaximalFunction ν ν x ≤ 1 :=
  uncenteredMeasureMaximalFunction_le fun _ _ _ ↦ ENNReal.div_self_le_one

/-- For an open-positive, locally finite measure `ν`, `uncenteredMeasureMaximalFunction ν ν x = 1`
everywhere. -/
@[simp]
theorem uncenteredMeasureMaximalFunction_self (ν : Measure X) [ν.IsOpenPosMeasure]
    [IsLocallyFiniteMeasure ν] (x : X) :
    uncenteredMeasureMaximalFunction ν ν x = 1 := by
  refine le_antisymm (uncenteredMeasureMaximalFunction_self_le_one ν x) ?_
  obtain ⟨r, hr, hfin⟩ := (ν.finiteAt_nhds x).exists_mem_basis Metric.nhds_basis_ball
  have hpos : ν (Metric.ball x r) ≠ 0 := (Metric.measure_ball_pos ν x hr).ne'
  calc (1 : ℝ≥0∞) = ν (Metric.ball x r) / ν (Metric.ball x r) :=
        (ENNReal.div_self hpos hfin.ne).symm
    _ ≤ uncenteredMeasureMaximalFunction ν ν x :=
        setLAverage_measure_le_uncenteredMeasureMaximalFunction ν ν (Metric.mem_ball_self hr)

/-- On a ball containing `x` of positive finite `ν`-measure, `μ (ball c r)` is at most
`ν (ball c r) * uncenteredMeasureMaximalFunction ν μ x`. -/
theorem measure_ball_le_mul_uncenteredMeasureMaximalFunction {ν μ : Measure X} {c x : X}
    {r : ℝ} (hx : x ∈ Metric.ball c r) (hν₀ : ν (Metric.ball c r) ≠ 0)
    (hν_top : ν (Metric.ball c r) ≠ ∞) :
    μ (Metric.ball c r) ≤ ν (Metric.ball c r) * uncenteredMeasureMaximalFunction ν μ x := by
  rw [mul_comm]
  exact (ENNReal.div_le_iff hν₀ hν_top).1
    (setLAverage_measure_le_uncenteredMeasureMaximalFunction ν μ hx)

/-- On a ball containing `x` of finite `ν`-measure, if `uncenteredMeasureMaximalFunction ν μ x`
is finite, then `μ (ball c r) ≤ ν (ball c r) * uncenteredMeasureMaximalFunction ν μ x`. -/
theorem measure_ball_le_mul_uncenteredMeasureMaximalFunction_of_ne_top {ν μ : Measure X}
    {c x : X} {r : ℝ} (hx : x ∈ Metric.ball c r) (hν_top : ν (Metric.ball c r) ≠ ∞)
    (hM : uncenteredMeasureMaximalFunction ν μ x ≠ ∞) :
    μ (Metric.ball c r) ≤ ν (Metric.ball c r) * uncenteredMeasureMaximalFunction ν μ x := by
  rcases eq_or_ne (ν (Metric.ball c r)) 0 with hν₀ | hν₀
  · have hle := setLAverage_measure_le_uncenteredMeasureMaximalFunction ν μ hx
    rw [hν₀] at hle
    by_cases hμ₀ : μ (Metric.ball c r) = 0
    · simp [hμ₀]
    · rw [ENNReal.div_zero hμ₀] at hle
      exact absurd (top_le_iff.1 hle) hM
  · exact measure_ball_le_mul_uncenteredMeasureMaximalFunction hx hν₀ hν_top

/-- If `uncenteredMeasureMaximalFunction ν μ x < ∞` and `ν (Metric.ball x r) → 0` as `r → 0⁺`,
then `μ {x} = 0`. -/
theorem measure_singleton_eq_zero_of_uncenteredMeasureMaximalFunction_lt_top {ν μ : Measure X}
    {x : X} (hν : Tendsto (fun r : ℝ ↦ ν (Metric.ball x r)) (𝓝[>] 0) (𝓝 0))
    (hM : uncenteredMeasureMaximalFunction ν μ x < ∞) : μ {x} = 0 := by
  have hev_le : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      μ {x} ≤ ν (Metric.ball x r) * uncenteredMeasureMaximalFunction ν μ x := by
    filter_upwards [hν.eventually (gt_mem_nhds ENNReal.zero_lt_top),
      self_mem_nhdsWithin] with r hr_top hr_pos
    exact (measure_mono (Set.singleton_subset_iff.2 (Metric.mem_ball_self hr_pos))).trans
      (measure_ball_le_mul_uncenteredMeasureMaximalFunction_of_ne_top
        (Metric.mem_ball_self hr_pos) hr_top.ne hM.ne)
  have hlim : Tendsto (fun r : ℝ ↦ ν (Metric.ball x r) * uncenteredMeasureMaximalFunction ν μ x)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hν (Or.inr hM.ne)
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hlim hev_le) bot_le

end UncenteredMeasureMaximalFunction

section HaarMaximal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma addHaar_ball_tendsto_zero [Nontrivial E] (ν : Measure E) [ν.IsAddHaarMeasure]
    (x : E) : Tendsto (fun r : ℝ ↦ ν (Metric.ball x r)) (𝓝[>] 0) (𝓝 0) := by
  have hpos : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hball : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ν (Metric.ball x r) = ENNReal.ofReal (r ^ Module.finrank ℝ E) * ν (Metric.ball 0 1) :=
    Filter.Eventually.mono self_mem_nhdsWithin fun r (hr : 0 < r) ↦
      Measure.addHaar_ball_of_pos ν x hr
  have hpow : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (r ^ Module.finrank ℝ E))
      (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun r : ℝ ↦ r ^ Module.finrank ℝ E) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_pow hpos.ne'] using
        ((continuous_pow (Module.finrank ℝ E)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h0
  have hlim : Tendsto
      (fun r : ℝ ↦ ENNReal.ofReal (r ^ Module.finrank ℝ E) * ν (Metric.ball 0 1))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hpow (Or.inr measure_ball_lt_top.ne)
  exact hlim.congr' (hball.mono fun _ h ↦ h.symm)

/-- If `uncenteredMeasureMaximalFunction ν μ x < ∞` for an additive Haar measure `ν` on a
nontrivial finite-dimensional space `E`, then `μ {x} = 0`. -/
theorem measure_singleton_eq_zero_of_uncenteredMeasureMaximalFunction_lt_top_of_isAddHaarMeasure
    [Nontrivial E] (ν μ : Measure E) [ν.IsAddHaarMeasure] {x : E}
    (hM : uncenteredMeasureMaximalFunction ν μ x < ∞) : μ {x} = 0 :=
  measure_singleton_eq_zero_of_uncenteredMeasureMaximalFunction_lt_top
    (addHaar_ball_tendsto_zero ν x) hM

omit [BorelSpace E] in
/-- If `uncenteredMeasureMaximalFunction ν μ y = 0` at a single point `y` for an additive Haar
measure `ν` on a finite-dimensional real normed space `E`, then `μ = 0`. -/
theorem measure_eq_zero_of_uncenteredMeasureMaximalFunction_eq_zero (ν μ : Measure E)
    [ν.IsAddHaarMeasure] {y : E} (hy : uncenteredMeasureMaximalFunction ν μ y = 0) :
    μ = 0 := by
  have hnull : ∀ k : ℕ, μ (Metric.ball y ((k : ℝ) + 1)) = 0 := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hrat : μ (Metric.ball y ((k : ℝ) + 1)) / ν (Metric.ball y ((k : ℝ) + 1)) = 0 :=
      le_antisymm
        ((setLAverage_measure_le_uncenteredMeasureMaximalFunction ν μ
          (Metric.mem_ball_self hk)).trans_eq hy)
        zero_le
    rw [ENNReal.div_eq_zero_iff] at hrat
    exact hrat.resolve_right measure_ball_lt_top.ne
  rw [← Measure.measure_univ_eq_zero, ← Metric.iUnion_ball_nat_succ y]
  exact measure_iUnion_null hnull

end HaarMaximal

/-! ### 2. Hedberg Riesz-Kernel Bound for General Measures -/

section HedbergRieszKernel

/-- The Sobolev conjugate exponent `1* = n / (n - 1)` in dimension `n`. -/
def oneStar (n : ℕ) : ℝ := (n : ℝ) / ((n : ℝ) - 1)

/-- Definitional equality for `MeasureTheory.oneStar`. -/
theorem oneStar_def (n : ℕ) : oneStar n = (n : ℝ) / ((n : ℝ) - 1) := by rfl

/-- For `2 ≤ n`, `0 < oneStar n`. -/
theorem oneStar_pos {n : ℕ} (hn : 2 ≤ n) : 0 < oneStar n := by
  rw [oneStar_def]; have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact div_pos (by linarith) (by linarith)

/-- For `2 ≤ n`, `1 < oneStar n`. -/
theorem one_lt_oneStar {n : ℕ} (hn : 2 ≤ n) : 1 < oneStar n := by
  rw [oneStar_def]; have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [one_lt_div (by linarith)]; linarith

/-- `1 / oneStar n = (n - 1) / n`. -/
theorem one_div_oneStar (n : ℕ) : 1 / oneStar n = ((n : ℝ) - 1) / (n : ℝ) := by
  rw [oneStar_def, one_div_div]

/-- For `2 ≤ n`, `1 / n + 1 / oneStar n = 1`. -/
theorem one_div_add_one_div_oneStar {n : ℕ} (hn : 2 ≤ n) :
    1 / (n : ℝ) + 1 / oneStar n = 1 := by
  rw [one_div_oneStar]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp [hn0]; ring

/-- Explicit Hedberg dimensional constant `1 + 2 ^ n * volume (ball 0 1)` on `E`. -/
def hedbergRieszKernelConst (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ℝ≥0 :=
  1 + (2 : ℝ≥0) ^ Module.finrank ℝ E * (volume (Metric.ball (0 : E) 1)).toNNReal

/-- Definitional equality for `MeasureTheory.hedbergRieszKernelConst`. -/
theorem hedbergRieszKernelConst_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    hedbergRieszKernelConst E =
      1 + (2 : ℝ≥0) ^ Module.finrank ℝ E * (volume (Metric.ball (0 : E) 1)).toNNReal := by
  rfl

/-- `hedbergRieszKernelConst E` is strictly positive. -/
theorem hedbergRieszKernelConst_pos (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    0 < hedbergRieszKernelConst E := by
  rw [hedbergRieszKernelConst_def]
  positivity

/-- Explicit gamma-function form of `hedbergRieszKernelConst E` on nontrivial `E`, via
`InnerProductSpace.volume_ball`. -/
theorem coe_hedbergRieszKernelConst (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    (hedbergRieszKernelConst E : ℝ) =
      1 + (2 : ℝ) ^ Module.finrank ℝ E *
        (√Real.pi ^ Module.finrank ℝ E / Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 + 1)) := by
  have hvol : (volume (Metric.ball (0 : E) 1)).toReal =
      √Real.pi ^ Module.finrank ℝ E / Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 + 1) := by
    rw [InnerProductSpace.volume_ball (0 : E) 1, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity)]
  rw [hedbergRieszKernelConst_def, NNReal.coe_add, NNReal.coe_one, NNReal.coe_mul,
    NNReal.coe_pow, NNReal.coe_ofNat, ENNReal.coe_toNNReal_eq_toReal, hvol]

private lemma ball_diff_singleton_subset_dyadic_shells {E : Type*} [MetricSpace E]
    (y : E) {R : ℝ} (hR : 0 < R) :
    Metric.ball y R \ {y} ⊆
      ⋃ j : ℕ, Metric.ball y ((2 : ℝ)⁻¹ ^ j * R) \ Metric.ball y ((2 : ℝ)⁻¹ ^ (j + 1) * R) := by
  intro x hx
  have hdist_pos : 0 < dist x y := dist_pos.2 hx.2
  have hratio_pos : 0 < dist x y / R := div_pos hdist_pos hR
  have hratio_lt : dist x y / R < 1 := (div_lt_one hR).2 (Metric.mem_ball.1 hx.1)
  have hex : ∃ m : ℕ, (2 : ℝ)⁻¹ ^ m ≤ dist x y / R :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).eventually_le_const
      hratio_pos).exists
  classical
  let m := Nat.find hex
  have hm_le : (2 : ℝ)⁻¹ ^ m ≤ dist x y / R := Nat.find_spec hex
  have hm_ne : m ≠ 0 := fun hm0 ↦ hratio_lt.not_ge (by simpa [m, hm0] using hm_le)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  rw [hj] at hm_le
  have hj_lt : dist x y / R < (2 : ℝ)⁻¹ ^ j :=
    lt_of_not_ge (Nat.find_min hex (by omega : j < m))
  refine Set.mem_iUnion.2 ⟨j, Metric.mem_ball.2 ((div_lt_iff₀ hR).1 hj_lt), fun hmem ↦ ?_⟩
  exact ((le_div_iff₀ hR).1 hm_le).not_gt (Metric.mem_ball.1 hmem)

/-- **Hedberg Riesz-kernel bound for general measures.** On a finite-dimensional real inner
product space `E` of dimension `n = Module.finrank ℝ E ≥ 2`, for every measure `μ : Measure E`,
every set `A : Set E`, and every point `y : E`,
`∫⁻ x in A, ‖x - y‖ₑ ^ (1 - n) ∂μ ≤ C_H * μ A ^ (1 / n) * (M_vol μ y) ^ (1 / oneStar n)`. -/
theorem setLIntegral_enorm_sub_rpow_le_hedberg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hn : 2 ≤ Module.finrank ℝ E) (μ : Measure E) (A : Set E) (y : E) :
    ∫⁻ x in A, ‖x - y‖ₑ ^ (1 - (Module.finrank ℝ E : ℝ)) ∂μ ≤
      (hedbergRieszKernelConst E : ℝ≥0∞) * μ A ^ (1 / (Module.finrank ℝ E : ℝ)) *
        uncenteredMeasureMaximalFunction volume μ y ^ (1 / oneStar (Module.finrank ℝ E)) := by
  set n : ℕ := Module.finrank ℝ E
  set M : ℝ≥0∞ := uncenteredMeasureMaximalFunction volume μ y
  have hn_pos : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
  have h1n_pos : 0 < 1 / (n : ℝ) := one_div_pos.2 hn_real_pos
  have h1star_pos : 0 < 1 / oneStar n := one_div_pos.2 (oneStar_pos hn)
  have hC_pos : (hedbergRieszKernelConst E : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.2 (hedbergRieszKernelConst_pos E).ne'
  have hNontriv : Nontrivial E := Module.nontrivial_of_finrank_pos hn_pos
  rcases eq_or_ne (μ A) 0 with hA0 | hA0
  · rw [setLIntegral_measure_zero _ _ hA0]; exact zero_le
  rcases eq_or_ne M 0 with hM0 | hM0
  · exfalso
    exact hA0 (by
      rw [measure_eq_zero_of_uncenteredMeasureMaximalFunction_eq_zero volume μ hM0]; simp)
  rcases eq_or_ne (μ A) ∞ with hAtop | hAtop
  · have hMrpow : M ^ (1 / oneStar n) ≠ 0 := by
      rcases eq_or_ne M ∞ with hMt | hMt
      · rw [hMt, ENNReal.top_rpow_of_pos h1star_pos]; simp
      · exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 hM0) hMt).ne'
    rw [hAtop, ENNReal.top_rpow_of_pos h1n_pos, ENNReal.mul_top hC_pos, ENNReal.top_mul hMrpow]
    exact le_top
  rcases eq_or_ne M ∞ with hMtop | hMtop
  · rw [hMtop, ENNReal.top_rpow_of_pos h1star_pos,
      ENNReal.mul_top (mul_ne_zero hC_pos (ENNReal.rpow_pos (pos_iff_ne_zero.2 hA0) hAtop).ne')]
    exact le_top
  have hsing : μ {y} = 0 :=
    measure_singleton_eq_zero_of_uncenteredMeasureMaximalFunction_lt_top_of_isAddHaarMeasure
      volume μ (lt_top_iff_ne_top.2 hMtop)
  have hμA_pos : 0 < (μ A).toReal := ENNReal.toReal_pos hA0 hAtop
  have hM_pos : 0 < M.toReal := ENNReal.toReal_pos hM0 hMtop
  let R : ℝ := ((μ A).toReal / M.toReal) ^ (1 / (n : ℝ))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hμA_pos hM_pos) _
  have hR_pow : R ^ n = (μ A).toReal / M.toReal := by
    dsimp only [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hn_real_pos.ne',
      Real.rpow_one]
  have h1_sub_n_le : 1 - (n : ℝ) ≤ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hR_M : ENNReal.ofReal R * M = μ A ^ (1 / (n : ℝ)) * M ^ (1 / oneStar n) := by
    have hEq : R * M.toReal = (μ A).toReal ^ (1 / (n : ℝ)) * M.toReal ^ (1 / oneStar n) := by
      have h1 : (1 : ℝ) - 1 / (n : ℝ) = 1 / oneStar n := by
        rw [one_div_oneStar]; field_simp [hn_real_pos.ne']
      calc R * M.toReal
          = ((μ A).toReal ^ (1 / (n : ℝ)) / M.toReal ^ (1 / (n : ℝ))) * M.toReal := by
            dsimp only [R]; rw [Real.div_rpow hμA_pos.le hM_pos.le]
        _ = (μ A).toReal ^ (1 / (n : ℝ)) *
              (M.toReal ^ (1 : ℝ) * M.toReal ^ (-(1 / (n : ℝ)))) := by
            rw [Real.rpow_one, Real.rpow_neg hM_pos.le]; ring
        _ = (μ A).toReal ^ (1 / (n : ℝ)) * M.toReal ^ (1 / oneStar n) := by
            rw [← Real.rpow_add hM_pos, ← sub_eq_add_neg, h1]
    rw [← ENNReal.ofReal_toReal hMtop, ← ENNReal.ofReal_mul hR_pos.le, hEq,
      ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos hμA_pos,
      ← ENNReal.ofReal_rpow_of_pos hM_pos, ENNReal.ofReal_toReal hAtop,
      ENNReal.ofReal_toReal hMtop]
  have hbalance : ENNReal.ofReal (R ^ (1 - (n : ℝ))) * μ A = ENNReal.ofReal R * M := by
    have hEq : R ^ (1 - (n : ℝ)) * (μ A).toReal = R * M.toReal := by
      calc R ^ (1 - (n : ℝ)) * (μ A).toReal
          = (R ^ (1 : ℝ) * R ^ (-(n : ℝ))) * (μ A).toReal := by
            rw [← Real.rpow_add hR_pos, ← sub_eq_add_neg]
        _ = R * ((R ^ n)⁻¹ * (μ A).toReal) := by
            rw [Real.rpow_one, Real.rpow_neg hR_pos.le, Real.rpow_natCast, mul_assoc]
        _ = R * M.toReal := by rw [hR_pow, inv_div]; field_simp [hμA_pos.ne']
    rw [← ENNReal.ofReal_toReal hAtop, ← ENNReal.ofReal_toReal hMtop,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hR_pos.le _), ← ENNReal.ofReal_mul hR_pos.le, hEq]
  have h_outer : ∫⁻ x in A \ Metric.ball y R, ‖x - y‖ₑ ^ (1 - (n : ℝ)) ∂μ ≤
      ENNReal.ofReal R * M := by
    have hae : ∀ᵐ x ∂μ.restrict (A \ Metric.ball y R),
        ‖x - y‖ₑ ^ (1 - (n : ℝ)) ≤ ENNReal.ofReal (R ^ (1 - (n : ℝ))) := by
      refine ae_mono (Measure.restrict_mono (s := A \ Metric.ball y R) (s' := (Metric.ball y R)ᶜ)
          (fun _ hx ↦ hx.2) le_rfl)
        (ae_restrict_of_forall_mem measurableSet_ball.compl fun x hx ↦ ?_)
      have hRx : R ≤ ‖x - y‖ := by
        simpa only [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt] using hx
      rw [← ENNReal.ofReal_rpow_of_pos hR_pos, ← ofReal_norm]
      exact ENNReal.rpow_le_rpow_of_nonpos (ENNReal.ofReal_le_ofReal hRx) h1_sub_n_le
    calc ∫⁻ x in A \ Metric.ball y R, ‖x - y‖ₑ ^ (1 - (n : ℝ)) ∂μ
        ≤ ∫⁻ _ in A \ Metric.ball y R, ENNReal.ofReal (R ^ (1 - (n : ℝ))) ∂μ :=
          lintegral_mono_ae hae
      _ = ENNReal.ofReal (R ^ (1 - (n : ℝ))) * μ (A \ Metric.ball y R) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (R ^ (1 - (n : ℝ))) * μ A := by gcongr; exact Set.sdiff_subset
      _ = ENNReal.ofReal R * M := hbalance
  let ω : ℝ≥0 := (volume (Metric.ball (0 : E) 1)).toNNReal
  have hω_eq : (ω : ℝ≥0∞) = volume (Metric.ball (0 : E) 1) :=
    ENNReal.coe_toNNReal measure_ball_lt_top.ne
  have h_shell : ∀ j : ℕ,
      ∫⁻ x in Metric.ball y ((2 : ℝ)⁻¹ ^ j * R) \ Metric.ball y ((2 : ℝ)⁻¹ ^ (j + 1) * R),
          ‖x - y‖ₑ ^ (1 - (n : ℝ)) ∂μ ≤
        (2 : ℝ≥0∞) ^ (n - 1) * (ω : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ j * (ENNReal.ofReal R * M) := by
    intro j
    set rj : ℝ := (2 : ℝ)⁻¹ ^ j * R
    set rj1 : ℝ := (2 : ℝ)⁻¹ ^ (j + 1) * R
    have hrj_pos : 0 < rj := by positivity
    have hrj1_pos : 0 < rj1 := by positivity
    have hkern : ∀ x ∈ Metric.ball y rj \ Metric.ball y rj1,
        ‖x - y‖ₑ ^ (1 - (n : ℝ)) ≤ ENNReal.ofReal (rj1 ^ (1 - (n : ℝ))) := fun x hx ↦ by
      have hle : rj1 ≤ ‖x - y‖ := by
        simpa only [Metric.mem_ball, dist_eq_norm, not_lt] using hx.2
      rw [← ENNReal.ofReal_rpow_of_pos hrj1_pos, ← ofReal_norm]
      exact ENNReal.rpow_le_rpow_of_nonpos (ENNReal.ofReal_le_ofReal hle) h1_sub_n_le
    have hμball : μ (Metric.ball y rj) ≤ ENNReal.ofReal (rj ^ n) * (ω : ℝ≥0∞) * M := by
      rw [hω_eq, show ENNReal.ofReal (rj ^ n) * volume (Metric.ball (0 : E) 1) =
        volume (Metric.ball y rj) from (Measure.addHaar_ball_of_pos volume y hrj_pos).symm]
      exact measure_ball_le_mul_uncenteredMeasureMaximalFunction_of_ne_top
        (Metric.mem_ball_self hrj_pos) measure_ball_lt_top.ne hMtop
    have hpow_alg : ENNReal.ofReal (rj1 ^ (1 - (n : ℝ))) * ENNReal.ofReal (rj ^ n) =
        (2 : ℝ≥0∞) ^ (n - 1) * (2 : ℝ≥0∞)⁻¹ ^ j * ENNReal.ofReal R := by
      have hrj1_eq : rj1 = 2⁻¹ * rj := by dsimp only [rj, rj1]; rw [pow_succ']; ring
      have hreal : rj1 ^ (1 - (n : ℝ)) * rj ^ n = (2 : ℝ) ^ (n - 1) * (2 : ℝ)⁻¹ ^ j * R := by
        rw [hrj1_eq, Real.mul_rpow (by positivity) hrj_pos.le, Real.inv_rpow zero_le_two,
          ← Real.rpow_neg zero_le_two, neg_sub, mul_assoc, ← Real.rpow_natCast rj n,
          ← Real.rpow_add hrj_pos, show 1 - (n : ℝ) + (n : ℝ) = 1 by ring, Real.rpow_one,
          show (2 : ℝ) ^ ((n : ℝ) - 1) = (2 : ℝ) ^ (n - 1) by
            rw [← Real.rpow_natCast (2 : ℝ) (n - 1), Nat.cast_sub (by omega), Nat.cast_one]]
        dsimp only [rj]; ring
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hrj1_pos.le _), hreal,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    calc ∫⁻ x in Metric.ball y rj \ Metric.ball y rj1, ‖x - y‖ₑ ^ (1 - (n : ℝ)) ∂μ
        ≤ ∫⁻ _ in Metric.ball y rj \ Metric.ball y rj1, ENNReal.ofReal (rj1 ^ (1 - (n : ℝ))) ∂μ :=
          setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hkern
      _ = ENNReal.ofReal (rj1 ^ (1 - (n : ℝ))) * μ (Metric.ball y rj \ Metric.ball y rj1) :=
          setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (rj1 ^ (1 - (n : ℝ))) * (ENNReal.ofReal (rj ^ n) * (ω : ℝ≥0∞) * M) :=
          mul_le_mul_right ((measure_mono Set.sdiff_subset).trans hμball) _
      _ = _ := by
          rw [← mul_assoc (ENNReal.ofReal (rj1 ^ (1 - (n : ℝ)))),
            ← mul_assoc (ENNReal.ofReal (rj1 ^ (1 - (n : ℝ)))), hpow_alg]; ring
  have h_ae_diff : (Metric.ball y R \ {y} : Set E) =ᵐ[μ] Metric.ball y R := by
    rw [ae_eq_set]
    exact ⟨measure_mono_null (fun _ hx ↦ (hx.2 hx.1.1).elim) hsing,
      measure_mono_null (fun x hx ↦ by by_contra hne; exact hx.2 ⟨hx.1, hne⟩) hsing⟩
  have h_geom : (∑' j : ℕ, (2 : ℝ≥0∞)⁻¹ ^ j) = 2 := by rw [ENNReal.tsum_geometric]; norm_num
  have h_inner : ∫⁻ x in A ∩ Metric.ball y R, ‖x - y‖ₑ ^ (1 - (n : ℝ)) ∂μ ≤
      (2 : ℝ≥0∞) ^ n * (ω : ℝ≥0∞) * (ENNReal.ofReal R * M) := by
    calc ∫⁻ x in A ∩ Metric.ball y R, ‖x - y‖ₑ ^ (1 - (n : ℝ)) ∂μ
        ≤ ∫⁻ x in Metric.ball y R, ‖x - y‖ₑ ^ (1 - (n : ℝ)) ∂μ :=
          lintegral_mono_set Set.inter_subset_right
      _ = ∫⁻ x in Metric.ball y R \ {y}, ‖x - y‖ₑ ^ (1 - (n : ℝ)) ∂μ :=
          (setLIntegral_congr h_ae_diff).symm
      _ ≤ ∫⁻ x in ⋃ j : ℕ, Metric.ball y ((2 : ℝ)⁻¹ ^ j * R) \
              Metric.ball y ((2 : ℝ)⁻¹ ^ (j + 1) * R), ‖x - y‖ₑ ^ (1 - (n : ℝ)) ∂μ :=
          lintegral_mono_set (ball_diff_singleton_subset_dyadic_shells y hR_pos)
      _ ≤ ∑' j : ℕ, ∫⁻ x in Metric.ball y ((2 : ℝ)⁻¹ ^ j * R) \
              Metric.ball y ((2 : ℝ)⁻¹ ^ (j + 1) * R), ‖x - y‖ₑ ^ (1 - (n : ℝ)) ∂μ :=
          lintegral_iUnion_le _ _
      _ ≤ ∑' j : ℕ,
            ((2 : ℝ≥0∞) ^ (n - 1) * (ω : ℝ≥0∞) * (ENNReal.ofReal R * M)) * (2 : ℝ≥0∞)⁻¹ ^ j :=
          tsum_le_tsum fun j ↦ (h_shell j).trans_eq (by ring)
      _ = (2 : ℝ≥0∞) ^ n * (ω : ℝ≥0∞) * (ENNReal.ofReal R * M) := by
          rw [ENNReal.tsum_mul_left, h_geom, show (2 : ℝ≥0∞) ^ n = (2 : ℝ≥0∞) ^ (n - 1) * 2 by
            conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]]; ring
  calc ∫⁻ x in A, ‖x - y‖ₑ ^ (1 - (n : ℝ)) ∂μ
      = ∫⁻ x in A ∩ Metric.ball y R, ‖x - y‖ₑ ^ (1 - (n : ℝ)) ∂μ +
          ∫⁻ x in A \ Metric.ball y R, ‖x - y‖ₑ ^ (1 - (n : ℝ)) ∂μ :=
        (lintegral_inter_add_sdiff _ _ measurableSet_ball).symm
    _ ≤ (2 : ℝ≥0∞) ^ n * (ω : ℝ≥0∞) * (ENNReal.ofReal R * M) + 1 * (ENNReal.ofReal R * M) := by
        simpa only [one_mul] using add_le_add h_inner h_outer
    _ = (hedbergRieszKernelConst E : ℝ≥0∞) * μ A ^ (1 / (n : ℝ)) * M ^ (1 / oneStar n) := by
        rw [hR_M, hedbergRieszKernelConst_def]; push_cast; ring

end HedbergRieszKernel

/-! ### 3. Pérez--Rela Weighted Gagliardo--Nirenberg--Sobolev Inequality -/

section WeightedGNS

/-- Explicit dimensional constant for the Pérez--Rela weighted Gagliardo--Nirenberg--Sobolev
inequality on `E`:
`128 * hedbergRieszKernelConst E / (Module.finrank ℝ E * volume.toNNReal (ball 0 1))`. -/
def weightedGagliardoNirenbergConst (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ℝ≥0 :=
  128 * hedbergRieszKernelConst E /
    ((Module.finrank ℝ E : ℝ≥0) * (volume (Metric.ball (0 : E) 1)).toNNReal)

/-- Definitional equality for `MeasureTheory.weightedGagliardoNirenbergConst`. -/
theorem weightedGagliardoNirenbergConst_def (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    weightedGagliardoNirenbergConst E =
      128 * hedbergRieszKernelConst E /
        ((Module.finrank ℝ E : ℝ≥0) * (volume (Metric.ball (0 : E) 1)).toNNReal) := by
  rfl

/-- `weightedGagliardoNirenbergConst E` is strictly positive whenever `0 < Module.finrank ℝ E`. -/
theorem weightedGagliardoNirenbergConst_pos (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hn : 0 < Module.finrank ℝ E) : 0 < weightedGagliardoNirenbergConst E := by
  have hNontriv : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  have hvol_pos : 0 < (volume (Metric.ball (0 : E) 1)).toNNReal := by
    rw [ENNReal.toNNReal_pos_iff]
    exact ⟨Metric.measure_ball_pos volume 0 zero_lt_one, measure_ball_lt_top⟩
  rw [weightedGagliardoNirenbergConst_def]
  exact div_pos (mul_pos (by positivity) (hedbergRieszKernelConst_pos E))
    (mul_pos (by exact_mod_cast hn) hvol_pos)

/-- Explicit gamma-function form of `weightedGagliardoNirenbergConst E` on nontrivial `E`. -/
theorem coe_weightedGagliardoNirenbergConst (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] :
    (weightedGagliardoNirenbergConst E : ℝ) =
      128 * (1 + (2 : ℝ) ^ Module.finrank ℝ E *
        (√Real.pi ^ Module.finrank ℝ E / Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 + 1))) /
        ((Module.finrank ℝ E : ℝ) *
          (√Real.pi ^ Module.finrank ℝ E / Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 + 1))) := by
  have hvol : ((volume (Metric.ball (0 : E) 1)).toNNReal : ℝ) =
      √Real.pi ^ Module.finrank ℝ E / Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 + 1) := by
    rw [ENNReal.coe_toNNReal_eq_toReal, InnerProductSpace.volume_ball (0 : E) 1,
      ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
  rw [weightedGagliardoNirenbergConst_def, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_mul,
    NNReal.coe_ofNat, NNReal.coe_natCast, coe_hedbergRieszKernelConst, hvol]

private lemma deriv_smoothTransition_eq_zero_of_not_mem_Ioo {x : ℝ} (hx : x ≤ 0 ∨ 1 ≤ x) :
    deriv Real.smoothTransition x = 0 := by
  rcases hx with hx0 | hx1
  · rcases hx0.eq_or_lt with rfl | hlt
    · exact IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun z ↦
        (Real.smoothTransition.zero_of_nonpos le_rfl).trans_le
          (Real.smoothTransition.nonneg z))
    · exact Real.smoothTransition.deriv_of_neg hlt
  · rcases hx1.eq_or_lt with rfl | hgt
    · exact IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun z ↦
        (Real.smoothTransition.le_one z).trans_eq
          (Real.smoothTransition.one_of_one_le le_rfl).symm)
    · exact Real.smoothTransition.deriv_of_one_lt hgt

private lemma inv_sq_mul_expNegInvGlue_le_two {t : ℝ} (ht : 0 < t) :
    t⁻¹ ^ 2 * _root_.expNegInvGlue t ≤ 2 := by
  have hglue : _root_.expNegInvGlue t = Real.exp (-t⁻¹) := by
    simp [_root_.expNegInvGlue, ht.not_ge]
  rw [hglue, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos t⁻¹)]
  have hquad := Real.quadratic_le_exp_of_nonneg (inv_nonneg.2 ht.le)
  have htinv : 0 ≤ t⁻¹ := inv_nonneg.2 ht.le
  linarith

private lemma norm_deriv_smoothTransition_le (τ : ℝ) :
    ‖deriv Real.smoothTransition τ‖ ≤ 16 := by
  rcases le_or_gt τ 0 with hτ0 | hτ0
  · rw [deriv_smoothTransition_eq_zero_of_not_mem_Ioo (Or.inl hτ0), norm_zero]; norm_num
  rcases le_or_gt 1 τ with hτ1 | hτ1
  · rw [deriv_smoothTransition_eq_zero_of_not_mem_Ioo (Or.inr hτ1), norm_zero]; norm_num
  have h1τ : 0 < 1 - τ := sub_pos.2 hτ1
  set f : ℝ → ℝ := _root_.expNegInvGlue
  have hfτ : 0 ≤ f τ := _root_.expNegInvGlue.nonneg τ
  have hf1τ : 0 ≤ f (1 - τ) := _root_.expNegInvGlue.nonneg (1 - τ)
  have hd1 : HasDerivAt f (τ⁻¹ ^ 2 * f τ) τ := _root_.expNegInvGlue.hasDerivAt τ
  have hd2 : HasDerivAt (fun x ↦ f (1 - x)) (-((1 - τ)⁻¹ ^ 2 * f (1 - τ))) τ := by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      (_root_.expNegInvGlue.hasDerivAt (1 - τ)).comp τ ((hasDerivAt_id τ).const_sub 1)
  have hden_pos : 0 < f τ + f (1 - τ) := Real.smoothTransition.pos_denom τ
  have hd_st : HasDerivAt Real.smoothTransition
      ((τ⁻¹ ^ 2 * f τ * (f τ + f (1 - τ)) -
          f τ * (τ⁻¹ ^ 2 * f τ + -((1 - τ)⁻¹ ^ 2 * f (1 - τ)))) /
        (f τ + f (1 - τ)) ^ 2) τ := by
    change HasDerivAt (fun x ↦ f x / (f x + f (1 - x))) _ τ
    exact hd1.div (hd1.add hd2) hden_pos.ne'
  have hd_eq : deriv Real.smoothTransition τ =
      (τ⁻¹ ^ 2 * f τ * f (1 - τ) + f τ * ((1 - τ)⁻¹ ^ 2 * f (1 - τ))) /
        (f τ + f (1 - τ)) ^ 2 := by
    rw [hd_st.deriv]; ring
  have hnum_le : τ⁻¹ ^ 2 * f τ * f (1 - τ) + f τ * ((1 - τ)⁻¹ ^ 2 * f (1 - τ)) ≤
      2 * (f τ + f (1 - τ)) := by
    have h1 := mul_le_mul_of_nonneg_right (inv_sq_mul_expNegInvGlue_le_two hτ0) hf1τ
    have h2 := mul_le_mul_of_nonneg_left (inv_sq_mul_expNegInvGlue_le_two h1τ) hfτ
    linarith
  have hle_div : deriv Real.smoothTransition τ ≤ 2 / (f τ + f (1 - τ)) := by
    rw [hd_eq, div_le_div_iff₀ (sq_pos_of_pos hden_pos) hden_pos]
    calc (τ⁻¹ ^ 2 * f τ * f (1 - τ) + f τ * ((1 - τ)⁻¹ ^ 2 * f (1 - τ))) *
          (f τ + f (1 - τ))
        ≤ 2 * (f τ + f (1 - τ)) * (f τ + f (1 - τ)) :=
          mul_le_mul_of_nonneg_right hnum_le hden_pos.le
      _ = 2 * (f τ + f (1 - τ)) ^ 2 := by ring
  have hden_ge : Real.exp (-2) ≤ f τ + f (1 - τ) := by
    rcases le_or_gt (1 / 2 : ℝ) τ with hhalf | hhalf
    · have := (inv_le_comm₀ hτ0 zero_lt_two).2 (by linarith)
      have : Real.exp (-2) ≤ f τ := by
        simp only [f, _root_.expNegInvGlue, hτ0.not_ge, ↓reduceIte, Real.exp_le_exp]; linarith
      linarith
    · have := (inv_le_comm₀ h1τ zero_lt_two).2 (by linarith)
      have : Real.exp (-2) ≤ f (1 - τ) := by
        simp only [f, _root_.expNegInvGlue, h1τ.not_ge, ↓reduceIte, Real.exp_le_exp]; linarith
      linarith
  have hexp2 : Real.exp 2 < 8 := by
    have h1 : Real.exp 1 < 2.8 := Real.exp_one_lt_d9.trans (by norm_num)
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
  rw [Real.norm_eq_abs, abs_of_nonneg Real.smoothTransition.monotone.deriv_nonneg]
  calc deriv Real.smoothTransition τ ≤ 2 / (f τ + f (1 - τ)) := hle_div
    _ ≤ 2 / Real.exp (-2) := div_le_div_of_nonneg_left zero_le_two (Real.exp_pos _) hden_ge
    _ = 2 * Real.exp 2 := by rw [Real.exp_neg, div_inv_eq_mul]
    _ ≤ 16 := by linarith

private lemma rpow_tsum_le_tsum_rpow {ι : Type*} (a : ι → ℝ≥0∞) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) : (∑' i, a i) ^ r ≤ ∑' i, a i ^ r := by
  have hsum : ∀ s : Finset ι, (∑ i ∈ s, a i) ^ r ≤ ∑ i ∈ s, a i ^ r := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp [ENNReal.zero_rpow_of_pos hr0]
    | insert i s his ih =>
      rw [Finset.sum_insert his, Finset.sum_insert his]
      exact (ENNReal.rpow_add_le_add_rpow _ _ hr0.le hr1).trans (add_le_add le_rfl ih)
  rw [← ENNReal.rpow_le_rpow_iff (inv_pos.2 hr0), ← ENNReal.rpow_mul, mul_inv_cancel₀ hr0.ne',
    ENNReal.rpow_one, tsum_eq_iSup_sum, iSup_le_iff]
  intro s
  rw [← ENNReal.rpow_le_rpow_iff hr0, ← ENNReal.rpow_mul, inv_mul_cancel₀ hr0.ne',
    ENNReal.rpow_one]
  exact (hsum s).trans (sum_le_tsum s)

private lemma lintegral_posPart_rpow_oneStar_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hn : 2 ≤ Module.finrank ℝ E) (μ : Measure E) [IsLocallyFiniteMeasure μ]
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) (h2u : HasCompactSupport u) :
    (∫⁻ x, ENNReal.ofReal (max (u x) 0) ^ oneStar (Module.finrank ℝ E) ∂μ) ^
        (1 / oneStar (Module.finrank ℝ E)) ≤
      (ENNReal.ofReal 64 *
          ENNReal.ofReal (((Module.finrank ℝ E : ℝ) * volume.real (Metric.ball (0 : E) 1))⁻¹) *
          (hedbergRieszKernelConst E : ℝ≥0∞)) *
        ∫⁻ y, ‖fderiv ℝ u y‖ₑ *
          uncenteredMeasureMaximalFunction volume μ y ^
            (1 / oneStar (Module.finrank ℝ E)) ∂volume := by
  set n : ℕ := Module.finrank ℝ E
  set p : ℝ := oneStar n
  set q : ℝ := 1 / oneStar n
  have hn_pos : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have hNontriv : Nontrivial E := Module.nontrivial_of_finrank_pos hn_pos
  have hp_pos : 0 < p := oneStar_pos hn
  have hq_pos : 0 < q := one_div_pos.2 hp_pos
  have hq_le1 : q ≤ 1 := (div_le_one hp_pos).2 (one_lt_oneStar hn).le
  have hpq : p * q = 1 := mul_one_div_cancel hp_pos.ne'
  set c₀ : ℝ≥0∞ := ENNReal.ofReal ((n * volume.real (Metric.ball (0 : E) 1))⁻¹)
  set Mμ : E → ℝ≥0∞ := uncenteredMeasureMaximalFunction volume μ
  have hfderiv_cont : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  let A : ℤ → Set E := fun k ↦ {x : E | (2 : ℝ) ^ (k + 1) ≤ u x ∧ u x < (2 : ℝ) ^ (k + 2)}
  let S : ℤ → Set E := fun k ↦ {y : E | (2 : ℝ) ^ k < u y ∧ u y < (2 : ℝ) ^ (k + 1)}
  have hA_meas : ∀ k : ℤ, MeasurableSet (A k) := fun k ↦
    (measurableSet_le measurable_const hu.continuous.measurable).inter
      (measurableSet_lt hu.continuous.measurable measurable_const)
  have hS_meas : ∀ k : ℤ, MeasurableSet (S k) := fun k ↦
    (measurableSet_lt measurable_const hu.continuous.measurable).inter
      (measurableSet_lt hu.continuous.measurable measurable_const)
  have hA_disj : Pairwise fun k₁ k₂ ↦ Disjoint (A k₁) (A k₂) := by
    intro k₁ k₂ hne; rw [Set.disjoint_left]; intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hne with h | h <;>
      [have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : k₁ + 2 ≤ k₂ + 1);
       have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : k₂ + 2 ≤ k₁ + 1)] <;>
      linarith [hx₁.1, hx₁.2, hx₂.1, hx₂.2]
  have hS_disj : Pairwise fun k₁ k₂ ↦ Disjoint (S k₁) (S k₂) := by
    intro k₁ k₂ hne; rw [Set.disjoint_left]; intro y hy₁ hy₂
    rcases lt_or_gt_of_ne hne with h | h <;>
      [have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : k₁ + 1 ≤ k₂);
       have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : k₂ + 1 ≤ k₁)] <;>
      linarith [hy₁.1, hy₁.2, hy₂.1, hy₂.2]
  have hA_union : (⋃ k : ℤ, A k) = {x : E | 0 < u x} := by
    ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, A]
    refine ⟨fun ⟨k, hk, _⟩ ↦ lt_of_lt_of_le (zpow_pos two_pos _) hk, fun hx ↦ ?_⟩
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    let k : ℤ := ⌊Real.log (u x) / Real.log 2⌋ - 1
    have hk1 : ((k + 1 : ℤ) : ℝ) * Real.log 2 ≤ Real.log (u x) :=
      (le_div_iff₀ hlog2).1 (by simp only [k, sub_add_cancel]; exact_mod_cast Int.floor_le _)
    have hk2 : Real.log (u x) < ((k + 2 : ℤ) : ℝ) * Real.log 2 :=
      (div_lt_iff₀ hlog2).1 (by
        rw [show (k + 2 : ℤ) = ⌊Real.log (u x) / Real.log 2⌋ + 1 by simp [k]; ring]
        push_cast; exact Int.lt_floor_add_one _)
    refine ⟨k, ?_, ?_⟩ <;> rw [← Real.rpow_intCast, Real.rpow_def_of_pos two_pos, mul_comm]
    · exact (Real.exp_le_exp.2 hk1).trans_eq (Real.exp_log hx)
    · exact (Real.exp_log hx).symm.trans_lt (Real.exp_lt_exp.2 hk2)
  have hslice : ∀ k : ℤ,
      (ENNReal.ofReal ((2 : ℝ) ^ (k + 2)) ^ p * μ (A k)) ^ q ≤
        (ENNReal.ofReal 64 * c₀ * (hedbergRieszKernelConst E : ℝ≥0∞)) *
          ∫⁻ y in S k, ‖fderiv ℝ u y‖ₑ * Mμ y ^ q ∂volume := by
    intro k
    let uk : E → ℝ := fun x ↦ Real.smoothTransition ((2 : ℝ) ^ (-k) * u x - 1)
    have huk_cd : ContDiff ℝ 1 uk :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.mul hu).sub contDiff_const)
    have huk_supp : HasCompactSupport uk :=
      HasCompactSupport.of_support_subset_isCompact h2u.isCompact fun x hx ↦ by
        by_contra hnot
        simp only [Function.mem_support, uk, image_eq_zero_of_notMem_tsupport hnot, mul_zero,
          zero_sub, Real.smoothTransition.zero_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0), ne_eq,
          not_true_eq_false] at hx
    have huk_eq_one : ∀ x ∈ A k, uk x = 1 := fun x hx ↦ Real.smoothTransition.one_of_one_le <| by
      have := mul_le_mul_of_nonneg_left hx.1 (zpow_pos two_pos (-k)).le
      have : (2 : ℝ) ^ (-k) * (2 : ℝ) ^ (k + 1) = 2 := by
        rw [← zpow_add₀ two_ne_zero]; norm_num
      linarith
    have huk_fderiv : ∀ y : E, fderiv ℝ uk y =
        (deriv Real.smoothTransition ((2 : ℝ) ^ (-k) * u y - 1) * (2 : ℝ) ^ (-k)) •
          fderiv ℝ u y := fun y ↦ by
      rw [(((hu.differentiable one_ne_zero y).hasFDerivAt.const_mul
        ((2 : ℝ) ^ (-k))).sub_const 1).smoothTransition.fderiv, smul_smul]
    have huk_fderiv_bound : ∀ y : E, ‖fderiv ℝ uk y‖ₑ ≤
        ENNReal.ofReal (16 * (2 : ℝ) ^ (-k)) *
          (S k).indicator (fun z ↦ ‖fderiv ℝ u z‖ₑ) y := fun y ↦ by
      rw [huk_fderiv y, eNorm_smul]
      by_cases hy : y ∈ S k
      · rw [Set.indicator_of_mem hy, Real.eNorm_eq_ofReal_abs, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-k)), ← Real.norm_eq_abs]
        gcongr; exact norm_deriv_smoothTransition_le _
      · rw [Set.indicator_of_notMem hy, mul_zero]
        have hnot : (2 : ℝ) ^ (-k) * u y - 1 ≤ 0 ∨ 1 ≤ (2 : ℝ) ^ (-k) * u y - 1 := by
          simp only [S, Set.mem_ofPred_eq, not_and_or, not_lt] at hy
          rcases hy with hle | hge
          · left; have := mul_le_mul_of_nonneg_left hle (zpow_pos two_pos (-k)).le
            have : (2 : ℝ) ^ (-k) * (2 : ℝ) ^ k = 1 := by
              rw [← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero]
            linarith
          · right; have := mul_le_mul_of_nonneg_left hge (zpow_pos two_pos (-k)).le
            have : (2 : ℝ) ^ (-k) * (2 : ℝ) ^ (k + 1) = 2 := by
              rw [← zpow_add₀ two_ne_zero]; norm_num
            linarith
        rw [deriv_smoothTransition_eq_zero_of_not_mem_Ioo hnot, zero_mul, eNorm_zero, zero_mul]
    have hpt : ∀ x ∈ A k, (1 : ℝ≥0∞) ≤ c₀ * ENNReal.ofReal (16 * (2 : ℝ) ^ (-k)) *
        ∫⁻ y in S k, ‖fderiv ℝ u y‖ₑ * ‖x - y‖ₑ ^ (1 - (n : ℝ)) ∂volume := fun x hx ↦ by
      have hpot := TauCeti.enorm_le_lintegral_enorm_fderiv_mul_enorm_sub_rpow
        (μ := volume) huk_cd huk_supp x
      rw [huk_eq_one x hx, eNorm_one] at hpot
      refine hpot.trans ?_; rw [mul_assoc c₀]; gcongr
      calc ∫⁻ y, ‖fderiv ℝ uk y‖ₑ * ‖x - y‖ₑ ^ (1 - (n : ℝ)) ∂volume
          ≤ ∫⁻ y, ENNReal.ofReal (16 * (2 : ℝ) ^ (-k)) *
              ((S k).indicator (fun z ↦ ‖fderiv ℝ u z‖ₑ) y * ‖x - y‖ₑ ^ (1 - (n : ℝ)))
              ∂volume := lintegral_mono fun y ↦ by
            rw [← mul_assoc]; exact mul_le_mul' (huk_fderiv_bound y) le_rfl
        _ = ENNReal.ofReal (16 * (2 : ℝ) ^ (-k)) *
              ∫⁻ y in S k, ‖fderiv ℝ u y‖ₑ * ‖x - y‖ₑ ^ (1 - (n : ℝ)) ∂volume := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator (hS_meas k)]
            exact congrArg _ (lintegral_congr fun y ↦ by by_cases hy : y ∈ S k <;> simp [hy])
    have hK_meas : Measurable (Function.uncurry fun x y : E ↦
        (S k).indicator (fun z ↦ ‖fderiv ℝ u z‖ₑ) y * ‖x - y‖ₑ ^ (1 - (n : ℝ))) :=
      ((hfderiv_cont.eNorm.measurable.indicator (hS_meas k)).comp measurable_snd).mul
        (((measurable_fst.sub measurable_snd).eNorm).pow_const _)
    have hAk_fin : μ (A k) ≠ ∞ :=
      ((measure_mono fun x (hx : x ∈ A k) ↦
          subset_tsupport u (lt_of_lt_of_le (zpow_pos two_pos _) hx.1).ne')
        |>.trans_lt h2u.isCompact.measure_lt_top).ne
    have htonelli :
        ∫⁻ x in A k, (∫⁻ y in S k, ‖fderiv ℝ u y‖ₑ * ‖x - y‖ₑ ^ (1 - (n : ℝ)) ∂volume) ∂μ =
          ∫⁻ y in S k, ‖fderiv ℝ u y‖ₑ * (∫⁻ x in A k, ‖x - y‖ₑ ^ (1 - (n : ℝ)) ∂μ)
            ∂volume := by
      have hind : ∀ g : E → ℝ≥0∞,
          ∫⁻ y in S k, ‖fderiv ℝ u y‖ₑ * g y ∂volume =
            ∫⁻ y, (S k).indicator (fun z ↦ ‖fderiv ℝ u z‖ₑ) y * g y ∂volume := fun g ↦ by
        rw [← lintegral_indicator (hS_meas k)]
        exact lintegral_congr fun y ↦ by by_cases hy : y ∈ S k <;> simp [hy]
      rw [setLIntegral_congr_fun (hA_meas k) fun x _ ↦ hind _, hind,
        lintegral_lintegral_swap hK_meas.aemeasurable]
      exact lintegral_congr fun y ↦
        lintegral_const_mul' _ _ (by by_cases hy : y ∈ S k <;> simp [hy])
    have hμAk_le : μ (A k) ≤
        (c₀ * ENNReal.ofReal (16 * (2 : ℝ) ^ (-k)) * (hedbergRieszKernelConst E : ℝ≥0∞)) *
          (∫⁻ y in S k, ‖fderiv ℝ u y‖ₑ * Mμ y ^ q ∂volume) * μ (A k) ^ (1 / (n : ℝ)) := by
      have hfin1 : (hedbergRieszKernelConst E : ℝ≥0∞) * μ (A k) ^ (1 / (n : ℝ)) ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.coe_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) hAk_fin)
      calc μ (A k) = ∫⁻ _ in A k, (1 : ℝ≥0∞) ∂μ := (setLIntegral_one _).symm
        _ ≤ ∫⁻ x in A k, c₀ * ENNReal.ofReal (16 * (2 : ℝ) ^ (-k)) *
              ∫⁻ y in S k, ‖fderiv ℝ u y‖ₑ * ‖x - y‖ₑ ^ (1 - (n : ℝ)) ∂volume ∂μ :=
            setLIntegral_mono' (hA_meas k) hpt
        _ = c₀ * ENNReal.ofReal (16 * (2 : ℝ) ^ (-k)) *
              ∫⁻ y in S k, ‖fderiv ℝ u y‖ₑ * (∫⁻ x in A k, ‖x - y‖ₑ ^ (1 - (n : ℝ)) ∂μ)
                ∂volume := by
            rw [lintegral_const_mul' _ _
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top), htonelli]
        _ ≤ c₀ * ENNReal.ofReal (16 * (2 : ℝ) ^ (-k)) *
              ∫⁻ y in S k, ‖fderiv ℝ u y‖ₑ *
                ((hedbergRieszKernelConst E : ℝ≥0∞) * μ (A k) ^ (1 / (n : ℝ)) * Mμ y ^ q)
                ∂volume := by
            gcongr with y; exact setLIntegral_enorm_sub_rpow_le_hedberg hn μ (A k) y
        _ = _ := by
            have hlin : ∫⁻ y in S k, ‖fderiv ℝ u y‖ₑ *
                  ((hedbergRieszKernelConst E : ℝ≥0∞) * μ (A k) ^ (1 / (n : ℝ)) * Mμ y ^ q)
                  ∂volume =
                (hedbergRieszKernelConst E : ℝ≥0∞) * μ (A k) ^ (1 / (n : ℝ)) *
                  ∫⁻ y in S k, ‖fderiv ℝ u y‖ₑ * Mμ y ^ q ∂volume := by
              rw [← lintegral_const_mul' _ _ hfin1]
              exact setLIntegral_congr_fun (hS_meas k) fun y _ ↦ by ring
            rw [hlin]; ring
    have h1n_lt1 : (1 / (n : ℝ)) < 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      rw [div_lt_one (by linarith)]; linarith
    have hμAk_rpow : μ (A k) ^ q ≤
        c₀ * ENNReal.ofReal (16 * (2 : ℝ) ^ (-k)) * (hedbergRieszKernelConst E : ℝ≥0∞) *
          ∫⁻ y in S k, ‖fderiv ℝ u y‖ₑ * Mμ y ^ q ∂volume := by
      have hsub_q : (1 : ℝ) - 1 / (n : ℝ) = q := by
        dsimp only [q]; rw [one_div_oneStar]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn_pos.ne'
        field_simp [hn0]
      rw [← hsub_q] at hμAk_le ⊢
      exact ENNReal.rpow_one_sub_le_of_le_mul_rpow h1n_lt1 hAk_fin hμAk_le
    have h64 : ENNReal.ofReal ((2 : ℝ) ^ (k + 2)) * ENNReal.ofReal (16 * (2 : ℝ) ^ (-k)) =
        ENNReal.ofReal 64 := by
      rw [← ENNReal.ofReal_mul (zpow_pos two_pos _).le,
        show (2 : ℝ) ^ (k + 2) * (16 * (2 : ℝ) ^ (-k)) =
          16 * ((2 : ℝ) ^ (k + 2) * (2 : ℝ) ^ (-k)) by ring,
        ← zpow_add₀ two_ne_zero]
      norm_num
    calc (ENNReal.ofReal ((2 : ℝ) ^ (k + 2)) ^ p * μ (A k)) ^ q
        = ENNReal.ofReal ((2 : ℝ) ^ (k + 2)) * μ (A k) ^ q := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← ENNReal.rpow_mul, hpq, ENNReal.rpow_one]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (k + 2)) *
            (c₀ * ENNReal.ofReal (16 * (2 : ℝ) ^ (-k)) * (hedbergRieszKernelConst E : ℝ≥0∞) *
              ∫⁻ y in S k, ‖fderiv ℝ u y‖ₑ * Mμ y ^ q ∂volume) := by gcongr
      _ = (ENNReal.ofReal 64 * c₀ * (hedbergRieszKernelConst E : ℝ≥0∞)) *
            ∫⁻ y in S k, ‖fderiv ℝ u y‖ₑ * Mμ y ^ q ∂volume := by rw [← h64]; ring
  have hpos_part_eq :
      ∫⁻ x, ENNReal.ofReal (max (u x) 0) ^ p ∂μ =
        ∫⁻ x in {x : E | 0 < u x}, ENNReal.ofReal (u x) ^ p ∂μ := by
    rw [← lintegral_indicator (measurableSet_lt measurable_const hu.continuous.measurable)]
    refine lintegral_congr fun x ↦ ?_
    rcases lt_or_ge 0 (u x) with hx | hx
    · simp [hx, max_eq_left hx.le]
    · simp [not_lt.2 hx, max_eq_right hx, ENNReal.zero_rpow_of_pos hp_pos]
  have hpos_sum_le :
      ∫⁻ x, ENNReal.ofReal (max (u x) 0) ^ p ∂μ ≤
        ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (k + 2)) ^ p * μ (A k) := by
    rw [hpos_part_eq, ← hA_union, lintegral_iUnion hA_meas hA_disj]
    refine tsum_le_tsum fun k ↦ ?_
    calc ∫⁻ x in A k, ENNReal.ofReal (u x) ^ p ∂μ
        ≤ ∫⁻ _ in A k, ENNReal.ofReal ((2 : ℝ) ^ (k + 2)) ^ p ∂μ :=
          setLIntegral_mono' (hA_meas k) fun _ hx ↦
            ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hx.2.le) hp_pos.le
      _ = ENNReal.ofReal ((2 : ℝ) ^ (k + 2)) ^ p * μ (A k) := setLIntegral_const _ _
  calc (∫⁻ x, ENNReal.ofReal (max (u x) 0) ^ p ∂μ) ^ q
      ≤ (∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (k + 2)) ^ p * μ (A k)) ^ q :=
        ENNReal.rpow_le_rpow hpos_sum_le hq_pos.le
    _ ≤ ∑' k : ℤ, (ENNReal.ofReal ((2 : ℝ) ^ (k + 2)) ^ p * μ (A k)) ^ q :=
        rpow_tsum_le_tsum_rpow _ hq_pos hq_le1
    _ ≤ ∑' k : ℤ,
          (ENNReal.ofReal 64 * c₀ * (hedbergRieszKernelConst E : ℝ≥0∞)) *
            ∫⁻ y in S k, ‖fderiv ℝ u y‖ₑ * Mμ y ^ q ∂volume :=
        tsum_le_tsum hslice
    _ = (ENNReal.ofReal 64 * c₀ * (hedbergRieszKernelConst E : ℝ≥0∞)) *
          ∫⁻ y in ⋃ k : ℤ, S k, ‖fderiv ℝ u y‖ₑ * Mμ y ^ q ∂volume := by
        rw [ENNReal.tsum_mul_left, lintegral_iUnion hS_meas hS_disj]
    _ ≤ _ := mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)

/-- **Pérez--Rela weighted Gagliardo--Nirenberg--Sobolev inequality** for compactly supported `C¹`
functions on a finite-dimensional real inner product space `E` of dimension `n ≥ 2`, with the
explicit constant `weightedGagliardoNirenbergConst E`. -/
theorem lintegral_rpow_oneStar_le_weightedGagliardoNirenbergConst
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hn : 2 ≤ Module.finrank ℝ E)
    (μ : Measure E) [IsLocallyFiniteMeasure μ] {u : E → ℝ}
    (hu : ContDiff ℝ 1 u) (h2u : HasCompactSupport u) :
    (∫⁻ x, ‖u x‖ₑ ^ ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) ∂μ) ^
        (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) ≤
      (weightedGagliardoNirenbergConst E : ℝ≥0∞) *
        ∫⁻ y, ‖fderiv ℝ u y‖ₑ *
          uncenteredMeasureMaximalFunction volume μ y ^
            (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) ∂volume := by
  set n : ℕ := Module.finrank ℝ E
  set p : ℝ := oneStar n
  set q : ℝ := 1 / oneStar n
  have hn_pos : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have hp_pos : 0 < p := oneStar_pos hn
  have hq_pos : 0 < q := one_div_pos.2 hp_pos
  have hq_le1 : q ≤ 1 := (div_le_one hp_pos).2 (one_lt_oneStar hn).le
  rw [← oneStar_def n, ← one_div_oneStar n]
  have hplus :
      (∫⁻ x, ENNReal.ofReal (max (u x) 0) ^ p ∂μ) ^ q ≤
        (ENNReal.ofReal 64 *
            ENNReal.ofReal (((n : ℝ) * volume.real (Metric.ball (0 : E) 1))⁻¹) *
            (hedbergRieszKernelConst E : ℝ≥0∞)) *
          ∫⁻ y, ‖fderiv ℝ u y‖ₑ * uncenteredMeasureMaximalFunction volume μ y ^ q ∂volume :=
    lintegral_posPart_rpow_oneStar_le hn μ hu h2u
  have hminus :
      (∫⁻ x, ENNReal.ofReal (max (-u x) 0) ^ p ∂μ) ^ q ≤
        (ENNReal.ofReal 64 *
            ENNReal.ofReal (((n : ℝ) * volume.real (Metric.ball (0 : E) 1))⁻¹) *
            (hedbergRieszKernelConst E : ℝ≥0∞)) *
          ∫⁻ y, ‖fderiv ℝ (fun x ↦ -u x) y‖ₑ *
            uncenteredMeasureMaximalFunction volume μ y ^ q ∂volume :=
    lintegral_posPart_rpow_oneStar_le hn μ hu.neg h2u.neg
  have hminus' :
      (∫⁻ x, ENNReal.ofReal (max (-u x) 0) ^ p ∂μ) ^ q ≤
        (ENNReal.ofReal 64 *
            ENNReal.ofReal (((n : ℝ) * volume.real (Metric.ball (0 : E) 1))⁻¹) *
            (hedbergRieszKernelConst E : ℝ≥0∞)) *
          ∫⁻ y, ‖fderiv ℝ u y‖ₑ * uncenteredMeasureMaximalFunction volume μ y ^ q ∂volume := by
    have heq : (fun y ↦ ‖fderiv ℝ (fun x ↦ -u x) y‖ₑ *
          uncenteredMeasureMaximalFunction volume μ y ^ q) =
        fun y ↦ ‖fderiv ℝ u y‖ₑ * uncenteredMeasureMaximalFunction volume μ y ^ q :=
      funext fun y ↦ by
        have hf : fderiv ℝ (fun x ↦ -u x) y = -fderiv ℝ u y :=
          (hu.differentiable one_ne_zero y).hasFDerivAt.neg.fderiv
        rw [hf, eNorm_neg]
    rw [heq] at hminus; exact hminus
  have hsplit : ∀ x : E,
      ‖u x‖ₑ ^ p = ENNReal.ofReal (max (u x) 0) ^ p + ENNReal.ofReal (max (-u x) 0) ^ p := by
    intro x; rw [Real.eNorm_eq_ofReal_abs]
    rcases le_total 0 (u x) with hx | hx
    · rw [abs_of_nonneg hx, max_eq_left hx, max_eq_right (neg_nonpos.2 hx), ENNReal.ofReal_zero,
        ENNReal.zero_rpow_of_pos hp_pos, add_zero]
    · rw [abs_of_nonpos hx, max_eq_right hx, max_eq_left (neg_nonneg.2 hx), ENNReal.ofReal_zero,
        ENNReal.zero_rpow_of_pos hp_pos, zero_add]
  have hm1 : Measurable fun x ↦ ENNReal.ofReal (max (u x) 0) ^ p :=
    (ENNReal.measurable_ofReal.comp ((hu.continuous.max continuous_const).measurable)).pow_const p
  have hadd : ∫⁻ x, ‖u x‖ₑ ^ p ∂μ =
      ∫⁻ x, ENNReal.ofReal (max (u x) 0) ^ p ∂μ +
        ∫⁻ x, ENNReal.ofReal (max (-u x) 0) ^ p ∂μ := by
    rw [lintegral_congr hsplit, lintegral_add_left hm1]
  have hconst_eq :
      2 * (ENNReal.ofReal 64 *
          ENNReal.ofReal (((n : ℝ) * volume.real (Metric.ball (0 : E) 1))⁻¹) *
          (hedbergRieszKernelConst E : ℝ≥0∞)) =
        (weightedGagliardoNirenbergConst E : ℝ≥0∞) := by
    have hvol_pos : (volume (Metric.ball (0 : E) 1)).toNNReal ≠ 0 := by
      rw [ne_eq, ENNReal.toNNReal_eq_zero_iff]
      rintro (h0 | htop)
      · exact (Metric.measure_ball_pos volume (0 : E) zero_lt_one).ne' h0
      · exact measure_ball_lt_top.ne htop
    have hden_pos : (n : ℝ≥0) * (volume (Metric.ball (0 : E) 1)).toNNReal ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hn_pos.ne') hvol_pos
    have hinv : ENNReal.ofReal (((n : ℝ) * volume.real (Metric.ball (0 : E) 1))⁻¹) =
        (((n : ℝ≥0) * (volume (Metric.ball (0 : E) 1)).toNNReal : ℝ≥0) : ℝ≥0∞)⁻¹ := by
      have hreal : (n : ℝ) * volume.real (Metric.ball (0 : E) 1) =
          (((n : ℝ≥0) * (volume (Metric.ball (0 : E) 1)).toNNReal : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_mul, NNReal.coe_natCast, ENNReal.coe_toNNReal_eq_toReal]; rfl
      rw [hreal, ENNReal.ofReal_inv_of_pos (by exact_mod_cast pos_iff_ne_zero.2 hden_pos),
        ENNReal.ofReal_coe_nnreal]
    have h128 : (2 : ℝ≥0∞) * ENNReal.ofReal 64 = 128 := by norm_num
    rw [weightedGagliardoNirenbergConst_def, ENNReal.coe_div hden_pos, ENNReal.coe_mul,
      ENNReal.coe_ofNat, ENNReal.div_eq_inv_mul, hinv]
    trans (2 * ENNReal.ofReal 64) *
        (((n : ℝ≥0) * (volume (Metric.ball (0 : E) 1)).toNNReal : ℝ≥0) : ℝ≥0∞)⁻¹ *
        (hedbergRieszKernelConst E : ℝ≥0∞)
    · ring
    · rw [h128]; ring
  calc (∫⁻ x, ‖u x‖ₑ ^ p ∂μ) ^ q
      = (∫⁻ x, ENNReal.ofReal (max (u x) 0) ^ p ∂μ +
          ∫⁻ x, ENNReal.ofReal (max (-u x) 0) ^ p ∂μ) ^ q := by rw [hadd]
    _ ≤ (∫⁻ x, ENNReal.ofReal (max (u x) 0) ^ p ∂μ) ^ q +
          (∫⁻ x, ENNReal.ofReal (max (-u x) 0) ^ p ∂μ) ^ q :=
        ENNReal.rpow_add_le_add_rpow _ _ hq_pos.le hq_le1
    _ ≤ _ := (add_le_add hplus hminus').trans_eq (by rw [← two_mul, ← mul_assoc, hconst_eq])

/-- `eLpNorm` formulation of the Pérez--Rela weighted Gagliardo--Nirenberg--Sobolev inequality. -/
theorem eLpNorm_oneStar_le_weightedGagliardoNirenbergConst
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hn : 2 ≤ Module.finrank ℝ E)
    (μ : Measure E) [IsLocallyFiniteMeasure μ] {u : E → ℝ}
    (hu : ContDiff ℝ 1 u) (h2u : HasCompactSupport u) :
    eLpNorm u (ENNReal.ofReal (oneStar (Module.finrank ℝ E))) μ ≤
      (weightedGagliardoNirenbergConst E : ℝ≥0∞) *
        ∫⁻ y, ‖fderiv ℝ u y‖ₑ *
          uncenteredMeasureMaximalFunction volume μ y ^
            (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) ∂volume := by
  have hp_pos : 0 < oneStar (Module.finrank ℝ E) := oneStar_pos hn
  have hp_ne0 : ENNReal.ofReal (oneStar (Module.finrank ℝ E)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 hp_pos).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
    hu.continuous.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp_pos.le, one_div_oneStar, oneStar_def]
  exact lintegral_rpow_oneStar_le_weightedGagliardoNirenbergConst hn μ hu h2u

/-- Existence of a positive dimension-only constant for the Pérez--Rela weighted
Gagliardo--Nirenberg--Sobolev inequality. -/
theorem exists_gagliardoNirenberg_measureMaximalFunction_const
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hn : 2 ≤ Module.finrank ℝ E) :
    ∃ C₁ : ℝ≥0, 0 < C₁ ∧ ∀ (μ : Measure E) [IsLocallyFiniteMeasure μ] {u : E → ℝ},
      ContDiff ℝ 1 u → HasCompactSupport u →
        (∫⁻ x, ‖u x‖ₑ ^ ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) ∂μ) ^
            (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) ≤
          (C₁ : ℝ≥0∞) *
            ∫⁻ y, ‖fderiv ℝ u y‖ₑ *
              uncenteredMeasureMaximalFunction volume μ y ^
                (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) ∂volume :=
  ⟨weightedGagliardoNirenbergConst E,
    weightedGagliardoNirenbergConst_pos E (lt_of_lt_of_le (by norm_num) hn),
    fun μ _ _ hu h2u ↦ lintegral_rpow_oneStar_le_weightedGagliardoNirenbergConst hn μ hu h2u⟩

/-- When the weighted gradient integral is finite, `|u| ^ oneStar n` is `μ`-integrable. -/
theorem integrable_rpow_oneStar_of_lintegral_lt_top
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hn : 2 ≤ Module.finrank ℝ E)
    (μ : Measure E) [IsLocallyFiniteMeasure μ] {u : E → ℝ}
    (hu : ContDiff ℝ 1 u) (h2u : HasCompactSupport u)
    (hrhs : ∫⁻ y, ‖fderiv ℝ u y‖ₑ *
        uncenteredMeasureMaximalFunction volume μ y ^
          (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) ∂volume < ∞) :
    Integrable
      (fun x ↦ |u x| ^ ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1))) μ := by
  set n : ℕ := Module.finrank ℝ E
  have h1star : 0 < ((n : ℝ) - 1) / (n : ℝ) := by
    rw [← one_div_oneStar]; exact one_div_pos.2 (oneStar_pos hn)
  have hrpow_lt :
      (∫⁻ x, ‖u x‖ₑ ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ) ^ (((n : ℝ) - 1) / (n : ℝ)) < ∞ :=
    (lintegral_rpow_oneStar_le_weightedGagliardoNirenbergConst hn μ hu h2u).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hrhs)
  have hlint_lt : ∫⁻ x, ‖u x‖ₑ ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ < ∞ := by
    by_contra! htop
    rw [top_le_iff.1 htop, ENNReal.top_rpow_of_pos h1star] at hrpow_lt
    exact lt_irrefl ∞ hrpow_lt
  refine ⟨(hu.continuous.abs.rpow_const fun _ ↦ Or.inr (oneStar_pos hn).le).aestronglyMeasurable,
    ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x ↦ ?_)) hlint_lt
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (oneStar_def n ▸ (oneStar_pos hn).le)]

/-- When `M_vol μ < ∞` a.e. and the weighted gradient lower integral is finite, the corresponding
real integrand is `volume`-integrable. -/
theorem integrable_norm_fderiv_mul_uncenteredMeasureMaximalFunction_toReal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hn : 2 ≤ Module.finrank ℝ E)
    (μ : Measure E) {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (hM : ∀ᵐ y ∂volume, uncenteredMeasureMaximalFunction volume μ y < ∞)
    (hrhs : ∫⁻ y, ‖fderiv ℝ u y‖ₑ *
        uncenteredMeasureMaximalFunction volume μ y ^
          (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) ∂volume < ∞) :
    Integrable (fun y ↦ ‖fderiv ℝ u y‖ *
        (uncenteredMeasureMaximalFunction volume μ y).toReal ^
          (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ))) volume := by
  set n : ℕ := Module.finrank ℝ E
  set q : ℝ := ((n : ℝ) - 1) / (n : ℝ)
  have hq0 : 0 ≤ q := by
    dsimp only [q]; rw [← one_div_oneStar]; exact (one_div_pos.2 (oneStar_pos hn)).le
  have hm1 : Measurable fun y ↦ ‖fderiv ℝ u y‖ :=
    (hu.continuous_fderiv one_ne_zero).norm.measurable
  have hm2 : Measurable fun y ↦ (uncenteredMeasureMaximalFunction volume μ y).toReal ^ q :=
    (measurable_uncenteredMeasureMaximalFunction volume μ).ennreal_toReal.pow_const q
  refine ⟨(hm1.mul hm2).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr_ae ?_)) hrhs
  filter_upwards [hM] with y hy
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)),
    ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq0, ENNReal.ofReal_toReal hy.ne]

/-- Finite Bochner-integral (`.toReal`) version of the Pérez--Rela weighted
Gagliardo--Nirenberg--Sobolev inequality. -/
theorem rpow_integral_abs_rpow_oneStar_le_weightedGagliardoNirenbergConst
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hn : 2 ≤ Module.finrank ℝ E)
    (μ : Measure E) [IsLocallyFiniteMeasure μ] {u : E → ℝ}
    (hu : ContDiff ℝ 1 u) (h2u : HasCompactSupport u)
    (hM : ∀ᵐ y ∂volume, uncenteredMeasureMaximalFunction volume μ y < ∞)
    (hrhs : ∫⁻ y, ‖fderiv ℝ u y‖ₑ *
        uncenteredMeasureMaximalFunction volume μ y ^
          (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) ∂volume < ∞) :
    (∫ x, |u x| ^ ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) ∂μ) ^
        (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) ≤
      (weightedGagliardoNirenbergConst E : ℝ) *
        ∫ y, ‖fderiv ℝ u y‖ *
          (uncenteredMeasureMaximalFunction volume μ y).toReal ^
            (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) ∂volume := by
  set n : ℕ := Module.finrank ℝ E
  set p : ℝ := (n : ℝ) / ((n : ℝ) - 1)
  set q : ℝ := ((n : ℝ) - 1) / (n : ℝ)
  have hp0 : 0 ≤ p := (oneStar_pos hn).le
  have hq0 : 0 ≤ q := (one_div_oneStar n ▸ one_div_pos.2 (oneStar_pos hn)).le
  have hint_l := integrable_rpow_oneStar_of_lintegral_lt_top hn μ hu h2u hrhs
  have hint_r :=
    integrable_norm_fderiv_mul_uncenteredMeasureMaximalFunction_toReal hn μ hu hM hrhs
  have hL_eq : (∫⁻ x, ‖u x‖ₑ ^ p ∂μ) ^ q = ENNReal.ofReal ((∫ x, |u x| ^ p ∂μ) ^ q) := by
    have hl : ∫⁻ x, ‖u x‖ₑ ^ p ∂μ = ENNReal.ofReal (∫ x, |u x| ^ p ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_l
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
      exact lintegral_congr fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0]
    rw [hl, ENNReal.ofReal_rpow_of_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hq0]
  have hR_eq : (weightedGagliardoNirenbergConst E : ℝ≥0∞) *
        ∫⁻ y, ‖fderiv ℝ u y‖ₑ * uncenteredMeasureMaximalFunction volume μ y ^ q ∂volume =
      ENNReal.ofReal ((weightedGagliardoNirenbergConst E : ℝ) * ∫ y, ‖fderiv ℝ u y‖ *
        (uncenteredMeasureMaximalFunction volume μ y).toReal ^ q ∂volume) := by
    have hr : ∫⁻ y, ‖fderiv ℝ u y‖ₑ * uncenteredMeasureMaximalFunction volume μ y ^ q ∂volume =
        ENNReal.ofReal (∫ y, ‖fderiv ℝ u y‖ *
          (uncenteredMeasureMaximalFunction volume μ y).toReal ^ q ∂volume) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_r (Filter.Eventually.of_forall fun _ ↦
        mul_nonneg (norm_nonneg _) (Real.rpow_nonneg ENNReal.toReal_nonneg _))]
      refine lintegral_congr_ae ?_; filter_upwards [hM] with y hy
      rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm,
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq0, ENNReal.ofReal_toReal hy.ne]
    rw [hr, ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  have hle := lintegral_rpow_oneStar_le_weightedGagliardoNirenbergConst hn μ hu h2u
  rw [hL_eq, hR_eq, ENNReal.ofReal_le_ofReal_iff] at hle
  · exact hle
  · exact mul_nonneg (NNReal.coe_nonneg _) (integral_nonneg fun _ ↦
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg ENNReal.toReal_nonneg _))

/-! ### 4. Unweighted Corollary, Non-Vacuity Witnesses, and Scaling Sharpness -/

/-- **Unweighted Gagliardo--Nirenberg--Sobolev inequality** (`μ = volume`) for compactly supported
`C¹` functions on `E` (`2 ≤ Module.finrank ℝ E`). -/
theorem lintegral_rpow_oneStar_volume_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hn : 2 ≤ Module.finrank ℝ E)
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) (h2u : HasCompactSupport u) :
    (∫⁻ x, ‖u x‖ₑ ^ ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) ∂volume) ^
        (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) ≤
      (weightedGagliardoNirenbergConst E : ℝ≥0∞) * ∫⁻ y, ‖fderiv ℝ u y‖ₑ ∂volume := by
  have h := lintegral_rpow_oneStar_le_weightedGagliardoNirenbergConst hn volume hu h2u
  simpa only [uncenteredMeasureMaximalFunction_self, ENNReal.one_rpow, mul_one] using h

private def radialSmoothBump (E : Type*) [NormedAddCommGroup E] : E → ℝ :=
  fun x ↦ Real.smoothTransition (2 - ‖x‖ ^ 2)

private lemma contDiff_radialSmoothBump (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : ContDiff ℝ 1 (radialSmoothBump E) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

private lemma hasCompactSupport_radialSmoothBump (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    HasCompactSupport (radialSmoothBump E) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) 2)
    fun x hx ↦ by
    by_contra hnot
    have hgt : 2 < ‖x‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hnot
    exact hx (show radialSmoothBump E x = 0 from
      Real.smoothTransition.zero_of_nonpos (by nlinarith))

private lemma radialSmoothBump_eq_one_of_norm_le_one {E : Type*} [NormedAddCommGroup E]
    {x : E} (hx : ‖x‖ ≤ 1) : radialSmoothBump E x = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg x])

private lemma lintegral_radialSmoothBump_rpow_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p : ℝ} :
    0 < ∫⁻ x, ‖radialSmoothBump E x‖ₑ ^ p ∂volume := by
  refine lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : E) zero_lt_one) ?_
  calc volume (Metric.ball (0 : E) 1)
      = ∫⁻ _ in Metric.ball (0 : E) 1, (1 : ℝ≥0∞) ∂volume := (setLIntegral_one _).symm
    _ = ∫⁻ x in Metric.ball (0 : E) 1, ‖radialSmoothBump E x‖ₑ ^ p ∂volume := by
        refine setLIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
        rw [radialSmoothBump_eq_one_of_norm_le_one (mem_ball_zero_iff.1 hx).le,
          eNorm_one, ENNReal.one_rpow]
    _ ≤ _ := setLIntegral_le_lintegral _ _

private lemma lintegral_radialSmoothBump_rpow_lt_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, ‖radialSmoothBump E x‖ₑ ^ p ∂volume < ∞ := by
  have hbound : ∀ x, ‖radialSmoothBump E x‖ₑ ^ p ≤
      (Metric.closedBall (0 : E) 2).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := fun x ↦ by
    by_cases hx : x ∈ Metric.closedBall (0 : E) 2
    · rw [Set.indicator_of_mem hx]
      have h1 : ‖radialSmoothBump E x‖ₑ ≤ 1 := by
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_one.2 (Real.smoothTransition.abs_le_one _)
      exact (ENNReal.rpow_le_rpow h1 hp.le).trans_eq (ENNReal.one_rpow p)
    · have hgt : 2 < ‖x‖ := by
        simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
      have hu0 : radialSmoothBump E x = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith)
      rw [Set.indicator_of_notMem hx, hu0, eNorm_zero, ENNReal.zero_rpow_of_pos hp]
  refine lt_of_le_of_lt (lintegral_mono hbound) ?_
  rw [lintegral_indicator measurableSet_closedBall, setLIntegral_one]
  exact measure_closedBall_lt_top

private lemma lintegral_fderiv_radialSmoothBump_lt_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∫⁻ y, ‖fderiv ℝ (radialSmoothBump E) y‖ₑ ∂volume < ∞ := by
  have hint : Integrable (fun y ↦ ‖fderiv ℝ (radialSmoothBump E) y‖) (volume : Measure E) :=
    ((contDiff_radialSmoothBump E).continuous_fderiv one_ne_zero).norm
      |>.integrable_of_hasCompactSupport
        ((hasCompactSupport_radialSmoothBump E).fderiv ℝ).norm
  simpa only [hasFiniteIntegral_iff_eNorm, eNorm_norm] using hint.hasFiniteIntegral

private lemma lintegral_comp_smul_volume {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {lam : ℝ} (hlam : 0 < lam) (g : E → ℝ≥0∞) :
    ∫⁻ x, g (lam • x) ∂volume =
      ENNReal.ofReal (lam ^ (-(Module.finrank ℝ E : ℝ))) * ∫⁻ w, g w ∂volume := by
  rw [Measure.lintegral_comp_smul volume g hlam.ne',
    abs_of_pos (inv_pos.2 (pow_pos hlam _)), Real.rpow_neg hlam.le, Real.rpow_natCast]

/-- **Non-vacuity base-case witness** for `μ = volume`. -/
theorem exists_gagliardoNirenberg_positive_witness
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hn : 2 ≤ Module.finrank ℝ E) :
    ∃ u : E → ℝ, ContDiff ℝ 1 u ∧ HasCompactSupport u ∧
      0 < (∫⁻ x, ‖u x‖ₑ ^ ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1))
            ∂volume) ^ (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) ∧
      (∫⁻ x, ‖u x‖ₑ ^ ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) ∂volume) ^
          (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) ≤
        (weightedGagliardoNirenbergConst E : ℝ≥0∞) * ∫⁻ y, ‖fderiv ℝ u y‖ₑ ∂volume ∧
      (weightedGagliardoNirenbergConst E : ℝ≥0∞) * ∫⁻ y, ‖fderiv ℝ u y‖ₑ ∂volume < ∞ := by
  refine ⟨radialSmoothBump E, contDiff_radialSmoothBump E, hasCompactSupport_radialSmoothBump E,
    ENNReal.rpow_pos lintegral_radialSmoothBump_rpow_pos
      (lintegral_radialSmoothBump_rpow_lt_top (oneStar_pos hn)).ne,
    lintegral_rpow_oneStar_volume_le hn (contDiff_radialSmoothBump E)
      (hasCompactSupport_radialSmoothBump E),
    ENNReal.mul_lt_top ENNReal.coe_lt_top lintegral_fderiv_radialSmoothBump_lt_top⟩

/-- **Non-vacuity singular-measure witness** for `μ = Measure.dirac 0`. -/
theorem exists_dirac_gagliardoNirenberg_witness
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hn : 2 ≤ Module.finrank ℝ E) :
    ∃ u : E → ℝ, ContDiff ℝ 1 u ∧ HasCompactSupport u ∧
      (∫⁻ x, ‖u x‖ₑ ^ ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1))
            ∂(Measure.dirac (0 : E))) ^
          (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) = 1 ∧
      (∀ᵐ y ∂volume, uncenteredMeasureMaximalFunction volume (Measure.dirac (0 : E)) y < ∞) ∧
      ∫⁻ y, ‖fderiv ℝ u y‖ₑ *
        uncenteredMeasureMaximalFunction volume (Measure.dirac (0 : E)) y ^
          (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) ∂volume < ∞ := by
  have hNontriv : Nontrivial E := Module.nontrivial_of_finrank_pos (lt_of_lt_of_le two_pos hn)
  set u := radialSmoothBump E
  have hu : ContDiff ℝ 1 u := contDiff_radialSmoothBump E
  have h2u : HasCompactSupport u := hasCompactSupport_radialSmoothBump E
  have hlhs :
      (∫⁻ x, ‖u x‖ₑ ^ ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1))
            ∂(Measure.dirac (0 : E))) ^
          (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) = 1 := by
    rw [lintegral_dirac' _ (hu.continuous.eNorm.measurable.pow_const _),
      show u 0 = 1 from radialSmoothBump_eq_one_of_norm_le_one (x := (0 : E)) (by simp),
      eNorm_one, ENNReal.one_rpow, ENNReal.one_rpow]
  have hM_bound : ∀ y : E, y ≠ 0 →
      uncenteredMeasureMaximalFunction volume (Measure.dirac (0 : E)) y ≤
        ENNReal.ofReal ((‖y‖ / 2) ^ Module.finrank ℝ E)⁻¹ *
          (volume (Metric.ball (0 : E) 1))⁻¹ := fun y hy ↦ by
    refine uncenteredMeasureMaximalFunction_le fun c r hyc ↦ ?_
    by_cases h0 : (0 : E) ∈ Metric.ball c r
    · have hr_gt : ‖y‖ / 2 < r := by
        have htri : ‖y‖ ≤ dist y c + dist c 0 := by
          simpa only [dist_zero_right] using dist_triangle y c 0
        linarith [Metric.mem_ball.1 hyc, Metric.mem_ball'.1 h0]
      have hvol_ge :
          ENNReal.ofReal ((‖y‖ / 2) ^ Module.finrank ℝ E) * volume (Metric.ball (0 : E) 1) ≤
            volume (Metric.ball c r) := by
        rw [Measure.addHaar_ball_of_pos volume c (lt_trans (by positivity) hr_gt)]
        gcongr
      have hy2_pos : 0 < (‖y‖ / 2) ^ Module.finrank ℝ E :=
        pow_pos (div_pos (norm_pos_iff.2 hy) zero_lt_two) _
      rw [show Measure.dirac (0 : E) (Metric.ball c r) = 1 by simp [h0], one_div]
      refine (ENNReal.inv_le_inv.2 hvol_ge).trans_eq ?_
      rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 hy2_pos).ne')
        (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_inv_of_pos hy2_pos]
    · simp [h0]
  have hM_ae : ∀ᵐ y ∂volume,
      uncenteredMeasureMaximalFunction volume (Measure.dirac (0 : E)) y < ∞ := by
    rw [Filter.eventually_iff, mem_ae_iff]
    refine measure_mono_null (fun y hy ↦ ?_) (measure_singleton (0 : E))
    by_contra hne
    exact hy ((hM_bound y hne).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.inv_lt_top.2 (Metric.measure_ball_pos volume 0 zero_lt_one))))
  have hrhs : ∫⁻ y, ‖fderiv ℝ u y‖ₑ *
      uncenteredMeasureMaximalFunction volume (Measure.dirac (0 : E)) y ^
        (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) ∂volume < ∞ := by
    have hq0 : 0 ≤ (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) := by
      rw [← one_div_oneStar]; exact (one_div_pos.2 (oneStar_pos hn)).le
    set C0 : ℝ≥0∞ :=
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ Module.finrank ℝ E)⁻¹ *
          (volume (Metric.ball (0 : E) 1))⁻¹) ^
        (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ))
    have hC0 : C0 < ∞ := ENNReal.rpow_lt_top_of_nonneg hq0
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.inv_ne_top.2 (Metric.measure_ball_pos volume 0 zero_lt_one).ne'))
    have hpt : ∀ y : E,
        ‖fderiv ℝ u y‖ₑ *
            uncenteredMeasureMaximalFunction volume (Measure.dirac (0 : E)) y ^
              (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) ≤
          C0 * ‖fderiv ℝ u y‖ₑ := fun y ↦ by
      by_cases hy : ‖y‖ < 1
      · have hev : u =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := by
          filter_upwards [Metric.ball_mem_nhds y (sub_pos.2 hy)] with z hz
          have hdist : ‖z - y‖ < 1 - ‖y‖ := by
            simpa only [dist_eq_norm] using Metric.mem_ball.1 hz
          have hz1 : ‖z‖ ≤ 1 := by
            simpa only [sub_add_cancel] using (norm_add_le (z - y) y).trans (by linarith)
          exact radialSmoothBump_eq_one_of_norm_le_one hz1
        have hf0 : fderiv ℝ u y = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply (1 : ℝ)
        simp [hf0]
      · have hy1 : 1 ≤ ‖y‖ := not_lt.1 hy
        have hM_y := hM_bound y (by intro h0; subst h0; norm_num at hy1)
        have hM_C0 : uncenteredMeasureMaximalFunction volume (Measure.dirac (0 : E)) y ≤
            ENNReal.ofReal ((1 / 2 : ℝ) ^ Module.finrank ℝ E)⁻¹ *
              (volume (Metric.ball (0 : E) 1))⁻¹ := by
          refine hM_y.trans ?_; gcongr
        rw [mul_comm C0]; dsimp only [C0]; gcongr
    calc ∫⁻ y, ‖fderiv ℝ u y‖ₑ *
            uncenteredMeasureMaximalFunction volume (Measure.dirac (0 : E)) y ^
              (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) ∂volume
        ≤ ∫⁻ y, C0 * ‖fderiv ℝ u y‖ₑ ∂volume := lintegral_mono hpt
      _ = C0 * ∫⁻ y, ‖fderiv ℝ u y‖ₑ ∂volume := lintegral_const_mul' _ _ hC0.ne
      _ < ∞ := ENNReal.mul_lt_top hC0 lintegral_fderiv_radialSmoothBump_lt_top
  exact ⟨u, hu, h2u, hlhs, hM_ae, hrhs⟩

/-- **Scaling sharpness of `oneStar n`**: for `n = Module.finrank ℝ E ≥ 2` and any positive
exponent `p ≠ oneStar n`, no uniform unweighted inequality
`(∫⁻ x, ‖u x‖ₑ ^ p ∂volume) ^ (1 / p) ≤ C * ∫⁻ y, ‖fderiv ℝ u y‖ₑ ∂volume` holds across all
compactly supported `C¹` functions `u : E → ℝ`. -/
theorem not_gagliardoNirenberg_of_exponent_ne_oneStar
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hn : 2 ≤ Module.finrank ℝ E)
    {p : ℝ} (hp : 0 < p) (hp_ne : p ≠ oneStar (Module.finrank ℝ E)) :
    ¬ ∃ C : ℝ≥0, ∀ {u : E → ℝ}, ContDiff ℝ 1 u → HasCompactSupport u →
      (∫⁻ x, ‖u x‖ₑ ^ p ∂volume) ^ (1 / p) ≤ (C : ℝ≥0∞) * ∫⁻ y, ‖fderiv ℝ u y‖ₑ ∂volume := by
  rintro ⟨C, hC⟩
  set n : ℕ := Module.finrank ℝ E
  set u := radialSmoothBump E
  have hu : ContDiff ℝ 1 u := contDiff_radialSmoothBump E
  have hL_lt : (∫⁻ x, ‖u x‖ₑ ^ p ∂volume) ^ (1 / p) < ∞ := ENNReal.rpow_lt_top_of_nonneg
    (one_div_pos.2 hp).le (lintegral_radialSmoothBump_rpow_lt_top hp).ne
  have hL_pos : 0 < (∫⁻ x, ‖u x‖ₑ ^ p ∂volume) ^ (1 / p) := ENNReal.rpow_pos
    lintegral_radialSmoothBump_rpow_pos (lintegral_radialSmoothBump_rpow_lt_top hp).ne
  have hscale : ∀ {lam : ℝ}, 0 < lam →
      ENNReal.ofReal (lam ^ (-(n : ℝ) / p)) * (∫⁻ x, ‖u x‖ₑ ^ p ∂volume) ^ (1 / p) ≤
        (C : ℝ≥0∞) * ENNReal.ofReal (lam ^ (1 - (n : ℝ))) *
          ∫⁻ y, ‖fderiv ℝ u y‖ₑ ∂volume := by
    intro lam hlam
    let ul : E → ℝ := fun x ↦ u (lam • x)
    have hul_cd : ContDiff ℝ 1 ul := hu.comp (contDiff_const.smul contDiff_id)
    have hul_supp : HasCompactSupport ul := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : E) (2 / lam)) fun x hx ↦ ?_
      by_contra hnot
      have hgt : 2 / lam < ‖x‖ := by
        simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hnot
      have hgt2 : 2 < ‖lam • x‖ := by
        rw [norm_smul, Real.norm_of_nonneg hlam.le]; exact (div_lt_iff₀' hlam).1 hgt
      exact hx (show ul x = 0 from Real.smoothTransition.zero_of_nonpos (by nlinarith))
    have hL_eq : (∫⁻ x, ‖ul x‖ₑ ^ p ∂volume) ^ (1 / p) =
        ENNReal.ofReal (lam ^ (-(n : ℝ) / p)) * (∫⁻ w, ‖u w‖ₑ ^ p ∂volume) ^ (1 / p) := by
      rw [show (fun x ↦ ‖ul x‖ₑ ^ p) = fun x ↦ ‖u (lam • x)‖ₑ ^ p from rfl,
        lintegral_comp_smul_volume hlam (fun w ↦ ‖u w‖ₑ ^ p),
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hp).le,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hlam _),
        ← Real.rpow_mul hlam.le, mul_one_div]
    have hR_eq : ∫⁻ y, ‖fderiv ℝ ul y‖ₑ ∂volume =
        ENNReal.ofReal (lam ^ (1 - (n : ℝ))) * ∫⁻ w, ‖fderiv ℝ u w‖ₑ ∂volume := by
      have hf_eq : ∀ y : E,
          ‖fderiv ℝ ul y‖ₑ = ENNReal.ofReal lam * ‖fderiv ℝ u (lam • y)‖ₑ := fun y ↦ by
        have hd : HasFDerivAt ul (lam • fderiv ℝ u (lam • y)) y := by
          simpa [ul, Function.comp_def, ContinuousLinearMap.comp_smul] using
            ((hu.differentiable one_ne_zero (lam • y)).hasFDerivAt.comp y
              ((hasFDerivAt_id y).const_smul lam))
        rw [hd.fderiv, eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos hlam]
      rw [lintegral_congr hf_eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_comp_smul_volume hlam (fun w ↦ ‖fderiv ℝ u w‖ₑ), ← mul_assoc,
        ← ENNReal.ofReal_mul hlam.le]
      congr 2; conv_lhs => arg 1; rw [← Real.rpow_one lam]
      rw [← Real.rpow_add hlam, ← sub_eq_add_neg]
    calc ENNReal.ofReal (lam ^ (-(n : ℝ) / p)) * (∫⁻ x, ‖u x‖ₑ ^ p ∂volume) ^ (1 / p)
        = (∫⁻ x, ‖ul x‖ₑ ^ p ∂volume) ^ (1 / p) := hL_eq.symm
      _ ≤ (C : ℝ≥0∞) * ∫⁻ y, ‖fderiv ℝ ul y‖ₑ ∂volume := hC hul_cd hul_supp
      _ = _ := by rw [hR_eq]; ring
  set L : ℝ := ((∫⁻ x, ‖u x‖ₑ ^ p ∂volume) ^ (1 / p)).toReal
  set R : ℝ := ((C : ℝ≥0∞) * ∫⁻ y, ‖fderiv ℝ u y‖ₑ ∂volume).toReal
  have hL_real_pos : 0 < L := ENNReal.toReal_pos hL_pos.ne' hL_lt.ne
  have hR_fin : (C : ℝ≥0∞) * ∫⁻ y, ‖fderiv ℝ u y‖ₑ ∂volume ≠ ∞ :=
    (ENNReal.mul_lt_top ENNReal.coe_lt_top lintegral_fderiv_radialSmoothBump_lt_top).ne
  set δ : ℝ := 1 - (n : ℝ) + (n : ℝ) / p
  have hδ : δ ≠ 0 := fun h0 ↦ hp_ne <| by
    have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hnp : (n : ℝ) / p = (n : ℝ) - 1 := by linarith
    rw [oneStar_def, ← hnp, div_div_eq_mul_div,
      mul_div_cancel_left₀ _ (by linarith : (n : ℝ) ≠ 0)]
  let lam : ℝ := (L / (2 * (R + 1))) ^ (1 / δ)
  have hlam : 0 < lam := Real.rpow_pos_of_pos (div_pos hL_real_pos (by positivity)) _
  have hsc_real : lam ^ (-(n : ℝ) / p) * L ≤ lam ^ (1 - (n : ℝ)) * R := by
    have hsc := hscale hlam
    have hlhs : ENNReal.ofReal (lam ^ (-(n : ℝ) / p)) *
        (∫⁻ x, ‖u x‖ₑ ^ p ∂volume) ^ (1 / p) = ENNReal.ofReal (lam ^ (-(n : ℝ) / p) * L) := by
      rw [← ENNReal.ofReal_toReal hL_lt.ne, ← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _)]
    have hrhs : (C : ℝ≥0∞) * ENNReal.ofReal (lam ^ (1 - (n : ℝ))) *
        ∫⁻ y, ‖fderiv ℝ u y‖ₑ ∂volume = ENNReal.ofReal (lam ^ (1 - (n : ℝ)) * R) := by
      rw [mul_comm (C : ℝ≥0∞), mul_assoc, ← ENNReal.ofReal_toReal hR_fin,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _)]
    rw [hlhs, hrhs, ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hlam.le _)
      ENNReal.toReal_nonneg)] at hsc; exact hsc
  have hL_le : L ≤ R * (L / (2 * (R + 1))) := by
    have hmul := mul_le_mul_of_nonneg_left hsc_real (Real.rpow_pos_of_pos hlam ((n : ℝ) / p)).le
    have hleft : lam ^ ((n : ℝ) / p) * (lam ^ (-(n : ℝ) / p) * L) = L := by
      rw [← mul_assoc, ← Real.rpow_add hlam, show (n : ℝ) / p + -(n : ℝ) / p = 0 by ring,
        Real.rpow_zero, one_mul]
    have hright : lam ^ ((n : ℝ) / p) * (lam ^ (1 - (n : ℝ)) * R) = R * lam ^ δ := by
      rw [← mul_assoc, mul_comm (lam ^ ((n : ℝ) / p) * lam ^ (1 - (n : ℝ))) R,
        ← Real.rpow_add hlam, show (n : ℝ) / p + (1 - (n : ℝ)) = δ by dsimp only [δ]; ring]
    have hlamδ : lam ^ δ = L / (2 * (R + 1)) := by
      dsimp only [lam]
      rw [← Real.rpow_mul (div_pos hL_real_pos (by positivity)).le,
        one_div_mul_cancel hδ, Real.rpow_one]
    rw [hleft, hright, hlamδ] at hmul; exact hmul
  have hcontra : R * (L / (2 * (R + 1))) < L :=
    calc R * (L / (2 * (R + 1))) = (R / (R + 1)) * (L / 2) := by field_simp
      _ < 1 * (L / 2) := by gcongr; rw [div_lt_one (by positivity)]; linarith
      _ < L := by linarith
  linarith

end WeightedGNS

end MeasureTheory
