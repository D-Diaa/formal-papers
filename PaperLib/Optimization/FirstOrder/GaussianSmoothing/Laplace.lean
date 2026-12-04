/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Real Essential Suprema, Laplace's Principle for Exponential Moments, and Uniform Tail Dominance

On a probability space `(Ω, ν)`, the cumulant-generating rate
`(1 / N) * log (∫ x, exp (N * g x) ∂ν)` of an essentially bounded-above measurable real observable
`g : Ω → ℝ` converges as `N → +∞` to the real essential supremum
`realEssSup ν g = sInf {a : ℝ | ν {x | g x ≤ a} = 1}` rather than the raw pointwise supremum.

This module establishes unconditional boundedness from below of the set of almost-sure real upper
bounds on any probability space, almost-sure attainment and least-upper-bound characterizations of
`realEssSup`, parameter Lipschitz continuity, finite-`N` upper and slice-probability lower bounds
on exponential moments `expMoment`, Laplace's principle for individual observables and uniform
parameter suprema, exponential decay of exterior-to-peak ratios across a strict essential-supremum
gap, uniform local dominance `G_N(w) > v_N` near a maximizer under positive near-optimal slice
probability, and explicit two-point and null-modification sharpness witnesses.

## Main declarations

* `PaperLib.Optimization.realEssSup`, `PaperLib.Optimization.expMoment`: real-valued essential
  supremum `sInf {a : ℝ | ν {x | g x ≤ a} = 1}` and exponential moment
  `∫ x, Real.exp (N * g x) ∂ν` on a probability space `(Ω, ν)`.
* `PaperLib.Optimization.bddBelow_upperBounds_ae`, `PaperLib.Optimization.ae_le_realEssSup`,
  `PaperLib.Optimization.realEssSup_le_iff`,
  `PaperLib.Optimization.measure_gt_realEssSup_sub_pos`,
  `PaperLib.Optimization.measure_ge_realEssSup_sub_pos`,
  `PaperLib.Optimization.integral_le_realEssSup`: unconditional lower boundedness of almost-sure
  upper bounds, almost-sure attainment, least-upper-bound equivalence, positive probability of
  near-optimal slices, and expectation domination.
* `PaperLib.Optimization.realEssSup_const`, `PaperLib.Optimization.realEssSup_mono_ae`,
  `PaperLib.Optimization.realEssSup_add_const`,
  `PaperLib.Optimization.abs_realEssSup_sub_le_of_ae`,
  `PaperLib.Optimization.abs_realEssSup_param_sub_le`: constant, monotonicity, shift, and
  parameter-Lipschitz properties of `realEssSup`.
* `PaperLib.Optimization.expMoment_pos`,
  `PaperLib.Optimization.expMoment_le_exp_mul_realEssSup`,
  `PaperLib.Optimization.log_expMoment_div_le_realEssSup`,
  `PaperLib.Optimization.mul_exp_le_expMoment_of_measure_ge`,
  `PaperLib.Optimization.tendsto_log_expMoment_div_atTop`: finite-`N` sandwich bounds and
  Laplace's principle `(1 / N) * log (expMoment ν N g) → realEssSup ν g` as `N → +∞`.
* `PaperLib.Optimization.tendsto_log_sSup_expMoment_div_atTop`,
  `PaperLib.Optimization.tendsto_sSup_expMoment_div_atTop_zero`,
  `PaperLib.Optimization.exists_ball_gt_expMoment_mul_exp_neg`: uniform-supremum Laplace
  principle over nonempty parameter sets, exponential exterior-to-peak ratio decay
  `s_N / v_N → 0`, and uniform local dominance `v_N < G_N(w)` on small balls around `wStar`.
* `PaperLib.Optimization.realEssSup_bool_uniform`,
  `PaperLib.Optimization.tendsto_log_expMoment_bool_uniform`,
  `PaperLib.Optimization.realEssSup_indicator_singleton_lt_iSup`: explicit two-point and null-set
  modification witnesses separating `realEssSup` from `⨆ x, g x`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.Optimization

/-! ### Real essential supremum on probability spaces -/

section RealEssSup

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)

/-- Real-valued essential supremum `sInf {a : ℝ | ν {x | g x ≤ a} = 1}` on `(Ω, ν)`. -/
@[expose]
def realEssSup (g : Ω → ℝ) : ℝ :=
  sInf {a : ℝ | ν {x : Ω | g x ≤ a} = 1}

/-- Exponential moment `∫ x, Real.exp (N * g x) ∂ν` of `g : Ω → ℝ` at inverse-temperature `N`. -/
@[expose]
def expMoment (N : ℝ) (g : Ω → ℝ) : ℝ :=
  ∫ x, Real.exp (N * g x) ∂ν

/-- Defining formula for `PaperLib.Optimization.realEssSup`. -/
theorem realEssSup_def (g : Ω → ℝ) :
    realEssSup ν g = sInf {a : ℝ | ν {x : Ω | g x ≤ a} = 1} := rfl

/-- Defining formula for `PaperLib.Optimization.expMoment`. -/
theorem expMoment_def (N : ℝ) (g : Ω → ℝ) :
    expMoment ν N g = ∫ x, Real.exp (N * g x) ∂ν := rfl

variable {ν} [IsProbabilityMeasure ν]

/-- On a probability space `(Ω, ν)`, for `ν`-a.e. measurable `g : Ω → ℝ`,
`ν {x | g x ≤ a} = 1 ↔ ∀ᵐ x ∂ν, g x ≤ a`. -/
theorem measure_le_eq_one_iff_ae_le {g : Ω → ℝ} (hg : AEMeasurable g ν) (a : ℝ) :
    ν {x : Ω | g x ≤ a} = 1 ↔ ∀ᵐ x ∂ν, g x ≤ a :=
  (mem_ae_iff_prob_eq_one₀ (hg.nullMeasurable measurableSet_Iic)).symm

/-- On any probability space `(Ω, ν)`, the set `{a : ℝ | ν {x | g x ≤ a} = 1}` of real almost-sure
upper bounds of any `ν`-a.e. measurable function `g : Ω → ℝ` is unconditionally bounded below. -/
theorem bddBelow_upperBounds_ae {g : Ω → ℝ} (hg : AEMeasurable g ν) :
    BddBelow {a : ℝ | ν {x : Ω | g x ≤ a} = 1} := by
  by_contra hnb
  have hex : ∀ n : ℕ, ∀ᵐ x ∂ν, g x ≤ -(n : ℝ) := fun n ↦ by
    rcases not_bddBelow_iff.1 hnb (-(n : ℝ)) with ⟨a, ha_mem, ha_lt⟩
    filter_upwards [(measure_le_eq_one_iff_ae_le hg a).1 ha_mem] with x hx
    exact hx.trans ha_lt.le
  obtain ⟨x, hx⟩ := (ae_all_iff.2 hex).exists
  obtain ⟨n, hn⟩ := exists_nat_gt (-g x)
  linarith [hx n]

/-- Nonemptiness criterion for `{a : ℝ | ν {x | g x ≤ a} = 1}` from an almost-sure upper bound. -/
theorem nonempty_upperBounds_ae_of_ae_le {g : Ω → ℝ} {M : ℝ} (hg : AEMeasurable g ν)
    (hM : ∀ᵐ x ∂ν, g x ≤ M) :
    {a : ℝ | ν {x : Ω | g x ≤ a} = 1}.Nonempty :=
  ⟨M, (measure_le_eq_one_iff_ae_le hg M).2 hM⟩

/-- Nonemptiness criterion for `{a : ℝ | ν {x | g x ≤ a} = 1}` from a pointwise upper bound. -/
theorem nonempty_upperBounds_ae_of_forall_le {g : Ω → ℝ} {M : ℝ} (hg : AEMeasurable g ν)
    (hM : ∀ x : Ω, g x ≤ M) :
    {a : ℝ | ν {x : Ω | g x ≤ a} = 1}.Nonempty :=
  nonempty_upperBounds_ae_of_ae_le hg (ae_of_all ν hM)

/-- Almost-sure upper bound property: if `g` is `ν`-a.e. measurable and bounded above a.e. by `M`,
then `g x ≤ realEssSup ν g` for `ν`-almost every `x`. -/
theorem ae_le_realEssSup {g : Ω → ℝ} {M : ℝ} (hg : AEMeasurable g ν)
    (hM : ∀ᵐ x ∂ν, g x ≤ M) :
    ∀ᵐ x ∂ν, g x ≤ realEssSup ν g := by
  have hne := nonempty_upperBounds_ae_of_ae_le hg hM
  have hall : ∀ n : ℕ, ∀ᵐ x ∂ν, g x ≤ realEssSup ν g + ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    have hlt : realEssSup ν g < realEssSup ν g + ((n : ℝ) + 1)⁻¹ := by
      rw [lt_add_iff_pos_right]; positivity
    obtain ⟨a, ha_mem, ha_lt⟩ := exists_lt_of_csInf_lt hne hlt
    filter_upwards [(measure_le_eq_one_iff_ae_le hg a).1 ha_mem] with x hx
    exact hx.trans ha_lt.le
  filter_upwards [ae_all_iff.2 hall] with x hx
  have htend : Tendsto (fun n : ℕ ↦ realEssSup ν g + ((n : ℝ) + 1)⁻¹)
      atTop (𝓝 (realEssSup ν g)) := by
    simpa using tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun (n : ℕ) ↦ one_div ((n : ℝ) + 1))
  exact le_of_tendsto_of_tendsto (b := atTop) tendsto_const_nhds htend (Eventually.of_forall hx)

/-- Measure-one attainment `ν {x | g x ≤ realEssSup ν g} = 1` for essentially bounded-above `g`. -/
theorem measure_le_realEssSup_eq_one {g : Ω → ℝ} {M : ℝ} (hg : AEMeasurable g ν)
    (hM : ∀ᵐ x ∂ν, g x ≤ M) :
    ν {x : Ω | g x ≤ realEssSup ν g} = 1 :=
  (measure_le_eq_one_iff_ae_le hg _).2 (ae_le_realEssSup hg hM)

/-- Least-upper-bound equivalence `realEssSup ν g ≤ a ↔ ν {x | g x ≤ a} = 1` whenever `g` is
`ν`-a.e. measurable and bounded above a.e. by `M`. -/
theorem realEssSup_le_iff {g : Ω → ℝ} {M a : ℝ} (hg : AEMeasurable g ν)
    (hM : ∀ᵐ x ∂ν, g x ≤ M) :
    realEssSup ν g ≤ a ↔ ν {x : Ω | g x ≤ a} = 1 := by
  constructor
  · intro hle
    rw [measure_le_eq_one_iff_ae_le hg a]
    filter_upwards [ae_le_realEssSup hg hM] with x hx
    exact hx.trans hle
  · intro ha
    exact csInf_le (bddBelow_upperBounds_ae hg) ha

/-- Almost-everywhere form of `realEssSup_le_iff`. -/
theorem realEssSup_le_iff_ae {g : Ω → ℝ} {M a : ℝ} (hg : AEMeasurable g ν)
    (hM : ∀ᵐ x ∂ν, g x ≤ M) :
    realEssSup ν g ≤ a ↔ ∀ᵐ x ∂ν, g x ≤ a :=
  (realEssSup_le_iff hg hM).trans (measure_le_eq_one_iff_ae_le hg a)

/-- Strict near-optimal slice positivity: for every `ε > 0`,
`0 < ν {x | realEssSup ν g - ε < g x}`. -/
theorem measure_gt_realEssSup_sub_pos {g : Ω → ℝ} {M ε : ℝ} (hg : AEMeasurable g ν)
    (hM : ∀ᵐ x ∂ν, g x ≤ M) (hε : 0 < ε) :
    0 < ν {x : Ω | realEssSup ν g - ε < g x} := by
  rw [pos_iff_ne_zero]
  intro hzero
  have hae : ∀ᵐ x ∂ν, g x ≤ realEssSup ν g - ε := by
    rw [measure_eq_zero_iff_ae_notMem] at hzero
    filter_upwards [hzero] with x hx
    exact not_lt.1 hx
  have hle := (realEssSup_le_iff_ae hg hM).2 hae
  linarith

/-- Closed near-optimal slice positivity: for every `ε > 0`,
`0 < ν {x | realEssSup ν g - ε ≤ g x}`. -/
theorem measure_ge_realEssSup_sub_pos {g : Ω → ℝ} {M ε : ℝ} (hg : AEMeasurable g ν)
    (hM : ∀ᵐ x ∂ν, g x ≤ M) (hε : 0 < ε) :
    0 < ν {x : Ω | realEssSup ν g - ε ≤ g x} :=
  (measure_gt_realEssSup_sub_pos hg hM hε).trans_le
    (measure_mono fun x (hx : realEssSup ν g - ε < g x) ↦ (le_of_lt hx : realEssSup ν g - ε ≤ g x))

/-- Positive real probability `0 < ν.real {x | realEssSup ν g - ε ≤ g x}` for `ε > 0`. -/
theorem measureReal_ge_realEssSup_sub_pos {g : Ω → ℝ} {M ε : ℝ} (hg : AEMeasurable g ν)
    (hM : ∀ᵐ x ∂ν, g x ≤ M) (hε : 0 < ε) :
    0 < ν.real {x : Ω | realEssSup ν g - ε ≤ g x} :=
  ENNReal.toReal_pos (measure_ge_realEssSup_sub_pos hg hM hε).ne' (measure_ne_top ν _)

/-- Expectation is bounded above by `realEssSup`: if `Integrable g ν` and `g ≤ M` a.e., then
`∫ x, g x ∂ν ≤ realEssSup ν g`. -/
theorem integral_le_realEssSup {g : Ω → ℝ} {M : ℝ} (hg : Integrable g ν)
    (hM : ∀ᵐ x ∂ν, g x ≤ M) :
    ∫ x, g x ∂ν ≤ realEssSup ν g := by
  calc ∫ x, g x ∂ν
      ≤ ∫ _x, realEssSup ν g ∂ν :=
        integral_mono_ae hg (integrable_const _) (ae_le_realEssSup hg.aemeasurable hM)
    _ = realEssSup ν g := by simp

/-- The real essential supremum of a constant function on a probability space is that constant. -/
@[simp]
theorem realEssSup_const (c : ℝ) : realEssSup (ν := ν) (fun _ ↦ c) = c := by
  have hc : ∀ᵐ _x : Ω ∂ν, c ≤ c := ae_of_all ν fun _ ↦ le_rfl
  refine le_antisymm ((realEssSup_le_iff_ae aemeasurable_const hc).2 hc) ?_
  obtain ⟨_, hx⟩ := (ae_le_realEssSup (ν := ν) aemeasurable_const hc).exists
  exact hx

/-- The real essential supremum of the zero function is `0`. -/
@[simp, grind =]
theorem realEssSup_zero : realEssSup (ν := ν) 0 = 0 :=
  realEssSup_const 0

/-- Almost-everywhere monotonicity of `realEssSup`. -/
theorem realEssSup_mono_ae {g₁ g₂ : Ω → ℝ} {M₁ M₂ : ℝ}
    (hg₁ : AEMeasurable g₁ ν) (hg₂ : AEMeasurable g₂ ν)
    (hM₁ : ∀ᵐ x ∂ν, g₁ x ≤ M₁) (hM₂ : ∀ᵐ x ∂ν, g₂ x ≤ M₂)
    (hle : ∀ᵐ x ∂ν, g₁ x ≤ g₂ x) :
    realEssSup ν g₁ ≤ realEssSup ν g₂ := by
  rw [realEssSup_le_iff_ae hg₁ hM₁]
  filter_upwards [hle, ae_le_realEssSup hg₂ hM₂] with x hx₁ hx₂
  exact hx₁.trans hx₂

/-- Almost-everywhere congruence of `realEssSup`. -/
theorem realEssSup_congr_ae {g₁ g₂ : Ω → ℝ} {M : ℝ} (hg₁ : AEMeasurable g₁ ν)
    (hM : ∀ᵐ x ∂ν, g₁ x ≤ M) (heq : g₁ =ᵐ[ν] g₂) :
    realEssSup ν g₁ = realEssSup ν g₂ := by
  have hg₂ : AEMeasurable g₂ ν := hg₁.congr heq
  have hM₂ : ∀ᵐ x ∂ν, g₂ x ≤ M := by
    filter_upwards [hM, heq] with x hx h12; rwa [← h12]
  exact le_antisymm
    (realEssSup_mono_ae hg₁ hg₂ hM hM₂ (heq.mono fun _ h ↦ h.le))
    (realEssSup_mono_ae hg₂ hg₁ hM₂ hM (heq.mono fun _ h ↦ h.ge))

/-- Translation equivariance `realEssSup ν (fun x ↦ g x + c) = realEssSup ν g + c`. -/
theorem realEssSup_add_const {g : Ω → ℝ} {M : ℝ} (hg : AEMeasurable g ν)
    (hM : ∀ᵐ x ∂ν, g x ≤ M) (c : ℝ) :
    realEssSup ν (fun x ↦ g x + c) = realEssSup ν g + c := by
  have hgc : AEMeasurable (fun x ↦ g x + c) ν := hg.add_const c
  have hMc : ∀ᵐ x ∂ν, g x + c ≤ M + c := hM.mono fun _ hx ↦ by linarith
  refine le_antisymm ?_ ?_
  · rw [realEssSup_le_iff_ae hgc hMc]
    exact (ae_le_realEssSup hg hM).mono fun _ hx ↦ by linarith
  · have hle : realEssSup ν g ≤ realEssSup ν (fun x ↦ g x + c) - c := by
      rw [realEssSup_le_iff_ae hg hM]
      exact (ae_le_realEssSup hgc hMc).mono fun _ hx ↦ by linarith
    linarith

/-- Almost-sure uniform perturbation bound `|realEssSup ν g₁ - realEssSup ν g₂| ≤ C`. -/
theorem abs_realEssSup_sub_le_of_ae {g₁ g₂ : Ω → ℝ} {M C : ℝ}
    (hg₁ : AEMeasurable g₁ ν) (hg₂ : AEMeasurable g₂ ν)
    (hM : ∀ᵐ x ∂ν, g₁ x ≤ M) (hC : ∀ᵐ x ∂ν, |g₁ x - g₂ x| ≤ C) :
    |realEssSup ν g₁ - realEssSup ν g₂| ≤ C := by
  have hM₂ : ∀ᵐ x ∂ν, g₂ x ≤ M + C := by
    filter_upwards [hM, hC] with x hx₁ hxC
    linarith [(abs_le.1 hxC).1]
  refine abs_le.2 ⟨?_, ?_⟩
  · have hM₁C : ∀ᵐ x ∂ν, g₁ x + C ≤ M + C := hM.mono fun _ hx ↦ by linarith
    have h1 : realEssSup ν g₂ ≤ realEssSup ν (fun x ↦ g₁ x + C) := by
      refine realEssSup_mono_ae hg₂ (hg₁.add_const C) hM₂ hM₁C ?_
      filter_upwards [hC] with x hxC
      linarith [(abs_le.1 hxC).1]
    rw [realEssSup_add_const hg₁ hM C] at h1
    linarith
  · have hM₂C : ∀ᵐ x ∂ν, g₂ x + C ≤ M + 2 * C := hM₂.mono fun _ hx ↦ by linarith
    have h2 : realEssSup ν g₁ ≤ realEssSup ν (fun x ↦ g₂ x + C) := by
      refine realEssSup_mono_ae hg₁ (hg₂.add_const C) hM hM₂C ?_
      filter_upwards [hC] with x hxC
      linarith [(abs_le.1 hxC).2]
    rw [realEssSup_add_const hg₂ hM₂ C] at h2
    linarith

/-- Parameter-Lipschitzness of `w ↦ realEssSup ν (f w)` on any pseudometric space `W`. -/
theorem abs_realEssSup_param_sub_le {W : Type*} [PseudoMetricSpace W]
    {f : W → Ω → ℝ} {M L₀ : ℝ} (hf : ∀ w : W, AEMeasurable (f w) ν)
    (hM : ∀ w : W, ∀ᵐ x ∂ν, f w x ≤ M)
    (hlip : ∀ w₁ w₂ : W, ∀ᵐ x ∂ν, |f w₁ x - f w₂ x| ≤ L₀ * dist w₁ w₂)
    (w₁ w₂ : W) :
    |realEssSup ν (f w₁) - realEssSup ν (f w₂)| ≤ L₀ * dist w₁ w₂ :=
  abs_realEssSup_sub_le_of_ae (hf w₁) (hf w₂) (hM w₁) (hlip w₁ w₂)

/-- Continuity of `w ↦ realEssSup ν (f w)` under parameter-uniform Lipschitzness. -/
theorem continuous_realEssSup_param {W : Type*} [PseudoMetricSpace W]
    {f : W → Ω → ℝ} {M L₀ : ℝ} (hf : ∀ w : W, AEMeasurable (f w) ν)
    (hM : ∀ w : W, ∀ᵐ x ∂ν, f w x ≤ M)
    (hlip : ∀ w₁ w₂ : W, ∀ᵐ x ∂ν, |f w₁ x - f w₂ x| ≤ L₀ * dist w₁ w₂) :
    Continuous (fun w : W ↦ realEssSup ν (f w)) := by
  have hlip' : LipschitzWith (Real.toNNReal |L₀|) (fun w : W ↦ realEssSup ν (f w)) :=
    LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
      rw [Real.dist_eq, Real.coe_toNNReal _ (abs_nonneg L₀)]
      exact (abs_realEssSup_param_sub_le hf hM hlip w₁ w₂).trans
        (mul_le_mul_of_nonneg_right (le_abs_self L₀) dist_nonneg)
  exact hlip'.continuous

end RealEssSup

/-! ### Non-asymptotic sandwich and Laplace's principle for exponential moments -/

section LaplacePrinciple

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

/-- For `0 ≤ N` and `ν`-a.e. measurable `g` bounded above a.e. by `M`, `x ↦ exp (N * g x)` is
`ν`-integrable. -/
theorem integrable_exp_mul_of_bddAbove {N M : ℝ} {g : Ω → ℝ} (hN : 0 ≤ N)
    (hg : AEMeasurable g ν) (hM : ∀ᵐ x ∂ν, g x ≤ M) :
    Integrable (fun x : Ω ↦ Real.exp (N * g x)) ν := by
  refine Integrable.of_bound
    ((Real.continuous_exp.measurable.comp_aemeasurable (hg.const_mul N)).aestronglyMeasurable)
    (Real.exp (N * M)) ?_
  filter_upwards [hM] with x hx
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx hN)

/-- Strict positivity `0 < expMoment ν N g` for `0 ≤ N` and essentially bounded-above `g`. -/
theorem expMoment_pos {N M : ℝ} {g : Ω → ℝ} (hN : 0 ≤ N) (hg : AEMeasurable g ν)
    (hM : ∀ᵐ x ∂ν, g x ≤ M) :
    0 < expMoment ν N g := by
  rw [expMoment_def, integral_pos_iff_support_of_nonneg (fun _ ↦ Real.exp_nonneg _)
    (integrable_exp_mul_of_bddAbove hN hg hM)]
  have hsupp : Function.support (fun x : Ω ↦ Real.exp (N * g x)) = univ :=
    eq_univ_of_forall fun x ↦ (Real.exp_pos _).ne'
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- Upper bound `expMoment ν N g ≤ Real.exp (N * realEssSup ν g)` for `0 ≤ N`. -/
theorem expMoment_le_exp_mul_realEssSup {N M : ℝ} {g : Ω → ℝ} (hN : 0 ≤ N)
    (hg : AEMeasurable g ν) (hM : ∀ᵐ x ∂ν, g x ≤ M) :
    expMoment ν N g ≤ Real.exp (N * realEssSup ν g) := by
  rw [expMoment_def]
  calc ∫ x : Ω, Real.exp (N * g x) ∂ν
      ≤ ∫ _x : Ω, Real.exp (N * realEssSup ν g) ∂ν := by
        refine integral_mono_ae (integrable_exp_mul_of_bddAbove hN hg hM)
          (integrable_const _) ?_
        filter_upwards [ae_le_realEssSup hg hM] with x hx
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx hN)
    _ = Real.exp (N * realEssSup ν g) := by simp

/-- Normalized cumulant upper bound `log (expMoment ν N g) / N ≤ realEssSup ν g` for `0 < N`. -/
theorem log_expMoment_div_le_realEssSup {N M : ℝ} {g : Ω → ℝ} (hN : 0 < N)
    (hg : AEMeasurable g ν) (hM : ∀ᵐ x ∂ν, g x ≤ M) :
    Real.log (expMoment ν N g) / N ≤ realEssSup ν g := by
  rw [div_le_iff₀' hN]
  have hle := Real.log_le_log (expMoment_pos hN.le hg hM)
    (expMoment_le_exp_mul_realEssSup hN.le hg hM)
  rwa [Real.log_exp] at hle

/-- Lower bound `c * Real.exp (N * a) ≤ expMoment ν N g` whenever `ν.real {x | a ≤ g x} ≥ c`
and `0 ≤ N`. -/
theorem mul_exp_le_expMoment_of_measure_ge {N M a c : ℝ} {g : Ω → ℝ} (hN : 0 ≤ N)
    (hg : AEMeasurable g ν) (hM : ∀ᵐ x ∂ν, g x ≤ M)
    (hc : c ≤ ν.real {x : Ω | a ≤ g x}) :
    c * Real.exp (N * a) ≤ expMoment ν N g := by
  let g' := hg.mk g
  have hgg' : g =ᵐ[ν] g' := hg.ae_eq_mk
  let S : Set Ω := {x : Ω | a ≤ g' x}
  have hS_meas : MeasurableSet S := hg.measurable_mk measurableSet_Ici
  have hS_ae : ({x : Ω | a ≤ g x} : Set Ω) =ᵐ[ν] S :=
    hgg'.mono fun x hx ↦ by simp [S, hx]
  have hc' : c ≤ ν.real S := by
    rwa [measureReal_def, measure_congr hS_ae, ← measureReal_def] at hc
  have hint := integrable_exp_mul_of_bddAbove hN hg hM
  rw [expMoment_def]
  calc c * Real.exp (N * a)
      ≤ ν.real S * Real.exp (N * a) :=
        mul_le_mul_of_nonneg_right hc' (Real.exp_nonneg _)
    _ = ∫ _x in S, Real.exp (N * a) ∂ν := by simp [smul_eq_mul]
    _ ≤ ∫ x in S, Real.exp (N * g x) ∂ν := by
        refine setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_ne_top ν S))
          hint.integrableOn ?_
        filter_upwards [ae_restrict_of_ae hgg', ae_restrict_mem hS_meas] with x hx hmem
        rw [hx]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hmem hN)
    _ ≤ ∫ x, Real.exp (N * g x) ∂ν :=
        setIntegral_le_integral hint (ae_of_all _ fun _ ↦ Real.exp_nonneg _)

/-- Finite-`N` lower bound on `Real.log (expMoment ν N g) / N` in terms of the near-optimal slice
probability `p_ε = ν.real {x | realEssSup ν g - ε ≤ g x}` for `0 < ε` and `0 < N`. -/
theorem realEssSup_sub_add_log_div_le_log_expMoment_div {N M ε : ℝ} {g : Ω → ℝ}
    (hN : 0 < N) (hε : 0 < ε) (hg : AEMeasurable g ν) (hM : ∀ᵐ x ∂ν, g x ≤ M) :
    realEssSup ν g - ε +
        Real.log (ν.real {x : Ω | realEssSup ν g - ε ≤ g x}) / N ≤
      Real.log (expMoment ν N g) / N := by
  set p := ν.real {x : Ω | realEssSup ν g - ε ≤ g x}
  have hp_pos : 0 < p := measureReal_ge_realEssSup_sub_pos hg hM hε
  have hlow := mul_exp_le_expMoment_of_measure_ge hN.le hg hM (le_refl p)
  have hlog := Real.log_le_log (mul_pos hp_pos (Real.exp_pos _)) hlow
  rw [Real.log_mul hp_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  rw [le_div_iff₀' hN]
  linarith [mul_div_cancel₀ (Real.log p) hN.ne']

/-- **Laplace's principle for exponential moments:** on any probability space `(Ω, ν)` and for any
`ν`-a.e. measurable `g : Ω → ℝ` essentially bounded above, `(1 / N) * log (expMoment ν N g)`
converges to `realEssSup ν g` as `N → +∞`. -/
theorem tendsto_log_expMoment_div_atTop {M : ℝ} {g : Ω → ℝ}
    (hg : AEMeasurable g ν) (hM : ∀ᵐ x ∂ν, g x ≤ M) :
    Tendsto (fun N : ℝ ↦ Real.log (expMoment ν N g) / N) atTop (𝓝 (realEssSup ν g)) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have hε : 0 < η / 2 := half_pos hη
  let p := ν.real {x : Ω | realEssSup ν g - η / 2 ≤ g x}
  have htend : Tendsto (fun N : ℝ ↦ Real.log p / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 htend (η / 2) hε
  refine ⟨max 1 N₀, fun N hN ↦ ?_⟩
  have hN_pos : 0 < N := zero_lt_one.trans_le ((le_max_left 1 N₀).trans hN)
  have hupp := log_expMoment_div_le_realEssSup hN_pos hg hM
  have hlow := realEssSup_sub_add_log_div_le_log_expMoment_div hN_pos hε hg hM
  have hp_dist := hN₀ N ((le_max_right 1 N₀).trans hN)
  rw [Real.dist_eq, sub_zero, abs_lt] at hp_dist
  dsimp only [p] at hp_dist
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end LaplacePrinciple

/-! ### Uniform-supremum Laplace principle and exponential tail-to-peak dominance -/

section UniformDominance

variable {W Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

private lemma bddAbove_image_realEssSup {f : W → Ω → ℝ} {M : ℝ}
    (hf : ∀ w : W, AEMeasurable (f w) ν) (hM : ∀ w : W, ∀ x : Ω, f w x ≤ M) (C : Set W) :
    BddAbove ((fun w : W ↦ realEssSup ν (f w)) '' C) := by
  refine ⟨M, ?_⟩
  rintro _ ⟨w, _, rfl⟩
  exact (realEssSup_le_iff_ae (hf w) (ae_of_all ν (hM w))).2 (ae_of_all ν (hM w))

private lemma bddAbove_image_expMoment {f : W → Ω → ℝ} {M N : ℝ} (hN : 0 ≤ N)
    (hf : ∀ w : W, AEMeasurable (f w) ν) (hM : ∀ w : W, ∀ x : Ω, f w x ≤ M) (C : Set W) :
    BddAbove ((fun w : W ↦ expMoment ν N (f w)) '' C) := by
  refine ⟨Real.exp (N * M), ?_⟩
  rintro _ ⟨w, _, rfl⟩
  have hle : realEssSup ν (f w) ≤ M :=
    (realEssSup_le_iff_ae (hf w) (ae_of_all ν (hM w))).2 (ae_of_all ν (hM w))
  exact (expMoment_le_exp_mul_realEssSup hN (hf w) (ae_of_all ν (hM w))).trans
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hle hN))

/-- **Supremum Laplace principle:** for any nonempty parameter set `C : Set W` and uniformly
bounded-above family `f : W → Ω → ℝ`, `(1 / N) * log (sSup ((fun w ↦ expMoment ν N (f w)) '' C))`
converges to `sSup ((fun w ↦ realEssSup ν (f w)) '' C)` as `N → +∞`. -/
theorem tendsto_log_sSup_expMoment_div_atTop {f : W → Ω → ℝ} {M : ℝ}
    (hf : ∀ w : W, AEMeasurable (f w) ν) (hM : ∀ w : W, ∀ x : Ω, f w x ≤ M)
    {C : Set W} (hC : C.Nonempty) :
    Tendsto (fun N : ℝ ↦ Real.log (sSup ((fun w : W ↦ expMoment ν N (f w)) '' C)) / N)
      atTop (𝓝 (sSup ((fun w : W ↦ realEssSup ν (f w)) '' C))) := by
  set S_psi := sSup ((fun w : W ↦ realEssSup ν (f w)) '' C)
  have hpsi_bdd := bddAbove_image_realEssSup hf hM C
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, hy, hy_gt⟩ := exists_lt_of_lt_csSup (hC.image _) (sub_lt_self S_psi (half_pos hε))
  rcases hy with ⟨w_c, hw_c, rfl⟩
  have hlim_wc := tendsto_log_expMoment_div_atTop (hf w_c) (ae_of_all ν (hM w_c))
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hlim_wc (ε / 2) (half_pos hε)
  refine ⟨max 1 N₀, fun N hN ↦ ?_⟩
  have hN_pos : 0 < N := zero_lt_one.trans_le ((le_max_left 1 N₀).trans hN)
  set s_N := sSup ((fun w : W ↦ expMoment ν N (f w)) '' C)
  have hs_bdd := bddAbove_image_expMoment hN_pos.le hf hM C
  have hgw_pos : 0 < expMoment ν N (f w_c) :=
    expMoment_pos hN_pos.le (hf w_c) (ae_of_all ν (hM w_c))
  have hgw_le_sN : expMoment ν N (f w_c) ≤ s_N :=
    le_csSup hs_bdd (mem_image_of_mem _ hw_c)
  have hsN_pos : 0 < s_N := hgw_pos.trans_le hgw_le_sN
  have hsN_le : s_N ≤ Real.exp (N * S_psi) := by
    refine csSup_le (hC.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    have hw_le : realEssSup ν (f w) ≤ S_psi := le_csSup hpsi_bdd (mem_image_of_mem _ hw)
    exact (expMoment_le_exp_mul_realEssSup hN_pos.le (hf w) (ae_of_all ν (hM w))).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hw_le hN_pos.le))
  have hupp : Real.log s_N / N ≤ S_psi := by
    rw [div_le_iff₀' hN_pos]
    have hlog := Real.log_le_log hsN_pos hsN_le
    rwa [Real.log_exp] at hlog
  have hlow_wc : Real.log (expMoment ν N (f w_c)) / N ≤ Real.log s_N / N :=
    div_le_div_of_nonneg_right (Real.log_le_log hgw_pos hgw_le_sN) hN_pos.le
  have hdist_wc := hN₀ N ((le_max_right 1 N₀).trans hN)
  rw [Real.dist_eq, abs_lt] at hdist_wc ⊢
  constructor <;> linarith

/-- **Exponential exterior-to-peak ratio decay:** if `C : Set W` is nonempty and has strict
essential-supremum gap `η = realEssSup ν (f wStar) - sSup ((fun w ↦ realEssSup ν (f w)) '' C) > 0`,
then with `v_N = expMoment ν N (f wStar) * Real.exp (-N * η / 4)` and
`s_N = sSup ((fun w ↦ expMoment ν N (f w)) '' C)`, we have `s_N / v_N → 0` as `N → +∞`. -/
theorem tendsto_sSup_expMoment_div_atTop_zero {f : W → Ω → ℝ} {M : ℝ}
    (hf : ∀ w : W, AEMeasurable (f w) ν) (hM : ∀ w : W, ∀ x : Ω, f w x ≤ M)
    {wStar : W} {C : Set W} (hC : C.Nonempty)
    (hgap : sSup ((fun w : W ↦ realEssSup ν (f w)) '' C) < realEssSup ν (f wStar)) :
    let η := realEssSup ν (f wStar) - sSup ((fun w : W ↦ realEssSup ν (f w)) '' C)
    Tendsto (fun N : ℝ ↦
        sSup ((fun w : W ↦ expMoment ν N (f w)) '' C) /
          (expMoment ν N (f wStar) * Real.exp (-N * η / 4)))
      atTop (𝓝 0) := by
  intro η
  have hη : 0 < η := sub_pos.2 hgap
  have hlim_sup := tendsto_log_sSup_expMoment_div_atTop hf hM hC
  have hlim_star := tendsto_log_expMoment_div_atTop (hf wStar) (ae_of_all ν (hM wStar))
  have hlim_diff : Tendsto (fun N : ℝ ↦
      Real.log (sSup ((fun w : W ↦ expMoment ν N (f w)) '' C)) / N -
        Real.log (expMoment ν N (f wStar)) / N) atTop (𝓝 (-η)) := by
    have hsub := hlim_sup.sub hlim_star
    have heq : sSup ((fun w : W ↦ realEssSup ν (f w)) '' C) - realEssSup ν (f wStar) = -η := by
      dsimp only [η]; ring
    rwa [heq] at hsub
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hlim_diff (η / 2) (half_pos hη)
  obtain ⟨w₀, hw₀⟩ := hC
  have hpos_q : 0 < η / 4 := by positivity
  have hdecay : Tendsto (fun N : ℝ ↦ Real.exp (-N * η / 4)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun N : ℝ ↦ -(N * (η / 4))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (Tendsto.atTop_mul_const hpos_q tendsto_id)
    refine Real.tendsto_exp_atBot.comp (hlin.congr fun N ↦ ?_)
    ring
  refine squeeze_zero' (eventually_ge_atTop (max 1 N₁) |>.mono fun N hN ↦ ?_)
    (eventually_ge_atTop (max 1 N₁) |>.mono fun N hN ↦ ?_) hdecay
  · have hN_pos : 0 < N := zero_lt_one.trans_le ((le_max_left 1 N₁).trans hN)
    have hs_bdd := bddAbove_image_expMoment hN_pos.le hf hM C
    have hs_pos : 0 < sSup ((fun w : W ↦ expMoment ν N (f w)) '' C) :=
      (expMoment_pos hN_pos.le (hf w₀) (ae_of_all ν (hM w₀))).trans_le
        (le_csSup hs_bdd (mem_image_of_mem _ hw₀))
    have hv_pos : 0 < expMoment ν N (f wStar) * Real.exp (-N * η / 4) :=
      mul_pos (expMoment_pos hN_pos.le (hf wStar) (ae_of_all ν (hM wStar))) (Real.exp_pos _)
    exact div_nonneg hs_pos.le hv_pos.le
  · have hN_pos : 0 < N := zero_lt_one.trans_le ((le_max_left 1 N₁).trans hN)
    have hd := hN₁ N ((le_max_right 1 N₁).trans hN)
    rw [Real.dist_eq, abs_lt] at hd
    set s_N := sSup ((fun w : W ↦ expMoment ν N (f w)) '' C)
    set g_star := expMoment ν N (f wStar)
    have hs_bdd := bddAbove_image_expMoment hN_pos.le hf hM C
    have hs_pos : 0 < s_N :=
      (expMoment_pos hN_pos.le (hf w₀) (ae_of_all ν (hM w₀))).trans_le
        (le_csSup hs_bdd (mem_image_of_mem _ hw₀))
    have hg_pos : 0 < g_star := expMoment_pos hN_pos.le (hf wStar) (ae_of_all ν (hM wStar))
    have hlog_le : Real.log (s_N / g_star) ≤ -N * η / 2 := by
      have h1 : (Real.log s_N - Real.log g_star) / N < -η / 2 := by
        rw [sub_div]; linarith [hd.2]
      rw [Real.log_div hs_pos.ne' hg_pos.ne']
      have hm := (div_lt_iff₀' hN_pos).1 h1
      linarith
    have hrat_le : s_N / g_star ≤ Real.exp (-N * η / 2) := by
      rw [← Real.exp_log (div_pos hs_pos hg_pos)]
      exact Real.exp_le_exp.2 hlog_le
    calc s_N / (g_star * Real.exp (-N * η / 4))
        = (s_N / g_star) * Real.exp (N * η / 4) := by
            rw [div_mul_eq_div_div, div_eq_mul_inv, ← Real.exp_neg]
            congr 2; ring
      _ ≤ Real.exp (-N * η / 2) * Real.exp (N * η / 4) :=
            mul_le_mul_of_nonneg_right hrat_le (Real.exp_nonneg _)
      _ = Real.exp (-N * η / 4) := by
            rw [← Real.exp_add]; congr 1; ring

/-- **Uniform local dominance near `wStar`:** if `w ↦ realEssSup ν (f w)` is continuous at `wStar`
and the near-optimal slice at level `η / 16` has probability at least `c > 0` on `ball wStar δ_ε`,
then for every `δ > 0` there exist `δ' ∈ (0, δ)` and `N₀ > 0` such that
`expMoment ν N (f wStar) * exp (-N * η / 4) < expMoment ν N (f w)` for all `w ∈ ball wStar δ'` and
`N > N₀`. -/
theorem exists_ball_gt_expMoment_mul_exp_neg [PseudoMetricSpace W]
    {f : W → Ω → ℝ} {M η δ_ε c δ : ℝ} {wStar : W}
    (hf : ∀ w : W, AEMeasurable (f w) ν) (hM : ∀ w : W, ∀ x : Ω, f w x ≤ M)
    (hη : 0 < η) (hδ_ε : 0 < δ_ε) (hc : 0 < c) (hδ : 0 < δ)
    (hcont : ContinuousAt (fun w : W ↦ realEssSup ν (f w)) wStar)
    (hslice : ∀ w ∈ ball wStar δ_ε,
      c ≤ ν.real {x : Ω | realEssSup ν (f w) - η / 16 ≤ f w x}) :
    ∃ δ' > 0, δ' < δ ∧ ∃ N₀ > 0, ∀ N > N₀, ∀ w ∈ ball wStar δ',
      expMoment ν N (f wStar) * Real.exp (-N * η / 4) < expMoment ν N (f w) := by
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.1 hcont (η / 16) (by positivity)
  set δ' := min δ (min δ_ε δ₁) / 2
  have hδ'_pos : 0 < δ' := by dsimp only [δ']; positivity
  have hδ'_lt_δ : δ' < δ :=
    (half_lt_self (by positivity)).trans_le (min_le_left _ _)
  have hδ'_lt_ε : δ' < δ_ε :=
    (half_lt_self (by positivity)).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ'_lt_1 : δ' < δ₁ :=
    (half_lt_self (by positivity)).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  set N₀ := max 1 ((8 / η) * max 0 (Real.log c⁻¹))
  have hN₀_pos : 0 < N₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨δ', hδ'_pos, hδ'_lt_δ, N₀, hN₀_pos, fun N hN w hw ↦ ?_⟩
  have hN_pos : 0 < N := hN₀_pos.trans hN
  have hw_ε : w ∈ ball wStar δ_ε := ball_subset_ball hδ'_lt_ε.le hw
  have hw_1 : w ∈ ball wStar δ₁ := ball_subset_ball hδ'_lt_1.le hw
  have hpsi_diff := hδ₁ hw_1
  rw [Real.dist_eq, abs_lt] at hpsi_diff
  have hv_le : expMoment ν N (f wStar) * Real.exp (-N * η / 4) ≤
      Real.exp (N * realEssSup ν (f wStar) - N * η / 4) := by
    calc expMoment ν N (f wStar) * Real.exp (-N * η / 4)
        ≤ Real.exp (N * realEssSup ν (f wStar)) * Real.exp (-N * η / 4) :=
          mul_le_mul_of_nonneg_right
            (expMoment_le_exp_mul_realEssSup hN_pos.le (hf wStar) (ae_of_all ν (hM wStar)))
            (Real.exp_nonneg _)
      _ = Real.exp (N * realEssSup ν (f wStar) - N * η / 4) := by
          rw [← Real.exp_add]; congr 1; ring
  have hg_ge : c * Real.exp (N * (realEssSup ν (f w) - η / 16)) ≤ expMoment ν N (f w) :=
    mul_exp_le_expMoment_of_measure_ge hN_pos.le (hf w) (ae_of_all ν (hM w)) (hslice w hw_ε)
  have hexp_ge : Real.exp (N * realEssSup ν (f wStar) - N * η / 4) * Real.exp (N * η / 8) ≤
      Real.exp (N * (realEssSup ν (f w) - η / 16)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hmul := mul_lt_mul_of_pos_left (by linarith [hpsi_diff.1] :
      realEssSup ν (f wStar) - η / 8 < realEssSup ν (f w) - η / 16) hN_pos
    linarith
  have hc_exp_gt : 1 < c * Real.exp (N * η / 8) := by
    have hgt : (8 / η) * max 0 (Real.log c⁻¹) < N := (le_max_right _ _).trans_lt hN
    have hlog_lt : Real.log c⁻¹ < N * η / 8 := by
      have hmax : Real.log c⁻¹ ≤ max 0 (Real.log c⁻¹) := le_max_right _ _
      have h1 : (8 / η) * Real.log c⁻¹ < N :=
        (mul_le_mul_of_nonneg_left hmax (by positivity)).trans_lt hgt
      have h2 := mul_lt_mul_of_pos_left h1 (by positivity : 0 < η / 8)
      have hsimp : (η / 8) * ((8 / η) * Real.log c⁻¹) = Real.log c⁻¹ := by
        field_simp [hη.ne']
      linarith
    have hexp_lt := Real.exp_lt_exp.2 hlog_lt
    rw [Real.exp_log (inv_pos.2 hc)] at hexp_lt
    have hm := mul_lt_mul_of_pos_left hexp_lt hc
    rwa [mul_inv_cancel₀ hc.ne'] at hm
  have hbase_pos : 0 < Real.exp (N * realEssSup ν (f wStar) - N * η / 4) := Real.exp_pos _
  calc expMoment ν N (f wStar) * Real.exp (-N * η / 4)
      ≤ Real.exp (N * realEssSup ν (f wStar) - N * η / 4) := hv_le
    _ < Real.exp (N * realEssSup ν (f wStar) - N * η / 4) * (c * Real.exp (N * η / 8)) :=
        lt_mul_of_one_lt_right hbase_pos hc_exp_gt
    _ = c * (Real.exp (N * realEssSup ν (f wStar) - N * η / 4) * Real.exp (N * η / 8)) := by ring
    _ ≤ c * Real.exp (N * (realEssSup ν (f w) - η / 16)) :=
        mul_le_mul_of_nonneg_left hexp_ge hc.le
    _ ≤ expMoment ν N (f w) := hg_ge

end UniformDominance

/-! ### Explicit two-point and null-modification sharpness witnesses -/

section Witnesses

/-- Uniform probability measure `(1 / 2) • dirac false + (1 / 2) • dirac true` on `Bool`. -/
@[expose]
def boolUniformMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true

/-- Defining formula for `PaperLib.Optimization.boolUniformMeasure`. -/
theorem boolUniformMeasure_def :
    boolUniformMeasure =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true := rfl

@[expose]
instance isProbabilityMeasure_boolUniformMeasure :
    IsProbabilityMeasure boolUniformMeasure := by
  refine ⟨?_⟩
  simp only [boolUniformMeasure_def, add_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  exact ENNReal.inv_two_add_inv_two

/-- On `Bool` with `boolUniformMeasure`, the observable `false ↦ a`, `true ↦ b` with `a ≤ b` has
`realEssSup` equal to `b` and exponential moment `(exp (N * a) + exp (N * b)) / 2`. -/
theorem realEssSup_bool_uniform {a b : ℝ} (hab : a ≤ b) :
    let g : Bool → ℝ := fun x ↦ if x then b else a
    realEssSup boolUniformMeasure g = b ∧
      (∀ N : ℝ, expMoment boolUniformMeasure N g =
        (Real.exp (N * a) + Real.exp (N * b)) / 2) := by
  intro g
  have hg_meas : AEMeasurable g boolUniformMeasure := Measurable.of_discrete.aemeasurable
  have hM : ∀ᵐ x ∂boolUniformMeasure, g x ≤ b :=
    ae_of_all _ fun x ↦ by cases x <;> simp [g, hab]
  have hess : realEssSup boolUniformMeasure g = b := by
    refine le_antisymm ((realEssSup_le_iff_ae hg_meas hM).2 hM) ?_
    by_contra hnot
    have hlt : realEssSup boolUniformMeasure g < b := lt_of_not_ge hnot
    have hae := ae_le_realEssSup hg_meas hM
    rw [ae_iff] at hae
    let E_bad : Set Bool := {x : Bool | ¬ g x ≤ realEssSup boolUniformMeasure g}
    have hE_meas : MeasurableSet E_bad := MeasurableSet.of_discrete
    have htrue : true ∈ E_bad := by
      change ¬ g true ≤ realEssSup boolUniformMeasure g
      have hgt : g true = b := rfl
      rw [hgt]
      exact not_le.2 hlt
    have hval : boolUniformMeasure E_bad =
        (2 : ℝ≥0∞)⁻¹ * E_bad.indicator 1 false + (2 : ℝ≥0∞)⁻¹ * E_bad.indicator 1 true := by
      simp [boolUniformMeasure_def, Measure.dirac_apply' _ hE_meas]
    rw [Set.indicator_of_mem htrue, Pi.one_apply, mul_one] at hval
    have hpos : (0 : ℝ≥0∞) < boolUniformMeasure E_bad := by
      rw [hval]
      exact lt_of_lt_of_le (ENNReal.inv_pos.2 (by norm_num)) le_add_self
    exact hpos.ne' hae
  refine ⟨hess, fun N ↦ ?_⟩
  have hint_d : ∀ x₀ : Bool, Integrable (fun x : Bool ↦ Real.exp (N * g x))
      ((2 : ℝ≥0∞)⁻¹ • Measure.dirac x₀) := fun x₀ ↦
    (integrable_dirac (a := x₀) (f := fun x : Bool ↦ Real.exp (N * g x)) (by simp)).smul_measure
      (by norm_num)
  rw [expMoment_def, boolUniformMeasure_def, integral_add_measure (hint_d false) (hint_d true),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  have hfalse : g false = a := rfl
  have htrue : g true = b := rfl
  rw [hfalse, htrue]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- Strict finite-`N` gap and Laplace limit for the two-point uniform witness when `a < b`. -/
theorem tendsto_log_expMoment_bool_uniform {a b : ℝ} (hab : a < b) :
    let g : Bool → ℝ := fun x ↦ if x then b else a
    (∀ N > 0, Real.log (expMoment boolUniformMeasure N g) / N < b) ∧
      Tendsto (fun N : ℝ ↦ Real.log (expMoment boolUniformMeasure N g) / N)
        atTop (𝓝 b) := by
  intro g
  obtain ⟨hess, hexp⟩ := realEssSup_bool_uniform hab.le
  refine ⟨fun N hN ↦ ?_, ?_⟩
  · rw [hexp N, div_lt_iff₀' hN]
    have hlt_exp : (Real.exp (N * a) + Real.exp (N * b)) / 2 < Real.exp (N * b) := by
      have hexp_lt : Real.exp (N * a) < Real.exp (N * b) :=
        Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hab hN)
      linarith
    have hpos : 0 < (Real.exp (N * a) + Real.exp (N * b)) / 2 := by positivity
    simpa [Real.log_exp] using Real.log_lt_log hpos hlt_exp
  · rw [← hess]
    have hM : ∀ᵐ x ∂boolUniformMeasure, g x ≤ b :=
      ae_of_all _ fun x ↦ by cases x <;> [exact hab.le; exact le_rfl]
    exact tendsto_log_expMoment_div_atTop Measurable.of_discrete.aemeasurable hM

/-- **Pointwise-versus-essential sharpness witness:** modifying the constant function `1` at `0 : ℝ`
to `2` under `gaussianReal 0 1` raises `⨆ x, g x` to `2`, while `realEssSup` and the Laplace
cumulant limit both remain `1 < 2`. -/
theorem realEssSup_indicator_singleton_lt_iSup :
    realEssSup (gaussianReal 0 1) (fun x : ℝ ↦ if x = 0 then (2 : ℝ) else 1) = 1 ∧
      (⨆ x : ℝ, (if x = 0 then (2 : ℝ) else 1)) = 2 ∧
      realEssSup (gaussianReal 0 1) (fun x : ℝ ↦ if x = 0 then (2 : ℝ) else 1) <
        (⨆ x : ℝ, (if x = 0 then (2 : ℝ) else 1)) ∧
      Tendsto (fun N : ℝ ↦
        Real.log (expMoment (gaussianReal 0 1) N (fun x : ℝ ↦ if x = 0 then (2 : ℝ) else 1)) / N)
        atTop (𝓝 1) := by
  let g : ℝ → ℝ := fun x ↦ if x = 0 then 2 else 1
  have hnull : gaussianReal 0 1 ({0} : Set ℝ) = 0 := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
    exact withDensity_absolutelyContinuous volume _ Real.volume_singleton
  have hae_eq : (fun _ : ℝ ↦ (1 : ℝ)) =ᵐ[gaussianReal 0 1] g := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {x : ℝ | ¬ (1 : ℝ) = g x} ⊆ ({0} : Set ℝ) := fun x hx ↦ by
      rw [mem_singleton_iff]
      by_contra hne
      exact hx (by simp [g, hne])
    exact measure_mono_null hsub hnull
  have hess : realEssSup (gaussianReal 0 1) g = 1 := by
    rw [← realEssSup_congr_ae aemeasurable_const (M := 1) (ae_of_all _ fun _ ↦ le_rfl) hae_eq,
      realEssSup_const]
  have hsup : (⨆ x : ℝ, g x) = 2 := by
    refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt (fun x ↦ ?_) (fun r hr ↦ ⟨0, ?_⟩)
    · by_cases hx : x = 0 <;> simp [g, hx]
    · simpa [g] using hr
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
  have hM : ∀ᵐ x ∂(gaussianReal 0 1), g x ≤ 2 :=
    ae_of_all _ fun x ↦ by by_cases hx : x = 0 <;> simp [g, hx]
  refine ⟨hess, hsup, by linarith, ?_⟩
  have hlim := tendsto_log_expMoment_div_atTop hg_meas.aemeasurable hM
  rwa [hess] at hlim

end Witnesses

end PaperLib.Optimization

end
