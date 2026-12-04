module

public import PaperLib.Probability.FunctionalLimit.Donsker
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Probability.BrownianMotion.ParabolicSurvival.GrowthTubes
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Wiener Tube Support Theorem and Continuous Barrier Survival for Brownian Motion

This module establishes the Stroock--Varadhan / Wiener uniform-tube support theorem for
one-dimensional Brownian motion around **arbitrary continuous** deterministic paths starting at `0`,
together with one-sided strict continuous barrier survival corollaries, initial-value sharpness
obstructions, and a concrete Wiener-space witness around a non-`C¹` continuous path:

1. **Uniform tube positivity around arbitrary continuous functions
   (`ProbabilityTheory.IsBrownianReal.measure_tube_continuous_pos`,
   `ProbabilityTheory.IsBrownianReal.measureReal_tube_continuous_pos`)**:
   for any `IsBrownianReal B P`, horizon `R > 0` (and arbitrary `R : ℝ≥0` in
   `measure_Icc_tube_continuous_pos`), radius `η > 0`, and `f : ℝ → ℝ` continuous on `[0, R]` with
   `f 0 = 0`, the uniform open tube `{ω | ∀ s ∈ Icc 0 R, |B s ω - f (s : ℝ)| < η}` has strictly
   positive measure. The proof combines Weierstrass polynomial approximation on `[0, R]` with the
   Cameron--Martin `C¹` drift tube theorem `IsBrownianReal.measure_tube_drift_pos`.
2. **One-sided strict continuous barrier survival
   (`ProbabilityTheory.IsBrownianReal.measure_forall_lt_continuous_pos`,
   `ProbabilityTheory.IsBrownianReal.measure_forall_gt_continuous_pos`)**:
   for any `g : ℝ → ℝ` continuous on `[0, R]`, if `0 < g 0` then
   `0 < P {ω | ∀ s ∈ Icc 0 R, B s ω < g (s : ℝ)}`, and if `g 0 < 0` then
   `0 < P {ω | ∀ s ∈ Icc 0 R, g (s : ℝ) < B s ω}` (both for `0 < R` and arbitrary `R : ℝ≥0`).
3. **Initial-value sharpness and non-`C¹` Wiener-space witness**:
   when `η ≤ |f 0|` (or `g 0 ≤ 0` / `0 ≤ g 0`), the corresponding tube or strict-barrier event has
   measure zero under any `IsPreBrownianReal B P`; on `(stdWienerInfinitePi, gluedWienerProcess)`,
   every positive-radius tube around the corner path `x ↦ |x - 1 / 2| - 1 / 2` on `[0, 1]` has
   strictly positive probability despite non-differentiability at `1 / 2`.

All results are proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.IsBrownianReal.measure_tube_continuous_pos`,
  `ProbabilityTheory.IsBrownianReal.measureReal_tube_continuous_pos`,
  `ProbabilityTheory.IsBrownianReal.measure_Icc_tube_continuous_pos`,
  `ProbabilityTheory.IsBrownianReal.measureReal_Icc_tube_continuous_pos`.
* `ProbabilityTheory.IsBrownianReal.measure_forall_lt_continuous_pos`,
  `ProbabilityTheory.IsBrownianReal.measureReal_forall_lt_continuous_pos`,
  `ProbabilityTheory.IsBrownianReal.measure_forall_gt_continuous_pos`,
  `ProbabilityTheory.IsBrownianReal.measureReal_forall_gt_continuous_pos`,
  `ProbabilityTheory.IsBrownianReal.measure_forall_Icc_lt_pos`,
  `ProbabilityTheory.IsBrownianReal.measureReal_forall_Icc_lt_pos`,
  `ProbabilityTheory.IsBrownianReal.measure_forall_Icc_gt_pos`,
  `ProbabilityTheory.IsBrownianReal.measureReal_forall_Icc_gt_pos`.
* `ProbabilityTheory.IsPreBrownianReal.measure_tube_eq_zero_of_le_abs_eval_zero`,
  `ProbabilityTheory.IsBrownianReal.measure_tube_eq_zero_of_le_abs_eval_zero`,
  `ProbabilityTheory.IsPreBrownianReal.measure_forall_Icc_lt_eq_zero_of_nonpos`,
  `ProbabilityTheory.IsPreBrownianReal.measure_forall_Icc_gt_eq_zero_of_nonneg`.
* `ProbabilityTheory.exists_gluedWiener_nonC1_tube_pos_witness`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Polynomial Topology

namespace ProbabilityTheory

section TubeSupport

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **Wiener / Stroock--Varadhan tube support theorem for Brownian motion**: for any
`IsBrownianReal B P`, positive horizon `R > 0`, positive tube radius `η > 0`, and any function
`f : ℝ → ℝ` continuous on `[0, R]` with `f 0 = 0`, the uniform open tube
`{ω | ∀ s ∈ Set.Icc 0 R, |B s ω - f (s : ℝ)| < η}` has strictly positive probability. -/
theorem IsBrownianReal.measure_tube_continuous_pos (hB : IsBrownianReal B P)
    {R : ℝ≥0} (hR : 0 < R) {η : ℝ} (hη : 0 < η)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 (R : ℝ))) (hf0 : f 0 = 0) :
    0 < P {ω | ∀ s ∈ Set.Icc 0 R, |B s ω - f (s : ℝ)| < η} := by
  obtain ⟨p, hp⟩ :=
    exists_polynomial_near_of_continuousOn 0 (R : ℝ) f hf (η / 4) (by positivity)
  let g : ℝ → ℝ := fun x ↦ p.eval x - p.eval 0
  have hg_cd : ContDiff ℝ 1 g := by
    have heval : (fun x : ℝ ↦ p.eval x) = fun x : ℝ ↦ Polynomial.aeval x p := by
      ext x; simp
    change ContDiff ℝ 1 (fun x : ℝ ↦ p.eval x - p.eval 0)
    rw [show (fun x : ℝ ↦ p.eval x - p.eval 0) = (fun x : ℝ ↦ Polynomial.aeval x p) -
        fun _ : ℝ ↦ p.eval 0 by ext x; simp]
    exact (Polynomial.contDiff_aeval p 1).sub contDiff_const
  have hg0 : g 0 = 0 := sub_self _
  have hp0 : |p.eval 0| < η / 4 := by
    have h0 := hp 0 ⟨le_rfl, R.coe_nonneg⟩
    rwa [hf0, sub_zero] at h0
  have hsub : {ω | ∀ s ∈ Set.Icc 0 R, |B s ω - g (s : ℝ)| < η / 2} ⊆
      {ω | ∀ s ∈ Set.Icc 0 R, |B s ω - f (s : ℝ)| < η} := by
    intro ω hω s hs
    have hs_real : (s : ℝ) ∈ Set.Icc 0 (R : ℝ) := ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs.2⟩
    have hps : |p.eval (s : ℝ) - f (s : ℝ)| < η / 4 := hp (s : ℝ) hs_real
    have hgf : |g (s : ℝ) - f (s : ℝ)| < η / 2 := by
      have heq : g (s : ℝ) - f (s : ℝ) = (p.eval (s : ℝ) - f (s : ℝ)) - p.eval 0 := by
        dsimp [g]; ring
      rw [heq]
      linarith [abs_sub (p.eval (s : ℝ) - f (s : ℝ)) (p.eval 0)]
    have hBs : |B s ω - g (s : ℝ)| < η / 2 := hω s hs
    have hsplit : B s ω - f (s : ℝ) = (B s ω - g (s : ℝ)) + (g (s : ℝ) - f (s : ℝ)) := by ring
    rw [hsplit]
    linarith [abs_add_le (B s ω - g (s : ℝ)) (g (s : ℝ) - f (s : ℝ))]
  exact (hB.measure_tube_drift_pos hR (half_pos hη) hg_cd hg0).trans_le (measure_mono hsub)

/-- Real-valued probability version of `IsBrownianReal.measure_tube_continuous_pos`. -/
theorem IsBrownianReal.measureReal_tube_continuous_pos (hB : IsBrownianReal B P)
    {R : ℝ≥0} (hR : 0 < R) {η : ℝ} (hη : 0 < η)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 (R : ℝ))) (hf0 : f 0 = 0) :
    0 < P.real {ω | ∀ s ∈ Set.Icc 0 R, |B s ω - f (s : ℝ)| < η} := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  exact ENNReal.toReal_pos (hB.measure_tube_continuous_pos hR hη hf hf0).ne' (measure_ne_top P _)

/-- Uniform continuous tube positivity on `[0, R]` for arbitrary `R : ℝ≥0` (including `R = 0`). -/
theorem IsBrownianReal.measure_Icc_tube_continuous_pos (hB : IsBrownianReal B P)
    (R : ℝ≥0) {η : ℝ} (hη : 0 < η)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 (R : ℝ))) (hf0 : f 0 = 0) :
    0 < P {ω | ∀ s ∈ Set.Icc 0 R, |B s ω - f (s : ℝ)| < η} := by
  rcases eq_or_lt_of_le (bot_le : 0 ≤ R) with rfl | hR
  · have := (hB.hasLaw_eval 0).isProbabilityMeasure
    have hsub : {ω | B 0 ω = 0} ⊆ {ω | ∀ s ∈ Set.Icc (0 : ℝ≥0) 0, |B s ω - f (s : ℝ)| < η} := by
      intro ω h0 s hs
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      subst hs0
      have hB0 : B 0 ω = 0 := h0
      rw [NNReal.coe_zero, hB0, hf0, sub_self, abs_zero]
      exact hη
    have hprob1 : P {ω | B 0 ω = 0} = 1 := by
      have hae : ({ω | B 0 ω = 0} : Set Ω) =ᵐ[P] Set.univ :=
        hB.eval_zero_ae_eq_zero.mono fun ω hω ↦ ⟨fun _ ↦ trivial, fun _ ↦ hω⟩
      rw [measure_congr hae, measure_univ]
    exact zero_lt_one.trans_le (hprob1 ▸ measure_mono hsub)
  · exact hB.measure_tube_continuous_pos hR hη hf hf0

/-- Real-valued probability version of `IsBrownianReal.measure_Icc_tube_continuous_pos` for
arbitrary `R : ℝ≥0`. -/
theorem IsBrownianReal.measureReal_Icc_tube_continuous_pos (hB : IsBrownianReal B P)
    (R : ℝ≥0) {η : ℝ} (hη : 0 < η)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 (R : ℝ))) (hf0 : f 0 = 0) :
    0 < P.real {ω | ∀ s ∈ Set.Icc 0 R, |B s ω - f (s : ℝ)| < η} := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  exact ENNReal.toReal_pos (hB.measure_Icc_tube_continuous_pos R hη hf hf0).ne' (measure_ne_top P _)

/-! ### One-sided strict continuous barrier survival -/

/-- **Strict upper continuous barrier survival (`0 < R`)**: for `R > 0`, `g` continuous on
`[0, R]`, and `0 < g 0`, Brownian motion stays strictly below `g` on `[0, R]` with strictly
positive probability. -/
theorem IsBrownianReal.measure_forall_lt_continuous_pos (hB : IsBrownianReal B P)
    {R : ℝ≥0} (hR : 0 < R) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 (R : ℝ))) (hg0 : 0 < g 0) :
    0 < P {ω | ∀ s ∈ Set.Icc 0 R, B s ω < g (s : ℝ)} := by
  let f : ℝ → ℝ := fun x ↦ g x - g 0
  have hf : ContinuousOn f (Set.Icc 0 (R : ℝ)) := hg.sub continuousOn_const
  have hf0 : f 0 = 0 := sub_self _
  have hsub : {ω | ∀ s ∈ Set.Icc 0 R, |B s ω - f (s : ℝ)| < g 0 / 2} ⊆
      {ω | ∀ s ∈ Set.Icc 0 R, B s ω < g (s : ℝ)} := by
    intro ω hω s hs
    have hlt := (abs_lt.mp (hω s hs)).2
    dsimp [f] at hlt
    linarith
  exact (hB.measure_tube_continuous_pos hR (half_pos hg0) hf hf0).trans_le (measure_mono hsub)

/-- Real-valued probability version of `IsBrownianReal.measure_forall_lt_continuous_pos`. -/
theorem IsBrownianReal.measureReal_forall_lt_continuous_pos (hB : IsBrownianReal B P)
    {R : ℝ≥0} (hR : 0 < R) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 (R : ℝ))) (hg0 : 0 < g 0) :
    0 < P.real {ω | ∀ s ∈ Set.Icc 0 R, B s ω < g (s : ℝ)} := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  exact ENNReal.toReal_pos
    (hB.measure_forall_lt_continuous_pos hR hg hg0).ne' (measure_ne_top P _)

/-- **Strict upper continuous barrier survival (`R : ℝ≥0`)**: if `g : ℝ → ℝ` is continuous on
`[0, R]` with `0 < g 0`, then `0 < P {ω | ∀ s ∈ Set.Icc 0 R, B s ω < g (s : ℝ)}` for arbitrary
`R : ℝ≥0` (including `R = 0`). -/
theorem IsBrownianReal.measure_forall_Icc_lt_pos (hB : IsBrownianReal B P)
    (R : ℝ≥0) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 (R : ℝ))) (hg0 : 0 < g 0) :
    0 < P {ω | ∀ s ∈ Set.Icc 0 R, B s ω < g (s : ℝ)} := by
  rcases eq_or_lt_of_le (bot_le : 0 ≤ R) with rfl | hR
  · have := (hB.hasLaw_eval 0).isProbabilityMeasure
    have hsub : {ω | B 0 ω = 0} ⊆ {ω | ∀ s ∈ Set.Icc (0 : ℝ≥0) 0, B s ω < g (s : ℝ)} := by
      intro ω h0 s hs
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      subst hs0
      have hB0 : B 0 ω = 0 := h0
      rw [NNReal.coe_zero, hB0]
      exact hg0
    have hprob1 : P {ω | B 0 ω = 0} = 1 := by
      have hae : ({ω | B 0 ω = 0} : Set Ω) =ᵐ[P] Set.univ :=
        hB.eval_zero_ae_eq_zero.mono fun ω hω ↦ ⟨fun _ ↦ trivial, fun _ ↦ hω⟩
      rw [measure_congr hae, measure_univ]
    exact zero_lt_one.trans_le (hprob1 ▸ measure_mono hsub)
  · exact hB.measure_forall_lt_continuous_pos hR hg hg0

/-- Real-valued probability version of `IsBrownianReal.measure_forall_Icc_lt_pos`. -/
theorem IsBrownianReal.measureReal_forall_Icc_lt_pos (hB : IsBrownianReal B P)
    (R : ℝ≥0) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 (R : ℝ))) (hg0 : 0 < g 0) :
    0 < P.real {ω | ∀ s ∈ Set.Icc 0 R, B s ω < g (s : ℝ)} := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  exact ENNReal.toReal_pos (hB.measure_forall_Icc_lt_pos R hg hg0).ne' (measure_ne_top P _)

/-- **Strict lower continuous barrier survival (`0 < R`)**: for `R > 0`, `g` continuous on
`[0, R]`, and `g 0 < 0`, Brownian motion stays strictly above `g` on `[0, R]` with strictly
positive probability. -/
theorem IsBrownianReal.measure_forall_gt_continuous_pos (hB : IsBrownianReal B P)
    {R : ℝ≥0} (hR : 0 < R) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 (R : ℝ))) (hg0 : g 0 < 0) :
    0 < P {ω | ∀ s ∈ Set.Icc 0 R, g (s : ℝ) < B s ω} := by
  have hneg := hB.neg.measure_forall_lt_continuous_pos hR (g := fun x ↦ -g x) hg.neg
    (neg_pos.mpr hg0)
  convert hneg using 2
  ext ω
  simp [Pi.neg_apply]

/-- Real-valued probability version of `IsBrownianReal.measure_forall_gt_continuous_pos`. -/
theorem IsBrownianReal.measureReal_forall_gt_continuous_pos (hB : IsBrownianReal B P)
    {R : ℝ≥0} (hR : 0 < R) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 (R : ℝ))) (hg0 : g 0 < 0) :
    0 < P.real {ω | ∀ s ∈ Set.Icc 0 R, g (s : ℝ) < B s ω} := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  exact ENNReal.toReal_pos
    (hB.measure_forall_gt_continuous_pos hR hg hg0).ne' (measure_ne_top P _)

/-- **Strict lower continuous barrier survival (`R : ℝ≥0`)**: if `g : ℝ → ℝ` is continuous on
`[0, R]` with `g 0 < 0`, then `0 < P {ω | ∀ s ∈ Set.Icc 0 R, g (s : ℝ) < B s ω}` for arbitrary
`R : ℝ≥0` (including `R = 0`). -/
theorem IsBrownianReal.measure_forall_Icc_gt_pos (hB : IsBrownianReal B P)
    (R : ℝ≥0) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 (R : ℝ))) (hg0 : g 0 < 0) :
    0 < P {ω | ∀ s ∈ Set.Icc 0 R, g (s : ℝ) < B s ω} := by
  have hneg := hB.neg.measure_forall_Icc_lt_pos R (g := fun x ↦ -g x) hg.neg (neg_pos.mpr hg0)
  convert hneg using 2
  ext ω
  simp [Pi.neg_apply]

/-- Real-valued probability version of `IsBrownianReal.measure_forall_Icc_gt_pos`. -/
theorem IsBrownianReal.measureReal_forall_Icc_gt_pos (hB : IsBrownianReal B P)
    (R : ℝ≥0) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 (R : ℝ))) (hg0 : g 0 < 0) :
    0 < P.real {ω | ∀ s ∈ Set.Icc 0 R, g (s : ℝ) < B s ω} := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  exact ENNReal.toReal_pos (hB.measure_forall_Icc_gt_pos R hg hg0).ne' (measure_ne_top P _)

/-! ### Initial-value sharpness obstructions -/

/-- **Initial-value sharpness for uniform tubes (`IsPreBrownianReal`)**: whenever `η ≤ |f 0|`,
the uniform open tube `{ω | ∀ s ∈ Set.Icc 0 R, |B s ω - f (s : ℝ)| < η}` has measure zero because
`B 0 = 0` `P`-almost surely. -/
theorem IsPreBrownianReal.measure_tube_eq_zero_of_le_abs_eval_zero (hB : IsPreBrownianReal B P)
    (R : ℝ≥0) {η : ℝ} {f : ℝ → ℝ} (hη : η ≤ |f 0|) :
    P {ω | ∀ s ∈ Set.Icc 0 R, |B s ω - f (s : ℝ)| < η} = 0 := by
  have hsub : {ω | ∀ s ∈ Set.Icc 0 R, |B s ω - f (s : ℝ)| < η} ⊆ {ω | B 0 ω ≠ 0} := by
    intro ω hω h0
    have hlt : |B 0 ω - f ((0 : ℝ≥0) : ℝ)| < η := hω 0 ⟨le_rfl, bot_le⟩
    rw [NNReal.coe_zero, h0, zero_sub, abs_neg] at hlt
    exact lt_irrefl _ (hlt.trans_le hη)
  exact measure_mono_null hsub (ae_iff.mp hB.eval_zero_ae_eq_zero)

/-- Specialization of `IsPreBrownianReal.measure_tube_eq_zero_of_le_abs_eval_zero` to
`IsBrownianReal`. -/
theorem IsBrownianReal.measure_tube_eq_zero_of_le_abs_eval_zero (hB : IsBrownianReal B P)
    (R : ℝ≥0) {η : ℝ} {f : ℝ → ℝ} (hη : η ≤ |f 0|) :
    P {ω | ∀ s ∈ Set.Icc 0 R, |B s ω - f (s : ℝ)| < η} = 0 :=
  hB.toIsPreBrownianReal.measure_tube_eq_zero_of_le_abs_eval_zero R hη

/-- **Initial-value sharpness for upper barriers**: if `g 0 ≤ 0`, then
`P {ω | ∀ s ∈ Set.Icc 0 R, B s ω < g (s : ℝ)} = 0`. -/
theorem IsPreBrownianReal.measure_forall_Icc_lt_eq_zero_of_nonpos (hB : IsPreBrownianReal B P)
    (R : ℝ≥0) {g : ℝ → ℝ} (hg0 : g 0 ≤ 0) :
    P {ω | ∀ s ∈ Set.Icc 0 R, B s ω < g (s : ℝ)} = 0 := by
  have hsub : {ω | ∀ s ∈ Set.Icc 0 R, B s ω < g (s : ℝ)} ⊆ {ω | B 0 ω ≠ 0} := by
    intro ω hω h0
    have hlt : B 0 ω < g ((0 : ℝ≥0) : ℝ) := hω 0 ⟨le_rfl, bot_le⟩
    rw [NNReal.coe_zero, h0] at hlt
    exact lt_irrefl _ (hlt.trans_le hg0)
  exact measure_mono_null hsub (ae_iff.mp hB.eval_zero_ae_eq_zero)

/-- **Initial-value sharpness for lower barriers**: if `0 ≤ g 0`, then
`P {ω | ∀ s ∈ Set.Icc 0 R, g (s : ℝ) < B s ω} = 0`. -/
theorem IsPreBrownianReal.measure_forall_Icc_gt_eq_zero_of_nonneg (hB : IsPreBrownianReal B P)
    (R : ℝ≥0) {g : ℝ → ℝ} (hg0 : 0 ≤ g 0) :
    P {ω | ∀ s ∈ Set.Icc 0 R, g (s : ℝ) < B s ω} = 0 := by
  have hsub : {ω | ∀ s ∈ Set.Icc 0 R, g (s : ℝ) < B s ω} ⊆ {ω | B 0 ω ≠ 0} := by
    intro ω hω h0
    have hlt : g ((0 : ℝ≥0) : ℝ) < B 0 ω := hω 0 ⟨le_rfl, bot_le⟩
    rw [NNReal.coe_zero, h0] at hlt
    exact lt_irrefl _ (hg0.trans_lt hlt)
  exact measure_mono_null hsub (ae_iff.mp hB.eval_zero_ae_eq_zero)

end TubeSupport

/-! ### Concrete Wiener-space witness around a non-`C¹` corner path -/

section Witness

private lemma not_differentiableAt_tent_half :
    ¬ DifferentiableAt ℝ (fun x : ℝ ↦ |x - 1 / 2| - 1 / 2) (1 / 2) := by
  intro hd
  have habs_shift : DifferentiableAt ℝ (fun x : ℝ ↦ |x - 1 / 2|) (1 / 2) := by
    simpa using hd.add (differentiableAt_const (1 / 2 : ℝ))
  have hcomp : DifferentiableAt ℝ ((fun x : ℝ ↦ |x - 1 / 2|) ∘ fun y : ℝ ↦ y + 1 / 2) 0 :=
    DifferentiableAt.comp 0
      (by simpa using habs_shift) (differentiableAt_id.add (differentiableAt_const _))
  have habs0 : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    simpa [Function.comp_def] using hcomp
  have h₁ : deriv (abs : ℝ → ℝ) 0 = 1 :=
    (uniqueDiffOn_Ici _ _ Set.self_mem_Ici).eq_deriv _ habs0.hasDerivAt.hasDerivWithinAt <|
      (hasDerivWithinAt_id _ _).congr_of_mem (fun _ hx ↦ abs_of_nonneg hx) Set.self_mem_Ici
  have h₂ : deriv (abs : ℝ → ℝ) 0 = -1 :=
    (uniqueDiffOn_Iic _ _ Set.self_mem_Iic).eq_deriv _ habs0.hasDerivAt.hasDerivWithinAt <|
      (hasDerivWithinAt_neg _ _).congr_of_mem (fun _ hx ↦ abs_of_nonpos hx) Set.self_mem_Iic
  linarith

/-- **Domain-authentic Wiener-space witness beyond `C¹`**: on `(stdWienerInfinitePi,
gluedWienerProcess)`, the piecewise-linear tent path `f x = |x - 1 / 2| - 1 / 2` satisfies
`Continuous f`, `f 0 = 0`, `¬ DifferentiableAt ℝ f (1 / 2)`, and `¬ ContDiffOn ℝ 1 f (Icc 0 1)`,
yet every uniform tube `{ω | ∀ s ∈ Icc 0 1, |gluedWienerProcess s ω - f (s : ℝ)| < η}` (`η > 0`)
has strictly positive probability. -/
theorem exists_gluedWiener_nonC1_tube_pos_witness :
    ∃ f : ℝ → ℝ,
      Continuous f ∧
      f 0 = 0 ∧
      ¬ DifferentiableAt ℝ f (1 / 2) ∧
      ¬ ContDiffOn ℝ 1 f (Set.Icc 0 1) ∧
      ∀ η : ℝ, 0 < η →
        0 < stdWienerInfinitePi
          {ω | ∀ s ∈ Set.Icc (0 : ℝ≥0) 1, |gluedWienerProcess s ω - f (s : ℝ)| < η} := by
  have hcont : Continuous (fun x : ℝ ↦ |x - 1 / 2| - 1 / 2) := by fun_prop
  refine ⟨fun x ↦ |x - 1 / 2| - 1 / 2, hcont, by norm_num, not_differentiableAt_tent_half, ?_, ?_⟩
  · intro hcd
    have hnhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝 (1 / 2 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
    exact not_differentiableAt_tent_half
      ((hcd.contDiffAt hnhds).differentiableAt one_ne_zero)
  · intro η hη
    exact isBrownianReal_gluedWienerProcess.measure_tube_continuous_pos
      zero_lt_one hη hcont.continuousOn (by norm_num)

end Witness

end ProbabilityTheory
