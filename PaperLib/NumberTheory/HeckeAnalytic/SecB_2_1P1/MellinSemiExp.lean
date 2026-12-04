module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_2_1P1.HalfPlaneHardy
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_2_1P1.SchwartzBruhat

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Mellin Transform on Semi-Exponential Decay Subspaces and Vertical Strip $L^p$ Bounds

This module develops the Mellin transform theory on the Schwartz--Bruhat space
$\mathcal{S}(\mathbb{R}_{>0})$ (`MeasureTheory.IsSchwartzBruhatPos`) and its forward,
backward, and two-sided semi-exponential decay subspaces (`MeasureTheory.HasForwardSemiExpDecay`,
`MeasureTheory.HasBackwardSemiExpDecay`, `MeasureTheory.HasExpDecayPos`), establishing
half-plane and entire analyticity, the operational Euler formula
`mellin (eulerHomogOp^[n] φ) s = (-s) ^ n * mellin φ s`, uniform rapid vertical decay and
vertical $L^p$ bounds on closed strips, and the vertical-strip Cauchy integral representation.

## Main declarations

- **Schwartz--Bruhat growth and local integrability**:
  `MeasureTheory.isBounded_Ioi_of_isSchwartzBruhatPos`,
  `MeasureTheory.isBigO_nhdsGT_zero_of_isSchwartzBruhatPos`,
  `MeasureTheory.locallyIntegrableOn_Ioi_of_isSchwartzBruhatPos`.
- **Forward semi-exponential decay on `Complex.rightHalfPlane 0`**:
  `MeasureTheory.HasForwardSemiExpDecay.isBigO_atTop`,
  `MeasureTheory.HasForwardSemiExpDecay.mellinConvergent`,
  `MeasureTheory.HasForwardSemiExpDecay.mellinConvergent_eulerHomogOp_iterate`,
  `MeasureTheory.HasForwardSemiExpDecay.analyticOnNhd_mellin`,
  `MeasureTheory.HasForwardSemiExpDecay.differentiableOn_mellin`,
  `MeasureTheory.HasForwardSemiExpDecay.contDiffOn_mellin`,
  `MeasureTheory.HasForwardSemiExpDecay.mellin_eulerHomogOp_iterate`.
- **Backward semi-exponential decay on `Complex.leftHalfPlane 0` and inversion duality**:
  `MeasureTheory.HasBackwardSemiExpDecay.isBigO_nhdsGT_zero`,
  `MeasureTheory.HasBackwardSemiExpDecay.isBigO_atTop`,
  `MeasureTheory.HasBackwardSemiExpDecay.mellinConvergent`,
  `MeasureTheory.HasBackwardSemiExpDecay.mellinConvergent_eulerHomogOp_iterate`,
  `MeasureTheory.HasBackwardSemiExpDecay.analyticOnNhd_mellin`,
  `MeasureTheory.HasBackwardSemiExpDecay.differentiableOn_mellin`,
  `MeasureTheory.HasBackwardSemiExpDecay.contDiffOn_mellin`,
  `MeasureTheory.HasBackwardSemiExpDecay.mellin_eulerHomogOp_iterate`,
  `MeasureTheory.HasBackwardSemiExpDecay.hasMellin_comp_inv`,
  `MeasureTheory.HasBackwardSemiExpDecay.mellin_comp_inv`.
- **Two-sided exponential decay on all of `ℂ`**:
  `MeasureTheory.HasExpDecayPos.mellinConvergent`,
  `MeasureTheory.HasExpDecayPos.mellinConvergent_eulerHomogOp_iterate`,
  `MeasureTheory.HasExpDecayPos.analyticOnNhd_mellin`,
  `MeasureTheory.HasExpDecayPos.differentiable_mellin`,
  `MeasureTheory.HasExpDecayPos.contDiff_mellin`,
  `MeasureTheory.HasExpDecayPos.mellin_eulerHomogOp_iterate`.
- **Strip convexity, rapid vertical decay, $L^p$ bounds, and strip Cauchy formula**:
  `MeasureTheory.mellinL1Norm_le_max`,
  `MeasureTheory.mellinVerticalOrderBound`,
  `MeasureTheory.mellinStripBound`,
  `MeasureTheory.HasForwardSemiExpDecay.norm_pow_mul_norm_mellin_le`,
  `MeasureTheory.HasForwardSemiExpDecay.one_add_abs_pow_mul_norm_mellin_le`,
  `MeasureTheory.HasForwardSemiExpDecay.norm_mellin_le_div`,
  `MeasureTheory.HasForwardSemiExpDecay.eLpNorm_mellin_vertical_le`,
  `MeasureTheory.HasForwardSemiExpDecay.integral_cauchy_mellin_verticalStrip`,
  and the corresponding theorems for `HasBackwardSemiExpDecay` and `HasExpDecayPos`.
- **Active non-vacuity witness**:
  `MeasureTheory.mellin_exp_neg_log_sq_zero`,
  `MeasureTheory.mellin_exp_neg_log_sq_zero_ne_zero`,
  `MeasureTheory.mellinStripBound_exp_neg_log_sq_pos`.

## Source correspondence

Formalizes the Mellin transform theory of semi-exponential decay subspaces on `(0, ∞)`:
half-plane convergence and holomorphicity, Euler operational identities, vertical strip
rapid decay `(1 + |y|)^N |M φ (σ + i y)| ≤ C_{N, a, b}`, vertical $L^p$ bounds, and
vertical-strip Cauchy contour reproduction.
-/

@[expose] public section

open Filter Set Real Complex Asymptotics
open scoped Topology ContDiff ENNReal

namespace MeasureTheory

/-! ### Growth Bounds and Local Integrability on `IsSchwartzBruhatPos` -/

section SchwartzBruhatGrowth

/-- Every function `φ` satisfying `IsSchwartzBruhatPos` is uniformly bounded on `(0, ∞)`. -/
theorem isBounded_Ioi_of_isSchwartzBruhatPos {φ : ℝ → ℂ} (h : IsSchwartzBruhatPos φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ‖φ t‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((isSchwartzBruhatPos_iff φ).1 h).2 0 0
  refine ⟨max C 0, le_max_right _ _, fun t ht ↦ ?_⟩
  have ht' := hC t ht
  rw [eulerHomogOp_iterate_zero, pow_zero] at ht'
  have hle : ‖φ t‖ ≤ (1 + (1 : ℝ)) * ‖φ t‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (by norm_num)
  exact hle.trans (ht'.trans (le_max_left _ _))

/-- Every function `φ` satisfying `IsSchwartzBruhatPos` is `O(t ^ 0)` as `t → 0⁺`. -/
theorem isBigO_nhdsGT_zero_of_isSchwartzBruhatPos {φ : ℝ → ℂ} (h : IsSchwartzBruhatPos φ) :
    φ =O[𝓝[>] 0] (· ^ (0 : ℝ)) := by
  obtain ⟨C, _, hC⟩ := isBounded_Ioi_of_isSchwartzBruhatPos h
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.rpow_zero, Real.norm_of_nonneg zero_le_one, mul_one]
  exact hC t ht

/-- Every function `φ` satisfying `IsSchwartzBruhatPos` is `O(t ^ 0)` as `t → +∞`. -/
theorem isBigO_atTop_zero_of_isSchwartzBruhatPos {φ : ℝ → ℂ} (h : IsSchwartzBruhatPos φ) :
    φ =O[atTop] (· ^ (0 : ℝ)) := by
  obtain ⟨C, _, hC⟩ := isBounded_Ioi_of_isSchwartzBruhatPos h
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.rpow_zero, Real.norm_of_nonneg zero_le_one, mul_one]
  exact hC t ht

/-- Every function `φ` satisfying `IsSchwartzBruhatPos` is locally integrable on `(0, ∞)`. -/
theorem locallyIntegrableOn_Ioi_of_isSchwartzBruhatPos {φ : ℝ → ℂ}
    (h : IsSchwartzBruhatPos φ) : LocallyIntegrableOn φ (Ioi 0) :=
  ((isSchwartzBruhatPos_iff φ).1 h).1.continuousOn.locallyIntegrableOn measurableSet_Ioi

private lemma diffOn_euler_of_isSB {φ : ℝ → ℂ} (h : IsSchwartzBruhatPos φ) (k : ℕ) :
    DifferentiableOn ℝ (MeasureTheory.eulerHomogOp^[k] φ) (Ioi 0) :=
  ((isSchwartzBruhatPos_iff _).1 (h.eulerHomogOp_iterate k)).1.differentiableOn (by simp)

end SchwartzBruhatGrowth

/-! ### Forward Semi-Exponential Decay on `Complex.rightHalfPlane 0` -/

namespace HasForwardSemiExpDecay

/-- A function with forward semi-exponential decay satisfies `φ =O[atTop] (· ^ (-a))` for
every real exponent `a : ℝ`. -/
theorem isBigO_atTop {φ : ℝ → ℂ} (h : HasForwardSemiExpDecay φ) (a : ℝ) :
    φ =O[atTop] (· ^ (-a)) := by
  let k : ℕ := ⌈max a 0⌉₊
  obtain ⟨C, hC⟩ := ((hasForwardSemiExpDecay_iff φ).1 h).2 0 k
  refine Asymptotics.IsBigO.of_bound (max C 0) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hk_bound : t ^ k * ‖φ t‖ ≤ C := by
    simpa only [eulerHomogOp_iterate_zero] using hC t ht
  have hak : a ≤ (k : ℝ) := (le_max_left a 0).trans (Nat.le_ceil _)
  have hrpow : t ^ (-k : ℝ) ≤ t ^ (-a) :=
    Real.rpow_le_rpow_of_exponent_le ht (neg_le_neg hak)
  have htk_pos : 0 < t ^ k := pow_pos ht0 k
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
  calc
    ‖φ t‖ = (t ^ k)⁻¹ * (t ^ k * ‖φ t‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ htk_pos.ne', one_mul]
    _ ≤ (t ^ k)⁻¹ * C := mul_le_mul_of_nonneg_left hk_bound (by positivity)
    _ ≤ (t ^ k)⁻¹ * max C 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    _ = max C 0 * t ^ (-k : ℝ) := by
        rw [mul_comm, Real.rpow_neg ht0.le, Real.rpow_natCast]
    _ ≤ max C 0 * t ^ (-a) := mul_le_mul_of_nonneg_left hrpow (le_max_right _ _)

/-- A function with forward semi-exponential decay satisfies `φ =O[𝓝[>] 0] (· ^ 0)`. -/
theorem isBigO_nhdsGT_zero {φ : ℝ → ℂ} (h : HasForwardSemiExpDecay φ) :
    φ =O[𝓝[>] 0] (· ^ (0 : ℝ)) :=
  isBigO_nhdsGT_zero_of_isSchwartzBruhatPos ((hasForwardSemiExpDecay_iff φ).1 h).1

/-- Mellin convergence on `Complex.rightHalfPlane 0` for forward semi-exponential decay. -/
theorem mellinConvergent {φ : ℝ → ℂ} (h : HasForwardSemiExpDecay φ) {s : ℂ}
    (hs : s ∈ Complex.rightHalfPlane 0) : MellinConvergent φ s := by
  rw [Complex.mem_rightHalfPlane_iff] at hs
  exact mellinConvergent_of_isBigO_rpow
    (locallyIntegrableOn_Ioi_of_isSchwartzBruhatPos ((hasForwardSemiExpDecay_iff φ).1 h).1)
    (h.isBigO_atTop (s.re + 1)) (lt_add_one s.re)
    (by simpa only [neg_zero] using h.isBigO_nhdsGT_zero) hs

/-- Mellin convergence on `Complex.rightHalfPlane 0` for all Euler iterates
`MeasureTheory.eulerHomogOp^[n] φ`. -/
theorem mellinConvergent_eulerHomogOp_iterate {φ : ℝ → ℂ} (h : HasForwardSemiExpDecay φ)
    (n : ℕ) {s : ℂ} (hs : s ∈ Complex.rightHalfPlane 0) :
    MellinConvergent (MeasureTheory.eulerHomogOp^[n] φ) s :=
  (h.eulerHomogOp_iterate n).mellinConvergent hs

/-- Complex analyticity of `mellin φ` on `Complex.rightHalfPlane 0` under forward
semi-exponential decay. -/
theorem analyticOnNhd_mellin {φ : ℝ → ℂ} (h : HasForwardSemiExpDecay φ) :
    AnalyticOnNhd ℂ (mellin φ) (Complex.rightHalfPlane 0) := fun s hs ↦ by
  rw [Complex.mem_rightHalfPlane_iff] at hs
  have hs_strip : s ∈ Complex.HadamardThreeLines.verticalStrip 0 (s.re + 1) :=
    ⟨hs, lt_add_one s.re⟩
  exact analyticOnNhd_mellin_verticalStrip
    (locallyIntegrableOn_Ioi_of_isSchwartzBruhatPos ((hasForwardSemiExpDecay_iff φ).1 h).1)
    (h.isBigO_atTop (s.re + 1)) (by simpa only [neg_zero] using h.isBigO_nhdsGT_zero) s hs_strip

/-- Holomorphicity (`DifferentiableOn ℂ`) of `mellin φ` on `Complex.rightHalfPlane 0`. -/
theorem differentiableOn_mellin {φ : ℝ → ℂ} (h : HasForwardSemiExpDecay φ) :
    DifferentiableOn ℂ (mellin φ) (Complex.rightHalfPlane 0) :=
  h.analyticOnNhd_mellin.differentiableOn

/-- `C^ω` regularity (`ContDiffOn ℂ ⊤`) of `mellin φ` on `Complex.rightHalfPlane 0`. -/
theorem contDiffOn_mellin {φ : ℝ → ℂ} (h : HasForwardSemiExpDecay φ) :
    ContDiffOn ℂ ⊤ (mellin φ) (Complex.rightHalfPlane 0) :=
  h.analyticOnNhd_mellin.contDiffOn (Complex.isOpen_rightHalfPlane 0).uniqueDiffOn

/-- Euler operational formula `mellin (eulerHomogOp^[n] φ) s = (-s) ^ n * mellin φ s` on
`Complex.rightHalfPlane 0` under forward semi-exponential decay. -/
theorem mellin_eulerHomogOp_iterate {φ : ℝ → ℂ} (h : HasForwardSemiExpDecay φ)
    (n : ℕ) {s : ℂ} (hs : s ∈ Complex.rightHalfPlane 0) :
    mellin (MeasureTheory.eulerHomogOp^[n] φ) s = (-s) ^ n * mellin φ s :=
  MeasureTheory.mellin_eulerHomogOp_iterate
    (fun k _ ↦ diffOn_euler_of_isSB ((hasForwardSemiExpDecay_iff φ).1 h).1 k)
    (fun k _ ↦ h.mellinConvergent_eulerHomogOp_iterate k hs)

end HasForwardSemiExpDecay

/-! ### Backward Semi-Exponential Decay on `Complex.leftHalfPlane 0` -/

namespace HasBackwardSemiExpDecay

/-- A function with backward semi-exponential decay satisfies `φ =O[𝓝[>] 0] (· ^ (-b))` for
every real exponent `b : ℝ`. -/
theorem isBigO_nhdsGT_zero {φ : ℝ → ℂ} (h : HasBackwardSemiExpDecay φ) (b : ℝ) :
    φ =O[𝓝[>] 0] (· ^ (-b)) := by
  let k : ℕ := ⌈max (-b) 0⌉₊
  obtain ⟨C, hC⟩ := ((hasBackwardSemiExpDecay_iff φ).1 h).2 0 k
  refine Asymptotics.IsBigO.of_bound (max C 0) ?_
  have hIoc : Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one))
  filter_upwards [hIoc] with t ⟨ht0, ht1⟩
  have hk_bound : t ^ (-(k : ℤ)) * ‖φ t‖ ≤ C := by
    simpa only [eulerHomogOp_iterate_zero] using hC t ht0 ht1
  have hbk : -b ≤ (k : ℝ) := (le_max_left (-b) 0).trans (Nat.le_ceil _)
  have hrpow : t ^ (k : ℝ) ≤ t ^ (-b) :=
    Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hbk
  have htk_pos : 0 < t ^ (-(k : ℤ)) := zpow_pos ht0 _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
  calc
    ‖φ t‖ = (t ^ (-(k : ℤ)))⁻¹ * (t ^ (-(k : ℤ)) * ‖φ t‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ htk_pos.ne', one_mul]
    _ ≤ (t ^ (-(k : ℤ)))⁻¹ * C := mul_le_mul_of_nonneg_left hk_bound (by positivity)
    _ ≤ (t ^ (-(k : ℤ)))⁻¹ * max C 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    _ = max C 0 * t ^ (k : ℝ) := by
        rw [mul_comm, zpow_neg, zpow_natCast, inv_inv, Real.rpow_natCast]
    _ ≤ max C 0 * t ^ (-b) := mul_le_mul_of_nonneg_left hrpow (le_max_right _ _)

/-- A function with backward semi-exponential decay satisfies `φ =O[atTop] (· ^ 0)`. -/
theorem isBigO_atTop {φ : ℝ → ℂ} (h : HasBackwardSemiExpDecay φ) :
    φ =O[atTop] (· ^ (0 : ℝ)) :=
  isBigO_atTop_zero_of_isSchwartzBruhatPos ((hasBackwardSemiExpDecay_iff φ).1 h).1

/-- Mellin convergence on `Complex.leftHalfPlane 0` for backward semi-exponential decay. -/
theorem mellinConvergent {φ : ℝ → ℂ} (h : HasBackwardSemiExpDecay φ) {s : ℂ}
    (hs : s ∈ Complex.leftHalfPlane 0) : MellinConvergent φ s := by
  rw [Complex.mem_leftHalfPlane_iff] at hs
  exact mellinConvergent_of_isBigO_rpow
    (locallyIntegrableOn_Ioi_of_isSchwartzBruhatPos ((hasBackwardSemiExpDecay_iff φ).1 h).1)
    (by simpa only [neg_zero] using h.isBigO_atTop) hs
    (h.isBigO_nhdsGT_zero (s.re - 1)) (sub_one_lt s.re)

/-- Mellin convergence on `Complex.leftHalfPlane 0` for all Euler iterates
`MeasureTheory.eulerHomogOp^[n] φ`. -/
theorem mellinConvergent_eulerHomogOp_iterate {φ : ℝ → ℂ} (h : HasBackwardSemiExpDecay φ)
    (n : ℕ) {s : ℂ} (hs : s ∈ Complex.leftHalfPlane 0) :
    MellinConvergent (MeasureTheory.eulerHomogOp^[n] φ) s :=
  (h.eulerHomogOp_iterate n).mellinConvergent hs

/-- Complex analyticity of `mellin φ` on `Complex.leftHalfPlane 0` under backward
semi-exponential decay. -/
theorem analyticOnNhd_mellin {φ : ℝ → ℂ} (h : HasBackwardSemiExpDecay φ) :
    AnalyticOnNhd ℂ (mellin φ) (Complex.leftHalfPlane 0) := fun s hs ↦ by
  rw [Complex.mem_leftHalfPlane_iff] at hs
  have hs_strip : s ∈ Complex.HadamardThreeLines.verticalStrip (s.re - 1) 0 :=
    ⟨sub_one_lt s.re, hs⟩
  exact analyticOnNhd_mellin_verticalStrip
    (locallyIntegrableOn_Ioi_of_isSchwartzBruhatPos ((hasBackwardSemiExpDecay_iff φ).1 h).1)
    (by simpa only [neg_zero] using h.isBigO_atTop)
    (h.isBigO_nhdsGT_zero (s.re - 1)) s hs_strip

/-- Holomorphicity (`DifferentiableOn ℂ`) of `mellin φ` on `Complex.leftHalfPlane 0`. -/
theorem differentiableOn_mellin {φ : ℝ → ℂ} (h : HasBackwardSemiExpDecay φ) :
    DifferentiableOn ℂ (mellin φ) (Complex.leftHalfPlane 0) :=
  h.analyticOnNhd_mellin.differentiableOn

/-- `C^ω` regularity (`ContDiffOn ℂ ⊤`) of `mellin φ` on `Complex.leftHalfPlane 0`. -/
theorem contDiffOn_mellin {φ : ℝ → ℂ} (h : HasBackwardSemiExpDecay φ) :
    ContDiffOn ℂ ⊤ (mellin φ) (Complex.leftHalfPlane 0) :=
  h.analyticOnNhd_mellin.contDiffOn (Complex.isOpen_leftHalfPlane 0).uniqueDiffOn

/-- Euler operational formula `mellin (eulerHomogOp^[n] φ) s = (-s) ^ n * mellin φ s` on
`Complex.leftHalfPlane 0` under backward semi-exponential decay. -/
theorem mellin_eulerHomogOp_iterate {φ : ℝ → ℂ} (h : HasBackwardSemiExpDecay φ)
    (n : ℕ) {s : ℂ} (hs : s ∈ Complex.leftHalfPlane 0) :
    mellin (MeasureTheory.eulerHomogOp^[n] φ) s = (-s) ^ n * mellin φ s :=
  MeasureTheory.mellin_eulerHomogOp_iterate
    (fun k _ ↦ diffOn_euler_of_isSB ((hasBackwardSemiExpDecay_iff φ).1 h).1 k)
    (fun k _ ↦ h.mellinConvergent_eulerHomogOp_iterate k hs)

/-- Inversion `HasMellin` duality: if `φ` has backward semi-exponential decay and
`s ∈ Complex.rightHalfPlane 0`, then `t ↦ φ t⁻¹` is Mellin convergent at `s` with value
`mellin φ (-s)`. -/
theorem hasMellin_comp_inv {φ : ℝ → ℂ} (h : HasBackwardSemiExpDecay φ) {s : ℂ}
    (hs : s ∈ Complex.rightHalfPlane 0) :
    HasMellin (fun t ↦ φ t⁻¹) s (mellin φ (-s)) :=
  ⟨((hasBackwardSemiExpDecay_iff_comp_inv φ).1 h).mellinConvergent hs, _root_.mellin_comp_inv φ s⟩

/-- Inversion Mellin identity on `Complex.rightHalfPlane 0` for backward semi-exponential decay
functions: `mellin (fun t ↦ φ t⁻¹) s = mellin φ (-s)`. -/
theorem mellin_comp_inv {φ : ℝ → ℂ} (h : HasBackwardSemiExpDecay φ) {s : ℂ}
    (hs : s ∈ Complex.rightHalfPlane 0) :
    mellin (fun t ↦ φ t⁻¹) s = mellin φ (-s) :=
  (h.hasMellin_comp_inv hs).2

end HasBackwardSemiExpDecay

/-! ### Two-Sided Exponential Decay and Entire Mellin Transform -/

namespace HasExpDecayPos

/-- Everywhere convergence on `ℂ` of the Mellin transform for functions with two-sided
exponential decay. -/
theorem mellinConvergent {φ : ℝ → ℂ} (h : HasExpDecayPos φ) (s : ℂ) :
    MellinConvergent φ s :=
  let ⟨hfwd, hbwd⟩ := (hasExpDecayPos_iff φ).1 h
  mellinConvergent_of_isBigO_rpow
    (locallyIntegrableOn_Ioi_of_isSchwartzBruhatPos ((hasForwardSemiExpDecay_iff φ).1 hfwd).1)
    (hfwd.isBigO_atTop (s.re + 1)) (lt_add_one s.re)
    (hbwd.isBigO_nhdsGT_zero (s.re - 1)) (sub_one_lt s.re)

/-- Everywhere convergence on `ℂ` of `mellin (MeasureTheory.eulerHomogOp^[n] φ)` under two-sided
exponential decay. -/
theorem mellinConvergent_eulerHomogOp_iterate {φ : ℝ → ℂ} (h : HasExpDecayPos φ)
    (n : ℕ) (s : ℂ) : MellinConvergent (MeasureTheory.eulerHomogOp^[n] φ) s :=
  (h.eulerHomogOp_iterate n).mellinConvergent s

/-- Complex analyticity of `mellin φ` on all of `ℂ` (`AnalyticOnNhd ℂ (mellin φ) univ`)
under two-sided exponential decay. -/
theorem analyticOnNhd_mellin {φ : ℝ → ℂ} (h : HasExpDecayPos φ) :
    AnalyticOnNhd ℂ (mellin φ) univ := fun s _ ↦ by
  obtain ⟨hfwd, hbwd⟩ := (hasExpDecayPos_iff φ).1 h
  have hs_strip : s ∈ Complex.HadamardThreeLines.verticalStrip (s.re - 1) (s.re + 1) :=
    ⟨sub_one_lt s.re, lt_add_one s.re⟩
  exact analyticOnNhd_mellin_verticalStrip
    (locallyIntegrableOn_Ioi_of_isSchwartzBruhatPos ((hasForwardSemiExpDecay_iff φ).1 hfwd).1)
    (hfwd.isBigO_atTop (s.re + 1)) (hbwd.isBigO_nhdsGT_zero (s.re - 1)) s hs_strip

/-- Entire differentiability of `mellin φ` on `ℂ` under two-sided exponential decay. -/
theorem differentiable_mellin {φ : ℝ → ℂ} (h : HasExpDecayPos φ) :
    Differentiable ℂ (mellin φ) :=
  fun s ↦ (h.analyticOnNhd_mellin s (mem_univ s)).differentiableAt

/-- Entire `C^ω` smoothness (`ContDiff ℂ ⊤`) of `mellin φ` on `ℂ` under two-sided exponential
decay. -/
theorem contDiff_mellin {φ : ℝ → ℂ} (h : HasExpDecayPos φ) :
    ContDiff ℂ ⊤ (mellin φ) :=
  contDiffOn_univ.1 (h.analyticOnNhd_mellin.contDiffOn isOpen_univ.uniqueDiffOn)

/-- Global Euler operational formula `mellin (eulerHomogOp^[n] φ) s = (-s) ^ n * mellin φ s`
for all `s : ℂ` under two-sided exponential decay. -/
theorem mellin_eulerHomogOp_iterate {φ : ℝ → ℂ} (h : HasExpDecayPos φ)
    (n : ℕ) (s : ℂ) :
    mellin (MeasureTheory.eulerHomogOp^[n] φ) s = (-s) ^ n * mellin φ s :=
  let ⟨hfwd, _⟩ := (hasExpDecayPos_iff φ).1 h
  MeasureTheory.mellin_eulerHomogOp_iterate
    (fun k _ ↦ diffOn_euler_of_isSB ((hasForwardSemiExpDecay_iff φ).1 hfwd).1 k)
    (fun k _ ↦ h.mellinConvergent_eulerHomogOp_iterate k s)

end HasExpDecayPos

/-! ### Vertical Strip Convexity, Rapid Decay, $L^p$ Bounds, and Cauchy Formula -/

section StripBounds

/-- **Weighted $L^1$ strip convexity**: if `g : ℝ → ℂ` is Mellin convergent at `a` and `b`, then
for every `σ ∈ [a, b]`, `mellinL1Norm g σ ≤ max (mellinL1Norm g a) (mellinL1Norm g b)`. -/
theorem mellinL1Norm_le_max {g : ℝ → ℂ} {a b σ : ℝ}
    (ha : MellinConvergent g a) (hb : MellinConvergent g b) (hσ : σ ∈ Set.Icc a b) :
    mellinL1Norm g σ ≤ max (mellinL1Norm g a) (mellinL1Norm g b) := by
  rcases eq_or_lt_of_le (hσ.1.trans hσ.2) with rfl | hab
  · have hσa : σ = a := le_antisymm hσ.2 hσ.1
    rw [hσa]
    exact le_max_left _ _
  · let θ : ℝ := (σ - a) / (b - a)
    have hden : 0 < b - a := sub_pos.2 hab
    have hθ₀ : 0 ≤ θ := div_nonneg (sub_nonneg.2 hσ.1) hden.le
    have hθ₁ : θ ≤ 1 := (div_le_one hden).2 (sub_le_sub_right hσ.2 a)
    have h1θ : 0 ≤ 1 - θ := sub_nonneg.2 hθ₁
    have hcombo : (1 - θ) * a + θ * b = σ := by
      dsimp only [θ]; field_simp [hden.ne']; ring
    have hlog := mellinL1Norm_le_rpow_mul_rpow ha hb hθ₀ hθ₁
    rw [hcombo] at hlog
    have ham := Real.geom_mean_le_arith_mean2_weighted h1θ hθ₀
      (mellinL1Norm_nonneg g a) (mellinL1Norm_nonneg g b) (sub_add_cancel 1 θ)
    let M : ℝ := max (mellinL1Norm g a) (mellinL1Norm g b)
    calc
      mellinL1Norm g σ ≤ mellinL1Norm g a ^ (1 - θ) * mellinL1Norm g b ^ θ := hlog
      _ ≤ (1 - θ) * mellinL1Norm g a + θ * mellinL1Norm g b := ham
      _ ≤ (1 - θ) * M + θ * M :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1θ)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ₀)
      _ = M := by rw [← add_mul, sub_add_cancel, one_mul]

/-- Endpoint maximum
`max (mellinL1Norm (eulerHomogOp^[N] φ) a) (mellinL1Norm (eulerHomogOp^[N] φ) b)`
controlling `‖s‖^N * ‖mellin φ s‖` throughout the closed strip `a ≤ Re s ≤ b`. -/
noncomputable def mellinVerticalOrderBound (φ : ℝ → ℂ) (N : ℕ) (a b : ℝ) : ℝ :=
  max (mellinL1Norm (eulerHomogOp^[N] φ) a) (mellinL1Norm (eulerHomogOp^[N] φ) b)

/-- Unfolding identity for `MeasureTheory.mellinVerticalOrderBound`. -/
theorem mellinVerticalOrderBound_def (φ : ℝ → ℂ) (N : ℕ) (a b : ℝ) :
    mellinVerticalOrderBound φ N a b =
      max (mellinL1Norm (eulerHomogOp^[N] φ) a) (mellinL1Norm (eulerHomogOp^[N] φ) b) := rfl

/-- Nonnegativity of `MeasureTheory.mellinVerticalOrderBound`. -/
theorem mellinVerticalOrderBound_nonneg (φ : ℝ → ℂ) (N : ℕ) (a b : ℝ) :
    0 ≤ mellinVerticalOrderBound φ N a b :=
  le_max_of_le_left (mellinL1Norm_nonneg _ a)

/-- Uniform polynomial-decay constant `2^N * (B_{0,a,b} + B_{N,a,b})` controlling
`(1 + |y|)^N * ‖mellin φ (σ + i y)‖` throughout the closed strip `a ≤ σ ≤ b`. -/
noncomputable def mellinStripBound (φ : ℝ → ℂ) (N : ℕ) (a b : ℝ) : ℝ :=
  2 ^ N * (mellinVerticalOrderBound φ 0 a b + mellinVerticalOrderBound φ N a b)

/-- Unfolding identity for `MeasureTheory.mellinStripBound`. -/
theorem mellinStripBound_def (φ : ℝ → ℂ) (N : ℕ) (a b : ℝ) :
    mellinStripBound φ N a b =
      2 ^ N * (mellinVerticalOrderBound φ 0 a b + mellinVerticalOrderBound φ N a b) := rfl

/-- Nonnegativity of `MeasureTheory.mellinStripBound`. -/
theorem mellinStripBound_nonneg (φ : ℝ → ℂ) (N : ℕ) (a b : ℝ) :
    0 ≤ mellinStripBound φ N a b :=
  mul_nonneg (by positivity)
    (add_nonneg (mellinVerticalOrderBound_nonneg φ 0 a b)
      (mellinVerticalOrderBound_nonneg φ N a b))

private lemma one_add_abs_pow_le_two_pow_mul {σ y : ℝ} (N : ℕ) :
    (1 + |y|) ^ N ≤ 2 ^ N * (1 + ‖(σ : ℂ) + (y : ℂ) * I‖ ^ N) := by
  have hy_norm : |y| ≤ ‖(σ : ℂ) + (y : ℂ) * I‖ := by
    have him : ((σ : ℂ) + (y : ℂ) * I).im = y := by simp
    simpa only [him] using abs_im_le_norm ((σ : ℂ) + (y : ℂ) * I)
  have h1y : 1 + |y| ≤ 2 * max 1 ‖(σ : ℂ) + (y : ℂ) * I‖ := by
    calc
      1 + |y| ≤ 1 + ‖(σ : ℂ) + (y : ℂ) * I‖ := by gcongr
      _ ≤ max 1 ‖(σ : ℂ) + (y : ℂ) * I‖ + max 1 ‖(σ : ℂ) + (y : ℂ) * I‖ :=
          add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max 1 ‖(σ : ℂ) + (y : ℂ) * I‖ := by ring
  have hmax : (max 1 ‖(σ : ℂ) + (y : ℂ) * I‖) ^ N ≤ 1 + ‖(σ : ℂ) + (y : ℂ) * I‖ ^ N := by
    rcases le_total 1 ‖(σ : ℂ) + (y : ℂ) * I‖ with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left zero_le_one
    · rw [max_eq_left h, one_pow]; exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) N)
  calc
    (1 + |y|) ^ N ≤ (2 * max 1 ‖(σ : ℂ) + (y : ℂ) * I‖) ^ N :=
        pow_le_pow_left₀ (by positivity) h1y N
    _ = 2 ^ N * (max 1 ‖(σ : ℂ) + (y : ℂ) * I‖) ^ N := mul_pow _ _ _
    _ ≤ 2 ^ N * (1 + ‖(σ : ℂ) + (y : ℂ) * I‖ ^ N) :=
        mul_le_mul_of_nonneg_left hmax (by positivity)

private lemma strip_norm_pow_mul_le {φ : ℝ → ℂ} {a b σ : ℝ} {N : ℕ}
    (hdiff : ∀ k < N, DifferentiableOn ℝ (eulerHomogOp^[k] φ) (Ioi 0))
    (hconva : ∀ k ≤ N, MellinConvergent (eulerHomogOp^[k] φ) a)
    (hconvb : ∀ k ≤ N, MellinConvergent (eulerHomogOp^[k] φ) b)
    (hσ : σ ∈ Set.Icc a b) (y : ℝ) :
    ‖(σ : ℂ) + y * I‖ ^ N * ‖mellin φ (σ + y * I)‖ ≤
      mellinVerticalOrderBound φ N a b := by
  have hconvσ : ∀ k ≤ N, MellinConvergent (eulerHomogOp^[k] φ) σ := fun k hk ↦
    (hconva k hk).mono_strip (hconvb k hk) (by simpa using hσ.1) (by simpa using hσ.2)
  refine (norm_pow_mul_norm_mellin_vertical_le hdiff hconvσ y).trans ?_
  rw [mellinVerticalOrderBound_def]
  exact mellinL1Norm_le_max (hconva N le_rfl) (hconvb N le_rfl) hσ

private lemma strip_one_add_abs_pow_mul_le {φ : ℝ → ℂ} {a b σ : ℝ} {N : ℕ}
    (hdiff : ∀ k < N, DifferentiableOn ℝ (eulerHomogOp^[k] φ) (Ioi 0))
    (hconva : ∀ k ≤ N, MellinConvergent (eulerHomogOp^[k] φ) a)
    (hconvb : ∀ k ≤ N, MellinConvergent (eulerHomogOp^[k] φ) b)
    (hσ : σ ∈ Set.Icc a b) (y : ℝ) :
    (1 + |y|) ^ N * ‖mellin φ (σ + y * I)‖ ≤ mellinStripBound φ N a b := by
  have h0 := strip_norm_pow_mul_le (N := 0) (fun _ hk ↦ absurd hk (Nat.not_lt_zero _))
    (fun k hk ↦ Nat.le_zero.1 hk ▸ hconva 0 (Nat.zero_le N))
    (fun k hk ↦ Nat.le_zero.1 hk ▸ hconvb 0 (Nat.zero_le N)) hσ y
  rw [pow_zero, one_mul] at h0
  have hN := strip_norm_pow_mul_le hdiff hconva hconvb hσ y
  rw [mellinStripBound_def]
  calc
    (1 + |y|) ^ N * ‖mellin φ (σ + y * I)‖
      ≤ 2 ^ N * (1 + ‖(σ : ℂ) + (y : ℂ) * I‖ ^ N) * ‖mellin φ (σ + y * I)‖ :=
        mul_le_mul_of_nonneg_right (one_add_abs_pow_le_two_pow_mul N) (norm_nonneg _)
    _ = 2 ^ N * (‖mellin φ (σ + y * I)‖ +
          ‖(σ : ℂ) + y * I‖ ^ N * ‖mellin φ (σ + y * I)‖) := by ring
    _ ≤ 2 ^ N * (mellinVerticalOrderBound φ 0 a b + mellinVerticalOrderBound φ N a b) :=
        mul_le_mul_of_nonneg_left (add_le_add h0 hN) (by positivity)

private lemma strip_norm_mellin_le_div {φ : ℝ → ℂ} {a b σ : ℝ} {N : ℕ}
    (hdiff : ∀ k < N, DifferentiableOn ℝ (eulerHomogOp^[k] φ) (Ioi 0))
    (hconva : ∀ k ≤ N, MellinConvergent (eulerHomogOp^[k] φ) a)
    (hconvb : ∀ k ≤ N, MellinConvergent (eulerHomogOp^[k] φ) b)
    (hσ : σ ∈ Set.Icc a b) (y : ℝ) :
    ‖mellin φ (σ + y * I)‖ ≤ mellinStripBound φ N a b / (1 + |y|) ^ N := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact strip_one_add_abs_pow_mul_le hdiff hconva hconvb hσ y

private lemma strip_eLpNorm_mellin_vertical_le {φ : ℝ → ℂ} {a b σ p : ℝ} {N : ℕ}
    (hp : 1 ≤ p) (hNp : 1 < (N : ℝ) * p)
    (hdiff : ∀ k < N, DifferentiableOn ℝ (eulerHomogOp^[k] φ) (Ioi 0))
    (hconva : ∀ k ≤ N, MellinConvergent (eulerHomogOp^[k] φ) a)
    (hconvb : ∀ k ≤ N, MellinConvergent (eulerHomogOp^[k] φ) b)
    (hσ : σ ∈ Set.Icc a b) :
    eLpNorm (fun y : ℝ ↦ mellin φ ((σ : ℂ) + (y : ℂ) * I)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal
        (mellinStripBound φ N a b * (∫ t : ℝ, (1 + |t|) ^ (-(N : ℝ) * p)) ^ (1 / p)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hp_pos
  have hconvσ : MellinConvergent φ σ :=
    (hconva 0 (Nat.zero_le N)).mono_strip (hconvb 0 (Nat.zero_le N))
      (by simpa using hσ.1) (by simpa using hσ.2)
  have hcont : Continuous (fun y : ℝ ↦ mellin φ ((σ : ℂ) + (y : ℂ) * I)) :=
    continuous_mellin_vertical hconvσ
  have hint_base : Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-(N : ℝ) * p)) volume := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := (N : ℝ) * p)
      (by simpa [Module.finrank_self] using hNp)
    simpa only [Real.norm_eq_abs, neg_mul] using h
  let B : ℝ := mellinStripBound φ N a b
  have hB : 0 ≤ B := mellinStripBound_nonneg φ N a b
  have hint : Integrable (fun y : ℝ ↦ B ^ p * (1 + |y|) ^ (-(N : ℝ) * p)) volume :=
    hint_base.const_mul (B ^ p)
  have hpt : ∀ y : ℝ,
      ‖mellin φ ((σ : ℂ) + (y : ℂ) * I)‖ₑ ^ p ≤
        ENNReal.ofReal (B ^ p * (1 + |y|) ^ (-(N : ℝ) * p)) := fun y ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : ‖mellin φ ((σ : ℂ) + (y : ℂ) * I)‖ ≤ B * (1 + |y|) ^ (-(N : ℝ)) := by
      calc
        ‖mellin φ ((σ : ℂ) + (y : ℂ) * I)‖
          ≤ B / (1 + |y|) ^ N := strip_norm_mellin_le_div hdiff hconva hconvb hσ y
        _ = B * (1 + |y|) ^ (-(N : ℝ)) := by
            rw [div_eq_mul_inv, Real.rpow_neg (by positivity), Real.rpow_natCast]
    calc
      ‖mellin φ ((σ : ℂ) + (y : ℂ) * I)‖ ^ p
        ≤ (B * (1 + |y|) ^ (-(N : ℝ))) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) hle hp_pos.le
      _ = B ^ p * (1 + |y|) ^ (-(N : ℝ) * p) := by
          rw [Real.mul_rpow hB (Real.rpow_nonneg (by positivity) _),
            ← Real.rpow_mul (by positivity)]
  have hlint : ∫⁻ y : ℝ, ‖mellin φ ((σ : ℂ) + (y : ℂ) * I)‖ₑ ^ p ≤
      ENNReal.ofReal (B ^ p * ∫ t : ℝ, (1 + |t|) ^ (-(N : ℝ) * p)) := by
    refine (lintegral_mono hpt).trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun _ ↦ mul_nonneg (Real.rpow_nonneg hB p)
          (Real.rpow_nonneg (by positivity) _)),
      integral_const_mul]
  have hint_nn : 0 ≤ ∫ t : ℝ, (1 + |t|) ^ (-(N : ℝ) * p) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hcont.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp_pos.le]
  calc
    (∫⁻ y : ℝ, ‖mellin φ ((σ : ℂ) + (y : ℂ) * I)‖ₑ ^ p) ^ (1 / p)
      ≤ (ENNReal.ofReal (B ^ p * ∫ t : ℝ, (1 + |t|) ^ (-(N : ℝ) * p))) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hlint (by positivity)
    _ = ENNReal.ofReal ((B ^ p * ∫ t : ℝ, (1 + |t|) ^ (-(N : ℝ) * p)) ^ (1 / p)) :=
        ENNReal.ofReal_rpow_of_nonneg
          (mul_nonneg (Real.rpow_nonneg hB p) hint_nn) (by positivity)
    _ = ENNReal.ofReal (B * (∫ t : ℝ, (1 + |t|) ^ (-(N : ℝ) * p)) ^ (1 / p)) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hB p) hint_nn,
          ← Real.rpow_mul hB, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

section ForwardStrip

private lemma fwd_strip_hyps {φ : ℝ → ℂ}
    (h : HasForwardSemiExpDecay φ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (N : ℕ) :
    (∀ k < N, DifferentiableOn ℝ (MeasureTheory.eulerHomogOp^[k] φ) (Ioi 0)) ∧
      (∀ k ≤ N, MellinConvergent (MeasureTheory.eulerHomogOp^[k] φ) a) ∧
      (∀ k ≤ N, MellinConvergent (MeasureTheory.eulerHomogOp^[k] φ) b) :=
  ⟨fun k _ ↦ diffOn_euler_of_isSB ((hasForwardSemiExpDecay_iff φ).1 h).1 k,
    fun k _ ↦ h.mellinConvergent_eulerHomogOp_iterate k (by simpa using ha),
    fun k _ ↦ h.mellinConvergent_eulerHomogOp_iterate k (by simpa using ha.trans_le hab)⟩

/-- Order-`N` norm decay on a closed right-half-plane strip `0 < a ≤ σ ≤ b` under forward
semi-exponential decay. -/
theorem HasForwardSemiExpDecay.norm_pow_mul_norm_mellin_le {φ : ℝ → ℂ}
    (h : HasForwardSemiExpDecay φ) {a b σ : ℝ} (ha : 0 < a) (hσ : σ ∈ Set.Icc a b)
    (N : ℕ) (y : ℝ) :
    ‖(σ : ℂ) + y * I‖ ^ N * ‖mellin φ (σ + y * I)‖ ≤
      mellinVerticalOrderBound φ N a b :=
  let ⟨hd, ha', hb'⟩ := fwd_strip_hyps h ha (hσ.1.trans hσ.2) N
  strip_norm_pow_mul_le hd ha' hb' hσ y

/-- Rapid vertical strip decay `(1 + |y|)^N * ‖mellin φ (σ + i y)‖ ≤ mellinStripBound φ N a b`
on `0 < a ≤ σ ≤ b` under forward semi-exponential decay. -/
theorem HasForwardSemiExpDecay.one_add_abs_pow_mul_norm_mellin_le {φ : ℝ → ℂ}
    (h : HasForwardSemiExpDecay φ) {a b σ : ℝ} (ha : 0 < a) (hσ : σ ∈ Set.Icc a b)
    (N : ℕ) (y : ℝ) :
    (1 + |y|) ^ N * ‖mellin φ (σ + y * I)‖ ≤ mellinStripBound φ N a b :=
  let ⟨hd, ha', hb'⟩ := fwd_strip_hyps h ha (hσ.1.trans hσ.2) N
  strip_one_add_abs_pow_mul_le hd ha' hb' hσ y

/-- Pointwise rapid vertical decay quotient bound on `0 < a ≤ σ ≤ b` under forward
semi-exponential decay. -/
theorem HasForwardSemiExpDecay.norm_mellin_le_div {φ : ℝ → ℂ}
    (h : HasForwardSemiExpDecay φ) {a b σ : ℝ} (ha : 0 < a) (hσ : σ ∈ Set.Icc a b)
    (N : ℕ) (y : ℝ) :
    ‖mellin φ (σ + y * I)‖ ≤ mellinStripBound φ N a b / (1 + |y|) ^ N :=
  let ⟨hd, ha', hb'⟩ := fwd_strip_hyps h ha (hσ.1.trans hσ.2) N
  strip_norm_mellin_le_div hd ha' hb' hσ y

/-- Uniform vertical $L^p$ bound on `0 < a ≤ σ ≤ b` for `p ≥ 1` and `1 < N * p` under forward
semi-exponential decay. -/
theorem HasForwardSemiExpDecay.eLpNorm_mellin_vertical_le {φ : ℝ → ℂ}
    (h : HasForwardSemiExpDecay φ) {a b σ p : ℝ} (ha : 0 < a) (hσ : σ ∈ Set.Icc a b)
    (hp : 1 ≤ p) {N : ℕ} (hNp : 1 < (N : ℝ) * p) :
    eLpNorm (fun y : ℝ ↦ mellin φ ((σ : ℂ) + (y : ℂ) * I)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal
        (mellinStripBound φ N a b * (∫ t : ℝ, (1 + |t|) ^ (-(N : ℝ) * p)) ^ (1 / p)) :=
  let ⟨hd, ha', hb'⟩ := fwd_strip_hyps h ha (hσ.1.trans hσ.2) N
  strip_eLpNorm_mellin_vertical_le hp hNp hd ha' hb' hσ

/-- Vertical-strip Cauchy integral formula for `mellin φ` on `0 < a₁ < Re z < a₂` under forward
semi-exponential decay. -/
theorem HasForwardSemiExpDecay.integral_cauchy_mellin_verticalStrip {φ : ℝ → ℂ}
    (h : HasForwardSemiExpDecay φ) {a₁ a₂ : ℝ} (ha : 0 < a₁)
    {z : ℂ} (hz₁ : a₁ < z.re) (hz₂ : z.re < a₂) :
    (2 * Real.pi : ℂ)⁻¹ *
        ((∫ y : ℝ, mellin φ ((a₂ : ℂ) + (y : ℂ) * I) / ((a₂ : ℂ) + (y : ℂ) * I - z)) -
          (∫ y : ℝ, mellin φ ((a₁ : ℂ) + (y : ℂ) * I) / ((a₁ : ℂ) + (y : ℂ) * I - z))) =
      mellin φ z :=
  Complex.integral_cauchy_verticalStrip_eq_of_mem (p := 1) le_rfl
    (fun w hw ↦ (h.analyticOnNhd_mellin w
      (Complex.mem_rightHalfPlane_iff.2 (ha.trans_le hw.1))).differentiableAt)
    ⟨mellinStripBound φ 2 a₁ a₂ * (∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ) * 1)) ^ (1 / (1 : ℝ)),
      fun _ hσ ↦ h.eLpNorm_mellin_vertical_le ha hσ le_rfl (by norm_num)⟩
    hz₁ hz₂

end ForwardStrip

section BackwardStrip

private lemma bwd_strip_hyps {φ : ℝ → ℂ}
    (h : HasBackwardSemiExpDecay φ) {a b : ℝ} (hb : b < 0) (hab : a ≤ b) (N : ℕ) :
    (∀ k < N, DifferentiableOn ℝ (MeasureTheory.eulerHomogOp^[k] φ) (Ioi 0)) ∧
      (∀ k ≤ N, MellinConvergent (MeasureTheory.eulerHomogOp^[k] φ) a) ∧
      (∀ k ≤ N, MellinConvergent (MeasureTheory.eulerHomogOp^[k] φ) b) :=
  ⟨fun k _ ↦ diffOn_euler_of_isSB ((hasBackwardSemiExpDecay_iff φ).1 h).1 k,
    fun k _ ↦ h.mellinConvergent_eulerHomogOp_iterate k (by simpa using hab.trans_lt hb),
    fun k _ ↦ h.mellinConvergent_eulerHomogOp_iterate k (by simpa using hb)⟩

/-- Order-`N` norm decay on a closed left-half-plane strip `a ≤ σ ≤ b < 0` under backward
semi-exponential decay. -/
theorem HasBackwardSemiExpDecay.norm_pow_mul_norm_mellin_le {φ : ℝ → ℂ}
    (h : HasBackwardSemiExpDecay φ) {a b σ : ℝ} (hb : b < 0) (hσ : σ ∈ Set.Icc a b)
    (N : ℕ) (y : ℝ) :
    ‖(σ : ℂ) + y * I‖ ^ N * ‖mellin φ (σ + y * I)‖ ≤
      mellinVerticalOrderBound φ N a b :=
  let ⟨hd, ha', hb'⟩ := bwd_strip_hyps h hb (hσ.1.trans hσ.2) N
  strip_norm_pow_mul_le hd ha' hb' hσ y

/-- Rapid vertical strip decay `(1 + |y|)^N * ‖mellin φ (σ + i y)‖ ≤ mellinStripBound φ N a b`
on `a ≤ σ ≤ b < 0` under backward semi-exponential decay. -/
theorem HasBackwardSemiExpDecay.one_add_abs_pow_mul_norm_mellin_le {φ : ℝ → ℂ}
    (h : HasBackwardSemiExpDecay φ) {a b σ : ℝ} (hb : b < 0) (hσ : σ ∈ Set.Icc a b)
    (N : ℕ) (y : ℝ) :
    (1 + |y|) ^ N * ‖mellin φ (σ + y * I)‖ ≤ mellinStripBound φ N a b :=
  let ⟨hd, ha', hb'⟩ := bwd_strip_hyps h hb (hσ.1.trans hσ.2) N
  strip_one_add_abs_pow_mul_le hd ha' hb' hσ y

/-- Pointwise rapid vertical decay quotient bound on `a ≤ σ ≤ b < 0` under backward
semi-exponential decay. -/
theorem HasBackwardSemiExpDecay.norm_mellin_le_div {φ : ℝ → ℂ}
    (h : HasBackwardSemiExpDecay φ) {a b σ : ℝ} (hb : b < 0) (hσ : σ ∈ Set.Icc a b)
    (N : ℕ) (y : ℝ) :
    ‖mellin φ (σ + y * I)‖ ≤ mellinStripBound φ N a b / (1 + |y|) ^ N :=
  let ⟨hd, ha', hb'⟩ := bwd_strip_hyps h hb (hσ.1.trans hσ.2) N
  strip_norm_mellin_le_div hd ha' hb' hσ y

/-- Uniform vertical $L^p$ bound on `a ≤ σ ≤ b < 0` for `p ≥ 1` and `1 < N * p` under backward
semi-exponential decay. -/
theorem HasBackwardSemiExpDecay.eLpNorm_mellin_vertical_le {φ : ℝ → ℂ}
    (h : HasBackwardSemiExpDecay φ) {a b σ p : ℝ} (hb : b < 0) (hσ : σ ∈ Set.Icc a b)
    (hp : 1 ≤ p) {N : ℕ} (hNp : 1 < (N : ℝ) * p) :
    eLpNorm (fun y : ℝ ↦ mellin φ ((σ : ℂ) + (y : ℂ) * I)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal
        (mellinStripBound φ N a b * (∫ t : ℝ, (1 + |t|) ^ (-(N : ℝ) * p)) ^ (1 / p)) :=
  let ⟨hd, ha', hb'⟩ := bwd_strip_hyps h hb (hσ.1.trans hσ.2) N
  strip_eLpNorm_mellin_vertical_le hp hNp hd ha' hb' hσ

/-- Vertical-strip Cauchy integral formula for `mellin φ` on `a₁ < Re z < a₂ < 0` under backward
semi-exponential decay. -/
theorem HasBackwardSemiExpDecay.integral_cauchy_mellin_verticalStrip {φ : ℝ → ℂ}
    (h : HasBackwardSemiExpDecay φ) {a₁ a₂ : ℝ} (ha₂ : a₂ < 0)
    {z : ℂ} (hz₁ : a₁ < z.re) (hz₂ : z.re < a₂) :
    (2 * Real.pi : ℂ)⁻¹ *
        ((∫ y : ℝ, mellin φ ((a₂ : ℂ) + (y : ℂ) * I) / ((a₂ : ℂ) + (y : ℂ) * I - z)) -
          (∫ y : ℝ, mellin φ ((a₁ : ℂ) + (y : ℂ) * I) / ((a₁ : ℂ) + (y : ℂ) * I - z))) =
      mellin φ z :=
  Complex.integral_cauchy_verticalStrip_eq_of_mem (p := 1) le_rfl
    (fun w hw ↦ (h.analyticOnNhd_mellin w
      (Complex.mem_leftHalfPlane_iff.2 (hw.2.trans_lt ha₂))).differentiableAt)
    ⟨mellinStripBound φ 2 a₁ a₂ * (∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ) * 1)) ^ (1 / (1 : ℝ)),
      fun _ hσ ↦ h.eLpNorm_mellin_vertical_le ha₂ hσ le_rfl (by norm_num)⟩
    hz₁ hz₂

end BackwardStrip

section TwoSidedStrip

private lemma expDecay_strip_hyps {φ : ℝ → ℂ}
    (h : HasExpDecayPos φ) (a b : ℝ) (N : ℕ) :
    (∀ k < N, DifferentiableOn ℝ (MeasureTheory.eulerHomogOp^[k] φ) (Ioi 0)) ∧
      (∀ k ≤ N, MellinConvergent (MeasureTheory.eulerHomogOp^[k] φ) a) ∧
      (∀ k ≤ N, MellinConvergent (MeasureTheory.eulerHomogOp^[k] φ) b) :=
  let ⟨hfwd, _⟩ := (hasExpDecayPos_iff φ).1 h
  ⟨fun k _ ↦ diffOn_euler_of_isSB ((hasForwardSemiExpDecay_iff φ).1 hfwd).1 k,
    fun k _ ↦ h.mellinConvergent_eulerHomogOp_iterate k a,
    fun k _ ↦ h.mellinConvergent_eulerHomogOp_iterate k b⟩

/-- Order-`N` norm decay on any closed strip `a ≤ σ ≤ b` under two-sided exponential decay. -/
theorem HasExpDecayPos.norm_pow_mul_norm_mellin_le {φ : ℝ → ℂ}
    (h : HasExpDecayPos φ) {a b σ : ℝ} (hσ : σ ∈ Set.Icc a b) (N : ℕ) (y : ℝ) :
    ‖(σ : ℂ) + y * I‖ ^ N * ‖mellin φ (σ + y * I)‖ ≤
      mellinVerticalOrderBound φ N a b :=
  let ⟨hd, ha', hb'⟩ := expDecay_strip_hyps h a b N
  strip_norm_pow_mul_le hd ha' hb' hσ y

/-- Rapid vertical strip decay `(1 + |y|)^N * ‖mellin φ (σ + i y)‖ ≤ mellinStripBound φ N a b`
on any closed strip `a ≤ σ ≤ b` under two-sided exponential decay. -/
theorem HasExpDecayPos.one_add_abs_pow_mul_norm_mellin_le {φ : ℝ → ℂ}
    (h : HasExpDecayPos φ) {a b σ : ℝ} (hσ : σ ∈ Set.Icc a b) (N : ℕ) (y : ℝ) :
    (1 + |y|) ^ N * ‖mellin φ (σ + y * I)‖ ≤ mellinStripBound φ N a b :=
  let ⟨hd, ha', hb'⟩ := expDecay_strip_hyps h a b N
  strip_one_add_abs_pow_mul_le hd ha' hb' hσ y

/-- Pointwise rapid vertical decay quotient bound on any closed strip `a ≤ σ ≤ b` under
two-sided exponential decay. -/
theorem HasExpDecayPos.norm_mellin_le_div {φ : ℝ → ℂ}
    (h : HasExpDecayPos φ) {a b σ : ℝ} (hσ : σ ∈ Set.Icc a b) (N : ℕ) (y : ℝ) :
    ‖mellin φ (σ + y * I)‖ ≤ mellinStripBound φ N a b / (1 + |y|) ^ N :=
  let ⟨hd, ha', hb'⟩ := expDecay_strip_hyps h a b N
  strip_norm_mellin_le_div hd ha' hb' hσ y

/-- Uniform vertical $L^p$ bound on any closed strip `a ≤ σ ≤ b` for `p ≥ 1` and `1 < N * p`
under two-sided exponential decay. -/
theorem HasExpDecayPos.eLpNorm_mellin_vertical_le {φ : ℝ → ℂ}
    (h : HasExpDecayPos φ) {a b σ p : ℝ} (hσ : σ ∈ Set.Icc a b)
    (hp : 1 ≤ p) {N : ℕ} (hNp : 1 < (N : ℝ) * p) :
    eLpNorm (fun y : ℝ ↦ mellin φ ((σ : ℂ) + (y : ℂ) * I)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal
        (mellinStripBound φ N a b * (∫ t : ℝ, (1 + |t|) ^ (-(N : ℝ) * p)) ^ (1 / p)) :=
  let ⟨hd, ha', hb'⟩ := expDecay_strip_hyps h a b N
  strip_eLpNorm_mellin_vertical_le hp hNp hd ha' hb' hσ

/-- Vertical-strip Cauchy integral formula for `mellin φ` on any closed strip `a₁ ≤ Re s ≤ a₂`
under two-sided exponential decay. -/
theorem HasExpDecayPos.integral_cauchy_mellin_verticalStrip {φ : ℝ → ℂ}
    (h : HasExpDecayPos φ) {a₁ a₂ : ℝ} {z : ℂ} (hz₁ : a₁ < z.re) (hz₂ : z.re < a₂) :
    (2 * Real.pi : ℂ)⁻¹ *
        ((∫ y : ℝ, mellin φ ((a₂ : ℂ) + (y : ℂ) * I) / ((a₂ : ℂ) + (y : ℂ) * I - z)) -
          (∫ y : ℝ, mellin φ ((a₁ : ℂ) + (y : ℂ) * I) / ((a₁ : ℂ) + (y : ℂ) * I - z))) =
      mellin φ z :=
  Complex.integral_cauchy_verticalStrip_eq_of_mem (p := 1) le_rfl
    (fun w _ ↦ h.differentiable_mellin w)
    ⟨mellinStripBound φ 2 a₁ a₂ * (∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ) * 1)) ^ (1 / (1 : ℝ)),
      fun _ hσ ↦ h.eLpNorm_mellin_vertical_le hσ le_rfl (by norm_num)⟩
    hz₁ hz₂

end TwoSidedStrip

end StripBounds

/-! ### Active Non-Vacuity Witness -/

section Witness

/-- Explicit Mellin evaluation on the log-Gaussian `t ↦ exp (-(log t)^2)` at `s = 0`:
`mellin (fun t ↦ (Real.exp (-(Real.log t) ^ 2) : ℂ)) 0 = √π`. -/
theorem mellin_exp_neg_log_sq_zero :
    mellin (fun t : ℝ ↦ (Real.exp (-(Real.log t) ^ 2) : ℂ)) 0 = (Real.sqrt Real.pi : ℂ) := by
  rw [mellin, ← integral_comp_exp]
  have hre : (fun u : ℝ ↦
      Real.exp u • ((Real.exp u : ℂ) ^ ((0 : ℂ) - 1) •
        (Real.exp (-(Real.log (Real.exp u)) ^ 2) : ℂ))) =
      fun u : ℝ ↦ Complex.ofRealCLM (Real.exp (-1 * u ^ 2)) := by
    ext u
    have hexp : (Real.exp u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos u).ne'
    rw [zero_sub, Complex.cpow_neg_one, Real.log_exp, Complex.real_smul,
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hexp, one_mul, neg_one_mul]
    rfl
  rw [hre, Complex.ofRealCLM.integral_comp_comm (integrable_exp_neg_mul_sq one_pos),
    Complex.ofRealCLM_apply, integral_gaussian, div_one]

/-- Non-vanishing of `mellin (fun t ↦ exp (-(log t)^2)) 0`. -/
theorem mellin_exp_neg_log_sq_zero_ne_zero :
    mellin (fun t : ℝ ↦ (Real.exp (-(Real.log t) ^ 2) : ℂ)) 0 ≠ 0 := by
  rw [mellin_exp_neg_log_sq_zero]
  exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'

/-- Positive strip decay witness: for any strip `[a, b]` containing `0` and any `N : ℕ`,
`mellinStripBound` of `t ↦ exp (-(log t)^2)` is strictly positive. -/
theorem mellinStripBound_exp_neg_log_sq_pos {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (N : ℕ) :
    0 < mellinStripBound (fun t : ℝ ↦ (Real.exp (-(Real.log t) ^ 2) : ℂ)) N a b := by
  have hle := hasExpDecayPos_exp_neg_log_sq.one_add_abs_pow_mul_norm_mellin_le
    (a := a) (b := b) ⟨ha, hb⟩ N 0
  rw [abs_zero, add_zero, one_pow, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at hle
  have hpos : 0 < ‖mellin (fun t : ℝ ↦ (Real.exp (-(Real.log t) ^ 2) : ℂ)) 0‖ :=
    norm_pos_iff.2 mellin_exp_neg_log_sq_zero_ne_zero
  exact hpos.trans_le hle

end Witness

end MeasureTheory
