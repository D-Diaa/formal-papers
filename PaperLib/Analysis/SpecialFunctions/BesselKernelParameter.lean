/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.BesselKernel
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bessel Subflow Inverse and Stationary Kernel Parameters

This module develops the inverse branch `Y(x)` of the Bessel subflow `X(y) = √y J_1(2 √y)` on
`[0, x_c]`, the stationary root equation `Q(Y, T) = ∫_0^1 a(T (1 - s^2) + Y s^2) ds = 0` and its
unique root `T(Y)` on `[0, y_0]`, and the associated stationary kernel parameters: the half-zero
`Δ(Y) = T(Y) - Y`, first positive zero `r(Y) = 2 Δ(Y)` of `K_Y`, action `I(Y)`, auxiliary integral
`J(Y)`, cusp density `λ(Y)`, density ratio `β(Y)`, rescaled parameter `Ψ(x)`, normalized kernels
`K̃_Y` and `H̃_Y`, scalar constants `A_Y`, `θ_Y`, prefactor `ϖ(Y)`, and boundary factor `b_Y(L)`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology Interval

namespace Real

/-! ### Inverse branch `Y(x)` of the Bessel subflow on `[0, x_c]` -/

/-- Inverse branch `Y(x)` of `Real.besselSubflowX` mapping `[0, x_c]` onto `[0, y_0]`. -/
def besselSubflowY (x : ℝ) : ℝ :=
  Function.invFunOn besselSubflowX (Set.Icc 0 besselSubflowCriticalY) x

/-- Unfolding formula for `Real.besselSubflowY`. -/
lemma besselSubflowY_def (x : ℝ) :
    besselSubflowY x = Function.invFunOn besselSubflowX (Set.Icc 0 besselSubflowCriticalY) x := by
  rfl

private lemma besselSubflowX_image_Icc :
    besselSubflowX '' Set.Icc 0 besselSubflowCriticalY = Set.Icc 0 besselSubflowCriticalX := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← besselSubflowX_zero]
      exact strictMonoOn_besselSubflowX.monotoneOn
        ⟨le_rfl, zero_lt_besselSubflowCriticalY.le⟩ hy hy.1
    · rw [besselSubflowCriticalX_def]
      exact strictMonoOn_besselSubflowX.monotoneOn
        hy ⟨zero_lt_besselSubflowCriticalY.le, le_rfl⟩ hy.2
  · intro x hx
    have h0 : besselSubflowX 0 = 0 := besselSubflowX_zero
    have h1 : besselSubflowX besselSubflowCriticalY = besselSubflowCriticalX := rfl
    exact intermediate_value_Icc zero_lt_besselSubflowCriticalY.le
      contDiff_besselSubflowX.continuous.continuousOn ⟨h0.symm ▸ hx.1, h1.symm ▸ hx.2⟩

/-- Membership `Y(x) ∈ [0, y_0]` for `x ∈ [0, x_c]`. -/
theorem besselSubflowY_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 besselSubflowCriticalX) :
    besselSubflowY x ∈ Set.Icc 0 besselSubflowCriticalY := by
  have hmem : x ∈ besselSubflowX '' Set.Icc 0 besselSubflowCriticalY :=
    besselSubflowX_image_Icc.symm ▸ hx
  rw [besselSubflowY_def]
  exact Function.invFunOn_mem hmem

/-- Right inverse identity `X(Y(x)) = x` for `x ∈ [0, x_c]`. -/
theorem besselSubflowX_besselSubflowY {x : ℝ} (hx : x ∈ Set.Icc 0 besselSubflowCriticalX) :
    besselSubflowX (besselSubflowY x) = x := by
  have hmem : x ∈ besselSubflowX '' Set.Icc 0 besselSubflowCriticalY :=
    besselSubflowX_image_Icc.symm ▸ hx
  rw [besselSubflowY_def]
  exact Function.invFunOn_eq hmem

/-- Left inverse identity `Y(X(y)) = y` for `y ∈ [0, y_0]`. -/
theorem besselSubflowY_besselSubflowX {y : ℝ} (hy : y ∈ Set.Icc 0 besselSubflowCriticalY) :
    besselSubflowY (besselSubflowX y) = y := by
  have hx : besselSubflowX y ∈ Set.Icc 0 besselSubflowCriticalX :=
    besselSubflowX_image_Icc ▸ ⟨y, hy, rfl⟩
  exact strictMonoOn_besselSubflowX.injOn (besselSubflowY_mem_Icc hx) hy
    (besselSubflowX_besselSubflowY hx)

/-- Origin value `Y(0) = 0`. -/
@[simp] theorem besselSubflowY_zero : besselSubflowY 0 = 0 := by
  simpa [besselSubflowX_zero] using
    besselSubflowY_besselSubflowX ⟨le_rfl, zero_lt_besselSubflowCriticalY.le⟩

/-- Critical endpoint value `Y(x_c) = y_0`. -/
@[simp] theorem besselSubflowY_criticalX :
    besselSubflowY besselSubflowCriticalX = besselSubflowCriticalY := by
  simpa [besselSubflowCriticalX_def] using
    besselSubflowY_besselSubflowX ⟨zero_lt_besselSubflowCriticalY.le, le_rfl⟩

/-- Strict monotonicity of `Real.besselSubflowY` on `[0, x_c]`. -/
theorem strictMonoOn_besselSubflowY :
    StrictMonoOn besselSubflowY (Set.Icc 0 besselSubflowCriticalX) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  by_contra! hle
  have hX := strictMonoOn_besselSubflowX.monotoneOn
    (besselSubflowY_mem_Icc hx₂) (besselSubflowY_mem_Icc hx₁) hle
  rw [besselSubflowX_besselSubflowY hx₂, besselSubflowX_besselSubflowY hx₁] at hX
  linarith

/-- Half-open range membership `Y(x) ∈ [0, y_0)` for `x ∈ [0, x_c)`. -/
theorem besselSubflowY_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico 0 besselSubflowCriticalX) :
    besselSubflowY x ∈ Set.Ico 0 besselSubflowCriticalY := by
  refine ⟨(besselSubflowY_mem_Icc ⟨hx.1, hx.2.le⟩).1, ?_⟩
  rw [← besselSubflowY_criticalX]
  exact strictMonoOn_besselSubflowY ⟨hx.1, hx.2.le⟩
    ⟨zero_lt_besselSubflowCriticalX.le, le_rfl⟩ hx.2

/-- Continuity of `Real.besselSubflowY` on `[0, x_c]`. -/
theorem continuousOn_besselSubflowY :
    ContinuousOn besselSubflowY (Set.Icc 0 besselSubflowCriticalX) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  set y := besselSubflowY x
  have hy : y ∈ Set.Icc 0 besselSubflowCriticalY := besselSubflowY_mem_Icc hx
  set y₁ := max 0 (y - ε / 2)
  set y₂ := min besselSubflowCriticalY (y + ε / 2)
  have hy₁ : y₁ ∈ Set.Icc 0 besselSubflowCriticalY :=
    ⟨le_max_left _ _, max_le zero_lt_besselSubflowCriticalY.le (by linarith [hy.2])⟩
  have hy₂ : y₂ ∈ Set.Icc 0 besselSubflowCriticalY :=
    ⟨le_min zero_lt_besselSubflowCriticalY.le (by linarith [hy.1]), min_le_left _ _⟩
  have hδ₁ : 0 < if y = 0 then 1 else x - besselSubflowX y₁ := by
    split_ifs with h0
    · exact zero_lt_one
    · have hy1_lt : y₁ < y := max_lt (lt_of_le_of_ne hy.1 (Ne.symm h0)) (by linarith)
      have hXlt := strictMonoOn_besselSubflowX hy₁ hy hy1_lt
      rw [besselSubflowX_besselSubflowY hx] at hXlt
      linarith
  have hδ₂ : 0 < if y = besselSubflowCriticalY then 1 else besselSubflowX y₂ - x := by
    split_ifs with h1
    · exact zero_lt_one
    · have hy2_gt : y < y₂ :=
        lt_min (lt_of_le_of_ne hy.2 h1) (by linarith)
      have hXlt := strictMonoOn_besselSubflowX hy hy₂ hy2_gt
      rw [besselSubflowX_besselSubflowY hx] at hXlt
      linarith
  refine ⟨min (if y = 0 then 1 else x - besselSubflowX y₁)
      (if y = besselSubflowCriticalY then 1 else besselSubflowX y₂ - x),
    lt_min hδ₁ hδ₂, fun x' hx' hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hlo : y₁ ≤ besselSubflowY x' := by
    by_cases h0 : y = 0
    · have : y₁ = 0 := max_eq_left (by linarith)
      rw [this]
      exact (besselSubflowY_mem_Icc hx').1
    · have hlt' : x' - x > -(x - besselSubflowX y₁) := by
        have h1 : |x' - x| < x - besselSubflowX y₁ := by
          refine hdist.trans_le ?_
          simp [h0]
        linarith [(abs_lt.mp h1).1]
      have hx1 : besselSubflowX y₁ ∈ Set.Icc 0 besselSubflowCriticalX :=
        besselSubflowX_image_Icc ▸ ⟨y₁, hy₁, rfl⟩
      rw [← besselSubflowY_besselSubflowX hy₁]
      exact (strictMonoOn_besselSubflowY hx1 hx' (by linarith)).le
  have hhi : besselSubflowY x' ≤ y₂ := by
    by_cases h1 : y = besselSubflowCriticalY
    · have : y₂ = besselSubflowCriticalY := min_eq_left (by linarith)
      rw [this]
      exact (besselSubflowY_mem_Icc hx').2
    · have hlt' : x' - x < besselSubflowX y₂ - x := by
        have h2 : |x' - x| < besselSubflowX y₂ - x := by
          refine hdist.trans_le ?_
          simp [h1]
        exact (abs_lt.mp h2).2
      have hx2 : besselSubflowX y₂ ∈ Set.Icc 0 besselSubflowCriticalX :=
        besselSubflowX_image_Icc ▸ ⟨y₂, hy₂, rfl⟩
      rw [← besselSubflowY_besselSubflowX hy₂]
      exact (strictMonoOn_besselSubflowY hx' hx2 (by linarith)).le
  have h1 : y - ε / 2 ≤ besselSubflowY x' := (le_max_right _ _).trans hlo
  have h2 : besselSubflowY x' ≤ y + ε / 2 := hhi.trans (min_le_right _ _)
  rw [abs_lt]
  constructor <;> linarith

/-- Derivative `Y'(x) = a(Y(x))⁻¹` on the open interval `(0, x_c)`. -/
theorem hasDerivAt_besselSubflowY {x : ℝ} (hx : x ∈ Set.Ioo 0 besselSubflowCriticalX) :
    HasDerivAt besselSubflowY (besselSubflowDeriv (besselSubflowY x))⁻¹ x := by
  have hnhds : Set.Icc 0 besselSubflowCriticalX ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hcont : ContinuousAt besselSubflowY x := continuousOn_besselSubflowY.continuousAt hnhds
  have hy : besselSubflowY x ∈ Set.Ico 0 besselSubflowCriticalY :=
    besselSubflowY_mem_Ico ⟨hx.1.le, hx.2⟩
  have hderiv_ne : besselSubflowDeriv (besselSubflowY x) ≠ 0 :=
    (besselSubflowDeriv_pos_of_mem_Ico hy.1 hy.2).ne'
  have hfg : ∀ᶠ z in 𝓝 x, besselSubflowX (besselSubflowY z) = z :=
    Eventually.mono hnhds fun _ hz ↦ besselSubflowX_besselSubflowY hz
  exact HasDerivAt.of_local_left_inverse hcont
    (hasDerivAt_besselSubflowX (besselSubflowY x)) hderiv_ne hfg

/-! ### Stationary root equation `Q(Y, T) = 0` and root `T(Y)` -/

/-- Stationary kernel equation `Q(Y, T) = ∫_0^1 a(T (1 - s^2) + Y s^2) ds`. -/
def besselStationaryQ (Y T : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, besselSubflowDeriv (T * (1 - s ^ 2) + Y * s ^ 2)

/-- Unfolding formula for `Real.besselStationaryQ`. -/
lemma besselStationaryQ_def (Y T : ℝ) :
    besselStationaryQ Y T =
      ∫ s in (0 : ℝ)..1, besselSubflowDeriv (T * (1 - s ^ 2) + Y * s ^ 2) := by rfl

/-- Identification `Q(Y, T) = K_Y(2 (T - Y))`. -/
theorem besselStationaryQ_eq_besselKernelK (Y T : ℝ) :
    besselStationaryQ Y T = besselKernelK Y (2 * (T - Y)) := by
  rw [besselStationaryQ_def, besselKernelK_def]
  congr 1; ext s; congr 1; ring

/-- Strict antitonicity of `T ↦ Q(Y, T)` on `[0, π² / 4]` for `Y ∈ [0, y_0]`. -/
theorem strictAntiOn_besselStationaryQ (Y : ℝ) (hY : Y ∈ Set.Icc 0 besselSubflowCriticalY) :
    StrictAntiOn (besselStationaryQ Y) (Set.Icc 0 (π ^ 2 / 4)) := by
  intro T₁ hT₁ T₂ hT₂ hlt
  rw [besselStationaryQ_def, besselStationaryQ_def]
  have hY_le : Y ≤ π ^ 2 / 4 := hY.2.trans besselSubflowCriticalY_lt_pi_sq_div_four.le
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (contDiff_besselSubflowDeriv.continuous.comp (by continuity)).continuousOn
    (contDiff_besselSubflowDeriv.continuous.comp (by continuity)).continuousOn
    (fun s hs ↦ ?_) ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
  · have hs1 : 0 ≤ 1 - s ^ 2 := sub_nonneg.mpr (pow_le_one₀ hs.1.le hs.2)
    have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
    have hle1 : T₁ * (1 - s ^ 2) + Y * s ^ 2 ≤ π ^ 2 / 4 := by nlinarith [hT₁.2]
    have hle2 : T₂ * (1 - s ^ 2) + Y * s ^ 2 ≤ π ^ 2 / 4 := by nlinarith [hT₂.2]
    exact strictAntiOn_besselSubflowDeriv.antitoneOn hle1 hle2 (by nlinarith)
  · simp only [sq, mul_zero, sub_zero, mul_one, add_zero]
    exact strictAntiOn_besselSubflowDeriv hT₁.2 hT₂.2 hlt

private lemma strictAntiOn_besselStationaryQ_fst (T : ℝ) (hT : T ∈ Set.Icc 0 (π ^ 2 / 4)) :
    StrictAntiOn (fun Y ↦ besselStationaryQ Y T) (Set.Icc 0 (π ^ 2 / 4)) := by
  intro Y₁ hY₁ Y₂ hY₂ hlt
  dsimp only
  rw [besselStationaryQ_def, besselStationaryQ_def]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (contDiff_besselSubflowDeriv.continuous.comp (by continuity)).continuousOn
    (contDiff_besselSubflowDeriv.continuous.comp (by continuity)).continuousOn
    (fun s hs ↦ ?_) ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  · have hs1 : 0 ≤ 1 - s ^ 2 := sub_nonneg.mpr (pow_le_one₀ hs.1.le hs.2)
    have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
    have hle1 : T * (1 - s ^ 2) + Y₁ * s ^ 2 ≤ π ^ 2 / 4 := by nlinarith [hT.2, hY₁.2]
    have hle2 : T * (1 - s ^ 2) + Y₂ * s ^ 2 ≤ π ^ 2 / 4 := by nlinarith [hT.2, hY₂.2]
    exact strictAntiOn_besselSubflowDeriv.antitoneOn hle1 hle2 (by nlinarith)
  · simp only [one_pow, sub_self, mul_zero, zero_add, mul_one]
    exact strictAntiOn_besselSubflowDeriv hY₁.2 hY₂.2 hlt

/-- Strict positivity `Q(Y, y_0) > 0` for `Y ∈ [0, y_0)`. -/
theorem besselStationaryQ_at_criticalY_pos {Y : ℝ} (hY0 : 0 ≤ Y)
    (hY : Y < besselSubflowCriticalY) : 0 < besselStationaryQ Y besselSubflowCriticalY := by
  rw [besselStationaryQ_def]
  refine intervalIntegral.integral_pos zero_lt_one
    (contDiff_besselSubflowDeriv.continuous.comp (by continuity)).continuousOn
    (fun s hs ↦ ?_) ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  · have hs1 : 0 ≤ 1 - s ^ 2 := sub_nonneg.mpr (pow_le_one₀ hs.1.le hs.2)
    have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
    have hle : besselSubflowCriticalY * (1 - s ^ 2) + Y * s ^ 2 ≤ besselSubflowCriticalY := by
      nlinarith
    rw [← besselSubflowDeriv_besselSubflowCriticalY]
    exact strictAntiOn_besselSubflowDeriv.antitoneOn
      (hle.trans besselSubflowCriticalY_lt_pi_sq_div_four.le)
      besselSubflowCriticalY_lt_pi_sq_div_four.le hle
  · simp only [one_pow, sub_self, mul_zero, zero_add, mul_one]
    exact besselSubflowDeriv_pos_of_mem_Ico hY0 hY

/-- Boundary root `Q(0, π² / 4) = 0`. -/
theorem besselStationaryQ_zero_pi_sq_div_four : besselStationaryQ 0 (π ^ 2 / 4) = 0 := by
  rw [besselStationaryQ_eq_besselKernelK, sub_zero,
    show 2 * (π ^ 2 / 4) = π ^ 2 / 2 by ring]
  exact besselKernelK_zero_pi_sq_div_two

/-- Strict negativity `Q(Y, π² / 4) < 0` for `Y ∈ (0, y_0]`. -/
theorem besselStationaryQ_pi_sq_div_four_neg {Y : ℝ} (hY0 : 0 < Y)
    (hY : Y ≤ besselSubflowCriticalY) : besselStationaryQ Y (π ^ 2 / 4) < 0 := by
  rw [← besselStationaryQ_zero_pi_sq_div_four]
  have hpi : (0 : ℝ) ≤ π ^ 2 / 4 := by positivity
  exact strictAntiOn_besselStationaryQ_fst (π ^ 2 / 4) ⟨hpi, le_rfl⟩
    ⟨le_rfl, hpi⟩ ⟨hY0.le, hY.trans besselSubflowCriticalY_lt_pi_sq_div_four.le⟩ hY0

private lemma besselStationaryQ_criticalY_self :
    besselStationaryQ besselSubflowCriticalY besselSubflowCriticalY = 0 := by
  rw [besselStationaryQ_def]
  have h : (fun s : ℝ ↦ besselSubflowDeriv
      (besselSubflowCriticalY * (1 - s ^ 2) + besselSubflowCriticalY * s ^ 2)) =
      fun _ ↦ (0 : ℝ) := by
    ext s
    rw [show besselSubflowCriticalY * (1 - s ^ 2) + besselSubflowCriticalY * s ^ 2 =
      besselSubflowCriticalY by ring]
    exact besselSubflowDeriv_besselSubflowCriticalY
  rw [h, intervalIntegral.integral_zero]

private lemma continuous_besselStationaryQ (Y : ℝ) : Continuous (besselStationaryQ Y) := by
  have heq : besselStationaryQ Y = fun T ↦ (Function.uncurry besselKernelK) (Y, 2 * (T - Y)) := by
    ext T; exact besselStationaryQ_eq_besselKernelK Y T
  rw [heq]
  exact contDiff_besselKernelK.continuous.comp (continuous_const.prodMk (by continuity))

/-- Existence and uniqueness of the stationary root `T ∈ (y_0, π² / 4]` solving `Q(Y, T) = 0`
for `Y ∈ [0, y_0)`. -/
theorem existsUnique_besselStationaryT {Y : ℝ} (hY : Y ∈ Set.Ico 0 besselSubflowCriticalY) :
    ∃! T, T ∈ Set.Ioc besselSubflowCriticalY (π ^ 2 / 4) ∧ besselStationaryQ Y T = 0 := by
  have hYcc : Y ∈ Set.Icc 0 besselSubflowCriticalY := ⟨hY.1, hY.2.le⟩
  have hsub : Set.Icc besselSubflowCriticalY (π ^ 2 / 4) ⊆ Set.Icc 0 (π ^ 2 / 4) :=
    fun t ht ↦ ⟨zero_lt_besselSubflowCriticalY.le.trans ht.1, ht.2⟩
  have huniq : ∀ T₁ T₂, T₁ ∈ Set.Ioc besselSubflowCriticalY (π ^ 2 / 4) →
      T₂ ∈ Set.Ioc besselSubflowCriticalY (π ^ 2 / 4) →
      besselStationaryQ Y T₁ = 0 → besselStationaryQ Y T₂ = 0 → T₁ = T₂ :=
    fun T₁ T₂ hT₁ hT₂ hQ₁ hQ₂ ↦
      (strictAntiOn_besselStationaryQ Y hYcc).injOn
        (hsub ⟨hT₁.1.le, hT₁.2⟩) (hsub ⟨hT₂.1.le, hT₂.2⟩) (hQ₁.trans hQ₂.symm)
  rcases hY.1.eq_or_lt with rfl | hYpos
  · refine ⟨π ^ 2 / 4, ⟨⟨besselSubflowCriticalY_lt_pi_sq_div_four, le_rfl⟩,
      besselStationaryQ_zero_pi_sq_div_four⟩, fun T ⟨hT, hQ⟩ ↦
        huniq T (π ^ 2 / 4) hT ⟨besselSubflowCriticalY_lt_pi_sq_div_four, le_rfl⟩
          hQ besselStationaryQ_zero_pi_sq_div_four⟩
  · have hpos := besselStationaryQ_at_criticalY_pos hY.1 hY.2
    have hneg := besselStationaryQ_pi_sq_div_four_neg hYpos hY.2.le
    obtain ⟨T, hT, hQT⟩ := intermediate_value_Icc' besselSubflowCriticalY_lt_pi_sq_div_four.le
      (continuous_besselStationaryQ Y).continuousOn ⟨hneg.le, hpos.le⟩
    have hTgt : besselSubflowCriticalY < T :=
      lt_of_le_of_ne hT.1 fun h ↦ by subst h; linarith
    exact ⟨T, ⟨⟨hTgt, hT.2⟩, hQT⟩, fun T' ⟨hT', hQ'⟩ ↦ huniq T' T hT' ⟨hTgt, hT.2⟩ hQ' hQT⟩

/-- Stationary kernel parameter `T(Y)`, the unique root of `Q(Y, T) = 0` in `[y_0, π² / 4]`
for `Y ∈ [0, y_0]`. -/
def besselStationaryT (Y : ℝ) : ℝ :=
  Function.invFunOn (besselStationaryQ Y) (Set.Icc besselSubflowCriticalY (π ^ 2 / 4)) 0

/-- Unfolding formula for `Real.besselStationaryT`. -/
lemma besselStationaryT_def (Y : ℝ) :
    besselStationaryT Y =
      Function.invFunOn (besselStationaryQ Y) (Set.Icc besselSubflowCriticalY (π ^ 2 / 4)) 0 := by
  rfl

private lemma zero_mem_image_besselStationaryQ {Y : ℝ} (hY : Y ∈ Set.Icc 0 besselSubflowCriticalY) :
    (0 : ℝ) ∈ besselStationaryQ Y '' Set.Icc besselSubflowCriticalY (π ^ 2 / 4) := by
  rcases hY.2.eq_or_lt with rfl | hYlt
  · exact ⟨besselSubflowCriticalY, ⟨le_rfl, besselSubflowCriticalY_lt_pi_sq_div_four.le⟩,
      besselStationaryQ_criticalY_self⟩
  · obtain ⟨T, ⟨hT, hQ⟩, _⟩ := existsUnique_besselStationaryT ⟨hY.1, hYlt⟩
    exact ⟨T, ⟨hT.1.le, hT.2⟩, hQ⟩

/-- Membership `T(Y) ∈ [y_0, π² / 4]` for `Y ∈ [0, y_0]`. -/
theorem besselStationaryT_mem_Icc {Y : ℝ} (hY : Y ∈ Set.Icc 0 besselSubflowCriticalY) :
    besselStationaryT Y ∈ Set.Icc besselSubflowCriticalY (π ^ 2 / 4) := by
  rw [besselStationaryT_def]
  exact Function.invFunOn_mem (zero_mem_image_besselStationaryQ hY)

/-- Root equation `Q(Y, T(Y)) = 0` for `Y ∈ [0, y_0]`. -/
theorem besselStationaryQ_besselStationaryT {Y : ℝ} (hY : Y ∈ Set.Icc 0 besselSubflowCriticalY) :
    besselStationaryQ Y (besselStationaryT Y) = 0 := by
  rw [besselStationaryT_def]
  exact Function.invFunOn_eq (zero_mem_image_besselStationaryQ hY)

/-- Uniqueness characterization of `T(Y)` on `[y_0, π² / 4]` for `Y ∈ [0, y_0)`. -/
theorem besselStationaryT_eq_of_eq_zero {Y T : ℝ} (hY : Y ∈ Set.Ico 0 besselSubflowCriticalY)
    (hT : T ∈ Set.Icc besselSubflowCriticalY (π ^ 2 / 4)) (hQ : besselStationaryQ Y T = 0) :
    T = besselStationaryT Y := by
  have hYcc : Y ∈ Set.Icc 0 besselSubflowCriticalY := ⟨hY.1, hY.2.le⟩
  have hTY := besselStationaryT_mem_Icc hYcc
  exact (strictAntiOn_besselStationaryQ Y hYcc).injOn
    ⟨zero_lt_besselSubflowCriticalY.le.trans hT.1, hT.2⟩
    ⟨zero_lt_besselSubflowCriticalY.le.trans hTY.1, hTY.2⟩
    (hQ.trans (besselStationaryQ_besselStationaryT hYcc).symm)

/-- Strict lower bound `T(Y) ∈ (y_0, π² / 4]` for `Y ∈ [0, y_0)`. -/
theorem besselStationaryT_mem_Ioc {Y : ℝ} (hY : Y ∈ Set.Ico 0 besselSubflowCriticalY) :
    besselStationaryT Y ∈ Set.Ioc besselSubflowCriticalY (π ^ 2 / 4) := by
  have hcc := besselStationaryT_mem_Icc ⟨hY.1, hY.2.le⟩
  refine ⟨lt_of_le_of_ne hcc.1 fun h ↦ ?_, hcc.2⟩
  have h0 := besselStationaryQ_besselStationaryT ⟨hY.1, hY.2.le⟩
  rw [← h] at h0
  linarith [besselStationaryQ_at_criticalY_pos hY.1 hY.2]

/-- Value `T(0) = π² / 4`. -/
@[simp] theorem besselStationaryT_zero : besselStationaryT 0 = π ^ 2 / 4 :=
  (besselStationaryT_eq_of_eq_zero ⟨le_rfl, zero_lt_besselSubflowCriticalY⟩
    ⟨besselSubflowCriticalY_lt_pi_sq_div_four.le, le_rfl⟩
    besselStationaryQ_zero_pi_sq_div_four).symm

/-- Value `T(y_0) = y_0`. -/
@[simp] theorem besselStationaryT_criticalY :
    besselStationaryT besselSubflowCriticalY = besselSubflowCriticalY := by
  have hcc : besselSubflowCriticalY ∈ Set.Icc 0 besselSubflowCriticalY :=
    ⟨zero_lt_besselSubflowCriticalY.le, le_rfl⟩
  have hTY := besselStationaryT_mem_Icc hcc
  exact (strictAntiOn_besselStationaryQ besselSubflowCriticalY hcc).injOn
    ⟨zero_lt_besselSubflowCriticalY.le.trans hTY.1, hTY.2⟩
    ⟨zero_lt_besselSubflowCriticalY.le, besselSubflowCriticalY_lt_pi_sq_div_four.le⟩
    ((besselStationaryQ_besselStationaryT hcc).trans besselStationaryQ_criticalY_self.symm)

/-- Vanishing `K_Y(2 (T(Y) - Y)) = 0` for `Y ∈ [0, y_0]`. -/
theorem besselKernelK_two_mul_delta {Y : ℝ} (hY : Y ∈ Set.Icc 0 besselSubflowCriticalY) :
    besselKernelK Y (2 * (besselStationaryT Y - Y)) = 0 := by
  rw [← besselStationaryQ_eq_besselKernelK]
  exact besselStationaryQ_besselStationaryT hY

/-- Strict positivity `K_Y(z) > 0` for `Y ∈ [0, y_0)` and `z ∈ [0, 2 (T(Y) - Y))`,
confirming that `2 (T(Y) - Y)` is the first positive zero of `K_Y`. -/
theorem besselKernelK_pos_of_mem_Ico {Y z : ℝ} (hY : Y ∈ Set.Ico 0 besselSubflowCriticalY)
    (hz0 : 0 ≤ z) (hz : z < 2 * (besselStationaryT Y - Y)) : 0 < besselKernelK Y z := by
  have hYcc : Y ∈ Set.Icc 0 besselSubflowCriticalY := ⟨hY.1, hY.2.le⟩
  have hTY := besselStationaryT_mem_Icc hYcc
  set T := Y + z / 2 with hT
  have hTz : besselKernelK Y z = besselStationaryQ Y T := by
    rw [besselStationaryQ_eq_besselKernelK]
    congr 1; ring
  rw [hTz, ← besselStationaryQ_besselStationaryT hYcc]
  exact strictAntiOn_besselStationaryQ Y hYcc
    ⟨by linarith [hY.1, hT], by linarith [hTY.2, hT]⟩
    ⟨zero_lt_besselSubflowCriticalY.le.trans hTY.1, hTY.2⟩
    (by linarith [hT])

/-- Strict antitonicity of `Real.besselStationaryT` on `[0, y_0]`. -/
theorem strictAntiOn_besselStationaryT :
    StrictAntiOn besselStationaryT (Set.Icc 0 besselSubflowCriticalY) := by
  intro Y₁ hY₁ Y₂ hY₂ hlt
  have hT₁ := besselStationaryT_mem_Icc hY₁
  have hT₂ := besselStationaryT_mem_Icc hY₂
  have hT₂0 : besselStationaryT Y₂ ∈ Set.Icc 0 (π ^ 2 / 4) :=
    ⟨zero_lt_besselSubflowCriticalY.le.trans hT₂.1, hT₂.2⟩
  have hT₁0 : besselStationaryT Y₁ ∈ Set.Icc 0 (π ^ 2 / 4) :=
    ⟨zero_lt_besselSubflowCriticalY.le.trans hT₁.1, hT₁.2⟩
  have hQlt : besselStationaryQ Y₂ (besselStationaryT Y₂) <
      besselStationaryQ Y₁ (besselStationaryT Y₂) :=
    strictAntiOn_besselStationaryQ_fst (besselStationaryT Y₂) hT₂0
      ⟨hY₁.1, hY₁.2.trans besselSubflowCriticalY_lt_pi_sq_div_four.le⟩
      ⟨hY₂.1, hY₂.2.trans besselSubflowCriticalY_lt_pi_sq_div_four.le⟩ hlt
  rw [besselStationaryQ_besselStationaryT hY₂, ← besselStationaryQ_besselStationaryT hY₁] at hQlt
  by_contra! hle
  have hanti := (strictAntiOn_besselStationaryQ Y₁ hY₁).antitoneOn hT₁0 hT₂0 hle
  linarith

/-! ### Stationary kernel parameter functions `Δ`, `r`, `I`, `J`, `λ`, `β`, `Ψ` -/

/-- Half-zero parameter `Δ(Y) = T(Y) - Y`. -/
def besselHalfZero (Y : ℝ) : ℝ := besselStationaryT Y - Y

/-- Unfolding formula for `Real.besselHalfZero`. -/
lemma besselHalfZero_def (Y : ℝ) : besselHalfZero Y = besselStationaryT Y - Y := by rfl

/-- Value `Δ(0) = π² / 4`. -/
@[simp] theorem besselHalfZero_zero : besselHalfZero 0 = π ^ 2 / 4 := by
  simp [besselHalfZero_def]

/-- Critical endpoint value `Δ(y_0) = 0`. -/
@[simp] theorem besselHalfZero_criticalY : besselHalfZero besselSubflowCriticalY = 0 := by
  simp [besselHalfZero_def]

/-- Strict positivity `Δ(Y) > 0` for `Y ∈ [0, y_0)`. -/
theorem besselHalfZero_pos {Y : ℝ} (hY : Y ∈ Set.Ico 0 besselSubflowCriticalY) :
    0 < besselHalfZero Y := by
  rw [besselHalfZero_def]
  linarith [(besselStationaryT_mem_Ioc hY).1, hY.2]

/-- Strict antitonicity of `Δ(Y)` on `[0, y_0]`. -/
theorem strictAntiOn_besselHalfZero :
    StrictAntiOn besselHalfZero (Set.Icc 0 besselSubflowCriticalY) := by
  intro Y₁ hY₁ Y₂ hY₂ hlt
  rw [besselHalfZero_def, besselHalfZero_def]
  linarith [strictAntiOn_besselStationaryT hY₁ hY₂ hlt]

/-- First positive zero `r(Y) = 2 Δ(Y)` of `K_Y`. -/
def besselFirstZero (Y : ℝ) : ℝ := 2 * besselHalfZero Y

/-- Unfolding formula for `Real.besselFirstZero`. -/
lemma besselFirstZero_def (Y : ℝ) : besselFirstZero Y = 2 * besselHalfZero Y := by rfl

/-- Value `r(0) = π² / 2`. -/
@[simp] theorem besselFirstZero_zero : besselFirstZero 0 = π ^ 2 / 2 := by
  rw [besselFirstZero_def, besselHalfZero_zero]; ring

/-- Critical endpoint value `r(y_0) = 0`. -/
@[simp] theorem besselFirstZero_criticalY : besselFirstZero besselSubflowCriticalY = 0 := by
  rw [besselFirstZero_def, besselHalfZero_criticalY, mul_zero]

/-- Strict positivity `r(Y) > 0` for `Y ∈ [0, y_0)`. -/
theorem besselFirstZero_pos {Y : ℝ} (hY : Y ∈ Set.Ico 0 besselSubflowCriticalY) :
    0 < besselFirstZero Y :=
  mul_pos two_pos (besselHalfZero_pos hY)

/-- Action integral `I(Y) = ∫_Y^{T(Y)} a(v) √(T(Y) - v) dv`. -/
def besselActionI (Y : ℝ) : ℝ :=
  ∫ v in Y..besselStationaryT Y, besselSubflowDeriv v * √(besselStationaryT Y - v)

/-- Unfolding formula for `Real.besselActionI`. -/
lemma besselActionI_def (Y : ℝ) :
    besselActionI Y =
      ∫ v in Y..besselStationaryT Y, besselSubflowDeriv v * √(besselStationaryT Y - v) := by rfl

/-- Change-of-variables representation of `I(Y)` on `[0, y_0]`:
`I(Y) = 2 Δ(Y) √(Δ(Y)) ∫_0^1 s^2 a(T(Y) - Δ(Y) s^2) ds`. -/
theorem besselActionI_eq_mul_integral {Y : ℝ} (hY : Y ∈ Set.Icc 0 besselSubflowCriticalY) :
    besselActionI Y = 2 * besselHalfZero Y * √(besselHalfZero Y) *
      ∫ s in (0 : ℝ)..1, s ^ 2 *
        besselSubflowDeriv (besselStationaryT Y - besselHalfZero Y * s ^ 2) := by
  set T := besselStationaryT Y
  set Δ := besselHalfZero Y
  have hΔ : 0 ≤ Δ := by
    rcases hY.2.eq_or_lt with rfl | hlt
    · simp [Δ]
    · exact (besselHalfZero_pos ⟨hY.1, hlt⟩).le
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := 1)
    (f := fun s : ℝ ↦ T - Δ * s ^ 2)
    (f' := fun s : ℝ ↦ -(2 * Δ * s))
    (g := fun v : ℝ ↦ besselSubflowDeriv v * √(T - v))
    (fun s _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ Δ * t ^ 2) (2 * Δ * s) s := by
        simpa [mul_comm, mul_assoc, mul_left_comm] using ((hasDerivAt_id' s).pow 2).const_mul Δ
      exact ((hasDerivAt_const s T).sub h1).congr_deriv (by ring))
    (by continuity : Continuous fun s : ℝ ↦ -(2 * Δ * s)).continuousOn
    (contDiff_besselSubflowDeriv.continuous.mul
      (continuous_sqrt.comp (continuous_const.sub continuous_id)))
  have hf0 : T - Δ * (0 : ℝ) ^ 2 = T := by ring
  have hf1 : T - Δ * (1 : ℝ) ^ 2 = Y := by dsimp only [T, Δ]; rw [besselHalfZero_def]; ring
  rw [hf0, hf1, intervalIntegral.integral_symm Y T] at hsub
  have hrew : (∫ s in (0 : ℝ)..1, (fun v ↦ besselSubflowDeriv v * √(T - v)) (T - Δ * s ^ 2) *
      -(2 * Δ * s)) = -(2 * Δ * √Δ *
      ∫ s in (0 : ℝ)..1, s ^ 2 * besselSubflowDeriv (T - Δ * s ^ 2)) := by
    rw [← neg_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hsqrt : √(T - (T - Δ * s ^ 2)) = √Δ * s := by
      rw [show T - (T - Δ * s ^ 2) = Δ * s ^ 2 by ring,
        sqrt_mul hΔ, sqrt_sq hs.1]
    dsimp only; rw [hsqrt]; ring
  dsimp only [Function.comp_apply] at hsub
  rw [hrew, neg_inj] at hsub
  rw [besselActionI_def]
  exact hsub.symm

/-- Kernel identity `I(Y) = (2 / 3) Δ(Y) √(Δ(Y)) H_Y(r(Y))` for `Y ∈ [0, y_0]`. -/
theorem besselActionI_eq_mul_besselKernelH {Y : ℝ} (hY : Y ∈ Set.Icc 0 besselSubflowCriticalY) :
    besselActionI Y =
      2 / 3 * besselHalfZero Y * √(besselHalfZero Y) * besselKernelH Y (besselFirstZero Y) := by
  rw [besselActionI_eq_mul_integral hY, besselKernelH_def, besselFirstZero_def]
  have harg : (fun s : ℝ ↦ s ^ 2 * besselSubflowDeriv
      (besselStationaryT Y - besselHalfZero Y * s ^ 2)) =
      fun s ↦ s ^ 2 * besselSubflowDeriv (Y + 2 * besselHalfZero Y / 2 * (1 - s ^ 2)) := by
    ext s; congr 2; rw [besselHalfZero_def]; ring
  rw [harg]; ring

/-- Strict positivity `I(Y) > 0` for `Y ∈ [0, y_0)`. -/
theorem besselActionI_pos {Y : ℝ} (hY : Y ∈ Set.Ico 0 besselSubflowCriticalY) :
    0 < besselActionI Y := by
  have hYcc : Y ∈ Set.Icc 0 besselSubflowCriticalY := ⟨hY.1, hY.2.le⟩
  rw [besselActionI_eq_mul_integral hYcc]
  have hΔ : 0 < besselHalfZero Y := besselHalfZero_pos hY
  refine mul_pos (mul_pos (mul_pos two_pos hΔ) (sqrt_pos.mpr hΔ)) ?_
  set T := besselStationaryT Y
  set Δ := besselHalfZero Y
  have hT_Ioc := besselStationaryT_mem_Ioc hY
  set c := (T - besselSubflowCriticalY) / Δ
  have hc_lt : c < 1 := by
    rw [div_lt_one hΔ]
    dsimp only [T, Δ]
    rw [besselHalfZero_def]
    linarith [hY.2]
  have hQ0 : ∫ s in (0 : ℝ)..1, besselSubflowDeriv (T - Δ * s ^ 2) = 0 := by
    have heq : (fun s : ℝ ↦ besselSubflowDeriv (T - Δ * s ^ 2)) =
        fun s ↦ besselSubflowDeriv (T * (1 - s ^ 2) + Y * s ^ 2) := by
      ext s; congr 1; dsimp only [T, Δ]; rw [besselHalfZero_def]; ring
    rw [heq, ← besselStationaryQ_def]
    exact besselStationaryQ_besselStationaryT hYcc
  have hdiff : ∫ s in (0 : ℝ)..1, (s ^ 2 - c) * besselSubflowDeriv (T - Δ * s ^ 2) =
      ∫ s in (0 : ℝ)..1, s ^ 2 * besselSubflowDeriv (T - Δ * s ^ 2) := by
    have hsplit : (fun s : ℝ ↦ (s ^ 2 - c) * besselSubflowDeriv (T - Δ * s ^ 2)) =
        fun s ↦ s ^ 2 * besselSubflowDeriv (T - Δ * s ^ 2) -
          c * besselSubflowDeriv (T - Δ * s ^ 2) := by
      ext s; ring
    have hi1 : IntervalIntegrable
        (fun s : ℝ ↦ s ^ 2 * besselSubflowDeriv (T - Δ * s ^ 2)) volume 0 1 :=
      ((continuous_pow 2).mul
        (contDiff_besselSubflowDeriv.continuous.comp (by continuity))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun s : ℝ ↦ c * besselSubflowDeriv (T - Δ * s ^ 2)) volume 0 1 :=
      (continuous_const.mul
        (contDiff_besselSubflowDeriv.continuous.comp (by continuity))).intervalIntegrable _ _
    rw [hsplit, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, hQ0, mul_zero, sub_zero]
  rw [← hdiff]
  refine intervalIntegral.integral_pos zero_lt_one
    ((by continuity : Continuous fun s : ℝ ↦ s ^ 2 - c).mul
      (contDiff_besselSubflowDeriv.continuous.comp (by continuity))).continuousOn
    (fun s _ ↦ ?_) ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  · have harg_le : T - Δ * s ^ 2 ≤ π ^ 2 / 4 := by nlinarith [hT_Ioc.2, sq_nonneg s]
    have hΔc : Δ * c = T - besselSubflowCriticalY := mul_div_cancel₀ _ hΔ.ne'
    rcases le_or_gt c (s ^ 2) with hge | hlt
    · have hv_le : T - Δ * s ^ 2 ≤ besselSubflowCriticalY := by nlinarith
      have ha_nn : 0 ≤ besselSubflowDeriv (T - Δ * s ^ 2) := by
        rw [← besselSubflowDeriv_besselSubflowCriticalY]
        exact strictAntiOn_besselSubflowDeriv.antitoneOn harg_le
          besselSubflowCriticalY_lt_pi_sq_div_four.le hv_le
      exact mul_nonneg (sub_nonneg.mpr hge) ha_nn
    · have hv_gt : besselSubflowCriticalY < T - Δ * s ^ 2 := by nlinarith
      have ha_neg : besselSubflowDeriv (T - Δ * s ^ 2) ≤ 0 :=
        (besselSubflowDeriv_neg_of_mem_Ioc ⟨hv_gt, harg_le⟩).le
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le) ha_neg
  · have h1 : T - Δ * (1 : ℝ) ^ 2 = Y := by dsimp only [T, Δ]; rw [besselHalfZero_def]; ring
    rw [h1]
    exact mul_pos (by linarith [hc_lt]) (besselSubflowDeriv_pos_of_mem_Ico hY.1 hY.2)

private lemma eq_of_continuousOn_Icc_hasDerivAt_eq {f g : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (h0 : f a = g a) (hd : ∀ t ∈ Set.Ioo a b, ∃ d, HasDerivAt f d t ∧ HasDerivAt g d t) :
    ∀ t ∈ Set.Icc a b, f t = g t := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | hat
  · exact h0
  obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun u ↦ f u - g u) (fun _ ↦ 0) hat
    (hf.sub hg |>.mono (Set.Icc_subset_Icc_right ht.2))
    (fun u hu ↦ by
      obtain ⟨d, hdf, hdg⟩ := hd u ⟨hu.1, hu.2.trans_le ht.2⟩
      exact (hdf.sub hdg).congr_deriv (sub_self d))
  have hsub0 : f t - g t - (f a - g a) = 0 := by
    have hne : t - a ≠ 0 := sub_ne_zero.mpr hat.ne'
    exact (div_eq_zero_iff.mp hslope.symm).resolve_right hne
  linarith

private lemma hasDerivAt_besselKernelH_zero (z : ℝ) :
    HasDerivAt (besselKernelH 0) (deriv (besselKernelH 0) z) z :=
  ((contDiff_besselKernelH.comp
    (contDiff_const.prodMk contDiff_id)).differentiable (by simp) z).hasDerivAt

private lemma mul_sqrt_besselKernelH_zero {z : ℝ} (hz : 0 ≤ z) :
    z * √z * besselKernelH 0 z =
      3 / (2 * √2) * (sin (√(2 * z)) - √(2 * z) * cos (√(2 * z))) := by
  rcases hz.eq_or_lt with rfl | hzp
  · simp
  have hF_cont : ContinuousOn (fun t : ℝ ↦ t * √t * besselKernelH 0 t) (Set.Icc 0 z) :=
    ((continuous_id.mul continuous_sqrt).mul
      (contDiff_besselKernelH.continuous.comp (continuous_const.prodMk continuous_id))).continuousOn
  have hG_cont : ContinuousOn
      (fun t : ℝ ↦ 3 / (2 * √2) * (sin (√(2 * t)) - √(2 * t) * cos (√(2 * t)))) (Set.Icc 0 z) :=
    (continuous_const.mul ((continuous_sin.comp (continuous_sqrt.comp (by continuity))).sub
      ((continuous_sqrt.comp (by continuity)).mul
        (continuous_cos.comp (continuous_sqrt.comp (by continuity)))))).continuousOn
  refine eq_of_continuousOn_Icc_hasDerivAt_eq hF_cont hG_cont (by simp) (fun t ht ↦ ?_)
    z ⟨hzp.le, le_rfl⟩
  have ht0 : 0 < t := ht.1
  have hsqrt_t : HasDerivAt (fun u : ℝ ↦ √u) (1 / (2 * √t)) t := hasDerivAt_sqrt ht0.ne'
  have htsqrt : HasDerivAt (fun u : ℝ ↦ u * √u) (3 / 2 * √t) t := by
    refine ((hasDerivAt_id' t).mul hsqrt_t).congr_deriv ?_
    have hs : √t ≠ 0 := (sqrt_pos.mpr ht0).ne'
    have hsq : √t * √t = t := mul_self_sqrt ht0.le
    field_simp [hs]; nlinarith
  have hF : HasDerivAt (fun u : ℝ ↦ u * √u * besselKernelH 0 u)
      (3 / (2 * √2) * sin (√(2 * t))) t := by
    refine (htsqrt.mul (hasDerivAt_besselKernelH_zero t)).congr_deriv ?_
    have hKH := besselKernelK_eq_add_deriv_besselKernelH 0 t
    have hK0 := besselKernelK_zero_eq_sin_div_sqrt ht0
    have h2t : √(2 * t) = √2 * √t := sqrt_mul two_pos.le t
    have hs : √t ≠ 0 := (sqrt_pos.mpr ht0).ne'
    have hs2 : √2 ≠ 0 := (sqrt_pos.mpr two_pos).ne'
    rw [h2t] at hK0
    calc 3 / 2 * √t * besselKernelH 0 t + t * √t * deriv (besselKernelH 0) t
        = 3 / 2 * √t * (besselKernelH 0 t + 2 / 3 * t * deriv (besselKernelH 0) t) := by ring
      _ = 3 / 2 * √t * besselKernelK 0 t := by rw [← hKH]
      _ = 3 / 2 * √t * (sin (√2 * √t) / (√2 * √t)) := by rw [hK0]
      _ = 3 / (2 * √2) * sin (√(2 * t)) := by rw [h2t]; field_simp [hs, hs2]
  have h2t_pos : 0 < 2 * t := by positivity
  have hu : HasDerivAt (fun u : ℝ ↦ √(2 * u)) (1 / √(2 * t)) t := by
    have h1 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
    refine ((hasDerivAt_sqrt h2t_pos.ne').comp t h1).congr_deriv ?_
    have hs : √(2 * t) ≠ 0 := (sqrt_pos.mpr h2t_pos).ne'
    field_simp [hs]
  have hG : HasDerivAt
      (fun u : ℝ ↦ 3 / (2 * √2) * (sin (√(2 * u)) - √(2 * u) * cos (√(2 * u))))
      (3 / (2 * √2) * sin (√(2 * t))) t := by
    have hsin := (hasDerivAt_sin (√(2 * t))).comp t hu
    have hcos := (hasDerivAt_cos (√(2 * t))).comp t hu
    refine ((hsin.sub (hu.mul hcos)).const_mul (3 / (2 * √2))).congr_deriv ?_
    have hs : √(2 * t) ≠ 0 := (sqrt_pos.mpr h2t_pos).ne'
    dsimp only [Function.comp_apply]
    field_simp [hs]; ring
  exact ⟨3 / (2 * √2) * sin (√(2 * t)), hF, hG⟩

/-- Closed-form value `I(0) = π / 4`. -/
@[simp] theorem besselActionI_zero : besselActionI 0 = π / 4 := by
  rw [besselActionI_eq_mul_besselKernelH ⟨le_rfl, zero_lt_besselSubflowCriticalY.le⟩,
    besselHalfZero_zero, besselFirstZero_zero]
  have hH := mul_sqrt_besselKernelH_zero (z := π ^ 2 / 2) (by positivity)
  have hsqrt2 : √(2 * (π ^ 2 / 2)) = π := by
    rw [show 2 * (π ^ 2 / 2) = π ^ 2 by ring, sqrt_sq pi_pos.le]
  rw [hsqrt2, sin_pi, cos_pi] at hH
  have hsq2 : √(π ^ 2 / 2) = π / √2 := by
    rw [sqrt_div (sq_nonneg π), sqrt_sq pi_pos.le]
  have hsq4 : √(π ^ 2 / 4) = π / 2 := by
    rw [sqrt_div (sq_nonneg π), sqrt_sq pi_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num,
      sqrt_sq two_pos.le]
  rw [hsq2] at hH
  rw [hsq4]
  have hpi : π ≠ 0 := pi_pos.ne'
  have hs2 : √2 ≠ 0 := (sqrt_pos.mpr two_pos).ne'
  have hHval : besselKernelH 0 (π ^ 2 / 2) = 3 / π ^ 2 := by
    field_simp [hpi, hs2] at hH ⊢
    exact mul_left_cancel₀ hpi (by linarith)
  rw [hHval]; field_simp [hpi]

private lemma hasDerivAt_intervalIntegral_zero_one_real {F F' : ℝ → ℝ → ℝ} (x₀ : ℝ)
    (hFc : Continuous fun p : ℝ × ℝ ↦ F p.1 p.2)
    (hF'c : Continuous fun p : ℝ × ℝ ↦ F' p.1 p.2)
    (hd : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun w ↦ F w t) (F' x t) x) :
    HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..1, F x t) (∫ t in (0 : ℝ)..1, F' x₀ t) x₀ := by
  have hcomp : IsCompact (Metric.closedBall x₀ 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_closedBall x₀ 1).prod isCompact_Icc
  have hne : (Metric.closedBall x₀ 1 ×ˢ Set.Icc (0 : ℝ) 1).Nonempty :=
    ⟨(x₀, 0), Metric.mem_closedBall_self zero_le_one, left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨p, -, hmax⟩ := hcomp.exists_isMaxOn hne hF'c.norm.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ ↦ ‖F' p.1 p.2‖)
    (Metric.ball_mem_nhds x₀ zero_lt_one)
    (Eventually.of_forall fun x ↦
      (hFc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hFc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    (hF'c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun t ht x hx ↦ ?_) intervalIntegrable_const
    (ae_of_all _ fun t ht x _ ↦
      hd x t (by simpa [Set.uIcc_of_le zero_le_one] using Set.uIoc_subset_uIcc ht))).2
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [Set.uIcc_of_le zero_le_one] using Set.uIoc_subset_uIcc ht
  exact hmax (a := (x, t)) ⟨Metric.ball_subset_closedBall hx, ht'⟩

/-- Auxiliary integral `J(Y) = ∫_0^1 X(T(Y) - Δ(Y) s^2) ds`. -/
def besselIntegralJ (Y : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, besselSubflowX (besselStationaryT Y - besselHalfZero Y * s ^ 2)

/-- Unfolding formula for `Real.besselIntegralJ`. -/
lemma besselIntegralJ_def (Y : ℝ) :
    besselIntegralJ Y =
      ∫ s in (0 : ℝ)..1, besselSubflowX (besselStationaryT Y - besselHalfZero Y * s ^ 2) := by rfl

/-- Closed-form value `J(0) = 1 / 2`. -/
@[simp] theorem besselIntegralJ_zero : besselIntegralJ 0 = 1 / 2 := by
  set φ : ℝ → ℝ := fun z ↦ ∫ s in (0 : ℝ)..1, besselSubflowX (z / 2 * (1 - s ^ 2))
  set ψ : ℝ → ℝ := fun z ↦ if z = 0 then 0 else (sin (√(2 * z)) / √(2 * z) - cos (√(2 * z))) / 2
  have hJ : besselIntegralJ 0 = φ (π ^ 2 / 2) := by
    rw [besselIntegralJ_def, besselStationaryT_zero, besselHalfZero_zero]
    congr 1; ext s; congr 1; ring
  have hφ_deriv : ∀ z : ℝ, HasDerivAt φ ((besselKernelK 0 z - besselKernelH 0 z / 3) / 2) z := by
    intro z
    have h1 := hasDerivAt_intervalIntegral_zero_one_real (F := fun w s ↦ besselSubflowX
        (w / 2 * (1 - s ^ 2)))
      (F' := fun w s ↦ ((1 - s ^ 2) / 2) * besselSubflowDeriv (w / 2 * (1 - s ^ 2))) z
      (contDiff_besselSubflowX.continuous.comp (by continuity))
      ((by continuity : Continuous fun p : ℝ × ℝ ↦ (1 - p.2 ^ 2) / 2).mul
        (contDiff_besselSubflowDeriv.continuous.comp
          (by continuity : Continuous fun p : ℝ × ℝ ↦ p.1 / 2 * (1 - p.2 ^ 2))))
      (fun w s _ ↦ by
        have hlin : HasDerivAt (fun u : ℝ ↦ u / 2 * (1 - s ^ 2)) ((1 - s ^ 2) / 2) w :=
          (((hasDerivAt_id' w).div_const 2).mul_const (1 - s ^ 2)).congr_deriv (by ring)
        exact ((hasDerivAt_besselSubflowX _).comp w hlin).congr_deriv (mul_comm _ _))
    refine h1.congr_deriv ?_
    have hsplit : (fun s : ℝ ↦ ((1 - s ^ 2) / 2) * besselSubflowDeriv (z / 2 * (1 - s ^ 2))) =
        fun s ↦ (1 / 2) * besselSubflowDeriv (0 + z / 2 * (1 - s ^ 2)) -
          (1 / 2) * (s ^ 2 * besselSubflowDeriv (0 + z / 2 * (1 - s ^ 2))) := by
      ext s; simp only [zero_add]; ring
    have hi1 : IntervalIntegrable
        (fun s : ℝ ↦ (1 / 2) * besselSubflowDeriv (0 + z / 2 * (1 - s ^ 2))) volume 0 1 :=
      (continuous_const.mul
        (contDiff_besselSubflowDeriv.continuous.comp (by continuity))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun s : ℝ ↦ (1 / 2) * (s ^ 2 * besselSubflowDeriv (0 + z / 2 * (1 - s ^ 2))))
        volume 0 1 :=
      (continuous_const.mul ((continuous_pow 2).mul
        (contDiff_besselSubflowDeriv.continuous.comp (by continuity)))).intervalIntegrable _ _
    rw [hsplit, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← besselKernelK_def, besselKernelH_def]
    ring
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 (π ^ 2 / 2)) := by
    have hψ_eq : Set.EqOn ψ
        (fun z ↦ (besselKernelK 0 z - cos (√(2 * z))) / 2) (Set.Icc 0 (π ^ 2 / 2)) := by
      intro z hz
      dsimp only [ψ]
      rcases hz.1.eq_or_lt with rfl | hzp
      · simp
      · simp [hzp.ne', besselKernelK_zero_eq_sin_div_sqrt hzp]
    refine ContinuousOn.congr ?_ hψ_eq
    exact (((contDiff_besselKernelK.continuous.comp (continuous_const.prodMk continuous_id)).sub
      (continuous_cos.comp (continuous_sqrt.comp (by continuity)))).div_const 2).continuousOn
  have hφ_cont : ContinuousOn φ (Set.Icc 0 (π ^ 2 / 2)) :=
    (continuous_iff_continuousAt.mpr fun z ↦ (hφ_deriv z).continuousAt).continuousOn
  have hφ0 : φ 0 = ψ 0 := by simp [φ, ψ]
  have heq := eq_of_continuousOn_Icc_hasDerivAt_eq
    hφ_cont hψ_cont hφ0 (fun t ht ↦ ?_) (π ^ 2 / 2) ⟨by positivity, le_rfl⟩
  · rw [hJ, heq]
    have hpi2 : π ^ 2 / 2 ≠ 0 := by positivity
    dsimp only [ψ]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpi2,
      show 2 * (π ^ 2 / 2) = π ^ 2 by ring, sqrt_sq pi_pos.le, sin_pi, cos_pi]
    ring
  · have ht0 : 0 < t := ht.1
    have h2t_pos : 0 < 2 * t := by positivity
    have hs2t : √(2 * t) ≠ 0 := (sqrt_pos.mpr h2t_pos).ne'
    have hu : HasDerivAt (fun u : ℝ ↦ √(2 * u)) (1 / √(2 * t)) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 t := by
        simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
      refine ((hasDerivAt_sqrt h2t_pos.ne').comp t h1).congr_deriv ?_
      field_simp [hs2t]
    have hψ_at : HasDerivAt ψ ((besselKernelK 0 t - besselKernelH 0 t / 3) / 2) t := by
      have hsin := (hasDerivAt_sin (√(2 * t))).comp t hu
      have hcos := (hasDerivAt_cos (√(2 * t))).comp t hu
      have hraw : HasDerivAt
          (fun u : ℝ ↦ (sin (√(2 * u)) / √(2 * u) - cos (√(2 * u))) / 2)
          ((besselKernelK 0 t - besselKernelH 0 t / 3) / 2) t := by
        refine (((hsin.div hu hs2t).sub hcos).div_const 2).congr_deriv ?_
        have hK0 := besselKernelK_zero_eq_sin_div_sqrt ht0
        have hH0 := mul_sqrt_besselKernelH_zero ht0.le
        have h2t_sqrt : √(2 * t) = √2 * √t := sqrt_mul two_pos.le t
        have hsq : √(2 * t) * √(2 * t) = 2 * t := mul_self_sqrt h2t_pos.le
        have hst : √t ≠ 0 := (sqrt_pos.mpr ht0).ne'
        have hs2 : √2 ≠ 0 := (sqrt_pos.mpr two_pos).ne'
        have hH3 : besselKernelH 0 t / 3 =
            (sin (√(2 * t)) - √(2 * t) * cos (√(2 * t))) / (√(2 * t) ^ 3) := by
          have hpow : √(2 * t) ^ 3 = 2 * √2 * (t * √t) := by
            rw [pow_succ, sq, hsq, h2t_sqrt]; ring
          rw [hpow]
          field_simp [ht0.ne', hst, hs2] at hH0 ⊢
          linarith
        dsimp only [Function.comp_apply]
        rw [hK0, hH3]
        field_simp [hs2t]
        ring
      exact hraw.congr_of_eventuallyEq
        (Eventually.mono (Ioi_mem_nhds ht0) fun u hu' ↦ by
          dsimp only [ψ]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hu'))
    exact ⟨(besselKernelK 0 t - besselKernelH 0 t / 3) / 2, hφ_deriv t, hψ_at⟩

/-- Cusp density `λ(Y) = 2 X(Y) √(Δ(Y)) / I(Y)`. -/
def besselCuspDensity (Y : ℝ) : ℝ :=
  2 * besselSubflowX Y * √(besselHalfZero Y) / besselActionI Y

/-- Unfolding formula for `Real.besselCuspDensity`. -/
lemma besselCuspDensity_def (Y : ℝ) :
    besselCuspDensity Y = 2 * besselSubflowX Y * √(besselHalfZero Y) / besselActionI Y := by rfl

/-- Origin value `λ(0) = 0`. -/
@[simp] theorem besselCuspDensity_zero : besselCuspDensity 0 = 0 := by
  simp [besselCuspDensity_def]

/-- Strict positivity `λ(Y) > 0` for `Y ∈ (0, y_0)`. -/
theorem besselCuspDensity_pos {Y : ℝ} (hY : Y ∈ Set.Ioo 0 besselSubflowCriticalY) :
    0 < besselCuspDensity Y := by
  rw [besselCuspDensity_def]
  have hX : 0 < besselSubflowX Y :=
    besselSubflowX_pos_of_mem_Ioc ⟨hY.1, hY.2.le.trans besselSubflowCriticalY_lt_pi_sq_div_four.le⟩
  have hΔ : 0 < besselHalfZero Y := besselHalfZero_pos ⟨hY.1.le, hY.2⟩
  have hI : 0 < besselActionI Y := besselActionI_pos ⟨hY.1.le, hY.2⟩
  positivity

/-- Nonnegativity `λ(Y) ≥ 0` for `Y ∈ [0, y_0)`. -/
theorem besselCuspDensity_nonneg {Y : ℝ} (hY : Y ∈ Set.Ico 0 besselSubflowCriticalY) :
    0 ≤ besselCuspDensity Y := by
  rcases hY.1.eq_or_lt with rfl | hpos
  · simp
  · exact (besselCuspDensity_pos ⟨hpos, hY.2⟩).le

/-- Density ratio `β(Y) = X(Y) / J(Y)`. -/
def besselDensityBeta (Y : ℝ) : ℝ := besselSubflowX Y / besselIntegralJ Y

/-- Unfolding formula for `Real.besselDensityBeta`. -/
lemma besselDensityBeta_def (Y : ℝ) :
    besselDensityBeta Y = besselSubflowX Y / besselIntegralJ Y := by rfl

/-- Origin value `β(0) = 0`. -/
@[simp] theorem besselDensityBeta_zero : besselDensityBeta 0 = 0 := by
  simp [besselDensityBeta_def]

/-- Rescaled parameter `Ψ(x) = λ(Y(x)) / 2`. -/
def besselPsiScale (x : ℝ) : ℝ := besselCuspDensity (besselSubflowY x) / 2

/-- Unfolding formula for `Real.besselPsiScale`. -/
lemma besselPsiScale_def (x : ℝ) :
    besselPsiScale x = besselCuspDensity (besselSubflowY x) / 2 := by rfl

/-- Origin value `Ψ(0) = 0`. -/
@[simp] theorem besselPsiScale_zero : besselPsiScale 0 = 0 := by
  simp [besselPsiScale_def]

/-! ### Rescaled kernels, scalar invariants, prefactor `ϖ`, and boundary factor -/

/-- Rescaled kernel `K̃_Y(w) = K_Y(r(Y) w) / a(Y)` for `Y ≠ y_0`, and `1 - w` at `Y = y_0`. -/
def besselRescaledK (Y w : ℝ) : ℝ :=
  if Y = besselSubflowCriticalY then 1 - w
  else besselKernelK Y (besselFirstZero Y * w) / besselSubflowDeriv Y

/-- Unfolding formula for `Real.besselRescaledK`. -/
lemma besselRescaledK_def (Y w : ℝ) :
    besselRescaledK Y w =
      if Y = besselSubflowCriticalY then 1 - w
      else besselKernelK Y (besselFirstZero Y * w) / besselSubflowDeriv Y := by rfl

/-- Critical endpoint value `K̃_{y_0}(w) = 1 - w`. -/
@[simp] theorem besselRescaledK_criticalY (w : ℝ) :
    besselRescaledK besselSubflowCriticalY w = 1 - w := by
  simp [besselRescaledK_def]

/-- Normalization `K̃_Y(0) = 1` for `Y ∈ [0, y_0]`. -/
theorem besselRescaledK_zero {Y : ℝ} (hY : Y ∈ Set.Icc 0 besselSubflowCriticalY) :
    besselRescaledK Y 0 = 1 := by
  rw [besselRescaledK_def]
  split_ifs with hcrit
  · ring
  · have hlt : Y < besselSubflowCriticalY := lt_of_le_of_ne hY.2 hcrit
    have ha : besselSubflowDeriv Y ≠ 0 := (besselSubflowDeriv_pos_of_mem_Ico hY.1 hlt).ne'
    simp [ha]

/-- Vanishing `K̃_Y(1) = 0` for `Y ∈ [0, y_0]`. -/
theorem besselRescaledK_one {Y : ℝ} (hY : Y ∈ Set.Icc 0 besselSubflowCriticalY) :
    besselRescaledK Y 1 = 0 := by
  rw [besselRescaledK_def]
  split_ifs with hcrit
  · ring
  · rw [mul_one, besselFirstZero_def, besselHalfZero_def,
      besselKernelK_two_mul_delta hY, zero_div]

/-- Rescaled auxiliary kernel `H̃_Y(w) = H_Y(r(Y) w) / a(Y)` for `Y ≠ y_0`,
and `1 - 3 w / 5` at `Y = y_0`. -/
def besselRescaledH (Y w : ℝ) : ℝ :=
  if Y = besselSubflowCriticalY then 1 - 3 * w / 5
  else besselKernelH Y (besselFirstZero Y * w) / besselSubflowDeriv Y

/-- Unfolding formula for `Real.besselRescaledH`. -/
lemma besselRescaledH_def (Y w : ℝ) :
    besselRescaledH Y w =
      if Y = besselSubflowCriticalY then 1 - 3 * w / 5
      else besselKernelH Y (besselFirstZero Y * w) / besselSubflowDeriv Y := by rfl

/-- Critical endpoint value `H̃_{y_0}(w) = 1 - 3 w / 5`. -/
@[simp] theorem besselRescaledH_criticalY (w : ℝ) :
    besselRescaledH besselSubflowCriticalY w = 1 - 3 * w / 5 := by
  simp [besselRescaledH_def]

/-- Normalization `H̃_Y(0) = 1` for `Y ∈ [0, y_0]`. -/
theorem besselRescaledH_zero {Y : ℝ} (hY : Y ∈ Set.Icc 0 besselSubflowCriticalY) :
    besselRescaledH Y 0 = 1 := by
  rw [besselRescaledH_def]
  split_ifs with hcrit
  · ring
  · have hlt : Y < besselSubflowCriticalY := lt_of_le_of_ne hY.2 hcrit
    have ha : besselSubflowDeriv Y ≠ 0 := (besselSubflowDeriv_pos_of_mem_Ico hY.1 hlt).ne'
    simp [ha]

/-- Kernel scalar invariant `A_Y = H̃_Y(1) / 3`. -/
def besselKernelScalarA (Y : ℝ) : ℝ := besselRescaledH Y 1 / 3

/-- Unfolding formula for `Real.besselKernelScalarA`. -/
lemma besselKernelScalarA_def (Y : ℝ) : besselKernelScalarA Y = besselRescaledH Y 1 / 3 := by rfl

/-- Inverse-slope kernel invariant `θ_Y = -(K̃_Y'(1))⁻¹`. -/
def besselKernelTheta (Y : ℝ) : ℝ := -(deriv (besselRescaledK Y) 1)⁻¹

/-- Unfolding formula for `Real.besselKernelTheta`. -/
lemma besselKernelTheta_def (Y : ℝ) :
    besselKernelTheta Y = -(deriv (besselRescaledK Y) 1)⁻¹ := by rfl

/-- Prefactor
`ϖ(Y) = √((I(Y) / (Δ(Y) √(Δ(Y)))) * (∫_0^1 (1 - s^2) J̃_1(4 (T(Y) - Δ(Y) s^2)) ds)⁻¹)`. -/
def besselPrefactorVarpi (Y : ℝ) : ℝ :=
  √(besselActionI Y / (besselHalfZero Y * √(besselHalfZero Y)) *
    (∫ s in (0 : ℝ)..1, (1 - s ^ 2) *
      besselJReduced 1 (4 * (besselStationaryT Y - besselHalfZero Y * s ^ 2)))⁻¹)

/-- Unfolding formula for `Real.besselPrefactorVarpi`. -/
lemma besselPrefactorVarpi_def (Y : ℝ) :
    besselPrefactorVarpi Y =
      √(besselActionI Y / (besselHalfZero Y * √(besselHalfZero Y)) *
        (∫ s in (0 : ℝ)..1, (1 - s ^ 2) *
          besselJReduced 1 (4 * (besselStationaryT Y - besselHalfZero Y * s ^ 2)))⁻¹) := by rfl

/-- Nonnegativity `ϖ(Y) ≥ 0` for all `Y`. -/
theorem besselPrefactorVarpi_nonneg (Y : ℝ) : 0 ≤ besselPrefactorVarpi Y :=
  sqrt_nonneg _

/-- Normalization `ϖ(0) = 1`. -/
@[simp] theorem besselPrefactorVarpi_zero : besselPrefactorVarpi 0 = 1 := by
  rw [besselPrefactorVarpi_def, besselActionI_zero, besselStationaryT_zero, besselHalfZero_zero]
  have hdz : HasDerivAt (besselKernelK 0)
      (∫ s in (0 : ℝ)..1, ((1 - s ^ 2) / 2) *
        deriv besselSubflowDeriv (0 + (π ^ 2 / 2) / 2 * (1 - s ^ 2))) (π ^ 2 / 2) := by
    have hdc : Continuous (deriv besselSubflowDeriv) := by
      rw [funext deriv_besselSubflowDeriv]
      exact ((contDiff_besselJReduced 1).continuous.comp (by continuity)).neg
    have h1 := hasDerivAt_intervalIntegral_zero_one_real
      (F := fun w s ↦ besselSubflowDeriv (0 + w / 2 * (1 - s ^ 2)))
      (F' := fun w s ↦ ((1 - s ^ 2) / 2) * deriv besselSubflowDeriv (0 + w / 2 * (1 - s ^ 2)))
      (π ^ 2 / 2)
      (contDiff_besselSubflowDeriv.continuous.comp (by continuity))
      ((by continuity : Continuous fun p : ℝ × ℝ ↦ (1 - p.2 ^ 2) / 2).mul
        (hdc.comp (by continuity : Continuous fun p : ℝ × ℝ ↦ 0 + p.1 / 2 * (1 - p.2 ^ 2))))
      (fun w s _ ↦ by
        have hlin : HasDerivAt (fun u : ℝ ↦ 0 + u / 2 * (1 - s ^ 2)) ((1 - s ^ 2) / 2) w :=
          ((((hasDerivAt_id' w).div_const 2).mul_const (1 - s ^ 2)).const_add 0).congr_deriv
            (by ring)
        exact ((analyticAt_besselSubflowDeriv _).differentiableAt.hasDerivAt.comp w
          hlin).congr_deriv (mul_comm _ _))
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ (besselKernelK_def 0 w).symm)
  have hdz_sin : HasDerivAt (besselKernelK 0) (-(1 / π ^ 2)) (π ^ 2 / 2) := by
    have hz0 : (0 : ℝ) < π ^ 2 / 2 := by positivity
    have h2z_pos : (0 : ℝ) < 2 * (π ^ 2 / 2) := by positivity
    have hsqrt2z : √(2 * (π ^ 2 / 2)) = π := by
      rw [show 2 * (π ^ 2 / 2) = π ^ 2 by ring, sqrt_sq pi_pos.le]
    have hu : HasDerivAt (fun u : ℝ ↦ √(2 * u)) (1 / π) (π ^ 2 / 2) := by
      have h1 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 (π ^ 2 / 2) := by
        simpa using (hasDerivAt_id' (π ^ 2 / 2)).const_mul (2 : ℝ)
      refine ((hasDerivAt_sqrt h2z_pos.ne').comp (π ^ 2 / 2) h1).congr_deriv ?_
      rw [hsqrt2z]; field_simp [pi_pos.ne']
    have hsin : HasDerivAt (fun u : ℝ ↦ sin (√(2 * u)) / √(2 * u)) (-(1 / π ^ 2)) (π ^ 2 / 2) := by
      have hd := ((hasDerivAt_sin (√(2 * (π ^ 2 / 2)))).comp (π ^ 2 / 2) hu).div hu
        (by rw [hsqrt2z]; exact pi_pos.ne')
      refine hd.congr_deriv ?_
      dsimp only [Function.comp_apply]
      rw [hsqrt2z, sin_pi, cos_pi]
      field_simp [pi_pos.ne']; ring
    exact hsin.congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds hz0) fun u hu' ↦ besselKernelK_zero_eq_sin_div_sqrt hu')
  have heq_deriv := hdz.unique hdz_sin
  have hint : ∫ s in (0 : ℝ)..1, (1 - s ^ 2) *
      besselJReduced 1 (4 * (π ^ 2 / 4 - π ^ 2 / 4 * s ^ 2)) = 2 / π ^ 2 := by
    have hrew : (fun s : ℝ ↦ ((1 - s ^ 2) / 2) *
        deriv besselSubflowDeriv (0 + (π ^ 2 / 2) / 2 * (1 - s ^ 2))) =
        fun s ↦ (-(1 / 2)) * ((1 - s ^ 2) *
          besselJReduced 1 (4 * (π ^ 2 / 4 - π ^ 2 / 4 * s ^ 2))) := by
      ext s
      rw [deriv_besselSubflowDeriv, show (0 : ℝ) + (π ^ 2 / 2) / 2 * (1 - s ^ 2) =
        π ^ 2 / 4 - π ^ 2 / 4 * s ^ 2 by ring]
      ring
    rw [hrew, intervalIntegral.integral_const_mul] at heq_deriv
    linear_combination -2 * heq_deriv
  have hsq4 : √(π ^ 2 / 4) = π / 2 := by
    rw [sqrt_div (sq_nonneg π), sqrt_sq pi_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num,
      sqrt_sq two_pos.le]
  rw [hint, hsq4]
  have hpi : π ≠ 0 := pi_pos.ne'
  have hrad : π / 4 / (π ^ 2 / 4 * (π / 2)) * (2 / π ^ 2)⁻¹ = 1 := by field_simp [hpi]
  rw [hrad]
  exact sqrt_one

/-- Boundary factor `b_Y(L) = ∫_0^1 I_0((L / π) √(T(Y) - Δ(Y) s^2)) ds`. -/
def besselBoundaryFactor (Y L : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, besselI 0 (L / π * √(besselStationaryT Y - besselHalfZero Y * s ^ 2))

/-- Unfolding formula for `Real.besselBoundaryFactor`. -/
lemma besselBoundaryFactor_def (Y L : ℝ) :
    besselBoundaryFactor Y L =
      ∫ s in (0 : ℝ)..1, besselI 0 (L / π * √(besselStationaryT Y - besselHalfZero Y * s ^ 2)) := by
  rfl

/-- Value at `L = 0`: `b_Y(0) = 1`. -/
@[simp] theorem besselBoundaryFactor_zero_L (Y : ℝ) : besselBoundaryFactor Y 0 = 1 := by
  simp [besselBoundaryFactor_def, besselI_zero]

/-- Value at the critical endpoint `Y = y_0`: `b_{y_0}(L) = I_0(j_{0, 1} L / (2 π))`. -/
theorem besselBoundaryFactor_criticalY (L : ℝ) :
    besselBoundaryFactor besselSubflowCriticalY L = besselI 0 (besselJZero 1 * L / (2 * π)) := by
  rw [besselBoundaryFactor_def, besselStationaryT_criticalY, besselHalfZero_criticalY]
  have hsqrt : √besselSubflowCriticalY = besselJZero 1 / 2 := by
    rw [besselSubflowCriticalY_def, sqrt_div (sq_nonneg _),
      sqrt_sq (besselJZero_pos (k := 1) le_rfl).le, show (4 : ℝ) = 2 ^ 2 by norm_num,
      sqrt_sq two_pos.le]
  simp_rw [zero_mul, sub_zero, hsqrt,
    show L / π * (besselJZero 1 / 2) = besselJZero 1 * L / (2 * π) by ring]
  simp

end Real

end
