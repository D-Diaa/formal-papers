/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.ComparisonFunction
public import Mathlib.Basic.ENNReal.Operations
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Cotangent

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Curvature Trigonometric Comparison, Riccati Estimates, and Second-Order ODE Comparison

This module develops scalar comparison tools for the constant-curvature model functions
`TauCeti.curvatureSine κ`, `TauCeti.curvatureCosine κ`, and `TauCeti.curvatureCotangent κ`:

- **First conjugate / focal time `Riemannian.curvatureFirstZero`**: the extended nonnegative
  quantity `π / √κ` for `κ > 0` and `⊤` for `κ ≤ 0`, together with its order characterization
  and antitonicity in `κ`.
- **Trigonometric addition, subtraction, and double-angle identities**: exact addition, subtraction,
  double-angle, and scaling laws for `TauCeti.curvatureSine` across all curvatures `κ : ℝ`,
  plus the blowdown limit `curvatureCotangent κ t → -∞` as `t → (π / √κ)⁻` for `κ > 0`.
- **Strict monotonicity in `κ`**: via the Wronskian of `curvatureSine κ₁` and `curvatureSine κ₂`,
  both `curvatureSine · t` and `curvatureCotangent · t` are strictly antitone in `κ` up to the
  first zero of the larger curvature parameter.
- **Riccati comparison estimates**: backward comparison for `ρ' + ρ²`, upper comparison
  against `curvatureCotangent κ` on `(0, b)` (simultaneously forcing
  `ENNReal.ofReal b ≤ curvatureFirstZero κ`), and lower comparison against `curvatureCotangent κ`
  under `ρ(t) → +∞` as `t → 0⁺`.
- **Second-order linear comparison ODE**: comparison for `f'' + κ f ≤ g'' + κ g` on `[0, r]`
  up to `ENNReal.ofReal r ≤ curvatureFirstZero κ`, together with `deriv` and `ContDiff` forms.
- **Radial curvature ratio bounds**: `Riemannian.radialCurvatureRatioMax` and
  `Riemannian.radialCurvatureRatioMin` packaging `max 1 (s_κ(r) / r)` and `min 1 (s_κ(r) / r)`.

## Main declarations

* `Riemannian.curvatureFirstZero`, `Riemannian.curvatureFirstZero_def`,
  `Riemannian.curvatureFirstZero_of_pos`, `Riemannian.curvatureFirstZero_of_nonpos`,
  `Riemannian.curvatureFirstZero_pos`, `Riemannian.ofReal_lt_curvatureFirstZero_iff`,
  `Riemannian.ofReal_le_curvatureFirstZero_iff`, `Riemannian.curvatureFirstZero_anti`
* `Riemannian.curvatureSine_mul_curvatureCosine`, `Riemannian.curvatureSine_two_mul_div_two`,
  `Riemannian.curvatureSine_sub`, `Riemannian.curvatureSine_add`,
  `Riemannian.tendsto_curvatureCotangent_nhdsLT_firstZero`
* `Riemannian.curvatureSine_strictAnti_kappa`, `Riemannian.curvatureSine_antitone_kappa`,
  `Riemannian.curvatureCotangent_strictAnti_kappa`, `Riemannian.curvatureCotangent_antitone_kappa`
* `Riemannian.riccati_le_of_deriv_add_sq_le`, `Riemannian.le_curvatureCotangent_of_riccati_le`,
  `Riemannian.curvatureCotangent_le_of_riccati_ge`
* `Riemannian.le_of_second_deriv_add_mul_le`, `Riemannian.le_of_second_deriv_add_mul_le_of_deriv`,
  `Riemannian.le_of_second_deriv_add_mul_le_of_contDiff`
* `Riemannian.radialCurvatureRatioMax`, `Riemannian.radialCurvatureRatioMax_def`,
  `Riemannian.radialCurvatureRatioMin`, `Riemannian.radialCurvatureRatioMin_def`
-/

public noncomputable section

namespace Riemannian

open Filter Real Set TauCeti
open scoped ContDiff ENNReal Topology

/-! ### 1. First positive zero `curvatureFirstZero` -/

section FirstZero

/-- The first positive zero of `TauCeti.curvatureSine κ` in `ℝ≥0∞`: `ENNReal.ofReal (π / √κ)`
for `0 < κ`, and `⊤` for `κ ≤ 0`. -/
def curvatureFirstZero (κ : ℝ) : ℝ≥0∞ :=
  if 0 < κ then ENNReal.ofReal (Real.pi / Real.sqrt κ) else ⊤

/-- Unfolding identity for `curvatureFirstZero`. -/
theorem curvatureFirstZero_def (κ : ℝ) :
    curvatureFirstZero κ = if 0 < κ then ENNReal.ofReal (Real.pi / Real.sqrt κ) else ⊤ := by
  unfold curvatureFirstZero
  rfl

/-- Evaluation of `curvatureFirstZero κ` for positive curvature `0 < κ`. -/
@[simp]
theorem curvatureFirstZero_of_pos {κ : ℝ} (hκ : 0 < κ) :
    curvatureFirstZero κ = ENNReal.ofReal (Real.pi / Real.sqrt κ) := by
  rw [curvatureFirstZero_def, ite_eq_left_iff.mpr fun h ↦ absurd hκ h]

/-- Evaluation of `curvatureFirstZero κ` for nonpositive curvature `κ ≤ 0`. -/
@[simp]
theorem curvatureFirstZero_of_nonpos {κ : ℝ} (hκ : κ ≤ 0) : curvatureFirstZero κ = ⊤ := by
  rw [curvatureFirstZero_def, ite_eq_right_iff.mpr fun h ↦ absurd h hκ.not_gt]

/-- `curvatureFirstZero κ` is strictly positive for every `κ : ℝ`. -/
theorem curvatureFirstZero_pos (κ : ℝ) : 0 < curvatureFirstZero κ := by
  rcases le_or_gt κ 0 with hκ | hκ
  · simp [hκ]
  · rw [curvatureFirstZero_of_pos hκ, ENNReal.ofReal_pos]
    exact div_pos Real.pi_pos (Real.sqrt_pos.mpr hκ)

/-- Strict threshold characterization for `ENNReal.ofReal t < curvatureFirstZero κ`. -/
theorem ofReal_lt_curvatureFirstZero_iff {κ t : ℝ} :
    ENNReal.ofReal t < curvatureFirstZero κ ↔ (0 < κ → t < Real.pi / Real.sqrt κ) := by
  rcases le_or_gt κ 0 with hκ | hκ
  · simp [hκ, hκ.not_gt, ENNReal.ofReal_lt_top]
  · rw [curvatureFirstZero_of_pos hκ]
    have hpos : 0 < Real.pi / Real.sqrt κ := div_pos Real.pi_pos (Real.sqrt_pos.mpr hκ)
    simpa [hκ] using ENNReal.ofReal_lt_ofReal_iff hpos

/-- Weak threshold characterization for `ENNReal.ofReal t ≤ curvatureFirstZero κ` when `0 ≤ t`. -/
theorem ofReal_le_curvatureFirstZero_iff {κ t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal t ≤ curvatureFirstZero κ ↔ (0 < κ → t ≤ Real.pi / Real.sqrt κ) := by
  rcases le_or_gt κ 0 with hκ | hκ
  · simp [hκ, hκ.not_gt]
  · rw [curvatureFirstZero_of_pos hκ]
    have hpos : 0 < Real.pi / Real.sqrt κ := div_pos Real.pi_pos (Real.sqrt_pos.mpr hκ)
    refine ⟨fun h _ ↦ ?_, fun h ↦ ENNReal.ofReal_le_ofReal (h hκ)⟩
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rwa [ENNReal.toReal_ofReal ht, ENNReal.toReal_ofReal hpos.le] at h'

/-- `curvatureFirstZero` is antitone in the curvature parameter `κ`. -/
theorem curvatureFirstZero_anti {κ₁ κ₂ : ℝ} (h : κ₁ ≤ κ₂) :
    curvatureFirstZero κ₂ ≤ curvatureFirstZero κ₁ := by
  rcases le_or_gt κ₁ 0 with hκ₁ | hκ₁
  · simp [hκ₁]
  · have hκ₂ : 0 < κ₂ := hκ₁.trans_le h
    rw [curvatureFirstZero_of_pos hκ₁, curvatureFirstZero_of_pos hκ₂]
    exact ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_left Real.pi_pos.le (Real.sqrt_pos.mpr hκ₁) (Real.sqrt_le_sqrt h))

end FirstZero

/-! ### 2. Exact trigonometric identities and boundary limit -/

section TrigIdentities

/-- Double-angle identity `s_κ(t) c_κ(t) = s_κ(2t) / 2`. -/
theorem curvatureSine_mul_curvatureCosine (κ t : ℝ) :
    curvatureSine κ t * curvatureCosine κ t = curvatureSine κ (2 * t) / 2 := by
  rcases lt_trichotomy 0 κ with hκ | rfl | hκ
  · rw [curvatureSine_of_pos hκ, curvatureCosine_of_pos hκ, curvatureSine_of_pos hκ]
    have hmul : Real.sqrt κ * (2 * t) = 2 * (Real.sqrt κ * t) := by ring
    rw [hmul, Real.sin_two_mul]
    ring
  · simp only [curvatureSine_zero_left, curvatureCosine_zero_left]
    ring
  · rw [curvatureSine_of_neg hκ, curvatureCosine_of_neg hκ, curvatureSine_of_neg hκ]
    have hmul : Real.sqrt (-κ) * (2 * t) = 2 * (Real.sqrt (-κ) * t) := by ring
    rw [hmul, Real.sinh_two_mul]
    ring

/-- Rescaling identity `s_κ(2t) / 2 = s_{4κ}(t)`. -/
theorem curvatureSine_two_mul_div_two (κ t : ℝ) :
    curvatureSine κ (2 * t) / 2 = curvatureSine (4 * κ) t := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rcases lt_trichotomy 0 κ with hκ | rfl | hκ
  · have h4 : 0 < 4 * κ := by positivity
    rw [curvatureSine_of_pos hκ, curvatureSine_of_pos h4]
    have hsq : Real.sqrt (4 * κ) = 2 * Real.sqrt κ := by
      rw [Real.sqrt_mul (by norm_num), hsqrt4]
    rw [hsq]
    have harg : Real.sqrt κ * (2 * t) = 2 * Real.sqrt κ * t := by ring
    rw [harg, div_div, mul_comm (Real.sqrt κ) 2]
  · simp only [mul_zero, curvatureSine_zero_left]
    ring
  · have h4 : 4 * κ < 0 := by linarith
    rw [curvatureSine_of_neg hκ, curvatureSine_of_neg h4]
    have hsq : Real.sqrt (-(4 * κ)) = 2 * Real.sqrt (-κ) := by
      rw [show -(4 * κ) = 4 * (-κ) by ring, Real.sqrt_mul (by norm_num), hsqrt4]
    rw [hsq]
    have harg : Real.sqrt (-κ) * (2 * t) = 2 * Real.sqrt (-κ) * t := by ring
    rw [harg, div_div, mul_comm (Real.sqrt (-κ)) 2]

/-- Addition formula `s_κ(x + t) = s_κ(x) c_κ(t) + c_κ(x) s_κ(t)`. -/
theorem curvatureSine_add (κ x t : ℝ) :
    curvatureSine κ (x + t) =
      curvatureSine κ x * curvatureCosine κ t + curvatureCosine κ x * curvatureSine κ t := by
  rcases lt_trichotomy 0 κ with hκ | rfl | hκ
  · simp only [curvatureSine_of_pos hκ, curvatureCosine_of_pos hκ]
    rw [mul_add, Real.sin_add]
    ring
  · simp only [curvatureSine_zero_left, curvatureCosine_zero_left]
    ring
  · simp only [curvatureSine_of_neg hκ, curvatureCosine_of_neg hκ]
    rw [mul_add, Real.sinh_add]
    ring

/-- Subtraction formula `s_κ(x - t) = s_κ(x) c_κ(t) - c_κ(x) s_κ(t)`. -/
theorem curvatureSine_sub (κ x t : ℝ) :
    curvatureSine κ (x - t) =
      curvatureSine κ x * curvatureCosine κ t - curvatureCosine κ x * curvatureSine κ t := by
  rw [sub_eq_add_neg, curvatureSine_add, curvatureCosine_neg, curvatureSine_neg]
  ring

/-- For `0 < κ`, `curvatureCotangent κ t → -∞` as `t → (π / √κ)⁻`. -/
theorem tendsto_curvatureCotangent_nhdsLT_firstZero {κ : ℝ} (hκ : 0 < κ) :
    Filter.Tendsto (curvatureCotangent κ) (𝓝[<] (Real.pi / Real.sqrt κ)) Filter.atBot := by
  have hsqrt : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hpi : 0 < Real.pi / Real.sqrt κ := div_pos Real.pi_pos hsqrt
  have hcos_val : curvatureCosine κ (Real.pi / Real.sqrt κ) = -1 := by
    rw [curvatureCosine_of_pos hκ, mul_div_cancel₀ _ hsqrt.ne', Real.cos_pi]
  have hsin_val : curvatureSine κ (Real.pi / Real.sqrt κ) = 0 := by
    rw [curvatureSine_of_pos hκ, mul_div_cancel₀ _ hsqrt.ne', Real.sin_pi, zero_div]
  have hneg_cos :
      Tendsto (fun t ↦ -curvatureCosine κ t) (𝓝[<] (Real.pi / Real.sqrt κ)) (𝓝 1) := by
    have hc :=
      ((contDiff_curvatureCosine κ).continuous.neg.continuousAt
        (x := Real.pi / Real.sqrt κ)).tendsto
    change Tendsto (fun t ↦ -curvatureCosine κ t) (𝓝 (Real.pi / Real.sqrt κ))
      (𝓝 (-curvatureCosine κ (Real.pi / Real.sqrt κ))) at hc
    rw [hcos_val, neg_neg] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hsin_gt : Tendsto (curvatureSine κ) (𝓝[<] (Real.pi / Real.sqrt κ)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hs :=
        ((contDiff_curvatureSine κ).continuous.continuousAt
          (x := Real.pi / Real.sqrt κ)).tendsto
      rw [hsin_val] at hs
      exact hs.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT hpi] with t ht
      exact TauCeti.curvatureSine_pos ht.1 (fun _ ↦ ht.2)
  have hinv :
      Tendsto (fun t ↦ (curvatureSine κ t)⁻¹) (𝓝[<] (Real.pi / Real.sqrt κ)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsin_gt
  have hneg_cot :
      Tendsto (fun t ↦ -curvatureCosine κ t * (curvatureSine κ t)⁻¹)
        (𝓝[<] (Real.pi / Real.sqrt κ)) atTop :=
    Tendsto.pos_mul_atTop zero_lt_one hneg_cos hinv
  rw [← Filter.tendsto_neg_atTop_iff]
  refine hneg_cot.congr fun t ↦ ?_
  rw [curvatureCotangent_def, div_eq_mul_inv, neg_mul]

end TrigIdentities

/-! ### 3. Monotonicity of `curvatureSine` and `curvatureCotangent` in `κ` -/

section KappaMonotonicity

/-- Wronskian `s_{κ₁}(t) c_{κ₂}(t) - c_{κ₁}(t) s_{κ₂}(t)` is strictly negative for `κ₁ < κ₂`
and `0 < t` up to the first zero of `κ₂`. -/
private theorem wronskian_curvatureSine_neg {κ₁ κ₂ t : ℝ} (hκ : κ₁ < κ₂) (ht : 0 < t)
    (hbound : 0 < κ₂ → t ≤ Real.pi / Real.sqrt κ₂) :
    curvatureSine κ₁ t * curvatureCosine κ₂ t -
      curvatureCosine κ₁ t * curvatureSine κ₂ t < 0 := by
  let W : ℝ → ℝ := fun s ↦
    curvatureSine κ₁ s * curvatureCosine κ₂ s - curvatureCosine κ₁ s * curvatureSine κ₂ s
  have hW0 : W 0 = 0 := by simp [W]
  have hW_deriv : ∀ s : ℝ,
      HasDerivAt W ((κ₁ - κ₂) * curvatureSine κ₁ s * curvatureSine κ₂ s) s := by
    intro s
    have h1 := (hasDerivAt_curvatureSine κ₁ s).mul (hasDerivAt_curvatureCosine κ₂ s)
    have h2 := (hasDerivAt_curvatureCosine κ₁ s).mul (hasDerivAt_curvatureSine κ₂ s)
    refine (h1.sub h2).congr_deriv ?_
    ring
  have hW_cont : ContinuousOn W (Icc 0 t) :=
    fun s _ ↦ (hW_deriv s).continuousAt.continuousWithinAt
  have hW_anti : StrictAntiOn W (Icc 0 t) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 t) hW_cont fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(hW_deriv s).deriv]
    have hs₂ : 0 < curvatureSine κ₂ s :=
      TauCeti.curvatureSine_pos hs.1 (fun hκ₂ ↦ hs.2.trans_le (hbound hκ₂))
    have hs₁ : 0 < curvatureSine κ₁ s := by
      refine TauCeti.curvatureSine_pos hs.1 fun hκ₁ ↦ ?_
      have hκ₂ : 0 < κ₂ := hκ₁.trans hκ
      have hlt : Real.pi / Real.sqrt κ₂ < Real.pi / Real.sqrt κ₁ :=
        div_lt_div_of_pos_left Real.pi_pos (Real.sqrt_pos.mpr hκ₁) (Real.sqrt_lt_sqrt hκ₁.le hκ)
      exact (hs.2.trans_le (hbound hκ₂)).trans hlt
    have hdiff : κ₁ - κ₂ < 0 := sub_neg.mpr hκ
    nlinarith [mul_pos hs₁ hs₂]
  have hlt := hW_anti (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht
  simpa [W, hW0] using hlt

/-- Strict anti-monotonicity of `curvatureSine · t` in the curvature parameter `κ`. -/
theorem curvatureSine_strictAnti_kappa {κ₁ κ₂ t : ℝ} (hκ : κ₁ < κ₂) (ht : 0 < t)
    (hbound : 0 < κ₂ → t ≤ Real.pi / Real.sqrt κ₂) :
    curvatureSine κ₂ t < curvatureSine κ₁ t := by
  have hs₁_pos : ∀ s ∈ Ioc 0 t, 0 < curvatureSine κ₁ s := by
    intro s hs
    refine TauCeti.curvatureSine_pos hs.1 fun hκ₁ ↦ ?_
    have hκ₂ : 0 < κ₂ := hκ₁.trans hκ
    have hlt : Real.pi / Real.sqrt κ₂ < Real.pi / Real.sqrt κ₁ :=
      div_lt_div_of_pos_left Real.pi_pos (Real.sqrt_pos.mpr hκ₁) (Real.sqrt_lt_sqrt hκ₁.le hκ)
    exact (hs.2.trans (hbound hκ₂)).trans_lt hlt
  let q : ℝ → ℝ := fun s ↦ if s = 0 then 1 else curvatureSine κ₂ s / curvatureSine κ₁ s
  have hq0 : q 0 = 1 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hq_eq : ∀ {s : ℝ}, s ≠ 0 → q s = curvatureSine κ₂ s / curvatureSine κ₁ s :=
    fun hs ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hs
  have hq_tend_zero : Tendsto q (𝓝[>] 0) (𝓝 1) := by
    have h2 : Tendsto (fun s ↦ curvatureSine κ₂ s / s) (𝓝[>] 0) (𝓝 1) :=
      (tendsto_curvatureSine_div_zero κ₂).mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h)
    have h1 : Tendsto (fun s ↦ curvatureSine κ₁ s / s) (𝓝[>] 0) (𝓝 1) :=
      (tendsto_curvatureSine_div_zero κ₁).mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h)
    have hdiv : Tendsto (fun s ↦ (curvatureSine κ₂ s / s) / (curvatureSine κ₁ s / s))
        (𝓝[>] 0) (𝓝 (1 / 1)) := h2.div h1 one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hq_eq (ne_of_gt hs)]
    field_simp [ne_of_gt hs]
  have hq_cont : ContinuousOn q (Icc 0 t) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · have hsub_eq : Icc 0 t = insert 0 (Ioc 0 t) := by
        ext x
        simp only [mem_Icc, mem_insert_iff, mem_Ioc]
        constructor
        · rintro ⟨hx0, hxt⟩
          rcases eq_or_lt_of_le hx0 with rfl | hx_pos
          · exact Or.inl rfl
          · exact Or.inr ⟨hx_pos, hxt⟩
        · rintro (rfl | ⟨hx_pos, hxt⟩)
          · exact ⟨le_rfl, ht.le⟩
          · exact ⟨hx_pos.le, hxt⟩
      rw [hsub_eq, continuousWithinAt_insert_self, ContinuousWithinAt, hq0,
        nhdsWithin_Ioc_eq_nhdsGT ht]
      exact hq_tend_zero
    · have hs1_ne : curvatureSine κ₁ s ≠ 0 := (hs₁_pos s ⟨hs0, hs.2⟩).ne'
      have hdiv_cont : ContinuousAt (fun x ↦ curvatureSine κ₂ x / curvatureSine κ₁ x) s :=
        (contDiff_curvatureSine κ₂).continuous.continuousAt.div
          (contDiff_curvatureSine κ₁).continuous.continuousAt hs1_ne
      have hev : q =ᶠ[𝓝 s] fun x ↦ curvatureSine κ₂ x / curvatureSine κ₁ x := by
        filter_upwards [isOpen_Ioi.mem_nhds hs0] with x hx
        exact hq_eq (ne_of_gt hx)
      exact (hdiv_cont.congr_of_eventuallyEq hev).continuousWithinAt
  have hq_deriv_neg : ∀ s ∈ interior (Icc 0 t), deriv q s < 0 := by
    intro s hs
    rw [interior_Icc] at hs
    have hs1 : 0 < curvatureSine κ₁ s := hs₁_pos s ⟨hs.1, hs.2.le⟩
    have hdiv : HasDerivAt (fun x ↦ curvatureSine κ₂ x / curvatureSine κ₁ x)
        ((curvatureSine κ₁ s * curvatureCosine κ₂ s -
          curvatureCosine κ₁ s * curvatureSine κ₂ s) / curvatureSine κ₁ s ^ 2) s := by
      have hd := (hasDerivAt_curvatureSine κ₂ s).div (hasDerivAt_curvatureSine κ₁ s) hs1.ne'
      refine hd.congr_deriv ?_
      ring
    have hev : q =ᶠ[𝓝 s] fun x ↦ curvatureSine κ₂ x / curvatureSine κ₁ x := by
      filter_upwards [isOpen_Ioi.mem_nhds hs.1] with x hx
      exact hq_eq (ne_of_gt hx)
    have hqd : HasDerivAt q
        ((curvatureSine κ₁ s * curvatureCosine κ₂ s -
          curvatureCosine κ₁ s * curvatureSine κ₂ s) / curvatureSine κ₁ s ^ 2) s :=
      hdiv.congr_of_eventuallyEq hev
    rw [hqd.deriv]
    exact div_neg_of_neg_of_pos
      (wronskian_curvatureSine_neg hκ hs.1 fun hκ₂ ↦ hs.2.le.trans (hbound hκ₂))
      (sq_pos_of_pos hs1)
  have hanti : StrictAntiOn q (Icc 0 t) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 t) hq_cont hq_deriv_neg
  have hqt : q t < q 0 := hanti (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht
  rw [hq_eq ht.ne', hq0] at hqt
  exact (div_lt_one (hs₁_pos t ⟨ht, le_rfl⟩)).mp hqt

/-- Weak anti-monotonicity of `curvatureSine · t` in the curvature parameter `κ`. -/
theorem curvatureSine_antitone_kappa {κ₁ κ₂ t : ℝ} (hκ : κ₁ ≤ κ₂) (ht : 0 ≤ t)
    (hbound : 0 < κ₂ → t ≤ Real.pi / Real.sqrt κ₂) :
    curvatureSine κ₂ t ≤ curvatureSine κ₁ t := by
  rcases hκ.eq_or_lt with rfl | hlt
  · exact le_rfl
  · rcases ht.eq_or_lt with rfl | ht0
    · simp
    · exact (curvatureSine_strictAnti_kappa hlt ht0 hbound).le

/-- Strict anti-monotonicity of `curvatureCotangent · t` in the curvature parameter `κ`. -/
theorem curvatureCotangent_strictAnti_kappa {κ₁ κ₂ t : ℝ} (hκ : κ₁ < κ₂) (ht : 0 < t)
    (hbound : 0 < κ₂ → t < Real.pi / Real.sqrt κ₂) :
    curvatureCotangent κ₂ t < curvatureCotangent κ₁ t := by
  have hs₂ : 0 < curvatureSine κ₂ t := TauCeti.curvatureSine_pos ht hbound
  have hs₁ : 0 < curvatureSine κ₁ t := by
    refine TauCeti.curvatureSine_pos ht fun hκ₁ ↦ ?_
    have hκ₂ : 0 < κ₂ := hκ₁.trans hκ
    have hlt : Real.pi / Real.sqrt κ₂ < Real.pi / Real.sqrt κ₁ :=
      div_lt_div_of_pos_left Real.pi_pos (Real.sqrt_pos.mpr hκ₁) (Real.sqrt_lt_sqrt hκ₁.le hκ)
    exact (hbound hκ₂).trans hlt
  have hw := wronskian_curvatureSine_neg hκ ht (fun hκ₂ ↦ (hbound hκ₂).le)
  rw [curvatureCotangent_def, curvatureCotangent_def, div_lt_div_iff₀ hs₂ hs₁]
  linarith

/-- Weak anti-monotonicity of `curvatureCotangent · t` in the curvature parameter `κ`. -/
theorem curvatureCotangent_antitone_kappa {κ₁ κ₂ t : ℝ} (hκ : κ₁ ≤ κ₂) (ht : 0 < t)
    (hbound : 0 < κ₂ → t < Real.pi / Real.sqrt κ₂) :
    curvatureCotangent κ₂ t ≤ curvatureCotangent κ₁ t := by
  rcases hκ.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (curvatureCotangent_strictAnti_kappa hlt ht hbound).le

end KappaMonotonicity

/-! ### 4. Riccati comparison estimates -/

section RiccatiComparison

/-- Backward Riccati comparison: if `ρ₁' + ρ₁² ≤ ρ₂' + ρ₂²` on `(a, b)` and `ρ₂ t₀ ≤ ρ₁ t₀` at
`t₀ ∈ (a, b)`, then `ρ₂ t ≤ ρ₁ t` for every `t ∈ (a, t₀]`. -/
theorem riccati_le_of_deriv_add_sq_le {a b t₀ : ℝ} (hat₀ : a < t₀) (ht₀b : t₀ < b)
    {ρ₁ ρ₂ : ℝ → ℝ} (hdiff₁ : DifferentiableOn ℝ ρ₁ (Set.Ioo a b))
    (hdiff₂ : DifferentiableOn ℝ ρ₂ (Set.Ioo a b))
    (hineq : ∀ t ∈ Set.Ioo a b, deriv ρ₁ t + ρ₁ t ^ 2 ≤ deriv ρ₂ t + ρ₂ t ^ 2)
    (ht₀ : ρ₂ t₀ ≤ ρ₁ t₀) :
    ∀ t ∈ Set.Ioc a t₀, ρ₂ t ≤ ρ₁ t := by
  intro t ht
  rcases ht.2.eq_or_lt with rfl | htt₀
  · exact ht₀
  have hsub : Icc t t₀ ⊆ Ioo a b := fun s hs ↦ ⟨ht.1.trans_le hs.1, hs.2.trans_lt ht₀b⟩
  have hcont_sum : ContinuousOn (fun s ↦ ρ₁ s + ρ₂ s) (Ioo a b) := fun s hs ↦
    ((hdiff₁.differentiableAt (Ioo_mem_nhds hs.1 hs.2)).continuousAt.add
      (hdiff₂.differentiableAt (Ioo_mem_nhds hs.1 hs.2)).continuousAt).continuousWithinAt
  let E : ℝ → ℝ := fun s ↦ Real.exp (∫ τ in t..s, (ρ₁ τ + ρ₂ τ))
  let F : ℝ → ℝ := fun s ↦ (ρ₁ s - ρ₂ s) * E s
  have hE_deriv : ∀ s ∈ Icc t t₀, HasDerivAt E ((ρ₁ s + ρ₂ s) * E s) s := by
    intro s hs
    have hs_oo : s ∈ Ioo a b := hsub hs
    have h_uIcc : uIcc t s ⊆ Ioo a b := by
      rw [uIcc_of_le hs.1]
      exact fun τ hτ ↦ hsub ⟨hτ.1, hτ.2.trans hs.2⟩
    have hint : IntervalIntegrable (fun τ ↦ ρ₁ τ + ρ₂ τ) MeasureTheory.volume t s :=
      (hcont_sum.mono h_uIcc).intervalIntegrable
    have hcont_at : ContinuousAt (fun τ ↦ ρ₁ τ + ρ₂ τ) s :=
      hcont_sum.continuousAt (Ioo_mem_nhds hs_oo.1 hs_oo.2)
    have hmeas : StronglyMeasurableAtFilter (fun τ ↦ ρ₁ τ + ρ₂ τ) (𝓝 s) MeasureTheory.volume :=
      hcont_sum.stronglyMeasurableAtFilter isOpen_Ioo s hs_oo
    have hInt : HasDerivAt (fun u ↦ ∫ τ in t..u, (ρ₁ τ + ρ₂ τ)) (ρ₁ s + ρ₂ s) s :=
      intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at
    exact (hInt.exp).congr_deriv (by dsimp only [E]; ring)
  have hF_deriv : ∀ s ∈ Icc t t₀,
      HasDerivAt F ((deriv ρ₁ s + ρ₁ s ^ 2 - (deriv ρ₂ s + ρ₂ s ^ 2)) * E s) s := by
    intro s hs
    have hs_oo : s ∈ Ioo a b := hsub hs
    have hd₁ : HasDerivAt ρ₁ (deriv ρ₁ s) s :=
      (hdiff₁.differentiableAt (Ioo_mem_nhds hs_oo.1 hs_oo.2)).hasDerivAt
    have hd₂ : HasDerivAt ρ₂ (deriv ρ₂ s) s :=
      (hdiff₂.differentiableAt (Ioo_mem_nhds hs_oo.1 hs_oo.2)).hasDerivAt
    refine ((hd₁.sub hd₂).mul (hE_deriv s hs)).congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  have hF_cont : ContinuousOn F (Icc t t₀) :=
    fun s hs ↦ (hF_deriv s hs).continuousAt.continuousWithinAt
  have hF_anti : AntitoneOn F (Icc t t₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t t₀) hF_cont
      (fun s hs ↦ (hF_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    rw [interior_Icc] at hs
    have hs_cc : s ∈ Icc t t₀ := Ioo_subset_Icc_self hs
    rw [(hF_deriv s hs_cc).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hineq s (hsub hs_cc))) (Real.exp_pos _).le
  have hFt : F t₀ ≤ F t :=
    hF_anti (left_mem_Icc.mpr htt₀.le) (right_mem_Icc.mpr htt₀.le) htt₀.le
  have hFt0_nonneg : 0 ≤ F t₀ :=
    mul_nonneg (sub_nonneg.mpr ht₀) (Real.exp_pos _).le
  have hFt_nonneg : 0 ≤ (ρ₁ t - ρ₂ t) * E t := hFt0_nonneg.trans hFt
  have hsub_nonneg : 0 ≤ ρ₁ t - ρ₂ t :=
    (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).mp hFt_nonneg
  linarith

/-- Helper for Riccati blowup: under `ρ' + ρ² ≤ -κ`, `ρ` lies strictly below the shifted
cotangent `curvatureCotangent κ (t - ε)`. -/
private theorem lt_curvatureCotangent_sub_of_riccati_le {b κ ε t₀ : ℝ}
    (hε0 : 0 < ε) (ht₀_mem : t₀ ∈ Set.Ioo ε b) {ρ : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ ρ (Set.Ioo 0 b))
    (hineq : ∀ t ∈ Set.Ioo 0 b, deriv ρ t + ρ t ^ 2 ≤ -κ)
    (ht₀_dom : 0 < κ → t₀ - ε < Real.pi / Real.sqrt κ) :
    ρ t₀ < curvatureCotangent κ (t₀ - ε) := by
  by_contra hnot
  have hle : curvatureCotangent κ (t₀ - ε) ≤ ρ t₀ := not_lt.mp hnot
  let b' : ℝ := if 0 < κ then min b (ε + Real.pi / Real.sqrt κ) else b
  have ht₀b' : t₀ < b' := by
    dsimp only [b']
    split_ifs with hκ
    · exact lt_min ht₀_mem.2 (by linarith [ht₀_dom hκ])
    · exact ht₀_mem.2
  have hb'_le : b' ≤ b := by
    dsimp only [b']
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hsub : Ioo ε b' ⊆ Ioo 0 b := fun s hs ↦ ⟨hε0.trans hs.1, hs.2.trans_le hb'_le⟩
  let ρ₂ : ℝ → ℝ := fun s ↦ curvatureCotangent κ (s - ε)
  have hρ₂_deriv : ∀ s ∈ Ioo ε b', HasDerivAt ρ₂ (-ρ₂ s ^ 2 - κ) s := by
    intro s hs
    have hs_pos : 0 < s - ε := sub_pos.mpr hs.1
    have hs_dom : 0 < κ → s - ε < Real.pi / Real.sqrt κ := by
      intro hκ
      have hsb' : s < b' := hs.2
      dsimp only [b'] at hsb'
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hκ h] at hsb'
      have hs_lt : s < ε + Real.pi / Real.sqrt κ := lt_of_lt_of_le hsb' (min_le_right _ _)
      linarith
    have hd := (hasDerivAt_curvatureCotangent_of_pos hs_pos hs_dom).comp_sub_const s ε
    simpa only [ρ₂] using hd
  have hdiff₁ : DifferentiableOn ℝ ρ (Ioo ε b') := hdiff.mono hsub
  have hdiff₂ : DifferentiableOn ℝ ρ₂ (Ioo ε b') :=
    fun s hs ↦ (hρ₂_deriv s hs).differentiableAt.differentiableWithinAt
  have hineq' : ∀ s ∈ Ioo ε b', deriv ρ s + ρ s ^ 2 ≤ deriv ρ₂ s + ρ₂ s ^ 2 := by
    intro s hs
    rw [(hρ₂_deriv s hs).deriv]
    have h1 := hineq s (hsub hs)
    linarith
  have hcmp := riccati_le_of_deriv_add_sq_le ht₀_mem.1 ht₀b' hdiff₁ hdiff₂ hineq' hle
  have htend_cot : Tendsto ρ₂ (𝓝[>] ε) atTop := by
    have hsub_tend : Tendsto (fun s ↦ s - ε) (𝓝[>] ε) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · exact (((continuous_sub_right ε).tendsto' ε 0 (sub_self ε)).mono_left
          nhdsWithin_le_nhds)
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact sub_pos.mpr hs
    exact (tendsto_curvatureCotangent_nhdsGT_zero κ).comp hsub_tend
  have htend_ρ : Tendsto ρ (𝓝[>] ε) atTop := by
    refine tendsto_atTop_mono' _ ?_ htend_cot
    filter_upwards [Ioc_mem_nhdsGT ht₀_mem.1] with s hs
    exact hcmp s hs
  have hε_mem : ε ∈ Ioo 0 b := ⟨hε0, ht₀_mem.1.trans ht₀_mem.2⟩
  have hρ_cont : Tendsto ρ (𝓝[>] ε) (𝓝 (ρ ε)) :=
    (hdiff.differentiableAt (Ioo_mem_nhds hε_mem.1 hε_mem.2)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  exact not_tendsto_atTop_of_tendsto_nhds hρ_cont htend_ρ

/-- Upper Riccati comparison against `curvatureCotangent κ`: if `ρ' + ρ² ≤ -κ` on `(0, b)`,
then `b` cannot exceed the first zero `curvatureFirstZero κ`, and `ρ t ≤ curvatureCotangent κ t`
for every `t ∈ (0, b)`. -/
theorem le_curvatureCotangent_of_riccati_le {b κ : ℝ} (hb : 0 < b) {ρ : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ ρ (Set.Ioo 0 b))
    (hineq : ∀ t ∈ Set.Ioo 0 b, deriv ρ t + ρ t ^ 2 ≤ -κ) :
    ENNReal.ofReal b ≤ curvatureFirstZero κ ∧ ∀ t ∈ Set.Ioo 0 b, ρ t ≤ curvatureCotangent κ t := by
  have hle_zero : ENNReal.ofReal b ≤ curvatureFirstZero κ := by
    rw [ofReal_le_curvatureFirstZero_iff hb.le]
    intro hκ
    by_contra hnot
    have hlt : Real.pi / Real.sqrt κ < b := not_le.mp hnot
    have hpi : 0 < Real.pi / Real.sqrt κ := div_pos Real.pi_pos (Real.sqrt_pos.mpr hκ)
    let ε : ℝ := (b - Real.pi / Real.sqrt κ) / 2
    have hε0 : 0 < ε := by dsimp only [ε]; linarith
    let c : ℝ := ε + Real.pi / Real.sqrt κ
    have hεc : ε < c := by dsimp only [c]; linarith
    have hcb : c < b := by dsimp only [c, ε]; linarith
    have hc_mem : c ∈ Ioo 0 b := ⟨hε0.trans hεc, hcb⟩
    have hcmp : ∀ t₀ ∈ Ioo ε c, ρ t₀ < curvatureCotangent κ (t₀ - ε) := by
      intro t₀ ht₀
      exact lt_curvatureCotangent_sub_of_riccati_le hε0 ⟨ht₀.1, ht₀.2.trans hcb⟩ hdiff hineq
        (fun _ ↦ by dsimp only [c] at ht₀; linarith [ht₀.2])
    have htend_cot :
        Tendsto (fun t₀ ↦ curvatureCotangent κ (t₀ - ε)) (𝓝[<] c) atBot := by
      have hsub : Tendsto (fun t₀ ↦ t₀ - ε) (𝓝[<] c) (𝓝[<] (Real.pi / Real.sqrt κ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hc_eq : c - ε = Real.pi / Real.sqrt κ := by dsimp only [c]; ring
          exact (((continuous_sub_right ε).tendsto' c (Real.pi / Real.sqrt κ) hc_eq).mono_left
            nhdsWithin_le_nhds)
        · filter_upwards [self_mem_nhdsWithin] with t₀ ht₀
          have ht₀_lt : t₀ < c := ht₀
          dsimp only [c] at ht₀_lt
          change t₀ - ε < Real.pi / Real.sqrt κ
          linarith
      exact (tendsto_curvatureCotangent_nhdsLT_firstZero hκ).comp hsub
    have htend_ρ : Tendsto ρ (𝓝[<] c) atBot := by
      refine tendsto_atBot_mono' _ ?_ htend_cot
      filter_upwards [Ioo_mem_nhdsLT hεc] with t₀ ht₀
      exact (hcmp t₀ ht₀).le
    have hρ_cont : Tendsto ρ (𝓝[<] c) (𝓝 (ρ c)) :=
      (hdiff.differentiableAt (Ioo_mem_nhds hc_mem.1 hc_mem.2)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    exact not_tendsto_atBot_of_tendsto_nhds hρ_cont htend_ρ
  refine ⟨hle_zero, fun t ht ↦ ?_⟩
  have ht_dom : 0 < κ → t < Real.pi / Real.sqrt κ := by
    intro hκ
    have hb_le := (ofReal_le_curvatureFirstZero_iff hb.le).mp hle_zero hκ
    exact ht.2.trans_le hb_le
  have hcmp : ∀ ε ∈ Ioo 0 t, ρ t ≤ curvatureCotangent κ (t - ε) := by
    intro ε hε
    exact (lt_curvatureCotangent_sub_of_riccati_le hε.1 ⟨hε.2, ht.2⟩ hdiff hineq
      (fun hκ ↦ by linarith [ht_dom hκ, hε.1])).le
  have htend_cot : Tendsto (fun ε ↦ curvatureCotangent κ (t - ε)) (𝓝[>] 0)
      (𝓝 (curvatureCotangent κ t)) := by
    have hcont : ContinuousAt (curvatureCotangent κ) t :=
      (hasDerivAt_curvatureCotangent_of_pos ht.1 ht_dom).continuousAt
    have hsub : Tendsto (fun ε ↦ t - ε) (𝓝[>] 0) (𝓝 t) :=
      ((continuous_const.sub continuous_id).tendsto' 0 t (sub_zero t)).mono_left
        nhdsWithin_le_nhds
    exact hcont.tendsto.comp hsub
  refine ge_of_tendsto htend_cot ?_
  filter_upwards [Ioo_mem_nhdsGT ht.1] with ε hε
  exact hcmp ε hε

/-- Lower Riccati comparison against `curvatureCotangent κ`: if `-κ ≤ ρ' + ρ²` on `(0, b)` and
`ρ(t) → +∞` as `t → 0⁺`, then `curvatureCotangent κ t ≤ ρ t` for every `0 < t < b` before
`curvatureFirstZero κ`. -/
theorem curvatureCotangent_le_of_riccati_ge {b κ : ℝ} (hb : 0 < b) {ρ : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ ρ (Set.Ioo 0 b))
    (hineq : ∀ t ∈ Set.Ioo 0 b, -κ ≤ deriv ρ t + ρ t ^ 2)
    (htend : Filter.Tendsto ρ (𝓝[>] 0) Filter.atTop) :
    ∀ t, 0 < t → t < b → ENNReal.ofReal t < curvatureFirstZero κ →
      curvatureCotangent κ t ≤ ρ t := by
  have htend_Ioo : Tendsto ρ (𝓝[Ioo 0 b] 0) atTop := by
    rwa [nhdsWithin_Ioo_eq_nhdsGT hb]
  intro t ht0 htb htk
  have ht_dom : 0 < κ → t < Real.pi / Real.sqrt κ := ofReal_lt_curvatureFirstZero_iff.mp htk
  let δ : ℝ := if 0 < κ then Real.pi / Real.sqrt κ - t else 1
  have hδ : 0 < δ := by
    dsimp only [δ]
    split_ifs with hκ
    · exact sub_pos.mpr (ht_dom hκ)
    · exact one_pos
  have hcmp : ∀ ε ∈ Ioo 0 δ, curvatureCotangent κ (t + ε) ≤ ρ t := by
    intro ε hε
    have hε_dom : 0 < κ → t + ε < Real.pi / Real.sqrt κ := by
      intro hκ
      have hε_lt := hε.2
      dsimp only [δ] at hε_lt
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hκ h] at hε_lt
      linarith
    let b₁ : ℝ := if 0 < κ then min b (Real.pi / Real.sqrt κ - ε) else b
    have htb₁ : t < b₁ := by
      dsimp only [b₁]
      split_ifs with hκ
      · exact lt_min htb (by linarith [hε_dom hκ])
      · exact htb
    have hb₁_le : b₁ ≤ b := by
      dsimp only [b₁]
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    have hsub : Ioo 0 b₁ ⊆ Ioo 0 b := fun s hs ↦ ⟨hs.1, hs.2.trans_le hb₁_le⟩
    let ρ₁ : ℝ → ℝ := fun s ↦ curvatureCotangent κ (s + ε)
    have hρ₁_deriv : ∀ s ∈ Ioo 0 b₁, HasDerivAt ρ₁ (-ρ₁ s ^ 2 - κ) s := by
      intro s hs
      have hs_pos : 0 < s + ε := add_pos hs.1 hε.1
      have hs_dom : 0 < κ → s + ε < Real.pi / Real.sqrt κ := by
        intro hκ
        have hsb₁ : s < b₁ := hs.2
        dsimp only [b₁] at hsb₁
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hκ h] at hsb₁
        have hs_lt : s < Real.pi / Real.sqrt κ - ε := lt_of_lt_of_le hsb₁ (min_le_right _ _)
        linarith
      have hd := (hasDerivAt_curvatureCotangent_of_pos hs_pos hs_dom).comp_add_const s ε
      simpa only [ρ₁] using hd
    have hdiff₁ : DifferentiableOn ℝ ρ₁ (Ioo 0 b₁) :=
      fun s hs ↦ (hρ₁_deriv s hs).differentiableAt.differentiableWithinAt
    have hdiff₂ : DifferentiableOn ℝ ρ (Ioo 0 b₁) := hdiff.mono hsub
    have hineq' : ∀ s ∈ Ioo 0 b₁, deriv ρ₁ s + ρ₁ s ^ 2 ≤ deriv ρ s + ρ s ^ 2 := by
      intro s hs
      rw [(hρ₁_deriv s hs).deriv]
      have h1 := hineq s (hsub hs)
      linarith
    by_contra hnot
    have hρ_lt : ρ t ≤ ρ₁ t := (not_le.mp hnot).le
    have hback := riccati_le_of_deriv_add_sq_le ht0 htb₁ hdiff₁ hdiff₂ hineq' hρ_lt
    have htend_cot : Tendsto ρ₁ (𝓝[>] 0) atTop := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hb]
      refine tendsto_atTop_mono' _ ?_ htend_Ioo
      rw [nhdsWithin_Ioo_eq_nhdsGT hb]
      filter_upwards [Ioc_mem_nhdsGT ht0] with s hs
      exact hback s hs
    have hε_dom' : 0 < κ → ε < Real.pi / Real.sqrt κ := fun hκ ↦ by linarith [hε_dom hκ]
    have hcont : ContinuousAt (curvatureCotangent κ) ε :=
      (hasDerivAt_curvatureCotangent_of_pos hε.1 hε_dom').continuousAt
    have hcont0 : ContinuousAt ρ₁ 0 :=
      ContinuousAt.comp (g := curvatureCotangent κ) (f := fun s ↦ s + ε)
        (by simpa [zero_add] using hcont) (continuousAt_id.add continuousAt_const)
    have htend_nhds : Tendsto ρ₁ (𝓝[>] 0) (𝓝 (ρ₁ 0)) :=
      hcont0.tendsto.mono_left nhdsWithin_le_nhds
    exact not_tendsto_atTop_of_tendsto_nhds htend_nhds htend_cot
  have htend_cot : Tendsto (fun ε ↦ curvatureCotangent κ (t + ε)) (𝓝[>] 0)
      (𝓝 (curvatureCotangent κ t)) := by
    have hcont : ContinuousAt (curvatureCotangent κ) t :=
      (hasDerivAt_curvatureCotangent_of_pos ht0 ht_dom).continuousAt
    have hadd : Tendsto (fun ε ↦ t + ε) (𝓝[>] 0) (𝓝 t) :=
      ((continuous_const.add continuous_id).tendsto' 0 t (add_zero t)).mono_left
        nhdsWithin_le_nhds
    exact hcont.tendsto.comp hadd
  refine le_of_tendsto htend_cot ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  exact hcmp ε hε

end RiccatiComparison

/-! ### 5. Second-order linear comparison ODE -/

section SecondOrderComparison

/-- Second-order linear comparison on `[0, r]`: if `f'' + κ f ≤ g'' + κ g` on `(0, r)`,
`f 0 = g 0`, `f' 0 ≤ g' 0`, and `ENNReal.ofReal r ≤ curvatureFirstZero κ`, then `f x ≤ g x`
for every `x ∈ [0, r]`. -/
theorem le_of_second_deriv_add_mul_le {κ r : ℝ} (hr : 0 ≤ r)
    (hrk : ENNReal.ofReal r ≤ curvatureFirstZero κ)
    {f f' f'' g g' g'' : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc 0 r, HasDerivWithinAt f (f' t) (Set.Icc 0 r) t)
    (hf'c : ContinuousOn f' (Set.Icc 0 r))
    (hf' : ∀ t ∈ Set.Ioo 0 r, HasDerivAt f' (f'' t) t)
    (hg : ∀ t ∈ Set.Icc 0 r, HasDerivWithinAt g (g' t) (Set.Icc 0 r) t)
    (hg'c : ContinuousOn g' (Set.Icc 0 r))
    (hg' : ∀ t ∈ Set.Ioo 0 r, HasDerivAt g' (g'' t) t)
    (hineq : ∀ t ∈ Set.Ioo 0 r, f'' t + κ * f t ≤ g'' t + κ * g t)
    (h0 : f 0 = g 0) (hd0 : f' 0 ≤ g' 0) :
    ∀ x ∈ Set.Icc 0 r, f x ≤ g x := by
  intro x hx
  rcases hr.eq_or_lt with rfl | hr0
  · obtain rfl : x = 0 := le_antisymm hx.2 hx.1
    exact h0.le
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · exact h0.le
  have hr_dom : 0 < κ → r ≤ Real.pi / Real.sqrt κ :=
    (ofReal_le_curvatureFirstZero_iff hr).mp hrk
  let u : ℝ → ℝ := fun t ↦ g t - f t
  let u' : ℝ → ℝ := fun t ↦ g' t - f' t
  let u'' : ℝ → ℝ := fun t ↦ g'' t - f'' t
  have hu0 : u 0 = 0 := sub_eq_zero.mpr h0.symm
  have hu_deriv : ∀ t ∈ Icc 0 r, HasDerivWithinAt u (u' t) (Icc 0 r) t :=
    fun t ht ↦ (hg t ht).sub (hf t ht)
  have hu_cont : ContinuousOn u (Icc 0 r) :=
    fun t ht ↦ (hu_deriv t ht).continuousWithinAt
  have hs_pos : ∀ t ∈ Ioo 0 r, 0 < curvatureSine κ t :=
    fun t ht ↦ TauCeti.curvatureSine_pos ht.1 fun hκ ↦ ht.2.trans_le (hr_dom hκ)
  let W : ℝ → ℝ := fun t ↦ u' t * curvatureSine κ t - u t * curvatureCosine κ t
  have hW0 : W 0 = 0 := by simp [W, hu0]
  have hW_cont : ContinuousOn W (Ico 0 r) := by
    refine ((hg'c.sub hf'c).mono Ico_subset_Icc_self |>.mul
      (contDiff_curvatureSine κ).continuous.continuousOn).sub ?_
    exact (hu_cont.mono Ico_subset_Icc_self).mul
      (contDiff_curvatureCosine κ).continuous.continuousOn
  have hW_deriv : ∀ t ∈ Ioo 0 r, HasDerivAt W ((u'' t + κ * u t) * curvatureSine κ t) t := by
    intro t ht
    have hu_at : HasDerivAt u (u' t) t :=
      (hu_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hu'_at : HasDerivAt u' (u'' t) t := (hg' t ht).sub (hf' t ht)
    have h1 := hu'_at.mul (hasDerivAt_curvatureSine κ t)
    have h2 := hu_at.mul (hasDerivAt_curvatureCosine κ t)
    refine (h1.sub h2).congr_deriv ?_
    ring
  have hW_mono : MonotoneOn W (Ico 0 r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 r) hW_cont
      (fun t ht ↦
        (hW_deriv t (by simpa [interior_Ico] using ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [interior_Ico] at ht
    rw [(hW_deriv t ht).deriv]
    refine mul_nonneg ?_ (hs_pos t ht).le
    have h1 := hineq t ht
    dsimp only [u'', u]
    linarith
  have hW_nonneg : ∀ t ∈ Ioo 0 r, 0 ≤ W t := by
    intro t ht
    have hm := hW_mono (left_mem_Ico.mpr hr0) (Ioo_subset_Ico_self ht) ht.1.le
    simpa [hW0] using hm
  let q : ℝ → ℝ := fun t ↦ u t / curvatureSine κ t
  have hq_deriv : ∀ t ∈ Ioo 0 r, HasDerivAt q (W t / curvatureSine κ t ^ 2) t := by
    intro t ht
    have hu_at : HasDerivAt u (u' t) t :=
      (hu_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hd := hu_at.div (hasDerivAt_curvatureSine κ t) (hs_pos t ht).ne'
    refine hd.congr_deriv ?_
    dsimp only [W]
  have hq_mono : MonotoneOn q (Ioo 0 r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 r)
      (fun t ht ↦ (hq_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hq_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [interior_Ioo] at ht
    rw [(hq_deriv t ht).deriv]
    exact div_nonneg (hW_nonneg t ht) (sq_nonneg _)
  have hq_tend : Tendsto q (𝓝[>] 0) (𝓝 (u' 0)) := by
    have hslope : Tendsto (slope u 0) (𝓝[>] 0) (𝓝 (u' 0)) := by
      have hs := (hasDerivWithinAt_iff_tendsto_slope.mp
        (hu_deriv 0 (left_mem_Icc.mpr hr0.le)))
      have hle : 𝓝[>] 0 ≤ 𝓝[Icc 0 r \ {0}] 0 := by
        rw [← nhdsWithin_Ioc_eq_nhdsGT hr0]
        exact nhdsWithin_mono 0 fun t ht ↦ ⟨⟨ht.1.le, ht.2⟩, ht.1.ne'⟩
      exact hs.mono_left hle
    have hs_tend : Tendsto (fun t ↦ curvatureSine κ t / t) (𝓝[>] 0) (𝓝 1) :=
      (tendsto_curvatureSine_div_zero κ).mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h)
    have hdiv := hslope.div hs_tend one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change slope u 0 t / (curvatureSine κ t / t) = u t / curvatureSine κ t
    rw [slope_def_field, sub_zero, hu0]
    field_simp [ne_of_gt ht]
    rw [sub_zero]
  have hu_nonneg_Ioo : ∀ y ∈ Ioo 0 r, 0 ≤ u y := by
    intro y hy
    have hle_q : u' 0 ≤ q y := by
      refine le_of_tendsto hq_tend ?_
      filter_upwards [Ioo_mem_nhdsGT hy.1] with t ht
      exact hq_mono ⟨ht.1, ht.2.trans hy.2⟩ hy ht.2.le
    have h0_u' : 0 ≤ u' 0 := sub_nonneg.mpr hd0
    have hq_nonneg : 0 ≤ q y := h0_u'.trans hle_q
    exact (div_nonneg_iff.mp hq_nonneg).elim (fun h ↦ h.1)
      fun h ↦ absurd (hs_pos y hy) h.2.not_gt
  rcases hx.2.eq_or_lt with rfl | hxr
  · have hu_lt : Tendsto u (𝓝[<] x) (𝓝 (u x)) := by
      have hle : 𝓝[<] x ≤ 𝓝[Icc 0 x] x := by
        rw [← nhdsWithin_Ico_eq_nhdsLT hr0]
        exact nhdsWithin_mono x fun t ht ↦ ⟨ht.1, ht.2.le⟩
      exact (hu_cont x (right_mem_Icc.mpr hr0.le)).tendsto.mono_left hle
    have hu_nonneg : 0 ≤ u x := by
      refine ge_of_tendsto hu_lt ?_
      filter_upwards [Ioo_mem_nhdsLT hr0] with t ht
      exact hu_nonneg_Ioo t ht
    exact sub_nonneg.mp hu_nonneg
  · exact sub_nonneg.mp (hu_nonneg_Ioo x ⟨hx0, hxr⟩)

/-- Helper: a function differentiable on `[0, r]` (`0 < r`) with continuous derivative on `[0, r]`
satisfies `HasDerivWithinAt f (deriv f t) (Icc 0 r) t` at every point `t ∈ [0, r]`. -/
private theorem hasDerivWithinAt_Icc_of_continuousOn_deriv {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Set.Icc 0 r)) (hfc : ContinuousOn (deriv f) (Set.Icc 0 r)) :
    ∀ t ∈ Set.Icc 0 r, HasDerivWithinAt f (deriv f t) (Set.Icc 0 r) t := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [hasDerivWithinAt_iff_tendsto_slope]
    have hle : 𝓝[Icc 0 r \ {0}] 0 ≤ 𝓝[>] 0 := by
      rw [← nhdsWithin_Ioc_eq_nhdsGT hr]
      exact nhdsWithin_mono 0 fun x hx ↦ ⟨lt_of_le_of_ne hx.1.1 (Ne.symm hx.2), hx.1.2⟩
    refine Tendsto.mono_left ?_ hle
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hcont0 := Metric.tendsto_nhdsWithin_nhds.mp (hfc 0 (left_mem_Icc.mpr hr.le)) ε hε
    obtain ⟨δ, hδ, hδ_prop⟩ := hcont0
    refine ⟨min r δ, lt_min hr hδ, fun x hx0 hx_lt ↦ ?_⟩
    rw [mem_Ioi] at hx0
    rw [Real.dist_eq, sub_zero, abs_of_pos hx0] at hx_lt
    have hxr : x < r := hx_lt.trans_le (min_le_left _ _)
    have hxδ : x < δ := hx_lt.trans_le (min_le_right _ _)
    have hcont_x : ContinuousOn f (Icc 0 x) :=
      hf.continuousOn.mono fun y hy ↦ ⟨hy.1, hy.2.trans hxr.le⟩
    have hderiv_x : ∀ c ∈ Ioo 0 x, HasDerivAt f (deriv f c) c := fun c hc ↦
      (hf.differentiableAt (Icc_mem_nhds hc.1 (hc.2.trans hxr))).hasDerivAt
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope f (deriv f) hx0 hcont_x hderiv_x
    rw [slope_def_field, ← hc_eq]
    refine hδ_prop ⟨hc.1.le, hc.2.le.trans hxr.le⟩ ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
    exact hc.2.trans hxδ
  · rcases eq_or_lt_of_le ht.2 with rfl | htr
    · rw [hasDerivWithinAt_iff_tendsto_slope]
      have hle : 𝓝[Icc 0 t \ {t}] t ≤ 𝓝[<] t := by
        rw [← nhdsWithin_Ico_eq_nhdsLT hr]
        exact nhdsWithin_mono t fun x hx ↦ ⟨hx.1.1, lt_of_le_of_ne hx.1.2 hx.2⟩
      refine Tendsto.mono_left ?_ hle
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hcont_t := Metric.tendsto_nhdsWithin_nhds.mp (hfc t (right_mem_Icc.mpr hr.le)) ε hε
      obtain ⟨δ, hδ, hδ_prop⟩ := hcont_t
      refine ⟨min t δ, lt_min hr hδ, fun x hxt hx_lt ↦ ?_⟩
      rw [mem_Iio] at hxt
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxt), neg_sub] at hx_lt
      have hx0 : 0 < x := by linarith [lt_of_lt_of_le hx_lt (min_le_left _ _)]
      have hxδ : t - x < δ := hx_lt.trans_le (min_le_right _ _)
      have hcont_x : ContinuousOn f (Icc x t) :=
        hf.continuousOn.mono fun y hy ↦ ⟨hx0.le.trans hy.1, hy.2⟩
      have hderiv_x : ∀ c ∈ Ioo x t, HasDerivAt f (deriv f c) c := fun c hc ↦
        (hf.differentiableAt (Icc_mem_nhds (hx0.trans hc.1) hc.2)).hasDerivAt
      obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope f (deriv f) hxt hcont_x hderiv_x
      rw [slope_def_field, show (f x - f t) / (x - t) = (f t - f x) / (t - x) by
        rw [← neg_div_neg_eq, neg_sub, neg_sub], ← hc_eq]
      refine hδ_prop ⟨hx0.le.trans hc.1.le, hc.2.le⟩ ?_
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2), neg_sub]
      linarith [hc.1]
    · exact (hf.differentiableAt (Icc_mem_nhds ht0 htr)).hasDerivAt.hasDerivWithinAt

/-- Second-order linear comparison ODE on `[0, r]` in terms of `deriv`. -/
theorem le_of_second_deriv_add_mul_le_of_deriv {κ r : ℝ} (hr : 0 ≤ r)
    (hrk : ENNReal.ofReal r ≤ curvatureFirstZero κ) {f g : ℝ → ℝ}
    (hf₁ : DifferentiableOn ℝ f (Set.Icc 0 r))
    (hf₂ : DifferentiableOn ℝ (deriv f) (Set.Ioo 0 r))
    (hfcont : ContinuousOn (deriv f) (Set.Icc 0 r))
    (hg₁ : DifferentiableOn ℝ g (Set.Icc 0 r))
    (hg₂ : DifferentiableOn ℝ (deriv g) (Set.Ioo 0 r))
    (hgcont : ContinuousOn (deriv g) (Set.Icc 0 r))
    (hineq : ∀ t ∈ Set.Ioo 0 r, deriv (deriv f) t + κ * f t ≤ deriv (deriv g) t + κ * g t)
    (h0 : f 0 = g 0) (hd0 : deriv f 0 ≤ deriv g 0) :
    ∀ x ∈ Set.Icc 0 r, f x ≤ g x := by
  rcases hr.eq_or_lt with rfl | hr0
  · intro x hx
    obtain rfl : x = 0 := le_antisymm hx.2 hx.1
    exact h0.le
  exact le_of_second_deriv_add_mul_le hr hrk
    (hasDerivWithinAt_Icc_of_continuousOn_deriv hr0 hf₁ hfcont) hfcont
    (fun t ht ↦ (hf₂.differentiableAt (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt)
    (hasDerivWithinAt_Icc_of_continuousOn_deriv hr0 hg₁ hgcont) hgcont
    (fun t ht ↦ (hg₂.differentiableAt (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt)
    hineq h0 hd0

/-- Second-order linear comparison ODE on `[0, r]` for `C²` functions on `ℝ`. -/
theorem le_of_second_deriv_add_mul_le_of_contDiff {κ r : ℝ} (hr : 0 ≤ r)
    (hrk : ENNReal.ofReal r ≤ curvatureFirstZero κ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hineq : ∀ t ∈ Set.Ioo 0 r, deriv (deriv f) t + κ * f t ≤ deriv (deriv g) t + κ * g t)
    (h0 : f 0 = g 0) (hd0 : deriv f 0 ≤ deriv g 0) :
    ∀ x ∈ Set.Icc 0 r, f x ≤ g x := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hf2' : ContDiff ℝ 1 (deriv f) := (hf.of_le (by norm_num)).deriv'
  have hg2' : ContDiff ℝ 1 (deriv g) := (hg.of_le (by norm_num)).deriv'
  have hf2 : Differentiable ℝ (deriv f) := hf2'.differentiable (by norm_num)
  have hg2 : Differentiable ℝ (deriv g) := hg2'.differentiable (by norm_num)
  exact le_of_second_deriv_add_mul_le_of_deriv hr hrk hf1.differentiableOn hf2.differentiableOn
    hf2.continuous.continuousOn hg1.differentiableOn hg2.differentiableOn
    hg2.continuous.continuousOn hineq h0 hd0

end SecondOrderComparison

/-! ### 6. Radial curvature ratio helper functions -/

section RadialRatio

/-- Upper radial curvature ratio `max 1 (s_κ(r) / r)`. Note that at `r = 0`, Lean's totalized
division gives `s_κ(0) / 0 = 0`, so `radialCurvatureRatioMax κ 0 = 1`. -/
def radialCurvatureRatioMax (κ r : ℝ) : ℝ :=
  max 1 (curvatureSine κ r / r)

/-- Unfolding identity for `radialCurvatureRatioMax`. -/
theorem radialCurvatureRatioMax_def (κ r : ℝ) :
    radialCurvatureRatioMax κ r = max 1 (curvatureSine κ r / r) := by
  unfold radialCurvatureRatioMax
  rfl

/-- Lower radial curvature ratio `min 1 (s_κ(r) / r)`. Note the `r = 0` boundary guard: because
Lean's totalized division sets `0 / 0 = 0`, `radialCurvatureRatioMin κ 0 = 0` rather than the
limit value `1` as `r → 0⁺`. -/
def radialCurvatureRatioMin (κ r : ℝ) : ℝ :=
  min 1 (curvatureSine κ r / r)

/-- Unfolding identity for `radialCurvatureRatioMin`. -/
theorem radialCurvatureRatioMin_def (κ r : ℝ) :
    radialCurvatureRatioMin κ r = min 1 (curvatureSine κ r / r) := by
  unfold radialCurvatureRatioMin
  rfl

/-- Helper: for `0 ≤ κ` and `0 ≤ r`, `curvatureSine κ r ≤ r`. -/
private theorem curvatureSine_le_of_nonneg {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) :
    curvatureSine κ r ≤ r := by
  let g : ℝ → ℝ := fun t ↦ t - curvatureSine κ t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (1 - curvatureCosine κ t) t :=
    fun t ↦ (hasDerivAt_id t).sub (hasDerivAt_curvatureSine κ t)
  have hg_mono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t _ ↦ ?_
    rw [(hg_deriv t).deriv, sub_nonneg]
    rcases hκ.eq_or_lt with rfl | hκ0
    · simp
    · rw [curvatureCosine_of_pos hκ0]
      exact Real.cos_le_one _
  have hm := hg_mono (mem_Ici.mpr le_rfl) hr hr
  simpa [g] using hm

/-- Value of `radialCurvatureRatioMax κ 0`. -/
@[simp]
theorem radialCurvatureRatioMax_zero_right (κ : ℝ) : radialCurvatureRatioMax κ 0 = 1 := by
  simp [radialCurvatureRatioMax_def]

/-- Value of `radialCurvatureRatioMax 0 r` for `r ≠ 0`. -/
@[simp]
theorem radialCurvatureRatioMax_zero_left {r : ℝ} (hr : r ≠ 0) :
    radialCurvatureRatioMax 0 r = 1 := by
  simp [radialCurvatureRatioMax_def, div_self hr]

/-- `radialCurvatureRatioMax κ r` is always at least `1`. -/
theorem one_le_radialCurvatureRatioMax (κ r : ℝ) : 1 ≤ radialCurvatureRatioMax κ r := by
  rw [radialCurvatureRatioMax_def]
  exact le_max_left _ _

/-- `radialCurvatureRatioMax κ r` is strictly positive for all `κ, r : ℝ`. -/
theorem radialCurvatureRatioMax_pos (κ r : ℝ) : 0 < radialCurvatureRatioMax κ r :=
  zero_lt_one.trans_le (one_le_radialCurvatureRatioMax κ r)

/-- Upper bound on `curvatureSine κ r / r` by `radialCurvatureRatioMax κ r`. -/
theorem curvatureSine_div_le_radialCurvatureRatioMax (κ r : ℝ) :
    curvatureSine κ r / r ≤ radialCurvatureRatioMax κ r := by
  rw [radialCurvatureRatioMax_def]
  exact le_max_right _ _

/-- For `0 ≤ κ` and `0 ≤ r`, `radialCurvatureRatioMax κ r = 1`. -/
theorem radialCurvatureRatioMax_eq_one_of_nonneg {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) :
    radialCurvatureRatioMax κ r = 1 := by
  rw [radialCurvatureRatioMax_def, max_eq_left_iff]
  rcases hr.eq_or_lt with rfl | hr0
  · simp
  · rw [div_le_one hr0]
    exact curvatureSine_le_of_nonneg hκ hr

/-- For `κ ≤ 0` and `0 < r`, `radialCurvatureRatioMax κ r = curvatureSine κ r / r`. -/
theorem radialCurvatureRatioMax_eq_div_of_nonpos {κ r : ℝ} (hκ : κ ≤ 0) (hr : 0 < r) :
    radialCurvatureRatioMax κ r = curvatureSine κ r / r := by
  rw [radialCurvatureRatioMax_def, max_eq_right_iff]
  have hle : curvatureSine 0 r ≤ curvatureSine κ r :=
    curvatureSine_antitone_kappa hκ hr.le (fun h ↦ absurd h (lt_irrefl 0))
  simpa [curvatureSine_zero_left, le_div_iff₀ hr] using hle

/-- Value of `radialCurvatureRatioMin κ 0` (reflecting totalized `0 / 0 = 0`). -/
@[simp]
theorem radialCurvatureRatioMin_zero_right (κ : ℝ) : radialCurvatureRatioMin κ 0 = 0 := by
  simp [radialCurvatureRatioMin_def]

/-- Value of `radialCurvatureRatioMin 0 r` for `r ≠ 0`. -/
@[simp]
theorem radialCurvatureRatioMin_zero_left {r : ℝ} (hr : r ≠ 0) :
    radialCurvatureRatioMin 0 r = 1 := by
  simp [radialCurvatureRatioMin_def, div_self hr]

/-- `radialCurvatureRatioMin κ r` is always at most `1`. -/
theorem radialCurvatureRatioMin_le_one (κ r : ℝ) : radialCurvatureRatioMin κ r ≤ 1 := by
  rw [radialCurvatureRatioMin_def]
  exact min_le_left _ _

/-- Lower bound on `curvatureSine κ r / r` by `radialCurvatureRatioMin κ r`. -/
theorem radialCurvatureRatioMin_le_curvatureSine_div (κ r : ℝ) :
    radialCurvatureRatioMin κ r ≤ curvatureSine κ r / r := by
  rw [radialCurvatureRatioMin_def]
  exact min_le_right _ _

/-- `radialCurvatureRatioMin κ r` is nonnegative for `0 ≤ r` up to `curvatureFirstZero κ`. -/
theorem radialCurvatureRatioMin_nonneg {κ r : ℝ} (hr : 0 ≤ r)
    (hbound : 0 < κ → r ≤ Real.pi / Real.sqrt κ) :
    0 ≤ radialCurvatureRatioMin κ r := by
  rw [radialCurvatureRatioMin_def, le_min_iff]
  refine ⟨zero_le_one, ?_⟩
  rcases hr.eq_or_lt with rfl | hr0
  · simp
  · refine div_nonneg ?_ hr0.le
    rcases le_or_gt κ 0 with hκ | hκ
    · exact (TauCeti.curvatureSine_pos hr0 fun h ↦ absurd h hκ.not_gt).le
    · rcases (hbound hκ).eq_or_lt with rfl | hlt
      · rw [curvatureSine_of_pos hκ, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hκ).ne',
          Real.sin_pi, zero_div]
      · exact (TauCeti.curvatureSine_pos hr0 fun _ ↦ hlt).le

/-- `radialCurvatureRatioMin κ r` is strictly positive for `0 < r` strictly before
`curvatureFirstZero κ`. -/
theorem radialCurvatureRatioMin_pos {κ r : ℝ} (hr : 0 < r)
    (hbound : 0 < κ → r < Real.pi / Real.sqrt κ) :
    0 < radialCurvatureRatioMin κ r := by
  rw [radialCurvatureRatioMin_def, lt_min_iff]
  exact ⟨zero_lt_one, div_pos (TauCeti.curvatureSine_pos hr hbound) hr⟩

/-- For `κ ≤ 0` and `0 < r`, `radialCurvatureRatioMin κ r = 1`. -/
theorem radialCurvatureRatioMin_eq_one_of_nonpos {κ r : ℝ} (hκ : κ ≤ 0) (hr : 0 < r) :
    radialCurvatureRatioMin κ r = 1 := by
  rw [radialCurvatureRatioMin_def, min_eq_left_iff]
  have hle : curvatureSine 0 r ≤ curvatureSine κ r :=
    curvatureSine_antitone_kappa hκ hr.le (fun h ↦ absurd h (lt_irrefl 0))
  simpa [curvatureSine_zero_left, le_div_iff₀ hr] using hle

/-- For `0 ≤ κ` and `0 < r`, `radialCurvatureRatioMin κ r = curvatureSine κ r / r`. -/
theorem radialCurvatureRatioMin_eq_div_of_nonneg {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r) :
    radialCurvatureRatioMin κ r = curvatureSine κ r / r := by
  rw [radialCurvatureRatioMin_def, min_eq_right_iff, div_le_one hr]
  exact curvatureSine_le_of_nonneg hκ hr.le

end RadialRatio

end Riemannian
