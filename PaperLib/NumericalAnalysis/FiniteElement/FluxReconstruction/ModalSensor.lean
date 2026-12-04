module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Persson–Peraire Modal Discontinuity Sensors and Smooth Adaptation Switches

Reusable mathematical infrastructure for modal discontinuity sensing and smooth adaptive
parameter modulation in Discontinuous Galerkin (DG) and Flux Reconstruction (FR) schemes:

1. **Modal energy truncation ratio (`S_e`) and logarithmic indicator (`s_e`)**:
   `modalSensorRatio`, `modalLogIndicator`, and `modalRefThreshold` (`s_0 = -4 log₁₀ p`), with
   unit-interval bounds `modalSensorRatio_nonneg` and `modalSensorRatio_le_one`.
2. **Smooth Persson–Peraire ramp switch (`ε`) and adaptive FR parameter (`c_sensor`)**:
   `modalSmoothSwitch` and `adaptiveFRParam`, proving `[0, 1]` range bounds
   (`modalSmoothSwitch_nonneg`, `modalSmoothSwitch_le_one`, `modalSmoothSwitch_mem_Icc`),
   `[0, c_+]` parameter bounds (`adaptiveFRParam_mem_Icc`), pure DG (`0`) and full FR (`c_+`)
   regime recovery (`adaptiveFRParam_eq_zero_of_le`, `adaptiveFRParam_eq_self_of_ge`),
   monotonicity (`monotone_modalSmoothSwitch`), exact derivative on all of `ℝ`
   (`hasDerivAt_modalSmoothSwitch`), and global `C^1` smoothness
   (`continuous_deriv_modalSmoothSwitch`).

## Main declarations

- `PaperLib.NumericalAnalysis.FluxReconstruction.modalSensorRatio`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.modalSensorRatio_nonneg`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.modalSensorRatio_le_one`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.modalLogIndicator`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.modalRefThreshold`.
- `PaperLib.NumericalAnalysis.FluxReconstruction.modalSmoothSwitch`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.adaptiveFRParam`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.modalSmoothSwitch_nonneg`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.modalSmoothSwitch_le_one`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.modalSmoothSwitch_mem_Icc`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.adaptiveFRParam_mem_Icc`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.adaptiveFRParam_eq_zero_of_le`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.adaptiveFRParam_eq_self_of_ge`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.monotone_modalSmoothSwitch`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.hasDerivAt_modalSmoothSwitch`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.continuous_deriv_modalSmoothSwitch`.
-/

public section

namespace PaperLib.NumericalAnalysis.FluxReconstruction

/-! ### 1. Modal Energy Truncation Ratio and Logarithmic Sensor Indicator -/

section SensorRatio

/-- Persson–Peraire modal energy truncation ratio
`S_e = (∑_{m ∈ highModes} û_m² ‖ψ_m‖²) / (∑_m û_m² ‖ψ_m‖²)` measuring the fraction of modal
energy carried by the highest-order modes `highModes`. -/
noncomputable def modalSensorRatio {N : ℕ} (highModes : Finset (Fin N))
    (uHat normSq : Fin N → ℝ) : ℝ :=
  (∑ m ∈ highModes, uHat m ^ 2 * normSq m) / (∑ m : Fin N, uHat m ^ 2 * normSq m)

theorem modalSensorRatio_def {N : ℕ} (highModes : Finset (Fin N)) (uHat normSq : Fin N → ℝ) :
    modalSensorRatio highModes uHat normSq =
      (∑ m ∈ highModes, uHat m ^ 2 * normSq m) / (∑ m : Fin N, uHat m ^ 2 * normSq m) := by
  unfold modalSensorRatio; rfl

@[grind =]
theorem modalSensorRatio_apply {N : ℕ} (highModes : Finset (Fin N)) (uHat normSq : Fin N → ℝ) :
    modalSensorRatio highModes uHat normSq =
      (∑ m ∈ highModes, uHat m ^ 2 * normSq m) / (∑ m : Fin N, uHat m ^ 2 * normSq m) := by
  unfold modalSensorRatio; rfl

/-- Nonnegativity `0 ≤ S_e` whenever basis squared norms `normSq m` are nonnegative. -/
theorem modalSensorRatio_nonneg {N : ℕ} (highModes : Finset (Fin N)) (uHat : Fin N → ℝ)
    {normSq : Fin N → ℝ} (hnorm : ∀ m, 0 ≤ normSq m) :
    0 ≤ modalSensorRatio highModes uHat normSq := by
  rw [modalSensorRatio_apply]
  refine div_nonneg ?_ ?_
  · exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (sq_nonneg _) (hnorm m)
  · exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (sq_nonneg _) (hnorm m)

/-- Unit upper bound `S_e ≤ 1` whenever basis squared norms `normSq m` are nonnegative. -/
theorem modalSensorRatio_le_one {N : ℕ} (highModes : Finset (Fin N)) (uHat : Fin N → ℝ)
    {normSq : Fin N → ℝ} (hnorm : ∀ m, 0 ≤ normSq m) :
    modalSensorRatio highModes uHat normSq ≤ 1 := by
  rw [modalSensorRatio_apply]
  have hden : 0 ≤ ∑ m : Fin N, uHat m ^ 2 * normSq m :=
    Finset.sum_nonneg fun m _ ↦ mul_nonneg (sq_nonneg _) (hnorm m)
  rcases hden.eq_or_lt with h0 | hpos
  · simp [← h0]
  · rw [div_le_one hpos]
    exact Finset.sum_le_univ_sum_of_nonneg fun m ↦ mul_nonneg (sq_nonneg _) (hnorm m)

/-- Logarithmic modal discontinuity indicator `s_e = log₁₀ S_e`. -/
noncomputable def modalLogIndicator (Se : ℝ) : ℝ :=
  Real.log Se / Real.log 10

theorem modalLogIndicator_def (Se : ℝ) :
    modalLogIndicator Se = Real.log Se / Real.log 10 := by
  unfold modalLogIndicator; rfl

@[grind =]
theorem modalLogIndicator_apply (Se : ℝ) :
    modalLogIndicator Se = Real.log Se / Real.log 10 := by
  unfold modalLogIndicator; rfl

/-- Reference threshold `s_0 = -4 log₁₀ p` for polynomial degree `p : ℕ`. -/
noncomputable def modalRefThreshold (p : ℕ) : ℝ :=
  -4 * (Real.log p / Real.log 10)

theorem modalRefThreshold_def (p : ℕ) :
    modalRefThreshold p = -4 * (Real.log p / Real.log 10) := by
  unfold modalRefThreshold; rfl

@[grind =]
theorem modalRefThreshold_apply (p : ℕ) :
    modalRefThreshold p = -4 * (Real.log p / Real.log 10) := by
  unfold modalRefThreshold; rfl

end SensorRatio

/-! ### 2. Smooth Persson–Peraire Ramp Switch and Adaptive FR Parameter -/

section SmoothSwitch

/-- Smooth Persson–Peraire ramp switch `ε(s_e) ∈ [0, 1]` centered at `s_0` with half-width `κ`:
`0` for `s_e ≤ s_0 - κ`, `(1 + sin(π (s_e - s_0) / (2 κ))) / 2` on `(s_0 - κ, s_0 + κ]`, and
`1` for `s_0 + κ < s_e`. -/
noncomputable def modalSmoothSwitch (s0 κ se : ℝ) : ℝ :=
  if se ≤ s0 - κ then 0
  else if se ≤ s0 + κ then (1 + Real.sin (Real.pi * (se - s0) / (2 * κ))) / 2
  else 1

theorem modalSmoothSwitch_def (s0 κ : ℝ) :
    modalSmoothSwitch s0 κ = fun se ↦
      if se ≤ s0 - κ then 0
      else if se ≤ s0 + κ then (1 + Real.sin (Real.pi * (se - s0) / (2 * κ))) / 2
      else 1 := by
  unfold modalSmoothSwitch; rfl

@[grind =]
theorem modalSmoothSwitch_apply (s0 κ se : ℝ) :
    modalSmoothSwitch s0 κ se =
      if se ≤ s0 - κ then 0
      else if se ≤ s0 + κ then (1 + Real.sin (Real.pi * (se - s0) / (2 * κ))) / 2
      else 1 := by
  unfold modalSmoothSwitch; rfl

/-- Adaptive flux reconstruction filter parameter `c_sensor = ε(s_e) * c_+`. -/
noncomputable def adaptiveFRParam (s0 κ cPlus se : ℝ) : ℝ :=
  modalSmoothSwitch s0 κ se * cPlus

theorem adaptiveFRParam_def (s0 κ cPlus : ℝ) :
    adaptiveFRParam s0 κ cPlus = fun se ↦ modalSmoothSwitch s0 κ se * cPlus := by
  unfold adaptiveFRParam; rfl

@[grind =]
theorem adaptiveFRParam_apply (s0 κ cPlus se : ℝ) :
    adaptiveFRParam s0 κ cPlus se = modalSmoothSwitch s0 κ se * cPlus := by
  unfold adaptiveFRParam; rfl

/-- Nonnegativity `0 ≤ modalSmoothSwitch s0 κ se` for all `s0, κ, se : ℝ`. -/
theorem modalSmoothSwitch_nonneg (s0 κ se : ℝ) : 0 ≤ modalSmoothSwitch s0 κ se := by
  rw [modalSmoothSwitch_apply]
  split_ifs
  · exact le_rfl
  · linarith [Real.neg_one_le_sin (Real.pi * (se - s0) / (2 * κ))]
  · exact zero_le_one

/-- Upper bound `modalSmoothSwitch s0 κ se ≤ 1` for all `s0, κ, se : ℝ`. -/
theorem modalSmoothSwitch_le_one (s0 κ se : ℝ) : modalSmoothSwitch s0 κ se ≤ 1 := by
  rw [modalSmoothSwitch_apply]
  split_ifs
  · exact zero_le_one
  · linarith [Real.sin_le_one (Real.pi * (se - s0) / (2 * κ))]
  · exact le_rfl

/-- Unit-interval membership `modalSmoothSwitch s0 κ se ∈ [0, 1]`. -/
theorem modalSmoothSwitch_mem_Icc (s0 κ se : ℝ) :
    modalSmoothSwitch s0 κ se ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨modalSmoothSwitch_nonneg s0 κ se, modalSmoothSwitch_le_one s0 κ se⟩

/-- Range guarantee `c_sensor ∈ [0, c_+]` for `c_+ ≥ 0`. -/
theorem adaptiveFRParam_mem_Icc {cPlus : ℝ} (hc : 0 ≤ cPlus) (s0 κ se : ℝ) :
    adaptiveFRParam s0 κ cPlus se ∈ Set.Icc (0 : ℝ) cPlus := by
  rw [adaptiveFRParam_apply, Set.mem_Icc]
  exact ⟨mul_nonneg (modalSmoothSwitch_nonneg s0 κ se) hc,
    mul_le_of_le_one_left hc (modalSmoothSwitch_le_one s0 κ se)⟩

/-- Pure DG recovery `c_sensor = 0` below the lower threshold `se ≤ s0 - κ`. -/
theorem adaptiveFRParam_eq_zero_of_le {s0 κ se : ℝ} (hse : se ≤ s0 - κ) (cPlus : ℝ) :
    adaptiveFRParam s0 κ cPlus se = 0 := by
  simp [adaptiveFRParam_apply, modalSmoothSwitch_apply, hse]

/-- Full ESFR recovery `c_sensor = c_+` above the upper threshold `s0 + κ ≤ se` when `0 < κ`. -/
theorem adaptiveFRParam_eq_self_of_ge {s0 κ se : ℝ} (hκ : 0 < κ) (hse : s0 + κ ≤ se)
    (cPlus : ℝ) : adaptiveFRParam s0 κ cPlus se = cPlus := by
  rw [adaptiveFRParam_apply, modalSmoothSwitch_apply]
  have hnot1 : ¬ se ≤ s0 - κ := by linarith
  simp only [hnot1, ↓reduceIte]
  rcases hse.eq_or_lt with heq | hlt
  · have hle : se ≤ s0 + κ := heq.symm.le
    have harg : Real.pi * (se - s0) / (2 * κ) = Real.pi / 2 := by
      have hsub : se - s0 = κ := by linarith
      rw [hsub]
      field_simp [hκ.ne']
    simp only [hle, ↓reduceIte, harg, Real.sin_pi_div_two]
    ring
  · have hnot2 : ¬ se ≤ s0 + κ := not_le_of_gt hlt
    simp only [hnot2, ↓reduceIte, one_mul]

private lemma sin_arg_mem_Icc {s0 κ se : ℝ} (hκ : 0 < κ)
    (h1 : s0 - κ ≤ se) (h2 : se ≤ s0 + κ) :
    Real.pi * (se - s0) / (2 * κ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlow : -(Real.pi / 2) * (2 * κ) ≤ Real.pi * (se - s0) := by nlinarith
  have hhigh : Real.pi * (se - s0) ≤ (Real.pi / 2) * (2 * κ) := by nlinarith
  exact ⟨(le_div_iff₀ (by positivity)).2 hlow, (div_le_iff₀ (by positivity)).2 hhigh⟩

/-- Monotonicity of `modalSmoothSwitch s0 κ` on `ℝ` for every `κ > 0`. -/
theorem monotone_modalSmoothSwitch {s0 κ : ℝ} (hκ : 0 < κ) :
    Monotone (modalSmoothSwitch s0 κ) := by
  intro a b hab
  rw [modalSmoothSwitch_apply, modalSmoothSwitch_apply]
  by_cases ha1 : a ≤ s0 - κ <;> by_cases ha2 : a ≤ s0 + κ <;>
    by_cases hb1 : b ≤ s0 - κ <;> by_cases hb2 : b ≤ s0 + κ <;>
    simp only [ha1, ha2, hb1, hb2, ↓reduceIte]
  all_goals try exact le_rfl
  all_goals try exact zero_le_one
  all_goals try (exfalso; linarith)
  · linarith [Real.neg_one_le_sin (Real.pi * (b - s0) / (2 * κ))]
  · have hsin : Real.sin (Real.pi * (a - s0) / (2 * κ)) ≤
        Real.sin (Real.pi * (b - s0) / (2 * κ)) := by
      refine Real.strictMonoOn_sin.monotoneOn
        (sin_arg_mem_Icc hκ (by linarith) ha2)
        (sin_arg_mem_Icc hκ (by linarith) hb2) ?_
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le)
        (by positivity)
    linarith
  · linarith [Real.sin_le_one (Real.pi * (a - s0) / (2 * κ))]

private noncomputable def innerRamp (s0 κ se : ℝ) : ℝ :=
  (1 + Real.sin (Real.pi * (se - s0) / (2 * κ))) / 2

private lemma hasDerivAt_innerRamp (s0 κ se : ℝ) :
    HasDerivAt (innerRamp s0 κ)
      (Real.pi / (4 * κ) * Real.cos (Real.pi * (se - s0) / (2 * κ))) se := by
  have hlin : HasDerivAt (fun x : ℝ ↦ Real.pi * (x - s0) / (2 * κ))
      (Real.pi / (2 * κ)) se := by
    have hsub : HasDerivAt (fun x : ℝ ↦ x - s0) 1 se := (hasDerivAt_id se).sub_const s0
    exact ((hsub.const_mul Real.pi).div_const (2 * κ)).congr_deriv (by ring)
  have hsin := (Real.hasDerivAt_sin (Real.pi * (se - s0) / (2 * κ))).comp se hlin
  have hadd := (hsin.const_add 1).div_const 2
  refine hadd.congr_deriv ?_
  ring

private lemma innerRamp_eq_zero_at_left {s0 κ : ℝ} (hκ : 0 < κ) :
    innerRamp s0 κ (s0 - κ) = 0 := by
  have harg : Real.pi * ((s0 - κ) - s0) / (2 * κ) = -(Real.pi / 2) := by
    calc Real.pi * ((s0 - κ) - s0) / (2 * κ)
        = (-(Real.pi / 2)) * (κ / κ) := by ring
      _ = -(Real.pi / 2) * 1 := by rw [div_self hκ.ne']
      _ = -(Real.pi / 2) := mul_one _
  rw [innerRamp, harg, Real.sin_neg, Real.sin_pi_div_two]
  ring

private lemma innerRamp_eq_one_at_right {s0 κ : ℝ} (hκ : 0 < κ) :
    innerRamp s0 κ (s0 + κ) = 1 := by
  have harg : Real.pi * ((s0 + κ) - s0) / (2 * κ) = Real.pi / 2 := by
    calc Real.pi * ((s0 + κ) - s0) / (2 * κ)
        = (Real.pi / 2) * (κ / κ) := by ring
      _ = (Real.pi / 2) * 1 := by rw [div_self hκ.ne']
      _ = Real.pi / 2 := mul_one _
  rw [innerRamp, harg, Real.sin_pi_div_two]
  ring

private lemma innerRamp_deriv_at_left {s0 κ : ℝ} (hκ : 0 < κ) :
    Real.pi / (4 * κ) * Real.cos (Real.pi * ((s0 - κ) - s0) / (2 * κ)) = 0 := by
  have harg : Real.pi * ((s0 - κ) - s0) / (2 * κ) = -(Real.pi / 2) := by
    calc Real.pi * ((s0 - κ) - s0) / (2 * κ)
        = (-(Real.pi / 2)) * (κ / κ) := by ring
      _ = -(Real.pi / 2) * 1 := by rw [div_self hκ.ne']
      _ = -(Real.pi / 2) := mul_one _
  rw [harg, Real.cos_neg, Real.cos_pi_div_two, mul_zero]

private lemma innerRamp_deriv_at_right {s0 κ : ℝ} (hκ : 0 < κ) :
    Real.pi / (4 * κ) * Real.cos (Real.pi * ((s0 + κ) - s0) / (2 * κ)) = 0 := by
  have harg : Real.pi * ((s0 + κ) - s0) / (2 * κ) = Real.pi / 2 := by
    calc Real.pi * ((s0 + κ) - s0) / (2 * κ)
        = (Real.pi / 2) * (κ / κ) := by ring
      _ = (Real.pi / 2) * 1 := by rw [div_self hκ.ne']
      _ = Real.pi / 2 := mul_one _
  rw [harg, Real.cos_pi_div_two, mul_zero]

private lemma hasDerivAt_piecewise_join {f g : ℝ → ℝ} {f' g' : ℝ → ℝ} {c : ℝ}
    (hf : HasDerivAt f (f' c) c) (hg : HasDerivAt g (g' c) c)
    (hval : f c = g c) (hder : f' c = g' c) :
    HasDerivAt (fun x ↦ if x ≤ c then f x else g x) (f' c) c := by
  rw [hasDerivAt_iff_tendsto]
  have hf' := Metric.tendsto_nhds_nhds.mp (hasDerivAt_iff_tendsto.mp hf)
  have hg' := Metric.tendsto_nhds_nhds.mp (hasDerivAt_iff_tendsto.mp hg)
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨δ1, hδ1, h1⟩ := hf' ε hε
  obtain ⟨δ2, hδ2, h2⟩ := hg' ε hε
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun x hdist ↦ ?_⟩
  by_cases hxc : x ≤ c
  · simp only [hxc, ↓reduceIte, le_refl]
    exact h1 (lt_of_lt_of_le hdist (min_le_left _ _))
  · simp only [hxc, ↓reduceIte, le_refl, hval, hder]
    exact h2 (lt_of_lt_of_le hdist (min_le_right _ _))

/-- Exact derivative of `modalSmoothSwitch s0 κ` at every point `se : ℝ` when `κ > 0`. -/
theorem hasDerivAt_modalSmoothSwitch {s0 κ : ℝ} (hκ : 0 < κ) (se : ℝ) :
    HasDerivAt (modalSmoothSwitch s0 κ)
      (if se ≤ s0 - κ then 0
       else if se ≤ s0 + κ then Real.pi / (4 * κ) * Real.cos (Real.pi * (se - s0) / (2 * κ))
       else 0) se := by
  let g : ℝ → ℝ := fun x ↦ if x ≤ s0 + κ then innerRamp s0 κ x else 1
  have hg_deriv : ∀ x : ℝ, HasDerivAt g
      (if x ≤ s0 + κ then Real.pi / (4 * κ) * Real.cos (Real.pi * (x - s0) / (2 * κ)) else 0)
      x := fun x ↦ by
    rcases lt_trichotomy x (s0 + κ) with hlt | rfl | hgt
    · have hle : x ≤ s0 + κ := hlt.le
      simp only [hle, ↓reduceIte]
      refine (hasDerivAt_innerRamp s0 κ x).congr_of_eventuallyEq ?_
      filter_upwards [eventually_le_nhds hlt] with y hy
      simp [g, hy]
    · simp only [le_refl, ↓reduceIte]
      exact hasDerivAt_piecewise_join
        (f' := fun y ↦ Real.pi / (4 * κ) * Real.cos (Real.pi * (y - s0) / (2 * κ)))
        (g' := fun _ ↦ 0)
        (hasDerivAt_innerRamp s0 κ (s0 + κ))
        (hasDerivAt_const (s0 + κ) (1 : ℝ)) (innerRamp_eq_one_at_right hκ)
        (innerRamp_deriv_at_right hκ)
    · have hnot : ¬ x ≤ s0 + κ := not_le_of_gt hgt
      simp only [hnot, ↓reduceIte]
      refine (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hgt] with y hy
      simp [g, not_le_of_gt hy]
  have hfun_eq : modalSmoothSwitch s0 κ = fun x ↦ if x ≤ s0 - κ then 0 else g x := by
    ext x
    simp [modalSmoothSwitch_apply, g, innerRamp]
  rw [hfun_eq]
  rcases lt_trichotomy se (s0 - κ) with hlt | rfl | hgt
  · have hle : se ≤ s0 - κ := hlt.le
    simp only [hle, ↓reduceIte]
    refine (hasDerivAt_const se (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_le_nhds hlt] with y hy
    simp [hy]
  · simp only [le_refl, ↓reduceIte]
    have hle : s0 - κ ≤ s0 + κ := by linarith
    exact hasDerivAt_piecewise_join
      (f' := fun _ ↦ 0)
      (g' := fun y ↦
        if y ≤ s0 + κ then Real.pi / (4 * κ) * Real.cos (Real.pi * (y - s0) / (2 * κ)) else 0)
      (hasDerivAt_const (s0 - κ) (0 : ℝ))
      (hg_deriv (s0 - κ))
      (by simp only [g, hle, ↓reduceIte, innerRamp_eq_zero_at_left hκ])
      (by simp only [hle, ↓reduceIte, innerRamp_deriv_at_left hκ])
  · have hnot : ¬ se ≤ s0 - κ := not_le_of_gt hgt
    simp only [hnot, ↓reduceIte]
    refine (hg_deriv se).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hgt] with y hy
    simp [not_le_of_gt hy]

private lemma eq_of_mem_frontier_Iic {c se : ℝ} (hmem : se ∈ frontier {x : ℝ | x ≤ c}) :
    se = c := by
  have hmem' : se ∈ frontier (Set.Iic c) := hmem
  have h1 : se ∈ Set.Iic c := by simpa only [frontier, isClosed_Iic.closure_eq] using hmem'.1
  have h2 : se ∉ Set.Iio c := by simpa only [frontier, interior_Iic] using hmem'.2
  rw [Set.mem_Iic] at h1
  rw [Set.mem_Iio] at h2
  exact le_antisymm h1 (not_lt.mp h2)

/-- Global `C^1` smoothness: `deriv (modalSmoothSwitch s0 κ)` is continuous on all of `ℝ` for
every `κ > 0`. -/
theorem continuous_deriv_modalSmoothSwitch {s0 κ : ℝ} (hκ : 0 < κ) :
    Continuous (deriv (modalSmoothSwitch s0 κ)) := by
  have hder : deriv (modalSmoothSwitch s0 κ) = fun se ↦
      if se ≤ s0 - κ then 0
      else if se ≤ s0 + κ then Real.pi / (4 * κ) * Real.cos (Real.pi * (se - s0) / (2 * κ))
      else 0 := by
    ext se
    exact (hasDerivAt_modalSmoothSwitch hκ se).deriv
  rw [hder]
  let dInner : ℝ → ℝ := fun se ↦ Real.pi / (4 * κ) * Real.cos (Real.pi * (se - s0) / (2 * κ))
  have hdInner_cont : Continuous dInner := by
    refine Continuous.mul continuous_const (Real.continuous_cos.comp ?_)
    exact (continuous_const.mul (continuous_id.sub continuous_const)).div_const _
  have hg_cont : Continuous (fun se ↦ if se ≤ s0 + κ then dInner se else 0) :=
    continuous_if (fun se hmem ↦ by
      rw [eq_of_mem_frontier_Iic hmem]
      exact innerRamp_deriv_at_right hκ) hdInner_cont.continuousOn continuous_const.continuousOn
  refine continuous_if (fun se hmem ↦ ?_) continuous_const.continuousOn hg_cont.continuousOn
  rw [eq_of_mem_frontier_Iic hmem]
  have hle : s0 - κ ≤ s0 + κ := by linarith
  simp only [hle, ↓reduceIte, innerRamp_deriv_at_left hκ]

end SmoothSwitch

end PaperLib.NumericalAnalysis.FluxReconstruction
