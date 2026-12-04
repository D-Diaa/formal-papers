/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickCutoff

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Wolff Exponential Reduction from Approximate Logarithms

This module proves **Theorem A** (`hasBoundedUnitBezoutSolution_of_holo_log_approx`): given
`SmoothWickData δ ε`, a Schwarz-symmetric holomorphic unit `G` on `B(0, R')` (`R' > 1`), and a
uniformly bounded Schwarz-symmetric holomorphic logarithm `ℓ` of `f₁ / G` on `{‖f₂‖ < η}`, Wolff's
$L^1$ duality produces a uniformly bounded unit-Bézout solution in `HInftyRealSubalg`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter Function Metric
open scoped ComplexConjugate Topology ENNReal NNReal

namespace Complex.WickLog

open Complex.WickMontel Complex.WickDbar Complex.WickCarleson Complex.WickWolff Complex.WickReduce
open Complex.WickCutoff

/-! ### Part 3: Theorem A — Wolff Exponential Reduction -/

private def wolffMW (δ η C₁ M : ℝ) : ℝ :=
  let c1 : ℝ := 32 / (5 * η ^ 2)
  let c2 : ℝ := 3840 / (25 * η ^ 4)
  let A₁ : ℝ := c1 ^ 2 * M ^ 2 * (50 * Real.pi)
  let k1 : ℝ := c1 * (2 / δ) ^ 2 / 2
  let k2 : ℝ := c2 * M + c1
  let k3 : ℝ := c1 * C₁ ^ 2 / 2
  let A₂ : ℝ := (k1 + k2 + k3 * C₁ ^ 2) * (50 * Real.pi)
  (2 * Real.pi + (2 * A₁ + A₂) * carlesonConstReal) / Real.pi

/-- Explicit norm bound produced by Theorem A
(`hasBoundedUnitBezoutSolution_of_holo_log_approx`). -/
def wolffApproxBezoutBound (δ η C₁ M : ℝ) : ℝ :=
  let c1 : ℝ := 32 / (5 * η ^ 2)
  let c2 : ℝ := 3840 / (25 * η ^ 4)
  let A₁ : ℝ := c1 ^ 2 * M ^ 2 * (50 * Real.pi)
  let k1 : ℝ := c1 * (2 / δ) ^ 2 / 2
  let k2 : ℝ := c2 * M + c1
  let k3 : ℝ := c1 * C₁ ^ 2 / 2
  let A₂ : ℝ := (k1 + k2 + k3 * C₁ ^ 2) * (50 * Real.pi)
  let MW : ℝ := (2 * Real.pi + (2 * A₁ + A₂) * carlesonConstReal) / Real.pi
  let U : ℝ := C₁ * Real.exp (M + MW)
  max U (max (MW * Real.exp MW) ((U + 1) / (η / 2))) * U

private lemma expRem_zero_eq : expRem 0 = 1 := by
  simpa using expRem_eq_integral 0

private lemma expRem_div_eq {z a b : ℂ} (ha : a ≠ 0) :
    (z * cexp (a * b) - z) / a = z * b * expRem (-(a * b)) := by
  have hm := expRem_mul (-(a * b))
  rw [neg_neg] at hm
  field_simp [ha]
  linear_combination z * hm

private lemma measurable_indicator_continuousOn_isOpen {s : Set ℂ} (hs : IsOpen s)
    {f : ℂ → ℝ≥0∞} (hf : ContinuousOn f s) : Measurable (s.indicator f) := by
  refine measurable_of_isOpen fun U hU ↦ ?_
  by_cases h0 : (0 : ℝ≥0∞) ∈ U
  · have hpre : (s.indicator f) ⁻¹' U = (s ∩ f ⁻¹' U) ∪ sᶜ := by
      ext z
      by_cases hz : z ∈ s <;> simp [hz, h0]
    rw [hpre]
    exact (hf.isOpen_inter_preimage hs hU).measurableSet.union hs.measurableSet.compl
  · have hpre : (s.indicator f) ⁻¹' U = s ∩ f ⁻¹' U := by
      ext z
      by_cases hz : z ∈ s <;> simp [hz, h0]
    rw [hpre]
    exact (hf.isOpen_inter_preimage hs hU).measurableSet

private lemma isDiscCarlesonWith_three_derivs
    {R₁ R₂ R₃ k₁ k₂ k₃ : ℝ} {C₁ C₂ C₃ : ℝ≥0} {f₁ f₂ f₃ g : ℂ → ℂ}
    (hR₁ : 1 < R₁) (hR₂ : 1 < R₂) (hR₃ : 1 < R₃)
    (hf₁ : DifferentiableOn ℂ f₁ (ball (0 : ℂ) R₁))
    (hf₂ : DifferentiableOn ℂ f₂ (ball (0 : ℂ) R₂))
    (hf₃ : DifferentiableOn ℂ f₃ (ball (0 : ℂ) R₃))
    (hLP₁ : IsDiscCarlesonWith C₁ ((ball (0 : ℂ) 1).indicator
      (fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) * ‖deriv f₁ z‖ ^ 2))))
    (hLP₂ : IsDiscCarlesonWith C₂ ((ball (0 : ℂ) 1).indicator
      (fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) * ‖deriv f₂ z‖ ^ 2))))
    (hLP₃ : IsDiscCarlesonWith C₃ ((ball (0 : ℂ) 1).indicator
      (fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) * ‖deriv f₃ z‖ ^ 2))))
    (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hk₃ : 0 ≤ k₃)
    (hg : ∀ z ∈ ball (0 : ℂ) 1,
      ‖g z‖ ≤ k₁ * ‖deriv f₁ z‖ ^ 2 + k₂ * ‖deriv f₂ z‖ ^ 2 + k₃ * ‖deriv f₃ z‖ ^ 2) :
    IsDiscCarlesonWith (⟨k₁, hk₁⟩ * C₁ + ⟨k₂, hk₂⟩ * C₂ + ⟨k₃, hk₃⟩ * C₃)
      ((ball (0 : ℂ) 1).indicator (fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) * ‖g z‖))) := by
  have hm_ind : ∀ {f : ℂ → ℂ} {R₀ : ℝ}, 1 < R₀ → DifferentiableOn ℂ f (ball (0 : ℂ) R₀) →
      Measurable ((ball (0 : ℂ) 1).indicator
        (fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) * ‖deriv f z‖ ^ 2))) := fun {f R₀} hR₀ hf ↦
    measurable_indicator_continuousOn_isOpen isOpen_ball
      (ENNReal.continuous_ofReal.comp_continuousOn
        ((continuousOn_const.sub (continuous_norm.pow 2).continuousOn).mul
          (((hf.deriv isOpen_ball).continuousOn.mono (ball_subset_ball hR₀.le)).norm.pow 2)))
  let k₁n : ℝ≥0 := ⟨k₁, hk₁⟩
  let k₂n : ℝ≥0 := ⟨k₂, hk₂⟩
  let k₃n : ℝ≥0 := ⟨k₃, hk₃⟩
  have h1 : IsDiscCarlesonWith (k₁n * C₁)
      (fun z ↦ (k₁n : ℝ≥0∞) * (ball (0 : ℂ) 1).indicator
        (fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) * ‖deriv f₁ z‖ ^ 2)) z) :=
    isDiscCarlesonWith_of_le_mul hLP₁ fun _ ↦ le_rfl
  have h2 : IsDiscCarlesonWith (k₂n * C₂)
      (fun z ↦ (k₂n : ℝ≥0∞) * (ball (0 : ℂ) 1).indicator
        (fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) * ‖deriv f₂ z‖ ^ 2)) z) :=
    isDiscCarlesonWith_of_le_mul hLP₂ fun _ ↦ le_rfl
  have h3 : IsDiscCarlesonWith (k₃n * C₃)
      (fun z ↦ (k₃n : ℝ≥0∞) * (ball (0 : ℂ) 1).indicator
        (fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) * ‖deriv f₃ z‖ ^ 2)) z) :=
    isDiscCarlesonWith_of_le_mul hLP₃ fun _ ↦ le_rfl
  have h12 := isDiscCarlesonWith_add h1 h2 ((hm_ind hR₁ hf₁).const_mul _)
    ((hm_ind hR₂ hf₂).const_mul _)
  have h123 := isDiscCarlesonWith_add h12 h3
    (((hm_ind hR₁ hf₁).const_mul _).add ((hm_ind hR₂ hf₂).const_mul _))
    ((hm_ind hR₃ hf₃).const_mul _)
  have hfin := isDiscCarlesonWith_of_le_mul (c := (1 : ℝ≥0))
    (w₁ := (ball (0 : ℂ) 1).indicator (fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) * ‖g z‖)))
    h123 fun z ↦ by
      rw [ENNReal.coe_one, one_mul]
      by_cases hz : z ∈ ball (0 : ℂ) 1
      · simp only [indicator_of_mem hz]
        have hpos : 0 ≤ 1 - ‖z‖ ^ 2 := by
          have hlt := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]
        have e1 : (k₁n : ℝ≥0∞) = ENNReal.ofReal k₁ := (ENNReal.ofReal_eq_coe_nnreal hk₁).symm
        have e2 : (k₂n : ℝ≥0∞) = ENNReal.ofReal k₂ := (ENNReal.ofReal_eq_coe_nnreal hk₂).symm
        have e3 : (k₃n : ℝ≥0∞) = ENNReal.ofReal k₃ := (ENNReal.ofReal_eq_coe_nnreal hk₃).symm
        rw [e1, e2, e3, ← ENNReal.ofReal_mul hk₁, ← ENNReal.ofReal_mul hk₂,
          ← ENNReal.ofReal_mul hk₃,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hmul := mul_le_mul_of_nonneg_left (hg z hz) hpos
        linarith only [hmul]
      · simp [indicator_of_notMem hz]
  rw [one_mul] at hfin
  exact hfin

private lemma eLpNorm_le_three_sum {f g₁ g₂ g₃ : UnitAddCircle → ℂ} {c₁ c₂ c₃ : ℝ}
    (hf : AEStronglyMeasurable f μT)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hpt : ∀ᵐ t ∂μT, ‖f t‖ ≤ c₁ * ‖g₁ t‖ + (c₂ * ‖g₂ t‖ + c₃ * ‖g₃ t‖)) :
    eLpNorm f 2 μT ≤
      ENNReal.ofReal c₁ * eLpNorm g₁ 2 μT +
        (ENNReal.ofReal c₂ * eLpNorm g₂ 2 μT + ENNReal.ofReal c₃ * eLpNorm g₃ 2 μT) := by
  have h1 : eLpNorm f 2 μT ≤
      eLpNorm (fun t ↦ c₁ * ‖g₁ t‖ + (c₂ * ‖g₂ t‖ + c₃ * ‖g₃ t‖)) 2 μT :=
    eLpNorm_mono_ae_real hf hpt
  have hsc : ∀ (c : ℝ) (hc : 0 ≤ c) (g : UnitAddCircle → ℂ),
      eLpNorm (fun t : UnitAddCircle ↦ c * ‖g t‖) 2 μT ≤
        ENNReal.ofReal c * eLpNorm g 2 μT := fun c hc g ↦ by
    have h := eLpNorm_const_smul c (fun t : UnitAddCircle ↦ ‖g t‖) (p := 2) (μ := μT)
    change eLpNorm (c • fun t : UnitAddCircle ↦ ‖g t‖) 2 μT ≤ ENNReal.ofReal c * eLpNorm g 2 μT
    rw [h, Real.eNorm_eq_ofReal hc]
    by_cases hg : AEStronglyMeasurable g μT
    · rw [eLpNorm_norm g hg]
    · by_cases hc0 : c = 0
      · simp [hc0]
      · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
        have htop : eLpNorm g 2 μT = ⊤ := by
          rw [eLpNorm]
          exact ite_eq_right (by simp [hg])
        rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcpos).ne']
        exact le_top
  refine h1.trans ?_
  have ha1 : eLpNorm (fun t ↦ c₁ * ‖g₁ t‖ + (c₂ * ‖g₂ t‖ + c₃ * ‖g₃ t‖)) 2 μT ≤
      eLpNorm (fun t ↦ c₁ * ‖g₁ t‖) 2 μT +
        eLpNorm (fun t ↦ c₂ * ‖g₂ t‖ + c₃ * ‖g₃ t‖) 2 μT :=
    eLpNorm_add_le one_le_two
  have ha2 : eLpNorm (fun t ↦ c₂ * ‖g₂ t‖ + c₃ * ‖g₃ t‖) 2 μT ≤
      eLpNorm (fun t ↦ c₂ * ‖g₂ t‖) 2 μT + eLpNorm (fun t ↦ c₃ * ‖g₃ t‖) 2 μT :=
    eLpNorm_add_le one_le_two
  exact ha1.trans ((add_le_add le_rfl ha2).trans
    (add_le_add (hsc c₁ hc₁ g₁) (add_le_add (hsc c₂ hc₂ g₂) (hsc c₃ hc₃ g₃))))

private lemma wolff_dbar_data_of_holo_log_approx
    {δ ε η C₁ M R' : ℝ} {f₁ f₂ G ℓ : ℂ → ℂ}
    (h : SmoothWickData δ ε f₁ f₂)
    (hη_pos : 0 < η) (hη_lt : η < δ / 2) (hC₁ : 1 ≤ C₁) (hM : 0 ≤ M) (hR' : 1 < R')
    (hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) R'))
    (hG_sym : ∀ z ∈ ball (0 : ℂ) R', conj (G (conj z)) = G z)
    (hG_bd : ∀ z ∈ closedBall (0 : ℂ) 1, C₁⁻¹ ≤ ‖G z‖ ∧ ‖G z‖ ≤ C₁)
    (hℓ_diff : DifferentiableOn ℂ ℓ {z ∈ ball (0 : ℂ) R' | ‖f₂ z‖ < η})
    (hℓ_sym : ∀ z ∈ ball (0 : ℂ) R', ‖f₂ z‖ < η → conj (ℓ (conj z)) = ℓ z)
    (hℓ_exp : ∀ z ∈ ball (0 : ℂ) R', ‖f₂ z‖ < η → cexp (ℓ z) = f₁ z / G z)
    (hℓ_bd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f₂ z‖ < η → ‖ℓ z‖ ≤ M) :
    ∃ (R'' : ℝ) (F₀ μ b : ℂ → ℂ) (φ : Lp ℂ 2 μT) (B_qual : ℝ),
      1 < R'' ∧
      ContDiffOn ℝ 1 F₀ (ball (0 : ℂ) R'') ∧
      (∀ z ∈ ball (0 : ℂ) R'', F₀ z ≠ 0) ∧
      (∀ z ∈ ball (0 : ℂ) R'', conj (F₀ (conj z)) = F₀ z) ∧
      (∀ z ∈ ball (0 : ℂ) R'', TauCeti.conjWirtingerDeriv F₀ z 1 = -(F₀ z * f₂ z * μ z)) ∧
      (∀ z ∈ ball (0 : ℂ) R'', ‖f₂ z‖ ≤ η / 2 → F₀ z = f₁ z) ∧
      (∀ z ∈ ball (0 : ℂ) R'', ‖f₂ z‖ < η / 2 → μ z = 0) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1,
        (C₁ * Real.exp M)⁻¹ ≤ ‖F₀ z‖ ∧ ‖F₀ z‖ ≤ C₁ * Real.exp M) ∧
      0 ≤ B_qual ∧ ContDiffOn ℝ 1 b (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, TauCeti.conjWirtingerDeriv b z 1 = μ z) ∧
      (∀ z ∈ ball (0 : ℂ) 1, conj (b (conj z)) = b z) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖b z‖ ≤ B_qual) ∧
      0 ≤ wolffMW δ η C₁ M ∧
      (∀ᵐ t ∂μT, ‖φ t‖ ≤ wolffMW δ η C₁ M) ∧
      Tendsto (fun r : ℝ ↦
        eLpNorm (fun t : UnitAddCircle ↦ b ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - φ t) 2 μT)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le hC₁
  have hδ_pos : 0 < δ := by linarith
  -- Unpack `SmoothWickData` and shrink to a common radius `R'' > 1`.
  obtain ⟨R, hR, hdiff₁, hdiff₂, hsym₁, hsym₂, hbd₁, hbd₂, hlow, _, _⟩ := h
  set R₁ : ℝ := min R R'
  have hR₁ : 1 < R₁ := lt_min hR hR'
  have hG_ne_cb : ∀ z ∈ closedBall (0 : ℂ) 1, G z ≠ 0 := fun z hz ↦
    norm_pos_iff.mp ((inv_pos.mpr hC₁_pos).trans_le (hG_bd z hz).1)
  have hG_open_ne : IsOpen {z ∈ ball (0 : ℂ) R₁ | G z ≠ 0} :=
    (hG_diff.mono (ball_subset_ball (min_le_right R R'))).continuousOn.isOpen_inter_preimage
      isOpen_ball isOpen_ne
  have hcb_sub_G : closedBall (0 : ℂ) 1 ⊆ {z ∈ ball (0 : ℂ) R₁ | G z ≠ 0} := fun z hz ↦
    ⟨closedBall_subset_ball hR₁ hz, hG_ne_cb z hz⟩
  have hlow_open : IsOpen {z ∈ ball (0 : ℂ) R₁ | (δ + 2 * η) / 2 < ‖f₁ z‖ + ‖f₂ z‖} :=
    (((hdiff₁.mono (ball_subset_ball (min_le_left R R'))).continuousOn.norm).add
      ((hdiff₂.mono (ball_subset_ball (min_le_left R R'))).continuousOn.norm)).isOpen_inter_preimage
      isOpen_ball isOpen_Ioi
  have hcb_sub_low : closedBall (0 : ℂ) 1 ⊆
      {z ∈ ball (0 : ℂ) R₁ | (δ + 2 * η) / 2 < ‖f₁ z‖ + ‖f₂ z‖} := fun z hz ↦
    ⟨closedBall_subset_ball hR₁ hz, by linarith [hlow z hz]⟩
  obtain ⟨rG, hrG_pos, hrG_sub⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hG_open_ne hcb_sub_G
  obtain ⟨rL, hrL_pos, hrL_sub⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hlow_open hcb_sub_low
  set R'' : ℝ := min R₁ (1 + min rG rL / 2)
  have hR'' : 1 < R'' := lt_min hR₁ (by linarith [lt_min hrG_pos hrL_pos])
  have hR''_R : R'' ≤ R := (min_le_left _ _).trans (min_le_left _ _)
  have hR''_R' : R'' ≤ R' := (min_le_left _ _).trans (min_le_right _ _)
  have hball_thick : ∀ z ∈ ball (0 : ℂ) R'',
      z ∈ thickening rG (closedBall (0 : ℂ) 1) ∧ z ∈ thickening rL (closedBall (0 : ℂ) 1) := by
    intro z hz
    have hnorm : ‖z‖ < 1 + min rG rL / 2 := (mem_ball_zero_iff.mp hz).trans_le (min_le_right _ _)
    have hinf_le : Metric.infDist z (closedBall (0 : ℂ) 1) ≤ max (‖z‖ - 1) 0 := by
      by_cases h1 : ‖z‖ ≤ 1
      · rw [Metric.infDist_zero_of_mem (mem_closedBall_zero_iff.mpr h1)]
        exact le_max_right _ _
      · push Not at h1
        have hpos : 0 < ‖z‖ := zero_lt_one.trans h1
        let w : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) * z
        have hw : w ∈ closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
        have hdist : dist z w = ‖z‖ - 1 := by
          rw [dist_eq_norm, show z - w = ((1 - ‖z‖⁻¹ : ℝ) : ℂ) * z by simp [w]; ring,
            norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ h1.le),
            sub_mul, one_mul, inv_mul_cancel₀ hpos.ne']
        exact (Metric.infDist_le_dist_of_mem hw).trans (by rw [hdist]; exact le_max_left _ _)
    have hmin_pos : 0 < min rG rL := lt_min hrG_pos hrL_pos
    have hltG : Metric.infDist z (closedBall (0 : ℂ) 1) < rG := by
      calc Metric.infDist z (closedBall (0 : ℂ) 1) ≤ max (‖z‖ - 1) 0 := hinf_le
        _ < min rG rL := max_lt (by linarith) hmin_pos
        _ ≤ rG := min_le_left _ _
    have hltL : Metric.infDist z (closedBall (0 : ℂ) 1) < rL := by
      calc Metric.infDist z (closedBall (0 : ℂ) 1) ≤ max (‖z‖ - 1) 0 := hinf_le
        _ < min rG rL := max_lt (by linarith) hmin_pos
        _ ≤ rL := min_le_right _ _
    exact ⟨(mem_thickening_iff_infDist_lt (nonempty_closedBall.mpr zero_le_one)).mpr hltG,
      (mem_thickening_iff_infDist_lt (nonempty_closedBall.mpr zero_le_one)).mpr hltL⟩
  have hG_ne'' : ∀ z ∈ ball (0 : ℂ) R'', G z ≠ 0 := fun z hz ↦ (hrG_sub (hball_thick z hz).1).2
  have hf₁_ne'' : ∀ z ∈ ball (0 : ℂ) R'', ‖f₂ z‖ < η → f₁ z ≠ 0 := fun z hz hlt ↦ by
    have hsum := (hrL_sub (hball_thick z hz).2).2
    exact norm_pos_iff.mp (by linarith)
  -- Define scaled $C^2$ cutoff `ψ t = quinticStep ((t - η²/4) / (5 η²/16))`.
  set a : ℝ := η ^ 2 / 4
  set d_ab : ℝ := 5 * η ^ 2 / 16
  have hd_ab : 0 < d_ab := by positivity
  let ψ : ℝ → ℝ := fun t ↦ quinticStep ((t - a) / d_ab)
  let ψ' : ℝ → ℝ := fun t ↦ quinticStepDeriv ((t - a) / d_ab) / d_ab
  let ψ'' : ℝ → ℝ := fun t ↦ quinticStepDeriv2 ((t - a) / d_ab) / d_ab ^ 2
  have hψ_hasDeriv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ (x - a) / d_ab) (1 / d_ab) t := by
      simpa using ((hasDerivAt_id t).sub_const a).div_const d_ab
    have hc : HasDerivAt (quinticStep ∘ fun x : ℝ ↦ (x - a) / d_ab)
        (quinticStepDeriv ((t - a) / d_ab) * (1 / d_ab)) t :=
      (hasDerivAt_quinticStep ((t - a) / d_ab)).comp t hlin
    have hval : quinticStepDeriv ((t - a) / d_ab) * (1 / d_ab) = ψ' t := by
      dsimp only [ψ']; ring
    rwa [hval] at hc
  have hψ'_hasDeriv : ∀ t : ℝ, HasDerivAt ψ' (ψ'' t) t := fun t ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ (x - a) / d_ab) (1 / d_ab) t := by
      simpa using ((hasDerivAt_id t).sub_const a).div_const d_ab
    have hc : HasDerivAt (fun x : ℝ ↦ (quinticStepDeriv ∘ fun y : ℝ ↦ (y - a) / d_ab) x / d_ab)
        ((quinticStepDeriv2 ((t - a) / d_ab) * (1 / d_ab)) / d_ab) t :=
      ((hasDerivAt_quinticStepDeriv ((t - a) / d_ab)).comp t hlin).div_const d_ab
    have hval : (quinticStepDeriv2 ((t - a) / d_ab) * (1 / d_ab)) / d_ab = ψ'' t := by
      dsimp only [ψ'']; ring
    rwa [hval] at hc
  have hψ_c2 : ContDiff ℝ 2 ψ :=
    contDiff_quinticStep.comp ((contDiff_id.sub contDiff_const).div_const d_ab)
  have hψ'_c1 : ContDiff ℝ 1 ψ' :=
    (contDiff_quinticStepDeriv.comp
      ((contDiff_id.sub contDiff_const).div_const d_ab)).div_const d_ab
  have hψ_one : ∀ t : ℝ, t ≤ η ^ 2 / 4 → ψ t = 1 := fun t ht ↦
    quinticStep_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by dsimp [a]; linarith) hd_ab.le)
  have hψ_zero : ∀ t : ℝ, 9 * η ^ 2 / 16 ≤ t → ψ t = 0 := fun t ht ↦ by
    apply quinticStep_of_one_le
    rw [one_le_div hd_ab]; dsimp [a, d_ab]; linarith
  have hψ'_zero_low : ∀ t : ℝ, t ≤ η ^ 2 / 4 → ψ' t = 0 := fun t ht ↦ by
    dsimp only [ψ']
    rw [quinticStepDeriv_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by dsimp [a]; linarith) hd_ab.le), zero_div]
  have hψ'_zero_high : ∀ t : ℝ, 9 * η ^ 2 / 16 ≤ t → ψ' t = 0 := fun t ht ↦ by
    dsimp only [ψ']
    rw [quinticStepDeriv_of_one_le
      ((one_le_div hd_ab).mpr (by dsimp [a, d_ab]; linarith)), zero_div]
  have hψ'_bd : ∀ t : ℝ, |ψ' t| ≤ 32 / (5 * η ^ 2) := fun t ↦ by
    dsimp only [ψ']
    rw [abs_div, abs_of_pos hd_ab]
    calc |quinticStepDeriv ((t - a) / d_ab)| / d_ab
        ≤ 2 / d_ab := div_le_div_of_nonneg_right (abs_quinticStepDeriv_le _) hd_ab.le
      _ = 32 / (5 * η ^ 2) := by dsimp [d_ab]; field_simp; ring
  have hψ''_bd : ∀ t : ℝ, |ψ'' t| ≤ 3840 / (25 * η ^ 4) := fun t ↦ by
    dsimp only [ψ'']
    rw [abs_div, abs_of_pos (pow_pos hd_ab 2)]
    calc |quinticStepDeriv2 ((t - a) / d_ab)| / d_ab ^ 2
        ≤ 15 / d_ab ^ 2 := div_le_div_of_nonneg_right (abs_quinticStepDeriv2_le _) (sq_nonneg _)
      _ = 3840 / (25 * η ^ 4) := by dsimp [d_ab]; field_simp; ring
  -- Define `F₀` and `μ` on `ℂ`.
  let U : Set ℂ := {z ∈ ball (0 : ℂ) R'' | ‖f₂ z‖ < η}
  let V : Set ℂ := {z ∈ ball (0 : ℂ) R'' | 3 * η / 4 < ‖f₂ z‖}
  have hU_open : IsOpen U :=
    ((hdiff₂.mono (ball_subset_ball hR''_R)).continuousOn.norm).isOpen_inter_preimage
      isOpen_ball isOpen_Iio
  have hV_open : IsOpen V :=
    ((hdiff₂.mono (ball_subset_ball hR''_R)).continuousOn.norm).isOpen_inter_preimage
      isOpen_ball isOpen_Ioi
  have hUV_cover : ∀ z ∈ ball (0 : ℂ) R'', z ∈ U ∨ z ∈ V := fun z hz ↦ by
    rcases lt_or_ge ‖f₂ z‖ η with hlt | hge
    · exact Or.inl ⟨hz, hlt⟩
    · exact Or.inr ⟨hz, by linarith⟩
  let F₀ : ℂ → ℂ := fun z ↦
    if ‖f₂ z‖ < η then G z * cexp ((ψ (‖f₂ z‖ ^ 2) : ℂ) * ℓ z) else G z
  let μ : ℂ → ℂ := fun z ↦
    if ‖f₂ z‖ < η then -(ψ' (‖f₂ z‖ ^ 2) : ℂ) * conj (deriv f₂ z) * ℓ z else 0
  have hF₀_eq_V : ∀ z ∈ V, F₀ z = G z := fun z hz ↦ by
    dsimp only [F₀]
    split_ifs with hlt
    · have hsq : 9 * η ^ 2 / 16 ≤ ‖f₂ z‖ ^ 2 := by nlinarith [hz.2]
      rw [hψ_zero _ hsq, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    · rfl
  have hμ_eq_V : ∀ z ∈ V, μ z = 0 := fun z hz ↦ by
    dsimp only [μ]
    split_ifs with hlt
    · have hsq : 9 * η ^ 2 / 16 ≤ ‖f₂ z‖ ^ 2 := by nlinarith [hz.2]
      rw [hψ'_zero_high _ hsq, Complex.ofReal_zero, neg_zero, zero_mul, zero_mul]
    · rfl
  have hF₀_match : ∀ z ∈ ball (0 : ℂ) R'', ‖f₂ z‖ ≤ η / 2 → F₀ z = f₁ z := fun z hz hle ↦ by
    have hlt : ‖f₂ z‖ < η := by linarith
    have hsq : ‖f₂ z‖ ^ 2 ≤ η ^ 2 / 4 := by nlinarith [norm_nonneg (f₂ z)]
    simp only [F₀, hlt, ↓reduceIte, hψ_one _ hsq, Complex.ofReal_one, one_mul,
      hℓ_exp z (ball_subset_ball hR''_R' hz) hlt, mul_div_cancel₀ _ (hG_ne'' z hz)]
  -- Regularity `C¹` of `F₀` and `μ` on `ball 0 R''`.
  have hf₂_c2 : ContDiffOn ℝ 2 f₂ (ball (0 : ℂ) R'') :=
    ((hdiff₂.mono (ball_subset_ball hR''_R)).contDiffOn isOpen_ball).restrict_scalars ℝ
  have hnsq_c2 : ContDiffOn ℝ 2 (fun z ↦ ‖f₂ z‖ ^ 2) (ball (0 : ℂ) R'') := by
    have heq : EqOn (fun z ↦ ‖f₂ z‖ ^ 2) (fun z ↦ (f₂ z * conj (f₂ z)).re) (ball (0 : ℂ) R'') :=
      fun z _ ↦ by
        change ‖f₂ z‖ ^ 2 = (f₂ z * conj (f₂ z)).re
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    refine (Complex.reCLM.contDiff.comp_contDiffOn
      (hf₂_c2.mul (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hf₂_c2))).congr
      heq
  have hψf_c2 : ContDiffOn ℝ 2 (fun z ↦ (ψ (‖f₂ z‖ ^ 2) : ℂ)) (ball (0 : ℂ) R'') :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hψ_c2.comp_contDiffOn hnsq_c2)
  have hψ'f_c1 : ContDiffOn ℝ 1 (fun z ↦ (ψ' (‖f₂ z‖ ^ 2) : ℂ)) (ball (0 : ℂ) R'') :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (hψ'_c1.comp_contDiffOn (hnsq_c2.of_le (by norm_num)))
  have hG_c1 : ContDiffOn ℝ 1 G (ball (0 : ℂ) R'') :=
    (((hG_diff.mono (ball_subset_ball hR''_R')).contDiffOn isOpen_ball).restrict_scalars ℝ).of_le
      le_top
  have hℓ_c1 : ContDiffOn ℝ 1 ℓ U := by
    have hℓ_U : DifferentiableOn ℂ ℓ U :=
      hℓ_diff.mono fun z hz ↦ ⟨ball_subset_ball hR''_R' hz.1, hz.2⟩
    exact ((hℓ_U.contDiffOn hU_open).restrict_scalars ℝ).of_le le_top
  have hdf₂_conj_c1 : ContDiffOn ℝ 1 (fun z ↦ conj (deriv f₂ z)) (ball (0 : ℂ) R'') := by
    have hdf₂ : DifferentiableOn ℂ (deriv f₂) (ball (0 : ℂ) R'') :=
      (hdiff₂.mono (ball_subset_ball hR''_R)).deriv isOpen_ball
    exact Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn
      (((hdf₂.contDiffOn isOpen_ball).restrict_scalars ℝ).of_le le_top)
  have hF₀_c1 : ContDiffOn ℝ 1 F₀ (ball (0 : ℂ) R'') := by
    intro z hz
    rcases hUV_cover z hz with hzU | hzV
    · have hev : F₀ =ᶠ[𝓝 z] fun w ↦ G w * cexp ((ψ (‖f₂ w‖ ^ 2) : ℂ) * ℓ w) := by
        filter_upwards [hU_open.mem_nhds hzU] with w hw
        simp [F₀, hw.2]
      have hloc : ContDiffAt ℝ 1 (fun w ↦ G w * cexp ((ψ (‖f₂ w‖ ^ 2) : ℂ) * ℓ w)) z :=
        ((hG_c1 z hz).contDiffAt (isOpen_ball.mem_nhds hz)).mul
          (((Complex.contDiff_exp : ContDiff ℂ 1 Complex.exp).restrict_scalars ℝ).contDiffAt.comp z
            ((((hψf_c2.of_le (by norm_num)) z hz).contDiffAt (isOpen_ball.mem_nhds hz)).mul
              ((hℓ_c1 z hzU).contDiffAt (hU_open.mem_nhds hzU))))
      exact (hloc.congr_of_eventuallyEq hev).contDiffWithinAt
    · have hev : F₀ =ᶠ[𝓝 z] G := by
        filter_upwards [hV_open.mem_nhds hzV] with w hw
        exact hF₀_eq_V w hw
      exact (((hG_c1 z hz).contDiffAt (isOpen_ball.mem_nhds hz)).congr_of_eventuallyEq
        hev).contDiffWithinAt
  have hμ_c1 : ContDiffOn ℝ 1 μ (ball (0 : ℂ) R'') := by
    intro z hz
    rcases hUV_cover z hz with hzU | hzV
    · have hev : μ =ᶠ[𝓝 z] fun w ↦ -(ψ' (‖f₂ w‖ ^ 2) : ℂ) * conj (deriv f₂ w) * ℓ w := by
        filter_upwards [hU_open.mem_nhds hzU] with w hw
        simp [μ, hw.2]
      have hloc : ContDiffAt ℝ 1 (fun w ↦ -(ψ' (‖f₂ w‖ ^ 2) : ℂ) * conj (deriv f₂ w) * ℓ w) z :=
        ((((hψ'f_c1 z hz).contDiffAt (isOpen_ball.mem_nhds hz)).neg).mul
          ((hdf₂_conj_c1 z hz).contDiffAt (isOpen_ball.mem_nhds hz))).mul
          ((hℓ_c1 z hzU).contDiffAt (hU_open.mem_nhds hzU))
      exact (hloc.congr_of_eventuallyEq hev).contDiffWithinAt
    · have hev : μ =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
        filter_upwards [hV_open.mem_nhds hzV] with w hw
        exact hμ_eq_V w hw
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  -- Schwarz symmetry of `F₀` and `μ` on `ball 0 R''`.
  have hF₀_sym : ∀ z ∈ ball (0 : ℂ) R'', conj (F₀ (conj z)) = F₀ z := by
    intro z hz
    have hf₂_c : conj (f₂ (conj z)) = f₂ z := hsym₂ z (ball_subset_ball hR''_R hz)
    have hnorm_c : ‖f₂ (conj z)‖ = ‖f₂ z‖ := by rw [← Complex.norm_conj (f₂ (conj z)), hf₂_c]
    dsimp only [F₀]
    rw [hnorm_c]
    split_ifs with hlt
    · rw [map_mul, hG_sym z (ball_subset_ball hR''_R' hz), ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, hℓ_sym z (ball_subset_ball hR''_R' hz) hlt]
    · exact hG_sym z (ball_subset_ball hR''_R' hz)
  have hdf₂_sym : ∀ z ∈ ball (0 : ℂ) R'', conj (deriv f₂ (conj z)) = deriv f₂ z := by
    intro z hz
    have hcz : conj z ∈ ball (0 : ℂ) R'' := by simpa [mem_ball_zero_iff] using hz
    have h1 : HasDerivAt f₂ (deriv f₂ (conj z)) (conj z) :=
      (hdiff₂.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hR''_R hcz))).hasDerivAt
    have h2 : HasDerivAt (fun w ↦ conj (f₂ (conj w))) (conj (deriv f₂ (conj z))) z := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hlim := hasDerivAt_iff_tendsto_slope_zero.mp h1
      have hconj_lim : Tendsto
          (fun t : ℂ ↦ conj ((conj t)⁻¹ • (f₂ (conj z + conj t) - f₂ (conj z))))
          (𝓝[≠] (0 : ℂ)) (𝓝 (conj (deriv f₂ (conj z)))) := by
        have hcomp : Tendsto (fun t : ℂ ↦ (conj t)⁻¹ • (f₂ (conj z + conj t) - f₂ (conj z)))
            (𝓝[≠] (0 : ℂ)) (𝓝 (deriv f₂ (conj z))) := by
          refine hlim.comp ?_
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, eventually_nhdsWithin_of_forall fun t ht hc ↦
            ht (by simpa using congrArg conj hc)⟩
          simpa using (Complex.continuous_conj.continuousAt (x := (0 : ℂ))).tendsto.mono_left
            nhdsWithin_le_nhds
        exact Complex.continuous_conj.continuousAt.tendsto.comp hcomp
      refine hconj_lim.congr' (Eventually.of_forall fun t ↦ ?_)
      simp [smul_eq_mul, map_add, map_sub, map_mul, map_inv₀]
    have hev : (fun w ↦ conj (f₂ (conj w))) =ᶠ[𝓝 z] f₂ := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact hsym₂ w (ball_subset_ball hR''_R hw)
    exact (h2.congr_of_eventuallyEq hev.symm).deriv.symm
  have hμ_sym : ∀ z ∈ ball (0 : ℂ) R'', conj (μ (conj z)) = μ z := by
    intro z hz
    have hf₂_c : conj (f₂ (conj z)) = f₂ z := hsym₂ z (ball_subset_ball hR''_R hz)
    have hnorm_c : ‖f₂ (conj z)‖ = ‖f₂ z‖ := by rw [← Complex.norm_conj (f₂ (conj z)), hf₂_c]
    dsimp only [μ]
    rw [hnorm_c]
    split_ifs with hlt
    · rw [map_mul, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_conj,
        ← hdf₂_sym z hz, Complex.conj_conj, hℓ_sym z (ball_subset_ball hR''_R' hz) hlt]
    · simp
  -- Key identity: `∂̄ F₀ = -F₀ * f₂ * μ` on `ball 0 R''`.
  have hF₀_dbar : ∀ z ∈ ball (0 : ℂ) R'',
      TauCeti.conjWirtingerDeriv F₀ z 1 = -(F₀ z * f₂ z * μ z) := by
    intro z hz
    rcases hUV_cover z hz with hzU | hzV
    · have hev : F₀ =ᶠ[𝓝 z] fun w ↦ G w * cexp ((ψ (‖f₂ w‖ ^ 2) : ℂ) * ℓ w) := by
        filter_upwards [hU_open.mem_nhds hzU] with w hw
        simp [F₀, hw.2]
      have hG_at : DifferentiableAt ℂ G z :=
        hG_diff.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hR''_R' hz))
      have hf₂_at : DifferentiableAt ℂ f₂ z :=
        hdiff₂.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hR''_R hz))
      have hℓ_at : DifferentiableAt ℂ ℓ z :=
        hℓ_diff.differentiableAt (Filter.mem_of_superset (hU_open.mem_nhds hzU) fun w hw ↦
          ⟨ball_subset_ball hR''_R' hw.1, hw.2⟩)
      have hχ_d : DifferentiableAt ℝ (fun w ↦ (ψ (‖f₂ w‖ ^ 2) : ℂ)) z :=
        (((hψf_c2.of_le (by norm_num)) z hz).contDiffAt
          (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
      have hχℓ_d : DifferentiableAt ℝ (fun w ↦ (ψ (‖f₂ w‖ ^ 2) : ℂ) * ℓ w) z :=
        hχ_d.mul (hℓ_at.restrictScalars ℝ)
      have hexp_d : DifferentiableAt ℝ (fun w ↦ cexp ((ψ (‖f₂ w‖ ^ 2) : ℂ) * ℓ w)) z :=
        ((Complex.hasDerivAt_exp _).differentiableAt.restrictScalars ℝ).comp z hχℓ_d
      have hfd_eq : TauCeti.conjWirtingerDeriv F₀ z 1 =
          TauCeti.conjWirtingerDeriv (fun w ↦ G w * cexp ((ψ (‖f₂ w‖ ^ 2) : ℂ) * ℓ w)) z 1 := by
        simp only [TauCeti.conjWirtingerDeriv_apply, hev.fderiv_eq]
      rw [hfd_eq]
      have hprod := TauCeti.conjWirtingerDeriv_smul_apply (hG_at.restrictScalars ℝ) hexp_d 1
      have hG0 : TauCeti.conjWirtingerDeriv G z 1 = 0 := by
        have h := congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1) hG_at.conjWirtingerDeriv_eq_zero
        simpa using h
      have hℓ0 : TauCeti.conjWirtingerDeriv ℓ z 1 = 0 := by
        have h := congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1) hℓ_at.conjWirtingerDeriv_eq_zero
        simpa using h
      have hχℓ_dbar : TauCeti.conjWirtingerDeriv (fun w ↦ (ψ (‖f₂ w‖ ^ 2) : ℂ) * ℓ w) z 1 =
          (ψ' (‖f₂ z‖ ^ 2) : ℂ) * f₂ z * conj (deriv f₂ z) * ℓ z := by
        have hp := TauCeti.conjWirtingerDeriv_smul_apply hχ_d (hℓ_at.restrictScalars ℝ) 1
        simp only [smul_eq_mul] at hp
        rw [hp, hℓ0, mul_zero, zero_add,
          conjWirtingerDeriv_comp_normSq (hψ_hasDeriv (‖f₂ z‖ ^ 2)) hf₂_at]
      have hexp_dbar : TauCeti.conjWirtingerDeriv (fun w ↦ cexp ((ψ (‖f₂ w‖ ^ 2) : ℂ) * ℓ w)) z 1 =
          cexp ((ψ (‖f₂ z‖ ^ 2) : ℂ) * ℓ z) *
            ((ψ' (‖f₂ z‖ ^ 2) : ℂ) * f₂ z * conj (deriv f₂ z) * ℓ z) := by
        let E : ℂ := cexp ((ψ (‖f₂ z‖ ^ 2) : ℂ) * ℓ z)
        let LE : ℂ →L[ℝ] ℂ :=
          (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) E).restrictScalars ℝ
        have hLE : ∀ v : ℂ, LE v = v * E := fun v ↦ by
          change ((1 : ℂ →L[ℂ] ℂ) v) • E = v * E; simp [smul_eq_mul]
        have hfd_exp : HasFDerivAt cexp LE ((ψ (‖f₂ z‖ ^ 2) : ℂ) * ℓ z) :=
          (Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ
        have hfd_c : fderiv ℝ (fun w ↦ cexp ((ψ (‖f₂ w‖ ^ 2) : ℂ) * ℓ w)) z =
            LE.comp (fderiv ℝ (fun w ↦ (ψ (‖f₂ w‖ ^ 2) : ℂ) * ℓ w) z) :=
          (hfd_exp.comp z hχℓ_d.hasFDerivAt).fderiv
        rw [TauCeti.conjWirtingerDeriv_apply, hfd_c]
        simp only [ContinuousLinearMap.comp_apply, hLE, smul_eq_mul, mul_one]
        rw [← hχℓ_dbar, TauCeti.conjWirtingerDeriv_apply]
        simp only [smul_eq_mul, mul_one]; ring
      simp only [smul_eq_mul] at hprod
      rw [hprod, hG0, zero_mul, add_zero, hexp_dbar]
      simp only [F₀, μ, hzU.2, ↓reduceIte]; ring
    · have hev : F₀ =ᶠ[𝓝 z] G := by
        filter_upwards [hV_open.mem_nhds hzV] with w hw
        exact hF₀_eq_V w hw
      have hfd_eq : TauCeti.conjWirtingerDeriv F₀ z 1 = TauCeti.conjWirtingerDeriv G z 1 := by
        simp only [TauCeti.conjWirtingerDeriv_apply, hev.fderiv_eq]
      have hG_at : DifferentiableAt ℂ G z :=
        hG_diff.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hR''_R' hz))
      have hG0 : TauCeti.conjWirtingerDeriv G z 1 = 0 := by
        have h := congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1) hG_at.conjWirtingerDeriv_eq_zero
        simpa using h
      rw [hfd_eq, hG0, hμ_eq_V z hzV, mul_zero, neg_zero]
  -- Carleson bounds for `(1 - ‖z‖²) ‖μ z‖²` and `(1 - ‖z‖²) ‖∂μ z‖`.
  set c1 : ℝ := 32 / (5 * η ^ 2)
  set c2 : ℝ := 3840 / (25 * η ^ 4)
  have hc1_nn : 0 ≤ c1 := by positivity
  have hc2_nn : 0 ≤ c2 := by positivity
  have hLP₁ := isDiscCarlesonWith_one_sub_sq_mul_deriv_sq hR zero_le_one hdiff₁ hbd₁
  have hLP₂ := isDiscCarlesonWith_one_sub_sq_mul_deriv_sq hR zero_le_one hdiff₂ hbd₂
  have hLPG := isDiscCarlesonWith_one_sub_sq_mul_deriv_sq hR' hC₁_pos.le hG_diff
    (fun z hz ↦ (hG_bd z hz).2)
  let c1M : ℝ≥0 := ⟨c1 ^ 2 * M ^ 2, by positivity⟩
  let A₁nn : ℝ≥0 := c1M * ⟨50 * Real.pi * 1 ^ 2, by positivity⟩
  have hA₁ : IsDiscCarlesonWith A₁nn
      ((ball (0 : ℂ) 1).indicator (fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) * ‖μ z‖ ^ 2))) := by
    refine isDiscCarlesonWith_of_le_mul hLP₂ fun z ↦ ?_
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · simp only [indicator_of_mem hz]
      have h1 : 0 ≤ 1 - ‖z‖ ^ 2 := by
        have hlt := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]
      have hcoe : (c1M : ℝ≥0∞) = ENNReal.ofReal (c1 ^ 2 * M ^ 2) :=
        (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
      rw [hcoe, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hμ_le : ‖μ z‖ ≤ c1 * M * ‖deriv f₂ z‖ := by
        dsimp only [μ]
        split_ifs with hlt
        · rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
          have h1' := hψ'_bd (‖f₂ z‖ ^ 2)
          have h2' := hℓ_bd z (ball_subset_closedBall hz) hlt
          calc |ψ' (‖f₂ z‖ ^ 2)| * ‖deriv f₂ z‖ * ‖ℓ z‖
              = (|ψ' (‖f₂ z‖ ^ 2)| * ‖ℓ z‖) * ‖deriv f₂ z‖ := by ring
            _ ≤ (c1 * M) * ‖deriv f₂ z‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul h1' h2' (norm_nonneg _) hc1_nn) (norm_nonneg _)
        · rw [norm_zero]; positivity
      have hsq : ‖μ z‖ ^ 2 ≤ (c1 ^ 2 * M ^ 2) * ‖deriv f₂ z‖ ^ 2 := by
        have : (c1 * M * ‖deriv f₂ z‖) ^ 2 = (c1 ^ 2 * M ^ 2) * ‖deriv f₂ z‖ ^ 2 := by ring
        rw [← this]
        exact pow_le_pow_left₀ (norm_nonneg _) hμ_le 2
      calc (1 - ‖z‖ ^ 2) * ‖μ z‖ ^ 2
          ≤ (1 - ‖z‖ ^ 2) * ((c1 ^ 2 * M ^ 2) * ‖deriv f₂ z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq h1
        _ = c1 ^ 2 * M ^ 2 * ((1 - ‖z‖ ^ 2) * ‖deriv f₂ z‖ ^ 2) := by ring
    · simp [indicator_of_notMem hz]
  -- Compute pointwise bound for `‖∂μ z‖` on `ball 0 1`.
  set k1 : ℝ := c1 * (2 / δ) ^ 2 / 2
  set k2 : ℝ := c2 * M + c1
  set k3 : ℝ := c1 * C₁ ^ 2 / 2
  have hk1_nn : 0 ≤ k1 := by positivity
  have hk2_nn : 0 ≤ k2 := by positivity
  have hk3_nn : 0 ≤ k3 := by positivity
  have hdμ_le : ∀ z ∈ ball (0 : ℂ) 1,
      ‖TauCeti.wirtingerDeriv μ z 1‖ ≤
        k1 * ‖deriv f₁ z‖ ^ 2 + k2 * ‖deriv f₂ z‖ ^ 2 + k3 * ‖deriv G z‖ ^ 2 := by
    intro z hz
    have hz'' : z ∈ ball (0 : ℂ) R'' := ball_subset_ball hR''.le hz
    by_cases hlow2 : ‖f₂ z‖ < η / 2
    · have hopen : IsOpen {w ∈ ball (0 : ℂ) R'' | ‖f₂ w‖ < η / 2} :=
        ((hdiff₂.mono (ball_subset_ball hR''_R)).continuousOn.norm).isOpen_inter_preimage
          isOpen_ball isOpen_Iio
      have hev : μ =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
        filter_upwards [hopen.mem_nhds ⟨hz'', hlow2⟩] with w hw
        have hlt : ‖f₂ w‖ < η := by linarith [hw.2]
        have hsq : ‖f₂ w‖ ^ 2 ≤ η ^ 2 / 4 := by nlinarith [hw.2, norm_nonneg (f₂ w)]
        simp [μ, hlt, hψ'_zero_low _ hsq]
      have h0 : TauCeti.wirtingerDeriv μ z 1 = 0 := by
        simp [TauCeti.wirtingerDeriv_apply, hev.fderiv_eq]
      rw [h0, norm_zero]; positivity
    · by_cases hhigh2 : 3 * η / 4 < ‖f₂ z‖
      · have hev : μ =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
          filter_upwards [hV_open.mem_nhds ⟨hz'', hhigh2⟩] with w hw
          exact hμ_eq_V w hw
        have h0 : TauCeti.wirtingerDeriv μ z 1 = 0 := by
          simp [TauCeti.wirtingerDeriv_apply, hev.fderiv_eq]
        rw [h0, norm_zero]; positivity
      · push Not at hlow2 hhigh2
        have hlt : ‖f₂ z‖ < η := by linarith
        have hzU : z ∈ U := ⟨hz'', hlt⟩
        have hev : μ =ᶠ[𝓝 z] fun w ↦ -(ψ' (‖f₂ w‖ ^ 2) : ℂ) * conj (deriv f₂ w) * ℓ w := by
          filter_upwards [hU_open.mem_nhds hzU] with w hw
          simp [μ, hw.2]
        have hf₁_at : DifferentiableAt ℂ f₁ z :=
          hdiff₁.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hR.le hz))
        have hf₂_at : DifferentiableAt ℂ f₂ z :=
          hdiff₂.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hR.le hz))
        have hG_at : DifferentiableAt ℂ G z :=
          hG_diff.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hR'.le hz))
        have hℓ_at : DifferentiableAt ℂ ℓ z :=
          hℓ_diff.differentiableAt (Filter.mem_of_superset (hU_open.mem_nhds hzU) fun w hw ↦
            ⟨ball_subset_ball hR''_R' hw.1, hw.2⟩)
        have hdf₂_at : DifferentiableAt ℂ (deriv f₂) z :=
          ((hdiff₂.mono (ball_subset_ball hR''_R)).deriv isOpen_ball).differentiableAt
            (isOpen_ball.mem_nhds hz'')
        have hψ'_d : DifferentiableAt ℝ (fun w ↦ (ψ' (‖f₂ w‖ ^ 2) : ℂ)) z :=
          ((hψ'f_c1 z hz'').contDiffAt (isOpen_ball.mem_nhds hz'')).differentiableAt one_ne_zero
        have hconj_d : DifferentiableAt ℝ (fun w ↦ conj (deriv f₂ w)) z :=
          Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp z
            (hdf₂_at.restrictScalars ℝ)
        have hprod_eq : TauCeti.wirtingerDeriv μ z 1 =
            -(ψ'' (‖f₂ z‖ ^ 2) : ℂ) * deriv f₂ z * conj (f₂ z) * conj (deriv f₂ z) * ℓ z -
            (ψ' (‖f₂ z‖ ^ 2) : ℂ) * conj (deriv f₂ z) * deriv ℓ z := by
          have h1 : TauCeti.wirtingerDeriv μ z 1 =
              TauCeti.wirtingerDeriv
                (fun w ↦ (-(ψ' (‖f₂ w‖ ^ 2) : ℂ) * conj (deriv f₂ w)) * ℓ w) z 1 := by
            simp only [TauCeti.wirtingerDeriv_apply, hev.fderiv_eq]
          rw [h1]
          have hneg_d : DifferentiableAt ℝ (fun w ↦ -(ψ' (‖f₂ w‖ ^ 2) : ℂ)) z := hψ'_d.fun_neg
          have h12_d : DifferentiableAt ℝ
              (fun w ↦ -(ψ' (‖f₂ w‖ ^ 2) : ℂ) * conj (deriv f₂ w)) z :=
            hneg_d.fun_mul hconj_d
          have hp1 := TauCeti.wirtingerDeriv_smul_apply h12_d (hℓ_at.restrictScalars ℝ) 1
          have hp2 := TauCeti.wirtingerDeriv_smul_apply hneg_d hconj_d 1
          have hneg_w : TauCeti.wirtingerDeriv (fun w ↦ -(ψ' (‖f₂ w‖ ^ 2) : ℂ)) z 1 =
              -(TauCeti.wirtingerDeriv (fun w ↦ (ψ' (‖f₂ w‖ ^ 2) : ℂ)) z 1) := by
            simp only [TauCeti.wirtingerDeriv_apply, fderiv_fun_neg, FunLike.coe_neg, Pi.neg_apply]
            ring
          simp only [smul_eq_mul] at hp1 hp2
          rw [hp1, hp2, WickCutoff.wirtingerDeriv_conj_holo hdf₂_at, mul_zero, zero_add, hneg_w,
            wirtingerDeriv_comp_normSq (hψ'_hasDeriv (‖f₂ z‖ ^ 2)) hf₂_at,
            WickCutoff.wirtingerDeriv_holo hℓ_at]
          ring
        -- Compute `deriv ℓ z = deriv f₁ z / f₁ z - deriv G z / G z`.
        have hℓ_deriv : deriv ℓ z = deriv f₁ z / f₁ z - deriv G z / G z := by
          have hev_exp : (fun w ↦ cexp (ℓ w)) =ᶠ[𝓝 z] fun w ↦ f₁ w / G w := by
            filter_upwards [hU_open.mem_nhds hzU] with w hw
            exact hℓ_exp w (ball_subset_ball hR''_R' hw.1) hw.2
          have hdL : HasDerivAt (fun w ↦ cexp (ℓ w)) (cexp (ℓ z) * deriv ℓ z) z :=
            hℓ_at.hasDerivAt.cexp
          have hdR : HasDerivAt (fun w ↦ f₁ w / G w)
              ((deriv f₁ z * G z - f₁ z * deriv G z) / G z ^ 2) z :=
            hf₁_at.hasDerivAt.div hG_at.hasDerivAt (hG_ne'' z hz'')
          have heq := (hdL.congr_of_eventuallyEq hev_exp.symm).unique hdR
          rw [hℓ_exp z (ball_subset_ball hR''_R' hz'') hlt] at heq
          have hf1_ne : f₁ z ≠ 0 := hf₁_ne'' z hz'' hlt
          have hG_ne : G z ≠ 0 := hG_ne'' z hz''
          field_simp [hf1_ne, hG_ne] at heq ⊢
          linear_combination heq
        have hf₁_low : δ / 2 ≤ ‖f₁ z‖ := by
          have h1 := hlow z (ball_subset_closedBall hz)
          linarith only [h1, hhigh2, hη_lt, hδ_pos]
        have hG_low : C₁⁻¹ ≤ ‖G z‖ := (hG_bd z (ball_subset_closedBall hz)).1
        have hℓ'_bd : ‖deriv ℓ z‖ ≤ (2 / δ) * ‖deriv f₁ z‖ + C₁ * ‖deriv G z‖ := by
          rw [hℓ_deriv]
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_div, div_eq_inv_mul]
            have hinv : ‖f₁ z‖⁻¹ ≤ 2 / δ := by
              rw [show 2 / δ = (δ / 2)⁻¹ by field_simp]
              exact inv_anti₀ (by positivity) hf₁_low
            exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
          · rw [norm_div, div_eq_inv_mul]
            have hinv : ‖G z‖⁻¹ ≤ C₁ := by
              simpa [inv_inv] using inv_anti₀ (inv_pos.mpr hC₁_pos) hG_low
            exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
        rw [hprod_eq]
        have hterm1 : ‖-(ψ'' (‖f₂ z‖ ^ 2) : ℂ) * deriv f₂ z * conj (f₂ z) *
            conj (deriv f₂ z) * ℓ z‖ ≤ c2 * M * ‖deriv f₂ z‖ ^ 2 := by
          simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
          have h1 := hψ''_bd (‖f₂ z‖ ^ 2)
          have h2 := hbd₂ z (ball_subset_closedBall hz)
          have h3 := hℓ_bd z (ball_subset_closedBall hz) hlt
          have hprod_le : |ψ'' (‖f₂ z‖ ^ 2)| * ‖f₂ z‖ * ‖ℓ z‖ ≤ c2 * 1 * M :=
            mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hc2_nn) h3 (norm_nonneg _) (by positivity)
          have hprod_le' : |ψ'' (‖f₂ z‖ ^ 2)| * ‖f₂ z‖ * ‖ℓ z‖ ≤ c2 * M := by
            linarith only [hprod_le]
          calc |ψ'' (‖f₂ z‖ ^ 2)| * ‖deriv f₂ z‖ * ‖f₂ z‖ * ‖deriv f₂ z‖ * ‖ℓ z‖
              = (|ψ'' (‖f₂ z‖ ^ 2)| * ‖f₂ z‖ * ‖ℓ z‖) * ‖deriv f₂ z‖ ^ 2 := by ring
            _ ≤ (c2 * M) * ‖deriv f₂ z‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hprod_le' (sq_nonneg _)
        have hterm2 : ‖(ψ' (‖f₂ z‖ ^ 2) : ℂ) * conj (deriv f₂ z) * deriv ℓ z‖ ≤
            k1 * ‖deriv f₁ z‖ ^ 2 + c1 * ‖deriv f₂ z‖ ^ 2 + k3 * ‖deriv G z‖ ^ 2 := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
          have h1 := hψ'_bd (‖f₂ z‖ ^ 2)
          have hle1 : |ψ' (‖f₂ z‖ ^ 2)| * ‖deriv f₂ z‖ * ‖deriv ℓ z‖ ≤
              c1 * ‖deriv f₂ z‖ * ((2 / δ) * ‖deriv f₁ z‖ + C₁ * ‖deriv G z‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) hℓ'_bd (norm_nonneg _)
              (by positivity)
          have ham1 : ‖deriv f₂ z‖ * ((2 / δ) * ‖deriv f₁ z‖) ≤
              ‖deriv f₂ z‖ ^ 2 / 2 + ((2 / δ) ^ 2 / 2) * ‖deriv f₁ z‖ ^ 2 := by
            have hsq : 0 ≤ (‖deriv f₂ z‖ - (2 / δ) * ‖deriv f₁ z‖) ^ 2 := sq_nonneg _
            have hexp : ‖deriv f₂ z‖ ^ 2 / 2 + ((2 / δ) ^ 2 / 2) * ‖deriv f₁ z‖ ^ 2 -
                ‖deriv f₂ z‖ * ((2 / δ) * ‖deriv f₁ z‖) =
                (‖deriv f₂ z‖ - (2 / δ) * ‖deriv f₁ z‖) ^ 2 / 2 := by ring
            linarith only [hsq, hexp]
          have ham2 : ‖deriv f₂ z‖ * (C₁ * ‖deriv G z‖) ≤
              ‖deriv f₂ z‖ ^ 2 / 2 + (C₁ ^ 2 / 2) * ‖deriv G z‖ ^ 2 := by
            have hsq : 0 ≤ (‖deriv f₂ z‖ - C₁ * ‖deriv G z‖) ^ 2 := sq_nonneg _
            have hexp : ‖deriv f₂ z‖ ^ 2 / 2 + (C₁ ^ 2 / 2) * ‖deriv G z‖ ^ 2 -
                ‖deriv f₂ z‖ * (C₁ * ‖deriv G z‖) =
                (‖deriv f₂ z‖ - C₁ * ‖deriv G z‖) ^ 2 / 2 := by ring
            linarith only [hsq, hexp]
          have hsum : ‖deriv f₂ z‖ * ((2 / δ) * ‖deriv f₁ z‖ + C₁ * ‖deriv G z‖) ≤
              ((2 / δ) ^ 2 / 2) * ‖deriv f₁ z‖ ^ 2 + ‖deriv f₂ z‖ ^ 2 +
                (C₁ ^ 2 / 2) * ‖deriv G z‖ ^ 2 := by
            linarith only [ham1, ham2]
          have hmul := mul_le_mul_of_nonneg_left hsum hc1_nn
          have hrew : c1 * (((2 / δ) ^ 2 / 2) * ‖deriv f₁ z‖ ^ 2 + ‖deriv f₂ z‖ ^ 2 +
              (C₁ ^ 2 / 2) * ‖deriv G z‖ ^ 2) =
              k1 * ‖deriv f₁ z‖ ^ 2 + c1 * ‖deriv f₂ z‖ ^ 2 + k3 * ‖deriv G z‖ ^ 2 := by
            dsimp only [k1, k3]; ring
          have hrew2 : c1 * ‖deriv f₂ z‖ * ((2 / δ) * ‖deriv f₁ z‖ + C₁ * ‖deriv G z‖) =
              c1 * (‖deriv f₂ z‖ * ((2 / δ) * ‖deriv f₁ z‖ + C₁ * ‖deriv G z‖)) := by ring
          linarith only [hle1, hmul, hrew, hrew2]
        have htri := norm_sub_le
          (-(ψ'' (‖f₂ z‖ ^ 2) : ℂ) * deriv f₂ z * conj (f₂ z) * conj (deriv f₂ z) * ℓ z)
          ((ψ' (‖f₂ z‖ ^ 2) : ℂ) * conj (deriv f₂ z) * deriv ℓ z)
        have hrew : c2 * M * ‖deriv f₂ z‖ ^ 2 +
            (k1 * ‖deriv f₁ z‖ ^ 2 + c1 * ‖deriv f₂ z‖ ^ 2 + k3 * ‖deriv G z‖ ^ 2) =
            k1 * ‖deriv f₁ z‖ ^ 2 + k2 * ‖deriv f₂ z‖ ^ 2 + k3 * ‖deriv G z‖ ^ 2 := by
          dsimp only [k2]; ring
        linarith only [htri, hterm1, hterm2, hrew]
  -- Package Carleson bound for `(1 - ‖z‖²) ‖∂μ z‖`.
  let A₂nn : ℝ≥0 :=
    ⟨k1, hk1_nn⟩ * ⟨50 * Real.pi * 1 ^ 2, by positivity⟩ +
      ⟨k2, hk2_nn⟩ * ⟨50 * Real.pi * 1 ^ 2, by positivity⟩ +
      ⟨k3, hk3_nn⟩ * ⟨50 * Real.pi * C₁ ^ 2, by positivity⟩
  have hA₂ : IsDiscCarlesonWith A₂nn
      ((ball (0 : ℂ) 1).indicator
        (fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) * ‖TauCeti.wirtingerDeriv μ z 1‖))) :=
    isDiscCarlesonWith_three_derivs hR hR hR' hdiff₁ hdiff₂ hG_diff hLP₁ hLP₂ hLPG
      hk1_nn hk2_nn hk3_nn hdμ_le
  -- Apply Wolff $L^1$ duality + bounded $\bar\partial$-solver.
  set MW : ℝ := wolffMW δ η C₁ M
  have hA₁_coe : (A₁nn : ℝ) = c1 ^ 2 * M ^ 2 * (50 * Real.pi * 1 ^ 2) := rfl
  have hA₂_coe : (A₂nn : ℝ) =
      k1 * (50 * Real.pi * 1 ^ 2) + k2 * (50 * Real.pi * 1 ^ 2) + k3 * (50 * Real.pi * C₁ ^ 2) :=
    rfl
  have hMW_eq : MW =
      (2 * Real.pi + (2 * (A₁nn : ℝ) + (A₂nn : ℝ)) * carlesonConstReal) / Real.pi := by
    rw [hA₁_coe, hA₂_coe]
    dsimp only [MW, wolffMW, c1, c2, k1, k2, k3]
    ring
  have hMW_nn : 0 ≤ MW := by
    rw [hMW_eq]
    have hcc : 0 ≤ carlesonConstReal := carlesonConstReal_nonneg
    positivity
  have hpoly : ∀ (s : Finset ℕ) (c : ℕ → ℂ),
      ‖∫ z in ball (0 : ℂ) 1, μ z * evalPoly s c z‖ ≤
        Real.pi * MW * ∫ t : UnitAddCircle, ‖evalPoly s c (AddCircle.toCircle t : ℂ)‖ ∂μT := by
    intro s c
    have hw := wolff_poly_L1_bound hR'' hμ_c1 hA₁ hA₂ s c
    rwa [show Real.pi * MW = 2 * Real.pi + (2 * (A₁nn : ℝ) + (A₂nn : ℝ)) * carlesonConstReal by
      rw [hMW_eq]; field_simp [Real.pi_ne_zero]]
  obtain ⟨b, φ, B_qual, hBq_nn, hb_c1, hb_dbar, hb_sym, hb_bd, hφ_bd, hb_rad⟩ :=
    exists_dbar_solution_of_poly_bound_bdd hR'' hMW_nn hμ_c1
      (fun z hz ↦ hμ_sym z (ball_subset_ball hR''.le hz)) hpoly
  have hF₀_ne : ∀ z ∈ ball (0 : ℂ) R'', F₀ z ≠ 0 := fun z hz ↦ by
    dsimp only [F₀]
    split_ifs
    · exact mul_ne_zero (hG_ne'' z hz) (Complex.exp_ne_zero _)
    · exact hG_ne'' z hz
  have hμ_zero_small : ∀ z ∈ ball (0 : ℂ) R'', ‖f₂ z‖ < η / 2 → μ z = 0 := fun z _ hsm ↦ by
    have hlt : ‖f₂ z‖ < η := by linarith
    have hsq : ‖f₂ z‖ ^ 2 ≤ η ^ 2 / 4 := by nlinarith [norm_nonneg (f₂ z)]
    simp [μ, hlt, hψ'_zero_low _ hsq]
  have hF₀_cb_bd : ∀ z ∈ closedBall (0 : ℂ) 1,
      (C₁ * Real.exp M)⁻¹ ≤ ‖F₀ z‖ ∧ ‖F₀ z‖ ≤ C₁ * Real.exp M := by
    intro z hz
    have hG := hG_bd z hz
    dsimp only [F₀]
    split_ifs with hlt
    · have hψ_I := quinticStep_mem_Icc ((‖f₂ z‖ ^ 2 - a) / d_ab)
      have hℓ_le := hℓ_bd z hz hlt
      have hre_le : |(ψ (‖f₂ z‖ ^ 2) : ℝ) * (ℓ z).re| ≤ M := by
        rw [abs_mul, abs_of_nonneg hψ_I.1]
        have hre1 : |(ℓ z).re| ≤ M := (Complex.abs_re_le_norm (ℓ z)).trans hℓ_le
        calc ψ (‖f₂ z‖ ^ 2) * |(ℓ z).re| ≤ 1 * M :=
              mul_le_mul hψ_I.2 hre1 (abs_nonneg _) zero_le_one
          _ = M := one_mul M
      have hre_eq : ((ψ (‖f₂ z‖ ^ 2) : ℂ) * ℓ z).re = ψ (‖f₂ z‖ ^ 2) * (ℓ z).re := by simp
      rw [norm_mul, Complex.norm_exp, hre_eq]
      constructor
      · rw [mul_inv]
        exact mul_le_mul hG.1 (by
          rw [← Real.exp_neg]
          exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hre_le).1]))
          (inv_nonneg.mpr (Real.exp_pos M).le) (norm_nonneg _)
      · exact mul_le_mul hG.2 (Real.exp_le_exp.mpr (abs_le.mp hre_le).2)
          (Real.exp_pos _).le hC₁_pos.le
    · constructor
      · calc (C₁ * Real.exp M)⁻¹ = C₁⁻¹ * (Real.exp M)⁻¹ := mul_inv _ _
          _ ≤ C₁⁻¹ * 1 := mul_le_mul_of_nonneg_left
              (inv_le_one_of_one_le₀ (Real.one_le_exp hM)) (inv_nonneg.mpr hC₁_pos.le)
          _ = C₁⁻¹ := mul_one _
          _ ≤ ‖G z‖ := hG.1
      · exact hG.2.trans (le_mul_of_one_le_right hC₁_pos.le (Real.one_le_exp hM))
  exact ⟨R'', F₀, μ, b, φ, B_qual, hR'', hF₀_c1, hF₀_ne, hF₀_sym, hF₀_dbar, hF₀_match,
    hμ_zero_small, hF₀_cb_bd, hBq_nn, hb_c1, hb_dbar, hb_sym, hb_bd, hMW_nn, hφ_bd, hb_rad⟩

private lemma tendsto_eLpNorm_mul_exp {R B_qual MW : ℝ} {f₂ b A : ℂ → ℂ} {φ : Lp ℂ 2 μT}
    (hR : 1 < R) (hdiff₂ : DifferentiableOn ℂ f₂ (ball (0 : ℂ) R))
    (hbd₂ : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f₂ z‖ ≤ 1)
    (hBq_nn : 0 ≤ B_qual) (hb_cont : ContinuousOn b (ball (0 : ℂ) 1))
    (hb_bd : ∀ z ∈ ball (0 : ℂ) 1, ‖b z‖ ≤ B_qual)
    (hφ_bd : ∀ᵐ t ∂μT, ‖φ t‖ ≤ MW)
    (hb_rad : Tendsto (fun r : ℝ ↦
      eLpNorm (fun t : UnitAddCircle ↦ b ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - φ t) 2 μT)
      (𝓝[<] (1 : ℝ)) (𝓝 0))
    (s : ℝ) (hA_cont : ContinuousOn A (closedBall (0 : ℂ) 1)) :
    Tendsto (fun r : ℝ ↦
      eLpNorm (fun t : UnitAddCircle ↦
        A ((r : ℂ) * (AddCircle.toCircle t : ℂ)) *
          cexp ((s : ℂ) * (f₂ ((r : ℂ) * (AddCircle.toCircle t : ℂ)) *
            b ((r : ℂ) * (AddCircle.toCircle t : ℂ)))) -
          A (AddCircle.toCircle t : ℂ) *
            cexp ((s : ℂ) * (f₂ (AddCircle.toCircle t : ℂ) * φ t))) 2 μT)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  let e : UnitAddCircle → ℂ := fun t ↦ (AddCircle.toCircle t : ℂ)
  have he_cont : Continuous e := continuous_subtype_val.comp AddCircle.continuous_toCircle
  have he_mem : ∀ t : UnitAddCircle, e t ∈ closedBall (0 : ℂ) 1 := fun t ↦ by
    rw [mem_closedBall_zero_iff]; exact (Circle.norm_coe _).le
  obtain ⟨MA, hMA⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hA_cont
  set MA' : ℝ := max MA 0
  have hMA_nn : 0 ≤ MA' := le_max_right _ _
  have hMA' : ∀ z ∈ closedBall (0 : ℂ) 1, ‖A z‖ ≤ MA' := fun z hz ↦
    (hMA z hz).trans (le_max_left _ _)
  set B₀ : ℝ := |s| * max B_qual MW
  have hA_rad := tendsto_eLpNorm_continuousOn_closedBall hA_cont
  have hf₂_rad := tendsto_eLpNorm_continuousOn_closedBall
    (hdiff₂.continuousOn.mono (closedBall_subset_ball hR))
  let K1 : ℝ≥0∞ := ENNReal.ofReal (Real.exp B₀)
  let K2 : ℝ≥0∞ := ENNReal.ofReal (MA' * Real.exp B₀ * |s| * B_qual)
  let K3 : ℝ≥0∞ := ENNReal.ofReal (MA' * Real.exp B₀ * |s|)
  have hlim_rhs : Tendsto (fun r : ℝ ↦
      K1 * eLpNorm (fun t ↦ A ((r : ℂ) * e t) - A (e t)) 2 μT +
      (K2 * eLpNorm (fun t ↦ f₂ ((r : ℂ) * e t) - f₂ (e t)) 2 μT +
       K3 * eLpNorm (fun t ↦ b ((r : ℂ) * e t) - φ t) 2 μT))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ K1 * eLpNorm (fun t ↦ A ((r : ℂ) * e t) - A (e t)) 2 μT)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hA_rad (Or.inr ENNReal.ofReal_ne_top)
    have h2 : Tendsto (fun r : ℝ ↦ K2 * eLpNorm (fun t ↦ f₂ ((r : ℂ) * e t) - f₂ (e t)) 2 μT)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hf₂_rad (Or.inr ENNReal.ofReal_ne_top)
    have h3 : Tendsto (fun r : ℝ ↦ K3 * eLpNorm (fun t ↦ b ((r : ℂ) * e t) - φ t) 2 μT)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hb_rad (Or.inr ENNReal.ofReal_ne_top)
    simpa using h1.add (h2.add h3)
  have hbdry_meas : AEStronglyMeasurable
      (fun t : UnitAddCircle ↦ A (e t) * cexp ((s : ℂ) * (f₂ (e t) * φ t))) μT := by
    have hA_m : AEStronglyMeasurable (fun t ↦ A (e t)) μT :=
      (hA_cont.comp_continuous he_cont he_mem).aestronglyMeasurable
    have hf2_m : AEStronglyMeasurable (fun t ↦ f₂ (e t)) μT :=
      ((hdiff₂.continuousOn.mono (closedBall_subset_ball hR)).comp_continuous he_cont
        he_mem).aestronglyMeasurable
    exact hA_m.mul (Complex.continuous_exp.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.mul (hf2_m.mul (Lp.aestronglyMeasurable φ))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ ↦ (0 : ℝ≥0∞))
    tendsto_const_nhds hlim_rhs (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with r hr
  have hr_abs : |r| < 1 := abs_lt.mpr hr
  have hre_ball : ∀ t : UnitAddCircle, (r : ℂ) * e t ∈ ball (0 : ℂ) 1 := fun t ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe, mul_one]
    exact hr_abs
  have hf_meas : AEStronglyMeasurable (fun t : UnitAddCircle ↦
      A ((r : ℂ) * e t) * cexp ((s : ℂ) * (f₂ ((r : ℂ) * e t) * b ((r : ℂ) * e t))) -
        A (e t) * cexp ((s : ℂ) * (f₂ (e t) * φ t))) μT := by
    have hre_cont : Continuous (fun t : UnitAddCircle ↦ (r : ℂ) * e t) :=
      continuous_const.mul he_cont
    have h1 : Continuous (fun t : UnitAddCircle ↦ A ((r : ℂ) * e t)) :=
      hA_cont.comp_continuous hre_cont fun t ↦ ball_subset_closedBall (hre_ball t)
    have h2 : Continuous (fun t : UnitAddCircle ↦ f₂ ((r : ℂ) * e t)) :=
      (hdiff₂.continuousOn.mono (ball_subset_ball hR.le)).comp_continuous hre_cont hre_ball
    have h3 : Continuous (fun t : UnitAddCircle ↦ b ((r : ℂ) * e t)) :=
      hb_cont.comp_continuous hre_cont hre_ball
    exact (h1.mul (Complex.continuous_exp.comp
      (continuous_const.mul (h2.mul h3)))).aestronglyMeasurable.sub hbdry_meas
  have hpt : ∀ᵐ t ∂μT,
      ‖A ((r : ℂ) * e t) * cexp ((s : ℂ) * (f₂ ((r : ℂ) * e t) * b ((r : ℂ) * e t))) -
        A (e t) * cexp ((s : ℂ) * (f₂ (e t) * φ t))‖ ≤
      Real.exp B₀ * ‖A ((r : ℂ) * e t) - A (e t)‖ +
        (MA' * Real.exp B₀ * |s| * B_qual * ‖f₂ ((r : ℂ) * e t) - f₂ (e t)‖ +
         MA' * Real.exp B₀ * |s| * ‖b ((r : ℂ) * e t) - φ t‖) := by
    filter_upwards [hφ_bd] with t ht
    have h1_ball := hre_ball t
    have h1_cb := ball_subset_closedBall h1_ball
    have h2_cb := he_mem t
    have hw1 : ‖(s : ℂ) * (f₂ ((r : ℂ) * e t) * b ((r : ℂ) * e t))‖ ≤ B₀ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |s| * (‖f₂ ((r : ℂ) * e t)‖ * ‖b ((r : ℂ) * e t)‖)
          ≤ |s| * (1 * max B_qual MW) := mul_le_mul_of_nonneg_left
            (mul_le_mul (hbd₂ _ h1_cb) ((hb_bd _ h1_ball).trans (le_max_left _ _))
              (norm_nonneg _) zero_le_one) (abs_nonneg _)
        _ = B₀ := by dsimp [B₀]; ring
    have hw2 : ‖(s : ℂ) * (f₂ (e t) * φ t)‖ ≤ B₀ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |s| * (‖f₂ (e t)‖ * ‖φ t‖)
          ≤ |s| * (1 * max B_qual MW) := mul_le_mul_of_nonneg_left
            (mul_le_mul (hbd₂ _ h2_cb) (ht.trans (le_max_right _ _))
              (norm_nonneg _) zero_le_one) (abs_nonneg _)
        _ = B₀ := by dsimp [B₀]; ring
    have hsplit :
        A ((r : ℂ) * e t) * cexp ((s : ℂ) * (f₂ ((r : ℂ) * e t) * b ((r : ℂ) * e t))) -
          A (e t) * cexp ((s : ℂ) * (f₂ (e t) * φ t)) =
        (A ((r : ℂ) * e t) - A (e t)) *
          cexp ((s : ℂ) * (f₂ ((r : ℂ) * e t) * b ((r : ℂ) * e t))) +
        A (e t) * (cexp ((s : ℂ) * (f₂ ((r : ℂ) * e t) * b ((r : ℂ) * e t))) -
          cexp ((s : ℂ) * (f₂ (e t) * φ t))) := by ring
    rw [hsplit]
    have hexp1 : ‖cexp ((s : ℂ) * (f₂ ((r : ℂ) * e t) * b ((r : ℂ) * e t)))‖ ≤ Real.exp B₀ := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hw1)
    have hlip := norm_cexp_sub_le hw1 hw2
    have hdiff_arg :
        ‖(s : ℂ) * (f₂ ((r : ℂ) * e t) * b ((r : ℂ) * e t)) -
          (s : ℂ) * (f₂ (e t) * φ t)‖ ≤
        |s| * (B_qual * ‖f₂ ((r : ℂ) * e t) - f₂ (e t)‖ + ‖b ((r : ℂ) * e t) - φ t‖) := by
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hsp : f₂ ((r : ℂ) * e t) * b ((r : ℂ) * e t) - f₂ (e t) * φ t =
          (f₂ ((r : ℂ) * e t) - f₂ (e t)) * b ((r : ℂ) * e t) +
          f₂ (e t) * (b ((r : ℂ) * e t) - φ t) := by ring
      rw [hsp]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hb_bd _ h1_ball) (norm_nonneg _)
      · rw [norm_mul]
        calc ‖f₂ (e t)‖ * ‖b ((r : ℂ) * e t) - φ t‖
            ≤ 1 * ‖b ((r : ℂ) * e t) - φ t‖ :=
              mul_le_mul_of_nonneg_right (hbd₂ _ h2_cb) (norm_nonneg _)
          _ = ‖b ((r : ℂ) * e t) - φ t‖ := one_mul _
    have hterm1 : ‖(A ((r : ℂ) * e t) - A (e t)) *
        cexp ((s : ℂ) * (f₂ ((r : ℂ) * e t) * b ((r : ℂ) * e t)))‖ ≤
        Real.exp B₀ * ‖A ((r : ℂ) * e t) - A (e t)‖ := by
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hexp1 (norm_nonneg _)
    have hterm2 : ‖A (e t) * (cexp ((s : ℂ) * (f₂ ((r : ℂ) * e t) * b ((r : ℂ) * e t))) -
        cexp ((s : ℂ) * (f₂ (e t) * φ t)))‖ ≤
        MA' * Real.exp B₀ * |s| * B_qual * ‖f₂ ((r : ℂ) * e t) - f₂ (e t)‖ +
        MA' * Real.exp B₀ * |s| * ‖b ((r : ℂ) * e t) - φ t‖ := by
      rw [norm_mul]
      calc ‖A (e t)‖ * ‖cexp ((s : ℂ) * (f₂ ((r : ℂ) * e t) * b ((r : ℂ) * e t))) -
            cexp ((s : ℂ) * (f₂ (e t) * φ t))‖
          ≤ MA' * (Real.exp B₀ * (|s| *
              (B_qual * ‖f₂ ((r : ℂ) * e t) - f₂ (e t)‖ + ‖b ((r : ℂ) * e t) - φ t‖))) :=
            mul_le_mul (hMA' _ h2_cb) (hlip.trans (mul_le_mul_of_nonneg_left hdiff_arg
              (Real.exp_pos _).le)) (norm_nonneg _) hMA_nn
        _ = MA' * Real.exp B₀ * |s| * B_qual * ‖f₂ ((r : ℂ) * e t) - f₂ (e t)‖ +
            MA' * Real.exp B₀ * |s| * ‖b ((r : ℂ) * e t) - φ t‖ := by ring
    exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
  exact eLpNorm_le_three_sum hf_meas (Real.exp_pos _).le (by positivity) (by positivity) hpt

private lemma norm_hfun_le_of_dbar_sol
    {R R'' η C₁ M MW : ℝ} {f₁ f₂ F₀ b hfun : ℂ → ℂ} {φ : Lp ℂ 2 μT}
    (hR : 1 < R) (hR'' : 1 < R'') (hη_pos : 0 < η) (hC₁_pos : 0 < C₁) (hMW_nn : 0 ≤ MW)
    (hdiff₁ : DifferentiableOn ℂ f₁ (ball (0 : ℂ) R))
    (hdiff₂ : DifferentiableOn ℂ f₂ (ball (0 : ℂ) R))
    (hbd₁ : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f₁ z‖ ≤ 1)
    (hbd₂ : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f₂ z‖ ≤ 1)
    (hnz_sph : ∀ z ∈ sphere (0 : ℂ) 1, f₁ z ≠ 0 ∧ f₂ z ≠ 0)
    (hF₀_c1 : ContDiffOn ℝ 1 F₀ (ball (0 : ℂ) R''))
    (hF₀_match : ∀ z ∈ ball (0 : ℂ) R'', ‖f₂ z‖ ≤ η / 2 → F₀ z = f₁ z)
    (hF₀_cb_bd : ∀ z ∈ closedBall (0 : ℂ) 1,
      (C₁ * Real.exp M)⁻¹ ≤ ‖F₀ z‖ ∧ ‖F₀ z‖ ≤ C₁ * Real.exp M)
    (hφ_bd : ∀ᵐ t ∂μT, ‖φ t‖ ≤ MW)
    (hhfun_holo : DifferentiableOn ℂ hfun (ball (0 : ℂ) 1))
    (hhfun_eq : ∀ z ∈ ball (0 : ℂ) 1, f₂ z ≠ 0 →
      hfun z = (F₀ z * cexp (f₂ z * b z) - f₁ z) / f₂ z)
    (hu_rad : Tendsto (fun r : ℝ ↦
      eLpNorm (fun t : UnitAddCircle ↦
        F₀ ((r : ℂ) * (AddCircle.toCircle t : ℂ)) *
          cexp (f₂ ((r : ℂ) * (AddCircle.toCircle t : ℂ)) *
            b ((r : ℂ) * (AddCircle.toCircle t : ℂ))) -
          F₀ (AddCircle.toCircle t : ℂ) * cexp (f₂ (AddCircle.toCircle t : ℂ) * φ t)) 2 μT)
      (𝓝[<] (1 : ℝ)) (𝓝 0)) :
    ∀ z ∈ ball (0 : ℂ) 1,
      ‖hfun z‖ ≤ max (MW * Real.exp MW) ((C₁ * Real.exp (M + MW) + 1) / (η / 2)) := by
  let e : UnitAddCircle → ℂ := fun t ↦ (AddCircle.toCircle t : ℂ)
  have he_cont : Continuous e := continuous_subtype_val.comp AddCircle.continuous_toCircle
  have he_mem : ∀ t : UnitAddCircle, e t ∈ closedBall (0 : ℂ) 1 := fun t ↦ by
    rw [mem_closedBall_zero_iff]; exact (Circle.norm_coe _).le
  set Ubd : ℝ := C₁ * Real.exp (M + MW)
  set Hbd : ℝ := max (MW * Real.exp MW) ((Ubd + 1) / (η / 2))
  have hsph_open : IsOpen {z ∈ ball (0 : ℂ) R | f₂ z ≠ 0} :=
    hdiff₂.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_ne
  have hsph_sub : sphere (0 : ℂ) 1 ⊆ {z ∈ ball (0 : ℂ) R | f₂ z ≠ 0} := fun z hz ↦
    ⟨by rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]; exact hR, (hnz_sph z hz).2⟩
  obtain ⟨δs, hδs_pos, hδs_sub⟩ :=
    (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hsph_open hsph_sub
  set r₀ : ℝ := max (1 / 2) (1 - δs / 2)
  have hr₀_lt : r₀ < 1 := max_lt (by norm_num) (by linarith)
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let Aann : Set ℂ := {z : ℂ | r₀ ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
  have hAann_comp : IsCompact Aann := by
    have hcl : IsClosed Aann :=
      (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    exact (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hcl
      fun z hz ↦ mem_closedBall_zero_iff.mpr hz.2
  have hf₂_ne_ann : ∀ z ∈ Aann, f₂ z ≠ 0 := fun z hz ↦ by
    have hpos : 0 < ‖z‖ := hr₀_pos.trans_le hz.1
    let w : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) * z
    have hw : w ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hdist : dist z w < δs := by
      rw [dist_eq_norm, show z - w = ((1 - ‖z‖⁻¹ : ℝ) : ℂ) * z by simp [w]; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1le : 1 ≤ ‖z‖⁻¹ := (one_le_inv₀ hpos).mpr hz.2
      rw [abs_of_nonpos (by linarith), neg_sub, sub_mul, inv_mul_cancel₀ hpos.ne', one_mul]
      have : 1 - δs / 2 ≤ ‖z‖ := (le_max_right _ _).trans hz.1
      linarith
    exact (hδs_sub (mem_thickening_iff.mpr ⟨w, hw, hdist⟩)).2
  have hf₂inv_cont : ContinuousOn (fun z ↦ (f₂ z)⁻¹) Aann :=
    (hdiff₂.continuousOn.mono fun z (hz : z ∈ Aann) ↦
      mem_ball_zero_iff.mpr (hz.2.trans_lt hR)).inv₀ hf₂_ne_ann
  obtain ⟨Mf2i, hMf2i⟩ := hAann_comp.exists_bound_of_continuousOn hf₂inv_cont
  set M2i : ℝ := max Mf2i 0
  have hM2i_nn : 0 ≤ M2i := le_max_right _ _
  have hM2i_bd : ∀ z ∈ Aann, ‖(f₂ z)⁻¹‖ ≤ M2i := fun z hz ↦
    (hMf2i z hz).trans (le_max_left _ _)
  let u_bdry : UnitAddCircle → ℂ := fun t ↦ F₀ (e t) * cexp (f₂ (e t) * φ t)
  let h_bdry : UnitAddCircle → ℂ := fun t ↦ (u_bdry t - f₁ (e t)) / f₂ (e t)
  have hh_bdry_meas : AEStronglyMeasurable h_bdry μT := by
    have hF0_m : AEStronglyMeasurable (fun t ↦ F₀ (e t)) μT :=
      ((hF₀_c1.continuousOn.mono (closedBall_subset_ball hR'')).comp_continuous he_cont
        he_mem).aestronglyMeasurable
    have hf1_m : AEStronglyMeasurable (fun t ↦ f₁ (e t)) μT :=
      ((hdiff₁.continuousOn.mono (closedBall_subset_ball hR)).comp_continuous he_cont
        he_mem).aestronglyMeasurable
    have hf2_m : AEStronglyMeasurable (fun t ↦ f₂ (e t)) μT :=
      ((hdiff₂.continuousOn.mono (closedBall_subset_ball hR)).comp_continuous he_cont
        he_mem).aestronglyMeasurable
    have hf2i_m : AEStronglyMeasurable (fun t ↦ (f₂ (e t))⁻¹) μT :=
      (hf₂inv_cont.comp_continuous he_cont fun t ↦
        ⟨by rw [Circle.norm_coe]; exact hr₀_lt.le, (Circle.norm_coe _).le⟩).aestronglyMeasurable
    have hu_m : AEStronglyMeasurable u_bdry μT :=
      hF0_m.mul (Complex.continuous_exp.comp_aestronglyMeasurable
        (hf2_m.mul (Lp.aestronglyMeasurable φ)))
    exact ((hu_m.sub hf1_m).mul hf2i_m).congr (Eventually.of_forall fun t ↦ by
      simp only [h_bdry, div_eq_mul_inv, Pi.mul_apply, Pi.sub_apply])
  have hu_bdry_le : ∀ t : UnitAddCircle, ‖φ t‖ ≤ MW → ‖u_bdry t‖ ≤ Ubd := fun t ht ↦ by
    dsimp only [u_bdry]
    rw [norm_mul, Complex.norm_exp]
    have hF := (hF₀_cb_bd (e t) (he_mem t)).2
    have hre : (f₂ (e t) * φ t).re ≤ MW := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul]
      calc ‖f₂ (e t)‖ * ‖φ t‖ ≤ 1 * MW :=
            mul_le_mul (hbd₂ _ (he_mem t)) ht (norm_nonneg _) zero_le_one
        _ = MW := one_mul MW
    calc ‖F₀ (e t)‖ * Real.exp (f₂ (e t) * φ t).re
        ≤ (C₁ * Real.exp M) * Real.exp MW :=
          mul_le_mul hF (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le (by positivity)
      _ = Ubd := by dsimp [Ubd]; rw [mul_assoc, ← Real.exp_add]
  have hf₁_rad := tendsto_eLpNorm_continuousOn_closedBall
    (hdiff₁.continuousOn.mono (closedBall_subset_ball hR))
  have hf₂_rad := tendsto_eLpNorm_continuousOn_closedBall
    (hdiff₂.continuousOn.mono (closedBall_subset_ball hR))
  have hh_rad : Tendsto (fun r : ℝ ↦
      eLpNorm (fun t : UnitAddCircle ↦ hfun ((r : ℂ) * e t) - h_bdry t) 2 μT)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    let K1 : ℝ≥0∞ := ENNReal.ofReal M2i
    let K2 : ℝ≥0∞ := ENNReal.ofReal (M2i ^ 2 * (Ubd + 1))
    have hlim_rhs : Tendsto (fun r : ℝ ↦
        K1 * eLpNorm (fun t ↦
          F₀ ((r : ℂ) * e t) * cexp (f₂ ((r : ℂ) * e t) * b ((r : ℂ) * e t)) - u_bdry t) 2 μT +
        (K1 * eLpNorm (fun t ↦ f₁ ((r : ℂ) * e t) - f₁ (e t)) 2 μT +
         K2 * eLpNorm (fun t ↦ f₂ ((r : ℂ) * e t) - f₂ (e t)) 2 μT))
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ ↦ K1 * eLpNorm (fun t ↦
          F₀ ((r : ℂ) * e t) * cexp (f₂ ((r : ℂ) * e t) * b ((r : ℂ) * e t)) - u_bdry t) 2 μT)
          (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        simpa [e, u_bdry] using ENNReal.Tendsto.const_mul hu_rad (Or.inr ENNReal.ofReal_ne_top)
      have h2 : Tendsto (fun r : ℝ ↦ K1 * eLpNorm (fun t ↦ f₁ ((r : ℂ) * e t) - f₁ (e t)) 2 μT)
          (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_mul hf₁_rad (Or.inr ENNReal.ofReal_ne_top)
      have h3 : Tendsto (fun r : ℝ ↦ K2 * eLpNorm (fun t ↦ f₂ ((r : ℂ) * e t) - f₂ (e t)) 2 μT)
          (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_mul hf₂_rad (Or.inr ENNReal.ofReal_ne_top)
      simpa using h1.add (h2.add h3)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ ↦ (0 : ℝ≥0∞))
      tendsto_const_nhds hlim_rhs (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [Ioo_mem_nhdsLT hr₀_lt] with r hr
    have hr_pos : 0 < r := hr₀_pos.trans hr.1
    have hre_ann : ∀ t : UnitAddCircle, (r : ℂ) * e t ∈ Aann := fun t ↦ by
      refine ⟨?_, ?_⟩
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos, Circle.norm_coe,
          mul_one]
        exact hr.1.le
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos, Circle.norm_coe,
          mul_one]
        exact hr.2.le
    have he_ann : ∀ t : UnitAddCircle, e t ∈ Aann := fun t ↦
      ⟨by rw [Circle.norm_coe]; exact hr₀_lt.le, by rw [Circle.norm_coe]⟩
    have hre_ball : ∀ t : UnitAddCircle, (r : ℂ) * e t ∈ ball (0 : ℂ) 1 := fun t ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
        Circle.norm_coe, mul_one]
      exact hr.2
    have hf_meas : AEStronglyMeasurable (fun t : UnitAddCircle ↦ hfun ((r : ℂ) * e t) - h_bdry t)
        μT :=
      (hhfun_holo.continuousOn.comp_continuous (continuous_const.mul he_cont)
        hre_ball).aestronglyMeasurable.sub hh_bdry_meas
    have hpt : ∀ᵐ t ∂μT,
        ‖hfun ((r : ℂ) * e t) - h_bdry t‖ ≤
        M2i * ‖F₀ ((r : ℂ) * e t) * cexp (f₂ ((r : ℂ) * e t) * b ((r : ℂ) * e t)) - u_bdry t‖ +
          (M2i * ‖f₁ ((r : ℂ) * e t) - f₁ (e t)‖ +
           M2i ^ 2 * (Ubd + 1) * ‖f₂ ((r : ℂ) * e t) - f₂ (e t)‖) := by
      filter_upwards [hφ_bd] with t ht
      have hne1 : f₂ ((r : ℂ) * e t) ≠ 0 := hf₂_ne_ann _ (hre_ann t)
      have hne2 : f₂ (e t) ≠ 0 := hf₂_ne_ann _ (he_ann t)
      rw [hhfun_eq _ (hre_ball t) hne1]
      dsimp only [h_bdry]
      set U1 : ℂ := F₀ ((r : ℂ) * e t) * cexp (f₂ ((r : ℂ) * e t) * b ((r : ℂ) * e t))
      have hsp : (U1 - f₁ ((r : ℂ) * e t)) / f₂ ((r : ℂ) * e t) -
          (u_bdry t - f₁ (e t)) / f₂ (e t) =
          (f₂ ((r : ℂ) * e t))⁻¹ * (U1 - u_bdry t) -
          (f₂ ((r : ℂ) * e t))⁻¹ * (f₁ ((r : ℂ) * e t) - f₁ (e t)) -
          (f₂ ((r : ℂ) * e t))⁻¹ * (f₂ (e t))⁻¹ * (u_bdry t - f₁ (e t)) *
            (f₂ ((r : ℂ) * e t) - f₂ (e t)) := by
        field_simp [hne1, hne2]; ring
      rw [hsp]
      have hnum : ‖u_bdry t - f₁ (e t)‖ ≤ Ubd + 1 :=
        (norm_sub_le _ _).trans (add_le_add (hu_bdry_le t ht) (hbd₁ _ (he_mem t)))
      have hi1 := hM2i_bd _ (hre_ann t)
      have hi2 := hM2i_bd _ (he_ann t)
      have htri1 := norm_sub_le
        ((f₂ ((r : ℂ) * e t))⁻¹ * (U1 - u_bdry t) -
          (f₂ ((r : ℂ) * e t))⁻¹ * (f₁ ((r : ℂ) * e t) - f₁ (e t)))
        ((f₂ ((r : ℂ) * e t))⁻¹ * (f₂ (e t))⁻¹ * (u_bdry t - f₁ (e t)) *
          (f₂ ((r : ℂ) * e t) - f₂ (e t)))
      have htri2 := norm_sub_le
        ((f₂ ((r : ℂ) * e t))⁻¹ * (U1 - u_bdry t))
        ((f₂ ((r : ℂ) * e t))⁻¹ * (f₁ ((r : ℂ) * e t) - f₁ (e t)))
      have ht1 : ‖(f₂ ((r : ℂ) * e t))⁻¹ * (U1 - u_bdry t)‖ ≤ M2i * ‖U1 - u_bdry t‖ := by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right hi1 (norm_nonneg _)
      have ht2 : ‖(f₂ ((r : ℂ) * e t))⁻¹ * (f₁ ((r : ℂ) * e t) - f₁ (e t))‖ ≤
          M2i * ‖f₁ ((r : ℂ) * e t) - f₁ (e t)‖ := by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right hi1 (norm_nonneg _)
      have ht3 : ‖(f₂ ((r : ℂ) * e t))⁻¹ * (f₂ (e t))⁻¹ * (u_bdry t - f₁ (e t)) *
          (f₂ ((r : ℂ) * e t) - f₂ (e t))‖ ≤
          M2i ^ 2 * (Ubd + 1) * ‖f₂ ((r : ℂ) * e t) - f₂ (e t)‖ := by
        simp only [norm_mul]
        have hsq : ‖(f₂ ((r : ℂ) * e t))⁻¹‖ * ‖(f₂ (e t))⁻¹‖ ≤ M2i ^ 2 := by
          rw [sq]; exact mul_le_mul hi1 hi2 (norm_nonneg _) hM2i_nn
        have hp := mul_le_mul hsq hnum (norm_nonneg _) (sq_nonneg M2i)
        exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      linarith only [htri1, htri2, ht1, ht2, ht3]
    exact eLpNorm_le_three_sum hf_meas hM2i_nn hM2i_nn (by positivity) hpt
  have hh_bdry_bd : ∀ᵐ t ∂μT, ‖h_bdry t‖ ≤ Hbd := by
    filter_upwards [hφ_bd] with t ht
    have hne2 : f₂ (e t) ≠ 0 :=
      (hnz_sph (e t) (by rw [mem_sphere_zero_iff_norm]; exact Circle.norm_coe _)).2
    by_cases hlt : ‖f₂ (e t)‖ ≤ η / 2
    · refine le_trans ?_ (le_max_left _ _)
      have hF1 : F₀ (e t) = f₁ (e t) :=
        hF₀_match (e t) (closedBall_subset_ball hR'' (he_mem t)) hlt
      have heq : h_bdry t = f₁ (e t) * φ t * expRem (-(f₂ (e t) * φ t)) := by
        dsimp only [h_bdry, u_bdry]
        rw [hF1]
        exact expRem_div_eq hne2
      rw [heq, norm_mul, norm_mul]
      have harg : ‖-(f₂ (e t) * φ t)‖ ≤ MW := by
        rw [norm_neg, norm_mul]
        calc ‖f₂ (e t)‖ * ‖φ t‖ ≤ 1 * MW :=
              mul_le_mul (hbd₂ _ (he_mem t)) ht (norm_nonneg _) zero_le_one
          _ = MW := one_mul MW
      calc ‖f₁ (e t)‖ * ‖φ t‖ * ‖expRem (-(f₂ (e t) * φ t))‖
          ≤ (1 * MW) * Real.exp MW :=
            mul_le_mul (mul_le_mul (hbd₁ _ (he_mem t)) ht (norm_nonneg _) zero_le_one)
              ((norm_expRem_le _).trans (Real.exp_le_exp.mpr harg)) (norm_nonneg _) (by positivity)
        _ = MW * Real.exp MW := by rw [one_mul]
    · push Not at hlt
      refine le_trans ?_ (le_max_right _ _)
      dsimp only [h_bdry]
      rw [norm_div]
      have hnum : ‖u_bdry t - f₁ (e t)‖ ≤ Ubd + 1 :=
        (norm_sub_le _ _).trans (add_le_add (hu_bdry_le t ht) (hbd₁ _ (he_mem t)))
      exact div_le_div₀ (by positivity) hnum (by positivity) hlt.le
  exact norm_le_of_holomorphic_tendsto_eLpNorm hhfun_holo hh_bdry_meas hh_bdry_bd hh_rad

/-- **Theorem A (Wolff Exponential Reduction)**: given `SmoothWickData δ ε f₁ f₂`, a holomorphic
Schwarz-symmetric unit `G` on `ball 0 R'` (`1 < R' ≤ R`, `C₁⁻¹ ≤ ‖G‖ ≤ C₁` on `closedBall 0 1`),
and a bounded holomorphic Schwarz-symmetric logarithm `ℓ` of `f₁ / G` on
`{z ∈ ball 0 R' | ‖f₂ z‖ < η}` (`0 < η < δ / 2`, `‖ℓ‖ ≤ M` on `U ∩ closedBall 0 1`), there exists
a bounded unit-Bézout solution in `HInftyRealSubalg` with bound `wolffApproxBezoutBound δ η C₁ M`.
-/
theorem hasBoundedUnitBezoutSolution_of_holo_log_approx
    {δ ε η C₁ M R' : ℝ} {f₁ f₂ G ℓ : ℂ → ℂ}
    (h : SmoothWickData δ ε f₁ f₂)
    (hη_pos : 0 < η) (hη_lt : η < δ / 2) (hC₁ : 1 ≤ C₁) (hM : 0 ≤ M) (hR' : 1 < R')
    (hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) R'))
    (hG_sym : ∀ z ∈ ball (0 : ℂ) R', conj (G (conj z)) = G z)
    (hG_bd : ∀ z ∈ closedBall (0 : ℂ) 1, C₁⁻¹ ≤ ‖G z‖ ∧ ‖G z‖ ≤ C₁)
    (hℓ_diff : DifferentiableOn ℂ ℓ {z ∈ ball (0 : ℂ) R' | ‖f₂ z‖ < η})
    (hℓ_sym : ∀ z ∈ ball (0 : ℂ) R', ‖f₂ z‖ < η → conj (ℓ (conj z)) = ℓ z)
    (hℓ_exp : ∀ z ∈ ball (0 : ℂ) R', ‖f₂ z‖ < η → cexp (ℓ z) = f₁ z / G z)
    (hℓ_bd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f₂ z‖ < η → ‖ℓ z‖ ≤ M) :
    Ring.HasBoundedUnitBezoutSolution (wolffApproxBezoutBound δ η C₁ M) h.toLeft h.toRight := by
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le hC₁
  obtain ⟨R'', F₀, μ, b, φ, B_qual, hR'', hF₀_c1, hF₀_ne, hF₀_sym, hF₀_dbar, hF₀_match,
      hμ_zero_small, hF₀_cb_bd, hBq_nn, hb_c1, hb_dbar, hb_sym, hb_bd, hMW_nn, hφ_bd, hb_rad⟩ :=
    wolff_dbar_data_of_holo_log_approx h hη_pos hη_lt hC₁ hM hR' hG_diff hG_sym hG_bd hℓ_diff
      hℓ_sym hℓ_exp hℓ_bd
  obtain ⟨R, hR, hdiff₁, hdiff₂, hsym₁, hsym₂, hbd₁, hbd₂, _, hnz_sph, _⟩ := h
  set MW : ℝ := wolffMW δ η C₁ M
  let u : ℂ → ℂ := fun z ↦ F₀ z * cexp (f₂ z * b z)
  let uinv : ℂ → ℂ := fun z ↦ (F₀ z)⁻¹ * cexp (-(f₂ z * b z))
  let hfun : ℂ → ℂ := fun z ↦
    if f₂ z = 0 then f₁ z * b z * expRem (-(f₂ z * b z)) else (u z - f₁ z) / f₂ z
  have hu_holo : DifferentiableOn ℂ u (ball (0 : ℂ) 1) := by
    intro z hz
    have hz'' : z ∈ ball (0 : ℂ) R'' := ball_subset_ball hR''.le hz
    have hF_d : DifferentiableAt ℝ F₀ z :=
      ((hF₀_c1 z hz'').contDiffAt (isOpen_ball.mem_nhds hz'')).differentiableAt one_ne_zero
    have hf₂_h : DifferentiableAt ℂ f₂ z :=
      hdiff₂.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hR.le hz))
    have hb_d : DifferentiableAt ℝ b z :=
      ((hb_c1 z hz).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
    have hf₂b_d : DifferentiableAt ℝ (fun w ↦ f₂ w * b w) z :=
      (hf₂_h.restrictScalars ℝ).mul hb_d
    have hexp_d : DifferentiableAt ℝ (fun w ↦ cexp (f₂ w * b w)) z :=
      ((Complex.hasDerivAt_exp _).differentiableAt.restrictScalars ℝ).comp z hf₂b_d
    have hu_d : DifferentiableAt ℝ u z := hF_d.mul hexp_d
    have h0 : TauCeti.conjWirtingerDeriv u z 1 = 0 := by
      have hp := TauCeti.conjWirtingerDeriv_smul_apply hF_d hexp_d 1
      have hp2 := TauCeti.conjWirtingerDeriv_smul_apply (hf₂_h.restrictScalars ℝ) hb_d 1
      have hf₂0 : TauCeti.conjWirtingerDeriv f₂ z 1 = 0 :=
        congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1) hf₂_h.conjWirtingerDeriv_eq_zero
      have hexp_dbar : TauCeti.conjWirtingerDeriv (fun w ↦ cexp (f₂ w * b w)) z 1 =
          cexp (f₂ z * b z) * (f₂ z * μ z) := by
        let E : ℂ := cexp (f₂ z * b z)
        let LE : ℂ →L[ℝ] ℂ :=
          (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) E).restrictScalars ℝ
        have hLE : ∀ v : ℂ, LE v = v * E := fun v ↦ by
          change ((1 : ℂ →L[ℂ] ℂ) v) • E = v * E; simp [smul_eq_mul]
        have hfd_exp : HasFDerivAt cexp LE (f₂ z * b z) :=
          (Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ
        have hfd_c : fderiv ℝ (fun w ↦ cexp (f₂ w * b w)) z =
            LE.comp (fderiv ℝ (fun w ↦ f₂ w * b w) z) :=
          (hfd_exp.comp z hf₂b_d.hasFDerivAt).fderiv
        rw [TauCeti.conjWirtingerDeriv_apply, hfd_c]
        simp only [ContinuousLinearMap.comp_apply, hLE, smul_eq_mul, mul_one]
        have hfb : TauCeti.conjWirtingerDeriv (fun w ↦ f₂ w * b w) z 1 = f₂ z * μ z := by
          simp only [smul_eq_mul] at hp2
          rw [hp2, hb_dbar z hz, hf₂0, zero_mul, add_zero]
        rw [← hfb, TauCeti.conjWirtingerDeriv_apply]
        simp only [smul_eq_mul, mul_one]; ring
      simp only [smul_eq_mul] at hp
      change TauCeti.conjWirtingerDeriv (fun w ↦ F₀ w * cexp (f₂ w * b w)) z 1 = 0
      rw [hp, hF₀_dbar z hz'', hexp_dbar]; ring
    exact ((TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hu_d).mpr
      h0).differentiableWithinAt
  have hu_ne : ∀ z ∈ ball (0 : ℂ) 1, u z ≠ 0 := fun z hz ↦
    mul_ne_zero (hF₀_ne z (ball_subset_ball hR''.le hz)) (Complex.exp_ne_zero _)
  have huinv_eq : ∀ z ∈ ball (0 : ℂ) 1, uinv z = (u z)⁻¹ := fun z _ ↦ by
    simp only [uinv, u, Complex.exp_neg, mul_inv_rev]; ring
  have huinv_holo : DifferentiableOn ℂ uinv (ball (0 : ℂ) 1) :=
    (hu_holo.inv hu_ne).congr fun z hz ↦ huinv_eq z hz
  have hhfun_holo : DifferentiableOn ℂ hfun (ball (0 : ℂ) 1) := by
    intro z hz
    by_cases h0 : f₂ z = 0
    · have hsmall : IsOpen {w ∈ ball (0 : ℂ) 1 | ‖f₂ w‖ < η / 2} :=
        ((hdiff₂.mono (ball_subset_ball hR.le)).continuousOn.norm).isOpen_inter_preimage
          isOpen_ball isOpen_Iio
      have hz_sm : z ∈ {w ∈ ball (0 : ℂ) 1 | ‖f₂ w‖ < η / 2} :=
        ⟨hz, by rw [h0, norm_zero]; positivity⟩
      have hb_holo_sm : DifferentiableOn ℂ b {w ∈ ball (0 : ℂ) 1 | ‖f₂ w‖ < η / 2} := by
        intro w hw
        have hw_d : DifferentiableAt ℝ b w :=
          ((hb_c1 w hw.1).contDiffAt (isOpen_ball.mem_nhds hw.1)).differentiableAt one_ne_zero
        have hμ0 : μ w = 0 := hμ_zero_small w (ball_subset_ball hR''.le hw.1) hw.2
        exact ((TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hw_d).mpr
          (by rw [hb_dbar w hw.1, hμ0])).differentiableWithinAt
      have hev : hfun =ᶠ[𝓝 z] fun w ↦ f₁ w * b w * expRem (-(f₂ w * b w)) := by
        filter_upwards [hsmall.mem_nhds hz_sm] with w hw
        dsimp only [hfun]
        split_ifs with hw0
        · rfl
        · have hF1 : F₀ w = f₁ w := hF₀_match w (ball_subset_ball hR''.le hw.1) hw.2.le
          dsimp only [u]
          rw [hF1]
          exact expRem_div_eq hw0
      have hf₁_at : DifferentiableAt ℂ f₁ z :=
        hdiff₁.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hR.le hz))
      have hf₂_at : DifferentiableAt ℂ f₂ z :=
        hdiff₂.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hR.le hz))
      have hb_at : DifferentiableAt ℂ b z := hb_holo_sm.differentiableAt (hsmall.mem_nhds hz_sm)
      have hd : DifferentiableAt ℂ (fun w ↦ f₁ w * b w * expRem (-(f₂ w * b w))) z :=
        (hf₁_at.mul hb_at).mul
          (differentiable_expRem.differentiableAt.comp z (hf₂_at.mul hb_at).neg)
      exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
    · have hnz_open : IsOpen {w ∈ ball (0 : ℂ) 1 | f₂ w ≠ 0} :=
        (hdiff₂.mono (ball_subset_ball hR.le)).continuousOn.isOpen_inter_preimage
          isOpen_ball isOpen_ne
      have hev : hfun =ᶠ[𝓝 z] fun w ↦ (u w - f₁ w) / f₂ w := by
        filter_upwards [hnz_open.mem_nhds ⟨hz, h0⟩] with w hw
        simp [hfun, hw.2]
      have hu_at : DifferentiableAt ℂ u z := hu_holo.differentiableAt (isOpen_ball.mem_nhds hz)
      have hf₁_at : DifferentiableAt ℂ f₁ z :=
        hdiff₁.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hR.le hz))
      have hf₂_at : DifferentiableAt ℂ f₂ z :=
        hdiff₂.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hR.le hz))
      exact (((hu_at.sub hf₁_at).div hf₂_at h0).congr_of_eventuallyEq hev).differentiableWithinAt
  let e : UnitAddCircle → ℂ := fun t ↦ (AddCircle.toCircle t : ℂ)
  have he_cont : Continuous e := continuous_subtype_val.comp AddCircle.continuous_toCircle
  have he_mem : ∀ t : UnitAddCircle, e t ∈ closedBall (0 : ℂ) 1 := fun t ↦ by
    rw [mem_closedBall_zero_iff]; exact (Circle.norm_coe _).le
  set Ubd : ℝ := C₁ * Real.exp (M + MW)
  have hUbd_pos : 0 < Ubd := by positivity
  have hu_rad := tendsto_eLpNorm_mul_exp hR hdiff₂ hbd₂ hBq_nn hb_c1.continuousOn hb_bd hφ_bd
    hb_rad 1 (hF₀_c1.continuousOn.mono (closedBall_subset_ball hR''))
  have hu_bd : ∀ z ∈ ball (0 : ℂ) 1, ‖u z‖ ≤ Ubd := by
    have hψ_meas : AEStronglyMeasurable
        (fun t : UnitAddCircle ↦ F₀ (e t) * cexp (f₂ (e t) * φ t)) μT :=
      ((hF₀_c1.continuousOn.mono (closedBall_subset_ball hR'')).comp_continuous he_cont
        he_mem).aestronglyMeasurable.mul
        (Complex.continuous_exp.comp_aestronglyMeasurable
          (((hdiff₂.continuousOn.mono (closedBall_subset_ball hR)).comp_continuous he_cont
            he_mem).aestronglyMeasurable.mul (Lp.aestronglyMeasurable φ)))
    have hψ_bd : ∀ᵐ t ∂μT, ‖F₀ (e t) * cexp (f₂ (e t) * φ t)‖ ≤ Ubd := by
      filter_upwards [hφ_bd] with t ht
      rw [norm_mul, Complex.norm_exp]
      have hF := (hF₀_cb_bd (e t) (he_mem t)).2
      have hre : (f₂ (e t) * φ t).re ≤ MW := by
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul]
        calc ‖f₂ (e t)‖ * ‖φ t‖ ≤ 1 * MW :=
              mul_le_mul (hbd₂ _ (he_mem t)) ht (norm_nonneg _) zero_le_one
          _ = MW := one_mul MW
      calc ‖F₀ (e t)‖ * Real.exp (f₂ (e t) * φ t).re
          ≤ (C₁ * Real.exp M) * Real.exp MW :=
            mul_le_mul hF (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le (by positivity)
        _ = Ubd := by dsimp [Ubd]; rw [mul_assoc, ← Real.exp_add]
    exact norm_le_of_holomorphic_tendsto_eLpNorm hu_holo hψ_meas hψ_bd (by
      simpa [u, e] using hu_rad)
  have huinv_bd : ∀ z ∈ ball (0 : ℂ) 1, ‖uinv z‖ ≤ Ubd := by
    have hF₀inv_cont : ContinuousOn (fun z ↦ (F₀ z)⁻¹) (closedBall (0 : ℂ) 1) :=
      (hF₀_c1.continuousOn.mono (closedBall_subset_ball hR'')).inv₀
        fun z hz ↦ hF₀_ne z (closedBall_subset_ball hR'' hz)
    have hrad := tendsto_eLpNorm_mul_exp hR hdiff₂ hbd₂ hBq_nn hb_c1.continuousOn hb_bd hφ_bd
      hb_rad (-1) hF₀inv_cont
    have hψ_meas : AEStronglyMeasurable
        (fun t : UnitAddCircle ↦ (F₀ (e t))⁻¹ * cexp (-(f₂ (e t) * φ t))) μT :=
      (hF₀inv_cont.comp_continuous he_cont he_mem).aestronglyMeasurable.mul
        (Complex.continuous_exp.comp_aestronglyMeasurable
          (((hdiff₂.continuousOn.mono (closedBall_subset_ball hR)).comp_continuous he_cont
            he_mem).aestronglyMeasurable.mul (Lp.aestronglyMeasurable φ)).neg)
    have hψ_bd : ∀ᵐ t ∂μT, ‖(F₀ (e t))⁻¹ * cexp (-(f₂ (e t) * φ t))‖ ≤ Ubd := by
      filter_upwards [hφ_bd] with t ht
      rw [norm_mul, norm_inv, Complex.norm_exp]
      have hF : ‖F₀ (e t)‖⁻¹ ≤ C₁ * Real.exp M := by
        simpa [inv_inv] using inv_anti₀ (inv_pos.mpr (by positivity : 0 < C₁ * Real.exp M))
          (hF₀_cb_bd (e t) (he_mem t)).1
      have hre : (-(f₂ (e t) * φ t)).re ≤ MW := by
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_neg, norm_mul]
        calc ‖f₂ (e t)‖ * ‖φ t‖ ≤ 1 * MW :=
              mul_le_mul (hbd₂ _ (he_mem t)) ht (norm_nonneg _) zero_le_one
          _ = MW := one_mul MW
      calc ‖F₀ (e t)‖⁻¹ * Real.exp (-(f₂ (e t) * φ t)).re
          ≤ (C₁ * Real.exp M) * Real.exp MW :=
            mul_le_mul hF (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le (by positivity)
        _ = Ubd := by dsimp [Ubd]; rw [mul_assoc, ← Real.exp_add]
    exact norm_le_of_holomorphic_tendsto_eLpNorm huinv_holo hψ_meas hψ_bd (by
      simpa [uinv, e] using hrad)
  set Hbd : ℝ := max (MW * Real.exp MW) ((Ubd + 1) / (η / 2))
  have hHbd_nn : 0 ≤ Hbd := le_trans (mul_nonneg hMW_nn (Real.exp_pos _).le) (le_max_left _ _)
  have hhfun_bd : ∀ z ∈ ball (0 : ℂ) 1, ‖hfun z‖ ≤ Hbd :=
    norm_hfun_le_of_dbar_sol (b := b) hR hR'' hη_pos hC₁_pos hMW_nn hdiff₁ hdiff₂ hbd₁ hbd₂ hnz_sph
      hF₀_c1 hF₀_match hF₀_cb_bd hφ_bd hhfun_holo
      (fun z _ hne ↦ by simp [hfun, hne, u]) (by simpa [one_mul] using hu_rad)
  -- Schwarz symmetry of `u`, `uinv`, and `hfun` on `ball 0 1`.
  have hu_sym : ∀ z ∈ ball (0 : ℂ) 1, conj (u (conj z)) = u z := fun z hz ↦ by
    simp only [u, map_mul, hF₀_sym z (ball_subset_ball hR''.le hz), ← Complex.exp_conj,
      hsym₂ z (ball_subset_ball hR.le hz), hb_sym z hz]
  have huinv_sym : ∀ z ∈ ball (0 : ℂ) 1, conj (uinv (conj z)) = uinv z := fun z hz ↦ by
    simp only [uinv, map_mul, map_inv₀, hF₀_sym z (ball_subset_ball hR''.le hz), ← Complex.exp_conj,
      map_neg, hsym₂ z (ball_subset_ball hR.le hz), hb_sym z hz]
  have hhfun_sym : ∀ z ∈ ball (0 : ℂ) 1, conj (hfun (conj z)) = hfun z := by
    intro z hz
    have hf₂_c : conj (f₂ (conj z)) = f₂ z := hsym₂ z (ball_subset_ball hR.le hz)
    dsimp only [hfun]
    by_cases h0 : f₂ z = 0
    · have hc0 : f₂ (conj z) = 0 := by
        have := congrArg conj hf₂_c; simpa [h0] using this
      simp only [hc0, h0, ↓reduceIte, map_mul, hsym₁ z (ball_subset_ball hR.le hz), hb_sym z hz,
        zero_mul, neg_zero, expRem_zero_eq, map_one]
    · have hc0 : f₂ (conj z) ≠ 0 := fun hc ↦ h0 (by rw [← hf₂_c, hc, map_zero])
      simp only [hc0, h0, ↓reduceIte, map_div₀, map_sub, hu_sym z hz,
        hsym₁ z (ball_subset_ball hR.le hz), hf₂_c]
  -- Assemble `g₁ = uinv` (unit with inverse `u`) and `g₂ = hfun * uinv`.
  let uAlg : HInftyRealSubalg := mkHInftyReal hu_holo hu_bd hu_sym
  let uinvAlg : HInftyRealSubalg := mkHInftyReal huinv_holo huinv_bd huinv_sym
  let hAlg : HInftyRealSubalg := mkHInftyReal hhfun_holo hhfun_bd hhfun_sym
  have hu_mul : uinvAlg * uAlg = 1 := by
    apply Subtype.ext; apply Subtype.ext; ext z
    change uinv z.1 * u z.1 = 1
    rw [huinv_eq z.1 z.2, inv_mul_cancel₀ (hu_ne z.1 z.2)]
  let g₁ : HInftyRealSubalgˣ :=
    { val := uinvAlg
      inv := uAlg
      val_inv := hu_mul
      inv_val := by rw [mul_comm]; exact hu_mul }
  let g₂ : HInftyRealSubalg := hAlg * uinvAlg
  have hbd_eq : wolffApproxBezoutBound δ η C₁ M = max Ubd Hbd * Ubd := by
    rfl
  have hUbd_ge1 : 1 ≤ Ubd := by
    calc (1 : ℝ) ≤ C₁ * 1 := by linarith
      _ ≤ C₁ * Real.exp (M + MW) :=
          mul_le_mul_of_nonneg_left (Real.one_le_exp (add_nonneg hM hMW_nn)) hC₁_pos.le
  refine ⟨g₁, g₂, ?_, ?_, ?_, ?_⟩
  · rw [hbd_eq]
    change ‖uinvAlg‖ ≤ max Ubd Hbd * Ubd
    exact (norm_mkHInftyReal_le hUbd_pos.le _ _ _).trans
      (le_trans (le_max_left Ubd Hbd)
        (le_mul_of_one_le_right (le_trans hUbd_pos.le (le_max_left _ _)) hUbd_ge1))
  · rw [hbd_eq]
    change ‖uAlg‖ ≤ max Ubd Hbd * Ubd
    exact (norm_mkHInftyReal_le hUbd_pos.le _ _ _).trans
      (le_trans (le_max_left Ubd Hbd)
        (le_mul_of_one_le_right (le_trans hUbd_pos.le (le_max_left _ _)) hUbd_ge1))
  · rw [hbd_eq]
    calc ‖hAlg * uinvAlg‖ ≤ ‖hAlg‖ * ‖uinvAlg‖ := norm_mul_le hAlg uinvAlg
      _ ≤ Hbd * Ubd := mul_le_mul (norm_mkHInftyReal_le hHbd_nn _ _ _)
          (norm_mkHInftyReal_le hUbd_pos.le _ _ _) (norm_nonneg _) hHbd_nn
      _ ≤ max Ubd Hbd * Ubd := mul_le_mul_of_nonneg_right (le_max_right _ _) hUbd_pos.le
  · apply Subtype.ext; apply Subtype.ext; ext z
    change f₁ z.1 * uinv z.1 + f₂ z.1 * (hfun z.1 * uinv z.1) = 1
    have hfh : f₁ z.1 + f₂ z.1 * hfun z.1 = u z.1 := by
      by_cases h0 : f₂ z.1 = 0
      · have hF1 : F₀ z.1 = f₁ z.1 :=
          hF₀_match z.1 (ball_subset_ball hR''.le z.2) (by rw [h0, norm_zero]; positivity)
        simp [u, h0, hF1]
      · simp [hfun, h0, mul_div_cancel₀ _ h0]
    calc f₁ z.1 * uinv z.1 + f₂ z.1 * (hfun z.1 * uinv z.1)
        = (f₁ z.1 + f₂ z.1 * hfun z.1) * uinv z.1 := by ring
      _ = u z.1 * (u z.1)⁻¹ := by rw [hfh, huinv_eq z.1 z.2]
      _ = 1 := mul_inv_cancel₀ (hu_ne z.1 z.2)


end Complex.WickLog
