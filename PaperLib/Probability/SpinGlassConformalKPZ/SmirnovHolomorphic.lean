/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SpinGlassConformalKPZ.SmirnovCompact

/-!
# Discrete-to-Continuum Morera Holomorphicity, Orientation Exclusion, and Cardy Identification

This module proves that the subsequential limits `(hA, hB, hC)` from `SmirnovCompact` satisfy
Morera's condition on every rectangle inside `S.Ω`, identifies them uniquely as the Carleson–Cardy
barycentric coordinates pulled back by `S.φ`, rules out the reversed (CW) boundary orientation, and
proves boundary convergence of `smirnovHB` at the marked boundary edge:
1. `CardyChart.differentiableOn_limit_combo`: discrete-to-continuum rectangular contour convergence
   for both `G = hA + hB + hC` (`isF = false`) and `F = hA + ω hB + ω² hC` (`isF = true`).
2. `CardyChart.eventually_idx1_lt_idx2`: excludes the CW orientation via `cardy_impossible_cw`.
3. `CardyChart.tendsto_obsHB_evalVert`: full-limit convergence `obsHB true δ (evalVert δ z) →
   cardyHB (S.φ z)` for every interior point `z ∈ S.Ω` via `cardy_uniqueness_ccw`.
4. `CardyChart.tendsto_smirnovHB_markEdge`: boundary convergence
   `smirnovHB (S.approxDom δ) (corner0 S δ) (idx1 S δ) (idx2 S δ) (markEdge S t δ).1 →
   S.x - 3 * S.ε` for `t = 1 - S.x + 3 * S.ε`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open PaperLib.Probability

namespace ProbabilityTheory

private lemma sqrt3_pos_sh : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt3_sq_sh : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

private lemma sqrt3_lt_two_sh : Real.sqrt 3 < 2 := by
  nlinarith [sqrt3_sq_sh, sqrt3_pos_sh]

private lemma one_lt_sqrt3_sh : (1 : ℝ) < Real.sqrt 3 := by
  nlinarith [sqrt3_sq_sh, sqrt3_pos_sh]

private lemma eventually_arm5_small {R η : ℝ} (_hR : 0 < R) (hη : 0 < η) :
    ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ < δ₀ → 3 * armConst * ((5 * δ) / R) ^ armExp < η := by
  have hcont : ContinuousAt (fun t : ℝ ↦ 3 * armConst * ((5 * t) / R) ^ armExp) 0 :=
    (continuous_const.mul ((Real.continuous_rpow_const armExp_pos.le).comp
      ((continuous_const.mul continuous_id).div_const R))).continuousAt
  have hval : 3 * armConst * ((5 * (0 : ℝ)) / R) ^ armExp = 0 := by
    rw [mul_zero, zero_div, Real.zero_rpow armExp_pos.ne', mul_zero]
  obtain ⟨r, hr, hmap⟩ := Metric.continuousAt_iff.mp hcont η hη
  refine ⟨r, hr, fun δ hδ hδr ↦ ?_⟩
  have hd : dist δ 0 < r := by rwa [Real.dist_eq, sub_zero, abs_of_pos hδ]
  have hlt := hmap hd
  rw [hval, Real.dist_eq, sub_zero] at hlt
  exact (le_abs_self _).trans_lt hlt

private lemma eventually_arm_small_sh {R η : ℝ} (_hR : 0 < R) (hη : 0 < η) :
    ∃ r > 0, armConst * ((2 * r) / R) ^ armExp < η := by
  have hcont : ContinuousAt (fun t : ℝ ↦ armConst * ((2 * t) / R) ^ armExp) 0 :=
    (continuous_const.mul ((Real.continuous_rpow_const armExp_pos.le).comp
      ((continuous_const.mul continuous_id).div_const R))).continuousAt
  have hval : armConst * ((2 * (0 : ℝ)) / R) ^ armExp = 0 := by
    rw [mul_zero, zero_div, Real.zero_rpow armExp_pos.ne', mul_zero]
  obtain ⟨r, hr, hmap⟩ := Metric.continuousAt_iff.mp hcont η hη
  refine ⟨r / 2, half_pos hr, ?_⟩
  have hd : dist (r / 2) 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith
  have hlt := hmap hd
  rw [hval, Real.dist_eq, sub_zero] at hlt
  exact (le_abs_self _).trans_lt hlt

/-! ### Section 1: Discrete-to-Continuum Morera Convergence on Rectangles -/

private def comboCoeffB (isF : Bool) : ℂ := if isF then smirnovOmega else 1

private def comboCoeffC (isF : Bool) : ℂ := if isF then smirnovOmega ^ 2 else 1

private lemma norm_comboCoeffB (isF : Bool) : ‖comboCoeffB isF‖ = 1 := by
  cases isF <;> simp [comboCoeffB, norm_smirnovOmega]

private lemma norm_comboCoeffC (isF : Bool) : ‖comboCoeffC isF‖ = 1 := by
  cases isF <;> simp [comboCoeffC, norm_smirnovOmega]

private def CardyChart.obsEdge (S : CardyChart) (ccw isF : Bool) (δ : ℝ)
    (u v : HexVertex) : ℂ :=
  if isF then
    smirnovFEdge (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)
      (S.k1Of ccw δ) (S.k2Of ccw δ) u v
  else
    smirnovGEdge (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)
      (S.k1Of ccw δ) (S.k2Of ccw δ) u v

private def CardyChart.obsCombo (S : CardyChart) (ccw isF : Bool) (δ : ℝ)
    (v : HexVertex) : ℂ :=
  (S.obsHA ccw δ v : ℂ) + comboCoeffB isF * (S.obsHB ccw δ v : ℂ) +
    comboCoeffC isF * (S.obsHC ccw δ v : ℂ)

private lemma CardyChart.obsEdge_symm (S : CardyChart) (ccw isF : Bool) (δ : ℝ)
    (u v : HexVertex) : S.obsEdge ccw isF δ u v = S.obsEdge ccw isF δ v u := by
  cases isF
  · exact smirnovGEdge_symm _ _ _ _ _ _
  · exact smirnovFEdge_symm _ _ _ _ _ _

private lemma CardyChart.obsEdge_vertex_sum_zero (S : CardyChart) (ccw isF : Bool) {δ : ℝ}
    (hD : IsHexJordanDomain (S.approxDom δ))
    (he₀ : PaperLib.Probability.CardyChart.corner0 S δ ∈ bdryEdges (S.approxDom δ))
    (hc : IsThreeArcCorners (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)
      (S.k1Of ccw δ) (S.k2Of ccw δ))
    {z : HexVertex} (hz : IsInteriorHexVertex (S.approxDom δ) z) :
    ∑ j : Fin 3, S.obsEdge ccw isF δ z (hexNeighbor z j) *
      (hexEmbed (hexNeighbor z j) - hexEmbed z) = 0 := by
  cases isF
  · exact smirnovGEdge_vertex_sum_zero hD he₀ hc hz
  · exact smirnovFEdge_vertex_sum_zero hD he₀ hc hz

private lemma CardyChart.norm_obsEdge_sub_obsCombo_le (S : CardyChart) (ccw isF : Bool) {δ R : ℝ}
    (hD : IsHexJordanDomain (S.approxDom δ))
    (he₀ : PaperLib.Probability.CardyChart.corner0 S δ ∈ bdryEdges (S.approxDom δ))
    (hc : IsThreeArcCorners (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)
      (S.k1Of ccw δ) (S.k2Of ccw δ))
    {z : HexVertex} (hz : IsInteriorHexVertex (S.approxDom δ) z) (j : Fin 3)
    (hδ : 0 < δ) (hR : 0 < R)
    (hfarA : ∀ e ∈ bdryArc (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)
        0 (S.k1Of ccw δ),
      R ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - (δ : ℂ) * hexEmbed z‖)
    (hfarB : ∀ e ∈ bdryArc (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)
        (S.k1Of ccw δ) (S.k2Of ccw δ),
      R ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - (δ : ℂ) * hexEmbed z‖)
    (hfarC : ∀ e ∈ bdryArc (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)
        (S.k2Of ccw δ) (bdryOrbitLen (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)),
      R ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - (δ : ℂ) * hexEmbed z‖) :
    ‖S.obsEdge ccw isF δ z (hexNeighbor z j) - S.obsCombo ccw isF δ z‖ ≤
      3 * armConst * ((5 * δ) / R) ^ armExp := by
  have hA := smirnovHAEdge_sub_le hD he₀ (k₁ := S.k1Of ccw δ) (k₂ := S.k2Of ccw δ)
    hz j hδ hR (Or.inl hfarB)
  have hB := smirnovHBEdge_sub_le hD he₀ hc hz j hδ hR (Or.inl hfarC)
  have hC := smirnovHCEdge_sub_le hD he₀ hc hz j hδ hR (Or.inl hfarA)
  set dA : ℝ := smirnovHAEdge (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)
    (S.k1Of ccw δ) (S.k2Of ccw δ) z (hexNeighbor z j) - S.obsHA ccw δ z
  set dB : ℝ := smirnovHBEdge (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)
    (S.k1Of ccw δ) (S.k2Of ccw δ) z (hexNeighbor z j) - S.obsHB ccw δ z
  set dC : ℝ := smirnovHCEdge (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)
    (S.k1Of ccw δ) (S.k2Of ccw δ) z (hexNeighbor z j) - S.obsHC ccw δ z
  have hdiff : S.obsEdge ccw isF δ z (hexNeighbor z j) - S.obsCombo ccw isF δ z =
      (dA : ℂ) + comboCoeffB isF * (dB : ℂ) + comboCoeffC isF * (dC : ℂ) := by
    cases isF
    · change ((smirnovHAEdge _ _ _ _ _ _ : ℂ) + (smirnovHBEdge _ _ _ _ _ _ : ℂ) +
        (smirnovHCEdge _ _ _ _ _ _ : ℂ)) -
        ((S.obsHA ccw δ z : ℂ) + 1 * (S.obsHB ccw δ z : ℂ) + 1 * (S.obsHC ccw δ z : ℂ)) = _
      simp only [dA, dB, dC, comboCoeffB, comboCoeffC, Bool.false_eq_true, ↓reduceIte,
        ofReal_sub, one_mul]
      ring
    · change ((smirnovHAEdge _ _ _ _ _ _ : ℂ) + smirnovOmega * (smirnovHBEdge _ _ _ _ _ _ : ℂ) +
        smirnovOmega ^ 2 * (smirnovHCEdge _ _ _ _ _ _ : ℂ)) -
        ((S.obsHA ccw δ z : ℂ) + smirnovOmega * (S.obsHB ccw δ z : ℂ) +
          smirnovOmega ^ 2 * (S.obsHC ccw δ z : ℂ)) = _
      simp only [dA, dB, dC, comboCoeffB, comboCoeffC, ↓reduceIte, ofReal_sub]
      ring
  rw [hdiff]
  have hnA : ‖(dA : ℂ)‖ ≤ armConst * ((5 * δ) / R) ^ armExp := by
    have hA1 : 0 ≤ dA := hA.1
    rw [Complex.norm_real, Real.norm_of_nonneg hA1]; exact hA.2
  have hnB : ‖comboCoeffB isF * (dB : ℂ)‖ ≤ armConst * ((5 * δ) / R) ^ armExp := by
    have hB1 : 0 ≤ dB := hB.1
    rw [norm_mul, norm_comboCoeffB, one_mul, Complex.norm_real, Real.norm_of_nonneg hB1]
    exact hB.2
  have hnC : ‖comboCoeffC isF * (dC : ℂ)‖ ≤ armConst * ((5 * δ) / R) ^ armExp := by
    have hC1 : 0 ≤ dC := hC.1
    rw [norm_mul, norm_comboCoeffC, one_mul, Complex.norm_real, Real.norm_of_nonneg hC1]
    exact hC.2
  calc ‖(dA : ℂ) + comboCoeffB isF * (dB : ℂ) + comboCoeffC isF * (dC : ℂ)‖
      ≤ ‖(dA : ℂ) + comboCoeffB isF * (dB : ℂ)‖ + ‖comboCoeffC isF * (dC : ℂ)‖ := norm_add_le _ _
    _ ≤ ‖(dA : ℂ)‖ + ‖comboCoeffB isF * (dB : ℂ)‖ + ‖comboCoeffC isF * (dC : ℂ)‖ := by
        linarith [norm_add_le (dA : ℂ) (comboCoeffB isF * (dB : ℂ))]
    _ ≤ 3 * armConst * ((5 * δ) / R) ^ armExp := by linarith

private lemma tileV_nb_10 (a b : ℤ) : hexNeighbor (tileV a b 1) 0 = tileV (a + 1) b 0 := by
  change hexNeighbor ((a + b, 2 * b), true) 0 = ((a + 1 + b, 2 * b), false)
  simp [Prod.ext_iff]; omega

private lemma tileV_nb_20 (a b : ℤ) : hexNeighbor (tileV a b 2) 0 = tileV (a + 1) b 3 := by
  change hexNeighbor ((a + b + 1, 2 * b + 1), false) 0 = ((a + 1 + b, 2 * b + 1), true)
  simp [Prod.ext_iff]; omega

private lemma tileV_nb_21 (a b : ℤ) : hexNeighbor (tileV a b 2) 1 = tileV a (b + 1) 1 := by
  change hexNeighbor ((a + b + 1, 2 * b + 1), false) 1 = ((a + (b + 1), 2 * (b + 1)), true)
  simp [Prod.ext_iff]; omega

private lemma intervalIntegrable_of_Ico {f : ℝ → ℂ} {step : ℝ} {m : ℤ} (d : ℕ)
    (hint : ∀ k ∈ Finset.Ico m (m + ↑d),
      IntervalIntegrable f volume ((k : ℝ) * step) (((k + 1 : ℤ) : ℝ) * step)) :
    IntervalIntegrable f volume ((m : ℝ) * step) (((m + ↑d : ℤ) : ℝ) * step) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hsub : Finset.Ico m (m + ↑d) ⊆ Finset.Ico m (m + ↑(d + 1)) :=
      Finset.Ico_subset_Ico_right (by omega)
    have hlast : m + (d : ℤ) ∈ Finset.Ico m (m + ↑(d + 1)) := by
      simp only [Finset.mem_Ico, Nat.cast_add, Nat.cast_one]; omega
    have hc : ((m + (d : ℤ) + 1 : ℤ) : ℝ) * step = ((m + ↑(d + 1) : ℤ) : ℝ) * step := by
      push_cast; ring
    have hstep := hint (m + ↑d) hlast
    rw [hc] at hstep
    exact (ih fun k hk ↦ hint k (hsub hk)).trans hstep

private lemma sum_Ico_int_integral {f : ℝ → ℂ} {step : ℝ} {m n : ℤ} (hmn : m ≤ n)
    (hint : ∀ k ∈ Finset.Ico m n,
      IntervalIntegrable f volume ((k : ℝ) * step) (((k + 1 : ℤ) : ℝ) * step)) :
    ∑ k ∈ Finset.Ico m n, ∫ t in ((k : ℝ) * step)..(((k + 1 : ℤ) : ℝ) * step), f t =
      ∫ t in ((m : ℝ) * step)..((n : ℝ) * step), f t := by
  obtain ⟨d, rfl⟩ := Int.exists_add_of_le hmn
  clear hmn
  induction d with
  | zero => simp
  | succ d ih =>
    have hsplit : Finset.Ico m (m + ↑(d + 1)) = insert (m + ↑d) (Finset.Ico m (m + ↑d)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Nat.cast_add, Nat.cast_one]; omega
    have hnot : m + (d : ℤ) ∉ Finset.Ico m (m + ↑d) := by simp
    have hsub : Finset.Ico m (m + ↑d) ⊆ Finset.Ico m (m + ↑(d + 1)) :=
      Finset.Ico_subset_Ico_right (by omega)
    have hmem_last : m + (d : ℤ) ∈ Finset.Ico m (m + ↑(d + 1)) := by
      simp only [Finset.mem_Ico, Nat.cast_add, Nat.cast_one]; omega
    have hcast : ((m + (d : ℤ) + 1 : ℤ) : ℝ) * step = ((m + ↑(d + 1) : ℤ) : ℝ) * step := by
      push_cast; ring
    have hint_prev := intervalIntegrable_of_Ico d (fun k hk ↦ hint k (hsub hk))
    rw [hsplit, Finset.sum_insert hnot, ih (fun k hk ↦ hint k (hsub hk))]
    have hlast := hint (m + ↑d) hmem_last
    rw [hcast] at hlast ⊢
    rw [add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals hint_prev hlast

private lemma vertical_side_approx {L : ℂ → ℂ} {g : HexVertex → HexVertex → ℂ}
    {x_side y₀ y₁ δ η M : ℝ} {a_side b₀ b₁ : ℤ}
    (hδ : 0 < δ) (hη : 0 ≤ η) (hM : 0 ≤ M) (hb : b₀ ≤ b₁)
    (hy0_le : y₀ ≤ (b₀ : ℝ) * (δ * Real.sqrt 3))
    (hy0_gt : (b₀ : ℝ) * (δ * Real.sqrt 3) ≤ y₀ + δ * Real.sqrt 3)
    (hy1_le : (b₁ : ℝ) * (δ * Real.sqrt 3) ≤ y₁)
    (hy1_gt : y₁ - δ * Real.sqrt 3 ≤ (b₁ : ℝ) * (δ * Real.sqrt 3))
    (hL_cont : ContinuousOn (fun y : ℝ ↦ L ((x_side : ℂ) + (y : ℂ) * I)) (Icc y₀ y₁))
    (hL_bd : ∀ y ∈ Icc y₀ y₁, ‖L ((x_side : ℂ) + (y : ℂ) * I)‖ ≤ M)
    (hclose1 : ∀ b ∈ Finset.Ico b₀ b₁, ∀ y ∈ Icc ((b : ℝ) * (δ * Real.sqrt 3))
        (((b + 1 : ℤ) : ℝ) * (δ * Real.sqrt 3)),
      ‖g (tileV a_side b 1) (tileV (a_side + 1) b 0) - L ((x_side : ℂ) + (y : ℂ) * I)‖ ≤ η)
    (hclose2 : ∀ b ∈ Finset.Ico b₀ b₁, ∀ y ∈ Icc ((b : ℝ) * (δ * Real.sqrt 3))
        (((b + 1 : ℤ) : ℝ) * (δ * Real.sqrt 3)),
      ‖g (tileV a_side b 2) (tileV (a_side + 1) b 3) - L ((x_side : ℂ) + (y : ℂ) * I)‖ ≤ η) :
    ‖I * ((δ * Real.sqrt 3 : ℝ) : ℂ) * (∑ b ∈ Finset.Ico b₀ b₁, tileRightFlux g a_side b) -
      I * (∫ y in y₀..y₁, L ((x_side : ℂ) + (y : ℂ) * I))‖ ≤
        2 * η * (y₁ - y₀) + 2 * M * (δ * Real.sqrt 3) := by
  set step : ℝ := δ * Real.sqrt 3
  have hstep : 0 < step := mul_pos hδ sqrt3_pos_sh
  set f : ℝ → ℂ := fun y ↦ L ((x_side : ℂ) + (y : ℂ) * I)
  have hint_sub : ∀ {p q : ℝ}, y₀ ≤ p → p ≤ q → q ≤ y₁ → IntervalIntegrable f volume p q :=
    fun hp hpq hq ↦ (hL_cont.mono (Icc_subset_Icc hp hq)).intervalIntegrable_of_Icc hpq
  have hb_in : ∀ b ∈ Finset.Ico b₀ b₁,
      y₀ ≤ (b : ℝ) * step ∧ (b : ℝ) * step ≤ ((b + 1 : ℤ) : ℝ) * step ∧
        ((b + 1 : ℤ) : ℝ) * step ≤ y₁ := by
    intro b hb_m
    rw [Finset.mem_Ico] at hb_m
    have h1 : (b₀ : ℝ) ≤ (b : ℝ) := Int.cast_le.mpr hb_m.1
    have h2 : ((b + 1 : ℤ) : ℝ) ≤ (b₁ : ℝ) := Int.cast_le.mpr hb_m.2
    have h3 : (b : ℝ) ≤ ((b + 1 : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
    exact ⟨hy0_le.trans (mul_le_mul_of_nonneg_right h1 hstep.le),
      mul_le_mul_of_nonneg_right h3 hstep.le,
      (mul_le_mul_of_nonneg_right h2 hstep.le).trans hy1_le⟩
  have htele := sum_Ico_int_integral (f := f) (step := step) hb
    (fun b hb_m ↦ let ⟨h1, h2, h3⟩ := hb_in b hb_m; hint_sub h1 h2 h3)
  have hsplit_int : ∫ y in y₀..y₁, f y =
      (∫ y in y₀..((b₀ : ℝ) * step), f y) +
      (∫ y in ((b₀ : ℝ) * step)..((b₁ : ℝ) * step), f y) +
      (∫ y in ((b₁ : ℝ) * step)..y₁, f y) := by
    have hb01 : (b₀ : ℝ) * step ≤ (b₁ : ℝ) * step :=
      mul_le_mul_of_nonneg_right (Int.cast_le.mpr hb) hstep.le
    have h12 := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub le_rfl hy0_le (hb01.trans hy1_le))
      (hint_sub hy0_le hb01 hy1_le)
    have h123 := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub le_rfl (hy0_le.trans hb01) hy1_le)
      (hint_sub (hy0_le.trans hb01) hy1_le le_rfl)
    rw [← h123, ← h12]
  have hmid : ‖(step : ℂ) * (∑ b ∈ Finset.Ico b₀ b₁, tileRightFlux g a_side b) -
      ∫ y in ((b₀ : ℝ) * step)..((b₁ : ℝ) * step), f y‖ ≤ 2 * η * (y₁ - y₀) := by
    rw [← htele, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ b ∈ Finset.Ico b₀ b₁,
        ‖(step : ℂ) * tileRightFlux g a_side b -
          ∫ y in ((b : ℝ) * step)..(((b + 1 : ℤ) : ℝ) * step), f y‖ ≤ 2 * η * step := by
      intro b hb_m
      have hlen : (((b + 1 : ℤ) : ℝ) * step) - (b : ℝ) * step = step := by push_cast; ring
      have hconst : (step : ℂ) * tileRightFlux g a_side b =
          ∫ _ in ((b : ℝ) * step)..(((b + 1 : ℤ) : ℝ) * step), tileRightFlux g a_side b := by
        rw [intervalIntegral.integral_const, hlen, Complex.real_smul]
      rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
        (let ⟨h1, h2, h3⟩ := hb_in b hb_m; hint_sub h1 h2 h3)]
      have hbd_pt : ∀ y ∈ uIoc ((b : ℝ) * step) (((b + 1 : ℤ) : ℝ) * step),
          ‖tileRightFlux g a_side b - f y‖ ≤ 2 * η := by
        intro y hy
        have hle := (hb_in b hb_m).2.1
        rw [uIoc_of_le hle] at hy
        have hyIcc : y ∈ Icc ((b : ℝ) * step) (((b + 1 : ℤ) : ℝ) * step) := Ioc_subset_Icc_self hy
        let u₁ : ℂ := ⟨(1 : ℝ) / 2, 1 / (2 * Real.sqrt 3)⟩
        let u₂ : ℂ := ⟨(1 : ℝ) / 2, -(1 / (2 * Real.sqrt 3))⟩
        have hu12 : u₁ + u₂ = 1 := by
          apply Complex.ext <;> simp [u₁, u₂]; norm_num
        have hnu1 : ‖u₁‖ ≤ 1 := by
          have h1 := Complex.norm_le_abs_re_add_abs_im u₁
          have h2 : 1 / (2 * Real.sqrt 3) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith [one_lt_sqrt3_sh]
          simp only [u₁] at h1
          rw [abs_of_pos (by positivity), abs_of_pos (by positivity)] at h1
          linarith
        have hnu2 : ‖u₂‖ ≤ 1 := by
          have h1 := Complex.norm_le_abs_re_add_abs_im u₂
          have h2 : 1 / (2 * Real.sqrt 3) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith [one_lt_sqrt3_sh]
          simp only [u₂] at h1
          rw [abs_of_pos (by positivity), abs_neg, abs_of_pos (by positivity)] at h1
          linarith
        have hdecomp : tileRightFlux g a_side b - f y =
            (g (tileV a_side b 1) (tileV (a_side + 1) b 0) - f y) * u₁ +
            (g (tileV a_side b 2) (tileV (a_side + 1) b 3) - f y) * u₂ := by
          change (g (tileV a_side b 1) (tileV (a_side + 1) b 0) * u₁ +
            g (tileV a_side b 2) (tileV (a_side + 1) b 3) * u₂) - f y = _
          calc _ = g (tileV a_side b 1) (tileV (a_side + 1) b 0) * u₁ +
                g (tileV a_side b 2) (tileV (a_side + 1) b 3) * u₂ - f y * (u₁ + u₂) := by
                rw [hu12, mul_one]
            _ = _ := by ring
        rw [hdecomp]
        have hc1 := hclose1 b hb_m y hyIcc
        have hc2 := hclose2 b hb_m y hyIcc
        calc ‖(g (tileV a_side b 1) (tileV (a_side + 1) b 0) - f y) * u₁ +
              (g (tileV a_side b 2) (tileV (a_side + 1) b 3) - f y) * u₂‖
            ≤ ‖(g (tileV a_side b 1) (tileV (a_side + 1) b 0) - f y) * u₁‖ +
              ‖(g (tileV a_side b 2) (tileV (a_side + 1) b 3) - f y) * u₂‖ := norm_add_le _ _
          _ ≤ η * 1 + η * 1 := by
              rw [norm_mul, norm_mul]
              exact add_le_add (mul_le_mul hc1 hnu1 (norm_nonneg _) hη)
                (mul_le_mul hc2 hnu2 (norm_nonneg _) hη)
          _ = 2 * η := by ring
      have hni := intervalIntegral.norm_integral_le_of_norm_le_const hbd_pt
      rwa [hlen, abs_of_pos hstep] at hni
    calc ‖∑ b ∈ Finset.Ico b₀ b₁, ((step : ℂ) * tileRightFlux g a_side b -
            ∫ y in ((b : ℝ) * step)..(((b + 1 : ℤ) : ℝ) * step), f y)‖
        ≤ ∑ b ∈ Finset.Ico b₀ b₁, ‖(step : ℂ) * tileRightFlux g a_side b -
            ∫ y in ((b : ℝ) * step)..(((b + 1 : ℤ) : ℝ) * step), f y‖ := norm_sum_le _ _
      _ ≤ ∑ _b ∈ Finset.Ico b₀ b₁, (2 * η * step) := Finset.sum_le_sum hterm
      _ = ((b₁ - b₀).toNat : ℝ) * (2 * η * step) := by
          rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul]
      _ = 2 * η * (((b₁ : ℝ) - (b₀ : ℝ)) * step) := by
          have hcard : ((b₁ - b₀).toNat : ℝ) = (b₁ : ℝ) - (b₀ : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hb)
          rw [hcard]; ring
      _ ≤ 2 * η * (y₁ - y₀) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
  have hcap0 : ‖∫ y in y₀..((b₀ : ℝ) * step), f y‖ ≤ M * step := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
      (a := y₀) (b := (b₀ : ℝ) * step) (f := f) fun y hy ↦ by
        rw [uIoc_of_le hy0_le] at hy
        exact hL_bd y ⟨hy.1.le, hy.2.trans ((mul_le_mul_of_nonneg_right
          (Int.cast_le.mpr hb) hstep.le).trans hy1_le)⟩
    have habs : |(b₀ : ℝ) * step - y₀| ≤ step := by
      rw [abs_of_nonneg (sub_nonneg.mpr hy0_le)]; linarith
    exact h.trans (mul_le_mul_of_nonneg_left habs hM)
  have hcap1 : ‖∫ y in ((b₁ : ℝ) * step)..y₁, f y‖ ≤ M * step := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
      (a := (b₁ : ℝ) * step) (b := y₁) (f := f) fun y hy ↦ by
        rw [uIoc_of_le hy1_le] at hy
        exact hL_bd y ⟨(hy0_le.trans (mul_le_mul_of_nonneg_right
          (Int.cast_le.mpr hb) hstep.le)).trans hy.1.le, hy.2⟩
    have habs : |y₁ - (b₁ : ℝ) * step| ≤ step := by
      rw [abs_of_nonneg (sub_nonneg.mpr hy1_le)]; linarith
    exact h.trans (mul_le_mul_of_nonneg_left habs hM)
  have hpull : I * (step : ℂ) * (∑ b ∈ Finset.Ico b₀ b₁, tileRightFlux g a_side b) -
      I * (∫ y in y₀..y₁, f y) =
      I * (((step : ℂ) * (∑ b ∈ Finset.Ico b₀ b₁, tileRightFlux g a_side b) -
        (∫ y in ((b₀ : ℝ) * step)..((b₁ : ℝ) * step), f y)) -
        (∫ y in y₀..((b₀ : ℝ) * step), f y) - (∫ y in ((b₁ : ℝ) * step)..y₁, f y)) := by
    rw [hsplit_int]; ring
  rw [hpull, norm_mul, Complex.norm_I, one_mul]
  have t1 := norm_sub_le (((step : ℂ) * (∑ b ∈ Finset.Ico b₀ b₁, tileRightFlux g a_side b) -
      (∫ y in ((b₀ : ℝ) * step)..((b₁ : ℝ) * step), f y)) -
      (∫ y in y₀..((b₀ : ℝ) * step), f y)) (∫ y in ((b₁ : ℝ) * step)..y₁, f y)
  have t2 := norm_sub_le ((step : ℂ) * (∑ b ∈ Finset.Ico b₀ b₁, tileRightFlux g a_side b) -
      (∫ y in ((b₀ : ℝ) * step)..((b₁ : ℝ) * step), f y)) (∫ y in y₀..((b₀ : ℝ) * step), f y)
  linarith

private lemma horizontal_side_approx {L : ℂ → ℂ} {g : HexVertex → HexVertex → ℂ}
    {y_side x₀ x₁ δ η M : ℝ} {b_side a₀ a₁ : ℤ}
    (hδ : 0 < δ) (hη : 0 ≤ η) (hM : 0 ≤ M) (ha : a₀ ≤ a₁)
    (hx0_le : x₀ ≤ (a₀ : ℝ) * δ) (hx0_gt : (a₀ : ℝ) * δ ≤ x₀ + δ)
    (hx1_le : (a₁ : ℝ) * δ ≤ x₁) (hx1_gt : x₁ - δ ≤ (a₁ : ℝ) * δ)
    (hL_cont : ContinuousOn (fun x : ℝ ↦ L ((x : ℂ) + (y_side : ℂ) * I)) (Icc x₀ x₁))
    (hL_bd : ∀ x ∈ Icc x₀ x₁, ‖L ((x : ℂ) + (y_side : ℂ) * I)‖ ≤ M)
    (hclose : ∀ a ∈ Finset.Ico a₀ a₁, ∀ x ∈ Icc ((a : ℝ) * δ) (((a + 1 : ℤ) : ℝ) * δ),
      ‖g (tileV a b_side 2) (tileV a (b_side + 1) 1) - L ((x : ℂ) + (y_side : ℂ) * I)‖ ≤ η) :
    ‖I * ((δ * Real.sqrt 3 : ℝ) : ℂ) * (∑ a ∈ Finset.Ico a₀ a₁, tileTopFlux g a b_side) +
      (∫ x in x₀..x₁, L ((x : ℂ) + (y_side : ℂ) * I))‖ ≤ η * (x₁ - x₀) + 2 * M * δ := by
  set f : ℝ → ℂ := fun x ↦ L ((x : ℂ) + (y_side : ℂ) * I)
  have hcoef : I * ((δ * Real.sqrt 3 : ℝ) : ℂ) * (⟨0, 1 / Real.sqrt 3⟩ : ℂ) = -(δ : ℂ) := by
    apply Complex.ext
    · simp only [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, neg_re, zero_mul, one_mul,
        sub_zero, zero_add, zero_sub]
      have hne : Real.sqrt 3 ≠ 0 := sqrt3_pos_sh.ne'
      field_simp [hne]
    · simp
  have hflux : I * ((δ * Real.sqrt 3 : ℝ) : ℂ) *
      (∑ a ∈ Finset.Ico a₀ a₁, tileTopFlux g a b_side) =
      -((δ : ℂ) * ∑ a ∈ Finset.Ico a₀ a₁, g (tileV a b_side 2) (tileV a (b_side + 1) 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change I * ((δ * Real.sqrt 3 : ℝ) : ℂ) *
      (g (tileV a b_side 2) (tileV a (b_side + 1) 1) * (⟨0, 1 / Real.sqrt 3⟩ : ℂ)) = _
    calc _ = (I * ((δ * Real.sqrt 3 : ℝ) : ℂ) * (⟨0, 1 / Real.sqrt 3⟩ : ℂ)) *
            g (tileV a b_side 2) (tileV a (b_side + 1) 1) := by ring
      _ = _ := by rw [hcoef]; ring
  have hint_sub : ∀ {p q : ℝ}, x₀ ≤ p → p ≤ q → q ≤ x₁ → IntervalIntegrable f volume p q :=
    fun hp hpq hq ↦ (hL_cont.mono (Icc_subset_Icc hp hq)).intervalIntegrable_of_Icc hpq
  have ha_in : ∀ a ∈ Finset.Ico a₀ a₁,
      x₀ ≤ (a : ℝ) * δ ∧ (a : ℝ) * δ ≤ ((a + 1 : ℤ) : ℝ) * δ ∧ ((a + 1 : ℤ) : ℝ) * δ ≤ x₁ := by
    intro a ha_m
    rw [Finset.mem_Ico] at ha_m
    have h1 : (a₀ : ℝ) ≤ (a : ℝ) := Int.cast_le.mpr ha_m.1
    have h2 : ((a + 1 : ℤ) : ℝ) ≤ (a₁ : ℝ) := Int.cast_le.mpr ha_m.2
    have h3 : (a : ℝ) ≤ ((a + 1 : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
    exact ⟨hx0_le.trans (mul_le_mul_of_nonneg_right h1 hδ.le),
      mul_le_mul_of_nonneg_right h3 hδ.le,
      (mul_le_mul_of_nonneg_right h2 hδ.le).trans hx1_le⟩
  have htele := sum_Ico_int_integral (f := f) (step := δ) ha
    (fun a ha_m ↦ let ⟨h1, h2, h3⟩ := ha_in a ha_m; hint_sub h1 h2 h3)
  have hsplit_int : ∫ x in x₀..x₁, f x =
      (∫ x in x₀..((a₀ : ℝ) * δ), f x) + (∫ x in ((a₀ : ℝ) * δ)..((a₁ : ℝ) * δ), f x) +
      (∫ x in ((a₁ : ℝ) * δ)..x₁, f x) := by
    have ha01 : (a₀ : ℝ) * δ ≤ (a₁ : ℝ) * δ :=
      mul_le_mul_of_nonneg_right (Int.cast_le.mpr ha) hδ.le
    have h12 := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub le_rfl hx0_le (ha01.trans hx1_le)) (hint_sub hx0_le ha01 hx1_le)
    have h123 := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub le_rfl (hx0_le.trans ha01) hx1_le) (hint_sub (hx0_le.trans ha01) hx1_le le_rfl)
    rw [← h123, ← h12]
  have hmid : ‖(∫ x in ((a₀ : ℝ) * δ)..((a₁ : ℝ) * δ), f x) -
      (δ : ℂ) * ∑ a ∈ Finset.Ico a₀ a₁, g (tileV a b_side 2) (tileV a (b_side + 1) 1)‖ ≤
        η * (x₁ - x₀) := by
    rw [← htele, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ a ∈ Finset.Ico a₀ a₁,
        ‖(∫ x in ((a : ℝ) * δ)..(((a + 1 : ℤ) : ℝ) * δ), f x) -
          (δ : ℂ) * g (tileV a b_side 2) (tileV a (b_side + 1) 1)‖ ≤ η * δ := by
      intro a ha_m
      have hlen : (((a + 1 : ℤ) : ℝ) * δ) - (a : ℝ) * δ = δ := by push_cast; ring
      have hconst : (δ : ℂ) * g (tileV a b_side 2) (tileV a (b_side + 1) 1) =
          ∫ _ in ((a : ℝ) * δ)..(((a + 1 : ℤ) : ℝ) * δ),
            g (tileV a b_side 2) (tileV a (b_side + 1) 1) := by
        rw [intervalIntegral.integral_const, hlen, Complex.real_smul]
      rw [hconst, ← intervalIntegral.integral_sub
        (let ⟨h1, h2, h3⟩ := ha_in a ha_m; hint_sub h1 h2 h3) intervalIntegrable_const]
      have hni := intervalIntegral.norm_integral_le_of_norm_le_const (C := η)
        (a := (a : ℝ) * δ) (b := ((a + 1 : ℤ) : ℝ) * δ)
        (f := fun x ↦ f x - g (tileV a b_side 2) (tileV a (b_side + 1) 1)) fun x hx ↦ by
          rw [uIoc_of_le (ha_in a ha_m).2.1] at hx
          rw [norm_sub_rev]
          exact hclose a ha_m x (Ioc_subset_Icc_self hx)
      rwa [hlen, abs_of_pos hδ] at hni
    calc ‖∑ a ∈ Finset.Ico a₀ a₁, ((∫ x in ((a : ℝ) * δ)..(((a + 1 : ℤ) : ℝ) * δ), f x) -
            (δ : ℂ) * g (tileV a b_side 2) (tileV a (b_side + 1) 1))‖
        ≤ ∑ a ∈ Finset.Ico a₀ a₁, ‖(∫ x in ((a : ℝ) * δ)..(((a + 1 : ℤ) : ℝ) * δ), f x) -
            (δ : ℂ) * g (tileV a b_side 2) (tileV a (b_side + 1) 1)‖ := norm_sum_le _ _
      _ ≤ ∑ _a ∈ Finset.Ico a₀ a₁, (η * δ) := Finset.sum_le_sum hterm
      _ = ((a₁ - a₀).toNat : ℝ) * (η * δ) := by
          rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul]
      _ = η * (((a₁ : ℝ) - (a₀ : ℝ)) * δ) := by
          have hcard : ((a₁ - a₀).toNat : ℝ) = (a₁ : ℝ) - (a₀ : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr ha)
          rw [hcard]; ring
      _ ≤ η * (x₁ - x₀) := by apply mul_le_mul_of_nonneg_left _ hη; linarith
  have hcap0 : ‖∫ x in x₀..((a₀ : ℝ) * δ), f x‖ ≤ M * δ := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
      (a := x₀) (b := (a₀ : ℝ) * δ) (f := f) fun x hx ↦ by
        rw [uIoc_of_le hx0_le] at hx
        exact hL_bd x ⟨hx.1.le, hx.2.trans ((mul_le_mul_of_nonneg_right
          (Int.cast_le.mpr ha) hδ.le).trans hx1_le)⟩
    have habs : |(a₀ : ℝ) * δ - x₀| ≤ δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hx0_le)]; linarith
    exact h.trans (mul_le_mul_of_nonneg_left habs hM)
  have hcap1 : ‖∫ x in ((a₁ : ℝ) * δ)..x₁, f x‖ ≤ M * δ := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
      (a := (a₁ : ℝ) * δ) (b := x₁) (f := f) fun x hx ↦ by
        rw [uIoc_of_le hx1_le] at hx
        exact hL_bd x ⟨(hx0_le.trans (mul_le_mul_of_nonneg_right
          (Int.cast_le.mpr ha) hδ.le)).trans hx.1.le, hx.2⟩
    have habs : |x₁ - (a₁ : ℝ) * δ| ≤ δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hx1_le)]; linarith
    exact h.trans (mul_le_mul_of_nonneg_left habs hM)
  have hrew : I * ((δ * Real.sqrt 3 : ℝ) : ℂ) *
      (∑ a ∈ Finset.Ico a₀ a₁, tileTopFlux g a b_side) + ∫ x in x₀..x₁, f x =
      ((∫ x in ((a₀ : ℝ) * δ)..((a₁ : ℝ) * δ), f x) -
        (δ : ℂ) * ∑ a ∈ Finset.Ico a₀ a₁, g (tileV a b_side 2) (tileV a (b_side + 1) 1)) +
      (∫ x in x₀..((a₀ : ℝ) * δ), f x) + (∫ x in ((a₁ : ℝ) * δ)..x₁, f x) := by
    rw [hflux, hsplit_int]; ring
  rw [hrew]
  have t1 := norm_add_le (((∫ x in ((a₀ : ℝ) * δ)..((a₁ : ℝ) * δ), f x) -
      (δ : ℂ) * ∑ a ∈ Finset.Ico a₀ a₁, g (tileV a b_side 2) (tileV a (b_side + 1) 1)) +
      ∫ x in x₀..((a₀ : ℝ) * δ), f x) (∫ x in ((a₁ : ℝ) * δ)..x₁, f x)
  have t2 := norm_add_le ((∫ x in ((a₀ : ℝ) * δ)..((a₁ : ℝ) * δ), f x) -
      (δ : ℂ) * ∑ a ∈ Finset.Ico a₀ a₁, g (tileV a b_side 2) (tileV a (b_side + 1) 1))
      (∫ x in x₀..((a₀ : ℝ) * δ), f x)
  linarith

private lemma tileV_dist_rectangle_le {z w : ℂ} (hx : z.re < w.re) (hy : z.im < w.im)
    {δ : ℝ} (hδ : 0 < δ) {a b : ℤ} (k : Fin 4)
    (ha_lo : z.re - δ ≤ (a : ℝ) * δ) (ha_hi : (a : ℝ) * δ ≤ w.re)
    (hb_lo : z.im - δ * Real.sqrt 3 ≤ (b : ℝ) * (δ * Real.sqrt 3))
    (hb_hi : (b : ℝ) * (δ * Real.sqrt 3) ≤ w.im) :
    ∃ p ∈ Complex.Rectangle z w, dist ((δ : ℂ) * hexEmbed (tileV a b k)) p ≤ 3 * δ := by
  have hs3_pos : 0 < Real.sqrt 3 := sqrt3_pos_sh
  have hs3_lt : Real.sqrt 3 < 2 := sqrt3_lt_two_sh
  have h_inv_s3 : 1 / Real.sqrt 3 ≤ 1 := by
    rw [div_le_one hs3_pos]; exact one_lt_sqrt3_sh.le
  have h_inv_2s3 : 1 / (2 * Real.sqrt 3) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [one_lt_sqrt3_sh]
  have h_top_c : Real.sqrt 3 / 2 + 1 / Real.sqrt 3 ≤ 2 := by linarith
  have h_top_c_pos : 0 ≤ Real.sqrt 3 / 2 + 1 / Real.sqrt 3 := by positivity
  have h_top_c3 : Real.sqrt 3 / 2 + 1 / (2 * Real.sqrt 3) ≤ 2 := by linarith
  have h_top_c3_pos : 0 ≤ Real.sqrt 3 / 2 + 1 / (2 * Real.sqrt 3) := by positivity
  have hure_bounds : z.re - δ ≤ ((δ : ℂ) * hexEmbed (tileV a b k)).re ∧
      ((δ : ℂ) * hexEmbed (tileV a b k)).re ≤ w.re + δ ∧
      z.im - 2 * δ ≤ ((δ : ℂ) * hexEmbed (tileV a b k)).im ∧
      ((δ : ℂ) * hexEmbed (tileV a b k)).im ≤ w.im + 2 * δ := by
    match k with
    | 0 =>
      have hr : ((δ : ℂ) * hexEmbed (tileV a b 0)).re = (a : ℝ) * δ := by
        simp only [mul_re, ofReal_re, ofReal_im, hexEmbed_tileV_zero]; ring
      have hi : ((δ : ℂ) * hexEmbed (tileV a b 0)).im =
          (b : ℝ) * (δ * Real.sqrt 3) + δ * (1 / Real.sqrt 3) := by
        simp only [mul_im, ofReal_re, ofReal_im, hexEmbed_tileV_zero]; ring
      refine ⟨by linarith, by linarith, ?_, ?_⟩
      · nlinarith [div_pos one_pos hs3_pos]
      · nlinarith
    | 1 =>
      have hr : ((δ : ℂ) * hexEmbed (tileV a b 1)).re = (a : ℝ) * δ + δ / 2 := by
        simp only [mul_re, ofReal_re, ofReal_im, hexEmbed_tileV_one]; ring
      have hi : ((δ : ℂ) * hexEmbed (tileV a b 1)).im =
          (b : ℝ) * (δ * Real.sqrt 3) + δ * (1 / (2 * Real.sqrt 3)) := by
        simp only [mul_im, ofReal_re, ofReal_im, hexEmbed_tileV_one]; ring
      refine ⟨by linarith, by linarith, ?_, ?_⟩
      · nlinarith [div_pos one_pos (mul_pos two_pos hs3_pos)]
      · nlinarith
    | 2 =>
      have hr : ((δ : ℂ) * hexEmbed (tileV a b 2)).re = (a : ℝ) * δ + δ / 2 := by
        simp only [mul_re, ofReal_re, ofReal_im, hexEmbed_tileV_two]; ring
      have hi : ((δ : ℂ) * hexEmbed (tileV a b 2)).im =
          (b : ℝ) * (δ * Real.sqrt 3) + δ * (Real.sqrt 3 / 2 + 1 / Real.sqrt 3) := by
        simp only [mul_im, ofReal_re, ofReal_im, hexEmbed_tileV_two]; ring
      refine ⟨by linarith, by linarith, ?_, ?_⟩
      · nlinarith
      · nlinarith
    | 3 =>
      have hr : ((δ : ℂ) * hexEmbed (tileV a b 3)).re = (a : ℝ) * δ := by
        simp only [mul_re, ofReal_re, ofReal_im, hexEmbed_tileV_three]; ring
      have hi : ((δ : ℂ) * hexEmbed (tileV a b 3)).im =
          (b : ℝ) * (δ * Real.sqrt 3) + δ * (Real.sqrt 3 / 2 + 1 / (2 * Real.sqrt 3)) := by
        simp only [mul_im, ofReal_re, ofReal_im, hexEmbed_tileV_three]; ring
      refine ⟨by linarith, by linarith, ?_, ?_⟩
      · nlinarith
      · nlinarith
  set u := (δ : ℂ) * hexEmbed (tileV a b k)
  obtain ⟨hu_re_lo, hu_re_hi, hu_im_lo, hu_im_hi⟩ := hure_bounds
  let px : ℝ := max z.re (min u.re w.re)
  let py : ℝ := max z.im (min u.im w.im)
  refine ⟨⟨px, py⟩, ⟨by rw [uIcc_of_le hx.le]; exact ⟨le_max_left _ _,
      max_le hx.le (min_le_right _ _)⟩,
    by rw [uIcc_of_le hy.le]; exact ⟨le_max_left _ _, max_le hy.le (min_le_right _ _)⟩⟩, ?_⟩
  rw [Complex.dist_eq]
  have hdx : |u.re - px| ≤ δ := by
    rw [abs_le]; constructor <;> simp only [px]
    · by_cases h1 : u.re ≤ w.re
      · rw [min_eq_left h1]; by_cases h2 : z.re ≤ u.re
        · rw [max_eq_right h2]; linarith
        · rw [max_eq_left (le_of_not_ge h2)]; linarith
      · rw [min_eq_right (le_of_not_ge h1), max_eq_right hx.le]; linarith
    · by_cases h1 : u.re ≤ w.re
      · rw [min_eq_left h1]; by_cases h2 : z.re ≤ u.re
        · rw [max_eq_right h2]; linarith
        · rw [max_eq_left (le_of_not_ge h2)]; linarith
      · rw [min_eq_right (le_of_not_ge h1), max_eq_right hx.le]; linarith
  have hdy : |u.im - py| ≤ 2 * δ := by
    rw [abs_le]; constructor <;> simp only [py]
    · by_cases h1 : u.im ≤ w.im
      · rw [min_eq_left h1]; by_cases h2 : z.im ≤ u.im
        · rw [max_eq_right h2]; linarith
        · rw [max_eq_left (le_of_not_ge h2)]; linarith
      · rw [min_eq_right (le_of_not_ge h1), max_eq_right hy.le]; linarith
    · by_cases h1 : u.im ≤ w.im
      · rw [min_eq_left h1]; by_cases h2 : z.im ≤ u.im
        · rw [max_eq_right h2]; linarith
        · rw [max_eq_left (le_of_not_ge h2)]; linarith
      · rw [min_eq_right (le_of_not_ge h1), max_eq_right hy.le]; linarith
  have hnorm := Complex.norm_le_abs_re_add_abs_im (u - ⟨px, py⟩)
  simp only [sub_re, sub_im] at hnorm
  linarith

private lemma tileV_vert_dist_lt {d r_uc : ℝ} (hd : 0 < d) (hd_uc : d < r_uc / 8)
    {a_s b : ℤ} {x_s y : ℝ} (hx_diff : |(a_s : ℝ) * d - x_s| ≤ 2 * d)
    (hy1 : (b : ℝ) * (d * Real.sqrt 3) ≤ y)
    (hy2 : y ≤ ((b + 1 : ℤ) : ℝ) * (d * Real.sqrt 3)) :
    dist ((d : ℂ) * hexEmbed (tileV a_s b 1)) ((x_s : ℂ) + (y : ℂ) * I) < r_uc ∧
    dist ((d : ℂ) * hexEmbed (tileV a_s b 2)) ((x_s : ℂ) + (y : ℂ) * I) < r_uc := by
  have hstep_le : d * Real.sqrt 3 ≤ 2 * d := by nlinarith [sqrt3_lt_two_sh]
  have hy2' : y ≤ (b : ℝ) * (d * Real.sqrt 3) + d * Real.sqrt 3 := by
    push_cast at hy2; linarith
  have h12 : 1 / (2 * Real.sqrt 3) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [one_lt_sqrt3_sh]
  have h_top : Real.sqrt 3 / 2 + 1 / Real.sqrt 3 ≤ Real.sqrt 3 := by
    have hsq := sqrt3_sq_sh; have hpos := sqrt3_pos_sh
    rw [div_add_div _ _ two_ne_zero hpos.ne', div_le_iff₀ (by positivity)]
    nlinarith
  have hre_id : d * ((a_s : ℝ) + 1 / 2) - x_s = ((a_s : ℝ) * d - x_s) + d / 2 := by ring
  have hre : |d * ((a_s : ℝ) + 1 / 2) - x_s| ≤ 3 * d := by
    rw [hre_id, abs_le]; rw [abs_le] at hx_diff; constructor <;> linarith
  constructor
  · rw [Complex.dist_eq]
    have hn := Complex.norm_le_abs_re_add_abs_im
      ((d : ℂ) * hexEmbed (tileV a_s b 1) - ((x_s : ℂ) + (y : ℂ) * I))
    have hre1 : ((d : ℂ) * hexEmbed (tileV a_s b 1) - ((x_s : ℂ) + (y : ℂ) * I)).re =
        d * ((a_s : ℝ) + 1 / 2) - x_s := by
      simp only [sub_re, mul_re, ofReal_re, ofReal_im, add_re, I_re, I_im, hexEmbed_tileV_one]
      ring
    have him1 : ((d : ℂ) * hexEmbed (tileV a_s b 1) - ((x_s : ℂ) + (y : ℂ) * I)).im =
        ((b : ℝ) * (d * Real.sqrt 3) - y) + d * (1 / (2 * Real.sqrt 3)) := by
      simp only [sub_im, mul_im, ofReal_re, ofReal_im, add_im, I_re, I_im, hexEmbed_tileV_one]
      ring
    rw [hre1, him1] at hn
    have him : |((b : ℝ) * (d * Real.sqrt 3) - y) + d * (1 / (2 * Real.sqrt 3))| ≤ 3 * d := by
      rw [abs_le]; constructor <;>
        nlinarith [h12, div_pos one_pos (mul_pos two_pos sqrt3_pos_sh)]
    linarith
  · rw [Complex.dist_eq]
    have hn := Complex.norm_le_abs_re_add_abs_im
      ((d : ℂ) * hexEmbed (tileV a_s b 2) - ((x_s : ℂ) + (y : ℂ) * I))
    have hre2 : ((d : ℂ) * hexEmbed (tileV a_s b 2) - ((x_s : ℂ) + (y : ℂ) * I)).re =
        d * ((a_s : ℝ) + 1 / 2) - x_s := by
      simp only [sub_re, mul_re, ofReal_re, ofReal_im, add_re, I_re, I_im, hexEmbed_tileV_two]
      ring
    have him2 : ((d : ℂ) * hexEmbed (tileV a_s b 2) - ((x_s : ℂ) + (y : ℂ) * I)).im =
        ((b : ℝ) * (d * Real.sqrt 3) - y) + d * (Real.sqrt 3 / 2 + 1 / Real.sqrt 3) := by
      simp only [sub_im, mul_im, ofReal_re, ofReal_im, add_im, I_re, I_im, hexEmbed_tileV_two]
      ring
    rw [hre2, him2] at hn
    have him : |((b : ℝ) * (d * Real.sqrt 3) - y) +
        d * (Real.sqrt 3 / 2 + 1 / Real.sqrt 3)| ≤ 3 * d := by
      have hpos : 0 ≤ Real.sqrt 3 / 2 + 1 / Real.sqrt 3 := by positivity
      rw [abs_le]; constructor <;> nlinarith [h_top, hpos]
    linarith

private lemma tileV_hor_dist_lt {d r_uc : ℝ} (hd : 0 < d) (hd_uc : d < r_uc / 8)
    {a b_s : ℤ} {x y_s : ℝ}
    (hy_diff : |(b_s : ℝ) * (d * Real.sqrt 3) - y_s| ≤ 2 * (d * Real.sqrt 3))
    (hx1 : (a : ℝ) * d ≤ x) (hx2 : x ≤ ((a + 1 : ℤ) : ℝ) * d) :
    dist ((d : ℂ) * hexEmbed (tileV a b_s 2)) ((x : ℂ) + (y_s : ℂ) * I) < r_uc := by
  have hstep_le : d * Real.sqrt 3 ≤ 2 * d := by nlinarith [sqrt3_lt_two_sh]
  have h_top : Real.sqrt 3 / 2 + 1 / Real.sqrt 3 ≤ 2 := by
    have h1 : 1 / Real.sqrt 3 ≤ 1 := by
      rw [div_le_one sqrt3_pos_sh]; exact one_lt_sqrt3_sh.le
    linarith [sqrt3_lt_two_sh]
  have h_top_pos : 0 ≤ Real.sqrt 3 / 2 + 1 / Real.sqrt 3 := by positivity
  rw [Complex.dist_eq]
  have hn := Complex.norm_le_abs_re_add_abs_im
    ((d : ℂ) * hexEmbed (tileV a b_s 2) - ((x : ℂ) + (y_s : ℂ) * I))
  have hre2 : ((d : ℂ) * hexEmbed (tileV a b_s 2) - ((x : ℂ) + (y_s : ℂ) * I)).re =
      ((a : ℝ) * d - x) + d / 2 := by
    simp only [sub_re, mul_re, ofReal_re, ofReal_im, add_re, I_re, I_im, hexEmbed_tileV_two]; ring
  have him2 : ((d : ℂ) * hexEmbed (tileV a b_s 2) - ((x : ℂ) + (y_s : ℂ) * I)).im =
      ((b_s : ℝ) * (d * Real.sqrt 3) - y_s) + d * (Real.sqrt 3 / 2 + 1 / Real.sqrt 3) := by
    simp only [sub_im, mul_im, ofReal_re, ofReal_im, add_im, I_re, I_im, hexEmbed_tileV_two]; ring
  rw [hre2, him2] at hn
  have hre : |((a : ℝ) * d - x) + d / 2| ≤ d := by
    have hx2' : x ≤ (a : ℝ) * d + d := by push_cast at hx2; linarith
    rw [abs_le]; constructor <;> linarith
  have him : |((b_s : ℝ) * (d * Real.sqrt 3) - y_s) +
      d * (Real.sqrt 3 / 2 + 1 / Real.sqrt 3)| ≤ 6 * d := by
    rw [abs_le] at hy_diff ⊢
    constructor <;> nlinarith [h_top, h_top_pos]
  linarith

private lemma CardyChart.sideOf_subset_frontier (S : CardyChart) (ccw : Bool) :
    S.sideAOf ccw ⊆ frontier equilateralTriangle ∧
    S.sideBOf ccw ⊆ frontier equilateralTriangle ∧
    S.sideCOf ccw ⊆ frontier equilateralTriangle := by
  refine ⟨?_, ?_, ?_⟩
  · cases ccw <;> intro w hw
    · exact mem_frontier_equilateralTriangle_iff.mpr (Or.inr (Or.inr hw))
    · exact mem_frontier_equilateralTriangle_iff.mpr (Or.inl hw)
  · intro w hw
    exact mem_frontier_equilateralTriangle_iff.mpr (Or.inr (Or.inl hw))
  · cases ccw <;> intro w hw
    · exact mem_frontier_equilateralTriangle_iff.mpr (Or.inl hw)
    · exact mem_frontier_equilateralTriangle_iff.mpr (Or.inr (Or.inr hw))

private lemma CardyChart.wedgeIntegral_add_eq_zero_of_lt (S : CardyChart) (ccw isF : Bool)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝[>] (0 : ℝ)))
    (horient : ∀ n, S.orientCond ccw (δ n))
    {hA hB hC : ℂ → ℝ}
    (hA_cont : ContinuousOn hA (closure S.Ω))
    (hB_cont : ContinuousOn hB (closure S.Ω))
    (hC_cont : ContinuousOn hC (closure S.Ω))
    (hunif : ∀ {K : Set ℂ}, IsCompact K → K ⊆ S.Ω → ∀ η > 0,
      ∃ N : ℕ, ∀ n ≥ N, ∀ v : HexVertex, (δ n : ℂ) * hexEmbed v ∈ K →
        |S.obsHA ccw (δ n) v - hA ((δ n : ℂ) * hexEmbed v)| < η ∧
        |S.obsHB ccw (δ n) v - hB ((δ n : ℂ) * hexEmbed v)| < η ∧
        |S.obsHC ccw (δ n) v - hC ((δ n : ℂ) * hexEmbed v)| < η)
    {z w : ℂ} (hxz : z.re < w.re) (hyz : z.im < w.im) (hRΩ : Complex.Rectangle z w ⊆ S.Ω) :
    let L : ℂ → ℂ := fun p ↦
      (hA p : ℂ) + comboCoeffB isF * (hB p : ℂ) + comboCoeffC isF * (hC p : ℂ)
    Complex.wedgeIntegral z w L + Complex.wedgeIntegral w z L = 0 := by
  intro L
  have hL_cont : ContinuousOn L S.Ω :=
    (((continuous_ofReal.comp_continuousOn (hA_cont.mono subset_closure)).add
      (continuousOn_const.mul
        (continuous_ofReal.comp_continuousOn (hB_cont.mono subset_closure)))).add
      (continuousOn_const.mul
        (continuous_ofReal.comp_continuousOn (hC_cont.mono subset_closure))))
  set K : Set ℂ := Complex.Rectangle z w
  have hKcpt : IsCompact K := isCompact_uIcc.reProdIm isCompact_uIcc
  have hKne : K.Nonempty := ⟨z, left_mem_uIcc, left_mem_uIcc⟩
  have hΩc_ne : S.Ωᶜ.Nonempty := Set.nonempty_compl.mpr S.hΩ.ne_univ
  obtain ⟨p₀, hp₀, hmin⟩ := hKcpt.exists_isMinOn hKne
    (Metric.continuous_infDist_pt S.Ωᶜ).continuousOn
  set R₀ : ℝ := Metric.infDist p₀ S.Ωᶜ
  have hR₀_pos : 0 < R₀ :=
    (S.hΩ.isOpen.isClosed_compl.notMem_iff_infDist_pos hΩc_ne).mp fun h ↦ h (hRΩ hp₀)
  let K₁ : Set ℂ := Metric.cthickening (R₀ / 4) K
  have hK₁_cpt : IsCompact K₁ :=
    Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening
      hKcpt.isBounded.cthickening
  have hK₁_sub : K₁ ⊆ S.Ω := by
    intro p hp
    by_contra hnot
    obtain ⟨q, hqK, hdq⟩ := Metric.exists_mem_closure_infDist_eq_dist hKne p
    rw [hKcpt.isClosed.closure_eq] at hqK
    have h1 : Metric.infDist p K ≤ R₀ / 4 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) (Metric.mem_cthickening_iff.mp hp)
    have h2 := (hmin hqK).trans (Metric.infDist_le_dist_of_mem hnot)
    rw [dist_comm] at hdq; linarith
  obtain ⟨_, _, hwalk⟩ := S.exists_interior_walk_close hK₁_cpt hK₁_sub
  obtain ⟨qM, _, hmaxM⟩ := hKcpt.exists_isMaxOn hKne (continuous_norm.comp_continuousOn
    (hL_cont.mono hRΩ))
  set M : ℝ := ‖L qM‖
  have hM_nn : 0 ≤ M := norm_nonneg _
  have hL_bd : ∀ p ∈ K, ‖L p‖ ≤ M := fun p hp ↦ hmaxM hp
  suffices hle : ∀ ε > 0, ‖Complex.wedgeIntegral z w L + Complex.wedgeIntegral w z L‖ ≤ ε by
    by_contra hne
    have hpos : 0 < ‖Complex.wedgeIntegral z w L + Complex.wedgeIntegral w z L‖ :=
      norm_pos_iff.mpr hne
    linarith [hle _ (half_pos hpos)]
  intro ε hε
  set perim : ℝ := 4 * (w.im - z.im) + 2 * (w.re - z.re)
  have hperim_pos : 0 < perim := by linarith
  set η : ℝ := ε / (2 * perim)
  have hη_pos : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ_arm, hδ_arm_pos, hδ_arm⟩ :=
    eventually_arm5_small (half_pos hR₀_pos) (div_pos hη_pos (by norm_num : (0 : ℝ) < 3))
  obtain ⟨r_uc, hr_uc_pos, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (hK₁_cpt.uniformContinuousOn_of_continuous (hL_cont.mono hK₁_sub))
    (η / 3) (by positivity)
  obtain ⟨N_u, hN_u⟩ := hunif hK₁_cpt hK₁_sub (η / 9) (by positivity)
  set δ_cap : ℝ := ε / (24 * (M + 1))
  set δ_max : ℝ := min (min δ_arm (r_uc / 8))
    (min (min (R₀ / 12) δ_cap) (min ((w.re - z.re) / 4) ((w.im - z.im) / 8)))
  have hδ_max_pos : 0 < δ_max :=
    lt_min (lt_min hδ_arm_pos (by positivity))
      (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by linarith) (by linarith)))
  have hev : ∀ᶠ n in atTop,
      0 < δ n ∧ δ n < δ_max ∧ N_u ≤ n ∧
      (∀ v : HexVertex, (δ n : ℂ) * hexEmbed v ∈ K₁ →
        IsInteriorHexVertex (S.approxDom (δ n)) v) ∧
      (S.orientCond ccw (δ n) →
        IsHexJordanDomain (S.approxDom (δ n)) ∧
        PaperLib.Probability.CardyChart.corner0 S (δ n) ∈ bdryEdges (S.approxDom (δ n)) ∧
        IsThreeArcCorners (S.approxDom (δ n)) (PaperLib.Probability.CardyChart.corner0 S (δ n))
          (S.k1Of ccw (δ n)) (S.k2Of ccw (δ n)) ∧
        (∀ e ∈ bdryArc (S.approxDom (δ n)) (PaperLib.Probability.CardyChart.corner0 S (δ n))
            0 (S.k1Of ccw (δ n)),
          ∃ ζ ∈ S.φInv '' S.sideAOf ccw,
            dist ((δ n : ℂ) * triangularEmbed (hexLeft e)) ζ < R₀ / 4) ∧
        (∀ e ∈ bdryArc (S.approxDom (δ n)) (PaperLib.Probability.CardyChart.corner0 S (δ n))
            (S.k1Of ccw (δ n)) (S.k2Of ccw (δ n)),
          ∃ ζ ∈ S.φInv '' S.sideBOf ccw,
            dist ((δ n : ℂ) * triangularEmbed (hexLeft e)) ζ < R₀ / 4) ∧
        (∀ e ∈ bdryArc (S.approxDom (δ n)) (PaperLib.Probability.CardyChart.corner0 S (δ n))
            (S.k2Of ccw (δ n))
            (bdryOrbitLen (S.approxDom (δ n)) (PaperLib.Probability.CardyChart.corner0 S (δ n))),
          ∃ ζ ∈ S.φInv '' S.sideCOf ccw,
            dist ((δ n : ℂ) * triangularEmbed (hexLeft e)) ζ < R₀ / 4)) := by
    filter_upwards [hδ.eventually self_mem_nhdsWithin,
      hδ.eventually (Ioo_mem_nhdsGT hδ_max_pos), eventually_ge_atTop N_u,
      hδ.eventually hwalk,
      hδ.eventually (S.bdryArc_eventually_near_of_ccw ccw (by positivity : (0 : ℝ) < R₀ / 4))]
      with n hδp hδm hNn hwn hlocn
    exact ⟨hδp, hδm.2, hNn, hwn.1, fun hor ↦
      let ⟨hD, he₀, hc, _, _, hA, hB, hC⟩ := hlocn hor
      ⟨hD, he₀, hc, hA, hB, hC⟩⟩
  obtain ⟨n, hδn, hδm, hNn, hint_v, hloc⟩ := hev.exists
  obtain ⟨hD, he₀, hc, hlocA, hlocB, hlocC⟩ := hloc (horient n)
  set d : ℝ := δ n
  have hd_arm : d < δ_arm := lt_of_lt_of_le hδm ((min_le_left _ _).trans (min_le_left _ _))
  have hd_uc : d < r_uc / 8 := lt_of_lt_of_le hδm ((min_le_left _ _).trans (min_le_right _ _))
  have hd_R : d < R₀ / 12 := lt_of_lt_of_le hδm
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hd_cap : d < δ_cap := lt_of_lt_of_le hδm
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hd_x : d < (w.re - z.re) / 4 := lt_of_lt_of_le hδm
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hd_y : d < (w.im - z.im) / 8 := lt_of_lt_of_le hδm
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  set step : ℝ := d * Real.sqrt 3
  have hstep : 0 < step := mul_pos hδn sqrt3_pos_sh
  set a₀ : ℤ := ⌈z.re / d⌉
  set a₁ : ℤ := ⌊w.re / d⌋
  set b₀ : ℤ := ⌈z.im / step⌉
  set b₁ : ℤ := ⌊w.im / step⌋
  have ha0_le : z.re ≤ (a₀ : ℝ) * d := (div_le_iff₀ hδn).mp (Int.le_ceil _)
  have ha0_gt : (a₀ : ℝ) * d ≤ z.re + d := by
    have := (Int.ceil_lt_add_one (z.re / d)).le
    have h1 := mul_le_mul_of_nonneg_right this hδn.le
    rw [add_mul, div_mul_cancel₀ _ hδn.ne', one_mul] at h1; exact h1
  have ha1_le : (a₁ : ℝ) * d ≤ w.re := (le_div_iff₀ hδn).mp (Int.floor_le _)
  have ha1_gt : w.re - d ≤ (a₁ : ℝ) * d := by
    have := (Int.sub_one_lt_floor (w.re / d)).le
    have h1 := mul_le_mul_of_nonneg_right this hδn.le
    rw [sub_mul, div_mul_cancel₀ _ hδn.ne', one_mul] at h1; exact h1
  have hb0_le : z.im ≤ (b₀ : ℝ) * step := (div_le_iff₀ hstep).mp (Int.le_ceil _)
  have hb0_gt : (b₀ : ℝ) * step ≤ z.im + step := by
    have := (Int.ceil_lt_add_one (z.im / step)).le
    have h1 := mul_le_mul_of_nonneg_right this hstep.le
    rw [add_mul, div_mul_cancel₀ _ hstep.ne', one_mul] at h1; exact h1
  have hb1_le : (b₁ : ℝ) * step ≤ w.im := (le_div_iff₀ hstep).mp (Int.floor_le _)
  have hb1_gt : w.im - step ≤ (b₁ : ℝ) * step := by
    have := (Int.sub_one_lt_floor (w.im / step)).le
    have h1 := mul_le_mul_of_nonneg_right this hstep.le
    rw [sub_mul, div_mul_cancel₀ _ hstep.ne', one_mul] at h1; exact h1
  have ha01 : a₀ ≤ a₁ := by
    have : (a₀ : ℝ) * d < (a₁ : ℝ) * d := by linarith
    exact Int.cast_le.mp (le_of_lt (lt_of_mul_lt_mul_right this hδn.le))
  have hb01 : b₀ ≤ b₁ := by
    have hstep2 : step < 2 * d := by nlinarith [sqrt3_lt_two_sh]
    have : (b₀ : ℝ) * step < (b₁ : ℝ) * step := by linarith
    exact Int.cast_le.mp (le_of_lt (lt_of_mul_lt_mul_right this hstep.le))
  have htile_K₁ : ∀ a b : ℤ, a₀ - 1 ≤ a → a ≤ a₁ → b₀ - 1 ≤ b → b ≤ b₁ → ∀ k : Fin 4,
      (d : ℂ) * hexEmbed (tileV a b k) ∈ K₁ := by
    intro a b hal hah hbl hbh k
    have ha_lo : z.re - d ≤ (a : ℝ) * d := by
      have : ((a₀ - 1 : ℤ) : ℝ) * d ≤ (a : ℝ) * d :=
        mul_le_mul_of_nonneg_right (Int.cast_le.mpr hal) hδn.le
      push_cast at this; linarith
    have ha_hi : (a : ℝ) * d ≤ w.re :=
      (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hah) hδn.le).trans ha1_le
    have hb_lo : z.im - step ≤ (b : ℝ) * step := by
      have : ((b₀ - 1 : ℤ) : ℝ) * step ≤ (b : ℝ) * step :=
        mul_le_mul_of_nonneg_right (Int.cast_le.mpr hbl) hstep.le
      push_cast at this; linarith
    have hb_hi : (b : ℝ) * step ≤ w.im :=
      (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hbh) hstep.le).trans hb1_le
    obtain ⟨p, hpK, hdp⟩ := tileV_dist_rectangle_le hxz hyz hδn k ha_lo ha_hi hb_lo hb_hi
    exact Metric.mem_cthickening_of_dist_le _ _ _ _ hpK (hdp.trans (by linarith))
  have hfar_K₁ : ∀ {v : HexVertex}, (d : ℂ) * hexEmbed v ∈ K₁ →
      ∀ {X : Set ℂ} {E : Finset HexDirEdge}, X ⊆ frontier equilateralTriangle →
      (∀ e ∈ E, ∃ ζ ∈ S.φInv '' X,
        dist ((d : ℂ) * triangularEmbed (hexLeft e)) ζ < R₀ / 4) →
      ∀ e ∈ E, R₀ / 2 ≤ ‖(d : ℂ) * triangularEmbed (hexLeft e) - (d : ℂ) * hexEmbed v‖ := by
    intro v hv X E hX hnear e he
    obtain ⟨_, ⟨u, huX, rfl⟩, hdz⟩ := hnear e he
    have hnotΩ : S.φInv u ∉ S.Ω := by
      have hfr : S.φInv u ∈ frontier S.Ω := S.φInv_mapsTo_frontier (hX huX)
      simpa [S.hΩ.isOpen.interior_eq] using hfr.2
    obtain ⟨q, hqK, hdq⟩ := Metric.exists_mem_closure_infDist_eq_dist hKne ((d : ℂ) * hexEmbed v)
    rw [hKcpt.isClosed.closure_eq] at hqK
    have h1 : Metric.infDist ((d : ℂ) * hexEmbed v) K ≤ R₀ / 4 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) (Metric.mem_cthickening_iff.mp hv)
    have h2 : R₀ ≤ dist q (S.φInv u) :=
      (hmin hqK).trans (Metric.infDist_le_dist_of_mem hnotΩ)
    have t1 := dist_triangle q ((d : ℂ) * hexEmbed v) (S.φInv u)
    have t2 := dist_triangle ((d : ℂ) * hexEmbed v) ((d : ℂ) * triangularEmbed (hexLeft e))
      (S.φInv u)
    have hc1 := dist_comm q ((d : ℂ) * hexEmbed v)
    have hc2 := dist_comm ((d : ℂ) * hexEmbed v) ((d : ℂ) * triangularEmbed (hexLeft e))
    rw [← Complex.dist_eq]; linarith
  obtain ⟨hsubA, hsubB, hsubC⟩ := S.sideOf_subset_frontier ccw
  have hedge_close : ∀ {v : HexVertex} (hv : (d : ℂ) * hexEmbed v ∈ K₁) (j : Fin 3)
      {q : ℂ} (hq : q ∈ K) (hdist : dist ((d : ℂ) * hexEmbed v) q < r_uc),
      ‖S.obsEdge ccw isF d v (hexNeighbor v j) - L q‖ ≤ η := by
    intro v hv j q hq hdist
    have h1 : ‖S.obsEdge ccw isF d v (hexNeighbor v j) - S.obsCombo ccw isF d v‖ < η / 3 :=
      (S.norm_obsEdge_sub_obsCombo_le ccw isF hD he₀ hc (hint_v v hv) j hδn (half_pos hR₀_pos)
        (hfar_K₁ hv hsubA hlocA) (hfar_K₁ hv hsubB hlocB) (hfar_K₁ hv hsubC hlocC)).trans_lt
          (hδ_arm d hδn hd_arm)
    obtain ⟨huA, huB, huC⟩ := hN_u n hNn v hv
    change |S.obsHA ccw d v - hA ((d : ℂ) * hexEmbed v)| < η / 9 at huA
    change |S.obsHB ccw d v - hB ((d : ℂ) * hexEmbed v)| < η / 9 at huB
    change |S.obsHC ccw d v - hC ((d : ℂ) * hexEmbed v)| < η / 9 at huC
    have h2 : ‖S.obsCombo ccw isF d v - L ((d : ℂ) * hexEmbed v)‖ < η / 3 := by
      have hrew : S.obsCombo ccw isF d v - L ((d : ℂ) * hexEmbed v) =
          ((S.obsHA ccw d v - hA ((d : ℂ) * hexEmbed v) : ℝ) : ℂ) +
          comboCoeffB isF * ((S.obsHB ccw d v - hB ((d : ℂ) * hexEmbed v) : ℝ) : ℂ) +
          comboCoeffC isF * ((S.obsHC ccw d v - hC ((d : ℂ) * hexEmbed v) : ℝ) : ℂ) := by
        simp only [CardyChart.obsCombo, L, ofReal_sub]; ring
      rw [hrew]
      have na : ‖((S.obsHA ccw d v - hA ((d : ℂ) * hexEmbed v) : ℝ) : ℂ)‖ < η / 9 := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact huA
      have nb : ‖comboCoeffB isF *
          ((S.obsHB ccw d v - hB ((d : ℂ) * hexEmbed v) : ℝ) : ℂ)‖ < η / 9 := by
        rw [norm_mul, norm_comboCoeffB, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact huB
      have nc : ‖comboCoeffC isF *
          ((S.obsHC ccw d v - hC ((d : ℂ) * hexEmbed v) : ℝ) : ℂ)‖ < η / 9 := by
        rw [norm_mul, norm_comboCoeffC, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact huC
      have t1 := norm_add_le
        (((S.obsHA ccw d v - hA ((d : ℂ) * hexEmbed v) : ℝ) : ℂ) +
          comboCoeffB isF * ((S.obsHB ccw d v - hB ((d : ℂ) * hexEmbed v) : ℝ) : ℂ))
        (comboCoeffC isF * ((S.obsHC ccw d v - hC ((d : ℂ) * hexEmbed v) : ℝ) : ℂ))
      have t2 := norm_add_le ((S.obsHA ccw d v - hA ((d : ℂ) * hexEmbed v) : ℝ) : ℂ)
        (comboCoeffB isF * ((S.obsHB ccw d v - hB ((d : ℂ) * hexEmbed v) : ℝ) : ℂ))
      linarith
    have hqK₁ : q ∈ K₁ := Metric.mem_cthickening_of_dist_le _ _ _ _ hq
      (by rw [dist_self]; positivity)
    have h3 : ‖L ((d : ℂ) * hexEmbed v) - L q‖ < η / 3 := by
      simpa [Complex.dist_eq] using huc _ hv q hqK₁ hdist
    calc ‖S.obsEdge ccw isF d v (hexNeighbor v j) - L q‖
        = ‖(S.obsEdge ccw isF d v (hexNeighbor v j) - S.obsCombo ccw isF d v) +
            (S.obsCombo ccw isF d v - L ((d : ℂ) * hexEmbed v)) +
            (L ((d : ℂ) * hexEmbed v) - L q)‖ := by congr 1; ring
      _ ≤ ‖(S.obsEdge ccw isF d v (hexNeighbor v j) - S.obsCombo ccw isF d v) +
            (S.obsCombo ccw isF d v - L ((d : ℂ) * hexEmbed v))‖ +
          ‖L ((d : ℂ) * hexEmbed v) - L q‖ := norm_add_le _ _
      _ ≤ ‖S.obsEdge ccw isF d v (hexNeighbor v j) - S.obsCombo ccw isF d v‖ +
          ‖S.obsCombo ccw isF d v - L ((d : ℂ) * hexEmbed v)‖ +
          ‖L ((d : ℂ) * hexEmbed v) - L q‖ := by
            linarith [norm_add_le
              (S.obsEdge ccw isF d v (hexNeighbor v j) - S.obsCombo ccw isF d v)
              (S.obsCombo ccw isF d v - L ((d : ℂ) * hexEmbed v))]
      _ ≤ η := by linarith
  have hdisc0 := rectTile_contour_sum_eq_zero (S.obsEdge_symm ccw isF d) ha01 hb01
    fun a ha_m b hb_m k ↦ by
      rw [Finset.mem_Ico] at ha_m hb_m
      exact S.obsEdge_vertex_sum_zero ccw isF hD he₀ hc
        (hint_v _ (htile_K₁ a b (by omega) (by omega) (by omega) (by omega) k))
  have hmem_v : ∀ {x : ℝ}, x ∈ Icc z.re w.re → ∀ y ∈ Icc z.im w.im,
      (x : ℂ) + (y : ℂ) * I ∈ K := fun hx y hy ↦
    ⟨by simpa [uIcc_of_le hxz.le] using hx, by simpa [uIcc_of_le hyz.le] using hy⟩
  have hR_side := vertical_side_approx (L := L) (g := S.obsEdge ccw isF d)
    (x_side := w.re) (a_side := a₁ - 1) hδn hη_pos.le hM_nn hb01 hb0_le hb0_gt hb1_le hb1_gt
    (hL_cont.comp (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
      fun y hy ↦ hRΩ (hmem_v ⟨hxz.le, le_rfl⟩ y hy))
    (fun y hy ↦ hL_bd _ (hmem_v ⟨hxz.le, le_rfl⟩ y hy))
    (fun b hb_m y hy ↦ by
      rw [Finset.mem_Ico] at hb_m
      have hy_in : y ∈ Icc z.im w.im :=
        ⟨hb0_le.trans ((mul_le_mul_of_nonneg_right (Int.cast_le.mpr hb_m.1) hstep.le).trans hy.1),
         hy.2.trans ((mul_le_mul_of_nonneg_right (Int.cast_le.mpr hb_m.2) hstep.le).trans hb1_le)⟩
      rw [← tileV_nb_10]
      exact hedge_close (htile_K₁ (a₁ - 1) b (by omega) (by omega) (by omega) (by omega) 1) 0
        (hmem_v ⟨hxz.le, le_rfl⟩ y hy_in)
        (tileV_vert_dist_lt hδn hd_uc (by push_cast; rw [abs_le]; constructor <;> linarith)
          hy.1 hy.2).1)
    (fun b hb_m y hy ↦ by
      rw [Finset.mem_Ico] at hb_m
      have hy_in : y ∈ Icc z.im w.im :=
        ⟨hb0_le.trans ((mul_le_mul_of_nonneg_right (Int.cast_le.mpr hb_m.1) hstep.le).trans hy.1),
         hy.2.trans ((mul_le_mul_of_nonneg_right (Int.cast_le.mpr hb_m.2) hstep.le).trans hb1_le)⟩
      rw [← tileV_nb_20]
      exact hedge_close (htile_K₁ (a₁ - 1) b (by omega) (by omega) (by omega) (by omega) 2) 0
        (hmem_v ⟨hxz.le, le_rfl⟩ y hy_in)
        (tileV_vert_dist_lt hδn hd_uc (by push_cast; rw [abs_le]; constructor <;> linarith)
          hy.1 hy.2).2)
  have hL_side := vertical_side_approx (L := L) (g := S.obsEdge ccw isF d)
    (x_side := z.re) (a_side := a₀ - 1) hδn hη_pos.le hM_nn hb01 hb0_le hb0_gt hb1_le hb1_gt
    (hL_cont.comp (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
      fun y hy ↦ hRΩ (hmem_v ⟨le_rfl, hxz.le⟩ y hy))
    (fun y hy ↦ hL_bd _ (hmem_v ⟨le_rfl, hxz.le⟩ y hy))
    (fun b hb_m y hy ↦ by
      rw [Finset.mem_Ico] at hb_m
      have hy_in : y ∈ Icc z.im w.im :=
        ⟨hb0_le.trans ((mul_le_mul_of_nonneg_right (Int.cast_le.mpr hb_m.1) hstep.le).trans hy.1),
         hy.2.trans ((mul_le_mul_of_nonneg_right (Int.cast_le.mpr hb_m.2) hstep.le).trans hb1_le)⟩
      rw [← tileV_nb_10]
      exact hedge_close (htile_K₁ (a₀ - 1) b (by omega) (by omega) (by omega) (by omega) 1) 0
        (hmem_v ⟨le_rfl, hxz.le⟩ y hy_in)
        (tileV_vert_dist_lt hδn hd_uc (by push_cast; rw [abs_le]; constructor <;> linarith)
          hy.1 hy.2).1)
    (fun b hb_m y hy ↦ by
      rw [Finset.mem_Ico] at hb_m
      have hy_in : y ∈ Icc z.im w.im :=
        ⟨hb0_le.trans ((mul_le_mul_of_nonneg_right (Int.cast_le.mpr hb_m.1) hstep.le).trans hy.1),
         hy.2.trans ((mul_le_mul_of_nonneg_right (Int.cast_le.mpr hb_m.2) hstep.le).trans hb1_le)⟩
      rw [← tileV_nb_20]
      exact hedge_close (htile_K₁ (a₀ - 1) b (by omega) (by omega) (by omega) (by omega) 2) 0
        (hmem_v ⟨le_rfl, hxz.le⟩ y hy_in)
        (tileV_vert_dist_lt hδn hd_uc (by push_cast; rw [abs_le]; constructor <;> linarith)
          hy.1 hy.2).2)
  have hT_side := horizontal_side_approx (L := L) (g := S.obsEdge ccw isF d)
    (y_side := w.im) (b_side := b₁ - 1) hδn hη_pos.le hM_nn ha01 ha0_le ha0_gt ha1_le ha1_gt
    (hL_cont.comp (continuous_ofReal.add continuous_const).continuousOn
      fun x hx ↦ hRΩ (hmem_v hx w.im ⟨hyz.le, le_rfl⟩))
    (fun x hx ↦ hL_bd _ (hmem_v hx w.im ⟨hyz.le, le_rfl⟩))
    (fun a ha_m x hx ↦ by
      rw [Finset.mem_Ico] at ha_m
      have hx_in : x ∈ Icc z.re w.re :=
        ⟨ha0_le.trans ((mul_le_mul_of_nonneg_right (Int.cast_le.mpr ha_m.1) hδn.le).trans hx.1),
         hx.2.trans ((mul_le_mul_of_nonneg_right (Int.cast_le.mpr ha_m.2) hδn.le).trans ha1_le)⟩
      rw [← tileV_nb_21]
      exact hedge_close (htile_K₁ a (b₁ - 1) (by omega) (by omega) (by omega) (by omega) 2) 1
        (hmem_v hx_in w.im ⟨hyz.le, le_rfl⟩)
        (tileV_hor_dist_lt hδn hd_uc (by push_cast; rw [abs_le]; constructor <;> linarith)
          hx.1 hx.2))
  have hB_side := horizontal_side_approx (L := L) (g := S.obsEdge ccw isF d)
    (y_side := z.im) (b_side := b₀ - 1) hδn hη_pos.le hM_nn ha01 ha0_le ha0_gt ha1_le ha1_gt
    (hL_cont.comp (continuous_ofReal.add continuous_const).continuousOn
      fun x hx ↦ hRΩ (hmem_v hx z.im ⟨le_rfl, hyz.le⟩))
    (fun x hx ↦ hL_bd _ (hmem_v hx z.im ⟨le_rfl, hyz.le⟩))
    (fun a ha_m x hx ↦ by
      rw [Finset.mem_Ico] at ha_m
      have hx_in : x ∈ Icc z.re w.re :=
        ⟨ha0_le.trans ((mul_le_mul_of_nonneg_right (Int.cast_le.mpr ha_m.1) hδn.le).trans hx.1),
         hx.2.trans ((mul_le_mul_of_nonneg_right (Int.cast_le.mpr ha_m.2) hδn.le).trans ha1_le)⟩
      rw [← tileV_nb_21]
      exact hedge_close (htile_K₁ a (b₀ - 1) (by omega) (by omega) (by omega) (by omega) 2) 1
        (hmem_v hx_in z.im ⟨le_rfl, hyz.le⟩)
        (tileV_hor_dist_lt hδn hd_uc (by push_cast; rw [abs_le]; constructor <;> linarith)
          hx.1 hx.2))
  have hdisc_scaled :
      I * ((d * Real.sqrt 3 : ℝ) : ℂ) *
        (∑ b ∈ Finset.Ico b₀ b₁, tileRightFlux (S.obsEdge ccw isF d) (a₁ - 1) b) -
      I * ((d * Real.sqrt 3 : ℝ) : ℂ) *
        (∑ b ∈ Finset.Ico b₀ b₁, tileRightFlux (S.obsEdge ccw isF d) (a₀ - 1) b) +
      I * ((d * Real.sqrt 3 : ℝ) : ℂ) *
        (∑ a ∈ Finset.Ico a₀ a₁, tileTopFlux (S.obsEdge ccw isF d) a (b₁ - 1)) -
      I * ((d * Real.sqrt 3 : ℝ) : ℂ) *
        (∑ a ∈ Finset.Ico a₀ a₁, tileTopFlux (S.obsEdge ccw isF d) a (b₀ - 1)) = 0 := by
    have h0 := congrArg (fun c : ℂ ↦ I * ((d * Real.sqrt 3 : ℝ) : ℂ) * c) hdisc0
    simp only [Finset.sum_sub_distrib, mul_zero] at h0
    linear_combination h0
  set eR := I * ((d * Real.sqrt 3 : ℝ) : ℂ) *
      (∑ b ∈ Finset.Ico b₀ b₁, tileRightFlux (S.obsEdge ccw isF d) (a₁ - 1) b) -
    I * (∫ y in z.im..w.im, L ((w.re : ℂ) + (y : ℂ) * I))
  set eL := I * ((d * Real.sqrt 3 : ℝ) : ℂ) *
      (∑ b ∈ Finset.Ico b₀ b₁, tileRightFlux (S.obsEdge ccw isF d) (a₀ - 1) b) -
    I * (∫ y in z.im..w.im, L ((z.re : ℂ) + (y : ℂ) * I))
  set eT := I * ((d * Real.sqrt 3 : ℝ) : ℂ) *
      (∑ a ∈ Finset.Ico a₀ a₁, tileTopFlux (S.obsEdge ccw isF d) a (b₁ - 1)) +
    (∫ x in z.re..w.re, L ((x : ℂ) + (w.im : ℂ) * I))
  set eB := I * ((d * Real.sqrt 3 : ℝ) : ℂ) *
      (∑ a ∈ Finset.Ico a₀ a₁, tileTopFlux (S.obsEdge ccw isF d) a (b₀ - 1)) +
    (∫ x in z.re..w.re, L ((x : ℂ) + (z.im : ℂ) * I))
  have hcomb : Complex.wedgeIntegral z w L + Complex.wedgeIntegral w z L =
      eB - eT + eL - eR := by
    rw [Complex.wedgeIntegral_add_wedgeIntegral_eq]
    simp only [smul_eq_mul, eR, eL, eT, eB]
    linear_combination hdisc_scaled
  rw [hcomb]
  have hstep_le : d * Real.sqrt 3 ≤ 2 * d := by nlinarith [sqrt3_lt_two_sh]
  have hη_term : 2 * η * (w.im - z.im) + 2 * η * (w.im - z.im) +
      η * (w.re - z.re) + η * (w.re - z.re) = ε / 2 := by
    have : 2 * η * (w.im - z.im) + 2 * η * (w.im - z.im) +
        η * (w.re - z.re) + η * (w.re - z.re) = η * perim := by
      dsimp only [perim]; ring
    rw [this]; dsimp only [η]
    field_simp [hperim_pos.ne']
  have hcap_term : 2 * M * (d * Real.sqrt 3) + 2 * M * (d * Real.sqrt 3) +
      2 * M * d + 2 * M * d ≤ ε / 2 := by
    have h1 : 2 * M * (d * Real.sqrt 3) + 2 * M * (d * Real.sqrt 3) +
        2 * M * d + 2 * M * d ≤ 12 * (M + 1) * d := by nlinarith [hstep_le]
    have h2 : 12 * (M + 1) * d ≤ 12 * (M + 1) * δ_cap := by nlinarith [hd_cap]
    have h3 : 12 * (M + 1) * δ_cap = ε / 2 := by
      dsimp only [δ_cap]; field_simp [show (M + 1 : ℝ) ≠ 0 by positivity]; ring
    linarith
  have tn1 := norm_sub_le (eB - eT + eL) eR
  have tn2 := norm_add_le (eB - eT) eL
  have tn3 := norm_sub_le eB eT
  linarith

/-- **Discrete-to-Continuum Morera Theorem**: any subsequential limit combination
`L = hA + (if isF then ω else 1) hB + (if isF then ω² else 1) hC` is holomorphic on `S.Ω`. -/
theorem CardyChart.differentiableOn_limit_combo (S : CardyChart) (ccw isF : Bool)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝[>] (0 : ℝ)))
    (horient : ∀ n, S.orientCond ccw (δ n))
    {hA hB hC : ℂ → ℝ}
    (hA_cont : ContinuousOn hA (closure S.Ω))
    (hB_cont : ContinuousOn hB (closure S.Ω))
    (hC_cont : ContinuousOn hC (closure S.Ω))
    (hunif : ∀ {K : Set ℂ}, IsCompact K → K ⊆ S.Ω → ∀ η > 0,
      ∃ N : ℕ, ∀ n ≥ N, ∀ v : HexVertex, (δ n : ℂ) * hexEmbed v ∈ K →
        |S.obsHA ccw (δ n) v - hA ((δ n : ℂ) * hexEmbed v)| < η ∧
        |S.obsHB ccw (δ n) v - hB ((δ n : ℂ) * hexEmbed v)| < η ∧
        |S.obsHC ccw (δ n) v - hC ((δ n : ℂ) * hexEmbed v)| < η) :
    DifferentiableOn ℂ
      (fun z ↦ (hA z : ℂ) + (if isF then smirnovOmega else 1) * (hB z : ℂ) +
        (if isF then smirnovOmega ^ 2 else 1) * (hC z : ℂ))
      S.Ω := by
  let L : ℂ → ℂ := fun z ↦
    (hA z : ℂ) + comboCoeffB isF * (hB z : ℂ) + comboCoeffC isF * (hC z : ℂ)
  change DifferentiableOn ℂ L S.Ω
  have hL_cont : ContinuousOn L S.Ω :=
    (((continuous_ofReal.comp_continuousOn (hA_cont.mono subset_closure)).add
      (continuousOn_const.mul
        (continuous_ofReal.comp_continuousOn (hB_cont.mono subset_closure)))).add
      (continuousOn_const.mul
        (continuous_ofReal.comp_continuousOn (hC_cont.mono subset_closure))))
  rw [← Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn S.hΩ.isOpen]
  refine ⟨?_, hL_cont⟩
  intro z w hRΩ
  rw [← add_eq_zero_iff_eq_neg]
  by_cases hxeq : z.re = w.re
  · rw [Complex.wedgeIntegral_add_wedgeIntegral_eq, hxeq]
    simp only [intervalIntegral.integral_same, sub_self, zero_add]
  · by_cases hyeq : z.im = w.im
    · rw [Complex.wedgeIntegral_add_wedgeIntegral_eq, hyeq]
      simp only [intervalIntegral.integral_same, sub_self, smul_zero, add_zero]
    · set z' : ℂ := ⟨min z.re w.re, min z.im w.im⟩
      set w' : ℂ := ⟨max z.re w.re, max z.im w.im⟩
      have hxz' : z'.re < w'.re := by
        rcases lt_or_gt_of_ne hxeq with h | h <;> simp [z', w', h.le, h]
      have hyz' : z'.im < w'.im := by
        rcases lt_or_gt_of_ne hyeq with h | h <;> simp [z', w', h.le, h]
      have hReq : Complex.Rectangle z' w' = Complex.Rectangle z w := by
        ext u; simp [Complex.Rectangle, Complex.mem_reProdIm, uIcc, z', w']
      have h0 : Complex.wedgeIntegral z' w' L + Complex.wedgeIntegral w' z' L = 0 :=
        S.wedgeIntegral_add_eq_zero_of_lt ccw isF hδ horient hA_cont hB_cont hC_cont hunif
          hxz' hyz' (hReq.symm ▸ hRΩ)
      rw [Complex.wedgeIntegral_add_wedgeIntegral_eq] at h0 ⊢
      rcases lt_or_gt_of_ne hxeq with hx | hx <;> rcases lt_or_gt_of_ne hyeq with hy | hy
      · simpa [z', w', min_eq_left hx.le, max_eq_right hx.le,
          min_eq_left hy.le, max_eq_right hy.le] using h0
      · simp only [z', w', min_eq_left hx.le, max_eq_right hx.le,
          min_eq_right hy.le, max_eq_left hy.le] at h0
        rw [intervalIntegral.integral_symm w.im z.im, intervalIntegral.integral_symm w.im z.im]
        linear_combination -h0
      · simp only [z', w', min_eq_right hx.le, max_eq_left hx.le,
          min_eq_left hy.le, max_eq_right hy.le] at h0
        rw [intervalIntegral.integral_symm w.re z.re, intervalIntegral.integral_symm w.re z.re]
        linear_combination -h0
      · simp only [z', w', min_eq_right hx.le, max_eq_left hx.le,
          min_eq_right hy.le, max_eq_left hy.le] at h0
        rw [intervalIntegral.integral_symm w.re z.re, intervalIntegral.integral_symm w.re z.re,
          intervalIntegral.integral_symm w.im z.im, intervalIntegral.integral_symm w.im z.im]
        linear_combination h0

/-! ### Section 2: `G ≡ 1`, CW Orientation Exclusion, and CCW Identification -/

private lemma CardyChart.subseq_limit_sum_one_and_F_diff (S : CardyChart) (ccw : Bool)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝[>] (0 : ℝ)))
    (horient : ∀ n, S.orientCond ccw (δ n))
    {hA hB hC : ℂ → ℝ}
    (hA_cont : ContinuousOn hA (closure S.Ω))
    (hB_cont : ContinuousOn hB (closure S.Ω))
    (hC_cont : ContinuousOn hC (closure S.Ω))
    (hunif : ∀ {K : Set ℂ}, IsCompact K → K ⊆ S.Ω → ∀ η > 0,
      ∃ N : ℕ, ∀ n ≥ N, ∀ v : HexVertex, (δ n : ℂ) * hexEmbed v ∈ K →
        |S.obsHA ccw (δ n) v - hA ((δ n : ℂ) * hexEmbed v)| < η ∧
        |S.obsHB ccw (δ n) v - hB ((δ n : ℂ) * hexEmbed v)| < η ∧
        |S.obsHC ccw (δ n) v - hC ((δ n : ℂ) * hexEmbed v)| < η)
    (hsideA : ∀ w ∈ S.sideAOf ccw, hA (S.φInv w) = 0)
    (hsideC : ∀ w ∈ S.sideCOf ccw, hC (S.φInv w) = 0)
    (hB0 : hB (S.φInv 0) = 1) :
    (∀ z ∈ closure S.Ω, hA z + hB z + hC z = 1) ∧
    DifferentiableOn ℂ
      (fun z ↦ (hA z : ℂ) + smirnovOmega * (hB z : ℂ) + smirnovOmega ^ 2 * (hC z : ℂ)) S.Ω := by
  have hG_diff : DifferentiableOn ℂ (fun z ↦ ((hA z + hB z + hC z : ℝ) : ℂ)) S.Ω := by
    have h := S.differentiableOn_limit_combo ccw false hδ horient hA_cont hB_cont hC_cont hunif
    refine h.congr fun z _ ↦ ?_
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, ofReal_add]
  have hF_diff : DifferentiableOn ℂ
      (fun z ↦ (hA z : ℂ) + smirnovOmega * (hB z : ℂ) + smirnovOmega ^ 2 * (hC z : ℂ)) S.Ω := by
    simpa only [↓reduceIte] using
      S.differentiableOn_limit_combo ccw true hδ horient hA_cont hB_cont hC_cont hunif
  refine ⟨?_, hF_diff⟩
  let G : ℂ → ℝ := fun z ↦ hA z + hB z + hC z
  have hG_const_Ω : ∀ z₁ ∈ S.Ω, ∀ z₂ ∈ S.Ω, G z₁ = G z₂ :=
    real_valued_holomorphic_const S.hΩ.isOpen S.hΩ.isConnected.isPreconnected hG_diff
  obtain ⟨z₀, hz₀⟩ := S.hΩ.isConnected.nonempty
  have hG_cont : ContinuousOn G (closure S.Ω) := (hA_cont.add hB_cont).add hC_cont
  have hG_eq_z0 : ∀ z ∈ closure S.Ω, G z = G z₀ := by
    intro z hz
    have hne : (𝓝[S.Ω] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
    have ht1 : Tendsto G (𝓝[S.Ω] z) (𝓝 (G z)) :=
      (hG_cont z hz).mono_left (nhdsWithin_mono z subset_closure)
    have ht2 : Tendsto G (𝓝[S.Ω] z) (𝓝 (G z₀)) :=
      tendsto_const_nhds.congr'
        (eventually_nhdsWithin_of_forall fun y hy ↦ (hG_const_Ω y hy z₀ hz₀).symm)
    exact tendsto_nhds_unique' hne ht1 ht2
  have h0A : (0 : ℂ) ∈ S.sideAOf ccw := by
    cases ccw
    · exact right_mem_segment ℝ _ _
    · exact left_mem_segment ℝ _ _
  have h0C : (0 : ℂ) ∈ S.sideCOf ccw := by
    cases ccw
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
  have hG0 : G (S.φInv 0) = 1 := by
    dsimp only [G]; rw [hsideA 0 h0A, hB0, hsideC 0 h0C]; ring
  have h0cl : S.φInv 0 ∈ closure S.Ω :=
    frontier_subset_closure (S.φInv_mapsTo_frontier zero_mem_frontier_equilateralTriangle)
  have hGz0 : G z₀ = 1 := (hG_eq_z0 (S.φInv 0) h0cl).symm.trans hG0
  intro z hz
  exact (hG_eq_z0 z hz).trans hGz0

/-- **CW Orientation Exclusion**: for every `CardyChart`, eventually
`PaperLib.Probability.CardyChart.idx1 S δ < PaperLib.Probability.CardyChart.idx2 S δ`
(the three discrete corners appear in counterclockwise order around the boundary). -/
theorem CardyChart.eventually_idx1_lt_idx2 (S : CardyChart) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      PaperLib.Probability.CardyChart.idx1 S δ < PaperLib.Probability.CardyChart.idx2 S δ := by
  by_contra hnot
  have hdich := PaperLib.Probability.CardyChart.eventually_threeArc_dichotomy S
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hdich
  obtain ⟨r₀, hr₀, hne_dich⟩ := hdich
  have hex_seq : ∀ n : ℕ, ∃ d : ℝ, 0 < d ∧ d < 1 / ((n : ℝ) + 1) ∧
      PaperLib.Probability.CardyChart.idx2 S d < PaperLib.Probability.CardyChart.idx1 S d := by
    intro n
    set rn : ℝ := min r₀ (1 / ((n : ℝ) + 1))
    have hrn : 0 < rn := lt_min hr₀ (by positivity)
    by_contra hall
    push Not at hall
    apply hnot
    filter_upwards [Ioo_mem_nhdsGT hrn] with d hd
    have hlt_r0 : d < r₀ := lt_of_lt_of_le hd.2 (min_le_left _ _)
    have hlt_n : d < 1 / ((n : ℝ) + 1) := lt_of_lt_of_le hd.2 (min_le_right _ _)
    obtain ⟨_, _, _, _, _, _, _, _, hne, _, _, _, _⟩ :=
      hne_dich (by rw [Real.dist_eq, sub_zero, abs_of_pos hd.1]; exact hlt_r0) hd.1
    have hge : PaperLib.Probability.CardyChart.idx1 S d ≤
        PaperLib.Probability.CardyChart.idx2 S d := hall d hd.1 hlt_n
    omega
  let δ : ℕ → ℝ := fun n ↦ Classical.choose (hex_seq n)
  have hδ_spec : ∀ n, 0 < δ n ∧ δ n < 1 / ((n : ℝ) + 1) ∧
      PaperLib.Probability.CardyChart.idx2 S (δ n) <
        PaperLib.Probability.CardyChart.idx1 S (δ n) :=
    fun n ↦ Classical.choose_spec (hex_seq n)
  have hδ_tend : Tendsto δ atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ (hδ_spec n).1⟩
    exact squeeze_zero (fun n ↦ (hδ_spec n).1.le) (fun n ↦ (hδ_spec n).2.1.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have horient : ∀ n, S.orientCond false (δ n) := fun n ↦ (hδ_spec n).2.2
  obtain ⟨φ, hA, hB, hC, hφ_mono, hA_cont, hB_cont, hC_cont, hIcc, hunif,
    hsideA, hsideB, hsideC, hB0, _, hA2⟩ :=
    S.exists_subseq_limit_observables false hδ_tend horient
  have hδφ : Tendsto (fun n ↦ δ (φ n)) atTop (𝓝[>] (0 : ℝ)) :=
    hδ_tend.comp hφ_mono.tendsto_atTop
  obtain ⟨hsum, hF_diff⟩ := S.subseq_limit_sum_one_and_F_diff false hδφ
    (fun n ↦ horient (φ n)) hA_cont hB_cont hC_cont hunif hsideA hsideC hB0
  let uA : ℂ → ℝ := fun w ↦ hA (S.φInv w)
  let uB : ℂ → ℝ := fun w ↦ hB (S.φInv w)
  let uC : ℂ → ℝ := fun w ↦ hC (S.φInv w)
  have hcl_map : MapsTo S.φInv (closure equilateralTriangle) (closure S.Ω) :=
    fun _ hw ↦ S.φInv_mem_closure hw
  have huA_cont : ContinuousOn uA (closure equilateralTriangle) :=
    hA_cont.comp S.continuousOn_φInv hcl_map
  have huB_cont : ContinuousOn uB (closure equilateralTriangle) :=
    hB_cont.comp S.continuousOn_φInv hcl_map
  have huC_cont : ContinuousOn uC (closure equilateralTriangle) :=
    hC_cont.comp S.continuousOn_φInv hcl_map
  have huF_diff : DifferentiableOn ℂ
      (fun w ↦ (uA w : ℂ) + smirnovOmega * (uB w : ℂ) + smirnovOmega ^ 2 * (uC w : ℂ))
      equilateralTriangle :=
    hF_diff.comp S.differentiableOn_φInv fun _ hw ↦ S.φInv_mapsTo_interior hw
  exact cardy_impossible_cw huA_cont huB_cont huC_cont huF_diff
    (fun w hw ↦ hsum _ (hcl_map hw))
    (fun w hw ↦ (hIcc _ (hcl_map hw)).2.2.1)
    (fun w hw ↦ hsideC w hw)
    ⟨hsideA 0 (right_mem_segment ℝ _ _), hB0, hsideC 0 (left_mem_segment ℝ _ _)⟩
    ⟨hA2, hsideB 1 (left_mem_segment ℝ _ _), hsideC 1 (right_mem_segment ℝ _ _)⟩

/-- **CCW Full-Limit Identification**: for every interior point `z ∈ S.Ω`, the discrete observable
`S.obsHB true δ (evalVert δ z)` converges as `δ → 0+` to `cardyHB (S.φ z)`. -/
theorem CardyChart.tendsto_obsHB_evalVert (S : CardyChart) {z : ℂ} (hz : z ∈ S.Ω) :
    Tendsto (fun δ : ℝ ↦ S.obsHB true δ (evalVert δ z)) (𝓝[>] (0 : ℝ))
      (𝓝 (cardyHB (S.φ z))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hnot
  have hlt := S.eventually_idx1_lt_idx2
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlt
  obtain ⟨r₀, hr₀, hlt_dich⟩ := hlt
  have hex_seq : ∀ n : ℕ, ∃ d : ℝ, 0 < d ∧ d < 1 / ((n : ℝ) + 1) ∧
      PaperLib.Probability.CardyChart.idx1 S d < PaperLib.Probability.CardyChart.idx2 S d ∧
      ε ≤ dist (S.obsHB true d (evalVert d z)) (cardyHB (S.φ z)) := by
    intro n
    set rn : ℝ := min r₀ (1 / ((n : ℝ) + 1))
    have hrn : 0 < rn := lt_min hr₀ (by positivity)
    by_contra hall
    push Not at hall
    apply hnot
    filter_upwards [Ioo_mem_nhdsGT hrn] with d hd
    have hlt_r0 : d < r₀ := lt_of_lt_of_le hd.2 (min_le_left _ _)
    have hlt_n : d < 1 / ((n : ℝ) + 1) := lt_of_lt_of_le hd.2 (min_le_right _ _)
    have h12 : PaperLib.Probability.CardyChart.idx1 S d <
        PaperLib.Probability.CardyChart.idx2 S d :=
      hlt_dich (by rw [Real.dist_eq, sub_zero, abs_of_pos hd.1]; exact hlt_r0) hd.1
    exact hall d hd.1 hlt_n h12
  let δ : ℕ → ℝ := fun n ↦ Classical.choose (hex_seq n)
  have hδ_spec : ∀ n, 0 < δ n ∧ δ n < 1 / ((n : ℝ) + 1) ∧
      PaperLib.Probability.CardyChart.idx1 S (δ n) <
        PaperLib.Probability.CardyChart.idx2 S (δ n) ∧
      ε ≤ dist (S.obsHB true (δ n) (evalVert (δ n) z)) (cardyHB (S.φ z)) :=
    fun n ↦ Classical.choose_spec (hex_seq n)
  have hδ_tend : Tendsto δ atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ (hδ_spec n).1⟩
    exact squeeze_zero (fun n ↦ (hδ_spec n).1.le) (fun n ↦ (hδ_spec n).2.1.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have horient : ∀ n, S.orientCond true (δ n) := fun n ↦ (hδ_spec n).2.2.1
  obtain ⟨φ, hA, hB, hC, hφ_mono, hA_cont, hB_cont, hC_cont, _, hunif,
    hsideA, hsideB, hsideC, hB0, _, _⟩ :=
    S.exists_subseq_limit_observables true hδ_tend horient
  have hδφ : Tendsto (fun n ↦ δ (φ n)) atTop (𝓝[>] (0 : ℝ)) :=
    hδ_tend.comp hφ_mono.tendsto_atTop
  obtain ⟨hsum, hF_diff⟩ := S.subseq_limit_sum_one_and_F_diff true hδφ
    (fun n ↦ horient (φ n)) hA_cont hB_cont hC_cont hunif hsideA hsideC hB0
  have hcl_map : MapsTo S.φInv (closure equilateralTriangle) (closure S.Ω) :=
    fun _ hw ↦ S.φInv_mem_closure hw
  have huniq := cardy_uniqueness_ccw
    (hA_cont.comp S.continuousOn_φInv hcl_map)
    (hB_cont.comp S.continuousOn_φInv hcl_map)
    (hC_cont.comp S.continuousOn_φInv hcl_map)
    (hF_diff.comp S.differentiableOn_φInv fun _ hw ↦ S.φInv_mapsTo_interior hw)
    (fun w hw ↦ hsum _ (hcl_map hw))
    hsideA hsideB hsideC
  have hhBz : hB z = cardyHB (S.φ z) := by
    have hw : S.φ z ∈ closure equilateralTriangle := subset_closure (S.hφ_bij.mapsTo hz)
    have h1 := (huniq (S.φ z) hw).2.1
    dsimp only [Function.comp_apply] at h1
    rwa [S.φInv_φ (subset_closure hz)] at h1
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp S.hΩ.isOpen z hz
  have hKsub : closedBall z (ρ / 2) ⊆ S.Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hρ)).trans hball
  obtain ⟨N, hN⟩ := hunif (isCompact_closedBall z (ρ / 2)) hKsub (ε / 2) (half_pos hε)
  have hcont_z : ContinuousAt hB z :=
    (hB_cont.mono subset_closure z hz).continuousAt (S.hΩ.isOpen.mem_nhds hz)
  obtain ⟨r_c, hr_c, hrc⟩ := Metric.continuousAt_iff.mp hcont_z (ε / 2) (half_pos hε)
  have hev_n : ∀ᶠ n in atTop,
      N ≤ n ∧ 0 < δ (φ n) ∧ δ (φ n) < min (ρ / 4) (r_c / 2) := by
    filter_upwards [eventually_ge_atTop N, hδφ.eventually self_mem_nhdsWithin,
      hδφ.eventually (Ioo_mem_nhdsGT (lt_min (by positivity) (by positivity) :
        (0 : ℝ) < min (ρ / 4) (r_c / 2)))] with n hn hdp hds
    exact ⟨hn, hdp, hds.2⟩
  obtain ⟨n, hnN, hdn, hds⟩ := hev_n.exists
  have hd_ev := dist_hexEmbed_evalVert_le hdn z
  have hmemK : (δ (φ n) : ℂ) * hexEmbed (evalVert (δ (φ n)) z) ∈ closedBall z (ρ / 2) := by
    rw [mem_closedBall]
    have : δ (φ n) < ρ / 4 := lt_of_lt_of_le hds (min_le_left _ _)
    linarith
  have h1 := (hN n hnN (evalVert (δ (φ n)) z) hmemK).2.1
  have h2 : |hB ((δ (φ n) : ℂ) * hexEmbed (evalVert (δ (φ n)) z)) - hB z| < ε / 2 := by
    have : δ (φ n) < r_c / 2 := lt_of_lt_of_le hds (min_le_right _ _)
    simpa [Real.dist_eq] using hrc (by linarith)
  have hbad := (hδ_spec (φ n)).2.2.2
  rw [Real.dist_eq, ← hhBz] at hbad
  linarith [abs_sub_le (S.obsHB true (δ (φ n)) (evalVert (δ (φ n)) z))
    (hB ((δ (φ n) : ℂ) * hexEmbed (evalVert (δ (φ n)) z))) (hB z)]

/-! ### Section 3: Boundary Convergence of `smirnovHB` at `markEdge` -/

/-- **Boundary Convergence at `markEdge`**: as `δ → 0+`,
`smirnovHB (S.approxDom δ) (corner0 S δ) (idx1 S δ) (idx2 S δ) (markEdge S t δ).1 → S.x - 3 * S.ε`
for `t = 1 - S.x + 3 * S.ε`. -/
theorem CardyChart.tendsto_smirnovHB_markEdge (S : CardyChart) :
    Tendsto (fun δ : ℝ ↦
        smirnovHB (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)
          (PaperLib.Probability.CardyChart.idx1 S δ) (PaperLib.Probability.CardyChart.idx2 S δ)
          (PaperLib.Probability.CardyChart.markEdge S (1 - S.x + 3 * S.ε) δ).1)
      (𝓝[>] (0 : ℝ)) (𝓝 (S.x - 3 * S.ε)) := by
  let t : ℝ := 1 - S.x + 3 * S.ε
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [S.hx.2, S.hε0], by linarith [S.hε_lt_x_div_8, S.hx.1]⟩
  have hmark_fr : markPt t ∈ frontier equilateralTriangle :=
    markPt_mem_frontier_equilateralTriangle ht_mem
  have hmark_val : cardyHB (markPt t) = S.x - 3 * S.ε := by
    have hrew : markPt t = (((1 - (S.x - 3 * S.ε) : ℝ) : ℂ) * equilateralTopVertex) := by
      rw [markPt_def]; congr 2; dsimp only [t]; ring
    rw [hrew, cardyHB_on_sideC]
  have hmark_notA : markPt t ∉ segment ℝ (0 : ℂ) 1 := by
    rintro ⟨a, b, _, _, _, heq⟩
    have him := congrArg Complex.im heq
    simp only [markPt_def, add_im, Complex.real_smul, mul_im, ofReal_re, ofReal_im,
      zero_im, one_im, im_equilateralTopVertex, mul_zero, zero_mul, add_zero] at him
    have hpos : 0 < t := by dsimp only [t]; linarith [S.hx.2, S.hε0]
    nlinarith [sqrt3_pos_sh]
  have hsideA_cpt : IsCompact (segment ℝ (0 : ℂ) 1) := by
    rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
  have hsideA_sub : segment ℝ (0 : ℂ) 1 ⊆ frontier equilateralTriangle := fun _ hw ↦
    mem_frontier_equilateralTriangle_iff.mpr (Or.inl hw)
  have hmark_notImg : S.φInv (markPt t) ∉ S.φInv '' segment ℝ (0 : ℂ) 1 := by
    rintro ⟨w, hw, heq⟩
    have h1 := congrArg S.φ heq
    rw [S.φ_φInv (frontier_subset_closure (hsideA_sub hw)),
      S.φ_φInv (frontier_subset_closure hmark_fr)] at h1
    exact hmark_notA (h1 ▸ hw)
  set R : ℝ := Metric.infDist (S.φInv (markPt t)) (S.φInv '' segment ℝ (0 : ℂ) 1)
  have hR_pos : 0 < R := by
    have hK : IsCompact (S.φInv '' segment ℝ (0 : ℂ) 1) := hsideA_cpt.image_of_continuousOn
      (S.continuousOn_φInv.mono (hsideA_sub.trans frontier_subset_closure))
    exact (hK.isClosed.notMem_iff_infDist_pos ⟨_, ⟨0, left_mem_segment ℝ _ _, rfl⟩⟩).mp hmark_notImg
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨r, hr, harm⟩ := eventually_arm_small_sh (half_pos hR_pos)
    (div_pos hη (by norm_num : (0 : ℝ) < 3))
  obtain ⟨r', hr', hwalk⟩ := S.exists_walk_to_cornerAt
    (PaperLib.Probability.CardyChart.spherePt_mem_sphere S hmark_fr) hr
  rw [PaperLib.Probability.CardyChart.schoenflies_spherePt S (markPt t)] at hwalk
  have hcont_cHB : Continuous cardyHB := by
    change Continuous (fun w : ℂ ↦ 1 - (w.re + w.im / Real.sqrt 3))
    fun_prop
  have hcomp_cont : ContinuousOn (fun z ↦ cardyHB (S.φ z)) (closure S.Ω) :=
    hcont_cHB.comp_continuousOn S.hφ_cont
  have hcl_mark : S.φInv (markPt t) ∈ closure S.Ω :=
    frontier_subset_closure (S.φInv_mapsTo_frontier hmark_fr)
  have hcont_at := (Metric.tendsto_nhds.mp (hcomp_cont _ hcl_mark)) (η / 3) (by positivity)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hcont_at
  obtain ⟨r'', hr'', hr''_map⟩ := hcont_at
  obtain ⟨z, hzΩ, hdz_comm⟩ := Metric.mem_closure_iff.mp hcl_mark (min r' r'') (lt_min hr' hr'')
  have hdz : dist z (S.φInv (markPt t)) < min r' r'' := by rwa [dist_comm]
  have hdz1 : dist z (S.φInv (markPt t)) < r' := lt_of_lt_of_le hdz (min_le_left _ _)
  have hdz2 : dist z (S.φInv (markPt t)) < r'' := lt_of_lt_of_le hdz (min_le_right _ _)
  have hcHB_close : |cardyHB (S.φ z) - (S.x - 3 * S.ε)| < η / 3 := by
    have h1 := hr''_map hdz2 (subset_closure hzΩ)
    dsimp only at h1
    rwa [S.φ_φInv (frontier_subset_closure hmark_fr), hmark_val, Real.dist_eq] at h1
  filter_upwards [self_mem_nhdsWithin, S.eventually_idx1_lt_idx2,
    S.bdryArc_eventually_near_of_ccw true (half_pos hR_pos),
    hwalk z hzΩ hdz1,
    (Metric.tendsto_nhds.mp (S.tendsto_obsHB_evalVert hzΩ)) (η / 3) (by positivity),
    Ioo_mem_nhdsGT (div_pos hr (by norm_num : (0 : ℝ) < 4))]
    with δ hδ h12 hloc hw hlim hδ4
  obtain ⟨hD, he₀, hc, _, _, hlocA, _, _⟩ := hloc h12
  obtain ⟨γ, hγ⟩ := hw (evalSite δ z) (mem_triangularVoronoiCell_evalSite hδ z)
  have hfarA : ∀ e ∈ bdryArc (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ) 0
      (PaperLib.Probability.CardyChart.idx1 S δ),
      R / 2 ≤ ‖(δ : ℂ) * triangularEmbed (hexLeft e) - S.φInv (markPt t)‖ := by
    intro e he
    obtain ⟨p, hp, hdp⟩ := hlocA e he
    have hinf : R ≤ dist (S.φInv (markPt t)) p := Metric.infDist_le_dist_of_mem hp
    have htri := dist_triangle (S.φInv (markPt t)) ((δ : ℂ) * triangularEmbed (hexLeft e)) p
    have hcomm := dist_comm (S.φInv (markPt t)) ((δ : ℂ) * triangularEmbed (hexLeft e))
    rw [← Complex.dist_eq]; linarith
  have hγD : ∀ q ∈ γ.support, q ∈ S.approxDom δ := fun q hq ↦ (hγ q hq).1
  have hγb : ∀ q ∈ γ.support, ‖(δ : ℂ) * triangularEmbed q - S.φInv (markPt t)‖ ≤ r :=
    fun q hq ↦ by rw [← Complex.dist_eq]; exact (hγ q hq).2
  have hosc := abs_smirnovHB_sub_le hD he₀ hc
    (z₁ := evalVert δ z)
    (z₂ := (PaperLib.Probability.CardyChart.markEdge S t δ).1)
    (j₁ := 2)
    (j₂ := (PaperLib.Probability.CardyChart.markEdge S t δ).2)
    γ hγD hδ hr.le (half_pos hR_pos) hγb (Or.inr hfarA)
  have hbound : armConst * ((r + 4 * δ) / (R / 2)) ^ armExp < η / 3 := by
    have hdiv : (r + 4 * δ) / (R / 2) ≤ (2 * r) / (R / 2) :=
      div_le_div_of_nonneg_right (by linarith [hδ4.2]) (by positivity)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_nonneg (by linarith [hδ4.1]) (by positivity))
        hdiv armExp_pos.le) armConst_pos.le) harm
  have h1 : |S.obsHB true δ (evalVert δ z) -
      smirnovHB (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)
        (PaperLib.Probability.CardyChart.idx1 S δ) (PaperLib.Probability.CardyChart.idx2 S δ)
        (PaperLib.Probability.CardyChart.markEdge S t δ).1| < η / 3 :=
    lt_of_le_of_lt hosc hbound
  have h2 : |S.obsHB true δ (evalVert δ z) - cardyHB (S.φ z)| < η / 3 := by
    simpa [Real.dist_eq] using hlim
  rw [Real.dist_eq]
  rw [abs_sub_comm] at h1
  linarith [abs_sub_le
    (smirnovHB (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)
      (PaperLib.Probability.CardyChart.idx1 S δ) (PaperLib.Probability.CardyChart.idx2 S δ)
      (PaperLib.Probability.CardyChart.markEdge S t δ).1)
    (S.obsHB true δ (evalVert δ z)) (cardyHB (S.φ z)),
    abs_sub_le (smirnovHB (S.approxDom δ) (PaperLib.Probability.CardyChart.corner0 S δ)
      (PaperLib.Probability.CardyChart.idx1 S δ) (PaperLib.Probability.CardyChart.idx2 S δ)
      (PaperLib.Probability.CardyChart.markEdge S t δ).1)
      (cardyHB (S.φ z)) (S.x - 3 * S.ε)]

end ProbabilityTheory
